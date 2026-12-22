#!/usr/bin/env python3
"""Puts what blaze reads into ~/.blaze on a fresh Linux machine, and the crates of a package beside it.

  linux_setup.py            the pinned Rust library, the musl archives and ~/.local/zig
  linux_setup.py DIR...     that, and every crate in the Cargo.lock of each DIR, through `cargo fetch`

Run it again after a Cargo.lock changed. It needs Python 3.12, zig 0.17.1 in PATH or ~/.local/zig, and cargo for DIR.
"""
import hashlib, io, os, pathlib, re, shutil, subprocess, sys, tarfile, tomllib, urllib.request

REPO = pathlib.Path(__file__).resolve().parents[2]
HOME = pathlib.Path(os.environ["HOME"])
ZIG = "0.17.1"
MUSL = "x86_64-unknown-linux-musl"
# The musl archives of the nightly that library/UPSTREAM names. Both change together.
MUSL_OF = "2026-10-27"
MUSL_SHA = "7481f7c007cebabc28d8992a585332c1005f69d0783a01dc4515dbdcdc5b1c40"


def download(url, sha):
    print("downloading", url, flush=True)
    with urllib.request.urlopen(url, timeout=120) as r:
        data = r.read()
    if hashlib.sha256(data).hexdigest() != sha:
        sys.exit(f"{url}: its SHA-256 is not {sha}")
    return tarfile.open(fileobj=io.BytesIO(data), mode="r:xz")


def unpack(tar, below, to):
    """What lies below a directory of the archive. `to` appears only once it is whole."""
    part = to.with_name(to.name + ".part")
    shutil.rmtree(part, ignore_errors=True)
    part.mkdir(parents=True)
    members = []
    for m in tar:
        if m.name.startswith(below + "/"):
            members.append(m.replace(name=m.name[len(below) + 1 :], deep=False))
    if not members:
        sys.exit(f"the archive has no {below}")
    tar.extractall(part, members, filter="data")
    return part


def library():
    source = (REPO / "compiler/src/rust/front.zig").read_text()
    digest = re.search(r'"library", "([0-9a-f]{64})"', source)[1]
    to = HOME / ".blaze/library" / digest
    record = REPO / "library/UPSTREAM"
    _, url, sha = re.search(r"^rust-src .*$", record.read_text(), re.M)[0].split()
    if not (to / "library/UPSTREAM").exists():
        part = unpack(download(url, sha), "rust-src-nightly/rust-src/lib/rustlib/src/rust/library", to / "library")
        shutil.copy(record, part / "UPSTREAM")
        part.rename(to / "library")
    musl = to / "self-contained" / MUSL
    if not musl.exists():
        if f"/dist/{MUSL_OF}/" not in url:
            sys.exit(f"library/UPSTREAM is no longer of {MUSL_OF}: set MUSL_OF and MUSL_SHA here")
        name = f"rust-std-nightly-{MUSL}"
        tar = download(f"https://static.rust-lang.org/dist/{MUSL_OF}/{name}.tar.xz", MUSL_SHA)
        unpack(tar, f"{name}/rust-std-{MUSL}/lib/rustlib/{MUSL}/lib/self-contained", musl).rename(musl)
    print("library:", to)


def zig():
    """Build scripts that compile C use this one."""
    link = HOME / ".local/zig"
    if not link.exists():
        found = shutil.which("zig") or sys.exit(f"zig {ZIG} is neither in PATH nor in {link}")
        at = pathlib.Path(found).resolve().parent
        if not (at / "lib/std").is_dir():
            sys.exit(f"{at} has no lib/std beside zig: link {link} to the directory of the release from ziglang.org")
        link.parent.mkdir(parents=True, exist_ok=True)
        link.symlink_to(at)
    version = subprocess.run([link / "zig", "version"], capture_output=True, text=True, check=True).stdout.strip()
    if version != ZIG:
        sys.exit(f"{link} is zig {version}, not {ZIG}")
    print("zig:", link.resolve())


def shard(name):
    n = name.lower()
    return {1: "1", 2: "2", 3: "3/" + n[:1]}.get(len(n), n[:2] + "/" + n[2:4]) + "/" + n


def crates(directory):
    def cargo(*args):
        return subprocess.run(["cargo", *args], cwd=directory, check=True, stdout=subprocess.PIPE, text=True).stdout

    root = pathlib.Path(cargo("locate-project", "--workspace", "--message-format", "plain").strip()).parent
    cargo("fetch", *(["--locked"] if (root / "Cargo.lock").exists() else []))
    registry = pathlib.Path(os.environ.get("CARGO_HOME") or HOME / ".cargo") / "registry"
    corpus = HOME / ".blaze/corpus"
    for d in ("src", "index"):
        (corpus / d).mkdir(parents=True, exist_ok=True)
    n = 0
    for p in tomllib.loads((root / "Cargo.lock").read_text())["package"]:
        name, source = p["name"], p.get("source", "")
        if not source:
            continue
        if not source.startswith(("registry+", "sparse+")):
            sys.exit(f"{name} comes from {source}: blaze reads only crates of a registry")
        key = f"{name}-{p['version']}"
        have = next(registry.glob(f"src/*/{key}"), None)
        index = next(registry.glob(f"index/*/.cache/{shard(name)}"), None)
        if not have or not index:
            sys.exit(f"{key} is not in {registry} after cargo fetch")
        to = corpus / "src" / key
        if not to.exists():
            part = to.with_name(key + ".part")
            shutil.rmtree(part, ignore_errors=True)
            shutil.copytree(have, part)
            part.rename(to)
        # Cargo keeps a version, then for each release its number and its record, all ended by a zero byte.
        records = [r for r in index.read_bytes().split(b"\0") if r.startswith(b"{")]
        (corpus / "index" / name).write_bytes(b"\n".join(records) + b"\n")
        n += 1
    print(f"crates: {n} of {root}")


def confinement():
    """Build scripts and macros run only where a user can make namespaces."""
    r = subprocess.run(["unshare", "-Urmpf", "--mount-proc", "true"], capture_output=True, text=True)
    if r.returncode != 0:
        print("WARNING: this machine lets no user make namespaces, so build scripts and macros will not run:", r.stderr.strip())
        print("  Ubuntu 24.04 and later: sudo sysctl kernel.apparmor_restrict_unprivileged_userns=0")
        print("  older Debian: sudo sysctl kernel.unprivileged_userns_clone=1")
        print("  in a container: allow it seccomp=unconfined and unmask=ALL")
    try:
        if "landlock" not in pathlib.Path("/sys/kernel/security/lsm").read_text():
            print("WARNING: this kernel runs without Landlock, which the confinement needs")
    except OSError:
        pass


if __name__ == "__main__":
    if sys.platform != "linux" or os.uname().machine != "x86_64":
        sys.exit("this is for Linux on x86-64")
    if any(a.startswith("-") for a in sys.argv[1:]):
        sys.exit(__doc__)
    library()
    zig()
    for d in sys.argv[1:]:
        crates(d)
    confinement()
