// worker.c for Linux: the same arguments and the same status codes.
// The guest gets a root of its own that holds only what the arguments grant, at the same absolute paths, so a file
// that is not granted does not exist for it, and the directories above its own ones do. It has no network, sees no
// process but its own, and Landlock and a list of system calls stand behind the mounts.
#define _GNU_SOURCE
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <linux/audit.h>
#include <linux/capability.h>
#include <linux/filter.h>
#include <linux/landlock.h>
#include <linux/seccomp.h>
#include <poll.h>
#include <sched.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

extern char **environ;

enum { OWN = 16, STATUS = 3 };

// As in worker.c.
struct bounds { rlim_t cpu, file, files; uint64_t wall, all, memory; };
static const struct bounds PROGRAM = {120, 64 << 20, 64, 180000000000ull, 900000000000ull, 256ull << 20};
static const struct bounds TOOL = {600, 1ull << 30, 1024, 600000000000ull, 600000000000ull, 4ull << 30};

struct options {
    int tool, first;
    const char *image, *source, *out, *library, *shims, *private, *cache, *cwd;
};

static void fail(const char *what) {
    fprintf(stderr, "confinement: %s: %s\n", what, strerror(errno));
    _exit(67);
}

static void limit(int kind, rlim_t soft, rlim_t hard) {
    struct rlimit bounds = {soft, hard};
    if (setrlimit(kind, &bounds)) fail("setrlimit");
}

static int parse(int argc, char **argv, struct options *o) {
    *o = (struct options){.image = argv[1], .source = argv[2], .out = argv[3], .cwd = argv[2], .first = 4};
    if (argc > 6 && !strcmp(argv[4], "+tool")) {
        o->tool = 1;
        o->cache = argv[5];
        o->cwd = argv[6];
        o->first = 7;
        return 1;
    }
    // Only programs: nothing here loads an image into this process.
    if (argc < 5 || strcmp(argv[4], "+exec")) return 0;
    o->first = 5;
    if (o->first + 1 < argc && !strcmp(argv[o->first], "+library")) {
        o->library = argv[o->first + 1];
        o->first += 2;
    }
    if (o->first + 2 < argc && !strcmp(argv[o->first], "+tools")) {
        o->shims = argv[o->first + 1];
        o->private = argv[o->first + 2];
        o->first += 3;
    }
    return 1;
}

static void mapping(const char *name, const char *text) {
    int fd = open(name, O_WRONLY | O_CLOEXEC);
    size_t length = strlen(text);
    if (fd < 0 || write(fd, text, length) != (ssize_t)length || close(fd)) fail(name);
}

// What a grant allows: the mount says it first, and Landlock again.
enum { READ = 1, WRITE = 2, EXEC = 4, REGULAR = 8, DEVICE = 16, OPTIONAL = 32 };
struct grant { const char *path; int file, rights; };
static struct grant *grants;
static int count;

static void bind(const char *root, const char *path, int file, int rights) {
    char target[PATH_MAX];
    if (path[0] != '/' || !path[1] || strstr(path, "/../") || strstr(path, "/./") ||
        snprintf(target, sizeof(target), "%s%s", root, path) >= (int)sizeof(target)) {
        errno = EINVAL;
        fail(path);
    }
    if ((rights & OPTIONAL) && access(path, R_OK)) return;
    // One grant can be inside another, and then the directory is there.
    for (char *p = target + strlen(root) + 1; *p; p++) {
        if (*p != '/') continue;
        *p = 0;
        if (mkdir(target, 0755) && errno != EEXIST) fail(target);
        *p = '/';
    }
    struct stat there;
    if (stat(target, &there)) {
        if (file) {
            int fd = open(target, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
            if (fd < 0 || close(fd)) fail(target);
        } else if (mkdir(target, 0755)) fail(target);
    }
    if (mount(path, target, NULL, MS_BIND, NULL)) fail(path);
    // A new user namespace may not take away what the mount has already.
    struct statvfs fs;
    if (statvfs(target, &fs)) fail(target);
    unsigned long flags = MS_BIND | MS_REMOUNT | MS_NOSUID;
    if (fs.f_flag & ST_NOATIME) flags |= MS_NOATIME;
    if (fs.f_flag & ST_NODIRATIME) flags |= MS_NODIRATIME;
    if (fs.f_flag & ST_RELATIME) flags |= MS_RELATIME;
    if (!(rights & DEVICE)) flags |= MS_NODEV;
    if (!(rights & WRITE)) flags |= MS_RDONLY;
    // The loader maps a library for execution, which such a mount refuses.
    if (!(rights & EXEC) || (fs.f_flag & ST_NOEXEC)) flags |= MS_NOEXEC;
    if (mount(NULL, target, NULL, flags, NULL)) fail(path);
    grants[count++] = (struct grant){path, file, rights};
}

#if defined(__x86_64__)
#define HOST_ARCH AUDIT_ARCH_X86_64
#define LOADER "/lib64/ld-linux-x86-64.so.2"
#define MULTIARCH "x86_64-linux-gnu"
#elif defined(__aarch64__)
#define HOST_ARCH AUDIT_ARCH_AARCH64
#define LOADER "/lib/ld-linux-aarch64.so.1"
#define MULTIARCH "aarch64-linux-gnu"
#else
#error Unsupported Linux worker architecture
#endif

// A program of this machine is linked to its glibc. These are single files, so no other library of the machine shows.
static const char *const libraries[] = {
#define EVERYWHERE(name) "/lib/" MULTIARCH "/" name, "/usr/lib/" MULTIARCH "/" name, "/lib64/" name, "/usr/lib64/" name, "/lib/" name, "/usr/lib/" name
    EVERYWHERE("libc.so.6"), EVERYWHERE("libm.so.6"), EVERYWHERE("libgcc_s.so.1"),
    EVERYWHERE("libdl.so.2"), EVERYWHERE("libpthread.so.0"), EVERYWHERE("librt.so.1"), EVERYWHERE("libutil.so.1"),
};
enum { LIBRARIES = sizeof(libraries) / sizeof(libraries[0]) };

static void restrict_files(void) {
    const uint64_t read_tree = LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR;
    const uint64_t regular = LANDLOCK_ACCESS_FS_WRITE_FILE | LANDLOCK_ACCESS_FS_TRUNCATE |
        LANDLOCK_ACCESS_FS_REMOVE_FILE | LANDLOCK_ACCESS_FS_MAKE_REG;
    const uint64_t write_tree = regular | LANDLOCK_ACCESS_FS_REMOVE_DIR | LANDLOCK_ACCESS_FS_MAKE_DIR |
        LANDLOCK_ACCESS_FS_MAKE_SYM | LANDLOCK_ACCESS_FS_REFER;
    // Version 3 is the first that keeps a program from truncating files.
    const struct landlock_ruleset_attr policy = {.handled_access_fs = (LANDLOCK_ACCESS_FS_TRUNCATE << 1) - 1};
    int fd = syscall(SYS_landlock_create_ruleset, &policy, sizeof(policy), 0);
    if (fd < 0) fail("landlock_create_ruleset");
    for (int i = 0; i < count; i++) {
        const struct grant *g = &grants[i];
        uint64_t rights = g->file ? LANDLOCK_ACCESS_FS_READ_FILE : read_tree;
        if (g->rights & EXEC) rights |= LANDLOCK_ACCESS_FS_EXECUTE;
        if (g->rights & WRITE) rights |= g->file ? LANDLOCK_ACCESS_FS_WRITE_FILE | LANDLOCK_ACCESS_FS_TRUNCATE :
            g->rights & REGULAR ? regular : write_tree;
        struct landlock_path_beneath_attr rule = {.allowed_access = rights, .parent_fd = open(g->path, O_PATH | O_CLOEXEC)};
        if (rule.parent_fd < 0 || syscall(SYS_landlock_add_rule, fd, LANDLOCK_RULE_PATH_BENEATH, &rule, 0) || close(rule.parent_fd))
            fail(g->path);
    }
    if (syscall(SYS_landlock_restrict_self, fd, 0) || close(fd)) fail("landlock_restrict_self");
}

#define ALLOW(call) \
    BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_##call, 0, 1), \
    BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW)
#define REFUSE(number) BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (number))
#define ARGUMENT(i) BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, args) + 8 * (i))
#define IOCTL(number) BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, number, 0, 1), BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW)

// No list names a socket to elsewhere, a mount, a namespace, a trace, a key, or a ring of requests, which would go
// around this filter. A change of a file's mode, owner or times is not among what Landlock sees, but the mounts do.
static void restrict_calls(int forks) {
    const uint32_t spaces = 0x7E020000;
    struct sock_filter filter[] = {
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, arch)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, HOST_ARCH, 1, 0),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr)),
        ALLOW(read), ALLOW(write), ALLOW(readv), ALLOW(writev), ALLOW(pread64), ALLOW(pwrite64), ALLOW(preadv), ALLOW(pwritev),
        ALLOW(preadv2), ALLOW(pwritev2), ALLOW(openat), ALLOW(openat2), ALLOW(close), ALLOW(close_range), ALLOW(lseek),
        ALLOW(fstat), ALLOW(newfstatat), ALLOW(statx), ALLOW(statfs), ALLOW(fstatfs), ALLOW(faccessat), ALLOW(faccessat2),
        ALLOW(readlinkat), ALLOW(getcwd), ALLOW(chdir), ALLOW(fchdir), ALLOW(getdents64), ALLOW(mkdirat), ALLOW(unlinkat),
        ALLOW(renameat), ALLOW(renameat2), ALLOW(linkat), ALLOW(symlinkat), ALLOW(truncate), ALLOW(ftruncate), ALLOW(fallocate),
        ALLOW(fsync), ALLOW(fdatasync), ALLOW(fadvise64), ALLOW(copy_file_range), ALLOW(sendfile), ALLOW(flock), ALLOW(fcntl),
        ALLOW(dup), ALLOW(dup3), ALLOW(pipe2), ALLOW(umask), ALLOW(fchmod), ALLOW(fchmodat), ALLOW(utimensat),
        ALLOW(ppoll), ALLOW(pselect6), ALLOW(epoll_create1), ALLOW(epoll_ctl), ALLOW(epoll_pwait), ALLOW(eventfd2),
        ALLOW(mmap), ALLOW(munmap), ALLOW(mprotect), ALLOW(mremap), ALLOW(madvise), ALLOW(msync), ALLOW(brk), ALLOW(membarrier),
        ALLOW(futex), ALLOW(set_robust_list), ALLOW(get_robust_list), ALLOW(set_tid_address), ALLOW(rseq), ALLOW(sched_yield),
        ALLOW(sched_getaffinity), ALLOW(sched_getparam), ALLOW(sched_getscheduler), ALLOW(exit), ALLOW(exit_group), ALLOW(execve),
        ALLOW(wait4), ALLOW(waitid), ALLOW(restart_syscall), ALLOW(rt_sigaction), ALLOW(rt_sigprocmask), ALLOW(rt_sigreturn),
        ALLOW(rt_sigpending), ALLOW(rt_sigsuspend), ALLOW(rt_sigtimedwait), ALLOW(sigaltstack), ALLOW(nanosleep),
        ALLOW(clock_nanosleep), ALLOW(clock_gettime), ALLOW(clock_getres), ALLOW(gettimeofday), ALLOW(times), ALLOW(getrusage),
        ALLOW(prlimit64), ALLOW(getpid), ALLOW(getppid), ALLOW(gettid), ALLOW(getpgid), ALLOW(getsid), ALLOW(getuid), ALLOW(geteuid),
        ALLOW(getgid), ALLOW(getegid), ALLOW(getresuid), ALLOW(getresgid), ALLOW(getgroups), ALLOW(uname), ALLOW(sysinfo),
        ALLOW(getcpu), ALLOW(getrandom), ALLOW(prctl),
        // It has process numbers of its own.
        ALLOW(kill), ALLOW(tkill), ALLOW(tgkill), ALLOW(pidfd_open), ALLOW(pidfd_send_signal),
#ifdef __x86_64__
        ALLOW(open), ALLOW(creat), ALLOW(stat), ALLOW(lstat), ALLOW(access), ALLOW(readlink), ALLOW(getdents), ALLOW(mkdir),
        ALLOW(rmdir), ALLOW(unlink), ALLOW(rename), ALLOW(link), ALLOW(symlink), ALLOW(chmod), ALLOW(dup2), ALLOW(pipe), ALLOW(poll),
        ALLOW(select), ALLOW(epoll_wait), ALLOW(getpgrp), ALLOW(time), ALLOW(getrlimit), ALLOW(arch_prctl), ALLOW(alarm),
#endif
        // Its flags are in memory, where no filter sees them, and libc knows how to do without it.
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_clone3, 0, 1), REFUSE(ENOSYS),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_clone, 0, 6), ARGUMENT(0),
        BPF_JUMP(BPF_JMP | BPF_JSET | BPF_K, spaces, 3, 0),
        BPF_JUMP(BPF_JMP | BPF_JSET | BPF_K, CLONE_THREAD, 1, 0),
        BPF_JUMP(BPF_JMP | BPF_JA, forks ? 0 : 1, 0, 0),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW), REFUSE(EPERM),
#ifdef __x86_64__
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_vfork, 0, 1), BPF_STMT(BPF_RET | BPF_K, forks ? SECCOMP_RET_ALLOW : SECCOMP_RET_ERRNO | EPERM),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_fork, 0, 1), BPF_STMT(BPF_RET | BPF_K, forks ? SECCOMP_RET_ALLOW : SECCOMP_RET_ERRNO | EPERM),
#endif
        // Between a process and the one it starts. The namespace has no other end for it.
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_socketpair, 0, 4), ARGUMENT(0),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, 1, 0, 1), BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW), REFUSE(EPERM),
        ALLOW(recvfrom), ALLOW(sendto), ALLOW(recvmsg), ALLOW(sendmsg),
        // Close on exec, blocking, how much there is to read, and whether it is a terminal.
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_ioctl, 1, 0), REFUSE(EPERM), ARGUMENT(1),
        IOCTL(0x5451), IOCTL(0x5450), IOCTL(0x5421), IOCTL(0x541B), IOCTL(0x5401), IOCTL(0x5413), REFUSE(ENOTTY),
    };
    struct sock_fprog prog = {sizeof(filter) / sizeof(filter[0]), filter};
    if (syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, 0, &prog)) fail("seccomp");
}

static void become(int argc, char **argv, const struct options *o, int roots) {
    static char *none[] = {NULL};
    environ = none;
    int last = roots;
    for (; last < argc && !(o->tool && !strcmp(argv[last], "--")); last++) {
        // The loader reads this environment, so it must not carry loader variables.
        if (!strncmp(argv[last], "LD_", 3) || putenv(argv[last])) _exit(68);
    }
    if (!o->tool && (setenv("CARGO_MANIFEST_DIR", o->source, 1) || setenv("OUT_DIR", o->out, 1))) _exit(68);
    if (o->private && setenv("BLAZE_TOOLS", o->private, 1)) _exit(68);
    if (o->tool && last == argc) _exit(64);
    char *alone[] = {argv[1], NULL};
    char **args = o->tool ? argv + last : alone;
    args[0] = argv[1];
    restrict_calls(o->tool || o->shims);
    execv(argv[1], args);
    perror(argv[1]);
    _exit(69);
}

// The first process of the namespace. When it ends, all others do.
static void guest(int argc, char **argv, const struct options *o, const char *root, uid_t user, gid_t group, int status) {
    if (prctl(PR_SET_PDEATHSIG, SIGKILL)) fail("parent");
    if (dup3(status, STATUS, O_CLOEXEC) < 0 && status != STATUS) fail("status");
    if (syscall(SYS_close_range, STATUS + 1u, ~0u, 0)) fail("close_range");
    // The same user on every machine, and not 0, for which exec has rules of its own.
    char line[64];
    snprintf(line, sizeof(line), "1000 %u 1\n", user);
    mapping("/proc/self/uid_map", line);
    mapping("/proc/self/setgroups", "deny");
    snprintf(line, sizeof(line), "1000 %u 1\n", group);
    mapping("/proc/self/gid_map", line);
    if (sethostname("blaze", 5)) fail("sethostname");
    if (mount(NULL, "/", NULL, MS_REC | MS_PRIVATE, NULL)) fail("private mounts");
    if (mount("tmpfs", root, "tmpfs", MS_NODEV | MS_NOSUID, "size=4M,mode=0755")) fail("tmpfs");
    grants = calloc((size_t)argc + LIBRARIES + 16, sizeof(*grants));
    if (!grants) fail("grants");
    int roots = o->first;
    for (struct stat is; roots < argc && argv[roots][0] == '/'; roots++) {
        if (stat(argv[roots], &is)) fail(argv[roots]);
        bind(root, argv[roots], !S_ISDIR(is.st_mode), READ);
    }
    bind(root, o->source, 0, READ);
    bind(root, o->out, 0, READ | WRITE);
    if (o->tool) bind(root, o->cache, 0, READ | WRITE);
    if (o->shims) {
        char *ask;
        if (asprintf(&ask, "%s/ask", o->private) < 0) fail("ask");
        bind(root, o->shims, 0, READ | EXEC);
        bind(root, o->private, 0, READ);
        bind(root, ask, 0, READ | WRITE | REGULAR);
    }
    bind(root, o->image, 1, READ | EXEC);
    if (o->library) bind(root, o->library, 1, READ | EXEC);
    bind(root, "/dev/null", 1, READ | WRITE | DEVICE);
    if (!o->tool) {
        bind(root, LOADER, 1, READ | EXEC);
        for (int i = 0; i < LIBRARIES; i++) bind(root, libraries[i], 1, READ | EXEC | OPTIONAL);
    }
    // Zig asks it for its own path. No grant names it, so nothing in it can be opened.
    char proc[PATH_MAX];
    snprintf(proc, sizeof(proc), "%s/proc", root);
    if (mkdir(proc, 0755) || mount("proc", proc, "proc", MS_NODEV | MS_NOSUID | MS_NOEXEC, NULL)) fail("proc");
    if (mount(NULL, root, NULL, MS_REMOUNT | MS_BIND | MS_RDONLY | MS_NODEV | MS_NOSUID, NULL)) fail("read-only root");
    if (chroot(root) || chdir("/") || chdir(o->cwd)) fail(o->cwd);

    const struct bounds *b = o->tool ? &TOOL : &PROGRAM;
    limit(RLIMIT_CORE, 0, 0);
    limit(RLIMIT_CPU, b->cpu, b->cpu + 1);
    limit(RLIMIT_FSIZE, b->file, b->file);
    limit(RLIMIT_NOFILE, b->files, b->files);
    limit(RLIMIT_NPROC, 1024, 1024);
    if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)) fail("no_new_privs");
    struct __user_cap_header_struct header = {_LINUX_CAPABILITY_VERSION_3, 0};
    struct __user_cap_data_struct caps[_LINUX_CAPABILITY_U32S_3] = {0};
    if (syscall(SYS_capset, &header, caps)) fail("capset");
    restrict_files();

    pid_t program = fork();
    if (program < 0) fail("fork");
    if (program == 0) become(argc, argv, o, roots);
    for (int ended;;) {
        pid_t pid = waitpid(-1, &ended, 0);
        if (pid < 0 && errno != EINTR) fail("waitpid");
        if (pid != program) continue;
        if (write(STATUS, &ended, sizeof(ended)) != sizeof(ended)) fail("status");
        _exit(0);
    }
}

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000ull + (uint64_t)t.tv_nsec;
}

// The memory and the number of what is below pid. A process that ends meanwhile counts as nothing.
static void below(pid_t pid, int depth, uint64_t *memory, int *processes) {
    char path[96];
    snprintf(path, sizeof(path), "/proc/%d/statm", pid);
    FILE *f = fopen(path, "re");
    unsigned long size, resident;
    if (f && fscanf(f, "%lu %lu", &size, &resident) == 2) *memory += (uint64_t)resident * (uint64_t)sysconf(_SC_PAGESIZE);
    if (f) fclose(f);
    ++*processes;
    if (depth > 2 * OWN) return;
    snprintf(path, sizeof(path), "/proc/%d/task", pid);
    DIR *dir = opendir(path);
    if (!dir) return;
    for (struct dirent *e; (e = readdir(dir));) {
        if (e->d_name[0] == '.') continue;
        snprintf(path, sizeof(path), "/proc/%d/task/%.20s/children", pid, e->d_name);
        if (!(f = fopen(path, "re"))) continue;
        for (int child; fscanf(f, "%d", &child) == 1;) below(child, depth + 1, memory, processes);
        fclose(f);
    }
    closedir(dir);
}

// The driver takes a request away once its answer is there. A half-written one has no such name yet.
static int asking(const char *ask) {
    DIR *dir = opendir(ask);
    if (!dir) return 0;
    int found = 0;
    for (struct dirent *e; !found && (e = readdir(dir));) {
        const size_t n = strlen(e->d_name);
        found = n > 5 && !strcmp(e->d_name + n - 5, ".json");
    }
    closedir(dir);
    return found;
}

// The clock and the kill are outside the namespace.
static int supervise(pid_t pid, pid_t parent, const struct options *o, int status, int *gone) {
    const struct bounds *b = o->tool ? &TOOL : &PROGRAM;
    char ask[PATH_MAX];
    if (o->private && snprintf(ask, sizeof(ask), "%s/ask", o->private) >= (int)sizeof(ask)) return 71;
    struct pollfd child = {.fd = syscall(SYS_pidfd_open, pid, 0), .events = POLLIN};
    if (child.fd < 0) return 71;
    const uint64_t start = now();
    uint64_t before = start, waited = 0;
    for (;;) {
        int own, ended;
        const pid_t result = waitpid(pid, &own, WNOHANG);
        *gone = result == pid;
        if (result == pid) {
            // Without it the guest never started, and said why.
            if (read(status, &ended, sizeof(ended)) != sizeof(ended)) return 71;
            // A tool that a signal ended said nothing about its input. Limits end it that way.
            if (o->tool && !WIFEXITED(ended)) return 77;
            if (WIFSIGNALED(ended) && WTERMSIG(ended) == SIGXCPU) return 73;
            if (WIFSIGNALED(ended)) fprintf(stderr, "\nended by signal %d (%s)\n", WTERMSIG(ended), strsignal(WTERMSIG(ended)));
            return WIFEXITED(ended) && WEXITSTATUS(ended) == 0 ? 0 : 72;
        }
        if (result < 0 || getppid() != parent) return 71;
        const uint64_t at = now();
        if (o->private && asking(ask)) waited += at - before;
        before = at;
        if (at - start - waited > b->wall || at - start > b->all) return 73;
        uint64_t memory = 0;
        int processes = -1;
        below(pid, 0, &memory, &processes);
        if (processes > OWN) return 76;
        if (memory > b->memory) return 74;
        if (poll(&child, 1, 2) < 0 && errno != EINTR) return 71;
    }
}

int main(int argc, char **argv) {
    struct options o;
    if (argc < 5 || !parse(argc, argv, &o)) return 64;
    const pid_t parent = getppid();
    const uid_t user = getuid();
    const gid_t group = getgid();
    int input = open("/dev/null", O_RDONLY | O_CLOEXEC), status[2];
    if (input < 0 || dup2(input, STDIN_FILENO) < 0 || pipe2(status, O_CLOEXEC)) fail("streams");
    char root[] = "/tmp/blaze-worker-XXXXXX";
    if (!mkdtemp(root)) fail("mkdtemp");
    const long flags = CLONE_NEWUSER | CLONE_NEWNS | CLONE_NEWNET | CLONE_NEWIPC | CLONE_NEWUTS | CLONE_NEWPID | SIGCHLD;
    const pid_t pid = syscall(SYS_clone, flags, 0, 0, 0, 0);
    if (pid == 0) guest(argc, argv, &o, root, user, group, status[1]);
    int code = 71, gone = 0;
    if (pid < 0) fprintf(stderr, "confinement: this system lets no user make a namespace: %s\n", strerror(errno));
    else {
        close(status[1]);
        code = supervise(pid, parent, &o, status[0], &gone);
        // Its end is the end of every process below it.
        if (!gone) {
            kill(pid, SIGKILL);
            waitpid(pid, NULL, 0);
        }
    }
    if (rmdir(root)) fail("rmdir");
    return code;
}
