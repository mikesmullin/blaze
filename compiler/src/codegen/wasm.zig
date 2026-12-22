//! WebAssembly for wasm32-unknown-unknown.
const module = @import("wasm/module.zig");
pub const CompiledModule = module.CompiledModule;
pub const Export = module.Export;
pub const Fault = module.Fault;
pub const compile = module.compile;
