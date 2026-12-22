//! Rust and Verus use the same SSA definitions for both consumers.
#[path = "ir.rs"]
pub mod ir;
#[path = "syntax.rs"]
pub mod syntax;
#[path = "backend.rs"]
pub mod backend;
pub use self::{backend::*, ir::*, syntax::*};

// Both hosts use the same file names for the slots selected by outputs.
pub const OUTPUTS: [&str; 10] = [
    "replay",
    "finite",
    "module.rs",
    "driver.rs",
    "target.mm0",
    "proof.mm1",
    "proof.mmb",
    "impl.rs",
    "native",
    "report.json",
];
