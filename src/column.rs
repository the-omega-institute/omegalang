//! Rust and Verus use the same SSA definitions for both consumers.
#[path = "ir.rs"]
pub mod ir;
#[path = "syntax.rs"]
pub mod syntax;
#[path = "backend.rs"]
pub mod backend;
pub use self::{backend::*, ir::*, syntax::*};
