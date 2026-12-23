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

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Debug)]
pub(crate) enum TranslationError {
    Parse(String),
    Proof(UnitError),
    Layout(usize, (usize,usize,bool)),
}

pub(crate) type SourceFiles = [(usize, Vec<u8>); 5];

#[cfg(verus_keep_ghost)]
verus! {
    spec fn source_rendered(fs: &[BackendFunction], t: Templates, mode: RustFile, bytes: Seq<u8>) -> bool {
        finished(file_order(fs,mode),true,fs.len(),file_effect(fs,mode,t),seq![],bytes)
    }

    // One ordered table must account for all five byte streams. In particular
    // the driver cannot assign ordinals using a second enumeration of names.
    #[verifier::prophetic]
    #[verifier::opaque]
    spec fn translation(fs: &[BackendFunction], exports: Seq<Compiled>, p: Templates, t: Templates,
                         genesis: Seq<u8>, tactic: Seq<u8>, files: SourceFiles) -> bool {
        &&& 0 < fs.len() == exports.len()
        &&& forall|i:int| 0 <= i < fs.len() ==> #[trigger] fs[i].from_definition(&exports[i])
        &&& forall|i:int| 0 <= i < 129 ==> #[trigger] proof_column(p,i) && generated_at(t,i)
        &&& files[0].0 == 4 && files[1].0 == 5
        &&& complete_proofs(p,fs,genesis,tactic,files[0].1@,files[1].1@)
        &&& files[2].0 == 2 && source_rendered(fs,t,RustFile::Module,files[2].1@)
        &&& files[3].0 == 3 && source_rendered(fs,t,RustFile::Driver,files[3].1@)
        &&& files[4].0 == 7 && source_rendered(fs,t,RustFile::Program,files[4].1@)
    }

    #[verifier::prophetic]
    #[verifier::opaque]
    spec fn delivered(exports: Seq<Compiled>, genesis: Seq<u8>, tactic: Seq<u8>, files: SourceFiles) -> bool {
        exists|fs: &[BackendFunction], p: Templates, t: Templates|
            #[trigger] translation(fs,exports,p,t,genesis,tactic,files)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid_functions(fs), slot < 10, mode <= 2,
    ensures r.is_ok() ==> r.unwrap().0 == slot &&
        source_rendered(fs,t@,match mode {
            0 => RustFile::Program, 1 => RustFile::Module, _ => RustFile::Driver,
        },r.unwrap().1@),
))]
fn source_file(fs: &[BackendFunction<'_>], t: &RustTemplates, slot: u64, mode: u64)
    -> Result<(usize,Vec<u8>),TranslationError>
{
    let mut bytes = Vec::new();
    match write_file(&mut bytes,t,fs,rust_mode(mode)) {
        Ok(()) => Ok((slot as usize,bytes)),
        Err(e) => Err(TranslationError::Layout(slot as usize,e)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires words.valid(),
    ensures r.is_ok() ==> delivered(final(ordered)@,genesis@,tactic@,r.unwrap()),
))]
pub(crate) fn translate_module<D: Diagnostics>(src: &str, words: &Vocabulary, diag: D,
    genesis: &[u8], tactic: &[u8], #[cfg(verus_keep_ghost)] ordered: &mut Ghost<Seq<Compiled>>)
    -> Result<SourceFiles,TranslationError>
{
    let functions = match compile_source(src,words,diag,#[cfg(verus_keep_ghost)] ordered) {
        Ok(table) => table,
        Err(e) => return Err(TranslationError::Parse(e)),
    };
    let units = backend_functions(&functions);
    let fs = units.as_slice();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i:int| 0 <= i < fs.len() implies #[trigger] fs[i].from_definition(fs[i].source) by {
            assert(units@[i].from_definition(&functions@[i]));
        }
        assert forall|i:int| 0 <= i < fs.len() implies #[trigger] fs[i].from_definition(&ordered@[i]) by {
            assert(units@[i].from_definition(&functions@[i]));
        }
    }
    let [spec,script,a,ma,b,mb,c,mc] =
        generated_emit::omega_source_files([functions.len() as u64]).1;
    let p = proof_templates();
    #[cfg(verus_keep_ghost)]
    let mut log = verus_exec_expr!(Ghost(Seq::empty()));
    let (mm0,mm1) = match write_proofs(&p,genesis,tactic,fs,#[cfg(verus_keep_ghost)] &mut log) {
        Ok(pair) => pair,
        Err(e) => return Err(TranslationError::Proof(e)),
    };
    let t = rust_templates();
    let files = [
        (spec as usize,mm0), (script as usize,mm1),
        source_file(fs,&t,a,ma)?, source_file(fs,&t,b,mb)?, source_file(fs,&t,c,mc)?,
    ];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(translation(fs,ordered@,p@,t@,genesis@,tactic@,files)) by { reveal(translation); }
        assert(delivered(ordered@,genesis@,tactic@,files)) by { reveal(delivered); }
    }
    Ok(files)
}
