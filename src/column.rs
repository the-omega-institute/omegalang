//! Rust and Verus use the same SSA definitions for both consumers.
#[path = "ir.rs"]
pub mod ir;
#[path = "syntax.rs"]
pub mod syntax;
#[path = "backend.rs"]
pub mod backend;
#[path = "delivery.rs"]
mod delivery;
#[path = "generated_program.rs"]
mod generated_program;
pub use self::{backend::*, delivery::*, ir::*, syntax::*};


#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Debug)]
pub(crate) enum TranslationError {
    Parse(String),
    Proof(UnitError),
    Layout(usize, (usize,usize,bool)),
    Capacity(usize),
}

pub const OUTPUT_BYTES: usize = 4096 * 2048;
pub(crate) type SourceFiles = Vec<(usize, Vec<u8>)>;

pub(crate) enum SourceOutput {
    Proof(ProofFiles, (Vec<u8>, Vec<u8>)),
    Rust(usize, Vec<u8>),
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn source_rendered(fs: &[BackendFunction], t: Templates, mode: RustFile, bytes: Seq<u8>) -> bool {
        finished(file_order(fs,mode),true,fs.len(),file_effect(fs,mode,t),seq![],bytes)
    }

    // One ordered table must account for all five byte streams. In particular
    // the driver cannot assign ordinals using a second enumeration of names.
    #[verifier::prophetic]
    #[verifier::opaque]
    spec fn translation(fs: &[BackendFunction], exports: Seq<Compiled>, p: Templates, t: Templates,
                         genesis: Seq<u8>, tactic: Seq<u8>, files: SourceFiles) -> bool {
        &&& 0 < fs.len() == exports.len()
        &&& files.len() == 5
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

    impl OutputPlan {
        closed spec fn writer_at(&self, at: usize) -> Option<Writer> {
            if at == 4 { None } else { self.writers[at as int] }
        }
    }
}

impl OutputPlan {
    // Produce one complete output before the host requests another writer.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires *old(at) <= 4,
            forall|i:int| 0 <= i < fs.len() ==> #[trigger] fs[i].from_definition(fs[i].source),
            match self.writer_at(*old(at)) {
                Some(Writer::Rust(slot,_)) => slot < 10 && valid_functions(fs),
                _ => true,
            },
        ensures match (self.writer_at(*old(at)),r) {
            (None,Ok(None)) => *final(at) == *old(at),
            (Some(Writer::Proof(slots)),Ok(Some(SourceOutput::Proof(got,(mm0,mm1))))) =>
                got == slots && *final(at) == *old(at)+1 && valid_functions(fs)
                    && complete_proofs(p@,fs,genesis@,tactic@,mm0@,mm1@),
            (Some(Writer::Rust(slot,mode)),Ok(Some(SourceOutput::Rust(got,bytes)))) =>
                got == slot && *final(at) == *old(at)+1 && bytes.len() <= OUTPUT_BYTES
                    && source_rendered(fs,t@,mode,bytes@),
            (Some(Writer::Proof(_)),Err(TranslationError::Proof(_))) => *final(at) == *old(at),
            (Some(Writer::Rust(slot,_)),Err(TranslationError::Layout(got,_))) |
            (Some(Writer::Rust(slot,_)),Err(TranslationError::Capacity(got))) =>
                got == slot && *final(at) == *old(at),
            _ => false,
        },
    ))]
    pub(crate) fn render_next(&self, at: &mut usize, fs: &[BackendFunction<'_>],
        p: &ProofTemplates, t: &RustTemplates, genesis: &[u8], tactic: &[u8])
        -> Result<Option<SourceOutput>,TranslationError>
    {
        let mut cursor = *at;
        let output = match self.next_writer(&mut cursor) {
            Some(Writer::Proof(slots)) => {
                #[cfg(verus_keep_ghost)]
                let mut log = verus_exec_expr!(Ghost(Seq::empty()));
                match write_proofs(p,genesis,tactic,fs,#[cfg(verus_keep_ghost)] &mut log) {
                    Ok(pair) => SourceOutput::Proof(slots,pair),
                    Err(e) => return Err(TranslationError::Proof(e)),
                }
            }
            Some(Writer::Rust(slot,mode)) => {
                let mut bytes = Vec::new();
                if let Err(e) = write_file(&mut bytes,t,fs,mode) {
                    return Err(TranslationError::Layout(slot,e));
                }
                if byte_space(1,0,bytes.len()) != 1 {
                    return Err(TranslationError::Capacity(slot));
                }
                SourceOutput::Rust(slot,bytes)
            }
            None => return Ok(None),
        };
        *at = cursor;
        Ok(Some(output))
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
    let plan = outputs(true,false,false,fs.len()).unwrap();
    let mut at = 0;
    let p = proof_templates();
    let t = rust_templates();
    let mut files: SourceFiles = Vec::with_capacity(5);
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            at <= 4,
            verus_proof_expr!(0 < fs.len() == ordered@.len()),
            verus_proof_expr!(forall|i:int| 0 <= i < fs.len() ==> #[trigger] fs[i].from_definition(&ordered@[i])),
            verus_proof_expr!(forall|i:int| 0 <= i < 129 ==> #[trigger] proof_column(p@,i) && generated_at(t@,i)),
            verus_proof_expr!(forall|i:int| 0 <= i < fs.len() ==> #[trigger] fs[i].from_definition(fs[i].source)),
            verus_proof_expr!(at >= 1 ==> valid_functions(fs)),
            verus_proof_expr!(plan.writers[0] == Some(Writer::Proof(ProofFiles { target:4, script:5, certificate:6 }))),
            verus_proof_expr!(plan.writers[1] == Some(Writer::Rust(2usize,RustFile::Module))),
            verus_proof_expr!(plan.writers[2] == Some(Writer::Rust(3usize,RustFile::Driver))),
            verus_proof_expr!(plan.writers[3] == Some(Writer::Rust(7usize,RustFile::Program))),
            verus_proof_expr!(files.len() == if at == 0 { 0int } else { at + 1 }),
            verus_proof_expr!(at >= 1 ==> files[0].0 == 4 && files[1].0 == 5
                && complete_proofs(p@,fs,genesis@,tactic@,files[0].1@,files[1].1@)),
            verus_proof_expr!(at >= 2 ==> files[2].0 == 2 && source_rendered(fs,t@,RustFile::Module,files[2].1@)),
            verus_proof_expr!(at >= 3 ==> files[3].0 == 3 && source_rendered(fs,t@,RustFile::Driver,files[3].1@)),
            verus_proof_expr!(at >= 4 ==> files[4].0 == 7 && source_rendered(fs,t@,RustFile::Program,files[4].1@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(4-at);
        match plan.render_next(&mut at,fs,&p,&t,genesis,tactic)? {
            Some(SourceOutput::Proof(slots,(mm0,mm1))) => {
                #[cfg(verus_keep_ghost)]
                proof! { assert(files.len() == 0 && at == 1); }
                #[cfg(verus_keep_ghost)]
                let target: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(mm0@));
                #[cfg(verus_keep_ghost)]
                let proof: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(mm1@));
                files.push((slots.target,mm0));
                files.push((slots.script,mm1));
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(files[0].1@ == target@ && files[1].1@ == proof@);
                    assert(complete_proofs(p@,fs,genesis@,tactic@,target@,proof@));
                }
            }
            Some(SourceOutput::Rust(slot,bytes)) => {
                #[cfg(verus_keep_ghost)]
                let before: Ghost<Seq<(usize,Vec<u8>)>> = verus_exec_expr!(Ghost(files@));
                #[cfg(verus_keep_ghost)]
                proof! { assert(complete_proofs(p@,fs,genesis@,tactic@,before@[0].1@,before@[1].1@)); }
                files.push((slot,bytes));
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(ext_equal(files@.take(before@.len() as int),before@));
                    assert(files[0] == before@[0] && files[1] == before@[1]);
                }
            }
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(translation(fs,ordered@,p@,t@,genesis@,tactic@,files)) by { reveal(translation); }
                    assert(delivered(ordered@,genesis@,tactic@,files)) by { reveal(delivered); }
                }
                return Ok(files);
            }
        }
    }
}
