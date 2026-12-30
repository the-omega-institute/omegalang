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
    Storage(String),
    Receipt,
}

pub const OUTPUT_BYTES: usize = 4096 * 2048;
pub(crate) type SourceFiles = Vec<(usize, Vec<u8>)>;

pub(crate) enum SourceOutput {
    Proof(ProofFiles, (Vec<u8>, Vec<u8>)),
    Rust(usize, Vec<u8>),
}

pub(crate) struct MemorySink {
    files: SourceFiles,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl SourceOutput {
        spec fn files(self) -> Seq<(usize,Vec<u8>)> {
            match self {
                Self::Proof(slots,(mm0,mm1)) => seq![(slots.target,mm0),(slots.script,mm1)],
                Self::Rust(slot,bytes) => seq![(slot,bytes)],
            }
        }

        spec fn receipt(self) -> WriterReceipt {
            match self {
                Self::Proof(slots,_) => WriterReceipt { first: slots.target, second: slots.script, count: 2 },
                Self::Rust(slot,_) => WriterReceipt { first: slot, second: 0, count: 1 },
            }
        }
    }

    pub(crate) trait SourceTrace {
        spec fn received(&self) -> Seq<(usize,Vec<u8>)>;
    }

    impl SourceTrace for MemorySink {
        spec fn received(&self) -> Seq<(usize,Vec<u8>)> { self.files@ }
    }

    pub open spec fn source_rendered(fs: &[Compiled], t: Templates, mode: RustFile, bytes: Seq<u8>) -> bool {
        finished(file_order(fs,mode),true,fs.len(),file_effect(fs,mode,t),seq![],bytes)
    }

    #[verifier::prophetic]
    spec fn source_sequence(fs: &[Compiled], p: Templates, t: Templates,
        genesis: Seq<u8>, tactic: Seq<u8>, files: Seq<(usize,Vec<u8>)>, module: bool) -> bool {
        &&& 0 < fs.len()
        &&& files.len() == if module { 5int } else { 3int }
        &&& forall|i:int| 0 <= i < 129 ==> #[trigger] proof_column(p,i) && generated_at(t,i)
        &&& files[0].0 == 4 && files[1].0 == 5
        &&& complete_proofs(p,fs,genesis,tactic,files[0].1@,files[1].1@)
        &&& if module {
            &&& files[2].0 == 2 && source_rendered(fs,t,RustFile::Module,files[2].1@)
            &&& files[3].0 == 3 && source_rendered(fs,t,RustFile::Driver,files[3].1@)
            &&& files[4].0 == 7 && source_rendered(fs,t,RustFile::Program,files[4].1@)
        } else { files[2].0 == 7 && source_rendered(fs,t,RustFile::Program,files[2].1@) }
    }

    // One ordered table must account for all five byte streams. In particular
    // the driver cannot assign ordinals using a second enumeration of names.
    #[verifier::prophetic]
    #[verifier::opaque]
    spec fn translation(fs: &[Compiled], exports: Seq<Compiled>, p: Templates, t: Templates,
                         genesis: Seq<u8>, tactic: Seq<u8>, files: SourceFiles) -> bool {
        fs@ == exports && source_sequence(fs,p,t,genesis,tactic,files@,true)
    }

    #[verifier::prophetic]
    #[verifier::opaque]
    spec fn delivered(exports: Seq<Compiled>, genesis: Seq<u8>, tactic: Seq<u8>, files: SourceFiles) -> bool {
        exists|fs: &[Compiled], p: Templates, t: Templates|
            #[trigger] translation(fs,exports,p,t,genesis,tactic,files)
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) trait SourceTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> SourceTrace for T {}

pub(crate) trait SourceHost: SourceTrace {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> r.unwrap() == output.receipt()
            && final(self).received() == old(self).received() + output.files(),
    ))]
    fn receive(&mut self, output: SourceOutput) -> Result<WriterReceipt,TranslationError>;
}

impl SourceHost for MemorySink {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok(),
    ))]
    fn receive(&mut self, output: SourceOutput) -> Result<WriterReceipt,TranslationError> {
        match output {
            SourceOutput::Proof(slots,(mm0,mm1)) => {
                self.files.push((slots.target,mm0));
                self.files.push((slots.script,mm1));
                Ok(WriterReceipt { first: slots.target, second: slots.script, count: 2 })
            }
            SourceOutput::Rust(slot,bytes) => {
                self.files.push((slot,bytes));
                Ok(WriterReceipt { first: slot, second: 0, count: 1 })
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (at == (if module { 4int } else { 2 })
        && files == (if module { 5int } else { 3 })
        && slots[0] == 4 && slots[1] == 5
        && (if module { slots[2] == 2 && slots[3] == 3 && slots[4] == 7 }
            else { slots[2] == 7 && slots[3] == 0 && slots[4] == 0 })),
))]
pub(crate) fn delivery_end(module: bool, at: usize, files: usize, slots: [u64;5]) -> bool {
    syntax::generated_procedure::omega_delivery_end([
        module as u64,at as u64,files as u64,
        slots[0],slots[1],slots[2],slots[3],slots[4],
    ]).1[0] == 1
}

impl OutputPlan {
    #[cfg(test)]
    pub(crate) fn render_at(&self, at: usize, fs: &[Compiled],
        p: &ProofTemplates, t: &RustTemplates, genesis: &[u8], tactic: &[u8])
        -> Result<Option<SourceOutput>,TranslationError>
    {
        self.writer_at(at).map(|writer| writer.render(fs,p,t,genesis,tactic)).transpose()
    }
}

impl Writer {
    // Rendering leaves the request in place until the host stores its output.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires match self {
                Writer::Rust(slot,_) => slot < 10 && valid_functions(fs),
                _ => true,
            },
        ensures match (self,r) {
            (Writer::Proof(slots),Ok(SourceOutput::Proof(got,(mm0,mm1)))) =>
                got == slots && valid_functions(fs)
                    && complete_proofs(p@,fs,genesis@,tactic@,mm0@,mm1@),
            (Writer::Rust(slot,mode),Ok(SourceOutput::Rust(got,bytes))) =>
                got == slot && bytes.len() <= OUTPUT_BYTES
                    && source_rendered(fs,t@,mode,bytes@),
            (Writer::Proof(_),Err(TranslationError::Proof(_))) => true,
            (Writer::Rust(slot,_),Err(TranslationError::Layout(got,_))) |
            (Writer::Rust(slot,_),Err(TranslationError::Capacity(got))) =>
                got == slot,
            _ => false,
        },
    ))]
    fn render(self, fs: &[Compiled],
        p: &ProofTemplates, t: &RustTemplates, genesis: &[u8], tactic: &[u8])
        -> Result<SourceOutput,TranslationError>
    {
        let output = match self {
            Writer::Proof(slots) => {
                #[cfg(verus_keep_ghost)]
                let mut log = verus_exec_expr!(Ghost(Seq::empty()));
                match write_proofs(p,genesis,tactic,fs,#[cfg(verus_keep_ghost)] &mut log) {
                    Ok(pair) => SourceOutput::Proof(slots,pair),
                    Err(e) => return Err(TranslationError::Proof(e)),
                }
            }
            Writer::Rust(slot,mode) => {
                let mut bytes = Vec::new();
                if let Err(e) = write_file(&mut bytes,t,fs,mode) {
                    return Err(TranslationError::Layout(slot,e));
                }
                if byte_space(1,0,bytes.len()) != 1 {
                    return Err(TranslationError::Capacity(slot));
                }
                SourceOutput::Rust(slot,bytes)
            }
        };
        Ok(output)
    }
}

impl OutputPlan {
    // Both consumers follow this walk. The host owns storage and can reject
    // the proof pair before any Rust writer is called.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires 0 < fs.len(), old(host).received().len() == 0,
            forall|i:int| 0 <= i < 129 ==> #[trigger] proof_column(p@,i) && generated_at(t@,i),
        ensures r.is_ok() ==> source_sequence(fs,p@,t@,genesis@,tactic@,final(host).received(),self.module),
    ))]
    pub(crate) fn produce<H: SourceHost>(&self, fs: &[Compiled], p: &ProofTemplates,
        t: &RustTemplates, genesis: &[u8], tactic: &[u8], host: &mut H)
        -> Result<(),TranslationError>
    {
        let (mut at,mut files) = (0,0);
        let mut slots = [0u64;5];
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(at <= if self.module { 4usize } else { 2usize }),
                verus_proof_expr!(0 < fs.len()),
                verus_proof_expr!(forall|i:int| 0 <= i < 129 ==> #[trigger] proof_column(p@,i) && generated_at(t@,i)),
                verus_proof_expr!(at >= 1 ==> valid_functions(fs)),
                verus_proof_expr!(host.received().len() == if at == 0 { 0int } else { at + 1 }),
                verus_proof_expr!(files == host.received().len()),
                verus_proof_expr!(files <= 5 && forall|i:int| files <= i < 5 ==> #[trigger] slots[i] == 0),
                verus_proof_expr!(forall|i:int| 0 <= i < files ==> #[trigger] slots[i] == host.received()[i].0),
                verus_proof_expr!(at >= 1 ==> host.received()[0].0 == 4 && host.received()[1].0 == 5
                    && complete_proofs(p@,fs,genesis@,tactic@,host.received()[0].1@,host.received()[1].1@)),
                verus_proof_expr!(at >= 2 ==> if self.module {
                    host.received()[2].0 == 2 && source_rendered(fs,t@,RustFile::Module,host.received()[2].1@)
                } else { host.received()[2].0 == 7 && source_rendered(fs,t@,RustFile::Program,host.received()[2].1@) }),
                verus_proof_expr!(at >= 3 ==> host.received()[3].0 == 3 && source_rendered(fs,t@,RustFile::Driver,host.received()[3].1@)),
                verus_proof_expr!(at >= 4 ==> host.received()[4].0 == 7 && source_rendered(fs,t@,RustFile::Program,host.received()[4].1@)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(4-at);
            let Some(writer) = self.writer_at(at) else {
                return if delivery_end(self.module,at,files,slots) {
                    Ok(())
                } else {
                    Err(TranslationError::Receipt)
                };
            };
            let output = writer.render(fs,p,t,genesis,tactic)?;
            #[cfg(verus_keep_ghost)]
            let before: Ghost<Seq<(usize,Vec<u8>)>> = verus_exec_expr!(Ghost(host.received()));
            #[cfg(verus_keep_ghost)]
            let rendered: Ghost<SourceOutput> = verus_exec_expr!(Ghost(output));
            let receipt = host.receive(output)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                let after = host.received();
                assert(ext_equal(after.take(before@.len() as int),before@));
                if at == 0 {
                    assert(after[0] == rendered@.files()[0] && after[1] == rendered@.files()[1]);
                } else {
                    assert(after[0] == before@[0] && after[1] == before@[1]);
                    assert(after[at as int + 1] == rendered@.files()[0]);
                }
            }
            if !writer.accept(&mut at,receipt) { return Err(TranslationError::Receipt); }
            slots[files] = receipt.first as u64;
            if receipt.count == 2 {
                slots[files + 1] = receipt.second as u64;
            }
            files += receipt.count;
        }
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
    let fs = functions.as_slice();
    let plan = outputs(true,false,false,fs.len()).unwrap();
    let p = proof_templates();
    let t = rust_templates();
    let mut host = MemorySink { files: Vec::with_capacity(5) };
    plan.produce(fs,&p,&t,genesis,tactic,&mut host)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(translation(fs,ordered@,p@,t@,genesis@,tactic@,host.files)) by { reveal(translation); }
        assert(delivered(ordered@,genesis@,tactic@,host.files)) by { reveal(delivered); }
    }
    Ok(host.files)
}
