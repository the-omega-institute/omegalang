//! Rust and Verus use the same SSA definitions for both consumers.
#[path = "ir.rs"]
pub mod ir;
#[path = "syntax.rs"]
pub mod syntax;
#[path = "backend.rs"]
pub mod backend;
#[path = "delivery.rs"]
mod delivery;
#[path = "generated_control.rs"]
mod generated_control;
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
        spec fn retains_witnesses() -> bool;
    }

    impl SourceTrace for MemorySink {
        spec fn received(&self) -> Seq<(usize,Vec<u8>)> { self.files@ }
        spec fn retains_witnesses() -> bool { true }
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

    // One ordered table accounts for every byte stream in either output mode.
    #[verifier::prophetic]
    pub closed spec fn completed_source(exports: Seq<Compiled>, genesis: Seq<u8>, tactic: Seq<u8>,
        files: Seq<(usize,Vec<u8>)>, module: bool) -> bool {
        exists|fs: &[Compiled], p: Templates, t: Templates|
            fs@ == exports && #[trigger] source_sequence(fs,p,t,genesis,tactic,files,module)
    }

    #[verifier::prophetic]
    #[verifier::opaque]
    spec fn delivered(exports: Seq<Compiled>, genesis: Seq<u8>, tactic: Seq<u8>, files: SourceFiles) -> bool {
        completed_source(exports,genesis,tactic,files@,true)
    }

    pub open spec fn prepared_source(before: Seq<Compiled>, after: Seq<Compiled>) -> bool {
        &&& before.len() == after.len()
        &&& forall|i:int| 0 <= i < before.len() ==>
            #[trigger] after[i] == (Function { witness:after[i].witness, ..before[i] })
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

// The external preparation host borrows the original table and returns only
// optional witnesses, in declaration order. An empty list keeps every witness.
pub(crate) trait SourcePreparation: SourceHost {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires fs.len() > 0,
        ensures r.is_ok() ==> {
            &&& final(self).received() == old(self).received()
            &&& Self::retains_witnesses() ==> r.unwrap().len() == 0
        },
    ))]
    fn prepare_source(&mut self, plan: &OutputPlan, fs: &[Compiled])
        -> Result<Vec<Option<Vec<u64>>>,TranslationError>;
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

impl SourcePreparation for MemorySink {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.is_ok(),))]
    fn prepare_source(&mut self, _: &OutputPlan, _: &[Compiled])
        -> Result<Vec<Option<Vec<u64>>>,TranslationError>
    {
        // Every bootstrap definition supplies its own witness. The proof
        // writer validates it in the same declaration order as the CLI.
        Ok(Vec::new())
    }
}
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires kind <= 8,
    ensures r == match kind {
        1 => if state[0] { 0u64 } else { 1u64 },
        2 => if state[1] { 0u64 } else { 2u64 },
        3 => if state[2] || !value { 0u64 } else { 3u64 },
        4 => if count.is_none() { 9u64 } else if count.unwrap() < 1000 { 10u64 } else { 4u64 },
        7 | 8 => if state[3] { 0u64 } else { kind },
        _ => kind,
    },
))]
pub(crate) fn option_step(kind: u64, state: [bool;4], value: bool, count: Option<usize>) -> u64 {
    generated_control::omega_option_step([
        kind, state[0] as u64, state[1] as u64, state[2] as u64, state[3] as u64,
        value as u64, count.is_some() as u64, count.unwrap_or(0) as u64,
    ]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires left <= total,
    ensures r.0 == if total == 0 { 0int } else if total != size { 1 }
        else if left == 0 { 0 } else if present { 2 } else { 3 },
        r.0 >= 2 ==> r.1 + 1 == left && r.1 < size,
        r.0 < 2 ==> r.1 == 0,
))]
pub(crate) fn witness_step(size: usize, total: usize, left: usize, present: bool) -> (u64,usize) {
    let [action,slot] = generated_control::omega_replace_witness([
        size as u64, total as u64, left as u64, present as u64,
    ]).1;
    (action,slot as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires files <= 5, count <= 2,
    ensures r.is_some() == (count > 0 && files + count <= 5),
        r.is_some() ==> {
            let (next,first,second) = r.unwrap();
            &&& next == files + count && first == files
            &&& second == if count == 2 { Some((files+1) as usize) } else { None }
        },
))]
pub(crate) fn receipt_slots(files: usize, count: usize) -> Option<(usize,usize,Option<usize>)> {
    let [ok,next,first,second] = generated_control::omega_receipt([files as u64,count as u64]).1;
    if ok == 0 { return None; }
    let extra = if second == 0 { None } else { Some(second as usize) };
    Some((next as usize,first as usize,extra))
}


#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> prepared_source(old(fs)@,final(fs)@),
        r.is_err() || replacements.len() == 0 ==> final(fs)@ == old(fs)@,
        r.is_ok() && replacements.len() > 0 ==> {
            &&& replacements.len() == old(fs).len()
            &&& forall|i:int| 0 <= i < replacements.len() ==>
                #[trigger] final(fs)@[i].witness ==
                    replacements@[i].unwrap_or(old(fs)@[i].witness)
        },
))]
fn apply_witnesses(fs: &mut Vec<Compiled>, mut replacements: Vec<Option<Vec<u64>>>)
    -> Result<(),TranslationError>
{
    let total = replacements.len();
    let (first,_) = witness_step(fs.len(),total,total,false);
    match first {
        0 => return Ok(()),
        1 => return Err(TranslationError::Receipt),
        _ => (),
    }
    #[cfg(verus_keep_ghost)]
    let original: Ghost<Seq<Option<Vec<u64>>>> = verus_exec_expr!(Ghost(replacements@));
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            replacements.len() <= fs.len(),
            total == fs.len(),
            verus_proof_expr!(prepared_source(old(fs)@,fs@)),
            verus_proof_expr!(original@.len() == fs.len()),
            verus_proof_expr!(replacements@ == original@.take(replacements.len() as int)),
            verus_proof_expr!(forall|i:int| 0 <= i < replacements.len()
                ==> #[trigger] fs@[i] == old(fs)@[i]),
            verus_proof_expr!(forall|i:int| replacements.len() <= i < fs.len()
                ==> #[trigger] fs@[i].witness == original@[i].unwrap_or(old(fs)@[i].witness)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::ensures([
            verus_proof_expr!(prepared_source(old(fs)@,fs@)),
            verus_proof_expr!(forall|i:int| 0 <= i < fs.len()
                ==> #[trigger] fs@[i].witness == original@[i].unwrap_or(old(fs)@[i].witness)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(replacements.len());
        let present = match replacements.last() { Some(v) => v.is_some(), None => false };
        let (action,slot) = witness_step(fs.len(),total,replacements.len(),present);
        if action == 0 { break; }
        let replacement = replacements.pop().unwrap();
        match action {
            2 => fs[slot].witness = replacement.unwrap(),
            3 => (),
            _ => return Err(TranslationError::Receipt),
        }
    }
    Ok(())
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
            let (next,first,second) = receipt_slots(files,receipt.count).ok_or(TranslationError::Receipt)?;
            slots[first] = receipt.first as u64;
            if let Some(i) = second { slots[i] = receipt.second as u64; }
            files = next;
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct SourceMode {
    pub module: bool,
    pub finite: bool,
    pub replay: bool,
}

// Run the same source-to-text transaction for the isolated bootstrap and
// the full compiler. The host owns the table on failure as well as success,
// so diagnostics can use the exact definition that the writer rejected.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires words.valid(), old(fs).len() == 0, old(host).received().len() == 0,
    ensures r.is_ok() ==> final(fs).len() > 0,
        r.is_ok() ==> prepared_source(final(ordered)@,final(fs)@),
        r.is_ok() && H::retains_witnesses() ==> final(fs)@ == final(ordered)@,
        r.is_ok() ==> r.unwrap().module == mode.module,
        r.is_ok() ==> completed_source(final(fs)@,genesis@,tactic@,final(host).received(),mode.module),
))]
pub(crate) fn translate_into<D: Diagnostics,H: SourcePreparation>(src: &str, words: &Vocabulary,
    diag: D, mode: SourceMode, genesis: &[u8], tactic: &[u8], fs: &mut Vec<Compiled>, host: &mut H,
    #[cfg(verus_keep_ghost)] ordered: &mut Ghost<Seq<Compiled>>,
) -> Result<OutputPlan,TranslationError> {
    let mut phase = 0u64;
    let mut plan: Option<OutputPlan> = None;
    let mut prepared = false;
    let mut written = false;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            phase <= 4,
            verus_proof_expr!(words.valid()),
            verus_proof_expr!((fs.len() > 0) == (phase >= 1)),
            plan.is_some() == (phase >= 2),
            prepared == (phase >= 3), written == (phase == 4),
            verus_proof_expr!(phase >= 1 ==> prepared_source(ordered@,fs@)),
            verus_proof_expr!(phase >= 1 && (!prepared || H::retains_witnesses()) ==> fs@ == ordered@),
            verus_proof_expr!(plan.is_some() ==> plan.unwrap().module == mode.module),
            verus_proof_expr!(!written ==> host.received().len() == 0),
            verus_proof_expr!(written ==> completed_source(fs@,genesis@,tactic@,host.received(),mode.module)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::ensures([
            fs.len() > 0,
            verus_proof_expr!(prepared_source(ordered@,fs@)),
            verus_proof_expr!(H::retains_witnesses() ==> fs@ == ordered@),
            verus_proof_expr!(plan.is_some() && plan.unwrap().module == mode.module),
            verus_proof_expr!(completed_source(fs@,genesis@,tactic@,host.received(),mode.module)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(4-phase);
        let ready = bundle_ready(!fs.is_empty(),plan.is_some(),prepared,written);
        let next = bundle_stage(phase,ready);
        match next {
            1 if fs.is_empty() => {
                *fs = match compile_source(src,words,diag,#[cfg(verus_keep_ghost)] ordered) {
                    Ok(table) => table,
                    Err(e) => return Err(TranslationError::Parse(e)),
                };
            }
            2 if !fs.is_empty() && plan.is_none() => {
                plan = match outputs(mode.module,mode.finite,mode.replay,fs.len()) {
                    Some(p) => Some(p),
                    None => return Err(TranslationError::Storage("USAGE: replay requires --finite and one function".to_owned())),
                };
            }
            3 if !prepared && !fs.is_empty() => {
                let Some(p) = plan.as_ref() else { return Err(TranslationError::Receipt); };
                let replacements = host.prepare_source(p,fs)?;
                apply_witnesses(fs,replacements)?;
                prepared = true;
            }
            4 if prepared && !written && !fs.is_empty() => {
                let Some(plan) = plan.as_ref() else { return Err(TranslationError::Receipt); };
                let p = proof_templates();
                let t = rust_templates();
                plan.produce(fs,&p,&t,genesis,tactic,host)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(completed_source(fs@,genesis@,tactic@,host.received(),mode.module))
                        by { reveal(completed_source); }
                }
                written = true;
            }
            5 if written => break,
            _ => return Err(TranslationError::Receipt),
        }
        phase = next;
    }
    match plan {
        Some(p) => Ok(p),
        None => Err(TranslationError::Receipt),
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
    let mut functions = Vec::new();
    let mut host = MemorySink { files: Vec::with_capacity(5) };
    translate_into(src,words,diag,SourceMode { module:true, finite:false, replay:false },
        genesis,tactic,&mut functions,&mut host,#[cfg(verus_keep_ghost)] ordered)?;
    #[cfg(verus_keep_ghost)]
    proof! { reveal(delivered); }
    Ok(host.files)
}
