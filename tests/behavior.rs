#[rustfmt::skip]
#[path="../src/column.rs"]
mod column;
#[path = "../src/emit.rs"]
mod emit;
#[path = "../src/finite.rs"]
mod finite;
use column::GateHost;
#[path = "../src/front.rs"]
mod front;
#[path = "../src/limits.rs"]
mod limits;
#[path = "../src/native.rs"]
mod native;
#[path = "../src/proof.rs"]
mod proof;
#[path = "../src/scout.rs"]
#[allow(dead_code)] // Tests inject the command boundary.
mod scout;
type Result<T> = std::result::Result<T, String>;
const FIRE: &str = include_str!("../examples/fire.omega");
const ADD: &str = include_str!("../examples/workspace.omega");

#[test]
fn finite_bundle_requires_each_actual_preceding_artifact() {
    use column::BundleHost;
    for (phase,expected) in [0,1,3,7,15].into_iter().enumerate() {
        for ready in 0..=16 {
            assert_eq!(column::bundle_stage(phase as u64,ready),
                if ready == expected { phase as u64 + 1 } else { 0 });
        }
    }
    struct Host {
        calls: Vec<u64>,
        fail: u64,
    }
    impl Host {
        fn record(&mut self, stage: u64) -> Result<()> {
            self.calls.push(stage);
            if self.fail == stage { Err("failed".into()) } else { Ok(()) }
        }
    }
    impl BundleHost for Host {
        type Lowered = u64;
        type Roots = u64;
        type Circuit = u64;
        type Proof = u64;
        type Output = [u64;4];

        fn lower(&mut self) -> Result<u64> { self.record(1)?; Ok(10) }
        fn roots(&mut self, built: &u64) -> u64 {
            self.record(2).unwrap();
            assert_eq!(*built,10);
            20
        }
        fn circuit(&mut self, built: &mut u64, roots: &mut u64) -> Result<u64> {
            self.record(3)?;
            assert_eq!((*built,*roots),(10,20));
            *built = 11;
            *roots = 21;
            Ok(31)
        }
        fn certificate(&mut self, built: &u64, roots: &u64) -> Result<u64> {
            self.record(4)?;
            assert_eq!((*built,*roots),(11,21));
            Ok(42)
        }
        fn deliver(&mut self, built: u64, roots: u64, graph: u64, proof: u64) -> [u64;4] {
            self.record(5).unwrap();
            [built,roots,graph,proof]
        }
    }
    for fail in [0,1,3,4] {
        let mut host = Host { calls: Vec::new(), fail };
        let result = column::construct_bundle(&mut host,"invalid plan");
        if fail == 0 {
            assert_eq!(result.unwrap(),[11,21,31,42]);
            assert_eq!(host.calls,vec![1,2,3,4,5]);
        } else {
            assert_eq!(result.unwrap_err(),"failed");
            assert_eq!(host.calls,(1..=fail).collect::<Vec<_>>());
        }
    }
}

#[test]
fn visibility_precedes_callee_shape_for_short_and_qualified_names() {
    use column::call_request;
    let program = front::parse(include_str!("../bootstrap/program.omega")).unwrap();
    let rule = program.iter().find(|f| f.name == "call").unwrap();
    let circuit = finite::encode(rule).unwrap();
    let compare = |slot,range: column::CallRange,path,stage,reply,fallback,action,index| {
        let words = [slot as u64,range.first as u64,range.limit as u64,path as u64,
            stage,reply as u64,fallback as u64];
        assert_eq!(call_request(slot,range,path,stage,reply,fallback), (action,index));
        assert_eq!(circuit.observe(&words).unwrap(), (true,vec![action,index as u64]));
        let phase = match action { 5 => 1, 3 => 2, 4 => 3, _ => 0 };
        assert_eq!(column::resolution(true,action), phase);
    };
    let edges = [0, 1, 2, 3, 4095, 4096, 4097, usize::MAX];
    for first in edges {
        for limit in edges {
            for slot in edges {
                for (path, exact) in [(0,false), (0,true), (1,false), (1,true),
                                      (3,true), (4096,false), (usize::MAX,true)] {
                    let range = column::CallRange { first, limit };
                    let present = first <= limit && limit <= 4096 && slot != 0 && slot <= limit;
                    for (looped, fallback) in [(false,0), (true,0), (false,3), (true,1)] {
                        let start = if first <= limit && (1..=4096).contains(&limit) &&
                            (path != 0 || first != limit) { 5 } else { 0 };
                        assert_eq!(call_request(0,range,path,0,false,0), (start,0));
                        if start == 0 { continue; }
                        let found = if !present { 0 } else if path > 0 { 3 }
                            else if slot > first { 4 } else { 0 };
                        assert_eq!(call_request(slot,range,path,1,false,0),
                            (found, if found == 0 { 0 } else { slot-1 }));
                        if found == 3 {
                            assert_eq!(call_request(slot,range,path,2,exact,0),
                                if exact { (4,slot-1) } else { (0,0) });
                            if !exact { continue; }
                        } else if found != 4 { continue; }
                        assert_eq!(call_request(slot,range,path,3,looped,fallback),
                            (if looped || fallback != 0 { 2 } else { 1 },0));
                    }
                }
            }
        }
    }
    let empty = column::CallRange { first: 2, limit: 2 };
    let range = column::CallRange { first: 2, limit: 4 };
    compare(0,empty,0,0,false,0,0,0);
    compare(0,empty,3,0,false,0,5,0);
    compare(0,range,0,0,false,0,5,0);
    compare(2,range,0,1,false,0,0,0);
    compare(3,range,0,1,false,0,4,2);
    compare(4,range,3,1,false,0,3,3);
    compare(4,range,3,2,false,0,0,0);
    compare(4,range,3,2,true,0,4,3);
    compare(4,range,3,3,false,0,1,0);
    compare(4,range,3,3,true,0,2,0);
    compare(4,range,3,3,false,1,2,0);
}

const LOCAL_DEBIT: &str = "fn debit(x:U64,y:U64)->(bool,U64) witness(x=5,y=2)
        requires x<=9 && y<=9
        ensures result.0==true ==> (x>=y && result.1==x-y)
        ensures result.0==false ==> (exists i in 0..1 => x<y) && result.1==x
        { if x>=y {let v=x-y; return (true,v);} else {let v=x; return (false,v);} }";

#[test]
fn block_locals_are_private_to_each_return() {
    let src = LOCAL_DEBIT;
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    for x in 0..=9 {
        for y in 0..=9 {
            let expected = if x >= y { (true, vec![x-y]) } else { (false, vec![x]) };
            assert_eq!(native::interpret(&f, &[x,y]).unwrap(), expected);
            assert_eq!(circuit.observe(&[x,y]).unwrap(), expected);
        }
    }
    for (from, to, error) in [
        ("let v=x;", "", "TYPE_ERROR: unbound v"),
        ("false,v", "true,v", r#"PARSE_ERROR: expected false, got "true""#),
        ("false,v", "false v", r#"PARSE_ERROR: expected ,, got "v""#),
        ("true,v)", "true,v", r#"PARSE_ERROR: expected ), got ";""#),
    ] {
        assert_eq!(front::parse(&src.replace(from,to)).err().unwrap(), error);
    }
}

#[test]
fn contract_result_sources_hold_for_distinct_register_orders() {
    use front::Atom::Param;
    let src = "fn order(a:U64,b:U64)->(bool,Reg[2]) witness(a=1,b=2)
        requires a<=3 && b<=3
        ensures result.0==true ==> (a<=b && result.1==[a,b])
        ensures result.0==false ==> (exists i in 0..1 => result.1[0]<a) && result.1==[b,a]
        { if a<=b {return (true,[a,b]);} else {return (false,[b,a]);} }";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(f.result,[Param(0),Param(1)]);
    assert_eq!(f.fallback,[Param(1),Param(0)]);
    assert_eq!(f.post,[(Param(0),Param(0)),(Param(1),Param(1))]);
    assert_eq!(f.otherwise,[(Param(1),Param(1)),(Param(0),Param(0))]);
    proof::validate(&f).unwrap();
    let bundle = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&bundle.ocirc,&bundle.witness,&bundle.lrat).unwrap();
    for a in 0..=3u64 {
        for b in 0..=3u64 {
            let expected = (a<=b,vec![a.min(b),a.max(b)]);
            assert_eq!(native::interpret(&f,&[a,b]).unwrap(),expected);
            assert_eq!(bundle.observe(&[a,b]).unwrap(),expected);
        }
    }
    for wrong in [src.replace("==[a,b]","==[b,a]"),src.replace("==[b,a]","==[a,b]")] {
        assert!(proof::validate(&front::parse(&wrong).unwrap()[0]).is_err());
    }
}

#[test]
fn contract_reads_switch_once_and_keep_the_first_error() {
    use front::Atom::{Param, Temp};
    let source = "fn before(a:U64)->U64 witness(a=1) requires a<=3 ensures result==a {return a;}
        fn debit(a:U64,b:U64)->(bool,U64) witness(a=3,b=1) requires a<=3 && b<=3
            ensures result.0==true ==> (a>=b && result.1==a-b)
            ensures result.0==false ==> (exists i in 0..1 => result.1<b) && result.1==a
            {if a>=b {return (true,a-b);} else {return (false,a);}}
        fn after(b:U64)->U64 witness(b=2) requires b<=3 ensures result==b {return b;}";
    let functions = front::parse(source).unwrap();
    let [before, debit, after] = functions.as_slice() else { panic!() };
    for f in &functions {
        proof::validate(f).unwrap();
    }
    for f in [before,after] {
        assert_eq!(f.result, [Param(0)]);
        assert!(f.fallback.is_empty() && f.otherwise.is_empty());
    }
    assert_eq!(debit.result, [Temp(0)]);
    assert_eq!(debit.fallback, [Param(0)]);
    assert_eq!(debit.otherwise, [(Param(0), Param(0))]);
    let bad_success = source.replace("a>=b &&", "b>=a &&").replace("result.1<b", "missing<b");
    let bad_failure = source.replace("result.1<b", "b<result.1").replace("==a\n", "==missing\n");
    assert_eq!(front::parse(&bad_success).unwrap_err(), "PROOF_GAP: success guard differs from contract");
    assert_eq!(front::parse(&bad_failure).unwrap_err(), "PROOF_GAP: failure guard differs from contract");
    for bad in [source.replace("==a-b", "==b"), source.replace("==a\n", "==b\n")] {
        assert!(proof::validate(&front::parse(&bad).unwrap()[1]).is_err());
    }
}

#[test]
fn let_and_return_keep_the_evaluated_parameter_in_each_slot() {
    use front::Atom::Param;
    for (ty, contract, returned, slots) in [
        ("U64", "x", "t", vec![Param(1)]),
        ("Reg[2]", "[x,x]", "[x,t]", vec![Param(0), Param(1)]),
    ] {
        let src = format!("fn relay(x:U64,y:U64)->{ty} witness(x=2,y=9) requires x<=3
            ensures result=={contract} {{let t=y;return {returned};}}");
        let f = front::parse(&src).unwrap().remove(0);
        assert_eq!(f.result, slots);
        assert_eq!(f.post.last(), Some(&(Param(1),Param(0))));
        assert_eq!(proof::validate(&f).unwrap_err(),
            "PROOF_GAP: SSA expression differs from postcondition");

        let fixed = front::parse(&src.replace("let t=y","let t=x")).unwrap().remove(0);
        proof::validate(&fixed).unwrap();
        assert_eq!(fixed.result, vec![Param(0); slots.len()]);
        let expected = (true,vec![2; slots.len()]);
        assert_eq!(native::interpret(&fixed,&[2,9]).unwrap(),expected);
        assert_eq!(finite::encode(&fixed).unwrap().observe(&[2,9]).unwrap(),expected);
    }
}

#[test]
fn block_restores_parameters_across_interleaved_local_names() {
    use front::Atom::{Param, Temp};
    let src = "fn debit(z:U64,b:U64)->(bool,U64) witness(z=5,b=2)
        requires z<=9 && b<=9
        ensures result.0==true ==> (z>=b && result.1==z-b)
        ensures result.0==false ==> (exists i in 0..1 => result.1<b) && result.1==z
        { if z>=b {let aa=z;let zz=b;let m=aa-zz;return (true,m);}
          else {let m=z;let aa=m;let zz=aa;return (false,zz);} }";
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    assert_eq!(f.result, [Temp(0)]);
    assert_eq!(f.fallback, [Param(0)]);
    assert_eq!(f.otherwise, [(Param(0), Param(0))]);
    let c = finite::encode(&f).unwrap();
    for z in 0..=9 {
        for b in 0..=9 {
            let expected = if z >= b { (true, vec![z-b]) } else { (false, vec![z]) };
            assert_eq!(native::interpret(&f,&[z,b]).unwrap(),expected);
            assert_eq!(c.observe(&[z,b]).unwrap(),expected);
        }
    }
    for (from,to,error) in [
        ("let m=z;","","TYPE_ERROR: unbound m"),
        ("==z-b","==m","TYPE_ERROR: unbound m"),
        ("result.1<b","aa<b","TYPE_ERROR: unbound aa"),
        ("let m=aa-zz;","let b=aa-zz;","TYPE_ERROR: reassignment"),
    ] {
        assert_eq!(front::parse(&src.replace(from,to)).unwrap_err(),error);
    }
}

#[test]
fn statement_errors_stop_at_the_first_bad_mark() {
    let head = "fn f(x:U64)->U64 witness(x=1) requires x<=1 ensures result==x {";
    for (tail, expected) in [
        ("let", "unexpected end of file"),
        ("let ordered", r#"expected =, got """#),
        ("let ordered+select(x<=0,x,x); return ordered;}", r#"expected =, got "+""#),
        ("let result+missing; return missing;}", "invalid identifier result"),
        ("let 3+missing", "invalid identifier 3"),
        ("let a=x", r#"expected ;, got """#),
        ("return x;", r#"expected }, got """#),
        ("return x; +", r#"expected }, got "+""#),
    ] {
        assert_eq!(front::parse(&format!("{head}{tail}")).unwrap_err(),
            format!("PARSE_ERROR: {expected}"), "{tail}");
    }
    for (tail, expected) in [
        ("let x=missing}", "TYPE_ERROR: unbound missing"),
        ("let x=x}", "TYPE_ERROR: reassignment"),
        ("let y=x}", r#"PARSE_ERROR: expected ;, got "}""#),
    ] {
        assert_eq!(front::parse(&format!("{head}{tail}")).unwrap_err(), expected, "{tail}");
    }

    let template = "@instantiate(B=[8]) fn<const B:usize> copy(x:Nat[B])->Nat[B]
        witness(x=1) requires x<=1 ensures result==x {let Bx=x;return Bx;}";
    let f = front::parse(template).unwrap().remove(0);
    assert_eq!(f.result, [front::Atom::Param(0)]);
    assert_eq!(front::parse(&template.replace("Bx=x", "B+missing")).unwrap_err(),
        "TYPE_ERROR: cannot shadow width parameter B (copy B=8)");
}

#[test]
fn both_return_flags_check_their_complete_surrounding_tokens() {
    for flag in ["true","false"] {
        let original = format!("return ({flag},v);}}");
        let (before,after) = LOCAL_DEBIT.split_once(&original).unwrap();
        let words = ["return","(",flag,",","v",")",";","}"];
        for i in [0,1,2,3,5,6,7] {
            let prefix = format!("{before}{} ",words[..i].join(" "));
            for (got,source) in [
                ("",prefix.clone()),
                ("typo",format!("{prefix}typo {}{after}",words[i+1..].join(" "))),
            ] {
                assert_eq!(front::parse(&source).unwrap_err(),
                    format!("PARSE_ERROR: expected {}, got {got:?}",words[i]), "{source}");
            }
        }
    }
}

#[test]
fn local_errors_precede_the_saved_group_close_and_contract_suffix() {
    let source = "fn debit(x:U64,y:U64)->(bool,U64)
        witness(x=5,y=2) requires ((x<=9) && (y<=9))
        ensures result.0==true ==> ((x>=y) && (result.1==x-y))
        ensures result.0==false ==> ((exists i in 0..1 => result.1<y)) && ((result.1==x))
        {if (x>=y) {let a=x; let z=a-y; return (true,z);}
         else {let a=x; let z=a; return (false,z);}}
        fn keep(y:U64)->U64 witness(y=6) requires y<=6 ensures result==y {let z=y; return z;}";
    let functions = front::parse(source).unwrap();
    let [debit, keep] = functions.as_slice() else { panic!() };
    for f in &functions {
        proof::validate(f).unwrap();
    }
    assert_eq!(native::interpret(debit, &[5,2]).unwrap(), (true, vec![3]));
    assert_eq!(native::interpret(debit, &[2,5]).unwrap(), (false, vec![2]));
    assert_eq!(native::interpret(keep, &[6]).unwrap(), (true, vec![6]));

    let close = source.replace("==x))", "==x) tail)");
    for (line, error) in [
        ("let a=missing", "TYPE_ERROR: unbound missing"),
        ("let a=a", "TYPE_ERROR: reassignment"),
        ("let z=a", r#"PARSE_ERROR: expected ;, got "return""#),
        ("let z=a;", r#"PARSE_ERROR: expected ), got "tail""#),
    ] {
        assert_eq!(front::parse(&close.replace("let z=a;", line)).unwrap_err(), error);
    }
    assert_eq!(front::parse(&source.replace("==x))", "==x)) tail")).unwrap_err(),
        "PROOF_GAP: unsupported contract or unmatched expression");
}

#[test]
fn block_checks_rhs_before_binding_and_then_checks_terminator() {
    let plan = front::parse(include_str!("../bootstrap/delivery.omega")).unwrap();
    let commit = finite::encode(plan.iter().find(|f| f.name == "statement_commit").unwrap()).unwrap();
    for bind in 0..=1 {
        for lookup in 0..=2 {
            for trailer in 0..=2 {
                let expected = match (bind, lookup, trailer) {
                    (1,0,_) => 1,
                    (1,2,_) => 0,
                    (_,_,0) => 2,
                    (_,_,2) => 5,
                    (1,1,1) => 3,
                    _ => 4,
                };
                assert_eq!(column::statement_commit(bind,lookup,trailer),expected);
                assert_eq!(commit.observe(&[bind,lookup,trailer]).unwrap(),(true,vec![expected]));
            }
        }
    }

    let head = "fn f(x:U64)->U64 witness(x=3) requires x<=4 ensures result==x {";
    for (stmt, error) in [
        ("let x=missing;", "TYPE_ERROR: unbound missing"),
        ("let copy=copy;", "TYPE_ERROR: unbound copy"),
        ("let x=x", "TYPE_ERROR: reassignment"),
        ("let ordered=x; let ordered=ordered;", "TYPE_ERROR: reassignment"),
        ("let ordered=x; let ordered=missing;", "TYPE_ERROR: unbound missing"),
        ("let ordered=x; let ordered=missing", "TYPE_ERROR: unbound missing"),
        ("let ordered=x; let ordered=ordered", "TYPE_ERROR: reassignment"),
        ("let ordered=x; let next=ordered", r#"PARSE_ERROR: expected ;, got "return""#),
        ("let copy=x", r#"PARSE_ERROR: expected ;, got "return""#),
        ("let result=x;", "PARSE_ERROR: invalid identifier result"),
        ("let copy=x; while x>=1", "PROOF_GAP: loop must be the first statement of a scalar function"),
    ] {
        assert_eq!(front::parse(&format!("{head}{stmt} return x;}}")).err().unwrap(), error);
    }
    let mut src = format!("{head}let m0=x;");
    for i in 1..800 {
        src.push_str(&format!("let m{i}=m{};",i-1));
    }
    src.push_str("return m799;}");
    let f = front::parse(&src).unwrap().remove(0);
    assert_eq!(f.result, [front::Atom::Param(0)]);
    assert!(f.nodes.is_empty());
}

#[test]
fn procedure_keeps_each_body_with_its_own_contract() {
    let source = "fn straight(x:U64)->U64 witness(x=5) requires x<=9 ensures result==x {return x;}
        fn debit(x:U64,y:U64)->(bool,U64) witness(x=5,y=2) requires x<=9 && y<=9
        ensures result.0==true ==> (x>=y && result.1==x-y)
        ensures result.0==false ==> (exists i in 0..1 => result.1<y) && result.1==x
        { if x>=y {return (true,x-y);} else {return (false,x);} }
        fn reduce(x:U64)->U64 witness(x=3) requires x<=4 ensures result==0
        { while x>=1 invariant x<=4 decreases x { x=x-1; } return x; }
        fn next(y:U64)->U64 witness(y=1) requires y<=1 ensures result==y+1 {return y+1;}";
    let fs = front::parse(source).unwrap();
    assert_eq!(fs.len(), 4);
    for f in &fs {
        proof::validate(f).unwrap();
    }
    for x in 0..10u64 {
        assert_eq!(native::interpret(&fs[0], &[x]).unwrap(), (true, vec![x]));
        for y in 0..10 {
            let expected = if x >= y { (true, vec![x - y]) } else { (false, vec![x]) };
            assert_eq!(native::interpret(&fs[1], &[x, y]).unwrap(), expected);
        }
    }
    assert_eq!(fs[2].countdown.as_ref().unwrap().exit, 1);
    assert_eq!(native::interpret(&fs[2], &[4]).unwrap(), (true, vec![0]));
    assert_eq!(native::interpret(&fs[3], &[1]).unwrap(), (true, vec![2]));
}

#[test]
fn function_actions_keep_call_scope_and_isolate_fallback_computation() {
    let source = "fn keep(x:U64)->U64 witness(x=4) requires x<=9 ensures result==x {return x;}
        fn useit(x:U64,y:U64)->(bool,U64) witness(x=5,y=2) requires x<=9 && y<=9
        ensures result.0==true ==> (x>=y && result.1==x)
        ensures result.0==false ==> (exists i in 0..1 => x<y) && result.1==y
        {if x>=y {return (true,keep(x));} else {return (false,y);} }";
    let mut fs = front::parse(source).unwrap();
    let f = fs.pop().unwrap();
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    for x in 0..=9 {
        for y in 0..=9 {
            let expected = (x >= y, vec![x.max(y)]);
            assert_eq!(native::interpret(&f, &[x,y]).unwrap(), expected);
            assert_eq!(circuit.observe(&[x,y]).unwrap(), expected);
        }
    }
    for (from, to, token) in [
        ("(false,y)", "(false,keep(y))", 129),
        ("if x", "if keep(x)", 108),
        ("result.1==x", "result.1==keep(x)", 79),
    ] {
        assert_eq!(front::parse(&source.replace(from,to)).unwrap_err(),
            format!("TYPE_ERROR: no earlier function keep in scope at token {token}"));
    }
    let stale = source.replace("result.1==x","result.1==bad");
    assert_eq!(front::parse(&stale.replace("(false,y)", "(false,y+0)")).unwrap_err(),
        "PROOF_GAP: fallback arithmetic has no execution path");
    let ordinary = format!("{} fn forward(x:U64)->U64 witness(x=3) requires x<=9
        ensures result==keep(x) {{ return keep(x); }}", source.lines().next().unwrap());
    proof::validate(&front::parse(&ordinary).unwrap()[1]).unwrap();
}

#[test]
fn block_calls_follow_the_same_scope_through_locals_and_both_returns() {
    let source = "module math;
        fn keep(x:U64)->U64 witness(x=3) requires x<=9 ensures result==x {return x;}
        module test;
        fn lift(x:U64)->U64 witness(x=4) requires x<=9
            ensures result==math::keep(x) {let a=math::keep(x);return math::keep(a);}
        fn choose(x:U64,y:U64)->(bool,U64) witness(x=5,y=2) requires x<=9 && y<=9
            ensures result.0==true ==> (x>=y && result.1==x)
            ensures result.0==false ==> (exists i in 0..1 => x<y) && result.1==y
            {if x>=y {let a=lift(x);let b=math::keep(a);return (true,lift(b));}
             else {let b=y;return (false,b);} }";
    let fs = front::parse(source).unwrap();
    for f in &fs {
        proof::validate(f).unwrap();
    }
    let graph = finite::encode(&fs[2]).unwrap();
    for x in 0..=9 {
        for y in 0..=9 {
            let expected = (x >= y, vec![x.max(y)]);
            assert_eq!(native::interpret(&fs[2], &[x,y]).unwrap(), expected);
            assert_eq!(graph.observe(&[x,y]).unwrap(), expected);
        }
    }
    for (from, to, name, token) in [
        ("y<=9", "math::keep(y)<=9", "keep", 114),
        ("if x>=y", "if math::keep(x)>=y", "keep", 162),
        ("let b=math::keep(a)", "let b=keep(a)", "keep", 177),
        ("let b=y", "let b=math::keep(y)", "keep", 200),
        ("false,b", "false,lift(b)", "lift", 206),
        ("result.1==x", "result.1==math::keep(x)", "keep", 133),
        ("=> x<y", "=> x<lift(y)", "lift", 152),
        ("result.1==y", "result.1==math::keep(y)", "keep", 159),
    ] {
        assert_eq!(front::parse(&source.replace(from,to)).unwrap_err(),
            format!("TYPE_ERROR: no earlier function {name} in scope at token {token}"));
    }
    // The failed return is read before the saved success equation.
    let both = source.replace("let b=y", "let b=lift(y)")
        .replace("result.1==x", "result.1==math::keep(x)");
    assert_eq!(front::parse(&both).unwrap_err(),
        "TYPE_ERROR: no earlier function lift in scope at token 205");
}

#[test]
fn preconditions_guards_and_saved_clauses_use_the_signature_order() {
    use front::Atom::{Const, Param};
    let src = "fn debit(z:U64,cost:U64)->(bool,U64)
        witness(z=4,cost=1) requires 1<=cost && z<=9
        ensures result.0==true ==> (z>=cost && result.1==z-cost)
        ensures result.0==false ==> (exists i in 0..1 => z<cost) && result.1==z
        {if z>=cost {return (true,z-cost);} else {return (false,z);}}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(f.requires, [(Const(1),Param(1)),(Param(0),Const(9))]);
    assert_eq!(f.guard, [(Param(1),Param(0))]);
    assert_eq!(f.fallback, [Param(0)]);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    for z in 0..=10 {
        for cost in 0..=10 {
            let inputs = [z,cost];
            let actual = native::interpret(&f,&inputs);
            let observed = circuit.observe(&inputs);
            if cost == 0 || z > 9 {
                assert!(actual.is_err() && observed.is_err(), "{inputs:?}");
            } else {
                let want = (z >= cost, vec![z.checked_sub(cost).unwrap_or(z)]);
                assert_eq!(actual.unwrap(),want);
                assert_eq!(observed.unwrap(),want);
            }
        }
    }
}

#[test]
fn guard_extends_the_precondition_prefix_without_evaluating_success_on_failure() {
    let src = "fn take(x:Nat[128],y:Nat[128])->(bool,Nat[128])
        witness(x=[0,1],y=[1,0]) requires y<=y
        ensures result.0==true ==> (x>=y && result.1==x-y)
        ensures result.0==false ==> (exists i in 0..1 => x<y) && result.1==x
        {if x>=y {return (true,x-y);} else {return (false,x);}}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(f.predicate_len, 4);
    assert!(f.nodes.len() > f.predicate_len);
    assert_eq!(column::predicate_end(&f.nodes[..2],0,false),Ok(2));
    assert_eq!(column::predicate_end(&f.nodes[..4],2,true),Ok(4));
    assert_eq!(column::predicate_end(&f.nodes,0,false),Err(2));
    assert_eq!(column::predicate_end(&f.nodes,2,true),Err(3));
    let circuit = finite::encode(&f).unwrap();
    for (input,want) in [
        ([0,1,1,0],(true,vec![u64::MAX,0])),
        ([1,0,0,1],(false,vec![1,0])),
        ([0,1,0,1],(true,vec![0,0])),
    ] {
        assert_eq!(native::interpret(&f,&input).unwrap(),want);
        assert_eq!(circuit.observe(&input).unwrap(),want);
    }
    let changed = src.replace("(false,x)", "(false,x-y)");
    assert_eq!(front::parse(&changed).unwrap_err(),
        "PROOF_GAP: fallback arithmetic has no execution path");
}

#[test]
fn procedure_retries_missing_and_wrong_tokens_on_the_selected_stream() {
    use column::{Cursor, Phase, procedure};
    let bad = front::lex("typo").unwrap();
    // The host reads a placeholder for each semantic request. Keep the
    // fixed words and the beginning of the next definition in place.
    for (first, paired, live, saved, requests) in [
        ("return", false, "value fn", "ensures value", 4),
        ("if", true, "if value { value else { value } fn",
         "ensures result . 0 == true ==> value ensures result . 0 == false ==> ( value ) && value", 8),
        ("while", false, "value fn", "", 1),
    ] {
        let mut plan = procedure(front::lex(first).unwrap()[0].body, paired, 1, false, true);
        let words = front::lex(live).unwrap();
        let contract = front::lex(saved).unwrap();
        let mut body = Cursor { tokens: &words, position: 4096 - words.len() };
        let mut post = Cursor { tokens: &contract, position: 13 };
        let mut seen = 0;
        loop {
            // Both probes must fail at a fixed word. A request or stop
            // succeeds with empty streams and consumes neither stream.
            let mut a = Cursor { tokens: &[], position: body.position };
            let mut b = Cursor { tokens: &[], position: post.position };
            let at = plan.at;
            match plan.next(&mut a, &mut b) {
                Ok(None) => break,
                Ok(Some(phase)) => {
                    assert_ne!(phase, Phase::Matched);
                    assert!(seen < requests);
                    assert_eq!((a.position, b.position), (body.position, post.position));
                    assert_eq!(plan.at, at);
                    assert_eq!(plan.next(&mut body, &mut post), Ok(Some(phase)));
                    assert_eq!(plan.at, at);
                    let before = [body.position,post.position];
                    if !matches!(phase, Phase::Bind | Phase::Finish) {
                        let cursor = if at < plan.code[1] as usize { &mut body } else { &mut post };
                        assert_eq!(cursor.take(1,column::Slot::Span).unwrap()[0].raw, "value");
                    }
                    plan.accept(before,body,post);
                    assert_eq!(plan.at, at+1);
                    seen += 1;
                }
                Err((code, raw)) => {
                    assert_eq!(raw, "");
                    assert_eq!((a.position, b.position), (body.position, post.position));
                    let in_body = body.tokens[0].raw != "fn";
                    let (mut x, mut y) = (body, post);
                    let target = if in_body { &mut x } else { &mut y };
                    assert_eq!(code, target.tokens[0].body);
                    target.tokens = &bad;
                    assert_eq!(plan.next(&mut x, &mut y), Err((code, "typo")));
                    assert_eq!((x.position, y.position), (body.position, post.position));
                    let (i, j) = (body.position, post.position);
                    assert_eq!(plan.next(&mut body, &mut post), Ok(Some(Phase::Matched)));
                    assert_eq!((body.position, post.position),
                        if in_body { (i + 1, j) } else { (i, j + 1) });
                    continue;
                }
            }
        }
        assert_eq!(seen, requests);
        assert_eq!(post.position, 13 + contract.len());
        assert!(post.tokens.is_empty());
        assert_eq!(plan.next(&mut body, &mut post), Ok(None));
        assert_eq!((body.position, body.tokens[0].raw), (4095, "fn"));
    }
}

#[test]
fn procedure_receipts_require_the_selected_stream_and_exact_cursor_effect() {
    for at in [2,11,31,32] {
        for split in [2,11,32] {
            for op in [1,33,40,41,42,43,44,45,46] {
                for before in [[0usize,0],[10,20],[4095,4096],[4096,4095]] {
                    for after in [before,[before[0]+1,before[1]],[before[0],before[1]+1],
                        [before[0]+2,before[1]],[before[0],before[1]+2],
                        [before[0]+1,before[1]+1],[before[0].saturating_sub(1),before[1]],
                        [before[0],before[1].saturating_sub(1)]] {
                        let selected = usize::from(split<=at);
                        let quiet = (selected==0 && op==46) || (selected==1 && op==44);
                        let moved = if op<40 { after[selected]==before[selected]+1 }
                            else if quiet { after[selected]==before[selected] }
                            else { after[selected]>before[selected] };
                        let expected = (after[1-selected]==before[1-selected] && moved).then_some(at+1);
                        assert_eq!(column::procedure_receipt(at,split,op,before,after),expected);
                    }
                }
            }
        }
    }
}

#[test]
fn procedure_reports_the_first_failure_in_execution_order() {
    let pair = "fn debit(x:U64,y:U64)->(bool,U64) witness(x=5,y=2) requires x<=9 && y<=9
        ensures result.0==true ==> (x>=y && result.1==x-y)
        ensures result.0==true ==> (exists i in 0..1 => x<y) && result.1==x
        { if x>=y {return (true,x-y);} else {return (false,x);} }";
    let message = |s: &str| front::parse(s).err().unwrap();
    assert_eq!(message(pair), r#"PARSE_ERROR: expected false, got "true""#);
    assert_eq!(message(&pair.replace("else", "after")), r#"PARSE_ERROR: expected else, got "after""#);
    assert_eq!(message(&pair[..pair.len()-1]), r#"PARSE_ERROR: expected }, got """#);
    assert_eq!(message(&pair.replace("(false,x)", "(false,x+0)")),
        "PROOF_GAP: fallback arithmetic has no execution path");
    let plain = "fn f(x:U64)->Reg[2] requires x<=9 bogus {return x;}";
    assert_eq!(message(plain), "TYPE_ERROR: return shape");
    assert_eq!(message(&plain.replace("return x;", "while x")),
        "PROOF_GAP: countdown needs one scalar input and output");
}

#[test]
fn contract_reads_keep_formals_and_switch_to_a_distinct_fallback() {
    use front::Atom::Param;
    let src = "fn pick(x:U64,y:U64)->(bool,U64) witness(x=5,y=2)
        requires x<=9 && y<=9
        ensures result.0==true ==> (x>=y && result.1==x)
        ensures result.0==false ==> (exists i in 0..1 => x<result.1) && result.1==y
        { if x>=y {let tmp=x; return (true,tmp);} else {let tmp=y; return (false,tmp);} }";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(f.result, [Param(0)]);
    assert_eq!(f.fallback, [Param(1)]);
    assert_eq!(f.post, [(Param(0),Param(0))]);
    assert_eq!(f.otherwise, [(Param(1),Param(1))]);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    for x in 0..=9 {
        for y in 0..=9 {
            let expected = (x >= y, vec![x.max(y)]);
            assert_eq!(native::interpret(&f, &[x,y]).unwrap(), expected);
            assert_eq!(circuit.observe(&[x,y]).unwrap(), expected);
        }
    }
    let error = |from: &str, to: &str| front::parse(&src.replace(from,to)).unwrap_err();
    assert_eq!(error("tmp=y","tmp=x"), "PROOF_GAP: failure guard differs from contract");
    for side in ["result.1==x", "result.1==y"] {
        assert_eq!(error(side,"result.1==tmp"), "TYPE_ERROR: unbound tmp");
    }
    assert_eq!(error("result.1==y","result.1==y+1"),
        "PROOF_GAP: fallback contract requires inputs or constants");
    assert_eq!(error("result.1==y","result.1==y;"),
        "PROOF_GAP: unsupported contract or unmatched expression");
}

#[test]
fn contract_reuses_body_nodes_only_on_the_success_path() {
    use front::Atom::{Param, Temp};
    let pair = "fn debit(z:U64,b:U64)->(bool,U64) witness(z=5,b=2)
        requires z<=9 && b<=9
        ensures result.0==true ==> (z>=b && result.1==z-b)
        ensures result.0==false ==> (exists i in 0..1 => z<b) && result.1==z
        {if z>=b {return (true,z-b);} else {return (false,z);}}";
    let f = front::parse(pair).unwrap().remove(0);
    assert_eq!(f.nodes, [front::Node::Binary(front::Op::Sub, Param(0), Param(1))]);
    assert_eq!(f.result, [Temp(0)]);
    assert_eq!(f.fallback, [Param(0)]);
    assert_eq!(f.post, [(Temp(0),Temp(0))]);
    assert_eq!(f.otherwise, [(Param(0),Param(0))]);
    proof::validate(&f).unwrap();

    let fresh = "PROOF_GAP: unsupported contract or unmatched expression";
    let detached = "PROOF_GAP: fallback contract requires inputs or constants";
    let reused = pair.replace("&& result.1==z\n", "&& result.1==z-b\n");
    assert_eq!(front::parse(&reused).unwrap_err(), detached);
    let changed = |s: &str| s.replace("==z-b)", "==z+b)");
    assert_eq!(front::parse(&changed(pair)).unwrap_err(), fresh);
    assert_eq!(front::parse(&changed(&reused)).unwrap_err(), detached);

    let plain = "fn add(a:U64,b:U64)->U64 witness(a=1,b=2) requires a<=9 && b<=9
        ensures result==a+b {return a+b;}";
    proof::validate(&front::parse(plain).unwrap()[0]).unwrap();
    assert_eq!(front::parse(&plain.replace("==a+b","==a+b+1")).unwrap_err(), fresh);
}

#[test]
fn saved_contract_and_state_are_local_to_each_definition() {
    use front::Atom::Param;
    let src = "fn first(x:U64,y:U64)->U64 witness(x=5,y=2) requires x<=9 && y<=9
        ensures result==x {return x;}
        fn alpha(x:U64,y:U64)->U64 witness(x=5,y=2) requires x<=9 && y<=9
        ensures result==first(y,x) {let saved=first(y,x); return saved;}
        fn down(state:U64)->U64 witness(state=4) requires state<=9 ensures result<2
        {while state>=2 invariant state<=9 decreases state {state=state-2;} return state;}
        fn last(x:U64,y:U64)->(bool,U64) witness(x=5,y=2) requires x<=9 && y<=9
        ensures result.0==true ==> (x>=y && result.1==x)
        ensures result.0==false ==> (exists i in 0..1 => x<result.1) && result.1==y
        {if x>=y {let saved=x; return (true,saved);} else {return (false,y);} }";
    let fs = front::parse(src).unwrap();
    assert_eq!(fs.len(), 4);
    for f in &fs { proof::validate(f).unwrap(); }
    assert_eq!(fs[1].post, [(Param(1), Param(1))]);
    let c = fs[2].countdown.unwrap();
    assert_eq!((c.guard, c.invariant, c.step, c.exit), (2, 9, 2, 2));
    assert_eq!(fs[2].result, [Param(0)]);
    assert_eq!(native::interpret(&fs[2], &[9]).unwrap(), (true, vec![1]));
    assert_eq!(fs[3].otherwise, [(Param(1), Param(1))]);
    assert_eq!(native::interpret(&fs[3], &[2, 5]).unwrap(), (false, vec![5]));
    let bad = src.replace("decreases state", "decreases saved").replace("result.1==y", "result.1==bad");
    assert_eq!(front::parse(&bad).unwrap_err(), "PARSE_ERROR: expected state, got \"saved\"");
}

#[test]
fn returned_alias_is_visible_to_both_failure_clauses() {
    use front::Atom::{Param, Temp};
    let src = "fn debit(x:U64,y:U64)->(bool,U64) witness(x=5,y=2)
        requires x<=9 && y<=9
        ensures result.0==true ==> (x>=y && result.1==x-y)
        ensures result.0==false ==> (exists i in 0..1 => result.1<y) && result.1==x
        { if x>=y {let v=x-y; return (true,v);} else {let v=x; let w=v; return (false,w);} }";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(f.result, [Temp(0)]);
    assert_eq!(f.post, [(Temp(0), Temp(0))]);
    assert_eq!(f.fallback, [Param(0)]);
    assert_eq!(f.otherwise, [(Param(0), Param(0))]);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    for x in 0..=9 {
        for y in 0..=9 {
            let expected = if x >= y { (true, vec![x - y]) } else { (false, vec![x]) };
            assert_eq!(native::interpret(&f, &[x, y]).unwrap(), expected);
            assert_eq!(circuit.observe(&[x, y]).unwrap(), expected);
        }
    }
    assert_eq!(front::parse(&src.replace("let v=x;", "let v=y;")).unwrap_err(),
        "PROOF_GAP: failure guard differs from contract");
    let both = src.replace("true,v", "true,[v]").replace("false,w", "false,w+0");
    assert_eq!(front::parse(&both).unwrap_err(),
        "PROOF_GAP: fallback arithmetic has no execution path");
}

#[test]
fn returned_words_keep_width_and_reject_a_hidden_temporary() {
    use column::{ReturnError, Type, Value};
    use front::Atom::{Const, Param, Temp};
    let ty = Type { reg: true, bits: 8, slots: 2 };
    let v = Value { reg: true, bits: 8, lanes: vec![Param(0), Temp(0)] };
    assert_eq!(v.clone().returned(ty, false, 1).unwrap(), v);
    assert!(matches!(v.clone().returned(ty, true, 0), Err(ReturnError::Source)));
    assert!(matches!(v.returned(ty, true, 1), Err(ReturnError::Computation)));

    let wide = Type { reg: true, slots: 64, bits: 8 };
    let mut words = Value { reg: true, bits: 8, lanes: (0..64).map(Param).collect() };
    words.lanes[63] = Const(255);
    assert_eq!(words.clone().returned(wide, true, 0).unwrap(), words);
    for pos in 0..64 {
        let mut hidden = words.clone();
        hidden.lanes[pos] = Temp(pos);
        assert_eq!(hidden.clone().returned(wide, false, 64).unwrap(), hidden);
        assert!(matches!(hidden.returned(wide, true, 0), Err(ReturnError::Source)));
    }

    let src = "fn f(x:Nat[8])->Nat[128] witness(x=1) requires x<=9 ensures result==7 {return 7;}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(f.result, [Const(7), Const(0)]);
    assert!(f.fallback.is_empty() && f.otherwise.is_empty());
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    for x in 0..=9 {
        assert_eq!(native::interpret(&f, &[x]).unwrap(), (true, vec![7, 0]));
        assert_eq!(circuit.observe(&[x]).unwrap(), (true, vec![7, 0]));
    }
}

#[test]
fn sum_terms_keep_origins_constants_and_multiplicity() {
    use front::{Atom::*, Node::Binary, Op::Add};
    let (x, y) = (Param(0), Param(1));
    let add = |a, b| Binary(Add, a, b);
    let nodes = [
        add(x, y), add(Temp(0), Temp(0)), add(x, x), add(y, y), add(Temp(3), Temp(2)),
    ];
    assert!(column::same_sum(&nodes, 2, Temp(1), Temp(4)));
    assert!(column::same_sum(&nodes, 5, Temp(4), Temp(1)));
    for wrong in [add(Temp(0), Temp(2)), add(Temp(3), x), add(Temp(3), Const(1))] {
        let mut other = nodes;
        other[4] = wrong;
        assert!(!column::same_sum(&other, 5, Temp(1), Temp(4)));
    }
    assert!(column::same_sum(&[add(Const(0), x)], 0, x, Temp(0)));
    assert!(!column::same_sum(&[add(Const(1), Const(1))], 0, Const(2), Temp(0)));
    assert!(!column::same_sum(&[], 0, Const(1), Param(1)));
    assert!(!column::same_sum(&[], 0, Const(0), Param(0)));
}

#[test]
fn sum_terms_reject_unreachable_steps_and_keep_non_additions_opaque() {
    use front::{Atom::*, Node::*, Op::*};
    let (x, zero) = (Param(0), Const(0));
    let add = |a, b| Binary(Add, a, b);
    for node in [
        Binary(Sub, x, zero),
        Select { left: x, right: x, yes: x, no: x },
        Limb { op: Add, x, y: zero, carry: zero, high: false },
        Limb { op: Add, x, y: zero, carry: zero, high: true },
    ] {
        let nodes = [node, add(Temp(0), zero)];
        assert!(column::same_sum(&nodes, 1, Temp(0), Temp(1)));
        assert!(!column::same_sum(&nodes, 0, x, Temp(1)));
        assert!(!column::same_sum(&nodes, 2, x, Temp(1)));
    }
    let nodes = [add(x, zero), add(zero, x)];
    assert!(!column::same_sum(&nodes, 0, x, Temp(1)));
    assert!(!column::same_sum(&nodes, 1, Temp(1), Temp(0)));
    assert!(!column::same_sum(&nodes, 3, x, x));
    assert!(!column::same_sum(&nodes, 1, x, Temp(2)));
    assert!(!column::same_sum(&[add(Temp(0), x)], 0, x, Temp(0)));
    assert!(!column::same_sum(&[add(Temp(1), zero), add(x, zero)], 2, x, Temp(0)));
}

#[test]
fn sum_terms_match_the_source_multiset_for_both_groupings() {
    use front::{Atom::*, Node::Binary, Op::*};
    let alphabet = [Const(0), Const(u64::MAX), Param(0), Param(1), Temp(0)];
    let terms = |n: usize| [alphabet[n % 5], alphabet[n / 5 % 5], alphabet[n / 25]];
    let counts = |xs: [front::Atom; 3]| {
        [1, 2, 3, 4].map(|i| xs.iter().filter(|&&x| x == alphabet[i]).count())
    };
    for i in 0..125 {
        let [a, b, c] = terms(i);
        let expected = counts(terms(i));
        for j in 0..125 {
            let [d, e, f] = terms(j);
            let nodes = [
                Binary(Sub, Param(0), Param(1)),
                Binary(Add, a, b),
                Binary(Add, Temp(1), c),
                Binary(Add, e, f),
                Binary(Add, d, Temp(3)),
            ];
            assert_eq!(column::same_sum(&nodes, 3, Temp(2), Temp(4)), expected == counts(terms(j)),
                "({a:?}+{b:?})+{c:?} and {d:?}+({e:?}+{f:?})");
        }
    }
}

#[test]
fn sum_terms_count_shared_paths_without_expanding_them() {
    use front::{Atom::*, Node::Binary, Op::Add};
    let x = Param(0);
    let mut nodes = vec![];
    let mut power = x;
    for i in 0..63 {
        nodes.push(Binary(Add, power, power));
        power = Temp(i);
    }
    let mut all = x;
    for i in 0..63 {
        nodes.push(Binary(Add, Temp(i), all));
        all = Temp(nodes.len() - 1);
    }
    // The last sum has 1 + 2 + ... + 2^63 copies of x.
    assert!(column::same_sum(&nodes, nodes.len(), all, all));
    assert!(!column::same_sum(&nodes, nodes.len(), all, power));
    nodes.push(Binary(Add, all, x));
    let overflow = Temp(nodes.len() - 1);
    assert!(!column::same_sum(&nodes, nodes.len(), overflow, overflow));
    assert!(!column::same_sum(&nodes, nodes.len(), all, overflow));
    assert!(!column::same_sum(&nodes, nodes.len(), overflow, all));
    assert!(!column::same_sum(&nodes, nodes.len() - 1, Const(0), overflow));
}

#[test]
fn only_the_recorded_temporary_can_discharge_a_borrow() {
    use column::{Atom::*, FaultSource, Node, Op, cleared_borrow, fault_source};
    let borrow = Node::Limb { op: Op::Sub, x: Param(0), y: Param(1), carry: Const(0), high: true };
    let before = [borrow];
    for a in [Param(0), Const(0), Temp(0), Temp(1), Temp(usize::MAX)] {
        let cleared = cleared_borrow(&before, &[(a, Const(0))], Param(0), Param(1), Const(0));
        assert_eq!(cleared, a == Temp(0));
        let reason = fault_source(3, Some((a, Temp(0))), true);
        assert_eq!(reason, Some(if a == Temp(0) {
            FaultSource::Reflexive(a)
        } else {
            FaultSource::Choice(a)
        }));
    }
    assert!(!cleared_borrow(&[], &[(Temp(0), Const(0))], Param(0), Param(1), Const(0)));
}

#[test]
fn a_shared_word_cancels_only_in_a_difference_with_the_same_source() {
    use column::{Atom::*, Node::Binary, Op::*, word_equation, zero_chain};
    let roots = [Param(0), Temp(1)];
    assert_eq!(word_equation(Temp(0), Param(0), &roots), (Param(0), Param(0)));
    assert_eq!(word_equation(Temp(0), Const(0), &roots), (Temp(0), Const(0)));
    let alias = Binary(Add, Param(0), Const(0));
    for (op, rhs, zero) in [(Sub, Param(0), true), (Add, Param(0), false),
                            (Sub, Const(0), false), (Sub, Param(1), false)] {
        assert_eq!(zero_chain(&[alias, Binary(op, Temp(0), rhs)], Temp(1), &roots), Some(zero));
    }
}

#[test]
fn a_zero_claim_follows_earlier_roots_and_still_checks_the_incoming_borrow() {
    use column::{Atom::*, Node::*, Op::*, zero_chain};
    let x = Param(0);
    let nodes = [
        Binary(Add, x, Const(0)),
        Binary(Sub, Temp(0), x),
        Limb { op: Sub, x, y: x, carry: Temp(1), high: true },
        Limb { op: Sub, x: Temp(0), y: x, carry: Const(1), high: false },
        Binary(Sub, x, x),
    ];
    let roots = [x, Temp(1), Temp(2), Temp(3), Temp(4)];
    assert_eq!(zero_chain(&nodes,Temp(4),&[]),Some(true));
    assert_eq!(zero_chain(&nodes,Temp(1),&[]),None);
    assert_eq!(zero_chain(&nodes,Temp(2),&[]),None);
    assert_eq!(zero_chain(&nodes,Temp(1),&roots),Some(true));
    assert_eq!(zero_chain(&nodes,Temp(2),&roots),Some(true));
    assert_eq!(zero_chain(&nodes,Temp(3),&roots),Some(false));
    assert_eq!(zero_chain(&nodes,Temp(0),&[Temp(1)]),Some(false));
    assert_eq!(zero_chain(&nodes,Temp(0),&[Temp(0)]),Some(false));
}

#[test]
fn validation_equalities_stop_at_the_first_mismatch_and_build_roots_on_demand() {
    use column::{Atom::*, Node::Binary, Op::*, validation_equalities};
    let nodes = [Binary(Add,Param(0),Const(0)), Binary(Sub,Temp(0),Param(0))];
    let rows = [(Temp(0),Temp(0)),(Const(0),Temp(1)),(Param(0),Param(1)),(Const(1),Const(2))];
    let mut roots = Vec::new();
    assert_eq!(validation_equalities(&rows,true,&nodes,&mut roots),Some(1));
    assert_eq!(validation_equalities(&rows[..1],false,&nodes,&mut roots),None);
    assert!(roots.is_empty());
    assert_eq!(validation_equalities(&rows,false,&nodes,&mut roots),Some(2));
    assert_eq!(roots[0],Param(0));
    assert_eq!(validation_equalities(&rows[..2],false,&nodes,&mut roots),None);
}

#[test]
fn validation_retries_the_current_equality_without_skipping_a_late_error() {
    use column::{Atom::*, Node::Binary, Op::*, validation_equalities};
    let nodes = [Binary(Add,Param(0),Const(0)), Binary(Sub,Temp(0),Param(0)),
                 Binary(Sub,Temp(0),Param(1))];
    let pass = (Const(0),Temp(1));
    let miss = (Temp(2),Const(0));
    let first = (Param(0),Param(0));
    for (rows,expected) in [
        ([first,pass,miss],Some(2)), ([first,miss,pass],Some(1)),
        ([first,pass,(Temp(1),Const(0))],None),
    ] {
        let mut roots = Vec::new();
        assert_eq!(validation_equalities(&rows,false,&nodes,&mut roots),expected);
        assert_eq!(roots[0],Param(0));
        let full = roots.clone();
        assert_eq!(validation_equalities(&rows,false,&nodes,&mut roots),expected);
        assert_eq!(roots,full);
        assert_eq!(validation_equalities(&rows,true,&nodes,&mut roots),Some(1));
    }
}

#[test]
fn validation_checks_use_chains_only_for_calls_and_read_only_available_nodes() {
    use column::{Atom::*, Interval, ValidationScope};
    let inputs = [Interval { lo: 0, hi: u64::MAX };3];
    let scope = ValidationScope {
        pre: &[(Param(0),Param(1)),(Param(1),Param(2))],
        active: &[], prefix: 0, paired: false, looped: false,
    };
    let chain = (Param(0),Param(2));
    use column::Origin::{Call, Width};
    let rows = [(chain,Call),((Temp(0),Const(7)),Width),(chain,Width),((Const(8),Const(7)),Width)];
    assert_eq!(scope.validation_checks(&rows,&inputs,&[]),Some(1));
    let limits = [Interval { lo: 0, hi: 7 }];
    assert_eq!(scope.validation_checks(&rows,&inputs,&limits),Some(2));
    assert_eq!(scope.validation_checks(&rows[..2],&inputs,&limits),None);
}

#[test]
fn validation_preserves_the_first_failure_across_passes_and_node_forms() {
    use column::{Atom::*, Node::*, Op::*};
    let mut f = front::Function {
        inputs: 1, guard: vec![(Param(0),Const(7))], fallback: vec![Const(0)],
        post: vec![(Const(2),Const(1))], otherwise: vec![(Const(0),Param(0))],
        nodes: vec![
            Binary(Add,Param(0),Const(1)),
            Binary(Sub,Const(0),Param(0)),
            Limb { op: Add, x: Param(0), y: Const(0), carry: Const(2), high: true },
        ],
        predicate_len: 1, ..Default::default()
    };
    f.checks.push(((Param(0),Const(3)),column::Origin::Width));
    let failure = |f: &front::Function| proof::validate(f).unwrap_err();
    assert_eq!(failure(&f),"PROOF_GAP: missing complete witness");
    f.witness.push(1);
    assert_eq!(failure(&f),"PROOF_GAP: SSA expression differs from postcondition");
    f.post.clear();
    assert_eq!(failure(&f),"PROOF_GAP: SSA expression differs from postcondition");
    f.otherwise.clear();
    assert_eq!(failure(&f),"PROOF_GAP: OBL_HORIZON_U64 node 0");
    f.predicate_len = 0;
    assert_eq!(failure(&f),"PROOF_GAP: OBL_SUB_EXACT node 1");
    f.nodes[1] = Binary(Sub,Temp(0),Param(0));
    assert_eq!(failure(&f),"PROOF_GAP: invalid carry");
    f.nodes[2] = Limb { op: Sub, x: Temp(1), y: Const(1), carry: Const(0), high: false };
    assert_eq!(failure(&f),"PROOF_GAP: bit width Param(0) <= Const(3)");
    f.guard[0].1 = Const(3);
    proof::validate(&f).unwrap();
    f.nodes[2] = Select { left: Temp(1), right: Const(1), yes: Temp(0), no: Temp(2) };
    assert_eq!(failure(&f),"PROOF_GAP: invalid operand");
}

#[test]
fn validation_stops_at_the_first_failed_pass_and_only_then_exposes_its_error() {
    use column::{Atom::*, Interval, Node::Binary, Op::*, Origin::Width, ValidationError::*};
    for mask in 0u8..32 {
        let equality = |bit| (Const(0), Const(u64::from(mask & bit != 0)));
        let predicate = Binary(
            Add,
            Param(0),
            Const(if mask & 4 != 0 { u64::MAX } else { 0 }),
        );
        let body = if mask & 8 != 0 {
            Binary(Sub, Const(0), Param(0))
        } else {
            Binary(Add, Param(0), Const(u64::MAX - 7))
        };
        let limit = if mask & 16 != 0 { 6 } else { 7 };
        let mut bounds = [Interval { lo: 0, hi: 99 }];
        let got = column::Compiled {
            nodes: vec![predicate, body],
            guard: vec![(Param(0), Const(7))],
            fallback: vec![Param(0)],
            predicate_len: 1,
            post: vec![equality(1)],
            otherwise: vec![equality(2)],
            checks: vec![
                ((Param(0), Const(7)), Width),
                ((Param(0), Const(limit)), Width),
            ],
            ..front::Function::default()
        }.validation_run(&mut bounds);
        let expected = match mask.trailing_zeros() {
            0 | 1 => Err(Post),
            2 => Err(Node(0, 1)),
            3 => Err(Node(1, 2)),
            4 => Err(Check(1)),
            _ => Ok(()),
        };
        assert_eq!(got, expected, "mask={mask}");
        assert_eq!(bounds[0].hi, if mask & 7 == 0 { 7 } else { 99 });
    }
}

#[test]
fn validation_checks_both_contracts_even_when_the_witness_cannot_distinguish_them() {
    use column::{UnitError, ValidationError::Post};
    let src = "fn move_pair(s:Reg[2], d:Reg[2])->(bool,Reg[2])
        witness(s=[1,1],d=[1,1])
        requires forall i in 0..2 => s[i]<=7 && d[i]<=7
        ensures result.0==true ==> (forall i in 0..2 => s[i]>=d[i] && result.1[i]==s[i])
        ensures result.0==false ==> (exists i in 0..2 => s[i]<d[i]) && result.1==s
        { if s>=d { return (true,s); } else { return (false,s); } }";
    let fs = front::parse(src).unwrap();
    assert_eq!(fs[0].validate(), Ok(()));
    let templates = column::proof_templates();
    for (from, to, input, branch) in [
        ("result.1[i]==s[i]", "result.1[i]==d[i]", [3,2,1,2], true),
        ("result.1==s", "result.1==d", [3,2,1,3], false),
    ] {
        let wrong = front::parse(&src.replace(from, to)).unwrap();
        assert_eq!(native::interpret(&wrong[0], &input).unwrap(), (branch, vec![3,2]));
        assert_eq!(wrong[0].validate(), Err(Post));
        assert!(matches!(column::write_proofs(&templates, b"", b"", &wrong),
                         Err(UnitError::Invalid(0, Post))));
    }
}

#[test]
fn proof_writer_requires_the_end_of_the_actual_plan_before_returning_the_pair() {
    use column::{PairError, UnitError, proof_plan, proof_templates, write_proofs_plan};
    let fs = front::parse(ADD).unwrap();
    let templates = proof_templates();
    for units in [&fs[..0], &fs[..1], &fs[..]] {
        let pair = column::write_proofs(&templates,b"",b"",units).unwrap();
        for tail in 4..8 {
            let plan = proof_plan().with_action(tail,1);
            assert!(matches!(write_proofs_plan(plan,&templates,b"",b"",units),
                Err(UnitError::Pair(PairError::Plan))));
        }
        let end = write_proofs_plan(proof_plan(),&templates,b"",b"",units).unwrap();
        assert_eq!(end,pair);
    }
}

#[test]
fn proof_writer_refuses_underflow_even_if_the_witness_can_subtract() {
    use column::{UnitError, ValidationError};
    let fs = front::parse(
        "fn safe(x:U64)->U64 witness(x=1) requires x<=7 ensures result==x+1 { return x+1; }
         fn dec(x:U64)->U64 witness(x=1) requires x<=7
         ensures result==select(x<=1,x,1)-1 { return select(x<=1,x,1)-1; }",
    )
    .unwrap();
    let table = column::proof_templates();
    assert!(column::write_proofs(&table, b"", b"", &fs[..1]).is_ok());
    assert!(matches!(
        column::write_proofs(&table, b"", b"", &fs),
        Err(UnitError::Invalid(1, ValidationError::Node(1, 2)))
    ));
}

#[test]
fn proof_writer_preserves_the_first_failure_among_matching_bodies() {
    use column::{UnitError, ValidationError};
    let source = "fn f(x:U64)->U64 witness(x=1) requires 1<=x ensures result==x-1 {return x-1;}";
    let invalid = source.replace("1<=x", "0<=x");
    let table = column::proof_templates();
    for first in 0..=2 {
        let units: Vec<_> = (0..3).map(|i| {
            front::parse(if i < first { source } else { &invalid }).unwrap().remove(0)
        }).collect();
        assert!(matches!(
            column::write_proofs(&table, b"", b"", &units),
            Err(UnitError::Invalid(i, ValidationError::Node(0, 2))) if i == first
        ));
    }
}

#[test]
fn validation_reads_every_operand_but_skips_unused_slots() {
    use column::{Atom::*, Node::*, Op::*, ValidationError};
    let mut f = front::Function::default();
    for code in 0..7 {
        let len = match code { 0 | 3 => 2, 6 => 4, _ => 3 };
        let node = |[x,y,c,d]: [column::Atom;4]| match code {
            0 => Binary(Add,x,y),
            3 => Binary(Sub,x,y),
            6 => Select { left:x, right:y, yes:c, no:d },
            _ => Limb { op: if code < 3 { Add } else { Sub }, x,y,carry:c,high:code == 2 || code == 5 },
        };
        let good = [Const(7),Const(2),Const(1),Const(5)];
        f.nodes = vec![node(good)];
        assert_eq!(f.validate(),Ok(()));
        for slot in 0..len {
            for missing in [Param(0),Param(usize::MAX),Temp(0),Temp(usize::MAX)] {
                let mut args = good;
                args[slot] = missing;
                f.nodes[0] = node(args);
                assert_eq!(f.validate(),Err(ValidationError::Node(0,4)),
                    "code={code} slot={slot} missing={missing:?}");
            }
        }
    }
}

#[test]
fn validation_checks_both_arms_and_carry_before_using_evidence() {
    use column::{Atom::*, Node::*, Op::*, ValidationError::*};
    let mut f = front::Function {
        inputs: 1, witness: vec![2], requires: vec![(Param(0),Const(10))],
        nodes: vec![Binary(Add,Param(0),Const(3)), Binary(Sub,Temp(0),Param(0)),
                    Select { left: Const(1), right: Const(2), yes: Temp(1), no: Const(9) }],
        ..Default::default()
    };
    f.checks.push(((Temp(2),Const(3)),column::Origin::Width));
    assert_eq!(f.validate(),Ok(()));
    f.nodes[2] = Select { left: Const(1), right: Const(2), yes: Temp(1), no: Param(1) };
    assert_eq!(f.validate(),Err(Node(2,4)));
    f.nodes[1] = Limb { op: Sub, x: Temp(0), y: Temp(0), carry: Temp(1), high: true };
    assert_eq!(f.validate(),Err(Node(1,4)));
    f.nodes[1] = Limb { op: Sub, x: Temp(0), y: Temp(0), carry: Const(2), high: true };
    assert_eq!(f.validate(),Err(Node(1,3)));
    f.nodes[0] = Binary(Sub,Param(1),Param(1));
    assert_eq!(f.validate(),Err(Node(0,4)));
}

#[test]
fn exact_subtraction_reads_operand_identity_before_looking_for_a_summand() {
    use column::{Atom::*, Node::Binary, Op::*, Origin::Width, ValidationError::*};
    let mut f = front::Function {
        inputs: 2,
        witness: vec![7, 5],
        requires: vec![(Param(0),Const(9)), (Param(1),Const(100))],
        nodes: vec![Binary(Add,Param(0),Const(0)), Binary(Sub,Temp(0),Param(0)),
                    Binary(Sub,Temp(0),Temp(0)), Binary(Add,Param(0),Param(1)),
                    Binary(Sub,Temp(3),Param(1))],
        checks: vec![((Temp(1),Const(0)),Width), ((Temp(2),Const(0)),Width),
                     ((Temp(4),Const(9)),Width)],
        ..Default::default()
    };
    assert_eq!(f.validate(),Ok(()));
    f.nodes[1] = Binary(Sub,Temp(0),Const(0));
    assert_eq!(f.validate(),Err(Check(0)));
    f.nodes[1] = Binary(Sub,Temp(0),Param(1));
    assert_eq!(f.validate(),Err(Node(1,2)));
    f.nodes[1] = Binary(Sub,Temp(1),Temp(1));
    assert_eq!(f.validate(),Err(Node(1,4)));
}

#[test]
fn validation_admits_sizes_and_witness_before_allocating_ranges() {
    use column::{Atom::*, Node::Binary, Op::Add, ValidationError::*};
    let node = Binary(Add, Param(0), Const(0));
    let mut f = front::Function {
        nodes: vec![node; 4097], inputs: usize::MAX, ..Default::default()
    };
    assert_eq!(f.validate(), Err(Size));
    f.nodes.pop();
    assert_eq!(f.validate(), Err(Witness));
    f.inputs = 1;
    f.witness.push(3);
    assert_eq!(f.validate(), Ok(()));
    f.nodes.push(node);
    assert_eq!(f.validate(), Err(Size));
}

#[test]
fn validation_keeps_the_sample_domain_when_only_success_is_narrow() {
    use column::{Atom::*, Interval, Node::Binary, Op::Add, ValidationError::*};
    let mut f = front::Function {
        inputs: 3, witness: vec![5, 255, 250],
        requires: vec![(Param(0), Param(1)), (Const(5), Param(0)),
                       (Param(2), Const(250)), (Param(1), Const(255))],
        guard: vec![(Param(1), Param(2))], fallback: vec![Const(0)],
        nodes: vec![Binary(Add, Param(1), Const(5))], ..Default::default()
    };
    f.checks.push(((Temp(0), Const(255)), column::Origin::Width));
    let expected = [Interval { lo: 5, hi: 255 }, Interval { lo: 5, hi: 255 },
                    Interval { lo: 0, hi: 250 }];
    assert_eq!(proof::input_ranges(&f), expected);
    assert_eq!(f.validate(), Ok(()));
    assert_eq!(proof::input_ranges(&f), expected);
    f.fallback.clear();
    assert_eq!(f.validate(), Err(Check(0)));
    f.requires.push((Param(1), Const(4)));
    let raw = proof::input_ranges(&f);
    assert_eq!(raw[1], Interval { lo: 5, hi: 4 });
    assert_eq!(proof::interval(Param(1), &f, &[]), Interval { lo: 0, hi: u64::MAX });
}

#[test]
fn validation_schedule_keeps_guards_between_predicates_and_success_checks() {
    use column::{Atom::*, ValidationError, validation_reply};
    for mask in 0usize..64 {
        let bit = |i: usize| (mask >> i) & 1;
        let (split,size,guards) = (bit(2),bit(2)+bit(4),bit(3));
        let mut at = 0;
        for i in 0..=6 {
            let pass = column::validation_read(at,bit(0),bit(1),split,size,guards,bit(5));
            let phase = if i == 6 || bit(i) == 1 { i as u64 + 1 } else { 0 };
            let op = match phase { 2 => 1, 5 => 3, _ => phase };
            assert_eq!(pass.phase,phase);
            assert_eq!(pass.op,op);
            assert_eq!(pass.source,usize::from(phase == 2 || phase == 5));
            assert_eq!(pass.span,if phase == 5 { (split,size,guards) } else { (0,split,0) });
            if phase == 7 { break; }
            let error = match phase {
                1 | 2 => Some(ValidationError::Post),
                3 | 5 => Some(ValidationError::Node(13,2)),
                6 => Some(ValidationError::Check(13)),
                _ => None,
            };
            if let Some(error) = error {
                assert_eq!(validation_reply(at,phase,Some((13,2))),Err(error));
                assert_eq!(column::generated_validation::omega_validation_reply([
                    at as u64,phase,1,13,2,
                ]).1[1],at as u64);
            }
            let next = validation_reply(at,phase,None).unwrap();
            assert_eq!(next,i+1);
            at = next;
        }
    }
    let mut f = front::Function {
        inputs: 2, witness: vec![1,2], guard: vec![(Param(0),Param(1))],
        requires: vec![(Param(1),Const(9))], fallback: vec![Const(0)],
        ..Default::default()
    };
    // Only transitive interval propagation can establish this local width.
    f.checks.push(((Param(0),Const(9)),column::Origin::Width));
    proof::validate(&f).unwrap();
    f.fallback.clear();
    assert!(proof::validate(&f).unwrap_err().contains("bit width"));
    f.fallback.push(Const(0));
    f.nodes.push(column::Node::Binary(column::Op::Add,Param(0),Const(1)));
    proof::validate(&f).unwrap();
    f.predicate_len = 1;
    assert_eq!(proof::validate(&f).unwrap_err(),"PROOF_GAP: OBL_HORIZON_U64 node 0");
}

#[test]
fn equal_witness_does_not_reverse_a_subtraction_or_a_call() {
    use column::{Atom::Param, Origin, ValidationError};
    // The concrete witness evaluates to zero in both directions. Only
    // y<=x excludes x=1,y=2 from an exact x-y.
    for (relation, safe) in [("x<=y",false),("y<=x",true)] {
        let source = format!("fn gap(x:U64,y:U64)->U64 witness(x=3,y=3)
            requires {relation} ensures result==x-y {{return x-y;}}");
        let mut f = front::parse(&source).unwrap().remove(0);
        let accepted = if safe { Ok(()) } else { Err(ValidationError::Node(0,2)) };
        assert_eq!(f.validate(),accepted);
        let (x,y) = (Param(0),Param(1));
        f.nodes.clear();
        f.post.clear();
        f.result = vec![x];
        for origin in [Origin::Call, Origin::Width, Origin::Index, Origin::Overflow, Origin::Underflow] {
            for (pair,ok) in [((x,y),!safe),((y,x),safe)] {
                f.checks = vec![(pair,origin)];
                let want = if ok { Ok(()) } else { Err(ValidationError::Check(0)) };
                assert_eq!(f.validate(),want);
            }
        }
    }
}

#[test]
fn subtraction_and_local_checks_use_only_their_own_evidence() {
    use column::{Atom::*, Node::*, Op::*, Interval, OrderSource, ValidationScope};
    let (x,y,c) = (Param(1),Param(0),Temp(7));
    let full = Interval { lo: 0, hi: u64::MAX };
    let edge = [(y,x)];
    let decide = |plan,rows,source,direct: bool| ValidationScope {
        pre: if direct { &edge } else { &[] }, active: &[], prefix: 0, paired: false, looped: false,
    }.order_evidence(plan,rows,Interval { lo: 0, hi: 0 },2,source,&[]);
    let operands = [(x,full),(y,full)];
    for op in [Sub,Add] {
        for high in [false,true] {
            let node = Limb { op, high, x, y, carry: c };
            let plan = column::inspect(node);
            let source = OrderSource::Node(0,node);
            assert_eq!((plan.sub,plan.form),(u64::from(op == Sub),1+u64::from(high)));
            assert_eq!(&plan.words[..plan.used], &[x,y,c]);
            assert_eq!(plan.comparison.query, if op == Add { 0 } else if high { 3 } else { 2 });
            assert!(!decide(plan.comparison,operands,source,false));
            assert_eq!(decide(plan.comparison,operands,source,true),op == Sub);
        }
        let node = Binary(op,x,y);
        let plan = column::inspect(node);
        assert_eq!((plan.sub,plan.form),(u64::from(op == Sub),0));
        assert_eq!(&plan.words[..plan.used], &[x,y]);
        assert_eq!(plan.comparison.query, u64::from(op == Sub));
        assert!(!decide(plan.comparison,operands,OrderSource::Node(0,node),false));
    }
    for call in [false,true] {
        let local = column::local_comparison(call);
        let check = [(y,full),(x,full)];
        let source = OrderSource::Check((y,x),call);
        assert!(decide(local,check,source,true));
        assert!(!decide(local,check,source,false));
    }
    let node = Limb { op:Sub, high:false, x,y,carry:c };
    let prefix = [Limb { op:Sub, high:true, x,y,carry:c }];
    let reversed = [Limb { op:Sub, high:true, x:y,y:x,carry:c }];
    let bound = [(Temp(0),Const(0))];
    let carry = Interval { lo:0, hi:1 };
    for (pre,active) in [
        (bound.as_slice(), &[][..]), (&[][..], bound.as_slice()), (bound.as_slice(), bound.as_slice()),
    ] {
        let scope = ValidationScope { pre, active, prefix:0, paired:!active.is_empty(), looped:false };
        let source = OrderSource::Node(1,node);
        let compare = column::inspect(node).comparison;
        assert!(scope.order_evidence(compare,operands,carry,2,source,&prefix));
        assert!(!scope.order_evidence(compare,operands,carry,2,source,&reversed));
        let high = Limb { op:Sub, high:true, x,y,carry:c };
        assert!(!scope.order_evidence(column::inspect(high).comparison,operands,
            carry,2,OrderSource::Node(1,high),&prefix));
    }
    let mut f = front::parse("fn check(a:U64,b:U64,c:U64)->U64 witness(a=3,b=4,c=5)
        requires a<=b && b<=c ensures result==a {return a;}").unwrap().remove(0);
    let pair = (Param(0),Param(2));
    f.checks.push((pair,column::Origin::Call));
    proof::validate(&f).unwrap();
    f.checks[0].1 = column::Origin::Index;
    assert!(proof::validate(&f).unwrap_err().contains("register index"));
}

#[test]
fn check_ranges_require_both_original_operands_before_using_evidence() {
    use column::{Atom::{Param, Temp}, Interval, Origin, ValidationScope};
    let pre = [(Param(0), Param(1)), (Param(1), Param(2))];
    let scope = ValidationScope { pre: &pre, active: &[], prefix: 0, paired: false, looped: false };
    let inputs = [Interval { lo: 0, hi: u64::MAX }; 3];
    let path = (Param(0), Param(2));
    let unavailable = (Temp(0), Temp(0));
    assert_eq!(scope.validation_checks(&[(path, Origin::Call)], &inputs, &[]), None);
    assert_eq!(scope.validation_checks(&[(path, Origin::Width)], &inputs, &[]), Some(0));
    assert_eq!(scope.validation_checks(
        &[(path, Origin::Call), (unavailable, Origin::Width)], &inputs, &[],
    ), Some(1));
    assert_eq!(scope.validation_checks(
        &[((Param(0), Temp(0)), Origin::Call)], &inputs, &[],
    ), Some(0));
}

#[test]
fn admission_and_zero_links_preserve_first_failure_and_fallback_identity() {
    use column::{Atom::*, Node::*, Op::Sub, Countdown};
    let mut f = front::Function {
        inputs: 1, countdown: Some(Countdown { guard: 1, step: 0, exit: 1, invariant: 10 }),
        post: vec![(Param(0),Const(0))], ..Default::default()
    };
    assert_eq!(proof::validate(&f).unwrap_err(),"PROOF_GAP: missing complete witness");
    f.witness.push(0);
    assert!(proof::validate(&f).unwrap_err().contains("loop needs"));
    f.countdown = None;
    assert!(proof::validate(&f).unwrap_err().contains("postcondition"));
    let a = Binary(Sub,Param(0),Param(0));
    let high = |carry| Limb { op: Sub, x: Param(0), y: Param(0), carry, high: true };
    for bad in [Temp(1),Temp(2),Temp(usize::MAX),Const(1),Param(0)] {
        assert_eq!(column::zero_chain(&[a,high(bad)],Temp(1),&[]),Some(false));
    }
    f.nodes = vec![a,high(Temp(0))];
    f.post = vec![(Const(0),Temp(1))];
    proof::validate(&f).unwrap();
    f.otherwise = f.post.clone();
    assert!(proof::validate(&f).unwrap_err().contains("postcondition"));
}

#[test]
fn zero_difference_keeps_subtractions_and_discharge_of_each_borrow() {
    for (ty, witness, required, count) in [
        ("U64", "7", "x<=7", 1),
        ("Nat[65]", "[0,1]", "x[0]<=2", 4),
        ("Nat[128]", "[0,1]", "x[0]<=2", 4),
        ("Nat[256]", "[1,0,0,1]", "x[0]<=2", 8),
    ] {
        let source = format!(
            "fn zero(x:{ty})->{ty} witness(x={witness}) requires {required} ensures result==0 {{return x-x;}}"
        );
        let mut f = front::parse(&source).unwrap().remove(0);
        assert_eq!(f.nodes.len(), count);
        for _ in 0..2 {
            proof::validate(&f).unwrap();
            let bundle = finite::encode(&f).unwrap();
            omegamm0_core::verify_finite(&bundle.ocirc, &bundle.witness, &bundle.lrat).unwrap();
            for (a, b) in &mut f.post {
                std::mem::swap(a, b);
            }
        }
        if count > 1 {
            let front::Node::Limb { carry, .. } = &mut f.nodes[2] else { panic!() };
            *carry = front::Atom::Const(1);
            assert!(proof::validate(&f).unwrap_err().contains("postcondition"));
        }
    }
}

#[test]
fn zero_difference_rejects_lookalikes_and_preserves_intermediate_obligations() {
    for body in ["x-y", "x+x", "select(x<=y,x,y)"] {
        let source = format!("fn bad(x:U64,y:U64)->U64 witness(x=0,y=0)
            requires x<=2 && y<=x ensures result==0 {{ return {body}; }}");
        let f = front::parse(&source).unwrap().remove(0);
        assert!(proof::validate(&f).unwrap_err().contains("postcondition"));
    }
    for (a, b) in [("[1,1]", "[1,0]"), ("[0,1]", "[1,1]")] {
        let source = format!("fn wide(x:Nat[128],y:Nat[128])->Nat[128]
            witness(x={a},y={b}) requires x[0]<=1 ensures result==0 {{return x-y;}}");
        let f = front::parse(&source).unwrap().remove(0);
        assert!(proof::validate(&f).unwrap_err().contains("postcondition"));
    }
    let f = front::parse("fn bad(x:Nat[8])->Nat[8] witness(x=0)
        requires x<=255 ensures result==0 {let t=x+1; return t-t;}")
        .unwrap().remove(0);
    assert!(proof::validate(&f).unwrap_err().contains("bit width"));
}

#[test]
fn finite_files_keep_shared_lemma_between_interleaved_functions() {
    let fields = ["rescale"];
    let expected = [
        "rescale.before.ocirc", "rescale.os01", "xor-self.ocirc", "xor-self.witness",
        "xor-self.lrat", "rescale.ocirc", "rescale.lrat", "rescale.witness",
    ];
    for (slot, want) in (1..=8).zip(expected) {
        let named = column::finite_path([slot, 0]).1[0] == u64::from(b'@');
        assert_eq!(
            emit::expand(column::finite_path, slot, &fields[..usize::from(named)]),
            want,
        );
    }
    for flags in 0..32 {
        let mut seen = false;
        let mut published = Vec::new();
        for i in 0..5 {
            let changed = flags & (1 << i) != 0;
            let (next, slots) = column::finite_files(changed, seen);
            let actual: Vec<_> = slots.into_iter().filter(|&slot| slot != 0).collect();
            let mut want = Vec::new();
            if changed {
                want.extend([1, 2]);
                if !seen {
                    want.extend([3, 4, 5]);
                }
            }
            want.extend([6, 7, 8]);
            assert_eq!(actual, want);
            published.extend(actual);
            seen = next;
        }
        for shared in 3..=5 {
            assert_eq!(published.iter().filter(|&&id| id == shared).count(), usize::from(flags != 0));
        }
    }
}

#[test]
fn coverage_counts_loops_without_masking_unreached_arithmetic() {
    assert_eq!(column::coverage(0, false, 0, 20, 0), Some((0, 0, 20)));
    assert_eq!(column::coverage(0, true, 0, 20, 0), Some((1, 1, 20)));
    assert_eq!(column::coverage(1, false, 2, 20, 0), None);
    assert_eq!(column::coverage(3, false, 2, 20, 1), Some((3, 5, 19)));
    assert_eq!(column::coverage(3, false, 2, 20, 20), Some((3, 5, 0)));
    let half = i64::MAX as usize;
    assert_eq!(column::coverage(half, true, half, 1, 1), Some((1 << 63, u64::MAX, 0)));
}

#[test]
fn function_cursor_uses_absolute_ordinals_and_stops_at_the_end() {
    for (start, end) in [(0, 0), (0, 1), (0, 5), (0, 25), (usize::MAX - 2, usize::MAX)] {
        let mut at = start;
        for expected in start..end {
            assert_eq!(column::next_function(&mut at, end), Some(expected));
            assert_eq!(at, expected + 1);
        }
        assert_eq!(column::next_function(&mut at, end), None);
        assert_eq!(at, end);
    }
}

#[test]
fn build_outputs_keep_the_module_pair_and_restrict_replay_to_one_finite_function() {
    use column::CheckStage::*;
    for count in [0, 1, 2, usize::MAX] {
        for module in [false, true] {
            for finite in [false, true] {
                let mut expected = [true; 10];
                expected[..4].copy_from_slice(&[false, finite, module, module]);
                let plan = column::outputs(module, finite, false, count).unwrap();
                assert_eq!(plan.slots, expected);
                use column::{RustFile::*, Writer::*, WriterReceipt};
                let proof = column::ProofFiles { target: 4, script: 5, certificate: 6 };
                assert_eq!(
                    [proof.target, proof.script, proof.certificate].map(|i| column::OUTPUTS[i].as_str()),
                    ["target.mm0", "proof.mm1", "proof.mmb"],
                );
                let expected_writers = if module {
                    [Some(Proof(proof)), Some(Rust(2, Module)), Some(Rust(3, Driver)), Some(Rust(7, Program))]
                } else {
                    [Some(Proof(proof)), Some(Rust(7, Program)), None, None]
                };
                let mut at = 0;
                for (i,writer) in expected_writers.into_iter().flatten().enumerate() {
                    assert_eq!(plan.writer_at(at), Some(writer));
                    let receipt = match writer {
                        Proof(files) => WriterReceipt { first: files.target, second: files.script, count: 2 },
                        Rust(slot, _) => WriterReceipt { first: slot, second: 0, count: 1 },
                    };
                    for wrong in (0..10).chain([usize::MAX]) {
                        for incomplete in [
                            WriterReceipt { first: wrong, ..receipt },
                            WriterReceipt { second: wrong, ..receipt },
                            WriterReceipt { count: wrong, ..receipt },
                        ] {
                            if incomplete != receipt {
                                assert!(!plan.accept_writer(&mut at,incomplete));
                                assert_eq!(at,i);
                            }
                        }
                    }
                    assert!(plan.accept_writer(&mut at,receipt));
                    assert_eq!(at, i+1);
                    assert!(!plan.accept_writer(&mut at,receipt));
                    assert_eq!(at,i+1);
                }
                for _ in 0..2 {
                    assert_eq!(plan.writer_at(at), None);
                    assert!(!plan.accept_writer(&mut at,WriterReceipt { first: 0, second: 0, count: 0 }));
                    assert_eq!(at, if module { 4 } else { 2 });
                }
                for mut past in [4, usize::MAX] {
                    let end = past;
                    assert_eq!(plan.writer_at(past), None);
                    assert!(!plan.accept_writer(&mut past,WriterReceipt { first: 4, second: 5, count: 2 }));
                    assert_eq!(past, end);
                }
                let expected_checks = if finite {
                    &[Circuit, Sample(true), Report(true)][..]
                } else {
                    &[Sample(false), Report(false)][..]
                };
                let mut check_at = 0;
                for (i, &stage) in expected_checks.iter().enumerate() {
                    assert_eq!(plan.next_check(&mut check_at), Some(stage));
                    assert_eq!(check_at, i + 1);
                }
                assert_eq!(plan.next_check(&mut check_at), None);
                assert_eq!(check_at, expected_checks.len());
                if let Some(replay) = column::outputs(module, finite, true, count) {
                    assert_eq!([0,1,2,3].map(|i| replay.writer_at(i)),expected_writers);
                    assert_eq!(replay.writer_at(4),None);
                    let mut check_at = 0;
                    for stage in [Circuit, Sample(true), Replay(proof), Report(true)] {
                        assert_eq!(replay.next_check(&mut check_at), Some(stage));
                    }
                    assert_eq!(replay.next_check(&mut check_at), None);
                    assert_eq!(check_at, 4);
                }
                expected[0] = true;
                assert_eq!(
                    column::outputs(module, finite, true, count).map(|p| p.slots),
                    (finite && count == 1).then_some(expected),
                    "module={module}, finite={finite}, functions={count}"
                );
            }
        }
    }
}

#[test]
fn replay_next_checks_batch_size_and_index_overflow() {
    assert_eq!(column::replay_next(0, 256), Some(256));
    assert_eq!(column::replay_next(256, 1), Some(257));
    assert_eq!(column::replay_next(256, 0), None);
    assert_eq!(column::replay_next(0, 257), None);
    assert_eq!(column::replay_next(usize::MAX - 1, 1), Some(usize::MAX));
    assert_eq!(column::replay_next(usize::MAX - 1, 2), None);
}

fn single_replay(
    genesis: &str, f: &front::Function, rows: &[Vec<u64>], start: usize,
) -> Result<(String, String)> {
    let mut part = None;
    proof::replay(genesis, &f, rows, start, |first, pair| {
        assert_eq!(first, start);
        assert!(part.replace(pair).is_none());
        Ok(())
    })?;
    Ok(part.unwrap())
}

#[test]
fn definition_and_replay_bind_the_name_and_operands_together() {
    let source = ADD.split("module mm2").next().unwrap();
    let first = source.replace("fn add(", "fn replay256(");
    let after = source.split_once(';').unwrap().1
        .replace("fn add(", "fn after(").replace("x=1, y=2", "x=13, y=28");
    let fs = front::parse(&format!("{first}{after}")).unwrap();
    let (_, definitions) = proof::emit("", &fs).unwrap();
    let (_, replay) = single_replay("", &fs[0], &[vec![13,28], vec![1,2]], 256).unwrap();
    fn commands(s: &str) -> Vec<&str> {
        s.lines().filter(|line| line.starts_with("  (arithmetic ")).collect()
    }
    assert_eq!(commands(&definitions), [
        "  (arithmetic 'replay256_witness 's 100 1 99)",
        "  (arithmetic 'replay256_trace1 's 100 2 98)",
        "  (arithmetic 'replay256_sound 'a 1 2 3)",
        "  (arithmetic 'after_witness 's 100 13 87)",
        "  (arithmetic 'after_trace1 's 100 28 72)",
        "  (arithmetic 'after_sound 'a 13 28 41)",
    ]);
    assert_eq!(commands(&replay), [
        "  (arithmetic 'replay256_witness 's 100 13 87)",
        "  (arithmetic 'replay256_trace1 's 100 28 72)",
        "  (arithmetic 'replay256_sound 'a 13 28 41)",
        "  (arithmetic 'replay257_witness 's 100 1 99)",
        "  (arithmetic 'replay257_trace1 's 100 2 98)",
        "  (arithmetic 'replay257_sound 'a 1 2 3)",
    ]);
    assert_eq!(single_replay("", &fs[0], &[vec![13,28], vec![]], 256).unwrap_err(),
        "INVALID_INPUT: wrong arity for replay257");
}

#[test]
fn row_start_distinguishes_scratch_space_from_a_pending_replay() {
    use column::{proof_row_plan as plan, replay_cursor};
    assert_eq!(plan(false,256,3,0,1,[2,0]), (false,0,3));
    assert_eq!(plan(true,256,0,0,1,[2,2]), (true,256,4));
    assert_eq!(plan(true,256,3,2,1,[2,0]), (true,256,0));
    assert_eq!(plan(true,256,0,0,1,[2,0]), (true,256,2));
    assert_eq!(plan(true,256,0,2,1,[2,0]), (true,256,1));
    let deferred = replay_cursor(usize::MAX-7,6,7,2);
    let appended = replay_cursor(usize::MAX-7,6,7,1);
    assert_eq!((deferred.next,deferred.label,deferred.clear), (6,usize::MAX-1,false));
    assert_eq!((appended.next,appended.label,appended.clear), (7,usize::MAX,true));
    assert_eq!(plan(true,appended.label,0,0,1,[2,2]), (true,usize::MAX,4));
}

#[test]
fn replay_dispatch_checks_the_countdown_only_after_the_premises() {
    use column::{Atom::*, BoundError, Countdown, ReplayError, RowError, TraceProgram};
    let templates = column::proof_templates();
    let mut program = TraceProgram {
        name: b"drain", witness: &[5], prefix: 0, nodes: vec![],
        countdown: Some(Countdown { guard: 0, step: 2, invariant: 5, exit: 3 }),
        premises: &[(Param(0), Const(5))], guards: &[], checks: &[], post: &[],
    };
    let reject = |program: &TraceProgram<'_>, input: Vec<u64>, expected| {
        let rows = [input];
        let batch = column::replay_batch(program, &rows, 256);
        let Err(ReplayError::Row(name, error)) = batch.part(&templates, b"", b"") else {
            panic!("expected a row error");
        };
        assert_eq!(name, b"replay256");
        assert_eq!(error, expected);
    };
    reject(&program, vec![], RowError::Arity);
    program.prefix = 1;
    reject(&program, vec![], RowError::Shape);
    program.prefix = 0;
    reject(&program, vec![6], RowError::Bound(BoundError::Premise(6, 5)));
    reject(&program, vec![5], RowError::Shape);

    program.countdown.as_mut().unwrap().guard = 3;
    let rows = [vec![5]];
    let batch = column::replay_batch(&program, &rows, 256);
    let (_, (_, script), _) = batch.part(&templates, b"", b"").unwrap();
    let script = String::from_utf8(script).unwrap();
    let steps: Vec<_> = script.lines().filter(|line| line.starts_with("  (arithmetic ")).collect();
    assert_eq!(steps, [
        "  (arithmetic 'replay256_witness 's 5 5 0)",
        "  (arithmetic 'replay256_trace1 's 5 3 2)",
        "  (arithmetic 'replay256_trace2 's 5 2 3)",
        "  (arithmetic 'replay256_trace3 's 3 3 0)",
        "  (arithmetic 'replay256_trace4 's 3 2 1)",
        "  (arithmetic 'replay256_sound 's 1 3 {0 - 2})",
    ]);

    program.witness = &[];
    program.premises = &[];
    reject(&program, vec![], RowError::Shape);
}

#[test]
fn replay_keeps_absolute_names_and_rejects_invalid_rows() {
    let f = front::parse(ADD).unwrap().remove(0);
    let mut rows = vec![vec![1, 2]; 256];
    rows.push(vec![13, 28]);
    let (first, first_commands) = single_replay("", &f, &rows[..256], 0).unwrap();
    let (last, commands) = single_replay("", &f, &rows[256..], 256).unwrap();
    assert_eq!(first.lines().count(), 256 * 3);
    assert!(first.contains("replay255_sound"));
    assert!(first_commands.contains("'replay255_sound 'a 1 2 3)"));
    assert!(!first.contains("replay256"));
    assert_eq!(last.lines().count(), 3);
    assert!(commands.contains("'replay256_sound 'a 13 28 41)"));
    assert!(single_replay("", &f, &[], 0).is_err());
    assert!(single_replay("", &f, &rows, 0).is_err());
    assert!(single_replay("", &f, &rows[256..], usize::MAX).is_err());
    for bad in [vec![], vec![1], vec![2, 3, 4], vec![101, 0]] {
        assert!(single_replay("", &f, &[bad], 256).is_err());
    }
}

#[test]
fn read_replay_delivers_full_and_partial_batches_in_order() {
    let rows: Vec<_> = (0..257).map(|i| vec![i, u64::MAX - i]).collect();
    for count in [1, 255, 256, 257] {
        let input = serde_json::to_vec(&rows[..count]).unwrap();
        let mut batches = Vec::new();
        let total = proof::read_replay(input.as_slice(), 2, |start, batch| {
            batches.push((start, batch.len()));
            assert_eq!(batch, &rows[start..start + batch.len()]);
            Ok(())
        })
        .unwrap();
        assert_eq!(total, count);
        if count <= 256 {
            assert_eq!(batches, [(0, count)]);
        } else {
            assert_eq!(batches, [(0, 256), (256, 1)]);
        }
    }
}

#[test]
fn read_replay_rejects_invalid_rows_and_incomplete_or_trailing_input() {
    for input in [
        b"".as_slice(),
        b"[]",
        b"[[1]]",
        b"[[1,2],[3,4,5]]",
        b"[[1,18446744073709551616]]",
        b"[[1,\xff]]",
        b"[[1,2]",
        b"[[1,2]][]",
    ] {
        assert!(proof::read_replay(input, 2, |_, _| Ok(())).is_err(), "{input:?}");
    }
    let wide = format!("[[{}0]]", "0,".repeat(4096));
    assert!(proof::read_replay(wide.as_bytes(), 2, |_, _| Ok(())).is_err());
}

#[test]
fn replay_arity_failure_after_a_complete_batch_keeps_the_original_position() {
    for (last, message) in [
        ("[1]", "invalid length 1, expected an array of 2 unsigned words"),
        ("[1,2,3]", "too many input words"),
        ("[1,2,\"x\"]", "invalid type: string \"x\", expected u64"),
    ] {
        let input = format!("[{}{last}]", "[1,2],".repeat(256));
        let mut calls = Vec::new();
        let error = proof::read_replay(input.as_bytes(), 2, |start, rows| {
            calls.push((start, rows.len()));
            Ok(())
        }).unwrap_err();
        assert_eq!(calls, [(0, 256)]);
        assert!(error.starts_with(&format!("INVALID_INPUT: replay {message} at line 1 column ")));
    }
}

#[test]
fn read_replay_stops_on_the_original_consumer_error() {
    let input = serde_json::to_vec(&vec![[1, 2]; 257]).unwrap();
    let mut calls = Vec::new();
    let error = proof::read_replay(input.as_slice(), 2, |start, batch| {
        calls.push((start, batch.len()));
        Err("DIFF_MISMATCH: case 17".into())
    })
    .unwrap_err();
    assert_eq!(calls, [(0, 256)]);
    assert_eq!(error, "DIFF_MISMATCH: case 17");
}

#[test]
fn native_build_remaps_only_the_embedded_source_path() {
    use std::{ffi::OsStr, path::Path};

    let check = |src: &OsStr, bin: &OsStr, mapping: &OsStr| {
        let result = native::compile(Path::new(src), Path::new(bin), |cmd, kind| {
            assert_eq!(kind, "NATIVE_BUILD");
            assert_eq!(cmd.get_program(), "rustc");
            assert_eq!(cmd.get_current_dir(), None);
            assert_eq!(
                cmd.get_args().collect::<Vec<_>>(),
                [
                    OsStr::new("--edition"),
                    OsStr::new("2024"),
                    OsStr::new("--crate-name"),
                    OsStr::new("omega_native"),
                    OsStr::new("-O"),
                    OsStr::new("--remap-path-prefix"),
                    mapping,
                    src,
                    OsStr::new("-o"),
                    bin,
                ]
            );
            Err("NATIVE_BUILD: rustc exited 1: bad input".into())
        });
        assert_eq!(result.unwrap_err(), "NATIVE_BUILD: rustc exited 1: bad input");
    };
    check(
        OsStr::new("out dir/omega-A/impl.rs"),
        OsStr::new("out dir/omega-A/native"),
        OsStr::new("out dir/omega-A/impl.rs=/omega/impl.rs"),
    );
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        check(
            OsStr::from_bytes(b"/tmp/\xff/omega-B/impl.rs"),
            OsStr::from_bytes(b"/tmp/\xff/omega-B/native"),
            OsStr::from_bytes(b"/tmp/\xff/omega-B/impl.rs=/omega/impl.rs"),
        );
    }
}

#[test]
fn native_exchange_writes_arguments_and_requires_one_complete_matching_line() {
    use std::io::Cursor;

    let replies = b"true [41]\nfalse [0]\n";
    let mut drivers = [
        ("native", Vec::new(), Cursor::new(replies)),
        ("module", Vec::new(), Cursor::new(replies)),
    ];
    native::exchange(&mut drivers, 3, 256, &[13, 28], "true [41]").unwrap();
    native::exchange(&mut drivers, 4, 257, &[0], "false [0]").unwrap();
    for (_, input, _) in drivers {
        assert_eq!(input, b"3 13 28\n4 0\n");
    }

    for reply in ["", "true [41]", "true [42]\n", "false [41]\n"] {
        let mut drivers = [
            ("native", Vec::new(), Cursor::new(replies.as_slice())),
            ("module", Vec::new(), Cursor::new(reply.as_bytes())),
        ];
        let error = native::exchange(&mut drivers, 3, 256, &[13, 28], "true [41]").unwrap_err();
        assert!(error.contains("module case 256"), "{error}");
        assert_eq!(drivers[1].1, b"3 13 28\n");
    }
}

#[test]
fn paired_drivers_check_both_statuses_and_keep_the_first_failure() {
    use std::path::Path;
    let programs = [("native", Path::new("p")), ("module", Path::new("m"))];
    for (count, reply, fail, error) in [
        (1, "unused", "", ""),
        (2, "true [3]\n", "", ""),
        (2, "true [3]\nextra\n", "", "extra output from module"),
        (2, "true [3]\n", "m", "module: exit 1"),
        (2, "true [3]\n", "p", "native: exit 1"),
        (2, "true [4]\n", "p", "module case 257"),
        (2, "launch", "p", "failed to start module"),
    ] {
        let mut joined = vec![];
        let result = native::with_drivers(
            &programs[..count],
            |path| {
                let name = path.to_str().unwrap().to_owned();
                if name == "m" && reply == "launch" {
                    return Err("failed to start module".into());
                }
                let line = if name == "p" { "true [3]\n" } else { reply };
                Ok((Vec::new(), line.as_bytes(), name))
            },
            |name| {
                let failed = name == fail;
                joined.push(name);
                if failed { Err("exit 1".into()) } else { Ok(()) }
            },
            |drivers| native::exchange(drivers, 0, 257, &[5], "true [3]"),
        );
        if error.is_empty() {
            result.unwrap();
        } else {
            let actual = result.unwrap_err();
            assert!(actual.contains(error), "{actual}");
        }
        assert_eq!(joined, &["p", "m"][..if reply == "launch" { 1 } else { count }]);
    }
}

#[test]
fn disabled_transfer_returns_initial_state() {
    let f = front::parse(FIRE).unwrap().remove(0);
    let mut args = f.witness.clone();
    let (yes, v) = native::interpret(&f, &args).unwrap();
    assert!(yes);
    assert_eq!(v, [1, 3, 0, 0, 0, 0, 0, 0]);
    args[8] = 3;
    let (yes, v) = native::interpret(&f, &args).unwrap();
    assert!(!yes);
    assert_eq!(v, [2, 0, 0, 0, 0, 0, 0, 0]);
}
#[test]
fn all_lanes_and_both_branches() {
    let functions = front::parse(FIRE).unwrap();
    let f = &functions[0];
    assert_eq!(f.nodes.len(), 16);
    let mut seed = 41;
    let mut covered = [false; 2];
    let sample = native::sampler(f);
    for k in 0..1000 {
        let args = sample(k, &mut seed).unwrap();
        let (yes, v) = native::interpret(f, &args).unwrap();
        covered[usize::from(yes)] = true;
        let enabled = (0..8).all(|i| args[i] >= args[i + 8]);
        assert_eq!(enabled, yes);
        for i in 0..8 {
            let expected = if enabled {
                args[i] - args[i + 8] + args[i + 16]
            } else {
                args[i]
            };
            assert_eq!(v[i], expected);
        }
    }
    assert_eq!(covered, [true, true]);
}
#[test]
fn shared_order_prefix_produces_one_borrow_chain_per_distinct_step() {
    let src = "fn span(a:U64,b:U64,c:U64,d:U64)->U64 witness(a=0,b=1,c=2,d=3)
        requires a<=b && b<=c && c<=d
        ensures result==d-a { let early=c-a; return d-a; }";
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let mut circuit = finite::Circuit::default();
    circuit.lower(&f).unwrap();
    let rows = circuit.order_bits(&f).unwrap();
    assert_eq!(rows.len(), 128);
    for (i, row) in rows.iter().enumerate() {
        let bit = 3 + (i % 64) as u16;
        let mid = bit + 64 * (1 + (i / 64) as u16);
        assert_eq!(row.inputs, [bit, mid, mid + 64]);
    }
    let bundle = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&bundle.ocirc, &bundle.witness, &bundle.lrat).unwrap();
}

#[test]
fn debit_chains_stop_exactly_when_the_unguarded_sum_covers_the_payment() {
    use column::{Atom::*, Interval, Node, Op};
    let node = Node::Binary(Op::Sub, Temp(0), Param(1));
    for (floor, lo, hi, want) in [
        (3, 2, 6, Some(Param(1))), (3, 2, 5, None), (u64::MAX, 1, u64::MAX, None),
    ] {
        let ranges = [Interval {lo: floor, hi: floor}, Interval {lo, hi}];
        assert_eq!(column::debit_input(node, Param(0), &ranges), want);
    }
    assert_eq!(column::remainder(&[], Node::Binary(Op::Sub, Temp(usize::MAX), Param(1))), None);
}

#[test]
fn exact_sum_debits_keep_checks_and_follow_the_actual_operand() {
    use front::{Atom::*, Node, Op};
    let left = Node::Binary(Op::Add, Param(0), Temp(0));
    let sub = |a| Node::Binary(Op::Sub, Temp(1), a);
    let prefix = [Node::Binary(Op::Add, Param(1), Const(1)), left];
    assert_eq!(column::remainder(&prefix, sub(Param(0))), Some(Temp(0)));
    assert_eq!(column::remainder(&prefix, sub(Temp(0))), Some(Param(0)));
    assert_eq!(column::remainder(&prefix, sub(Const(0))), None);
    assert_eq!(column::remainder(&prefix[..1], sub(Param(0))), None);
    for high in [true, false] {
        let limb = Node::Limb {op: Op::Add, x: Param(0), y: Temp(0), carry: Const(0), high};
        assert_eq!(column::remainder(&[left,limb], sub(Param(0))), None);
    }
    for (ty, limit, expression, args, reason) in [
        ("U64", u64::MAX, "a+b-b", [u64::MAX,1,0], "OBL_HORIZON_U64"),
        ("U64", 9, "a+b-c", [0,0,1], "OBL_SUB_EXACT"),
        ("Nat[8]", 252, "a+b-b", [252,4,0], "bit width"),
    ] {
        let src = format!("fn f(a:{ty},b:{ty},c:{ty})->{ty}
            witness(a=3,b=2,c=2) requires a<={limit} && b<=4 && c<=4
            ensures result==a {{let dead={expression};return a;}}");
        let f = front::parse(&src).unwrap().remove(0);
        assert!(proof::validate(&f).unwrap_err().contains(reason));
        assert!(native::interpret(&f,&args).is_err());
        assert_eq!(circuit_flags(&f,&args), (true,true,true));
    }
}

#[test]
fn exact_sum_debits_prove_the_full_chain_and_reuse_the_remaining_range() {
    let max = u64::MAX / 2;
    for (expr, low, cap) in [
        ("a+b-b", 0, max), ("b+a-b", 0, max), ("b+b-b", 0, max),
        ("10-(a+b-b)", 0, 9), ("(b+a-b)-2", 2, 9),
    ] {
        let src = format!("fn f(a:U64,b:U64)->U64 witness(a=3,b=2)
            requires {low}<=a && a<={cap} && b<={cap}
            ensures result=={expr} {{return {expr};}}");
        let f = front::parse(&src).unwrap().remove(0);
        proof::validate(&f).unwrap();
        let bundle = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&bundle.ocirc, &bundle.witness, &bundle.lrat).unwrap();
        for a in [low,3,cap-1,cap] {
            for b in [0,1,cap-1,cap] {
                let y = match expr {
                    "b+b-b" => b, "10-(a+b-b)" => 10-a, "(b+a-b)-2" => a-2, _ => a,
                };
                let expected = (true,vec![y]);
                assert_eq!(native::interpret(&f,&[a,b]).unwrap(),expected);
                assert_eq!(bundle.observe(&[a,b]).unwrap(),expected);
            }
        }
        assert!(bundle.observe(&[cap+1,1]).is_err());
        if expr == "a+b-b" {
            let mut invalid = bundle.lrat.clone();
            let minus = invalid.iter().position(|&c| c == b'-').unwrap();
            invalid.remove(minus);
            assert!(omegamm0_core::verify_finite(&bundle.ocirc, &bundle.witness, &invalid).is_err());
        }
    }
}

#[test]
fn subtracting_a_range_keeps_the_overflow_at_its_lower_endpoint() {
    let take = |offset| {
        let src = format!("fn take(y:U64)->U64 witness(y=5) requires y<=5
            ensures result==(5-y)+{offset} {{return (5-y)+{offset};}}");
        front::parse(&src).unwrap().remove(0)
    };
    let bad = take(u64::MAX);
    assert_eq!(native::interpret(&bad, &[5]).unwrap(), (true, vec![u64::MAX]));
    assert!(native::interpret(&bad, &[0]).is_err());
    assert_eq!(bad.validate(), Err(column::ValidationError::Node(1,1)));
    assert_eq!(circuit_flags(&bad, &[0]), (true,true,true));

    let good = take(u64::MAX - 5);
    proof::validate(&good).unwrap();
    let b = finite::encode(&good).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for y in 0..=5 {
        let want = (true, vec![u64::MAX - y]);
        assert_eq!(native::interpret(&good, &[y]).unwrap(), want);
        assert_eq!(b.observe(&[y]).unwrap(), want);
    }
    assert!(b.observe(&[6]).is_err());
}

#[test]
fn interval_debits_cover_touching_bounds_and_computed_subtrahends() {
    for (lo, hi, cap, rhs, offset) in [(5,12,5,"y",0), (8,15,8,"y",0), (5,12,4,"(y+1)",1)] {
        let src = format!("fn debit(x:U64,y:U64)->U64 witness(x={lo},y={cap})
            requires {lo}<=x && x<={hi} && y<={cap}
            ensures result==x-{rhs} {{return x-{rhs};}}");
        let f = front::parse(&src).unwrap().remove(0);
        proof::validate(&f).unwrap();
        let b = finite::encode(&f).unwrap_or_else(|e| panic!("{src}: {e}"));
        omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
        for x in lo..=hi {
            for y in 0..=cap {
                let expected = (true, vec![x - (y + offset)]);
                assert_eq!(native::interpret(&f, &[x,y]).unwrap(), expected);
                assert_eq!(b.observe(&[x,y]).unwrap(), expected);
            }
        }
        assert!(b.observe(&[lo-1,cap]).is_err());
        let bad = src.replace(&format!("{lo}<=x"), &format!("{}<=x", lo-1));
        let bad = front::parse(&bad).unwrap().remove(0);
        assert!(proof::validate(&bad).unwrap_err().contains("OBL_SUB_EXACT"));
        assert_eq!(circuit_flags(&bad, &[lo-1,cap]), (true, true, true));
    }
}

#[test]
fn interval_debits_respect_the_guard_and_local_call_source() {
    let src = "fn small(x:U64,y:U64)->U64 witness(x=5,y=5) requires y<=x
            ensures result==x-y {return x-y;}
        fn debit(x:U64,y:U64)->(bool,U64) witness(x=5,y=5)
            requires 5<=x && x<=12 && y<=9
            ensures result.0==true ==> (y<=5 && result.1==x-y)
            ensures result.0==false ==> (exists i in 0..1 => 5<y) && result.1==x
            {if y<=5 {return (true,small(x,y));} else {return (false,x);}}";
    let f = front::parse(src).unwrap().remove(1);
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for y in 0..=9 {
        let expected = if y <= 5 { (true, vec![5-y]) } else { (false, vec![5]) };
        assert_eq!(b.observe(&[5,y]).unwrap(), expected);
        assert_eq!(native::interpret(&f, &[5,y]).unwrap(), expected);
    }
    let bad = src.replace("x-y", "x").replace("5<=x", "4<=x");
    let f = front::parse(&bad).unwrap().remove(1);
    assert!(proof::validate(&f).unwrap_err().contains("call precondition"));
    assert_eq!(circuit_flags(&f, &[4,5]), (true, true, true));
    assert_eq!(circuit_flags(&f, &[4,6]), (true, false, false));
}

#[test]
fn word_intervals_reach_the_next_subtraction_and_width_check() {
    let cases: [(&str, &str, &str, u64, u64, fn(u64) -> u64); 5] = [
        ("U64", "x<=7", "x+1-1", 0, 7, |x| x),
        ("U64", "5<=x && x<=12", "(x-3)-2", 5, 12, |x| x-5),
        ("U64", "x<=12", "select(x<=5,5,x)-5", 0, 12, |x| x.max(5)-5),
        ("U64", "x<=12", "select(5<=x,x,5)-5", 0, 12, |x| x.max(5)-5),
        ("Nat[8]", "5<=x", "(x-5)+5", 5, 255, |x| x),
    ];
    for (ty, condition, expr, lo, hi, value) in cases {
        let src = format!("fn delta(x:{ty})->{ty} witness(x=5) requires {condition}
            ensures result=={expr} {{return {expr};}}");
        let f = front::parse(&src).unwrap().remove(0);
        proof::validate(&f).unwrap();
        let b = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
        for x in lo..=hi {
            let expected = (true, vec![value(x)]);
            assert_eq!(native::interpret(&f, &[x]).unwrap(), expected);
            assert_eq!(b.observe(&[x]).unwrap(), expected);
        }
    }
    for (ty, condition, expr, x, error) in [
        ("U64", "x<=7", "x+1-2", 0, "OBL_SUB_EXACT"),
        ("U64", "4<=x && x<=12", "(x-3)-2", 4, "OBL_SUB_EXACT"),
        ("U64", "x<=12", "select(x<=4,4,x)-5", 0, "OBL_SUB_EXACT"),
        ("Nat[8]", "5<=x", "(x-5)+6", 255, "bit width"),
        ("U64", "x<=7", "select(x<=x,1,x-1)", 0, "OBL_SUB_EXACT"),
    ] {
        let src = format!("fn delta(x:{ty})->{ty} witness(x=5) requires {condition}
            ensures result==x {{let unused={expr}; return x;}}");
        let f = front::parse(&src).unwrap().remove(0);
        assert!(proof::validate(&f).unwrap_err().contains(error), "{expr}");
        assert!(native::interpret(&f, &[x]).is_err());
        assert_eq!(circuit_flags(&f, &[x]), (true, true, true));
    }
}

#[test]
fn word_intervals_follow_the_success_guard_and_exact_operand_identity() {
    let guard = "fn delta(x:U64)->(bool,U64) witness(x=5) requires x<=12
        ensures result.0==true ==> (x>=5 && result.1==(x-3)-2)
        ensures result.0==false ==> (exists i in 0..1 => x<5) && result.1==x
        {if x>=5 {return (true,(x-3)-2);} else {return (false,x);}}";
    let f = front::parse(guard).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for x in 0..=12 {
        let expected = if x>=5 { (true, vec![x-5]) } else { (false, vec![x]) };
        assert_eq!(native::interpret(&f, &[x]).unwrap(), expected);
        assert_eq!(b.observe(&[x]).unwrap(), expected);
    }
    let src = "fn compare(x:U64,y:U64)->U64 witness(x=0,y=0) requires x<=3 && y<=3
        ensures result==select(x<=x,1,0)-1 {return select(x<=x,1,0)-1;}";
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    assert_eq!(b.observe(&[1,0]).unwrap(), (true, vec![0]));
    let f = front::parse(&src.replace("x<=x", "x<=y")).unwrap().remove(0);
    assert!(proof::validate(&f).unwrap_err().contains("OBL_SUB_EXACT"));
    assert_eq!(circuit_flags(&f, &[1,0]), (true, true, true));
}

#[test]
fn input_ranges_match_reachability_before_and_after_guards() {
    use column::{Atom::*, Interval};
    let full = Interval { lo: 0, hi: u64::MAX };
    let links = [(0,1), (1,2), (2,0), (0,2), (1,0), (2,1)];
    for mask in 0..64 {
        let mut edges = vec![(Param(0), Param(0)), (Param(1), Temp(0)),
            (Param(usize::MAX), Param(1)), (Param(2), Param(3))];
        let mut path = [[false; 3]; 3];
        for (k, &(a,b)) in links.iter().enumerate() {
            if mask & (1 << k) != 0 {
                edges.push((Param(a), Param(b)));
                path[a][b] = true;
            }
        }
        // Warshall closure, independent of edge order and endpoint updates.
        for k in 0..3 {
            path[k][k] = true;
            for i in 0..3 {
                for j in 0..3 {
                    path[i][j] |= path[i][k] && path[k][j];
                }
            }
        }
        edges.push((Const(5), Param(0)));
        for high in [4, 250] {
            let guard = [(Param(2), Const(high))];
            let mut rs = [full; 3];
            column::propagate(&edges, &[], &mut rs);
            for i in 0..3 {
                assert_eq!(rs[i], Interval { lo: if path[0][i] { 5 } else { 0 }, hi: u64::MAX });
            }
            column::propagate(&edges, &guard, &mut rs);
            for i in 0..3 {
                assert_eq!(rs[i], Interval {
                    lo: if path[0][i] { 5 } else { 0 },
                    hi: if path[i][2] { high } else { u64::MAX },
                });
            }
        }
    }
    column::propagate(&[], &[(Const(1), Param(0))], &mut []);
    let mut one = [full];
    column::propagate(&[], &[(Const(9), Param(0)), (Param(0), Const(7))], &mut one);
    assert_eq!(one, [Interval { lo: 9, hi: 7 }]);
}

#[test]
fn input_ranges_propagate_both_endpoints_from_the_same_snapshot() {
    use column::{Atom::*, Interval};
    for (floor, cap) in [(5,7), (7,7), (9,7), (u64::MAX,0)] {
        let mut rs = [Interval { lo:floor, hi:u64::MAX }, Interval { lo:0, hi:cap }];
        column::propagate(&[], &[(Param(0), Param(1))], &mut rs);
        assert_eq!(rs, [Interval { lo:floor, hi:cap }; 2]);
    }
}

#[test]
fn input_ranges_and_sampling_follow_the_last_guard_back_to_the_first_input() {
    let src = "fn bonus(a:Nat[8],b:Nat[8],c:Nat[8])->(bool,Nat[8])
        witness(a=1,b=2,c=3) requires a<=b && b<=c && c<=250
        ensures result.0==true ==> (c<=7 && result.1==a+248)
        ensures result.0==false ==> (exists i in 0..1 => 7<c) && result.1==a
        {if c<=7 {return (true,a+248);} else {return (false,a);}}";
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let mut ranges = proof::input_ranges(&f);
    assert_eq!(ranges, [column::Interval { lo:0, hi:250 }; 3]);
    column::propagate(&f.requires, &f.guard, &mut ranges);
    assert_eq!(ranges, [column::Interval { lo:0, hi:7 }; 3]);

    let mut seed = 0x6a09e667f3bcc909;
    let sample = native::sampler(&f);
    let circuit = finite::encode(&f).unwrap();
    for k in 0..=5 {
        let args = sample(k, &mut seed).unwrap();
        let (point, answer) = match k {
            2 => (250, (false, vec![250])),
            5 => (7, (true, vec![255])),
            _ => continue,
        };
        assert_eq!(args, [point; 3]);
        assert_eq!(native::interpret(&f, &args).unwrap(), answer);
        assert_eq!(circuit.observe(&args).unwrap(), answer);
    }
}

#[test]
fn input_ranges_follow_directed_chains_without_rewriting_the_filter() {
    use column::{Atom::*, Interval};
    let src = "fn pad(x:Nat[8],y:Nat[8])->Nat[8] witness(x=3,y=4)
        requires x<=y && y<=250 ensures result==x+5 {return x+5;}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(proof::input_ranges(&f), [Interval { lo: 0, hi: 250 }; 2]);
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    assert_eq!(b.observe(&[250,250]).unwrap(), (true, vec![255]));
    assert!(b.observe(&[249,248]).is_err());
    assert!(!f.requires.contains(&(Param(0), Const(250))));

    let [a,b,c,d] = [Param(0),Param(1),Param(2),Param(3)];
    let mut chain = front::Function {
        inputs: 4,
        requires: vec![(a,b),(c,b),(b,c),(Const(5),a),(c,Const(250)),
            (d,Temp(0)),(Temp(0),Const(0))],
        ..Default::default()
    };
    let bounded = Interval { lo: 5, hi: 250 };
    let full = Interval { lo: 0, hi: u64::MAX };
    for _ in 0..2 {
        assert_eq!(proof::input_ranges(&chain), [bounded,bounded,bounded,full]);
        chain.requires.reverse();
    }
    let reversed = front::parse(&src.replace("x<=y", "y<=x")).unwrap().remove(0);
    assert!(proof::validate(&reversed).unwrap_err().contains("bit width"));
    assert_eq!(native::interpret(&reversed, &[251,250]).unwrap_err(), "INVALID_INPUT: bit width");
}

#[test]
fn input_ranges_keep_expired_rows_and_check_both_arithmetic_limits() {
    use column::{Atom::Param, Interval};
    let src = "fn margin(first:Nat[8],tick:Nat[8],last:Nat[8])->(bool,Reg[2,8])
        witness(first=5,tick=7,last=10) requires 5<=first && first<=tick && last<=250
        ensures result.0==true ==> (last>=tick && result.1[0]==tick-5 && result.1[1]==tick+5)
        ensures result.0==false ==> (exists i in 0..1 => last<tick) && result.1==[0,0]
        {if last>=tick {return (true,[tick-5,tick+5]);} else {return (false,[0,0]);}}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(proof::interval(Param(1), &f, &[]), Interval { lo: 5, hi: 255 });
    let sample = native::sampler(&f);
    assert_eq!(sample(2, &mut 17).unwrap(), [255,255,250]);
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for (args, active, output) in [
        ([5,5,5], true, [0,10]), ([5,250,250], true, [245,255]),
        ([5,255,250], false, [0,0]), ([5,5,4], false, [0,0]),
    ] {
        let expected = (active, output.to_vec());
        assert_eq!(native::interpret(&f, &args).unwrap(), expected);
        assert_eq!(b.observe(&args).unwrap(), expected);
    }
    for (bad, args, reason, failure) in [
        (src.replace("5<=first","4<=first"), [4,4,199], "OBL_SUB_EXACT",
            "PROOF_GAP: invalid arithmetic in reference evaluator"),
        (src.replace("last<=250","last<=251"), [127,251,251], "bit width",
            "INVALID_INPUT: bit width"),
    ] {
        let f = front::parse(&bad).unwrap().remove(0);
        assert!(proof::validate(&f).unwrap_err().contains(reason));
        assert_eq!(native::interpret(&f, &args).unwrap_err(), failure);
        assert_eq!(circuit_flags(&f, &args), (true,true,true));
    }
}

#[test]
fn input_ranges_isolate_predicates_and_guard_only_call_checks() {
    use column::{Atom::*, Node, Op};
    let mut f = front::Function {
        inputs: 2, witness: vec![5,5], requires: vec![(Param(1),Const(250))],
        guard: vec![(Param(0),Param(1))], fallback: vec![Const(0)],
        ..Default::default()
    };
    f.checks.push(((Param(0),Const(250)), column::Origin::Call));
    proof::validate(&f).unwrap();
    f.nodes.push(Node::Binary(Op::Add, Param(0), Const(5)));
    proof::validate(&f).unwrap();
    f.predicate_len = 1;
    assert_eq!(proof::validate(&f).unwrap_err(), "PROOF_GAP: OBL_HORIZON_U64 node 0");
    f.nodes[0] = Node::Binary(Op::Sub, Param(1), Param(0));
    assert_eq!(proof::validate(&f).unwrap_err(), "PROOF_GAP: OBL_SUB_EXACT node 0");
    f.predicate_len = 0;
    f.nodes[0] = Node::Select { left: Param(0), right: Const(0), yes: Const(0), no: Param(0) };
    f.requires.push((Const(251),Param(0)));
    assert!(proof::validate(&f).unwrap_err().contains("call precondition"));
}

#[test]
fn order_paths_match_all_four_input_graphs_and_break_ties_by_source_order() {
    use column::Atom::Param;
    let mut f = front::parse("fn diff(a:U64,b:U64,c:U64,d:U64)->U64
        witness(a=1,b=1,c=1,d=1) requires a<=d ensures result==d-a {return d-a;}")
        .unwrap().remove(0);
    // Independent all-pairs distances, including unreachable and cyclic cases.
    for mask in 0u16..4096 {
        f.requires.clear();
        let mut distances = [[8; 4]; 4];
        let mut bit = 0;
        for (i,row) in distances.iter_mut().enumerate() {
            for (j,dist) in row.iter_mut().enumerate() {
                if i == j {
                    *dist = 0;
                } else {
                    if mask & (1 << bit) != 0 {
                        f.requires.push((Param(i),Param(j)));
                        *dist = 1;
                    }
                    bit += 1;
                }
            }
        }
        for k in 0..4 {
            for i in 0..4 {
                for j in 0..4 {
                    distances[i][j] = distances[i][j].min(distances[i][k] + distances[k][j]);
                }
            }
        }
        for (i,row) in distances.iter().enumerate() {
            for (j,&dist) in row.iter().enumerate() {
                let result = f.order_path(Param(i),Param(j));
                if (2..4).contains(&dist) {
                    let path = result.unwrap();
                    assert_eq!((path[0],path[dist],path.len()),(Param(i),Param(j),dist+1));
                    assert!(path.windows(2).all(|w| f.requires.contains(&(w[0],w[1]))));
                } else {
                    assert_eq!(result,None);
                }
            }
        }
    }
    let [a,b,c,d] = [Param(0),Param(1),Param(2),Param(3)];
    f.requires = vec![(a,c),(a,b),(b,d),(a,b),(c,d)];
    assert_eq!(f.order_path(a,d),Some(vec![a,c,d]));
    f.requires.swap(0,1);
    assert_eq!(f.order_path(a,d),Some(vec![a,b,d]));
    f.requires = vec![(a,b),(a,c),(b,c),(c,d)];
    assert_eq!(f.order_path(a,d),Some(vec![a,c,d]));

    // The first queued input has no outgoing edge. The second must
    // restart its own edge cursor, and guards must follow premises.
    let premises = [(a,b),(a,c)];
    let guards = [(c,d)];
    assert_eq!(column::order_path(a,d,4,false,&premises,&guards),Some(vec![a,c,d]));
    assert_eq!(column::order_path(a,d,4,false,&premises,&[]),None);
}

#[test]
fn order_search_distinguishes_literal_evidence_from_derived_bounds() {
    use column::Atom::{Const, Param, Temp};
    let [a,b,c] = [Param(0),Param(1),Param(2)];
    let edges = [(a,b),(b,c)];
    for (extra,needed) in [
        (vec![(a,Const(4)),(Const(4),c)],false),
        (vec![(a,Const(5)),(Const(4),c)],true),
        (vec![(a,Const(0))],false),
        (vec![(Const(u64::MAX),c)],false),
        (vec![(a,c)],false),
        (vec![(c,a)],true),
        (vec![(Temp(0),c),(a,Temp(2))],true),
        (vec![(b,Const(4)),(Const(4),b)],true),
    ] {
        assert_eq!(column::needs_path(a,c,3,false,&edges,&extra), needed);
        assert_eq!(column::needs_path(a,c,3,false,&extra,&edges), needed);
    }
    for edge in [Const(0), Const(4), Const(u64::MAX)] {
        let premises = [(a,b), (a,edge)];
        let guards = [(b,c), (edge,c)];
        assert_eq!(column::order_path(a,c,3,false,&premises,&guards),None);
        assert_eq!(column::order_path(a,c,3,false,&guards,&premises),None);
    }
    let upper = [(a,b), (a,Const(4)), (a,Const(8))];
    let lower = [(b,c), (Const(4),c), (Const(1),c)];
    assert_eq!(column::order_path(a,c,3,false,&upper,&lower),None);
    assert_eq!(column::order_path(a,c,3,false,&lower,&upper),None);
    let premises = [(a,b), (a,Const(5)), (a,Const(8))];
    let guards = [(b,c), (Const(4),c), (Const(1),c)];
    assert_eq!(column::order_path(a,c,3,false,&premises,&guards),Some(vec![a,b,c]));
    assert!(!column::needs_path(a,c,3,true,&edges,&[]));
    for invalid in [a,Const(2),Temp(2),Param(3)] {
        assert!(!column::needs_path(a,invalid,3,false,&edges,&[]));
    }
}

#[test]
fn order_paths_use_directed_parameter_edges_and_preserve_the_filter() {
    use column::Atom::{Const, Param, Temp};
    let src = "fn window(first:Nat[8],tick:Nat[8],last:Nat[8])->Nat[8]
        witness(first=5,tick=5,last=5) requires tick<=last && tick<=first && first<=tick
        ensures result==last-first {return last-first;}";
    let mut f = front::parse(src).unwrap().remove(0);
    let [a, b, c] = [Param(0), Param(1), Param(2)];
    let path = |f: &front::Function| f.order_path(a, c);
    let original = f.requires.clone();
    assert_eq!(path(&f), Some(vec![a,b,c]));
    assert_eq!(f.order_path(c, a), None);
    assert_eq!(f.order_path(b, b), None);
    proof::validate(&f).unwrap();
    let bundle = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&bundle.ocirc, &bundle.witness, &bundle.lrat).unwrap();
    assert_eq!(bundle.observe(&[5,5,5]).unwrap(), (true, vec![0]));
    assert_eq!(bundle.observe(&[0,0,255]).unwrap(), (true, vec![255]));
    assert!(bundle.observe(&[0,1,2]).is_err());
    assert!(bundle.observe(&[1,1,0]).is_err());
    assert_eq!(f.requires, original);
    assert!(!f.requires.contains(&(a, c)));

    for edges in [
        vec![(c,b),(b,a)], vec![(a,b),(c,b)], vec![(a,b),(b,a)],
        vec![(a,b),(Const(1),c)], vec![(a,b),(Temp(1),c)],
        vec![(a,Param(3)),(Param(3),c)],
    ] {
        f.requires = edges;
        assert_eq!(path(&f), None);
        assert_eq!(proof::validate(&f).unwrap_err(), "PROOF_GAP: OBL_SUB_EXACT node 0");
    }
    f.requires = vec![(a,b)];
    f.guard = vec![(b,c)];
    assert_eq!(path(&f), None);
    assert!(proof::validate(&f).is_err());
}

#[test]
fn proof_targets_preserve_mixed_sources_and_project_only_adjacent_steps() {
    use column::{Atom::*, Node::Binary, Op::*, Origin};
    let [a,b,c,d] = [Param(0),Param(1),Param(2),Param(3)];
    let mut f = front::Function {
        inputs: 4, requires: vec![(a,b),(b,c),(c,d)],
        nodes: vec![Binary(Add,a,b),Binary(Sub,Temp(0),a),Binary(Sub,d,a)],
        checks: vec![((b,d),Origin::Width),((a,c),Origin::Call),((a,d),Origin::Call)],
        ..front::Function::default()
    };
    assert_eq!(f.proof_targets(true), [(b,a)]);
    assert_eq!(f.proof_targets(false), [(a,d),(a,c),(a,d)]);
    let path = f.order_path(a,d).unwrap();
    assert_eq!(column::chain_span(&path,0),Some(((a,a,b),1)));
    assert_eq!(column::chain_span(&path,1),Some(((a,b,c),2)));
    assert_eq!(column::chain_span(&path,2),Some(((a,c,d),3)));
    for (p,i) in [(&path[..0],0),(&path[..1],0),(&path[..],3),(&path[..],usize::MAX)] {
        assert_eq!(column::chain_span(p,i),None);
    }
    f.requires.push((a,Const(0)));
    assert!(f.proof_targets(true).is_empty());
    f.nodes.clear();
    assert_eq!(f.proof_targets(false), [(a,c),(a,d)]);
}

#[test]
fn order_targets_join_success_edges_without_restricting_fallback() {
    use column::Atom::Param;
    let [a,b,c,d] = [Param(0),Param(1),Param(2),Param(3)];
    for (requires, guard, failure, inactive) in [
        ("b<=c && c<=d", "a<=b", "b<a", [7,5,6,6]),
        ("a<=b && c<=d", "b<=c", "c<b", [5,7,2,3]),
        ("b<=c && a<=b", "c<=d", "d<c", [5,7,8,3]),
        ("b<=c && a<=b && b<=a", "c<=d", "d<c", [5,5,7,3]),
    ] {
        let src = format!("fn span(a:Nat[8],b:Nat[8],c:Nat[8],d:Nat[8])->(bool,Nat[8])
            witness(a=2,b=2,c=2,d=2) requires {requires}
            ensures result.0==true ==> ({guard} && result.1==d-a)
            ensures result.0==false ==> (exists i in 0..1 => {failure}) && result.1==0
            {{if {guard} {{return (true,d-a);}} else {{return (false,0);}}}}");
        let f = front::parse(&src).unwrap().remove(0);
        assert_eq!(f.proof_targets(false), [(a,d)]);
        assert_eq!(f.order_path(a, d), Some(vec![a,b,c,d]));
        assert_eq!(f.order_path(d, a), None);
        assert!(!f.requires.contains(&(a,d)));
        proof::validate(&f).unwrap();
        let bundle = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&bundle.ocirc, &bundle.witness, &bundle.lrat).unwrap();
        for (args, active, result) in [(inactive,false,0), ([5,5,7,8],true,3), ([2;4],true,0)] {
            let expected = (active, vec![result]);
            assert_eq!(native::interpret(&f, &args).unwrap(), expected);
            assert_eq!(bundle.observe(&args).unwrap(), expected);
        }
    }
}

#[test]
fn order_targets_include_call_checks_without_arithmetic_and_reject_reversed_edges() {
    use column::Atom::Param;
    let src = "fn echo(x:Nat[8],y:Nat[8])->Nat[8] witness(x=3,y=8)
        requires x<=y ensures result==x {return x;}
        fn pick(a:Nat[8],b:Nat[8],c:Nat[8])->(bool,Nat[8])
        witness(a=3,b=5,c=8) requires a<=b
        ensures result.0==true ==> (b<=c && result.1==a)
        ensures result.0==false ==> (exists i in 0..1 => c<b) && result.1==0
        {if b<=c {return (true,echo(a,c));} else {return (false,0);}}";
    let f = front::parse(src).unwrap().pop().unwrap();
    assert!(f.nodes.is_empty());
    assert_eq!(f.proof_targets(false), [(Param(0),Param(2))]);
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for (args, expected) in [([3,5,8],(true,vec![3])), ([5,7,3],(false,vec![0]))] {
        assert_eq!(native::interpret(&f, &args).unwrap(), expected);
        assert_eq!(b.observe(&args).unwrap(), expected);
    }
    assert!(b.observe(&[5,3,8]).is_err());
    for wrong in [src.replace("b<=c","c<=b").replace("c<b","b<c"),
                  src.replace("b<=c","c<=c").replace("c<b","c<c")] {
        let bad = front::parse(&wrong).unwrap().pop().unwrap();
        assert!(proof::validate(&bad).unwrap_err().contains("call precondition"));
        assert!(native::interpret(&bad, &[5,7,3]).is_err());
        assert!(finite::encode(&bad).is_err());
    }
}

#[test]
fn order_targets_exclude_predicate_nodes_limbs_and_unrelated_checks() {
    use column::{Atom::*, Node, Op, OrderSource::{Check, Guard, Node as Step, Premise}};
    let (a,b) = (Param(0), Param(2));
    let eligible = |source| column::order_pair(source, 3, 1, true, false);
    let sub = Node::Binary(Op::Sub, b, a);
    assert_eq!(eligible(Step(1,sub)), Some((a,b)));
    assert_eq!(eligible(Step(0,sub)), None);
    for high in [true,false] {
        let limb = Node::Limb { op: Op::Sub, x: b, y: a, carry: Const(0), high };
        assert_eq!(eligible(Step(1,limb)), None);
    }
    assert_eq!(eligible(Check((a,b),false)), None);
    assert_eq!(eligible(Check((a,b),true)), Some((a,b)));
    for bound in [(a,Temp(2)), (Const(0),b), (a,Param(3))] {
        assert_eq!(eligible(Guard(bound)), None);
        assert_eq!(eligible(Premise(bound)), None);
    }
    assert_eq!(column::order_pair(Guard((a,b)), 3, 0, false, false), None);
    assert_eq!(column::order_pair(Guard((a,b)), 3, 0, true, true), None);
}

#[test]
fn order_paths_leave_direct_guard_and_interval_proofs_alone() {
    use column::Atom::{Const, Param};
    let src = "fn span(a:U64,b:U64,c:U64)->U64 witness(a=1,b=2,c=3)
        requires a<=b && b<=c ensures result==c-a {return c-a;}";
    let mut f = front::parse(src).unwrap().remove(0);
    let [a,b,c] = [Param(0), Param(1), Param(2)];
    for (premises, guard) in [
        (vec![(a,c)], vec![]), (vec![], vec![(a,c)]),
        (vec![(a,Const(2)),(Const(2),c)], vec![]),
    ] {
        f.requires = vec![(a,b),(b,c)];
        f.requires.extend(premises);
        f.guard = guard;
        if !f.guard.is_empty() {
            assert_eq!(f.order_path(a, c), Some(vec![a,b,c]));
            f.fallback = vec![Const(0)];
        }
        assert_eq!(f.order_path(a, c), None);
        proof::validate(&f).unwrap();
        f.fallback.clear();
    }
    f.requires = vec![(a,b),(b,c),(b,Const(2)),(Const(2),b)];
    assert_eq!(f.order_path(a, c), Some(vec![a,b,c]));
    proof::validate(&f).unwrap();
}

#[test]
fn arithmetic_limits_cover_flags_extremes_and_operand_identity() {
    use column::{Atom::*, Interval, Node::*, Op::*, Origin::Width, ValidationError::*,
                 ValidationScope, Compiled};
    let max = u64::MAX;
    let cap = |hi| Interval { lo: 0, hi };
    let (x,y,carry) = (Param(0),Param(1),Param(2));
    let exact = |node,a,b,c,pre: &[column::Edge],expected: std::result::Result<Interval,u64>| {
        let run = |lo,hi| {
            let checks = [((Const(lo),Temp(0)),Width),((Temp(0),Const(hi)),Width)];
            Compiled { nodes: vec![node],requires: pre.to_vec(),checks: checks.to_vec(),..front::Function::default() }
                .validation_run(&mut [a,b,cap(c)])
        };
        match expected {
            Err(code) => assert_eq!(run(0,max),Err(Node(0,code)),"{node:?}"),
            Ok(Interval { lo,hi }) => {
                assert_eq!(run(lo,hi),Ok(()),"{node:?}");
                if lo < max { assert_eq!(run(lo+1,hi),Err(Check(0)),"{node:?}"); }
                if hi > 0 { assert_eq!(run(lo,hi-1),Err(Check(1)),"{node:?}"); }
            }
        }
    };
    let limb = |op,high| Limb { op,x,y,carry,high };
    // Use mathematical endpoints, including sums that need a second word.
    let points = [0, 1, 2, 1 << 63, max-2, max-1, max];
    for (i, &al) in points.iter().enumerate() {
        for &ah in &points[i..] {
            let a = Interval { lo: al, hi: ah };
            assert_eq!(column::sample_pick(3,al,ah), Some((false, if al < ah { al+1 } else { al })));
            assert_eq!(column::sample_pick(4,al,ah), Some((false, if al < ah { ah-1 } else { ah })));
            for (j, &bl) in points.iter().enumerate() {
                for &bh in &points[j..] {
                    let b = Interval { lo: bl, hi: bh };
                    let add = if ah as u128 + bh as u128 > max as u128 {
                        Err(1)
                    } else {
                        Ok(Interval { lo: al+bl, hi: ah+bh })
                    };
                    exact(Binary(Add,x,y),a,b,0,&[],add);
                    if bl <= ah {
                        exact(Binary(Sub,x,y),a,b,0,&[(y,x)],Ok(Interval {
                            lo: (al as i128 - bh as i128).max(0) as u64, hi: ah-bl,
                        }));
                    }
                }
            }
        }
    }
    let covered = |a:(column::Atom,Interval),b:(column::Atom,Interval),premise:bool,guard:bool,c| {
        let edge = [(a.0,b.0)];
        let scope = ValidationScope {
            pre: if premise { &edge } else { &[] }, active: if guard { &edge } else { &[] },
            prefix: 0, paired: guard, looped: false,
        };
        let node = Limb { op: Sub, x:b.0, y:a.0, carry, high:false };
        let plan = column::inspect(node).comparison;
        scope.order_evidence(plan,[b,a],cap(c),2,column::OrderSource::Node(0,node),&[])
    };
    for small in [Const(0), Temp(0), Param(1)] {
        assert!(!covered((small, cap(9)), (Param(0), Interval { lo: 5, hi: max }), false, false, 0));
    }
    for (premise, guard) in [(true,false), (false,true), (false,false)] {
        assert!(covered((Param(0), cap(max)), (Param(0), cap(max)), premise, guard, 0));
        assert!(!covered((Param(0), cap(max)), (Param(0), cap(max)), premise, guard, 1));
    }
    for top in points {
        for bottom in points {
            for carry in [0, 1] {
                let ordered = covered((Param(0), cap(top)), (Param(1), Interval { lo: bottom, hi: max }), false, false, carry);
                assert_eq!(ordered, top as u128 + carry as u128 <= bottom as u128);
                let a = Interval { lo: bottom, hi: bottom };
                let b = cap(top);
                exact(limb(Sub,true),a,b,carry,&[],Ok(cap(u64::from(!ordered))));
                exact(limb(Sub,false),a,b,carry,&[],Ok(cap(if ordered { bottom } else { max })));
                let sum = top as u128 + bottom as u128 + carry as u128;
                exact(limb(Add,true),a,b,carry,&[],Ok(cap((sum >> 64) as u64)));
                exact(limb(Add,false),a,b,carry,&[],Ok(cap(sum.min(max as u128) as u64)));
            }
        }
    }
    for op in [Add, Sub] {
        for high in [false,true] {
            exact(limb(op,high),cap(max),cap(max),max,&[],Err(3));
            let missing = Limb { op,x,y,carry: Param(3),high };
            exact(missing,cap(max),cap(max),0,&[],Err(4));
        }
    }
    exact(Binary(Add,x,y),cap(max),cap(1),0,&[],Err(1));
    exact(Binary(Sub,x,y),cap(max),cap(1),0,&[],Err(2));
    let pair = Interval { lo: 1, hi: 2 };
    exact(Binary(Sub,x,y),pair,pair,0,&[(y,x)],Ok(cap(1)));
    exact(Binary(Sub,x,y),pair,pair,0,&[(x,y)],Err(2));
    let edge = Interval { lo: max-2, hi: max-2 };
    exact(Binary(Add,x,y),edge,pair,0,&[],Ok(Interval { lo: max-1, hi: max }));
    exact(Binary(Sub,x,y),edge,pair,0,&[],Ok(Interval { lo: max-4, hi: max-3 }));
    exact(Binary(Sub,y,x),edge,pair,0,&[],Err(2));
}

#[test]
fn validation_low_word_needs_the_same_cleared_borrow_after_the_guard() {
    use column::{Atom::*,Compiled,Interval,Node::Limb,Op::*,Origin::Width,ValidationError::Check};
    let (x,y,bit) = (Param(0),Param(1),Param(2));
    let flag = Limb { op: Sub, x, y, carry: bit, high: true };
    let low = |x,y,carry| Limb { op: Sub, x, y, carry, high: false };
    let guarded = |second,prefix,cap| {
        let mut inputs = [Interval { lo: 0,hi: 7 },Interval { lo: 0,hi: 7 },Interval { lo: 0,hi: 1 }];
        Compiled {
            nodes: vec![flag,second], guard: vec![(Temp(0),Const(0))], fallback: vec![x], predicate_len: prefix,
            checks: vec![((Temp(1),Const(cap)),Width)], ..front::Function::default()
        }.validation_run(&mut inputs)
    };
    // x=7, y=0, bit=0 reaches 7. No smaller cap holds.
    assert_eq!(guarded(low(x,y,bit),1,7),Ok(()));
    assert_eq!(guarded(low(x,y,bit),1,6),Err(Check(0)));
    // Before the guard, x=0, y=1, bit=0 still wraps. After the
    // guard, reversing the words or changing the bit can still wrap.
    assert_eq!(guarded(low(x,y,bit),2,7),Err(Check(0)));
    assert_eq!(guarded(low(y,x,bit),1,7),Err(Check(0)));
    assert_eq!(guarded(low(x,y,Const(1)),1,7),Err(Check(0)));
    assert_eq!(guarded(Limb { op: Add,x,y,carry: bit,high: false },1,7),Err(Check(0)));
}

#[test]
fn invalid_intermediates_even_if_final_result_fits() {
    let s = "fn f(x:U64)->U64 witness(x=1) requires x <= 18446744073709551615 ensures result == x { let y=x+1; return x; }";
    for (expr, err) in [("x+1", "OBL_HORIZON_U64"), ("x-1", "OBL_SUB_EXACT")] {
        let bad = front::parse(&s.replace("x+1", expr)).unwrap();
        assert!(proof::emit("", &bad).unwrap_err().contains(err));
    }
}
#[test]
fn witness_and_contract_are_checked() {
    for (from, to, err) in [
        ("x=1", "x=101", "INVALID_INPUT: add witness violates requires (101 > 100)"),
        ("result == x + y", "result == x", "PROOF_GAP"),
    ] {
        let bad = front::parse(&ADD.replace(from, to)).unwrap();
        assert!(proof::emit("", &bad).unwrap_err().contains(err));
    }
    assert!(front::parse(&FIRE.replace("s[i]", "s[8]")).is_err());
    assert!(front::parse(&FIRE.replace("s[i] < den[i]", "num[i] < den[i]")).is_err());
    assert!(
        front::parse(&FIRE.replace("return (false, s)", "return (false, num)"))
            .and_then(|f| proof::emit("", &f))
            .is_err()
    );
    assert!(front::parse(&ADD.replace("x + y;", "x + z;")).is_err());
    assert!(front::parse(&format!("{ADD}{ADD}")).is_err());
}
#[test]
fn proof_units_bind_each_witness_even_when_the_shape_and_bounds_match() {
    let plan = column::proof_plan();
    for n in [0, 1, 2, 129] {
        let mut rows = plan.visits(n);
        assert_eq!(accept_visit(&mut rows), Some((10, 0)));
        for i in 0..n {
            assert_eq!(accept_visit(&mut rows), Some((4, i)));
        }
        assert_eq!(accept_visit(&mut rows), Some((11, 0)));
        assert_eq!(accept_visit(&mut rows), None);
    }
    let mut fs = front::parse("fn first(x:U64)->U64 witness(x=3) requires x<=9 ensures result==x+1 {return x+1;}
        fn second(x:U64)->U64 witness(x=7) requires x<=9 ensures result==x+2 {return x+2;}").unwrap();
    let first = "  (arithmetic 'first_witness 's 9 3 6)\n  (arithmetic 'first_sound 'a 3 1 4)\n";
    let second = "  (arithmetic 'second_witness 's 9 7 2)\n  (arithmetic 'second_sound 'a 7 2 9)\n";
    for (a, b) in [(first, second), (second, first)] {
        let (_, script) = proof::emit("", &fs).unwrap();
        assert!(script.ends_with(&format!("do {{\n{a}{b}}};\n")));
        fs.reverse();
    }
}

#[test]
fn proof_units_follow_definitions_and_stop_at_the_first_invalid_witness() {
    let (empty, script) = proof::emit("begin", &[]).unwrap();
    assert_eq!(empty, "begin");
    assert!(script.ends_with("};\n"));
    let mut fs = front::parse("fn red(x:U64)->U64 witness(x=1) requires x<=7 ensures result==x+1 {return x+1;}
        fn mid(x:U64)->U64 witness(x=3) requires x<=8 ensures result==x+2 {return x+2;}
        fn end(x:U64)->U64 witness(x=6) requires x<=9 ensures result==x+3 {return x+3;}").unwrap();
    fs.swap(0, 2);
    let (target, script) = proof::emit("", &fs).unwrap();
    for file in [&target, &script] {
        let a = file.find("end_sound").unwrap();
        let b = file.find("mid_sound").unwrap();
        let c = file.find("red_sound").unwrap();
        assert!(a < b && b < c);
    }
    assert!(script.contains("'mid_sound 'a 3 2 5)"));
    fs[1].witness[0] = 9;
    fs[2].witness.clear();
    assert_eq!(proof::emit("", &fs).unwrap_err(), "INVALID_INPUT: mid witness violates requires (9 > 8)");
    fs[1].witness[0] = 8;
    assert_eq!(proof::emit("", &fs).unwrap_err(), "PROOF_GAP: missing complete witness");
}

#[test]
fn isolated_translation_keeps_both_width_orders_in_all_five_texts() {
    let source = "@instantiate(B=[8,16])
        fn<const B:usize> reflect(x:Nat[B],span:Nat[B])->Nat[B]
        witness(x=3,span=10) requires x<=span ensures result==span-x {return span-x;}";
    for (widths, first, second) in [("8,16",8,16), ("16,8",16,8)] {
        let text = source.replace("8,16",widths);
        let files = column::translate_module(&text,&front::WORDS,front::Messages,
            b"genesis\n",include_bytes!("../tactics/omega_norm.mm1")).unwrap();
        assert_eq!(
            files.iter().map(|p| column::OUTPUTS[p.0].as_str()).collect::<Vec<_>>(),
            ["target.mm0","proof.mm1","module.rs","driver.rs","impl.rs"],
        );
        let files: [_; 5] = files.try_into().unwrap();
        let [target, script, lib, driver, program] = files.map(|(_,bytes)| String::from_utf8(bytes).unwrap());
        let a = format!("reflect_b{first}");
        let b = format!("reflect_b{second}");
        for file in [&target,&script,&lib,&driver,&program] {
            assert!(file.find(&a).unwrap() < file.find(&b).unwrap());
        }
        for file in [&driver,&program] {
            assert!(file.contains(&format!("0 => {{ let (b,v) = omega_{a}(")));
            assert!(file.contains(&format!("1 => {{ let (b,v) = omega_{b}(")));
        }
        for file in [&lib,&program] {
            let (_, defs) = file.split_once(&format!("pub fn omega_{a}")).unwrap();
            let (left,right) = defs.split_once(&format!("pub fn omega_{b}")).unwrap();
            for (width,body) in [(first,left),(second,right)] {
                let max = (1u64 << width) - 1;
                assert!(body.contains(&format!("x[1] <= {max}u64);")));
            }
        }
    }
}

#[test]
fn isolated_rewrite_matches_the_full_compilers_five_texts() {
    use column::RustFile::*;
    let source = include_str!("../bootstrap/rewrite.omega");
    let fs = front::parse(source).unwrap();
    let (mm0,mm1) = proof::emit("", &fs).unwrap();
    let isolated = column::translate_module(source,&front::WORDS,front::Messages,
        b"",include_bytes!("../tactics/omega_norm.mm1")).unwrap();
    let expected = [
        ("target.mm0",mm0), ("proof.mm1",mm1),
        ("module.rs",native::file(&fs,Module)),
        ("driver.rs",native::file(&fs,Driver)),
        ("impl.rs",native::file(&fs,Program)),
    ];
    assert_eq!(isolated.len(), expected.len());
    for ((slot,bytes),(name,text)) in isolated.into_iter().zip(expected) {
        assert_eq!(column::OUTPUTS[slot], name);
        assert_eq!(bytes, text.as_bytes(), "{name}");
    }
}

#[test]
fn isolated_translation_propagates_the_first_parse_or_witness_failure() {
    let good = "fn red(x:U64)->U64 witness(x=1) requires x<=7 ensures result==x {return x;}";
    let translate = |src: &str| column::translate_module(src,&front::WORDS,front::Messages,b"",b"");
    let broken = format!("{good} fn");
    assert!(matches!(translate(&broken), Err(column::TranslationError::Parse(e))
        if e == front::parse(&broken).unwrap_err()));
    let bad = good.replace("red","blue").replace("x=1","x=8");
    assert!(matches!(translate(&format!("{good} {bad}")),
        Err(column::TranslationError::Proof(column::UnitError::Row(1,_)))));
    assert!(matches!(translate(&format!("{bad} {good}")),
        Err(column::TranslationError::Proof(column::UnitError::Row(0,_)))));
    // The definition table must be complete before the plan starts a writer.
    let unfinished = format!("{bad} {good} fn");
    assert!(matches!(translate(&unfinished), Err(column::TranslationError::Parse(e))
        if e == front::parse(&unfinished).unwrap_err()));

    let defs = front::parse(&format!("{good} {bad}")).unwrap();
    let plan = column::outputs(true, false, false, defs.len()).unwrap();
    let at = 0;
    assert!(matches!(plan.render_at(at,&defs,proof::templates(),native::templates(),b"",b""),
        Err(column::TranslationError::Proof(column::UnitError::Row(1,_)))));
    assert!(matches!(plan.writer_at(at),Some(column::Writer::Proof(_))));
}

#[test]
fn shared_source_walk_stops_at_the_first_failed_or_incomplete_delivery() {
    use column::{SourceHost, SourceOutput, TranslationError, WriterReceipt};

    struct Sink {
        receipts: Vec<WriterReceipt>,
        fail_at: Option<usize>,
        omit_script: bool,
    }

    impl SourceHost for Sink {
        fn receive(&mut self, output: SourceOutput) -> std::result::Result<WriterReceipt,TranslationError> {
            let receipt = match output {
                SourceOutput::Proof(slots,(target,script)) => {
                    assert!(!target.is_empty() && !script.is_empty());
                    WriterReceipt { first: slots.target, second: slots.script, count: 2 }
                }
                SourceOutput::Rust(slot,bytes) => {
                    assert!(!bytes.is_empty());
                    WriterReceipt { first: slot, second: 0, count: 1 }
                }
            };
            let index = self.receipts.len();
            self.receipts.push(receipt);
            if self.fail_at == Some(index) {
                return Err(TranslationError::Storage("failed".into()));
            }
            if index == 0 && self.omit_script {
                return Ok(WriterReceipt { second: 0, count: 1, ..receipt });
            }
            Ok(receipt)
        }
    }

    let fs = front::parse(ADD).unwrap();
    for module in [false,true] {
        let plan = column::outputs(module,false,false,fs.len()).unwrap();
        let expected = if module { &[4,2,3,7][..] } else { &[4,7] };
        let run = |sink: &mut Sink| plan.produce(&fs,proof::templates(),native::templates(),
            b"",include_bytes!("../tactics/omega_norm.mm1"),sink);
        let mut sink = Sink { receipts: Vec::new(), fail_at: None, omit_script: false };
        run(&mut sink).unwrap();
        assert_eq!(sink.receipts.iter().map(|r| r.first).collect::<Vec<_>>(),expected);
        for i in 0..expected.len() {
            let mut sink = Sink { receipts: Vec::new(), fail_at: Some(i), omit_script: false };
            assert!(matches!(run(&mut sink),Err(TranslationError::Storage(e)) if e == "failed"));
            assert_eq!(sink.receipts.len(),i+1);
        }
        let mut sink = Sink { receipts: Vec::new(), fail_at: None, omit_script: true };
        assert!(matches!(run(&mut sink),Err(TranslationError::Receipt)));
        assert_eq!(sink.receipts.len(),1);
    }
}

#[test]
fn source_transaction_prepares_the_same_table_before_both_writers() {
    use column::{SourceHost, SourceMode, SourceOutput, SourcePreparation, TranslationError, WriterReceipt};

    #[derive(Default)]
    struct Sink {
        prepare_calls: usize,
        fail_preparation: bool,
        malformed: bool,
        files: Vec<(usize, Vec<u8>)>,
    }

    impl SourcePreparation for Sink {
        fn prepare_source(&mut self, plan: &column::OutputPlan, fs: &[column::Compiled])
            -> std::result::Result<Vec<Option<Vec<u64>>>, TranslationError>
        {
            self.prepare_calls += 1;
            assert!(self.files.is_empty());
            assert!(plan.module);
            assert_eq!(fs[0].name, "add");
            assert_eq!(fs[0].witness, [1,2]);
            if fs.len() == 2 {
                assert_eq!(fs[1].name, "twice");
                assert_eq!(fs[1].witness, [6]);
                return Ok(vec![Some(vec![3,4]), None]);
            }
            assert_eq!(fs.len(), 1);
            if self.fail_preparation {
                Err(TranslationError::Storage("preparation failed".into()))
            } else if self.malformed {
                Ok(vec![Some(vec![3,4]), Some(vec![5,6])])
            } else {
                Ok(vec![Some(vec![3,4])])
            }
        }
    }

    impl SourceHost for Sink {
        fn receive(&mut self, output: SourceOutput)
            -> std::result::Result<WriterReceipt, TranslationError>
        {
            assert_eq!(self.prepare_calls, 1);
            match output {
                SourceOutput::Proof(slots,(target,script)) => {
                    self.files.push((slots.target,target));
                    self.files.push((slots.script,script));
                    Ok(WriterReceipt { first: slots.target, second: slots.script, count: 2 })
                }
                SourceOutput::Rust(slot,bytes) => {
                    self.files.push((slot,bytes));
                    Ok(WriterReceipt { first: slot, second: 0, count: 1 })
                }
            }
        }
    }

    let source = "fn add(a:U64,b:U64)->U64 witness(a=1,b=2)
        requires a<=10 && b<=10 ensures result==a+b {return a+b;}";
    let mode = SourceMode { module: true, finite: false, replay: false };
    let mut sink = Sink::default();
    let mut fs = Vec::new();
    let run = |source, mode, fs: &mut Vec<column::Compiled>, sink: &mut Sink| {
        column::translate_into(source, &front::WORDS, front::Messages, mode,
            b"", include_bytes!("../tactics/omega_norm.mm1"), fs, sink)
    };
    run(source,mode,&mut fs,&mut sink).unwrap();
    assert_eq!(fs[0].witness, [3,4]);
    let prepared = source.replace("a=1,b=2", "a=3,b=4");
    let expected = column::translate_module(&prepared, &front::WORDS, front::Messages,
        b"", include_bytes!("../tactics/omega_norm.mm1")).unwrap();
    assert_eq!(sink.files, expected);

    let second = "fn twice(x:U64)->U64 witness(x=6)
        requires x<=10 ensures result==x+x {return x+x;}";
    let combined = format!("{source}\n{second}");
    let prepared = combined.replace("a=1,b=2", "a=3,b=4");
    let mut fs = Vec::new();
    let mut sink = Sink::default();
    run(&combined,mode,&mut fs,&mut sink).unwrap();
    assert_eq!(fs[0].witness, [3,4]);
    assert_eq!(fs[1].witness, [6]);
    assert_eq!(sink.files,column::translate_module(&prepared,&front::WORDS,front::Messages,
        b"",include_bytes!("../tactics/omega_norm.mm1")).unwrap());

    let mut fs = Vec::new();
    let mut sink = Sink { fail_preparation: true, ..Sink::default() };
    assert!(matches!(run(source,mode,&mut fs,&mut sink),
        Err(TranslationError::Storage(e)) if e == "preparation failed"));
    assert_eq!(sink.prepare_calls, 1);
    assert!(sink.files.is_empty());
    assert_eq!(fs[0].name, "add");
    assert_eq!(fs[0].witness, [1,2]);

    let mut fs = Vec::new();
    let mut sink = Sink { malformed: true, ..Sink::default() };
    assert!(matches!(run(source,mode,&mut fs,&mut sink),Err(TranslationError::Receipt)));
    assert_eq!(fs[0].witness, [1,2]);
    assert!(sink.files.is_empty());

    for (invalid, request) in [("fn", mode), (source, SourceMode { replay:true, ..mode })] {
        let mut fs = Vec::new();
        let mut sink = Sink::default();
        assert!(run(invalid,request,&mut fs,&mut sink).is_err());
        assert_eq!(sink.prepare_calls, 0);
        assert!(sink.files.is_empty());
    }
}

#[test]
fn source_entry_checks_capacity_before_utf8() {
    use std::io::Cursor;
    let limit = front::SOURCE_BYTES;
    let mut original = vec![b'a';limit+5];
    original[0] = 255;
    let mut reader = Cursor::new(&original);
    let source = front::read_source(&mut reader).unwrap();
    assert_eq!(source.len(),limit+1);
    assert_eq!(reader.position(),(limit+1) as u64);
    assert_eq!(front::source_text(&source).unwrap_err(),"CAPACITY: source byte 65535");
    assert_eq!(front::source_text(&source[..limit]).unwrap_err(),"PARSE_ERROR: UTF-8 at byte 0");
    assert_eq!(front::source_text(b"a\xe2\x82").unwrap_err(),"PARSE_ERROR: UTF-8 at byte 1");
    assert_eq!(front::source_text(b"").unwrap(),"");
    let valid = vec![b'a';limit];
    assert_eq!(front::source_text(&valid).unwrap().len(),limit);
}

#[test]
fn source_delivery_requires_the_terminal_cursor_and_all_receipts() {
    for module in [false, true] {
        let sequence = if module { [4,5,2,3,7] } else { [4,5,7,0,0] };
        for at in (0..=7).chain([usize::MAX]) {
            for files in (0..=7).chain([usize::MAX]) {
                let end = if module { (4,5) } else { (2,3) };
                assert_eq!(column::delivery_end(module,at,files,sequence),(at,files) == end);
                for (i,slot) in sequence.iter().enumerate() {
                    for actual in 0..=7 {
                        if actual != *slot {
                            let mut wrong = sequence;
                            wrong[i] = actual;
                            assert!(!column::delivery_end(module,at,files,wrong));
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn shared_rust_writer_applies_the_byte_limit_before_advancing() {
    let definition = |name: &str| front::Function { name: name.into(), ..Default::default() };
    let count = 256;
    let base: Vec<_> = (0..count).map(|_| definition("n")).collect();
    let room = column::OUTPUT_BYTES - native::file(&base, column::RustFile::Driver).len();
    let name = "n".repeat(1 + room / count);
    let last = format!("{name}{}", "n".repeat(room % count));
    let plan = column::outputs(true, false, false, count).unwrap();
    for extra in 0..=1 {
        let last_name = format!("{last}{}", "n".repeat(extra));
        let units: Vec<_> = (1..count).map(|_| definition(&name))
            .chain(std::iter::once(definition(&last_name))).collect();
        let mut at = 2;
        let result = plan.render_at(at,&units,proof::templates(),native::templates(),b"",b"");
        if extra == 0 {
            let Ok(Some(column::SourceOutput::Rust(slot, bytes))) = result else {
                panic!("the driver fits at the byte limit");
            };
            assert_eq!(column::OUTPUTS[slot], "driver.rs");
            assert_eq!(bytes.len(), column::OUTPUT_BYTES);
            assert_eq!(at, 2);
            assert!(plan.accept_writer(&mut at,column::WriterReceipt { first: slot, second: 0, count: 1 }));
            assert_eq!(at, 3);
        } else {
            assert!(matches!(result, Err(column::TranslationError::Capacity(3))));
            assert_eq!(at, 2);
        }
    }
}

#[test]
fn ordered_ssa_keeps_rust_definitions_and_driver_numbers_in_theorem_order() {
    let mut fs = front::parse(ADD).unwrap();
    fs.reverse();
    let (target, _) = proof::emit("", &fs).unwrap();
    let plan = column::outputs(true, true, false, fs.len()).unwrap();
    let [_, lib, driver, program] = [0,1,2,3].map(|at| match plan.writer_at(at).unwrap() {
        column::Writer::Rust(_, mode) => native::file(&fs, mode),
        column::Writer::Proof(_) => String::new(),
    });
    let mut positions = [0; 5];
    for (i, f) in fs.iter().enumerate() {
        let bundle = finite::encode(f).unwrap();
        let (taken, result) = native::interpret(f, &f.witness).unwrap();
        assert_eq!(bundle.observe(&f.witness).unwrap(), (taken, result));
        omegamm0_core::verify_finite(&bundle.ocirc, &bundle.witness, &bundle.lrat).unwrap();
        let signature = format!("fn omega_{}(", f.name);
        let dispatch = format!("{i} => {{ let (b,v) = omega_{}(", f.name);
        let theorem = format!("theorem {}_sound:", f.name);
        for (j, (text, pattern)) in [
            (&target, &theorem), (&lib, &signature), (&program, &signature),
            (&program, &dispatch), (&driver, &dispatch),
        ].into_iter().enumerate() {
            let start = positions[j];
            positions[j] += text[start..].find(pattern).unwrap() + pattern.len();
        }
    }
}

#[test]
fn proof_units_share_one_capacity_across_names() {
    use front::{Atom::Const, Function};
    let mut fs: Vec<_> = ["first", "last", "extra"].map(|name| Function {
        name: name.into(),
        requires: vec![(Const(0), Const(0)); proof::TRACE_CELLS / 2],
        ..Function::default()
    }).into();
    let (target, _) = proof::emit("", &fs[..2]).unwrap();
    assert_eq!(target.lines().count(), proof::TRACE_CELLS);
    fs[2].requires.truncate(2);
    assert_eq!(proof::emit("", &fs).unwrap_err(), "CAPACITY: trace extra cell 0 (global 4072)");
}

#[test]
fn comparison_order_binds_the_same_witness_to_each_proof_row() {
    use front::Atom::{Const, Param};
    let mut prior = None;
    for bound in ["x>=y", "y<=x"] {
        let src = format!("fn inc(x:U64,y:U64)->U64 witness(x=9,y=4)
            requires {bound} && x<=10 ensures result==x+1 {{return x+1;}}");
        let fs = front::parse(&src).unwrap();
        let f = &fs[0];
        assert_eq!(f.requires, [(Param(1), Param(0)), (Param(0), Const(10))]);
        let files = proof::emit("", &fs).unwrap();
        let rows: Vec<_> = files.1.lines().map(str::trim)
            .filter(|line| line.starts_with("(arithmetic 'inc_")).collect();
        assert_eq!(rows, [
            "(arithmetic 'inc_witness 's 9 4 5)",
            "(arithmetic 'inc_trace1 's 10 9 1)",
            "(arithmetic 'inc_sound 'a 9 1 10)",
        ]);
        let cert = finite::encode(f).unwrap();
        omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
        for input in [[9, 4], [4, 4], [4, 9], [11, 4]] {
            let [x, y] = input;
            if y <= x && x <= 10 {
                assert_eq!(native::interpret(f, &input).unwrap(), (true, vec![x+1]));
                assert_eq!(cert.observe(&input).unwrap(), (true, vec![x+1]));
            } else {
                assert!(native::interpret(f, &input).is_err());
                assert!(cert.observe(&input).is_err());
            }
        }
        if let Some(expected) = &prior {
            assert_eq!(&files, expected);
        } else {
            prior = Some(files);
        }
    }
}

#[test]
fn proof_rows_preserve_order_even_when_the_sum_is_unchanged() {
    let mut fs = front::parse(ADD).unwrap();
    for (x, y, bits) in [(1, 2, "a100 ( a010"), (2, 1, "a010 ( a100")] {
        fs[0].witness = vec![x, y];
        let (mm0, mm1) = proof::emit("", &fs[..1]).unwrap();
        let claim = format!(
            "theorem add_sound: $ claim ( b1 ( b1 n0 ) ) $ > $ claim ( {bits} n0 dead ) dead ) $;");
        assert_eq!(mm0.lines().last(), Some(claim.as_str()));
        assert!(mm1.ends_with(&format!("  (arithmetic 'add_sound 'a {x} {y} 3)\n}};\n")));
    }
}

#[test]
fn concrete_cells_record_operand_bits_and_carry() {
    let functions = front::parse(ADD).unwrap();
    let (spec, _) = proof::emit("", &functions).unwrap();
    assert!(spec.contains(
        "theorem add_sound: $ claim ( b1 ( b1 n0 ) ) $ > $ claim ( a100 ( a010 n0 dead ) dead ) $;"
    ));
    let f = front::parse(
        "fn inc(x:U64)->U64 witness(x=3) requires x <= 3 ensures result == x+1 {return x+1;}",
    )
    .unwrap();
    let (s, _) = proof::emit("", &f).unwrap();
    assert!(s.contains("claim ( b0 ( b0 ( b1 n0 ) ) )"));
    assert!(s.contains("a110 dead ( a101 dead ( b1 n0 ) )"));
}

#[test]
fn inline_condition_and_word_share_records_in_either_order() {
    let src = "fn keep(x: Nat[128]) -> Nat[128]
    witness(x=[7, 0]) requires x >= 1 ensures result == x
{ return x; }

fn lowfirst(x: Nat[128]) -> Nat[128]
    witness(x=[0, 2]) requires x[1] >= 1 ensures result == x
{ let d = x - 1; return keep(x); }

fn highfirst(x: Nat[128]) -> Nat[128]
    witness(x=[0, 2]) requires x[1] >= 1 ensures result == x
{ let v = keep(x); let d = x - 1; return v; }";
    let functions = front::parse(src).unwrap();
    let (_, script) = proof::emit("", &functions).unwrap();
    for name in ["lowfirst", "highfirst"] {
        let prefix = format!("(arithmetic '{name}_");
        let cells = script.lines()
            .filter_map(|line| line.trim().strip_prefix(&prefix))
            .collect::<Vec<_>>();
        assert_eq!(cells, [
            "witness 's 2 1 1)",
            "trace1 's 0 1 {0 - 1})",
            "trace2 's 18446744073709551615 0 18446744073709551615)",
            "trace3 's 2 0 2)",
            "trace4 's 2 1 1)",
            "sound 's 0 0 0)",
        ]);
    }
}

#[test]
fn inline_comparison_records_borrows_without_low_word_results() {
    let src = "fn keep(x:Nat[128],y:Nat[128])->Nat[128]
    witness(x=[5,2],y=[5,2]) requires y<=x ensures result==x {return x;}
fn inline(x:Nat[128])->Nat[128]
    witness(x=[5,2]) requires x[0]<=10 ensures result==x {return keep(x,x);}";
    let fs = front::parse(src).unwrap();
    let (_, script) = proof::emit("", &fs).unwrap();
    let caller = script.lines().map(str::trim_start)
        .filter(|line| line.starts_with("(arithmetic 'inline_"))
        .collect::<Vec<_>>();
    assert_eq!(caller, [
        "(arithmetic 'inline_witness 's 10 5 5)",
        "(arithmetic 'inline_trace1 's 5 5 0)",
        "(arithmetic 'inline_trace2 's 0 0 0)",
        "(arithmetic 'inline_trace3 's 2 2 0)",
        "(arithmetic 'inline_trace4 's 0 0 0)",
        "(arithmetic 'inline_sound 's 0 0 0)",
    ]);
}

#[test]
fn proof_rows_record_only_the_ordered_conversions() {
    use column::{Atom::Param, Cell, Node, Op::*};
    let binary = |op| Node::Binary(op, Param(0), Param(1));
    let word = |op| Node::Limb { op, x: Param(0), y: Param(1), carry: Param(2), high: false };
    let select = Node::Select { left: Param(0), right: Param(1), yes: Param(2), no: Param(3) };

    let max = u64::MAX;
    let cell = |op, x, y| Cell { op, x, y };
    let check = |node: Node, inputs: [u64; 4], expected: &[Cell]| {
        let step = node.trace_operands().step(false, usize::from(expected.is_empty()), 0);
        let mut cells = Vec::new();
        step.trace(&inputs, &mut Vec::new(), &mut cells).unwrap();
        assert_eq!(cells, expected, "inputs: {inputs:?}");
    };

    check(binary(Add), [0, 0, 7, 9], &[cell(Add, 0, 0)]);
    check(binary(Sub), [max, max, 7, 9], &[cell(Sub, max, max)]);
    check(
        word(Add),
        [max, 2, 1, 9],
        &[cell(Add, max, 2), cell(Add, 1, 1)],
    );
    check(
        word(Add),
        [max, 0, 1, 9],
        &[cell(Add, max, 0), cell(Add, max, 1)],
    );
    check(
        word(Sub),
        [0, 1, 1, 9],
        &[cell(Sub, 0, 1), cell(Sub, max, 1)],
    );
    check(
        word(Sub),
        [0, 0, 1, 9],
        &[cell(Sub, 0, 0), cell(Sub, 0, 1)],
    );
    check(select, [0, max, 7, 9], &[cell(Sub, max, 0), cell(Add, 7, 0)]);
    check(select, [max, 0, 7, 9], &[cell(Sub, 0, max), cell(Add, 9, 0)]);
    check(select, [max, max, 7, 9], &[cell(Sub, max, max), cell(Add, 7, 0)]);
    let mut bounds = Vec::new();
    column::record_bounds(2, column::Bounds::Plain(&[(column::Atom::Const(0), column::Atom::Const(max))]),
        &[], &[], &mut bounds).unwrap();
    assert_eq!(bounds, [cell(Sub, max, 0)]);
    check(word(Add), [max, 0, 1, 9], &[]);
}

#[test]
fn proof_rows_select_name_frames_for_the_first_interior_and_final_cells() {
    use column::{PairReply::*, PairStep::*, proof_slot};

    for (index, count, expected) in [
        (0, 0, Invalid),
        (0, 1, Invalid),
        (1, 1, Invalid),
        (0, 2, Write(3,0)),
        (1, 2, Write(5,1)),
        (2, 2, Done),
        (3, 2, Invalid),
        (0, 4072, Write(3,0)),
        (1, 4072, Write(4,1)),
        (4070, 4072, Write(4,4070)),
        (4071, 4072, Write(5,4071)),
        (4072, 4072, Done),
        (4073, 4072, Invalid),
        (0, 4073, Invalid),
        (4073, 4073, Invalid),
        (usize::MAX, 2, Invalid),
        (0, usize::MAX, Invalid),
        (usize::MAX, usize::MAX, Invalid),
    ] {
        assert_eq!(proof_slot(index, count, Start), expected, "slot {index} of {count}");
        assert_eq!(proof_slot(index, count, Failed), Withdraw, "failed slot {index} of {count}");
    }
    assert_eq!(proof_slot(0, 2, Written), Write(5,1));
    assert_eq!(proof_slot(1, 2, Written), Done);
    assert_eq!(proof_slot(4070, 4072, Written), Write(5,4071));
    assert_eq!(proof_slot(4071, 4072, Written), Done);
    assert_eq!(proof_slot(4072, 4072, Written), Invalid);
    assert_eq!(proof_slot(usize::MAX, 2, Written), Invalid);
}

#[test]
fn ordered_nodes_keep_their_meaning_across_inlining_and_both_backends() {
    use column::{Atom::*, Node::*, Op::*};
    let (x,y,bit) = (Param(1),Param(0),Temp(0));
    for op in [Add,Sub] {
        let sub = (op == Sub) as u64;
        for form in 0..=2 {
            let high = form == 2;
            let n = if form == 0 { Binary(op,x,y) } else { Limb { op,x,y,carry:bit,high } };
            let mapped = if form == 0 { Binary(op,y,x) } else { Limb { op,x:y,y:x,carry:bit,high } };
            assert_eq!(column::inline_node(n,&[x,y],&[bit]),Some(mapped));
            let (args,plan) = column::circuit_node(n,false,1);
            let (used,carry) = if form == 0 { (2,0) } else { (3,3) };
            let exact = (form == 0) as u64;
            assert_eq!(plan,[(form != 0) as u64,sub,high as u64,used,0,1,carry,exact,exact,0,exact,0,0]);
            assert_eq!(column::inspect(n).used,used as usize);
            assert_eq!(column::circuit_node(n,true,1).1[0],if high && op == Sub {1} else {3});
            for spec in [false,true] {
                let p = n.emission(spec);
                assert_eq!(p.args,args);
                assert_eq!(&args[..2],&[x,y]);
                assert_eq!(p.statement,if form == 0 { sub } else { 3 + high as u64 });
                assert_eq!(p.kind,if form == 0 { sub } else { 2 + sub });
                assert_eq!(p.check,!spec && form != 0);
                if form != 0 {
                    assert_eq!(args[2],bit);
                }
            }
        }
    }
    let n = Select { left:x, right:y, yes:bit, no:Const(u64::MAX) };
    assert_eq!(column::inline_node(n,&[y,x],&[bit]),Some(n));
    for count in [0,1] {
        let (args,plan) = column::circuit_node(n,false,count);
        assert_eq!(args,[x,y,bit,Const(u64::MAX)]);
        assert_eq!(plan,[2,0,0,4,0,1,0,2,2,3,0,count as u64,0]);
        assert_eq!(column::inspect(n).used,4);
        assert_eq!(column::circuit_node(n,true,count).1[0],3);
        assert_eq!(n.emission(false).args,args);
        assert_eq!(n.emission(true).kind,4);
    }
}

#[test]
fn emission_preserves_unsorted_inputs_and_records_each_word_once() {
    use front::{Atom::*, Function, Node::*, Op::*};
    let word = |op, high| Limb {
        op, x: Param(1), y: Param(0), carry: Const(1), high,
    };
    let f = Function {
        name: "ordered".into(),
        inputs: 2,
        witness: vec![2, 7],
        requires: vec![(Param(0), Const(9)), (Param(1), Const(9))],
        nodes: vec![
            Binary(Add, Param(1), Param(0)),
            Binary(Sub, Const(9), Param(0)),
            word(Add, true), word(Add, false),
            word(Sub, true), word(Sub, false),
            Select { left: Temp(3), right: Temp(5), yes: Temp(2), no: Temp(4) },
        ],
        result: vec![Temp(6)],
        ..Function::default()
    };
    let fs = std::slice::from_ref(&f);
    let code = native::render(fs, true);
    for line in [
        "let t0 = x[1].checked_add(x[0]).unwrap();",
        "let t0 = (x[1] as int) + (x[0] as int);",
        "let t1 = 9u64.checked_sub(x[0]).unwrap();",
        "let t1 = (9u64 as int) - (x[0] as int);",
        "let w2 = (x[1] as u128) + (x[0] as u128) + (1u64 as u128);",
        "let t2 = if w2 >= 18446744073709551616int { 1u64 } else { 0u64 };",
        "let t4 = if w4 < 0 { 1u64 } else { 0u64 };",
        "let t6 = if t3 <= t5 { t2 } else { t4 };",
        "let t6 = if (t3 as int) <= (t5 as int) { t2 as int } else { t4 as int };",
    ] {
        assert!(code.contains(line), "{line}");
    }
    assert!(!code.contains("assert!(1u64 <= 1u64);"));
    let (_, script) = proof::emit("", fs).unwrap();
    let rows: Vec<_> = script.lines()
        .filter_map(|line| line.trim().strip_prefix("(arithmetic 'ordered_"))
        .collect();
    assert_eq!(&rows[2..], [
        "trace2 'a 7 2 9)", "trace3 's 9 2 7)",
        "trace4 'a 7 2 9)", "trace5 'a 9 1 10)",
        "trace6 's 7 2 5)", "trace7 's 5 1 4)",
        "trace8 's 4 10 {0 - 6})", "sound 'a 0 0 0)",
    ]);
}

#[test]
fn only_an_earlier_body_index_can_suppress_the_two_subtractions() {
    use column::{Atom::Const, Cell, Node::Limb, Op::Sub};
    let borrow = Limb { op: Sub, x: Const(1), y: Const(2), carry: Const(0), high: true };
    let plan = borrow.trace_operands();
    for (predicate, first, repeat) in [(false, 8, false), (false, 2, true),
                                      (false, 9, false), (true, 2, false)] {
        let (mut values, mut cells) = (Vec::new(), Vec::new());
        plan.step(predicate, 8, first).trace(&[], &mut values, &mut cells).unwrap();
        assert_eq!(values, [1]);
        if repeat {
            assert!(cells.is_empty());
        } else {
            assert_eq!(cells, [Cell { op: Sub, x: 1, y: 2 }, Cell { op: Sub, x: u64::MAX, y: 0 }]);
        }
    }
}

#[test]
fn trace_history_keeps_order_and_carry_identity_across_both_projections() {
    use front::{Atom::*, Function, Node::*, Op::*};

    let word = |op, x, y, carry, high| Limb { op, x, y, carry, high };
    let (x, y, z) = (Param(0), Param(1), Const(0));
    let nodes = vec![
        word(Sub, x, y, z, true), // Predicate cannot stand in for the body.
        word(Sub, x, y, z, false),
        word(Add, x, y, z, false),
        word(Add, y, x, z, true),
        word(Add, x, y, Temp(0), true),
        word(Add, x, y, z, true),
        word(Sub, x, y, z, true),
        word(Add, x, y, Temp(0), false),
        word(Add, y, x, z, false),
        Binary(Add, Temp(7), Temp(8)),
    ];
    let f = Function {
        name: "history".into(),
        inputs: 2,
        witness: vec![3, 2],
        nodes,
        predicate_len: 1,
        requires: vec![(x, Const(4)), (y, Const(4))],
        result: vec![Temp(9)],
        ..Function::default()
    };
    let flags = column::trace_nodes(&f.nodes, 1);
    assert_eq!(flags.iter().enumerate().filter_map(|(i, p)| (p.record == 5).then_some(i))
        .collect::<Vec<_>>(), [5, 6, 7, 8]);
    let (_, script) = single_replay("", &f, &[vec![3, 2], vec![2, 3]], 0).unwrap();
    for (i, rows) in [
        ["3 2 5", "5 0 5", "2 3 5", "5 0 5", "3 2 5", "5 0 5", "5 5 10"],
        ["2 3 5", "5 0 5", "3 2 5", "5 0 5", "2 3 5", "5 1 6", "6 5 11"],
    ].iter().enumerate() {
        let prefix = format!("(arithmetic 'replay{i}_");
        let actual: Vec<_> = script.lines().filter_map(|l| l.trim().strip_prefix(&prefix))
            .filter_map(|s| s.split_once(" 'a ")?.1.strip_suffix(')')).collect();
        assert_eq!(&actual, rows);
    }
}

#[test]
fn trace_history_keeps_full_literals_through_the_last_slot() {
    use front::{Atom::*, Node::Limb, Op::Add};
    let mut nodes: Vec<_> = (0..front::SSA_NODES).map(|i| Limb {
        op: Add, x: Const(u64::MAX - ((i as u64) << 32)), y: Const(0), carry: Const(0), high: false,
    }).collect();
    let plans = column::trace_nodes(&nodes, 0);
    assert_eq!(plans.len(), nodes.len());
    assert!(plans.iter().all(|p| p.record != 5));
    *nodes.last_mut().unwrap() = nodes[0];
    assert_eq!(column::trace_nodes(&nodes, 0).last().unwrap().record, 5);
    nodes.push(nodes[0]);
    let f = front::Function { inputs: 1, nodes, ..front::Function::default() };
    assert!(matches!(f.trace(), Err(column::ValidationError::Size)));
}

#[test]
fn trace_writes_both_limb_results_and_keeps_equal_sources_distinct() {
    use front::{Atom::*, Function, Node::*, Op::*};
    let word = |x, high| Limb { op: Add, x, y: Const(1), carry: Const(0), high };
    let f = Function {
        name: "carry".into(),
        inputs: 2,
        witness: vec![u64::MAX, u64::MAX],
        nodes: vec![
            word(Param(0), true), word(Param(1), false),
            word(Param(0), false), word(Param(1), true),
            Select { left: Temp(0), right: Temp(1), yes: Const(8), no: Temp(3) },
            Select { left: Temp(4), right: Temp(2), yes: Const(3), no: Temp(4) },
        ],
        result: vec![Temp(5)],
        ..Function::default()
    };
    let (_, script) = proof::emit("", &[f]).unwrap();
    let rows: Vec<_> = script.lines()
        .filter_map(|line| line.trim().strip_prefix("(arithmetic 'carry_"))
        .collect();
    assert_eq!(rows, [
        "witness 'a 18446744073709551615 1 18446744073709551616)",
        "trace1 'a 0 0 0)",
        "trace2 'a 18446744073709551615 1 18446744073709551616)",
        "trace3 'a 0 0 0)",
        "trace4 's 0 1 {0 - 1})",
        "trace5 'a 1 0 1)",
        "trace6 's 0 1 {0 - 1})",
        "sound 'a 1 0 1)",
    ]);
}

#[test]
fn one_trace_plan_reads_each_row_and_recovers_from_a_missing_operand() {
    use column::{Atom::Param, Cell, Node, Op::*, TraceError};
    let node = Node::Select { left: Param(0), right: Param(1), yes: Param(2), no: Param(3) };
    let steps = column::trace_nodes(&[node], 0);
    let mut temps = Vec::new();
    let mut cells = Vec::new();
    for (inputs, value) in [
        (&[3, 3, 7, 9][..], Some(7)),
        (&[5, 3, 7, 9], Some(9)),
        (&[1, 2, 5], None),
        (&[5, 3], None),
        (&[5], None),
        (&[], None),
        (&[0, u64::MAX, 17, 8], Some(17)),
    ] {
        let result = steps[0].trace(inputs, &mut temps, &mut cells);
        if let Some(v) = value {
            result.unwrap();
            assert_eq!(temps, [v]);
            assert_eq!(cells, [
                Cell { op: Sub, x: inputs[1], y: inputs[0] },
                Cell { op: Add, x: v, y: 0 },
            ]);
        } else {
            assert_eq!(result, Err(TraceError::Operand));
            assert!(temps.is_empty() && cells.is_empty());
        }
        temps.clear();
        cells.clear();
    }
}

#[test]
fn trace_sources_keep_the_fourth_word_in_witness_and_replay() {
    let fs = front::parse("fn pick(x:U64,y:U64)->U64 witness(x=6,y=5)
        requires y<=7 ensures result==select(x<=y,0,x)
        { return select(x<=y,0,x); }").unwrap();
    let (target, script) = proof::emit("", &fs).unwrap();
    let selected = "$ claim ( b0 ( b1 ( b1 n0 ) ) ) $ > $ claim ( a000 ( a100 ( a100 n0 dead ) dead ) dead ) $;";
    assert!(target.contains(&format!("theorem pick_sound: {selected}")));
    assert!(script.contains("(arithmetic 'pick_sound 'a 6 0 6)"));
    let rows = [vec![6, 5], vec![5, 5], vec![3, 5], vec![6, 5]];
    let (target, script) = single_replay("", &fs[0], &rows, 253).unwrap();
    let ops: Vec<_> = script.lines().map(str::trim)
        .filter(|s| s.starts_with("(arithmetic ")).collect();
    assert_eq!(ops.len(), 12);
    for (i, (difference, value)) in [("{0 - 1}", 6), ("0", 0), ("2", 0), ("{0 - 1}", 6)]
        .into_iter().enumerate()
    {
        let name = format!("replay{}", 253 + i);
        let x = rows[i][0];
        assert_eq!(ops[3*i], format!("(arithmetic '{name}_witness 's 7 5 2)"));
        assert_eq!(ops[3*i+1], format!("(arithmetic '{name}_trace1 's 5 {x} {difference})"));
        assert_eq!(ops[3*i+2], format!("(arithmetic '{name}_sound 'a {value} 0 {value})"));
        assert_eq!(target.contains(&format!("theorem {name}_sound: {selected}")), value == 6);
    }
}

#[test]
fn trace_sources_bind_parameters_and_temporaries_with_equal_indices_separately() {
    use column::{Cell, TraceError};
    use front::{Atom::*, Node::*, Op::*};
    let node = Select { left: Temp(0), right: Param(0), yes: Const(8), no: Temp(1) };
    let plan = node.trace_operands().step(false, 0, 0);
    let initial = Cell { op: Add, x: 3, y: 4 };
    for (x, expected) in [(6, 11), (7, 8), (9, 8)] {
        let mut words = vec![7, 11];
        let mut cells = vec![initial];
        let mut broken = node.trace_operands().step(false, 0, 0);
        broken.args[if x < 7 { 2 } else { 3 }] = Temp(2);
        assert_eq!(broken.trace(&[x], &mut words, &mut cells), Err(TraceError::Operand));
        assert_eq!(words, [7, 11]);
        assert_eq!(cells, [initial]);
        plan.trace(&[x], &mut words, &mut cells).unwrap();
        assert_eq!(words, [7, 11, expected]);
        assert_eq!(cells, [initial, Cell { op: Sub, x, y: 7 }, Cell { op: Add, x: expected, y: 0 }]);
    }
}

#[test]
fn rebuilding_xor_site_records_the_comparison_before_the_selected_word() {
    let files = column::translate_module(include_str!("../bootstrap/rewrite.omega"),
        &front::WORDS, front::Messages, b"", include_bytes!("../tactics/omega_norm.mm1")).unwrap();
    let mut texts = files.into_iter().map(|(_, bytes)| String::from_utf8(bytes).unwrap());
    let target = texts.next().unwrap();
    let script = texts.next().unwrap();
    // With taut = 5 and out = 6, the first selection compares out <= taut
    // and takes out. Swapping the records in both files still proves a pair.
    let mut claims = target.lines().filter(|s| s.starts_with("theorem xor_site_")).skip(2);
    let mut calls = script.lines().filter(|s| s.starts_with("  (arithmetic 'xor_site_")).skip(2);
    assert_eq!(claims.next(), Some("theorem xor_site_trace2: $ claim ( b1 ( b1 ( b1 deficit ) ) ) $ > $ claim ( s100 ( s010 dead ( s111 dead deficit ) ) dead ) $;"));
    assert_eq!(calls.next(), Some("  (arithmetic 'xor_site_trace2 's 5 6 {0 - 1})"));
    assert_eq!(claims.next(), Some("theorem xor_site_trace3: $ claim ( b0 ( b1 ( b1 n0 ) ) ) $ > $ claim ( a000 ( a100 ( a100 n0 dead ) dead ) dead ) $;"));
    assert_eq!(calls.next(), Some("  (arithmetic 'xor_site_trace3 'a 6 0 6)"));
}

#[test]
fn rebuilding_row_output_binds_both_lines_to_unbiased_operands() {
    let fs = front::parse(include_str!("../bootstrap/proof_bits.omega")).unwrap();
    let f = fs.iter().find(|f| f.name == "row_output").unwrap();
    proof::validate(f).unwrap();
    let b = finite::encode(f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    let read = fs.iter().find(|f| f.name == "proof_read").unwrap();
    proof::validate(read).unwrap();
    let reader = finite::encode(read).unwrap();
    omegamm0_core::verify_finite(&reader.ocirc, &reader.witness, &reader.lrat).unwrap();
    let emit = front::parse(include_str!("../bootstrap/emit.omega")).unwrap();
    let part = emit.iter().find(|f| f.name == "proof_part").unwrap();
    let transition = finite::encode(part).unwrap();
    omegamm0_core::verify_finite(&transition.ocirc, &transition.witness, &transition.lrat).unwrap();
    for (x, y) in [(5, 6), (6, 5), (9, 3), (3, 9), (0, 1), (1, 1), (0, u64::MAX), (u64::MAX, 1), (u64::MAX, u64::MAX)] {
        for sub in [false, true] {
            let exact = if sub { x as i128 - y as i128 } else { x as i128 + y as i128 };
            let mag = exact.unsigned_abs();
            let args = [sub as u64, x, 1, y, 0];
            let (active, row) = native::interpret(f, &args).unwrap();
            assert!(active);
            assert_eq!(row[1], u64::from(exact < 0));
            assert_eq!(row[10], if exact < 0 { 3 } else { 6 });
            assert_eq!(&row[18..24], &[x, 0, y, 0, mag as u64, (mag >> 64) as u64]);
            assert_eq!(b.observe(&args).unwrap(), (true, row.clone()));
            let (ok, generated) = column::generated_proof_bits::omega_row_output(args);
            assert!(ok);
            assert_eq!(row, generated);
            let (active, decoded) = native::interpret(read, &row).unwrap();
            assert!(active);
            assert_eq!(reader.observe(&row).unwrap(), (true, decoded.clone()));
            assert_eq!(decoded, &[x, 0, y, 0, mag as u64, (mag >> 64) as u64, u64::from(exact < 0), 0]);
            assert_eq!(column::generated_proof_bits::omega_proof_read(row.clone().try_into().unwrap()),
                (true, decoded.clone().try_into().unwrap()));
            for (pos, total, expected, fields) in [
                (0, u64::MAX, [3, 1, 0, 0, 0, 0, 0], &[][..]),
                (1, u64::MAX, [4, 2, 0, 0, 0, 0, 0], &[][..]),
                (2, u64::MAX, [1, 3, 0, 5, 6, 9, 0], &[3, 4, 5][..]),
                (3, 8388608, [1, 4, 1, if exact < 0 { 3 } else { 6 }, 13, 18, 1], &[3, 6, 0, 1, 2][..]),
                (3, 8388609, [2, 3, 0, 0, 0, 0, 0], &[][..]),
                (4, 8388605, [0, 4, 0, 0, 0, 0, 0], &[][..]),
                (4, 8388606, [2, 4, 1, 0, 0, 0, 0], &[][..]),
            ] {
                let mut input = [0; 26];
                input[0] = pos;
                input[1] = total;
                input[2..].copy_from_slice(&row);
                let (active, request) = native::interpret(part, &input).unwrap();
                assert!(active);
                assert_eq!(request, expected);
                assert_eq!(transition.observe(&input).unwrap(), (true, request));
                assert_eq!(column::generated_emit::omega_proof_part(input), (true, expected));
                assert_eq!(&row[expected[4] as usize..expected[5] as usize], fields);
            }
        }
    }
    for args in [[1, 9, 0, 3, 0], [1, 3, 1, 9, 1], [0, 3, 2, 9, 0], [2, 3, 1, 9, 0]] {
        assert!(native::interpret(f, &args).is_err());
        assert!(b.observe(&args).is_err());
    }
    let (_, row) = native::interpret(f, &[1, 5, 1, 6, 0]).unwrap();
    let mut bad_carry = row.clone();
    bad_carry[0] = 2;
    assert!(native::interpret(read, &bad_carry).is_err());
    assert!(reader.observe(&bad_carry).is_err());
    let mut input = [0; 26];
    input[2..].copy_from_slice(&row);
    assert!(native::interpret(part, &input).is_ok());
    assert!(transition.observe(&input).is_ok());
    for (index, value) in [(0, 5), (6, 0), (7, 4), (13, 3), (14, 6)] {
        let mut bad = input;
        bad[index] = value;
        assert!(native::interpret(part, &bad).is_err());
        assert!(transition.observe(&bad).is_err());
    }
}

#[test]
fn trace_arithmetic_preserves_the_signed_result_and_ignores_padding() {
    use column::{Cell, TraceError};
    use front::{Atom::*, Node::*, Op::*};
    let mut ends = vec![0, u64::MAX];
    for bit in 0..64 {
        let n = 1u64 << bit;
        ends.extend([n - 1, n, n + 1, u64::MAX - n]);
    }
    ends.sort_unstable();
    ends.dedup();
    let radix = 1i128 << 64;
    for &x in &ends {
        for &y in &ends {
            for sub in [false, true] {
                let exact = if sub { x as i128 - y as i128 } else { x as i128 + y as i128 };
                let (ok, input) = column::generated_proof_bits::omega_row_input([sub as u64, x, y]);
                assert!(ok);
                assert_eq!(input, [sub as u64, x, 1, y, 0]);
                let (active, row) = column::generated_proof_bits::omega_row_output(input);
                assert!(active);
                let mag = exact.unsigned_abs();
                assert_eq!(&row[18..24], &[x, 0, y, 0, mag as u64, (mag >> 64) as u64]);
                assert_eq!(row[1], u64::from(exact < 0));
                assert_eq!(row[17], 2);
                assert_eq!(row[10], if exact < 0 { 3 } else { 6 });
                assert_eq!(row[0], 0);
                let n = row[23] as i128 * radix + row[22] as i128;
                assert_eq!(if row[1] == 1 { -n } else { n }, exact);
            }
        }
    }

    let mut step = Binary(Sub, Param(0), Const(1)).trace_operands().step(false, 0, 0);
    step.args[2] = Temp(0);
    step.args[3] = Param(1);
    let mut values = Vec::new();
    let mut cells = Vec::new();
    assert_eq!(step.trace(&[9], &mut values, &mut cells), Ok(()));
    step.args[1] = Temp(1);
    assert_eq!(step.trace(&[9], &mut values, &mut cells), Err(TraceError::Operand));
    assert_eq!(values, [8]);
    assert_eq!(cells, [Cell { op: Sub, x: 9, y: 1 }]);
}

#[test]
fn trace_inputs_clear_only_unused_operands_before_arithmetic() {
    use column::TraceError;
    use front::{Atom::*, Node::*, Op::*};
    let max = u64::MAX;
    for (arity, a, b) in [(2, 0, 0), (3, max, 0), (4, max, 17)] {
        let (ok, input) = column::generated_rewrite::omega_trace_input(
            [3, 2, 1, arity, 0, max, max, 17],
        );
        assert!(ok);
        assert_eq!(input, [3, 2, 1, 0, 2, max, 0, a, 0, b]);
    }
    // The eager subtraction 0 - MAX - MAX must reach the carry check.
    let node = Limb { op: Sub, x: Const(0), y: Const(max), carry: Const(max), high: true };
    let step = node.trace_operands().step(false, 0, 0);
    let (mut values, mut cells) = (Vec::new(), Vec::new());
    assert_eq!(step.trace(&[], &mut values, &mut cells), Err(TraceError::Carry));
    assert!(values.is_empty() && cells.is_empty());
}

#[test]
fn trace_reads_live_sources_even_without_a_new_record() {
    use column::{Cell, TraceError};
    use front::{Atom::*, Node::*, Op::*};
    let scalar = Binary(Add, Const(7), Const(5)).trace_operands();
    let (mut values, mut cells) = (vec![], vec![]);
    scalar.step(false, 0, 0).trace(&[], &mut values, &mut cells).unwrap();
    assert_eq!(values, [12]);
    assert_eq!(cells, [Cell { op: Add, x: 7, y: 5 }]);
    let limb = Limb { op: Sub, x: Const(0), y: Const(1), carry: Temp(1), high: true }
        .trace_operands();
    assert_eq!(limb.step(false, 1, 0).trace(&[], &mut values, &mut cells), Err(TraceError::Operand));
    values.push(1);
    limb.step(false, 1, 0).trace(&[], &mut values, &mut cells).unwrap();
    assert_eq!(values, [12, 1, 1]);
    assert_eq!(cells.len(), 1);
    limb.step(true, 1, 0).trace(&[], &mut values, &mut cells).unwrap();
    let select = Select { left: Const(0), right: Const(1), yes: Const(3), no: Param(0) }
        .trace_operands();
    assert_eq!(select.step(false, 0, 0).trace(&[], &mut values, &mut cells), Err(TraceError::Operand));
    assert_eq!(select.step(true, 0, 0).trace(&[], &mut values, &mut cells), Err(TraceError::Predicate));
    assert_eq!(cells.len(), 3);
    assert_eq!(values, [12, 1, 1, 1]);
}

#[test]
fn selection_and_borrow_share_the_exact_words_written_to_the_trace() {
    use column::{Cell, TraceError};
    use front::{Atom::*, Node::*, Op::*};
    let limb = |high| Limb { op: Sub, x: Temp(0), y: Param(1), carry: Param(4), high };
    let nodes = [
        Select { left: Param(0), right: Param(1), yes: Param(2), no: Param(3) },
        limb(true),
        Binary(Add, Temp(1), Const(1)),
        limb(false),
    ];
    let steps = column::trace_nodes(&nodes, 0);
    let max = u64::MAX;
    for (left, right, yes, no, picked) in [
        (max, max, max, 0, max),
        (max, 0, max, 0, 0),
        (0, max, 0, max, 0),
        (1, 0, 0, max, max),
    ] {
        for bit in [0, 1, 2, max] {
            let inputs = [left, right, yes, no, bit];
            let (mut values, mut cells) = (Vec::new(), Vec::new());
            let got = steps.iter().try_for_each(|s| s.trace(&inputs, &mut values, &mut cells));
            let mut want = vec![
                Cell { op: Sub, x: right, y: left },
                Cell { op: Add, x: picked, y: 0 },
            ];
            if bit > 1 {
                assert_eq!(got, Err(TraceError::Carry));
                assert_eq!(values, [picked]);
            } else {
                got.unwrap();
                let n = picked as i128 - right as i128 - bit as i128;
                let borrow = u64::from(n < 0);
                assert_eq!(values, [picked, borrow, borrow + 1, n as u64]);
                want.extend([
                    Cell { op: Sub, x: picked, y: right },
                    Cell { op: Sub, x: picked.wrapping_sub(right), y: bit },
                    Cell { op: Add, x: borrow, y: 1 },
                ]);
            }
            assert_eq!(cells, want);
        }
    }
}

#[test]
fn trace_writes_back_both_word_projections_and_preserves_rejected_rows() {
    use column::{Cell, TraceError};
    use front::{Atom::*, Node::*, Op::*};
    let words = [0, 1, 2, 1 << 63, u64::MAX - 1, u64::MAX];
    for op in [Add, Sub] {
        for x in words {
            for y in words {
                let raw = if op == Add { x as i128 + y as i128 } else { x as i128 - y as i128 };
                let prev = Cell { op, x: 9, y: 7 };
                let (mut values, mut cells) = (vec![7], vec![prev]);
                let scalar = Binary(op, Param(0), Param(1)).trace_operands();
                let got = scalar.step(false, 0, 0).trace(&[x, y], &mut values, &mut cells);
                if let Ok(exact) = u64::try_from(raw) {
                    assert_eq!(got, Ok(()));
                    assert_eq!(values, [7, exact]);
                    assert_eq!(cells, [prev, Cell { op, x, y }]);
                } else {
                    assert_eq!(got, Err(TraceError::Overflow));
                    assert_eq!(values, [7]);
                    assert_eq!(cells, [prev]);
                }
                for bit in [0, 1, 2, u64::MAX] {
                    for first_high in [true, false] {
                        let (mut values, mut cells) = (vec![bit], vec![prev]);
                        let mut expected = vec![bit];
                        for (seen, high) in [(false, first_high), (true, !first_high)] {
                            let node = Limb { op, x: Param(0), y: Param(1), carry: Temp(0), high };
                            let got = node.trace_operands().step(false, usize::from(seen), 0).trace(&[x,y], &mut values, &mut cells);
                            if bit > 1 {
                                assert_eq!(got, Err(TraceError::Carry));
                                assert_eq!(cells, [prev]);
                            } else {
                                let n = if op == Add { raw + bit as i128 } else { raw - bit as i128 };
                                expected.push(if high { u64::from(u64::try_from(n).is_err()) } else { n as u64 });
                                assert_eq!(got, Ok(()));
                                assert_eq!(cells, [prev, Cell { op, x, y }, Cell { op, x: raw as u64, y: bit }]);
                            }
                            assert_eq!(values, expected);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn countdown_records_every_step_and_exactly_one_final_test() {
    use column::{Cell, Countdown, CountdownError, Op::{Add, Sub}, record_countdown};
    // Compute the number of valid decreases directly, including those
    // preceding a bad exit. An inactive step never needs to be valid.
    let check = |c: Countdown, start: u64| {
        let seed = Cell { op: Add, x: 8, y: 1 };
        let mut cells = vec![seed];
        let status = record_countdown(c, start, &mut cells);
        let n = if start <= c.invariant && start >= c.guard && (1..=c.guard).contains(&c.step) {
            (start - c.guard) / c.step + 1
        } else {
            0
        };
        let last = start - n * c.step;
        let expected = if last >= c.guard {
            Err(CountdownError::Step)
        } else if last > c.invariant || last >= c.exit {
            Err(CountdownError::Exit)
        } else {
            Ok(())
        };
        assert_eq!(status, expected, "{c:?} {start}");
        assert_eq!(cells.len(), 2 * n as usize + 2, "{c:?} {start}");
        assert_eq!(cells[0], seed);
        for i in 0..n {
            let x = start - i * c.step;
            assert_eq!(cells[2 * i as usize + 1], Cell { op: Sub, x, y: c.guard });
            assert_eq!(cells[2 * i as usize + 2], Cell { op: Sub, x, y: c.step });
        }
        assert_eq!(cells.last(), Some(&Cell { op: Sub, x: last, y: c.guard }));
    };
    for (guard, step) in [(1, 1), (3, 2), (7, 7), (u64::MAX, 1)] {
        let c = Countdown { guard, step, invariant: 1024, exit: guard };
        for start in 0..=1024 {
            check(c, start);
        }
    }
    for guard in 1..=7 {
        for step in 0..=7 {
            for invariant in 0..=9 {
                for exit in 0..=7 {
                    for start in 0..=9 {
                        check(Countdown { guard, step, invariant, exit }, start);
                    }
                }
            }
        }
    }
    let max = u64::MAX;
    check(Countdown { guard: max, step: max, invariant: max, exit: 1 }, max);
    check(Countdown { guard: max, step: max, invariant: max, exit: 0 }, max);
}

#[test]
fn statement_fragments_bind_dynamic_bits_before_their_uses() {
    use front::{Atom::*, Function, Node::*, Op::*};
    let f = Function {
        name: "mixed".into(),
        inputs: 2,
        requires: vec![(Param(0), Const(9))],
        predicate_len: 1,
        nodes: vec![
            Limb { op: Sub, x: Param(1), y: Param(0), carry: Const(0), high: true },
            Limb { op: Add, x: Param(0), y: Const(7), carry: Temp(0), high: false },
            Limb { op: Sub, x: Temp(1), y: Param(1), carry: Temp(0), high: true },
            Select { left: Temp(2), right: Temp(0), yes: Param(1), no: Temp(1) },
        ],
        result: vec![Temp(3)],
        ..Function::default()
    };
    let fs = std::slice::from_ref(&f);
    let executable = concat!(
        "    assert!(t0 <= 1u64);\n",
        "    let w1 = (x[0] as u128) + (7u64 as u128) + (t0 as u128);\n",
        "    let t1 = if w1 >= 18446744073709551616u128 { (w1 - 18446744073709551616u128) as u64 } else { w1 as u64 };\n",
        "    assert!(t0 <= 1u64);\n",
        "    let w2 = 18446744073709551616u128 + (t1 as u128) - (x[1] as u128) - (t0 as u128);\n",
        "    let t2 = if w2 < 18446744073709551616u128 { 1u64 } else { 0u64 };\n",
        "    let t3 = if t2 <= t0 { x[1] } else { t1 };\n",
    );
    let contract = concat!(
        "                let w1 = (x[0] as int) + (7u64 as int) + (t0 as int);\n",
        "                let t1 = if w1 >= 18446744073709551616int { (w1 - 18446744073709551616int) } else { w1 };\n",
        "                let w2 = (t1 as int) - (x[1] as int) - (t0 as int);\n",
        "                let t2 = if w2 < 0 { 1u64 } else { 0u64 };\n",
        "                let t3 = if (t2 as int) <= (t0 as int) { x[1] as int } else { t1 as int };\n",
    );
    for module in [false, true] {
        let code = native::render(fs, module);
        assert_eq!(code.matches(executable).count(), 1);
        assert_eq!(code.matches(contract).count(), usize::from(module));
        assert_eq!(code.matches("assert!(t0 <= 1u64);").count(), 2);
        assert!(!code.contains("assert!(0u64 <= 1u64);"));
    }
    assert!(!native::driver(fs).contains("let w"));
}

#[test]
fn emission_rejects_invalid_predicates_and_carries() {
    use front::{Atom::*, Function, Node::*, Op::*};
    let mut f = Function {
        name: "invalid".into(),
        inputs: 1,
        witness: vec![1],
        predicate_len: 1,
        ..Function::default()
    };
    for node in [
        Binary(Add, Const(0), Const(1)),
        Select { left: Param(0), right: Const(0), yes: Const(1), no: Const(0) },
        Limb { op: Add, x: Param(0), y: Const(0), carry: Const(0), high: true },
        Limb { op: Sub, x: Param(0), y: Const(0), carry: Const(0), high: false },
    ] {
        f.nodes = vec![node];
        assert_eq!(proof::emit("", std::slice::from_ref(&f)).unwrap_err(),
            "PROOF_GAP: invalid predicate");
    }
    f.nodes = vec![Limb { op: Sub, x: Param(0), y: Const(0), carry: Const(2), high: true }];
    assert!(native::source(std::slice::from_ref(&f)).contains("assert!(2u64 <= 1u64);\n    let w0 = "));
    assert_eq!(proof::emit("", &[f]).unwrap_err(), "PROOF_GAP: invalid carry");
}

#[test]
fn proof_rows_emit_predicate_bounds_words_and_selection_in_order() {
    use front::{Atom::*, Function, Node::*, Op::*};

    let limb = |op, x, y, carry, high| Limb {
        op,
        x,
        y,
        carry,
        high,
    };
    let (zero, one, max) = (Const(0), Const(1), Const(u64::MAX));
    let mut f = Function {
        name: "mixed".into(),
        inputs: 1,
        witness: vec![0],
        requires: vec![(zero, Param(0))],
        guard: vec![(Param(0), one)],
        predicate_len: 1,
        // The predicate feeds the add carry, and the add carry feeds the subtraction.
        nodes: vec![
            limb(Sub, Param(0), one, zero, true),
            limb(Add, max, one, Temp(0), false),
            limb(Add, max, one, Temp(0), true),
            limb(Sub, zero, one, Temp(2), false),
            limb(Sub, zero, one, Temp(2), true),
            Select {
                left: Temp(4),
                right: Temp(2),
                yes: Temp(3),
                no: zero,
            },
            Select {
                left: Temp(5),
                right: zero,
                yes: zero,
                no: Temp(4),
            },
            Binary(Add, Temp(6), Const(2)),
            Binary(Sub, Temp(7), zero),
        ],
        ..Function::default()
    };

    let check = |f: &Function, expected: &[&str]| {
        let (target, script) = proof::emit("", std::slice::from_ref(f)).unwrap();
        let instructions: Vec<_> = script
            .lines()
            .map(str::trim_start)
            .filter(|line| line.starts_with("(arithmetic "))
            .collect();
        assert_eq!(instructions, expected);
        let names: Vec<_> = target
            .lines()
            .filter_map(|line| line.strip_prefix("theorem "))
            .map(|line| line.split_once(':').unwrap().0)
            .collect();
        let instruction_names: Vec<_> = expected
            .iter()
            .map(|line| line.split_whitespace().nth(1).unwrap().trim_start_matches('\''))
            .collect();
        assert_eq!(names, instruction_names);
    };

    check(&f, &[
        "(arithmetic 'mixed_witness 's 0 1 {0 - 1})",
        "(arithmetic 'mixed_trace1 's 18446744073709551615 0 18446744073709551615)",
        "(arithmetic 'mixed_trace2 's 0 0 0)",
        "(arithmetic 'mixed_trace3 's 1 0 1)",
        "(arithmetic 'mixed_trace4 'a 18446744073709551615 1 18446744073709551616)",
        "(arithmetic 'mixed_trace5 'a 0 1 1)",
        "(arithmetic 'mixed_trace6 's 0 1 {0 - 1})",
        "(arithmetic 'mixed_trace7 's 18446744073709551615 1 18446744073709551614)",
        "(arithmetic 'mixed_trace8 's 1 1 0)",
        "(arithmetic 'mixed_trace9 'a 18446744073709551614 0 18446744073709551614)",
        "(arithmetic 'mixed_trace10 's 0 18446744073709551614 {0 - 18446744073709551614})",
        "(arithmetic 'mixed_trace11 'a 1 0 1)",
        "(arithmetic 'mixed_trace12 'a 1 2 3)",
        "(arithmetic 'mixed_sound 's 3 0 3)",
    ]);
    f.witness[0] = 2;
    check(&f, &[
        "(arithmetic 'mixed_witness 's 2 1 1)",
        "(arithmetic 'mixed_trace1 's 1 0 1)",
        "(arithmetic 'mixed_trace2 's 2 0 2)",
        "(arithmetic 'mixed_sound 's 1 2 {0 - 1})",
    ]);
}

#[test]
fn compile_register_return() {
    let f = front::parse(ADD).unwrap();
    assert_eq!(
        native::interpret(&f[1], &f[1].witness).unwrap(),
        (true, vec![0, 1])
    );
    assert!(!native::source(&f).is_empty());
}

#[test]
fn rejected_horizon_and_exact_limits() {
    assert_eq!(limits::reference(true, u64::MAX, 1), None);
    assert_eq!(limits::reference(false, 0, 1), None);
    assert_eq!(limits::reference(true, u64::MAX, 0), Some(u64::MAX));
    assert_eq!(limits::choose(0, u64::MAX, u64::MAX), u64::MAX);
}

#[test]
fn bootstrap_cells() {
    use column::{BitStep, Op, bit_step};
    for a in 0..=1 {
        for b in 0..=1 {
            for c in 0..=1 {
                for (op, tag) in [(Op::Add, 'a'), (Op::Sub, 's')] {
                    // A higher bit keeps the zero/zero low column live.
                    let n = match op {
                        Op::Add => (a + b + c) as i64,
                        Op::Sub => a as i64 - b as i64 - c as i64,
                    };
                    let value = i128::from(n) + 2;
                    let BitStep::More { frame: (bits,cell,cut,split), digit, child: (x,y,next,rest) } =
                        bit_step(op, 2 + a, b, c, proof_words(value)).unwrap()
                    else {
                        panic!("premature end");
                    };
                    assert_eq!((x,y,rest), (1,0,proof_words(value.div_euclid(2))));
                    let carry = !(0..2).contains(&n);
                    assert_eq!(&cell[2..6], format!("{tag}{a}{b}{c}").as_bytes());
                    assert_eq!((next, digit), (u64::from(carry), (n & 1) as u64));
                    assert_eq!(cut, 5);
                    assert_eq!(&bits[..cut], format!("( b{} ", n & 1).as_bytes());
                    assert_eq!(&bits[cut..], b" )");
                    let label = format!("{tag}{a}{b}{c}");
                    if carry {
                        assert_eq!(&cell[..split], format!("( {label} dead ").as_bytes());
                        assert_eq!(&cell[split..], b" )");
                    } else {
                        assert_eq!(&cell[..split], format!("( {label} ").as_bytes());
                        assert_eq!(&cell[split..], b" dead )");
                    }
                }
            }
        }
    }
}

fn proof_words(value: i128) -> [u64;2] {
    let value = value as u128;
    [value as u64, (value >> 64) as u64]
}

#[test]
fn proof_value_preserves_the_magnitude_or_negates_both_words() {
    let functions = front::parse(include_str!("../bootstrap/proof_bits.omega")).unwrap();
    let function = functions.iter().find(|f| f.name == "proof_value").unwrap();
    let circuit = finite::encode(function).unwrap();
    omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
    let edges = [0, 1, 2, 1 << 63, u64::MAX - 1, u64::MAX];
    for low in edges {
        for high in edges {
            for sign in [0, 1] {
                let magnitude = u128::from(high) << 64 | u128::from(low);
                let value = if sign == 0 { magnitude } else { magnitude.wrapping_neg() };
                let expected = proof_words(value as i128);
                let inputs = [low,high,sign];
                assert_eq!(column::generated_proof_bits::omega_proof_value(inputs), (true,expected));
                assert_eq!(circuit.observe(&inputs).unwrap(), (true,expected.to_vec()));
            }
        }
    }
    assert!(circuit.observe(&[0,1,2]).is_err());
}

#[test]
fn bit_step_carries_the_high_word_bit_and_preserves_the_sign() {
    use column::{BitStep, Op::Add, bit_step};
    for n in [
        i128::MIN, i128::MIN + 1, i128::MAX - 1, i128::MAX,
        -(1i128 << 64) - 1, -(1i128 << 64), -(1i128 << 64) + 1,
        -2, -1, 0, 1, (1i128 << 64) - 1, 1i128 << 64, (1i128 << 64) + 1,
    ] {
        let digit = n.rem_euclid(2) as u64;
        let BitStep::More { digit: seen, child: (_, _, _, quotient), .. } =
            bit_step(Add, 2 + digit, 0, 0, proof_words(n)).unwrap()
        else {
            panic!("expected a live column for {n}");
        };
        assert_eq!((seen, quotient), (digit, proof_words(n.div_euclid(2))), "{n}");
    }
}

#[test]
fn bit_tails_keep_padding_out_of_the_term() {
    use column::{BitStep, Op::*, bit_step};
    for (op, c, n, text, letter) in [
        (Sub, 1, -1, "deficit", b's'), (Sub, 0, 0, "n0", b's'),
        (Add, 0, 0, "n0", b'a'), (Add, 1, 1, "( b1 n0 )", b'a'),
    ] {
        let BitStep::End { tag, tail: bytes, len } = bit_step(op, 0, 0, c, proof_words(n)).unwrap()
        else { panic!("expected a terminal"); };
        assert_eq!(tag, letter);
        assert_eq!(&bytes[..len], text.as_bytes());
        assert!(bytes[len..].iter().all(|&b| b == 0));
    }
}

#[test]
fn signed_rows_use_only_the_selected_complete_script_template() {
    use column::{Cell, Op::*, proof_templates, write_trace};
    for (unused, c, fields) in [
        (6, Cell { op: Sub, x: 0, y: 1 }, "'s 0 1 {0 - 1}"),
        (3, Cell { op: Sub, x: 1, y: 1 }, "'s 1 1 0"),
        (3, Cell { op: Add, x: u64::MAX, y: 1 }, "'a 18446744073709551615 1 18446744073709551616"),
    ] {
        let mut table = proof_templates();
        table[unused][0] = 256;
        let mut script = Vec::new();
        write_trace(&table, b"signed", &[c,c], &mut Vec::new(), &mut script).unwrap();
        assert_eq!(String::from_utf8(script).unwrap(),
            format!("  (arithmetic 'signed_witness {fields})\n  (arithmetic 'signed_sound {fields})\n"));
    }
}

impl column::Cell {
    fn expressions(self, n: i128) -> Result<(String, String, char)> {
        let (mut a, mut b) = (Vec::new(), Vec::new());
        let tag = column::write_terms(self.op, self.x, self.y, 0, proof_words(n), &mut a, &mut b)
            .map_err(|e| proof::pair_error(column::PairError::Term(e)))?;
        Ok((String::from_utf8(a).unwrap(), String::from_utf8(b).unwrap(), char::from(tag)))
    }
}

#[test]
fn paired_trace_uses_the_same_name_and_actual_operands_on_both_sides() {
    use column::{Cell, Op::*};
    let table = column::proof_templates();
    let rows = [
        Cell { op: Add, x: 1, y: 2 },
        Cell { op: Add, x: 2, y: 1 },
        Cell { op: Sub, x: 0, y: u64::MAX },
        Cell { op: Add, x: u64::MAX, y: 1 },
        Cell { op: Sub, x: u64::MAX, y: u64::MAX },
    ];
    let (mut target, mut script) = (Vec::new(), Vec::new());
    column::write_trace(&table, b"replay256", &rows, &mut target, &mut script).unwrap();
    let target = String::from_utf8(target).unwrap();
    let lines: Vec<_> = target.lines().collect();
    assert_eq!(lines.len(), 5);
    assert_eq!(lines[0], "theorem replay256_witness: $ claim ( b1 ( b1 n0 ) ) $ > $ claim ( a100 ( a010 n0 dead ) dead ) $;");
    assert_eq!(lines[1], "theorem replay256_trace1: $ claim ( b1 ( b1 n0 ) ) $ > $ claim ( a010 ( a100 n0 dead ) dead ) $;");
    for (line, suffix) in lines.iter().zip(["witness","trace1","trace2","trace3","sound"]) {
        assert!(line.starts_with(&format!("theorem replay256_{suffix}: ")));
    }
    assert_eq!(String::from_utf8(script).unwrap(), concat!(
        "  (arithmetic 'replay256_witness 'a 1 2 3)\n",
        "  (arithmetic 'replay256_trace1 'a 2 1 3)\n",
        "  (arithmetic 'replay256_trace2 's 0 18446744073709551615 {0 - 18446744073709551615})\n",
        "  (arithmetic 'replay256_trace3 'a 18446744073709551615 1 18446744073709551616)\n",
        "  (arithmetic 'replay256_sound 's 18446744073709551615 18446744073709551615 0)\n",
    ));
}

#[test]
fn paired_conversions_distinguish_equal_low_words_across_signed_ranges() {
    use column::{Cell, Op::*};
    let max = u64::MAX;
    let rows = [
        Cell { op: Add, x: 0, y: 0 },
        Cell { op: Add, x: max, y: 1 },
        Cell { op: Add, x: max, y: 0 },
        Cell { op: Sub, x: 0, y: 1 },
        Cell { op: Add, x: max, y: max },
    ];
    let (mut target, mut script) = (Vec::new(), Vec::new());
    column::write_trace(&column::proof_templates(), b"wide", &rows, &mut target, &mut script).unwrap();
    let target = String::from_utf8(target).unwrap();
    let results: Vec<_> = target.lines().map(|line| line.split(" $ > $ ").next().unwrap()
        .split_once("$ claim ").unwrap().1).collect();
    assert_eq!(results[0], "n0");
    assert_ne!(results[0], results[1]);
    assert_ne!(results[2], results[3]);
    assert!(results[3].contains("deficit"));
    assert_eq!(String::from_utf8(script).unwrap(), concat!(
        "  (arithmetic 'wide_witness 'a 0 0 0)\n",
        "  (arithmetic 'wide_trace1 'a 18446744073709551615 1 18446744073709551616)\n",
        "  (arithmetic 'wide_trace2 'a 18446744073709551615 0 18446744073709551615)\n",
        "  (arithmetic 'wide_trace3 's 0 1 {0 - 1})\n",
        "  (arithmetic 'wide_sound 'a 18446744073709551615 18446744073709551615 36893488147419103230)\n",
    ));
}

#[test]
fn trace_writes_each_pair_once_and_rejects_invalid_lengths_before_writing() {
    use column::{Cell, Op, PairError, proof_templates, write_trace};
    let table = proof_templates();
    let cells: Vec<_> = (0..4073).map(|x| Cell { op: Op::Add, x, y: 1 }).collect();
    for n in [0, 1, 2, 4072, 4073] {
        let mut target = b"target\n".to_vec();
        let mut script = b"proof\n".to_vec();
        let status = write_trace(&table, b"edge", &cells[..n], &mut target, &mut script);
        if !(2..=4072).contains(&n) {
            assert!(matches!(status, Err(PairError::Slot)));
            assert_eq!(target, b"target\n");
            assert_eq!(script, b"proof\n");
            continue;
        }
        status.unwrap();
        let mut mm0 = std::str::from_utf8(&target).unwrap().lines();
        let mut mm1 = std::str::from_utf8(&script).unwrap().lines();
        assert_eq!(mm0.next(), Some("target"));
        assert_eq!(mm1.next(), Some("proof"));
        for i in 0..n {
            let name = if i == 0 { "edge_witness".to_owned() }
                else if i == n - 1 { "edge_sound".to_owned() }
                else { format!("edge_trace{i}") };
            assert!(mm0.next().unwrap().starts_with(&format!("theorem {name}: ")));
            assert_eq!(mm1.next().unwrap(), format!("  (arithmetic '{name} 'a {i} 1 {})", i+1));
        }
        assert_eq!(mm0.next(), None);
        assert_eq!(mm1.next(), None);
    }
}

#[test]
fn proof_template_fields_stop_at_the_first_missing_or_extra_slot() {
    use column::{Cell, Op::*, PairError, proof_templates, write_trace};
    let rows = [Cell { op: Add, x: 1, y: 2 }, Cell { op: Sub, x: 5, y: 6 }];
    let (mut target, mut script) = (b"old declaration".to_vec(), b"old proof".to_vec());
    let mut table = proof_templates();
    // A fourth MM0 field is not padding. It fails before the broken MM1 row.
    table[5] = [0; 129];
    table[5][..4].fill(64);
    table[6][0] = 256;
    assert!(matches!(write_trace(&table, b"pair", &rows, &mut target, &mut script),
        Err(PairError::Layout(3, 3, false))));
    assert_eq!(target, b"old declaration");
    assert_eq!(script, b"old proof");

    // The second row needs all five MM1 fields, including the magnitude.
    // An early terminator and an extra placeholder both roll back the first pair.
    for (count, at) in [(4, 4), (6, 5)] {
        let mut table = proof_templates();
        table[3] = [0; 129];
        table[3][..count].fill(64);
        assert!(matches!(write_trace(&table, b"pair", &rows, &mut target, &mut script),
            Err(PairError::Layout(pos, slot, false)) if pos == at && slot == at));
        assert_eq!(target, b"old declaration");
        assert_eq!(script, b"old proof");
    }
    write_trace(&proof_templates(), b"pair", &rows, &mut target, &mut script).unwrap();
    assert!(script.ends_with(b"  (arithmetic 'pair_sound 's 5 6 {0 - 1})\n"));
}

#[test]
fn failed_pair_restores_both_prefixes_including_earlier_conversions() {
    use column::{Cell, Op, PairError, proof_templates, write_trace};
    let cells = [Cell { op: Op::Add, x: 1, y: 2 }, Cell { op: Op::Sub, x: 1, y: 2 }];
    let table = proof_templates();
    let mut target = b"prefix".to_vec();
    let mut script = b"body".to_vec();
    for (row, pos, byte) in [(3, 0, 256), (0, 1, 64), (2, 1, 64), (6, 2, 0), (5, 0, 0)] {
        let mut broken = table;
        broken[row][pos] = byte;
        assert!(matches!(write_trace(&broken,b"x",&cells,&mut target,&mut script),
            Err(PairError::Layout(_,_,bad)) if bad == (byte > 255)));
        assert_eq!(target, b"prefix");
        assert_eq!(script, b"body");
    }
    let mut valid = Vec::new();
    write_trace(&table,b"x",&cells,&mut Vec::new(),&mut valid).unwrap();
    script.resize(proof::OUTPUT_BYTES - 3 - valid.len() + 1, b' ');
    let prior = script.clone();
    assert!(matches!(write_trace(&table,b"x",&cells,&mut target,&mut script),
        Err(PairError::Capacity(1,name)) if name == b"x_sound"));
    assert_eq!(target, b"prefix");
    assert_eq!(script, prior);

    // If both files would overflow on the second conversion, the declaration
    // comes first. A retry with exactly enough space must write both files.
    let mut decls = Vec::new();
    write_trace(&table,b"x",&cells,&mut decls,&mut Vec::new()).unwrap();
    target.resize(proof::OUTPUT_BYTES - decls.len() + 1, b' ');
    let before = target.clone();
    assert!(matches!(write_trace(&table,b"x",&cells,&mut target,&mut script),
        Err(PairError::Capacity(0,name)) if name == b"x_sound"));
    assert_eq!(target, before);
    assert_eq!(script, prior);

    // The second name fails during preparation, before an oversized
    // declaration can replace that first error.
    let mut broken_name = table;
    broken_name[2][0] = 256;
    assert!(matches!(write_trace(&broken_name,b"x",&cells,&mut target,&mut script),
        Err(PairError::Layout(0,0,true))));
    assert_eq!(target, before);
    assert_eq!(script, prior);

    let mut broken = table;
    broken[3][0] = 256;
    assert!(matches!(write_trace(&broken,b"x",&cells,&mut target,&mut script),
        Err(PairError::Capacity(0,name)) if name == b"x_sound"));
    assert_eq!(target, before);
    assert_eq!(script, prior);

    target.pop();
    assert!(matches!(write_trace(&broken,b"x",&cells,&mut target,&mut script),
        Err(PairError::Layout(0,0,true))));
    assert_eq!(target, &before[..before.len()-1]);
    assert_eq!(script, prior);
    script.pop();
    write_trace(&table,b"x",&cells,&mut target,&mut script).unwrap();
    assert_eq!(target.len(), proof::OUTPUT_BYTES);
    assert_eq!(script.len() + 3, proof::OUTPUT_BYTES);
    assert!(target.ends_with(&decls));
    assert!(script.ends_with(&valid));
}

#[test]
fn bit_proof_ends_at_zero_carry_or_deficit() {
    use column::{Cell, Op::*};
    for (op, x, y, n, tag, expected, actual) in [
        (Add, 0, 0, 0, 'a', "n0", "n0"),
        (Sub, 0, 0, 0, 's', "n0", "n0"),
        (Add, 1, 1, 2, 'a', "( b0 ( b1 n0 ) )", "( a110 dead ( b1 n0 ) )"),
        (Sub, 0, 1, -1, 's', "( b1 deficit )", "( s010 dead deficit )"),
        (Sub, 1, 0, 1, 's', "( b1 n0 )", "( s100 n0 dead )"),
        (Sub, 2, 1, 1, 's', "( b1 ( b0 n0 ) )", "( s010 dead ( s101 n0 dead ) )"),
    ] {
        let terms = Cell { op, x, y }.expressions(n).unwrap();
        assert_eq!(terms, (expected.to_owned(), actual.to_owned(), tag));
    }
}

#[test]
fn bit_proof_propagates_through_64_columns() {
    use column::{Cell, Op::*};
    let (expected, actual, tag) = Cell { op: Add, x: u64::MAX, y: 1 }
        .expressions(1i128 << 64).unwrap();
    assert_eq!(tag, 'a');
    assert_eq!(expected, format!("{}( b1 n0 ){}", "( b0 ".repeat(64), " )".repeat(64)));
    assert_eq!(actual, format!("( a110 dead {}( b1 n0 ){}", "( a101 dead ".repeat(63), " )".repeat(64)));

    let (expected, actual, tag) = Cell { op: Sub, x: 0, y: u64::MAX }
        .expressions(-i128::from(u64::MAX)).unwrap();
    assert_eq!(tag, 's');
    assert_eq!(expected, format!("( b1 {}deficit{}", "( b0 ".repeat(63), " )".repeat(64)));
    assert_eq!(actual, format!("( s010 dead {}deficit{}", "( s011 dead ".repeat(63), " )".repeat(64)));
}

#[test]
fn bit_terms_close_in_reverse_with_each_columns_own_borrow() {
    use column::{Cell, Op::Sub};
    for depth in 0..=64 {
        let width = (1u128 << depth) - 1;
        // Adjacent columns alternate which side is live. At depth three
        // the values are 5 and 6, so the second column must pass a borrow.
        let x = 0x5555_5555_5555_5555 & width;
        let y = (0xaaaa_aaaa_aaaa_aaaa | (width - (width >> 1))) & width;
        let n = x as i128 - y as i128;
        let mut digits = if n < 0 { "deficit" } else { "n0" }.to_owned();
        let mut cells = digits.clone();
        for i in (0..depth).rev() {
            let low = (1u128 << i) - 1;
            let through = (low << 1) | 1;
            let incoming = u8::from((x & low) < (y & low));
            let a = (x >> i) & 1;
            let b = (y >> i) & 1;
            let name = format!("s{a}{b}{incoming}");
            digits = format!("( b{} {digits} )", (n >> i) & 1);
            cells = if (x & through) < (y & through) {
                format!("( {name} dead {cells} )")
            } else {
                format!("( {name} {cells} dead )")
            };
        }
        let cell = Cell { op: Sub, x: x as u64, y: y as u64 };
        assert_eq!(cell.expressions(n).unwrap(), (digits, cells, 's'), "depth {depth}");
    }
}

#[test]
fn bit_terms_preserve_both_prefixes_and_the_signed_remainder() {
    use column::{Op::*, TermError, write_terms};
    let mut digits = b"left ".to_vec();
    let mut cells = b"right ".to_vec();
    assert!(matches!(write_terms(Sub, 0, 1, 0, proof_words(-1), &mut digits, &mut cells), Ok(b's')));
    assert!(matches!(write_terms(Add, 1, 1, 0, proof_words(2), &mut digits, &mut cells), Ok(b'a')));
    assert_eq!(digits, b"left ( b1 deficit )( b0 ( b1 n0 ) )");
    assert_eq!(cells, b"right ( s010 dead deficit )( a110 dead ( b1 n0 ) )");
    for (x, n) in [(0, i128::MIN), (u64::MAX, i128::MAX)] {
        let check = |value| write_terms(Add, x, 0, 0, proof_words(value), &mut Vec::new(), &mut Vec::new());
        assert!(matches!(check(n), Err(TermError::Terminal)));
        if x != 0 {
            assert!(matches!(check(n ^ (1i128 << 63)), Err(TermError::Digit)));
        }
    }
}

#[test]
fn bit_steps_reject_aliases_of_the_signed_remainder_and_each_wrong_digit() {
    use column::{Op::*, TermError, write_terms};
    for (op, carry, n) in [(Add, 0, 0i128), (Sub, 0, 0), (Add, 1, 1), (Sub, 1, -1)] {
        let check = |value| write_terms(op, 0, 0, carry, proof_words(value), &mut Vec::new(), &mut Vec::new());
        assert!(check(n).is_ok());
        for shift in 0..128 {
            assert!(matches!(check(n ^ (1i128 << shift)), Err(TermError::Terminal)));
        }
        for bad in [i128::MIN, i128::MAX, -2, 2, n + (1i128 << 64), n - (1i128 << 64)] {
            assert!(matches!(check(bad), Err(TermError::Terminal)));
        }
    }

    let max = u64::MAX;
    for (op, x, y, value) in [(Add, max, 1, 1i128 << 64), (Sub, 0, max, -(max as i128))] {
        let check = |n| write_terms(op, x, y, 0, proof_words(n), &mut Vec::new(), &mut Vec::new());
        assert!(check(value).is_ok());
        for i in 0..64 {
            assert!(matches!(check(value ^ (1i128 << i)), Err(TermError::Digit)));
        }
        assert!(matches!(check(value ^ (1i128 << 64)), Err(TermError::Terminal)));
    }
}

#[test]
fn bit_proof_rejects_wrong_digits_and_signed_tails() {
    use column::{Cell, Op::*};
    let sum = Cell { op: Add, x: 1, y: 1 };
    assert_eq!(sum.expressions(1).unwrap_err(), "PROOF_GAP: digit mismatch");
    for (cell, n) in [
        (sum, 0),
        (Cell { op: Sub, x: 0, y: 1 }, 1),
        (Cell { op: Sub, x: 0, y: 0 }, -2),
    ] {
        assert_eq!(cell.expressions(n).unwrap_err(), "PROOF_GAP: terminal mismatch");
    }
}

#[test]
fn compiler_links_the_generated_module() {
    let src = include_str!("../bootstrap/column.omega");
    let generated = native::render(&front::parse(src).unwrap(), true);
    assert_eq!(generated, include_str!("../src/generated.rs"));
    let tokens = front::parse(include_str!("../bootstrap/tokens.omega")).unwrap();
    assert_eq!(
        native::render(&tokens, true),
        include_str!("../src/generated_tokens.rs")
    );
}

const COUNTDOWN: &str = include_str!("../examples/countdown.omega");

#[test]
fn rust_layouts_regenerate_their_own_module() {
    let src = include_str!("../bootstrap/rust.omega");
    let fs = front::parse(src).unwrap();
    assert_eq!(native::render(&fs, true), include_str!("../src/generated_rust.rs"));
}

#[test]
fn rust_templates_expand_all_rows_and_reject_wrong_field_counts() {
    let arity = [
        0,0,0,0,0,0,2,0, 1,2,1,0,1,1,1,0,3,1,0,1,2,2,1,
        3,3,5,2,3,3,5, 1,4,4,4,4,4,4,4,2,2,2,2,
    ];
    let args = ["one@", "two", "three", "four", "five", "six"];
    for (i, row) in native::templates().iter().enumerate() {
        let n = row.iter().position(|&b| b == 0).unwrap();
        assert!(n > 0 && row[n..].iter().all(|&b| b == 0));
        let mut expected = Vec::from(b"prefix".as_slice());
        let mut slot = 0;
        for &b in &row[..n] {
            if b == 64 {
                expected.extend_from_slice(args[slot].as_bytes());
                slot += 1;
            } else {
                expected.push(u8::try_from(b).unwrap());
            }
        }
        assert_eq!(slot, arity[i], "row {i}");
        for count in 0..=args.len() {
            let mut out = b"prefix".to_vec();
            let result = column::render_row(&mut out, row, column::Fields::Text(&args[..count]));
            if count == slot {
                result.unwrap();
                assert_eq!(out, expected);
            } else {
                assert!(result.is_err());
                assert_eq!(out, b"prefix");
            }
        }
    }
    let mut out = Vec::new();
    for row in &native::templates()[23..25] {
        column::render_row(&mut out, row, column::Fields::Text(&["3", "a", "b"])).unwrap();
    }
    assert_eq!(out, b"    let t3 = a.checked_add(b).unwrap();\n    let t3 = a.checked_sub(b).unwrap();\n");
}

#[test]
fn sliced_statements_and_full_traces_keep_the_same_node_numbers() {
    use column::{Atom::*, Node::*, Op::*, node_step};
    for first in [0, 1, 4094, usize::MAX - 2] {
        let end = first + 2;
        for split in [first, first + 1, end] {
            for pos in first..end {
                let body = node_step(first, pos, end, split).unwrap();
                assert_eq!(body, (pos - first, pos, pos < split, pos + 1));
                let trace = node_step(0, pos, end, split).unwrap();
                assert_eq!(trace, (pos, body.1, body.2, body.3));
            }
            assert_eq!(node_step(first, end, end, split), None);
        }
    }
    let mut out = Vec::new();
    let last = usize::MAX - 1;
    column::write_statements(&mut out, &[Binary(Add, Param(0), Const(2))],
                             last, false, native::templates()).unwrap();
    assert_eq!(out, format!("    let t{last} = x[0].checked_add(2u64).unwrap();\n").as_bytes());
}

#[test]
fn statement_stream_numbers_slices_and_rolls_back_only_the_failing_row() {
    use column::{Atom::*, Node::*, Op::*};
    let nodes = [
        Binary(Sub, Temp(98), Const(8)),
        Select { left: Const(0), right: Param(2), yes: Temp(99), no: Const(1) },
    ];
    let layouts = native::templates();
    let mut out = b"prefix\n".to_vec();
    column::write_statements(&mut out, &[], usize::MAX, false, layouts).unwrap();
    column::write_statements(&mut out, &nodes, 99, false, layouts).unwrap();
    assert_eq!(out, b"prefix\n    let t99 = t98.checked_sub(8u64).unwrap();\n    let t100 = t99;\n");
    let mut broken = *layouts;
    broken[26][..3].copy_from_slice(&[64,64,256]);
    out.truncate(7);
    assert_eq!(column::write_statements(&mut out, &nodes, 99, false, &broken), Err((2, 2, true)));
    assert_eq!(out, b"prefix\n    let t99 = t98.checked_sub(8u64).unwrap();\n");
}

#[test]
fn xor_site_keeps_its_last_arm_and_adjacent_equal_values_are_separate_sources() {
    use column::{Atom::*, Node::Select};
    let first = Select { left: Param(6), right: Param(5), yes: Const(0), no: Param(6) };
    let mut out = Vec::new();
    column::write_statements(&mut out, &[first], 0, false, native::templates()).unwrap();
    assert_eq!(out, b"    let t0 = if x[6] <= x[5] { 0u64 } else { x[6] };\n");
    let same = Select { left: Param(6), right: Param(6), yes: Param(6), no: Param(6) };
    for spec in [true, false] {
        let spans = same.statements(spec).bind(0, &mut out);
        assert_eq!(out, b"0x[6]x[6]x[6]x[6]");
        assert_eq!(spans, [(0,1),(1,5),(5,9),(9,13),(13,17),(0,0),(0,0)]);
    }
}

#[test]
fn limb_stops_at_the_broken_row_and_never_renders_the_skipped_check() {
    use column::{Atom::*, Node::Limb, Op::Sub};
    let limb = Limb { op: Sub, high: false, x: Param(0), y: Temp(3), carry: Temp(4) };
    let mut templates = *native::templates();
    let mut out = b"prefix\n".to_vec();
    templates[35][0] = 256;
    assert_eq!(column::write_statements(&mut out, &[limb], 5, false, &templates), Err((0,0,true)));
    assert_eq!(out, b"prefix\n    assert!(t4 <= 1u64);\n    let w5 = 18446744073709551616u128 + (x[0] as u128) - (t3 as u128) - (t4 as u128);\n");
    templates[30][0] = 256;
    out.clear();
    column::write_statements(&mut out, &[limb], 5, true, &templates).unwrap();
    assert_eq!(out, b"                let w5 = (x[0] as int) - (t3 as int) - (t4 as int);\n                let t5 = if w5 < 0 { w5 + 18446744073709551616int } else { w5 };\n");
}

#[test]
fn statement_fields_preserve_kind_and_full_decimal_value() {
    use column::{Atom::*, Node};
    let mut bytes = vec![255; 2048];
    for i in [0, 1, 9, 10, 99, 100, 4095, usize::MAX] {
        let node = Node::Select { left: Param(i), right: Temp(i), yes: Const(i as u64), no: Const(u64::MAX) };
        for spec in [false, true] {
            let plan = node.statements(spec);
            let spans = plan.bind(i, &mut bytes);
            let text = std::str::from_utf8(&bytes).unwrap();
            assert_eq!(text, format!("{i}x[{i}]t{i}{i}u6418446744073709551615u64"));
            let fields = spans.map(|(a,b)| &text[a..b]);
            assert_eq!(fields[0], i.to_string());
            assert_eq!(fields[1..5], [format!("x[{i}]"), format!("t{i}"),
                format!("{i}u64"), format!("{}u64", u64::MAX)]);
            assert!(fields[5..].iter().all(|s| s.is_empty()));
        }
    }
    for n in [0, 127, 1 << 63, u64::MAX] {
        let f = front::Function { result: vec![Const(n)], ..Default::default() };
        let value = f.list_text(16, false, &[]).unwrap().0;
        assert_eq!(value, format!("[{n}u64]").as_bytes());
    }
}

#[test]
fn statement_slots_end_at_the_last_used_field() {
    use column::{Atom::*, Node::*, Op::*};
    let mut text = Vec::new();
    for op in [Add, Sub] {
        for spec in [false, true] {
            for (node, copies, args) in [
                (Limb { op, high: false, x: Param(0), y: Temp(10), carry: Temp(1) }, 4, &["x[0]", "t10", "t1"][..]),
                (Limb { op, high: true, x: Param(0), y: Temp(10), carry: Temp(1) }, 2, &["x[0]", "t10", "t1"][..]),
                (Binary(op, Param(0), Temp(10)), 1, &["x[0]", "t10"][..]),
            ] {
                let plan = node.statements(spec);
                let spans = plan.bind(100, &mut text);
                let bytes = std::str::from_utf8(&text).unwrap();
                let fields = spans.map(|(a,b)| &bytes[a..b]);
                assert_eq!(fields[..copies], vec!["100"; copies]);
                assert_eq!(fields[copies..copies+args.len()], *args);
                assert!(fields[copies+args.len()..].iter().all(|s| s.is_empty()));
                assert_eq!(bytes, format!("100{}", args.concat()));
            }
        }
    }
}

#[test]
fn selection_keeps_the_same_operand_identities_in_lookup_code_and_proof_paths() {
    use column::{Atom::*, Node::Select};
    let mut out = Vec::new();
    for (yes, no, pair, arms) in [
        (Param(0), Temp(0), [0, 0, 2, 0], "{ x[0] } else { t0 }"),
        (Temp(0), Param(0), [2, 0, 0, 0], "{ t0 } else { x[0] }"),
        (Const(u64::MAX), Const(0), [1, u64::MAX, 1, 0], "{ 18446744073709551615u64 } else { 0u64 }"),
    ] {
        let node = Select { left: Param(0), right: Const(0), yes, no };
        let key = node.lookup_key();
        assert_eq!(key[..5], [6, 0, 0, 1, 0]);
        assert_eq!(key[5..], pair);
        out.clear();
        column::write_statements(&mut out, &[node], 1, false, native::templates()).unwrap();
        assert_eq!(out, format!("    let t1 = if x[0] <= 0u64 {arms};\n").as_bytes());
        let edge = (yes, no);
        assert!(!column::same_bound(edge, (no, yes)));
        assert_eq!(column::order_link(yes, no, edge, false), 2);
        assert_eq!(column::order_link(yes, no, edge, true), 0);
        assert_eq!(column::order_link(no, yes, edge, false), 0);
        assert_eq!(column::order_link(yes, yes, edge, false), 1);
    }
}

#[test]
fn statement_fields_use_the_selected_arm_and_share_the_limb_number() {
    use column::{Atom::*, Node, Op};
    let mut bytes = Vec::new();
    let mut rows = |node: Node, spec| {
        let plan = node.statements(spec);
        let spans = plan.bind(123, &mut bytes);
        let text = std::str::from_utf8(&bytes).unwrap();
        plan.rows[plan.first..plan.end].iter().map(|&[_, start, end]| {
            spans[start as usize..end as usize].iter().map(|&(a,b)| &text[a..b])
                .collect::<Vec<_>>().join(" ")
        }).collect::<Vec<_>>()
    };
    let select = Node::Select { left: Const(0), right: Param(0), yes: Temp(0), no: Const(1) };
    assert_eq!(rows(select, false), ["123 t0"]);
    assert_eq!(rows(select, true), ["123 0u64 x[0] t0 1u64"]);
    for op in [Op::Add, Op::Sub] {
        for high in [true, false] {
            let limb = Node::Limb { op, x: Temp(98), y: Const(9), carry: Param(2), high };
            let last = if high { "123 123" } else { "123 123 123 123" };
            assert_eq!(rows(limb, false), ["x[2]", "123 t98 9u64 x[2]", last]);
            assert_eq!(rows(limb, true), ["123 t98 9u64 x[2]", last]);
        }
    }
}

#[test]
fn rust_conditions_use_literal_endpoints_only_in_native_code() {
    use column::{Atom::*, Node};
    let atoms = [
        (Const(0), "0u64"), (Param(0), "x[0]"), (Temp(0), "t0"),
        (Const(1), "1u64"), (Const(u64::MAX - 1), "18446744073709551614u64"),
        (Const(u64::MAX), "18446744073709551615u64"),
    ];
    for (left, x) in atoms {
        for (right, y) in atoms {
            let select = Node::Select { left, right, yes: Temp(1), no: Param(2) };
            let limit = x == "0u64" || y == "18446744073709551615u64";
            for spec in [false, true] {
                let mut bytes = Vec::new();
                column::write_statements(&mut bytes, &[select], 2, spec, native::templates()).unwrap();
                let expected = if spec {
                    format!("                let t2 = if ({x} as int) <= ({y} as int) {{ t1 as int }} else {{ x[2] as int }};\n")
                } else if limit {
                    "    let t2 = t1;\n".to_owned()
                } else {
                    format!("    let t2 = if {x} <= {y} {{ t1 }} else {{ x[2] }};\n")
                };
                assert_eq!(bytes, expected.as_bytes());
                let f = front::Function { requires: vec![(left, right)], ..Default::default() };
                let list = f.list_text(10, !spec, &f.requires);
                assert_eq!(list, (spec || !limit).then(|| (format!("{x} <= {y}").into_bytes(), column::ListAction::Plain)));
            }
        }
    }
}

#[test]
fn rust_list_stops_at_the_last_representable_cursor() {
    use column::generated_rust::{omega_list_fetch, omega_list_step};
    let end = u64::MAX;
    for field in 10..=17 {
        let fetch = |pos| omega_list_fetch([field, pos, end]).1[0];
        assert_eq!(fetch(end - 1), if field <= 13 { 1 } else { 2 });
        let [event, cursor, ..] = omega_list_step([field,end - 1,end,end - 1,0,1,0,1,0]).1;
        assert_eq!((event, cursor), (3, end));
        assert_eq!(fetch(cursor), 0);
        let [action, next, ..] = omega_list_step([field,cursor,end,cursor,0,1,0,1,0]).1;
        assert_eq!((action, next), (0, end));
    }
}

#[test]
fn rust_lists_keep_order_and_separate_only_retained_items() {
    use column::{Atom::{Const, Param}, ListRow};
    for size in 0..=8 {
        for mask in 0..1usize << size {
            let bounds = (0..size).map(|i| {
                if mask & (1<<i) != 0 { (Param(i), Const(7)) }
                else if i%2 == 0 { (Const(0), Param(i)) }
                else { (Param(i), Const(u64::MAX)) }
            }).collect::<Vec<_>>();
            let f = front::Function { requires: bounds.clone(), guard: bounds.clone(), ..Default::default() };
            for native in [false, true] {
                let mut cursor = 0;
                let pieces = (0..size).filter_map(|i| {
                    if mask & (1<<i) != 0 { Some(format!("x[{i}] <= 7u64")) }
                    else if native { None }
                    else if i%2 == 0 { Some(format!("0u64 <= x[{i}]")) }
                    else { Some(format!("x[{i}] <= {}u64", u64::MAX)) }
                }).collect::<Vec<_>>();
                use column::ListAction::{Plain, Append};
                let wanted = |action| (!native || !pieces.is_empty()).then(|| (pieces.join(" && ").into_bytes(),action));
                assert_eq!(f.list_text(10, native, &f.requires), wanted(Plain));
                assert_eq!(f.list_text(12, native, &f.requires), wanted(if native { Append(17) } else { Plain }));
                let mut next = || column::list_next(10, &bounds, &[], size, &mut cursor, native);
                for (n, index) in (0..size).filter(|i| !native || mask & (1<<i) != 0).enumerate() {
                    let ListRow::Item(i, sep, x, y, _) = next() else { panic!("missing item") };
                    assert_eq!((i, sep, (x,y)), (index, n != 0, bounds[index]));
                }
                assert!(matches!((next(), native && mask == 0),
                    (ListRow::Done, false) | (ListRow::Omit, true)));
            }
        }
    }
}

#[test]
fn rust_list_uses_the_active_length_and_the_same_items_for_equality_and_return() {
    use column::Atom::*;
    let pre = [(Param(0), Const(7)), (Param(1), Param(2))];
    let result = [Temp(7), Param(2), Param(4), Param(5), Param(6)];
    let list = |field, fallback: &[_]| {
        let f = front::Function {
            requires: pre.to_vec(), result: result.to_vec(), fallback: fallback.to_vec(), ..Default::default()
        };
        String::from_utf8(f.list_text(field, false, &f.requires).unwrap().0).unwrap()
    };
    // xor_site has five outputs and no guard. Its last item must survive both writes.
    assert_eq!(list(10, &[]), "x[0] <= 7u64 && x[1] <= x[2]");
    assert_eq!(list(12, &[]), "");
    assert_eq!(list(14, &[]), "r.1[0] == t7 && r.1[1] == x[2] && r.1[2] == x[4] && r.1[3] == x[5] && r.1[4] == x[6]");
    assert_eq!(list(16, &[]), "[t7, x[2], x[4], x[5], x[6]]");
    for size in 0..=64 {
        let fallback = (0..size).rev().map(Param).collect::<Vec<_>>();
        let names = (0..size).rev().map(|i| format!("x[{i}]")).collect::<Vec<_>>();
        let equal = names.iter().enumerate().map(|(i,s)| format!("r.1[{i}] == {s}")).collect::<Vec<_>>();
        assert_eq!(list(15, &fallback), equal.join(" && "));
        assert_eq!(list(17, &fallback), format!("[{}]", names.join(", ")));
        assert_eq!(list(16, &fallback), list(16, &[]));
    }
}

#[test]
fn rust_list_fields_distinguish_sources_indices_and_wrappers() {
    use column::Atom::*;
    let result = [Param(3), Temp(2), Temp(2), Const(9), Param(7), Temp(5), Const(6),
        Param(0), Const(0), Temp(10), Const(u64::MAX)];
    let f = front::Function {
        requires: vec![(Const(0), Param(2))], guard: vec![(Temp(4), Const(17))],
        result: result.to_vec(), fallback: vec![Temp(2), Param(3)], ..Default::default()
    };
    let list = |field| {
        use column::ListAction::{Plain, Wrap};
        let (bytes, action) = f.list_text(field, false, &f.requires).unwrap();
        assert_eq!(action, if field == 11 || field == 13 { Wrap(9) } else { Plain });
        String::from_utf8(bytes).unwrap()
    };
    for field in [10,11] { assert_eq!(list(field), "0u64 <= x[2]"); }
    for field in [12,13] { assert_eq!(list(field), "t4 <= 17u64"); }
    assert_eq!(list(14), concat!("r.1[0] == x[3] && r.1[1] == t2 && r.1[2] == t2 && r.1[3] == 9u64",
        " && r.1[4] == x[7] && r.1[5] == t5 && r.1[6] == 6u64 && r.1[7] == x[0]",
        " && r.1[8] == 0u64 && r.1[9] == t10 && r.1[10] == 18446744073709551615u64"));
    assert_eq!(list(15), "r.1[0] == t2 && r.1[1] == x[3]");
    assert_eq!(list(16), "[x[3], t2, t2, 9u64, x[7], t5, 6u64, x[0], 0u64, t10, 18446744073709551615u64]");
    assert_eq!(list(17), "[t2, x[3]]");
    for field in 14..=17 {
        let empty = front::Function::default().list_text(field, false, &[]).unwrap();
        assert_eq!(empty.0, if field < 16 { "" } else { "[]" }.as_bytes());
    }
}

#[test]
fn rust_unsigned_endpoints_keep_the_spec_and_adjacent_tests() {
    let src = "fn edge(x:U64)->Reg[4] witness(x=3)
            requires 0<=x && 1<=x && x<=18446744073709551615 && x<=18446744073709551614
            ensures result==[select(0<=x,x,1),select(x<=18446744073709551615,x,2),select(x<=0,3,x),select(18446744073709551615<=x,4,x)]
        {
            return [select(0<=x,x,1),select(x<=18446744073709551615,x,2),select(x<=0,3,x),select(18446744073709551615<=x,4,x)];
        }
        fn always(x:U64)->(bool,U64) witness(x=0)
            requires 0<=x
            ensures result.0==true ==> (x<=18446744073709551615 && result.1==x)
            ensures result.0==false ==> (exists i in 0..1 => 18446744073709551615<x) && result.1==0
        {
            if x<=18446744073709551615 {return (true,x);} else {return (false,0);}
        }";
    let fs = front::parse(src).unwrap();
    let module = native::render(&fs, true);
    assert!(module.contains("requires 0u64 <= x[0] && 1u64 <= x[0] && x[0] <= 18446744073709551615u64"));
    assert!(module.contains("if (0u64 as int) <= (x[0] as int)"));
    assert!(module.contains("ensures r.0 == (x[0] <= 18446744073709551615u64)"));
    for code in [module, native::source(&fs)] {
        let edge = code.split_once("pub fn omega_edge").unwrap().1.split_once("\n}").unwrap().0;
        assert!(edge.contains("assert!(1u64 <= x[0] && x[0] <= 18446744073709551614u64);"));
        assert!(edge.contains("let t0 = x[0];\n    let t1 = x[0];"));
        assert!(edge.contains("if x[0] <= 0u64"));
        assert!(edge.contains("if 18446744073709551615u64 <= x[0]"));
        let always = code.split_once("pub fn omega_always").unwrap().1.split_once("\n}").unwrap().0;
        assert_eq!(always.split_once('{').unwrap().1.trim(), "(true, [x[0]])");
    }
    for x in [0, 1, u64::MAX-1, u64::MAX] {
        assert_eq!(native::interpret(&fs[0], &[x]).is_ok(), x > 0 && x < u64::MAX);
        assert_eq!(native::interpret(&fs[1], &[x]).unwrap(), (true, vec![x]));
    }
}

#[test]
fn rust_unsigned_endpoints_preserve_mixed_guards_and_unselected_calls() {
    let src = "fn safe(x:U64)->U64 witness(x=1) requires 0<=x && x<=9
        ensures result==x+1 {return x+1;}
        fn bound(x:U64)->U64 witness(x=1) requires x<=10
        ensures result==select(0<=x,x,safe(x)) {return select(0<=x,x,safe(x));}
        fn guarded(x:U64)->(bool,U64) witness(x=1) requires 0<=x
        ensures result.0==true ==> (1<=x && result.1==x-1)
        ensures result.0==false ==> (exists i in 0..1 => x<1) && result.1==0
        {if 1<=x {return (true,x-1);} else {return (false,0);}}";
    let mut fs = front::parse(src).unwrap();
    use front::Atom::{Const, Param, Temp};
    fs[2].guard = vec![(Const(0),Param(0)),(Const(1),Param(0)),(Param(0),Const(u64::MAX))];
    fs[2].checks.push(((Temp(0),Const(u64::MAX)), column::Origin::Width));
    for code in [native::render(&fs,true), native::source(&fs)] {
        let bound = code.split_once("pub fn omega_bound").unwrap().1.split_once("\n}").unwrap().0;
        assert!(bound.contains("let t0 = x[0].checked_add(1u64).unwrap();\n    let t1 = x[0];"));
        assert!(bound.contains("assert!(x[0] <= 9u64);"));
        assert!(!bound.contains("assert!(0u64"));
        assert!(code.contains("if !(1u64 <= x[0]) { return (false, [0u64]); }"));
        assert!(!code.contains("assert!(t0 <= 18446744073709551615u64)"));
    }
    assert!(proof::validate(&fs[1]).unwrap_err().contains("call precondition"));
    assert!(native::interpret(&fs[1], &[10]).unwrap_err().contains("call precondition"));
    assert_eq!(circuit_flags(&fs[1], &[10]), (true,true,true));
    assert_eq!(native::interpret(&fs[2], &[0]).unwrap(), (false, vec![0]));
    assert_eq!(native::interpret(&fs[2], &[1]).unwrap(), (true, vec![0]));
}

#[test]
fn rust_feature_reads_only_module_definitions_and_keeps_a_last_hit() {
    use column::{feature_request, RustFile::*};
    for mode in [Program, Driver] {
        assert_eq!(feature_request(mode, 0, 2, false), (0, 0, 0));
    }
    assert_eq!(feature_request(Module, 0, 0, false), (0, 0, 0));
    assert_eq!(feature_request(Module, 0, 2, false), (2, 0, 1));
    assert_eq!(feature_request(Module, 1, 2, false), (2, 1, 2));
    assert_eq!(feature_request(Module, 2, 2, false), (0, 2, 2));
    assert_eq!(feature_request(Module, 2, 2, true), (1, 2, 2));
    assert_eq!(feature_request(Module, usize::MAX - 1, usize::MAX, false),
        (2, usize::MAX - 1, usize::MAX));
}

#[test]
fn rust_files_keep_contracts_loops_and_dispatch_in_their_own_modes() {
    let plain = "fn plain(x:U64)->U64 witness(x=1) requires x<=1
        ensures result==x+1 {return x+1;}";
    let mut fs = front::parse(plain).unwrap();
    let one = native::render(&fs, true);
    assert!(one.starts_with("// Generated by omegalang build --emit-module.\n"));
    assert!(!one.contains("proc_macro_hygiene"));
    assert!(one.contains("requires x[0] <= 1u64,\n    ensures r.0 == (true),"));
    assert!(!one.contains("!r.0 ==>"));
    let mut loops = front::parse(COUNTDOWN).unwrap();
    fs.push(loops.remove(0));
    let module = native::render(&fs, true);
    let program = native::source(&fs);
    let driver = native::driver(&fs);
    assert!(module.starts_with("#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]\n"));
    assert_eq!(module.matches("proc_macro_hygiene").count(), 1);
    assert!(module.contains("ensures r.0, r.1[0] < 3,\n))]\npub fn omega_drain"));
    assert!(module.contains("verus_spec(invariant x[0] <= 11, decreases x[0],))]\n    while"));
    assert!(!module.contains("fn main"));
    assert!(program.starts_with("#![forbid(unsafe_code)]\npub fn omega_plain"));
    assert!(!program.contains("verus"));
    for text in [&program, &module] {
        assert!(text.find("omega_plain").unwrap() < text.find("omega_drain").unwrap());
        assert!(text.contains("while x[0] >= 3u64 { x[0] = x[0].checked_sub(3u64).unwrap(); }\n    (true, [x[0]])"));
    }
    assert!(program.ends_with(&driver));
    assert_eq!(program.matches("fn main()").count(), 1);
    assert_eq!(driver, concat!(
        "fn main() {\n    for line in std::io::stdin().lines() {\n        let line = line.unwrap();\n",
        "        let mut nums = line.split_whitespace().map(|s| s.parse::<u64>().unwrap());\n",
        "        let id = nums.next().unwrap();\n        let args: Vec<_> = nums.collect();\n        match id {\n",
        "            0 => { let (b,v) = omega_plain(args.try_into().unwrap()); println!(\"{b} {v:?}\"); }\n",
        "            1 => { let (b,v) = omega_drain(args.try_into().unwrap()); println!(\"{b} {v:?}\"); }\n",
        "            _ => panic!(\"unknown function\"),\n        }\n    }\n}\n",
    ));
}

#[test]
fn rust_dispatch_keeps_name_and_ordinal_even_for_equal_signatures() {
    use front::{Atom::*, Function};
    let functions = (0..=16).map(|i| Function {
        name: match i {
            14 => "spend".into(),
            16 => "clipped_gap".into(),
            _ => format!("case_{i}"),
        },
        inputs: 4, result: vec![Param(0), Param(1)], ..Function::default()
    }).collect::<Vec<_>>();
    let driver = native::driver(&functions);
    let program = native::source(&functions);
    let module = native::render(&functions, true);
    assert!(program.ends_with(&driver));
    for (i, f) in functions.iter().enumerate() {
        let arm = format!("            {i} => {{ let (b,v) = omega_{}(args.try_into().unwrap());", f.name);
        assert_eq!(driver.matches(&arm).count(), 1);
        let signature = format!("pub fn omega_{}(x: [u64; 4]) -> (bool, [u64; 2])", f.name);
        assert!(program.contains(&signature) && module.contains(&signature));
        assert!(!module.contains(&arm));
    }
}

#[test]
fn rust_file_binds_byte_slices_and_stops_at_the_broken_row() {
    use column::{Atom::*, RustFile::*, write_file};
    let mut source = front::Function {
        name: "opaque@text".into(), inputs: 12,
        requires: vec![(Const(0), Param(1))], guard: vec![(Param(0), Const(0))],
        result: vec![Param(9)], fallback: vec![Const(7)],
        checks: vec![((Param(1), Const(9)), column::Origin::Width), ((Const(0), Param(2)), column::Origin::Width),
            ((Param(3), Const(u64::MAX-1)), column::Origin::Call)],
        ..front::Function::default()
    };
    let fs = std::slice::from_ref(&source);
    let mut t = *native::templates();
    let mut out = Vec::new();
    write_file(&mut out, &t, fs, Program).unwrap();
    let text = String::from_utf8(out).unwrap();
    assert!(text.contains("omega_opaque@text(x: [u64; 12]) -> (bool, [u64; 1])"));
    assert!(text.contains("if !(x[0] <= 0u64) { return (false, [7u64]); }\n    assert!(x[1] <= 9u64);\n    assert!(x[3] <= 18446744073709551614u64);\n    (true, [x[9]])"));
    assert!(text.contains("0 => { let (b,v) = omega_opaque@text("));
    for (row, prefix, bad, failure) in [
        (16, "pub fn", [64,64,0], (2,2,false)),
        (21, "    if !", [64,64,64], (2,2,false)),
        (17, "    assert!", [64,256,0], (1,1,true)),
        (6, "            0 =>", [64,0,0], (1,1,false)),
    ] {
        let mut bytes = Vec::new();
        t[row][..3].copy_from_slice(&bad);
        assert_eq!(write_file(&mut bytes, &t, fs, Program), Err(failure));
        assert_eq!(bytes, text.as_bytes()[..text.find(prefix).unwrap()]);
        t[row] = native::templates()[row];
    }
    t[6][..4].copy_from_slice(&[64,58,64,0]);
    let mut bytes = Vec::new();
    write_file(&mut bytes, &t, fs, Driver).unwrap();
    assert!(String::from_utf8(bytes).unwrap().contains("0:opaque@text"));
    source.name.clear();
    let fs = std::slice::from_ref(&source);
    let mut empty = Vec::new();
    write_file(&mut empty, &t, fs, Driver).unwrap();
    assert!(String::from_utf8(empty).unwrap().contains("0:            _ =>"));
}

#[test]
fn rust_visits_each_definition_and_its_matching_driver_ordinal() {
    use column::{FileFields::*, RustFile::*};
    let names = ["add", "spend", "clipped_gap", "sum"];
    for functions in (0..=names.len()).map(|n| &names[..n]) {
        for mode in [Program, Module, Driver] {
            let plan = column::file_plan(mode, true);
            let mut visit = plan.visits(functions.len());
            let mut events = Vec::new();
            for _ in 0..=8 + 2 * functions.len() {
                let Some((a, i)) = accept_visit(&mut visit) else { break };
                match column::file_fields(a, mode, i, functions).1 {
                    Define(lib, f) => events.push((if lib { 2 } else { 1 }, 0, *f)),
                    Dispatch(id, f) => events.push((3, id, *f)),
                    Fixed => {}
                }
            }
            let mut expected = Vec::new();
            if !matches!(mode, Driver) {
                let define = if matches!(mode, Module) { 2 } else { 1 };
                expected.extend(functions.iter().map(|&name| (define, 0, name)));
            }
            if !matches!(mode, Module) {
                expected.extend(functions.iter().enumerate().map(|(i, &name)| (3, i, name)));
            }
            assert_eq!(events, expected);
            assert_eq!(accept_visit(&mut visit), None);
        }
    }
    assert_eq!(native::source(&[]), format!("#![forbid(unsafe_code)]\n{}", native::driver(&[])));
    assert!(!native::render(&[], true).contains("fn main"));
}

#[test]
fn rust_visits_all_checks_between_body_and_return() {
    for bits in 0..16 {
        let flags = |mask: u8| bits & mask != 0;
        let prefix = if flags(8) { 3 } else { 0 };
        let (plan, end) = column::function_plan(flags(1), flags(2), flags(4), prefix);
        assert_eq!(end, if flags(1) { prefix } else { 0 });
        for checks in [0, 1, 3, 4096] {
            let mut rows = plan.visits(checks);
            let mut expected = Vec::new();
            if flags(1) {
                expected.push(if flags(8) { 2 } else { 1 });
                expected.push(match (flags(2), flags(4), flags(8)) {
                    (true, _, _) => 3,
                    (_, false, _) => 4,
                    (_, _, false) => 5,
                    _ => 6,
                });
                if !flags(2) {
                    expected.extend([7, 8]);
                    if flags(4) { expected.push(9); }
                }
                expected.push(10);
            }
            expected.push(11);
            if flags(8) { expected.push(12); }
            expected.push(13);
            if flags(2) {
                expected.push(14);
                if flags(1) { expected.push(15); }
                expected.push(16);
            }
            if flags(4) { expected.push(17); }
            expected.push(18);
            for action in expected {
                assert_eq!(accept_visit(&mut rows), Some((action, 0)));
            }
            for i in 0..checks {
                assert_eq!(accept_visit(&mut rows), Some((19, i)));
            }
            assert_eq!(accept_visit(&mut rows), Some((20, 0)));
            assert_eq!(accept_visit(&mut rows), None);
            assert_eq!(accept_visit(&mut rows), None);
        }
    }
}

fn accept_visit(rows: &mut column::Visits<'_>) -> Option<(u64,usize)> {
    let request = rows.request();
    let event = request.event;
    assert!(rows.accept(request,event,true));
    event
}

#[test]
fn output_visits_refuse_failed_stale_and_mismatched_replies() {
    let plan = column::proof_plan();
    let mut rows = plan.visits(2);
    let begin = rows.request();
    assert_eq!(begin.event,Some((10,0)));
    assert!(!rows.accept(begin,Some((10,0)),false));
    assert!(!rows.accept(begin,Some((11,0)),true));
    assert!(!rows.accept(begin,None,true));
    let other = column::file_plan(column::RustFile::Module,false);
    assert!(!other.visits(2).accept(begin,Some((10,0)),true));
    assert!(!plan.visits(1).accept(begin,Some((10,0)),true));
    assert_eq!(accept_visit(&mut rows),Some((10,0)));
    let first = rows.request();
    assert!(!rows.accept(first,Some((4,1)),true));
    assert_eq!(accept_visit(&mut rows),Some((4,0)));
    assert!(!rows.accept(begin,Some((10,0)),true));
    assert!(!rows.accept(first,Some((4,0)),true));
    assert_eq!(accept_visit(&mut rows),Some((4,1)));
    assert_eq!(accept_visit(&mut rows),Some((11,0)));
    assert_eq!(accept_visit(&mut rows),None);
}

#[test]
fn declaration_completion_preserves_the_original_token_and_export_boundaries() {
    for before in [0,1,4095,4096,4097] {
        for after in [0,1,4095,4096,4097] {
            for exports in [0,1,4095,4096,4097] {
                for left in [0,1] {
                    let facts = (before,after,left,exports);
                    assert_eq!(column::source_stage(0,0,before,after,left,exports),
                        if facts == (0,0,0,0) { 1 } else { 0 });
                    assert_eq!(column::source_stage(0,1,before,after,left,exports),0);
                    for phase in 1..=2 {
                        assert_eq!(column::source_stage(phase,2,before,after,left,exports),4);
                        assert_eq!(column::source_stage(phase,0,before,after,left,exports),0);
                    }
                    assert_eq!(column::source_stage(1,1,before,after,left,exports),
                        if before <= 4096 && after == 0 && left == before && exports == 0 { 2 } else { 0 });
                    assert_eq!(column::source_stage(2,1,before,after,left,exports),
                        if before <= 4096 && before == after && left == 0 && 0 < exports && exports <= before
                        { 3 } else { 0 });
                    for kind in 0..=2 {
                        let expected = match kind {
                            0 if before == after && left == 0 && exports > 0 => 1,
                            1 | 2 if after > before => kind + 1,
                            _ => 0,
                        };
                        assert_eq!(column::heading_receipt(kind,before,after,exports,left),expected);
                    }
                }
                if exports > 4096 { continue; }
                for stored in [0,exports,exports+1,exports+2] {
                    for next in [0,1,4095] {
                        let expected = match (after > before && stored == exports+1,next) {
                            (true,0) => (2,after,0),
                            (true,n) => (1,before,n),
                            (false,_) => (0,before,0),
                        };
                        assert_eq!(column::group_receipt(before,after,exports,stored,next),expected);
                    }
                }
            }
        }
    }
}

#[test]
fn rebuilt_plans_repeat_only_their_own_rows() {
    let fs = front::parse(include_str!("../bootstrap/program.omega")).unwrap();
    let rule = |name: &str| {
        let f = fs.iter().find(|f| f.name == name).unwrap();
        (f, finite::encode(f).unwrap())
    };
    let (step, steps) = rule("visit");
    let file = rule("file_plan");
    let function = rule("function_plan");
    for ((plan, circuit), args, slot, action, count, expected) in [
        (&file, &[0, 0][..], 2, 4, 2, [1, 2, 1]),
        (&file, &[2, 0][..], 6, 8, 2, [1, 6, 1]),
        (&file, &[3, 0][..], 2, 4, 17, [1, 2, 1]),
        (&file, &[3, 0][..], 2, 4, 0, [0, 3, 0]),
        (&function, &[1, 0, 0, 0][..], 1, 4, 0, [1, 2, 0]),
        (&function, &[1, 0, 0, 0][..], 14, 19, 0, [0, 15, 0]),
        (&function, &[0, 0, 0, 0][..], 14, 19, 2, [1, 14, 1]),
    ] {
        let result = native::interpret(plan, args).unwrap();
        assert_eq!(circuit.observe(args).unwrap(), result);
        let (true, words) = result else { panic!() };
        assert_eq!(words[slot], action);
        let input = [*words.last().unwrap(), action, slot as u64, 0, count];
        let event = (true, expected.to_vec());
        assert_eq!(native::interpret(step, &input).unwrap(), event);
        assert_eq!(steps.observe(&input).unwrap(), event);
    }
}

#[test]
fn rebuilding_function_fields_bind_the_concrete_sources() {
    let fs = front::parse(include_str!("../bootstrap/program.omega")).unwrap();
    let plan = fs.iter().find(|f| f.name == "function_fields").unwrap();
    proof::validate(plan).unwrap();
    let circuit = finite::encode(plan).unwrap();
    omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
    for [item, inputs, outputs, exit, inv, guard, step, prefix, size] in [
        [10, 3, 2, 4, 5, 6, 7, 8, 9],
        [0, 0, 0, 0, 0, 0, 0, 0, 0],
        [4095, 256, 64, 0, u64::MAX, u64::MAX - 1, 1, 4095, 4096],
    ] {
        let args = |action| [action, item, inputs, outputs, exit, inv, guard, step, prefix, size];
        for (action, expected) in [
            (1, [3, 8, 10, 0, 0]),
            (2, [3, 8, 11, 0, 0]),
            (3, [5, 10, exit, 0, 0]),
            (4, [0, 11, 0, 0, 0]),
            (5, [3, 12, 12, 0, 0]),
            (6, [3, 12, 13, 0, 0]),
            (7, [2, 1, 0, size, 0]),
            (8, [3, 13, 14, 0, 0]),
            (9, [3, 14, 15, 0, 0]),
            (10, [0, 15, 0, 0, 0]),
            (11, [4, 16, inputs, outputs, 0]),
            (12, [2, 0, 0, prefix, 0]),
            (13, [3, 17, 10, 0, 1]),
            (14, [0, 18, 0, 0, 0]),
            (15, [5, 19, inv, 0, 0]),
            (16, [6, 20, guard, step, 0]),
            (17, [3, 21, 12, 0, 1]),
            (18, [2, 0, prefix, size, 0]),
            (19, [1, 17, item, 10, 1]),
            (20, [3, 22, 16, 0, 0]),
        ] {
            let result = (true, expected.to_vec());
            assert_eq!(native::interpret(plan, &args(action)).unwrap(), result);
            assert_eq!(circuit.observe(&args(action)).unwrap(), result);
        }
        for action in [0, 21] {
            assert!(native::interpret(plan, &args(action)).is_err());
            assert!(circuit.observe(&args(action)).is_err());
        }
    }
}

#[test]
fn rust_rows_bind_zero_values_and_split_at_both_ends() {
    use column::{Countdown, FunctionFields::*};
    use front::{Atom::*, Node::Binary, Op::Add};
    let nodes = [Binary(Add, Param(0), Const(1)), Binary(Add, Temp(0), Param(1))];
    let limits = Countdown { exit: 0, invariant: u64::MAX, guard: 4, step: 2 };
    let mut f = front::Function {
        name: "split".into(), inputs: 3, result: vec![Temp(1)],
        nodes: nodes.to_vec(), countdown: Some(limits), ..front::Function::default()
    };
    assert!(matches!(f.function_fields(3, 0).1, Number(0)));
    assert!(matches!(f.function_fields(15, 0).1, Number(u64::MAX)));
    assert!(matches!(f.function_fields(16, 0).1, Pair(4, 2)));
    assert!(matches!(f.function_fields(11, 0).1, Signature("split", 3, 1)));
    for prefix in 0..=nodes.len() {
        f.predicate_len = prefix;
        let row = |a| f.function_fields(a, 0).1;
        assert!(matches!(row(7), Statements(true, 0, s) if s == nodes));
        assert!(matches!(row(12), Statements(false, 0, s) if s == &nodes[..prefix]));
        assert!(matches!(row(18), Statements(false, i, s) if i == prefix && s == &nodes[i..]));
    }
}

#[test]
fn rust_rows_bind_distinct_input_output_widths_and_both_local_checks() {
    use column::FunctionFields::{Check, List, Signature};
    use front::Atom::{Temp, Const};
    let fs = front::parse("module rows::pair;
        fn pair(a:Reg[2,8], b:Reg[2,8])->Reg[2,8]
        witness(a=[1,3],b=[1,2])
        requires forall i in 0..2 => a[i]<=127 && b[i]<=127
        ensures forall i in 0..2 => result[i]==a[i]+b[i]
        {return a+b;}").unwrap();
    let view = &fs[0];
    assert!(matches!(view.function_fields(11, 0), (16, Signature("pair", 4, 2))));
    assert_eq!(view.checks.len(), 2);
    assert!(matches!(view.function_fields(1, 0), (8, List(10, false))));
    assert!(matches!(view.function_fields(13, 0), (17, List(10, true))));
    assert!(matches!(view.function_fields(17, 0), (21, List(12, true))));
    assert!(matches!(view.function_fields(19, 0), (17, Check(10, true, (Temp(0), Const(255))))));
    assert!(matches!(view.function_fields(19, 1), (17, Check(10, true, (Temp(1), Const(255))))));
}

#[test]
fn input_and_local_assertions_consume_the_same_list_template() {
    use column::{Atom::*, Origin, RustFile::Program, write_file};
    let mut template = *native::templates();
    template[17][..4].copy_from_slice(&[b'{' as u64, 64, b'}' as u64, 0]);
    let function = front::Function {
        name: "limit".into(), inputs: 2,
        requires: vec![(Const(0), Param(0)), (Param(0), Const(99)), (Param(1), Const(77))],
        guard: vec![(Param(0), Param(1))],
        result: vec![Param(1)], fallback: vec![Param(0)],
        checks: vec![((Const(0), Param(1)), Origin::Width), ((Param(1), Const(7)), Origin::Width),
            ((Param(1), Const(u64::MAX)), Origin::Call), ((Const(1), Param(0)), Origin::Call)],
        ..Default::default()
    };
    let mut out = Vec::new();
    write_file(&mut out, &template, &[function], Program).unwrap();
    let text = String::from_utf8(out).unwrap();
    assert!(text.contains(concat!("{x[0] <= 99u64 && x[1] <= 77u64}",
        "    if !(x[0] <= x[1]) { return (false, [x[0]]); }\n",
        "{x[1] <= 7u64}{1u64 <= x[0]}    (true, [x[1]])")), "{text}");
}

#[test]
fn native_input_limits_reject_bad_requests_but_allow_short_balances() {
    let add = ADD.split("module mm2").next().unwrap();
    let transfer = "module mm2::balances;
        fn transfer(s:Reg[2],den:Reg[2],num:Reg[2])->(bool,Reg[2])
        witness(s=[1,2],den=[1,2],num=[5,6])
        requires forall i in 0..2 => s[i]<=100 && num[i]<=100
        ensures result.0==true ==> (forall i in 0..2 => s[i]>=den[i] && result.1[i]==(s[i]-den[i])+num[i])
        ensures result.0==false ==> (exists i in 0..2 => s[i]<den[i]) && result.1==s
        {if s>=den {return (true,(s-den)+num);} else {return (false,s);}}";
    let fs = front::parse(&format!("{add}{transfer}")).unwrap();
    for f in &fs {
        proof::validate(f).unwrap();
    }
    assert!(native::interpret(&fs[0], &[101,2]).is_err());
    let run = |args| native::interpret(&fs[1], args);
    assert_eq!(run(&[1,2,1,2,5,6]).unwrap(), (true, vec![5,6]));
    assert_eq!(run(&[1,2,1,3,5,6]).unwrap(), (false, vec![1,2]));
    assert!(run(&[1,2,1,2,5,101]).is_err());
    assert!(run(&[1,2,1,3,5,101]).is_err());
    for rust in [native::render(&fs, true), native::source(&fs)] {
        let checks = rust.lines().map(str::trim_start)
            .filter(|s| s.starts_with("assert!(") || s.starts_with("if !(")).collect::<Vec<_>>();
        assert_eq!(checks, [
            "assert!(x[0] <= 100u64 && x[1] <= 100u64);",
            "assert!(x[0] <= 100u64 && x[4] <= 100u64 && x[1] <= 100u64 && x[5] <= 100u64);",
            "if !(x[2] <= x[0] && x[3] <= x[1]) { return (false, [x[0], x[1]]); }",
        ]);
    }
}

#[test]
fn rust_fields_distinguish_both_results_local_bounds_and_loop_literals() {
    let src = "fn choose(x:U64,y:U64)->(bool,Reg[2])
        witness(x=3,y=2) requires x<=7 && y<=8
        ensures result.0==true ==> (y<=x && result.1==[x-y,y])
        ensures result.0==false ==> (exists i in 0..1 => x<y) && result.1==[y,x]
        {if y<=x {return (true,[x-y,y]);} else {return (false,[y,x]);}}
        fn pair(x:Nat[8],y:Nat[8])->Reg[2,8] witness(x=1,y=2) requires x<=7 && y<=8
        ensures result==[y+1,x+2] {return [y+1,x+2];}
        fn drain(x:U64)->U64 witness(x=12) requires x<=16 ensures result<5
        {while x>=4 invariant x<=17 decreases x {x=x-2;} return x;}";
    let fs = front::parse(src).unwrap();
    for f in &fs {
        proof::validate(f).unwrap();
    }
    assert_eq!(native::interpret(&fs[0], &[6,2]).unwrap(), (true, vec![4,2]));
    assert_eq!(native::interpret(&fs[0], &[2,6]).unwrap(), (false, vec![6,2]));
    assert!(native::interpret(&fs[0], &[8,2]).is_err());
    let module = native::render(&fs, true);
    assert!(module.contains("requires x[0] <= 7u64 && x[1] <= 8u64,\n    ensures r.0 == (x[1] <= x[0]),"));
    assert!(module.contains("r.1[0] == t0 && r.1[1] == x[1]\n            },\n            !r.0 ==> (r.1[0] == x[1] && r.1[1] == x[0]),"));
    assert!(module.contains("ensures r.0, r.1[0] < 5,"));
    assert!(module.contains("invariant x[0] <= 17, decreases x[0]"));
    let program = native::source(&fs);
    for text in [&module, &program] {
        assert!(text.contains(concat!(
            "    if !(x[1] <= x[0]) { return (false, [x[1], x[0]]); }\n",
            "    let t0 = x[0].checked_sub(x[1]).unwrap();\n",
            "    (true, [t0, x[1]])")));
        assert!(text.contains("    assert!(t0 <= 255u64);\n    assert!(t1 <= 255u64);\n    (true, [t0, t1])"));
        assert!(text.contains("while x[0] >= 4u64 { x[0] = x[0].checked_sub(2u64).unwrap(); }"));
    }
    let driver = native::driver(&fs);
    assert!(program.ends_with(&driver));
    assert!(driver.contains("2 => { let (b,v) = omega_drain("));
    assert!(driver.contains("_ => panic!(\"unknown function\")"));
}

const CLIPPED: &str = "fn clipped_gap(x:Nat[128],y:Nat[128])->(bool,Nat[128])
        witness(x=[3,0],y=[2,0]) requires 1<=x
        ensures result.0==true ==> (x>=y && result.1==x-y)
        ensures result.0==false ==> (exists i in 0..1 => x<y) && result.1==0
        {if x>=y {return (true,x-y);} else {return (false,0);}}";

#[test]
fn body_plans_require_a_complete_block_and_fresh_locals() {
    let rules = front::parse(include_str!("../bootstrap/body.omega")).unwrap();
    assert_eq!(native::render(&rules, true), include_str!("../src/generated_body.rs"));
    let head = "fn f(x:U64)->U64 witness(x=3) requires x<=5 ensures (result==x+1)";
    let f = front::parse(&format!("{head} {{let a=x; let b=a+1; return b;}}")).unwrap().remove(0);
    proof::validate(&f).unwrap();
    assert_eq!(native::interpret(&f, &[5]).unwrap(), (true, vec![6]));
    for (tail, error) in [
        ("", "PARSE_ERROR: missing body"),
        ("{let", "PARSE_ERROR: unexpected end of file"),
        ("{let 7+x;", "PARSE_ERROR: invalid identifier 7"),
        ("{let result=x;", "PARSE_ERROR: invalid identifier result"),
        ("{let a+x;", "PARSE_ERROR: expected =, got \"+\""),
        ("{let x=x;", "TYPE_ERROR: reassignment"),
        ("{let a=x; while", "PROOF_GAP: loop must be the first statement of a scalar function"),
        ("{let a=x;}", "PARSE_ERROR: expected return, got \"}\""),
        ("{return x", "PARSE_ERROR: expected ;, got \"\""),
        ("{return x;", "PARSE_ERROR: expected }, got \"\""),
        ("{return x; let a=x;}", "PARSE_ERROR: expected }, got \"let\""),
        ("{returnX x;}", "PARSE_ERROR: expected return, got \"returnX\""),
    ] {
        assert_eq!(front::parse(&format!("{head}{tail}")).unwrap_err(), error, "{tail}");
    }
    let bad = format!("{} {{return x;}}", head.replace("result==x+1", "result<=x"));
    assert_eq!(front::parse(&bad).unwrap_err(), "PROOF_GAP: unsupported postcondition");
}

#[test]
fn body_plans_bind_the_result_on_each_path_before_proof() {
    let wrong = CLIPPED.replace("false,0", "false,x");
    let returning_input = wrong.replace("result.1==0", "result.1==x");
    for (src, expected, valid) in [
        (CLIPPED, vec![0, 0], true),
        (wrong.as_str(), vec![1, 0], false),
        (returning_input.as_str(), vec![1, 0], true),
    ] {
        let f = front::parse(src).unwrap().remove(0);
        assert_eq!(native::interpret(&f, &[1, 0, 2, 0]).unwrap(), (false, expected));
        if valid {
            proof::validate(&f).unwrap();
        } else {
            assert_eq!(proof::validate(&f).unwrap_err(), "PROOF_GAP: SSA expression differs from postcondition");
        }
    }
    for (old, new, error) in [
        ("return (true", "return (false", "PARSE_ERROR: expected true, got \"false\""),
        ("return (false", "return (true", "PARSE_ERROR: expected false, got \"true\""),
        ("else", "otherwise", "PARSE_ERROR: expected else, got \"otherwise\""),
        ("(x>=y", "(x<=y", "PROOF_GAP: success guard differs from contract"),
        ("(x>=y && result.1==x-y)", "(x>=y)", "PROOF_GAP: success guard differs from contract"),
        ("0..1", "0..2", "PROOF_GAP: guard coverage"),
        ("x<y", "y<x", "PROOF_GAP: failure guard differs from contract"),
        ("x<y", "x<=y", "PARSE_ERROR: expected <, got \"<=\""),
        ("result.1==0", "result.1<=0", "PARSE_ERROR: expected ==, got \"<=\""),
        ("result.1==0", "result.1==0 trailing", "PROOF_GAP: unsupported contract or unmatched expression"),
    ] {
        assert_eq!(front::parse(&CLIPPED.replace(old, new)).unwrap_err(), error, "{new}");
    }
}

#[test]
fn failure_contract_reads_the_returned_value_on_both_sides_of_less_than() {
    let choose = |guard: &str, success: &str, fail: &str, fallback: &str| format!(
        "fn choose(x:Nat[8],d:Nat[8])->(bool,Nat[8])
         witness(x=2,d=1) requires 0<=x
         ensures result.0==true ==> ({guard} && result.1=={success})
         ensures result.0==false ==> (exists i in 0..1 => {fail}) && result.1=={fallback}
         {{if {guard} {{return (true,{success});}} else {{return (false,{fallback});}}}}"
    );
    for (success, fail, fallback) in [
        ("x", "result.1<d", "d"), // x=0,d=1 would require 1<1.
        ("x", "result.1<d", "255"),
        ("x", "result.1<d", "0"), // Param(0) and Const(0) are distinct.
        ("d", "x<result.1", "x"),
        ("x", "result.1<result.1", "d"),
    ] {
        assert_eq!(front::parse(&choose("x>=d", success, fail, fallback)).unwrap_err(),
            "PROOF_GAP: failure guard differs from contract", "{fail} with {fallback}");
    }
    for (guard, success, fail, fallback, failed_value, success_value) in [
        ("x>=d", "x", "result.1<d", "x", 0, 5),
        ("x>=d", "x-d", "result.1<d", "x", 0, 3),
        ("x>=d", "d", "result.1<d", "x", 0, 2),
        ("x>=d", "x", "x<result.1", "d", 3, 5),
        ("2>=d", "x", "result.1<d", "2", 2, 5),
    ] {
        let f = front::parse(&choose(guard, success, fail, fallback)).unwrap().remove(0);
        proof::validate(&f).unwrap();
        assert_eq!(native::interpret(&f, &[0, 3]).unwrap(), (false, vec![failed_value]));
        assert_eq!(native::interpret(&f, &[5, 2]).unwrap(), (true, vec![success_value]));
    }
}

#[test]
fn failure_contract_uses_the_wide_predicate_and_indexed_fallback() {
    let wide = CLIPPED.replace("false,0", "false,x").replace("result.1==0", "result.1==x")
        .replace("x<y", "result.1<y");
    let f = front::parse(&wide).unwrap().remove(0);
    proof::validate(&f).unwrap();
    assert_eq!(native::interpret(&f, &[u64::MAX, 0, 0, 1]).unwrap(), (false, vec![u64::MAX, 0]));
    let indexed = FIRE.replace("s[i] < den[i]", "result.1[i] < den[i]");
    let f = front::parse(&indexed).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let mut input = [1; 24];
    input[7] = 0;
    assert_eq!(native::interpret(&f, &input).unwrap(), (false, input[..8].to_vec()));
    for invalid in [
        wide.replace("false,x", "false,y"),
        indexed.replace("result.1[i] < den", "result.1[0] < den"),
        indexed.replace("result.1[i] < den[i]", "result.1 < den"),
    ] {
        assert_eq!(front::parse(&invalid).unwrap_err(), "PROOF_GAP: failure guard differs from contract");
    }
    let mismatch = indexed.replace("result.1[i] < den", "result.1 < den");
    assert_eq!(front::parse(&mismatch).unwrap_err(), "TYPE_ERROR: incompatible lane types");
}

#[test]
fn guard_matching_keeps_both_tags_full_values_and_source_order() {
    use column::Atom::{Const, Param, Temp};
    let a = (Param(0), Const(1));
    let b = (Temp(0), Const(1));
    let c = (Param(0), Const((1 << 63) + 1));
    let guard = [a, b, c];
    assert!(column::success_guard(&guard, &guard));
    for actual in [&[b, a, c][..], &[a, b], &[a, b, c, c], &[a, b, a], &[a, b, (c.1, c.0)]] {
        assert!(!column::success_guard(&guard, actual));
    }
    for (i, pair) in guard.iter().enumerate() {
        assert!(column::failure_guard(&guard, &[*pair], i));
        assert!(!column::failure_guard(&guard, &[guard[(i + 1) % guard.len()]], i));
        assert!(!column::failure_guard(&guard, &[*pair, *pair], i));
    }
    assert!(!column::failure_guard(&guard, &[], 0));
    assert!(!column::failure_guard(&guard, &[a], guard.len()));

    let reordered = FIRE.replace("s[i] >= den[i]", "s[0] >= den[0]");
    assert_eq!(front::parse(&reordered).unwrap_err(), "PROOF_GAP: success guard differs from contract");
}

#[test]
fn body_plans_quantify_every_slot_and_preserve_guard_orientation() {
    let src = FIRE.replace("if s >= den", "if forall i in 0..8 => den[i] <= s[i]");
    let f = front::parse(&src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let mut input = [1; 24];
    input[23] = 3;
    assert_eq!(native::interpret(&f, &input).unwrap(), (true, vec![1,1,1,1,1,1,1,3]));
    for i in 0..8 {
        input[i] = 0;
        assert_eq!(native::interpret(&f, &input).unwrap(), (false, input[..8].to_vec()));
        input[i] = 1;
    }
    for n in [0, 65, u64::MAX] {
        let invalid = src.replacen("0..8", &format!("0..{n}"), 1);
        assert_eq!(front::parse(&invalid).unwrap_err(), "TYPE_ERROR: range must be nonempty and finite");
    }
    let reversed = src.replace("s[i] < den[i]", "den[i] < s[i]");
    assert_eq!(front::parse(&reversed).unwrap_err(), "PROOF_GAP: failure guard differs from contract");
}

#[test]
fn countdown_reads_exactly_one_body_and_four_contract_tokens() {
    use column::Cursor;
    let state = "state_0123456789";
    let source = "while state_0123456789 >= 03 invariant state_0123456789 <= 18446744073709551615 \
        decreases state_0123456789 { state_0123456789 = state_0123456789 - B ; } \
        return state_0123456789 ; } fn next";
    let body = front::lex(source).unwrap();
    let post = front::lex("ensures result < 0005").unwrap();
    let binding = Some((b"B".as_slice(), 2));
    let mut at = Cursor { tokens: &body, position: 4096 - body.len() };
    let c = at.read_countdown(&post, state, binding).unwrap();
    assert_eq!((c.guard, c.invariant, c.step, c.exit), (3, u64::MAX, 2, 5));
    assert_eq!(at.position, 4094);
    assert_eq!(at.tokens.iter().map(|t| t.raw).collect::<Vec<_>>(), ["fn", "next"]);

    let exact = &body[..22];
    let mut at = Cursor { tokens: exact, position: 4096 - exact.len() };
    let c = at.read_countdown(&post, state, binding).unwrap();
    assert_eq!((c.guard, c.invariant, c.step, c.exit), (3, u64::MAX, 2, 5));
    assert_eq!(at.position, 4096);
    assert!(at.tokens.is_empty());

    let rejected = |ts: &[front::Token<'_>], saved: &[front::Token<'_>]| {
        let position = 4096 - ts.len();
        let mut at = Cursor { tokens: ts, position };
        assert!(at.read_countdown(saved, state, binding).is_err());
        assert_eq!(at.position, position);
        assert!(std::ptr::eq(at.tokens, ts));
    };
    for n in 0..22 {
        rejected(&body[..n], &post);
        let mut parts: Vec<_> = body.iter().map(|t| t.raw).collect();
        parts[n] = "state_012345678x";
        let changed = parts.join(" ");
        rejected(&front::lex(&changed).unwrap(), &post);
    }
    for n in 0..4 {
        rejected(&body, &post[..n]);
        let mut parts: Vec<_> = post.iter().map(|t| t.raw).collect();
        parts[n] = "bad";
        let changed = parts.join(" ");
        rejected(&body, &front::lex(&changed).unwrap());
    }
    for text in ["ensures result == 00", "ensures result < 18446744073709551616",
                 "ensures result < 2 && x <= 1"] {
        rejected(&body, &front::lex(text).unwrap());
    }
}

#[test]
fn countdown_checks_the_body_before_the_saved_contract() {
    let bad_post = COUNTDOWN.replace("result < 3", "result <= nope");
    for (old, new, error) in [
        ("while x", "while xx", "PARSE_ERROR: expected x, got \"xx\""),
        ("x - 3", "x - bad", "TYPE_ERROR: expected U64 literal"),
        ("return x;", "return x", "PARSE_ERROR: expected ;, got \"}\""),
    ] {
        assert_eq!(front::parse(&bad_post.replace(old, new)).unwrap_err(), error);
    }
    assert_eq!(front::parse(&bad_post).unwrap_err(), "PARSE_ERROR: expected <, got \"<=\"");
    let short = COUNTDOWN.split_once("x - 3").unwrap().0;
    assert_eq!(front::parse(&format!("{short}x -")).unwrap_err(), "PARSE_ERROR: unexpected end of file");
}

#[test]
fn body_plans_read_the_same_state_and_an_exact_loop_exit() {
    let fs = front::parse(COUNTDOWN).unwrap();
    for (f, expected) in fs.iter().zip([(3, 11, 3, 3), (1, 64, 1, 1)]) {
        let c = f.countdown.unwrap();
        assert_eq!((c.guard, c.invariant, c.step, c.exit), expected);
    }
    let lt = front::parse(&COUNTDOWN.replace("result == 0", "result < 1")).unwrap();
    assert_eq!(native::interpret(&lt[1], &[64]).unwrap(), (true, vec![0]));
    for (old, new, error) in [
        ("result == 0", "result == 1", "PARSE_ERROR: expected 0, got \"1\""),
        ("result < 3", "result <= 3", "PARSE_ERROR: expected <, got \"<=\""),
        ("result < 3", "result < 3 && x>=1", "PROOF_GAP: unsupported loop postcondition"),
        ("invariant x", "invariant y", "PARSE_ERROR: expected x, got \"y\""),
        ("decreases x", "decreases y", "PARSE_ERROR: expected x, got \"y\""),
        ("x = x", "x = y", "PARSE_ERROR: expected x, got \"y\""),
        ("return x", "return y", "PARSE_ERROR: expected x, got \"y\""),
    ] {
        assert_eq!(front::parse(&COUNTDOWN.replace(old, new)).unwrap_err(), error, "{new}");
    }
}

#[test]
fn rust_layout_checks_predicates_and_returns_before_the_disabled_body() {
    let fs = front::parse(CLIPPED).unwrap();
    let f = &fs[0];
    assert!(native::interpret(f, &[0, 0, 2, 0]).is_err());
    assert_eq!(native::interpret(f, &[1, 0, 2, 0]).unwrap(), (false, vec![0, 0]));
    assert_eq!(native::interpret(f, &[0, 1, 1, 0]).unwrap(), (true, vec![u64::MAX, 0]));
    let module = native::render(&fs, true);
    assert!(module.contains("requires {\n                let w0 = (x[0] as int)"));
    assert!(module.contains("ensures r.0 == ({\n                let w0 = (x[0] as int)"));
    assert!(module.contains("r.1[0] == t4 && r.1[1] == t5\n            },\n            !r.0 ==> (r.1[0] == 0u64 && r.1[1] == 0u64),"));
    for text in [module, native::source(&fs)] {
        let (_, mut rest) = text.split_once("pub fn omega_clipped_gap").unwrap();
        for fragment in [
            "let t3 = if w3 <",
            "assert!(t1 <= 0u64);",
            "if !(t3 <= 0u64) { return (false, [0u64, 0u64]); }",
            "let w4 =",
            "let t5 =",
            "assert!(t3 <= 0u64);",
            "(true, [t4, t5])",
        ] {
            rest = rest.split_once(fragment).unwrap_or_else(|| panic!("{fragment}")).1;
        }
    }
}

fn response(text: &str) -> scout::Reply {
    scout::Reply {
        status: Some(0),
        stdout: text.into(),
        stderr: String::new(),
    }
}

fn model(x: u64) -> scout::Reply {
    response(&format!(
        "sat\n(\n (define-fun x0 () (_ BitVec 64) #b{x:064b})\n)\n"
    ))
}

#[test]
fn scout_round_trip_and_exit_record() {
    let mut funcs = front::parse(COUNTDOWN).unwrap();
    scout::prepare(&mut funcs[0],|program,args,stdin,deadline|{
        assert_eq!(program,"bitwuzla");
        assert_eq!(args,["--print-model","-t","200"]);
        assert_eq!(deadline,std::time::Duration::from_millis(200));
        assert_eq!(stdin,"(set-logic QF_BV)\n(declare-fun x0 () (_ BitVec 64))\n(assert (bvule (_ bv11 64) x0))\n(assert (bvule x0 (_ bv11 64)))\n(check-sat)\n");
        Ok(model(11))
    }).unwrap();
    assert_eq!(funcs[0].witness, [11]);
    let (_, proof) = proof::emit("", &funcs).unwrap();
    assert!(proof.contains("(arithmetic 'drain_sound 's 2 3 {0 - 1})"));
    assert_eq!(
        native::interpret(&funcs[0], &[11]).unwrap(),
        (true, vec![2])
    );
    for i in 0..=64 {
        assert_eq!(native::interpret(&funcs[1], &[i]).unwrap(), (true, vec![0]))
    }
}

#[test]
fn invalid_countdowns_never_certify() {
    for (from, to) in [
        ("x <= 64", "x <= 1025"),
        ("invariant x <= 64", "invariant x <= 63"),
        ("x - 1", "x - 0"),
        ("x - 1", "x - 2"),
        ("x >= 1 invariant", "x >= 2 invariant"),
    ] {
        let src = COUNTDOWN.replace(from, to);
        assert_ne!(src, COUNTDOWN);
        let f = front::parse(&src).unwrap().remove(1);
        assert_eq!(f.validate(), Err(column::ValidationError::Countdown), "{to}");
        assert!(finite::encode(&f).is_err(), "{to}");
        assert!(
            proof::validate(&f).unwrap_err().contains("PROOF_GAP: loop"),
            "{to}"
        );
    }
}

#[test]
fn scout_model_names_are_exact_and_order_independent() {
    let mut aliases = Vec::new();
    for name in ["x00", "x+0", "x01", "x1", "x", "x18446744073709551616", "y0"] {
        let mut f = front::parse(COUNTDOWN).unwrap().remove(0);
        let text = model(11).stdout.replace("x0", name);
        match scout::prepare(&mut f, |_, _, _, _| Ok(response(&text))) {
            Ok(()) => aliases.push(name),
            Err(err) => {
                assert!(err.starts_with("SOLVER_MODEL:"));
                assert!(f.witness.is_empty());
            }
        }
    }
    assert!(aliases.is_empty(), "accepted aliases {aliases:?}");

    let mut f = front::Function { inputs: 11, ..Default::default() };
    let mut lines = String::from("sat\n(\n");
    for i in (0..11).rev() {
        lines.push_str(&format!("(define-fun x{i} () (_ BitVec 64) #b{i:064b})\n"));
    }
    lines.push_str(")\n");
    scout::prepare(&mut f, |_, _, text, _| {
        assert!(text.contains("(declare-fun x10 () (_ BitVec 64))"));
        Ok(response(&lines))
    }).unwrap();
    assert_eq!(f.witness, (0..11).collect::<Vec<_>>());
    for invalid in [
        lines.replace("x10 ", "x1 "),
        lines.replace("x10 ", "x010 "),
        lines.replace("x10 ", "x11 "),
        lines.replace("x10 ", "x+10 "),
        lines.replace("(_ BitVec 64)", "(_ BitVec 63)"),
        lines.replace("#b", "#b0"),
        lines.replace("#b0", "#b+"),
        lines.replace(")\n", ")\nextra\n"),
        lines.lines().filter(|s| !s.contains("x10 ")).collect::<Vec<_>>().join("\n"),
    ] {
        f.witness.clear();
        let err = scout::prepare(&mut f, |_, _, _, _| Ok(response(&invalid))).unwrap_err();
        assert!(err.starts_with("SOLVER_MODEL:"), "{err}");
        assert!(f.witness.is_empty());
    }
}

#[test]
fn smt_schedule_preserves_absolute_definition_ids_and_empty_guard() {
    assert_eq!(column::smt_fields(0,1),(false,0,1));
    assert_eq!(column::smt_fields(0,2),(false,1,2));
    assert_eq!(column::smt_fields(1,0),(true,0,1));
    assert_eq!(column::smt_fields(2,0),(true,0,1));
    assert_eq!(column::model_word(&[b'1';64]), Some(u64::MAX));
    assert_eq!(column::model_word(&[b'0';64]), Some(0));
    for i in 0..64 {
        let mut bits = [b'0';64];
        bits[i] = b'1';
        assert_eq!(column::model_word(&bits), Some(1u64 << (63-i)));
        bits[i] = b'2';
        assert_eq!(column::model_word(&bits), None);
    }
    use column::{query_range, query_row, smt_steps};
    use front::{Atom::*, Function, Node, Op};
    let mut f = Function {
        inputs: 2,
        predicate_len: 1,
        nodes: vec![
            Node::Limb { op: Op::Sub, x: Param(0), y: Param(1), carry: Const(0), high: true },
            Node::Binary(Op::Add, Param(0), Param(1)),
            Node::Binary(Op::Sub, Temp(1), Param(1)),
        ],
        requires: vec![(Temp(0),Const(0))],
        post: vec![(Temp(2),Param(0))],
        ..Default::default()
    };
    let visit = |f: &Function, bug| {
        let mut rows = Vec::new();
        for phase in smt_steps(bug) {
            let (start,end) = query_range(f, phase);
            let mut cursor = start;
            while let Some((op,i,next)) = query_row(phase,cursor,start,end) {
                assert_eq!(next, cursor+1);
                rows.push((op,i));
                cursor = next;
            }
        }
        rows
    };
    assert_eq!(visit(&f,false), [(11,0),(1,0),(1,1),(2,0),(3,0),(10,0)]);
    assert_eq!(visit(&f,true), [(11,0),(1,0),(1,1),(2,0),(3,0),(12,0),(13,0),
        (5,1),(5,2),(7,0),(9,0),(10,0)]);
    f.guard = vec![(Param(1),Param(0)),(Const(1),Param(0))];
    f.checks = vec![((Temp(1),Const(9)),column::Origin::Width)];
    f.otherwise = vec![(Param(1),Const(0))];
    assert_eq!(visit(&f,true), [(11,0),(1,0),(1,1),(2,0),(3,0),
        (12,0),(4,0),(4,1),(13,0),(5,1),(5,2),(6,0),(7,0),(8,0),(9,0),(10,0)]);
}

#[test]
fn scout_violation_query_preserves_widths_operand_order_and_both_exits() {
    use front::{Atom::*, Function, Node::*, Op::*};
    let limb = |op, x, y, carry, high| Limb { op, x, y, carry, high };
    let (x, y, zero) = (Param(0), Param(1), Const(0));
    let mut f = Function {
        inputs: 2, witness: vec![4, 2],
        predicate_len: 1,
        requires: vec![(Temp(0), zero)],
        guard: vec![(Const(1), x), (y, x)],
        nodes: vec![
            limb(Sub, x, y, zero, true),
            limb(Add, y, x, Temp(0), false),
            limb(Add, y, x, Temp(0), true),
            limb(Sub, x, y, Temp(2), false),
            limb(Sub, x, y, Temp(2), true),
            Select { left: x, right: y, yes: Temp(1), no: Temp(3) },
            Binary(Add, Temp(5), x),
            Binary(Sub, Temp(6), y),
        ],
        checks: [((Temp(7), Const(8)), column::Origin::Width)].into(),
        post: vec![(Temp(7), x)], otherwise: vec![(x, Const(1))],
        ..Default::default()
    };
    let mut calls = 0;
    let err = scout::prepare(&mut f, |_, _, query, _| {
        calls += 1;
        assert_eq!(query, concat!(
            "(set-logic QF_BV)\n(declare-fun x0 () (_ BitVec 64))\n(declare-fun x1 () (_ BitVec 64))\n",
            "(define-fun t0 () (_ BitVec 64) (ite (bvult ((_ zero_extend 1) x0) (bvadd ((_ zero_extend 1) x1) ((_ zero_extend 1) (_ bv0 64)))) (_ bv1 64) (_ bv0 64)))\n",
            "(assert (bvule t0 (_ bv0 64)))\n",
            "(define-fun active () Bool (and (and true (bvule (_ bv1 64) x0)) (bvule x1 x0)))\n",
            "(define-fun t1 () (_ BitVec 64) ((_ extract 63 0) (bvadd (bvadd ((_ zero_extend 1) x1) ((_ zero_extend 1) x0)) ((_ zero_extend 1) t0))))\n",
            "(define-fun t2 () (_ BitVec 64) ((_ zero_extend 63) ((_ extract 64 64) (bvadd (bvadd ((_ zero_extend 1) x1) ((_ zero_extend 1) x0)) ((_ zero_extend 1) t0)))))\n",
            "(define-fun t3 () (_ BitVec 64) ((_ extract 63 0) (bvsub (bvsub ((_ zero_extend 1) x0) ((_ zero_extend 1) x1)) ((_ zero_extend 1) t2))))\n",
            "(define-fun t4 () (_ BitVec 64) ((_ zero_extend 63) ((_ extract 64 64) (bvsub (bvsub ((_ zero_extend 1) x0) ((_ zero_extend 1) x1)) ((_ zero_extend 1) t2)))))\n",
            "(define-fun t5 () (_ BitVec 64) (ite (bvule x0 x1) t1 t3))\n",
            "(define-fun t6 () (_ BitVec 64) (bvadd t5 x0))\n",
            "(define-fun t7 () (_ BitVec 64) (bvsub t6 x1))\n",
            "(assert (or false (and active (bvult t6 t5)) (and active (bvult t6 x1)) ",
            "(and active (bvugt t7 (_ bv8 64))) (and active (distinct t7 x0)) ",
            "(and (not active) (distinct x0 (_ bv1 64)))))\n(check-sat)\n"
        ));
        Ok(response(&format!("sat\n(\n(define-fun x1 () (_ BitVec 64) #b{0:064b})\n(define-fun x0 () (_ BitVec 64) #b{0:064b})\n)\n", 0)))
    }).unwrap_err();
    assert_eq!(calls, 1);
    assert!(err.starts_with("COUNTEREXAMPLE:") && err.contains("postcondition"), "{err}");
}

#[test]
fn scout_synthesizes_before_search_and_never_searches_invalid_loops() {
    let src = "fn f(x:U64)->U64 requires x<=18446744073709551615 ensures result==x { let dead=x+1; return x; }";
    for (first, searches) in [(1, 2), (u64::MAX, 1)] {
        let mut f = front::parse(src).unwrap().remove(0);
        let mut calls = 0;
        let err = scout::prepare(&mut f, |_, _, query, _| {
            calls += 1;
            assert_eq!(query.contains("active"), calls == 2);
            assert_eq!(query.contains("(bvult t0 x0)"), calls == 2);
            Ok(model(if calls == 1 { first } else { u64::MAX }))
        }).unwrap_err();
        assert_eq!(calls, searches);
        assert_eq!(f.witness, [first]);
        assert!(err.starts_with("COUNTEREXAMPLE:") && err.contains("Add node 0"));
    }
    let mut invalid = front::parse(&COUNTDOWN.replace("x - 1", "x - 0")).unwrap().remove(1);
    let err = scout::prepare(&mut invalid, |_, _, _, _| panic!("unexpected query")).unwrap_err();
    assert!(err.starts_with("PROOF_GAP: loop"));
}

#[test]
fn bad_solver_evidence_is_rejected() {
    for (output, expected) in [
        (Ok(response("unsat\n")), "VACUOUS_PRECONDITION"),
        (Ok(response("unknown\n")), "SOLVER_UNKNOWN"),
        (Ok(response("sat\n(\n)\n")), "SOLVER_MODEL"),
        (
            Ok(response(
                "sat\n(\n(define-fun x0 () (_ BitVec 64) #b11)\n)\n",
            )),
            "SOLVER_MODEL",
        ),
        (Ok(model(12)), "SOLVER_MODEL"),
        (
            Ok(scout::Reply {
                status: Some(2),
                stdout: "sat".into(),
                stderr: "bad invocation".into(),
            }),
            "bad invocation",
        ),
        (Err("SOLVER_TIMEOUT: 200 ms".into()), "SOLVER_TIMEOUT"),
    ] {
        let mut f = front::parse(COUNTDOWN).unwrap().remove(0);
        let mut reply = Some(output);
        let error = scout::prepare(&mut f, |_, _, _, _| reply.take().unwrap()).unwrap_err();
        assert!(error.contains(expected), "{error}");
        assert!(f.witness.is_empty());
    }
}

#[test]
fn solver_cannot_close_gaps_and_counterexamples_must_replay() {
    let s = "fn f(x:U64)->U64 witness(x=1) requires x <= 18446744073709551615 ensures result == x { let y=x+1; return x; }";
    for (output, expected) in [
        (model(1), "SOLVER_MODEL"),
        (response("unsat\n"), "PROOF_GAP"),
        (model(u64::MAX), "COUNTEREXAMPLE"),
    ] {
        let mut f = front::parse(s).unwrap().remove(0);
        let mut reply = Some(output);
        let e = scout::prepare(&mut f, |_, _, stdin, _| {
            assert!(stdin.contains("(bvult t0 x0)"));
            reply
                .take()
                .ok_or_else(|| "unexpected second query".to_owned())
        })
        .unwrap_err();
        assert!(e.starts_with(expected), "{e}");
    }
}

#[test]
fn lexer_capacity_and_cursor() {
    for remaining in [0u64, 1, 255, 65535] {
        for span in [0u64, 1, 255, 65535] {
            let (_, [valid]) = column::omega_span([1, 2, 0, 0, 0, span, remaining]);
            assert_eq!(valid == 1, span <= remaining);
        }
    }
    let s = format!("{ADD}{}", " ".repeat(front::SOURCE_BYTES - ADD.len()));
    assert!(front::parse(&s).is_ok());
    assert_eq!(
        front::parse(&(s + " ")).unwrap_err(),
        "CAPACITY: source byte 65535"
    );
    let tokens = "+".repeat(front::TOKENS);
    assert!(
        front::parse(&tokens)
            .unwrap_err()
            .starts_with("PARSE_ERROR")
    );
    assert_eq!(
        front::parse(&(tokens + "+")).unwrap_err(),
        "CAPACITY: token 4096 at byte 4096"
    );
    let nested = "(".repeat(front::DEPTH);
    assert!(
        front::parse(&nested)
            .unwrap_err()
            .starts_with("PARSE_ERROR")
    );
    assert_eq!(
        front::parse(&(nested + "(")).unwrap_err(),
        "CAPACITY: nesting 64 at byte 64"
    );
}

#[test]
fn ssa_budget_counts_actual_register_lanes() {
    let f = |n| {
        format!(
            "fn add(x:Reg[64])->Reg[64] requires x<=x ensures result==x {{ return x{}; }}",
            "+x".repeat(n)
        )
    };
    assert_eq!(front::parse(&f(64)).unwrap()[0].nodes.len(), 4096);
    let full = f(64).replace("result==x", "result==x+x");
    let parsed = front::parse(&full).unwrap();
    assert_eq!(parsed[0].nodes.len(), 4096);
    assert_eq!(parsed[0].post[0].1, front::Atom::Temp(0));
    let identity = "fn keep(x:Nat[8])->Nat[8] requires x<=255 ensures result==x+0 {return x;}";
    let two = front::parse(&format!("{full}\n{identity}")).unwrap();
    assert!(two[1].nodes.is_empty());
    assert_eq!(two[1].post, [(front::Atom::Param(0), front::Atom::Param(0))]);
    let miss = identity.replace("x+0", "x+1");
    assert!(front::parse(&format!("{full}\n{miss}")).unwrap_err()
        .starts_with("CAPACITY: SSA node 4096 at token "));
    let err = front::parse(&f(65)).unwrap_err();
    assert!(
        err.starts_with("CAPACITY: SSA node 4096 at token "),
        "{err}"
    );
}

#[test]
fn proof_rows_stop_at_the_first_failing_guard_and_restart_on_the_next_row() {
    use front::{Atom::*, Function, Node::Binary, Op::Sub};
    let mut f = Function {
        name: "spend".into(),
        inputs: 3,
        witness: vec![5, 1, 0],
        requires: vec![(Param(0), Const(10))],
        guard: (0..3).map(|i| (Const(2), Param(i))).collect(),
        nodes: vec![Binary(Sub, Param(1), Const(2))],
        checks: [((Temp(0), Temp(0)), column::Origin::Width)].into(),
        ..Function::default()
    };
    let rows = [f.witness.clone(), vec![1, 0, 0], vec![5, 4, 1], vec![5, 4, 7]];
    // Without a fallback the guard cannot justify the subtraction.
    assert_eq!(single_replay("", &f, &rows, 256).unwrap_err(),
        "PROOF_GAP: OBL_SUB_EXACT node 0");
    f.fallback.push(Const(0));
    let (target, script) = single_replay("", &f, &rows, 256).unwrap();
    let instructions: Vec<_> = script.lines().map(str::trim)
        .filter(|s| s.starts_with("(arithmetic ")).collect();
    assert_eq!(instructions, [
        "(arithmetic 'replay256_witness 's 10 5 5)",
        "(arithmetic 'replay256_trace1 's 5 2 3)",
        "(arithmetic 'replay256_sound 's 1 2 {0 - 1})",
        "(arithmetic 'replay257_witness 's 10 1 9)",
        "(arithmetic 'replay257_sound 's 1 2 {0 - 1})",
        "(arithmetic 'replay258_witness 's 10 5 5)",
        "(arithmetic 'replay258_trace1 's 5 2 3)",
        "(arithmetic 'replay258_trace2 's 4 2 2)",
        "(arithmetic 'replay258_sound 's 1 2 {0 - 1})",
        "(arithmetic 'replay259_witness 's 10 5 5)",
        "(arithmetic 'replay259_trace1 's 5 2 3)",
        "(arithmetic 'replay259_trace2 's 4 2 2)",
        "(arithmetic 'replay259_trace3 's 7 2 5)",
        "(arithmetic 'replay259_trace4 's 4 2 2)",
        "(arithmetic 'replay259_sound 's 2 2 0)",
    ]);
    assert_eq!(target.lines().count(), instructions.len());
    let (witness, _) = proof::emit("", std::slice::from_ref(&f)).unwrap();
    assert_eq!(witness, target.lines().take(3)
        .map(|s| format!("{}\n", s.replace("replay256", "spend"))).collect::<String>());

    assert_eq!(single_replay("", &f, &[vec![11, 0, 0]], 260).unwrap_err(),
        "INVALID_INPUT: replay260 witness violates requires (11 > 10)");
    assert_eq!(single_replay("", &f, &[vec![11]], 260).unwrap_err(),
        "INVALID_INPUT: wrong arity for replay260");
    f.witness.clear();
    assert_eq!(single_replay("", &f, &[vec![11]], 260).unwrap_err(),
        "PROOF_GAP: missing complete witness");
}

#[test]
fn replay_restarts_word_conversions_after_each_guard_outcome() {
    let f = front::parse(CLIPPED).unwrap().remove(0);
    let rows = [vec![3, 1, 7, 0], vec![2, 0, 3, 0], vec![8, 0, 4, 0], vec![3, 1, 7, 0]];
    let (target, script) = single_replay("", &f, &rows, 255).unwrap();
    let mut declarations = String::new();
    for (i, row) in rows.iter().enumerate() {
        let (single, commands) = single_replay("", &f, std::slice::from_ref(row), 255 + i).unwrap();
        declarations.push_str(&single);
        let prefix = format!("(arithmetic 'replay{}_", 255 + i);
        let actual: Vec<_> = script.lines().map(str::trim).filter(|l| l.starts_with(&prefix)).collect();
        assert_eq!(actual, commands.lines().map(str::trim)
            .filter(|l| l.starts_with(&prefix)).collect::<Vec<_>>());
        let op = ["3 7 {0 - 4}", "2 3 {0 - 1}", "8 4 4", "3 7 {0 - 4}"][i];
        // One subtraction in the predicate, another in the body only on success.
        let needle = format!("'s {op})");
        let positions: Vec<_> = actual.iter().enumerate()
            .filter_map(|(j, l)| l.ends_with(&needle).then_some(j)).collect();
        assert_eq!(positions, if i == 1 { vec![4] } else { vec![4, 10] });
    }
    assert_eq!(target, declarations);
}

#[test]
fn replay_preserves_the_first_bad_row_after_valid_rows() {
    let f = front::parse(ADD).unwrap().remove(0);
    let mut rows = vec![vec![1, 2]; 256];
    rows[254] = vec![101, 2];
    rows[255] = vec![3];
    let err = |rows: &[Vec<u64>]| proof::replay("", &f, rows, 512, |_, _| panic!("partial batch"))
        .unwrap_err();
    assert_eq!(err(&rows), "INVALID_INPUT: replay766 witness violates requires (101 > 100)");
    rows[254] = vec![1, 2];
    assert_eq!(err(&rows), "INVALID_INPUT: wrong arity for replay767");
}

#[test]
fn proof_rows_bind_each_table_to_its_own_input_across_a_full_part() {
    use front::{Atom::*, Function, Node::Binary, Op::Sub};
    // Two complete guards, a subtraction and a local bound add four
    // records. Failure at guard two adds only two. Together they fill
    // exactly one part, so row three is collected before the cut.
    let count = proof::TRACE_CELLS / 2 - 3;
    let mut requires = vec![(Param(1), Const(100)); count];
    requires[0] = (Param(0), Const(20));
    let f = Function {
        name: "reserve".into(),
        inputs: 2,
        witness: vec![9, 6],
        requires,
        guard: vec![(Const(2), Param(0)), (Const(3), Param(1))],
        nodes: vec![Binary(Sub, Param(0), Const(2))],
        checks: [((Temp(0), Const(20)), column::Origin::Width)].into(),
        fallback: vec![Const(0)],
        ..Function::default()
    };
    let rows = [f.witness.clone(), vec![14, 2], vec![12, 3], vec![0, 0]];
    let tails: &[&[&str]] = &[
        &["9 2 7", "6 3 3", "9 2 7", "20 7 13"],
        &["14 2 12", "2 3 {0 - 1}"],
        &["12 2 10", "3 3 0", "12 2 10", "20 10 10"],
        &["0 2 {0 - 2}"],
    ];
    let mut parts = Vec::new();
    proof::replay("", &f, &rows, 87, |start, (target, script)| {
        assert_eq!(start, 87 + 2 * parts.len());
        let mut lines = script.lines().filter_map(|s| s.trim().strip_prefix("(arithmetic '"));
        for id in start..start + 2 {
            let i = id - 87;
            let (x, y) = (rows[i][0], rows[i][1]);
            let tail = tails[i];
            assert_eq!(lines.next().unwrap(), format!("replay{id}_witness 's 20 {x} {})", 20 - x));
            for j in 1..count {
                assert_eq!(lines.next().unwrap(), format!("replay{id}_trace{j} 's 100 {y} {})", 100 - y));
            }
            for (j, op) in tail.iter().enumerate() {
                let suffix = if j + 1 == tail.len() { "sound".into() } else { format!("trace{}", count + j) };
                assert_eq!(lines.next().unwrap(), format!("replay{id}_{suffix} 's {op})"));
            }
        }
        assert!(lines.next().is_none());
        parts.push(target);
        Ok(())
    }).unwrap();
    assert_eq!(parts.iter().map(|s| s.lines().count()).collect::<Vec<_>>(),
               [proof::TRACE_CELLS, proof::TRACE_CELLS - 1]);
    let (target, _) = proof::emit("", &[f]).unwrap();
    assert_eq!(target.lines().count(), count + 4);
    assert!(parts[0].starts_with(&target.replace("reserve_", "replay87_")));
}

#[test]
fn proof_rows_include_the_last_loop_guard_and_only_supplement_active_identities() {
    use front::{Atom::*, Function};
    let fs = front::parse(COUNTDOWN).unwrap();
    let (_, script) = single_replay("", &fs[1], &[vec![0], vec![2]], 8).unwrap();
    let instructions: Vec<_> = script.lines().map(str::trim)
        .filter(|s| s.starts_with("(arithmetic ")).collect();
    assert_eq!(instructions, [
        "(arithmetic 'replay8_witness 's 64 0 64)",
        "(arithmetic 'replay8_sound 's 0 1 {0 - 1})",
        "(arithmetic 'replay9_witness 's 64 2 62)",
        "(arithmetic 'replay9_trace1 's 2 1 1)",
        "(arithmetic 'replay9_trace2 's 2 1 1)",
        "(arithmetic 'replay9_trace3 's 1 1 0)",
        "(arithmetic 'replay9_trace4 's 1 1 0)",
        "(arithmetic 'replay9_sound 's 0 1 {0 - 1})",
    ]);
    let mut f = Function {
        inputs: 1, witness: vec![2], guard: vec![(Const(1), Param(0))],
        post: vec![(Param(0), Param(0))], ..Function::default()
    };
    let (_, script) = single_replay("", &f, &[vec![2]], 0).unwrap();
    assert!(script.contains("(arithmetic 'replay0_sound 's 2 2 0)"));
    let missing = "PROOF_GAP: missing arithmetic witness trace";
    assert_eq!(single_replay("", &f, &[vec![0]], 0).unwrap_err(), missing);
    f.post.clear();
    assert_eq!(single_replay("", &f, &[vec![2]], 0).unwrap_err(), missing);
}

#[test]
fn rewrite_emits_both_premises_before_selecting_and_rejects_a_bad_second_input() {
    let mut fs = front::parse(include_str!("../bootstrap/rewrite.omega")).unwrap();
    let (target,script) = proof::emit("", &fs).unwrap();
    let pairs: Vec<_> = script.lines().map(str::trim)
        .filter(|s| s.starts_with("(arithmetic ")).collect();
    assert_eq!(&pairs[..3], [
        "(arithmetic 'xor_site_witness 's 3 3 0)",
        "(arithmetic 'xor_site_trace1 's 6 6 0)",
        "(arithmetic 'xor_site_trace2 's 5 6 {0 - 1})",
    ]);
    assert_eq!(target.lines().nth(1).unwrap(),
        "theorem xor_site_trace1: $ claim ( b0 ( b0 ( b0 n0 ) ) ) $ > $ claim ( s000 ( s110 ( s110 n0 dead ) dead ) dead ) $;");
    assert!(pairs.contains(&"(arithmetic 'private_pair_trace1 's 65536 7 65529)"));
    assert_eq!(pairs.len(),target.lines().count());
    fs[0].witness[1] = 7;
    assert_eq!(proof::emit("", &fs).unwrap_err(),
        "INVALID_INPUT: xor_site witness violates requires (7 > 6)");
}

#[test]
fn local_checks_use_the_last_pair_and_stop_before_a_missing_operand() {
    use column::{Atom::*, BoundError::*, Bounds, Cell, Op, Origin, record_bounds};
    let checks = [((Temp(0),Const(7)),Origin::Width),((Param(0),Temp(1)),Origin::Call),
                  ((Temp(2),Const(255)),Origin::Width)];
    let mut cells = Vec::new();
    let head = Cell { op: Op::Sub, x:7, y:5 };
    let last = Cell { op: Op::Sub, x:9, y:9 };
    for (n,x,expected,rows) in [
        (0,10,Ok(true),vec![]), (2,9,Ok(true),vec![head,last]),
        (2,10,Err(Local),vec![head]), (3,10,Err(Local),vec![head]),
        (3,9,Err(Operand),vec![head,last]),
    ] {
        cells.clear();
        assert_eq!(record_bounds(6,Bounds::Local(&checks[..n]),&[x],&[5,9],&mut cells),expected);
        assert_eq!(cells,rows);
    }
}

#[test]
fn bound_records_append_the_exact_prefix_for_each_phase() {
    use column::{Atom::*, BoundError::*, Cell, Op, record_bounds};
    let seed = Cell { op: Op::Add, x: 13, y: 29 };
    let bounds = [(Param(1), Temp(0)), (Temp(2), Param(0)), (Param(2), Temp(1))];
    for phase in [2, 4, 6, 7] {
        for mut code in 0..729 {
            let [a,b,c,d,e,f] = std::array::from_fn(|_| {
                let v = [0, 1, u64::MAX][code % 3];
                code /= 3;
                v
            });
            let mut got = vec![seed];
            let actual = record_bounds(phase, column::Bounds::Plain(&bounds), &[d,a,e], &[b,f,c], &mut got);
            let mut want = vec![seed];
            let mut outcome = Ok(true);
            for (l,r) in [(a,b), (c,d), (e,f)] {
                if phase == 7 {
                    want.push(Cell { op: Op::Sub, x: l, y: r });
                    continue;
                }
                if l <= r || phase == 4 {
                    want.push(Cell { op: Op::Sub, x: r, y: l });
                }
                if l > r {
                    outcome = match phase {
                        2 => Err(Premise(l,r)),
                        4 => Ok(false),
                        _ => Err(Local),
                    };
                    break;
                }
            }
            assert_eq!((actual, got), (outcome, want));
        }
    }
}

#[test]
fn bound_records_never_read_past_a_failure() {
    use column::{Atom::*, BoundError::*, Cell, Op, record_bounds};
    let pass = (Const(1), Const(2));
    let fail = (Const(8), Const(3));
    let prefix = Cell { op: Op::Sub, x: 2, y: 1 };
    let deficit = Cell { op: Op::Sub, x: 3, y: 8 };
    for missing in [(Param(0), Const(0)), (Const(0), Temp(0))] {
        for phase in [2, 4, 6, 7] {
            let mut cells = vec![];
            assert_eq!(record_bounds(phase, column::Bounds::Plain(&[]), &[], &[], &mut cells), Ok(true));
            assert!(cells.is_empty());
            assert_eq!(record_bounds(phase, column::Bounds::Plain(&[missing, fail]), &[], &[], &mut cells), Err(Operand));
            assert!(cells.is_empty());
            let got = record_bounds(phase, column::Bounds::Plain(&[pass, fail, missing]), &[], &[], &mut cells);
            match phase {
                2 => assert_eq!((got, cells), (Err(Premise(8,3)), vec![prefix])),
                4 => assert_eq!((got, cells), (Ok(false), vec![prefix, deficit])),
                6 => assert_eq!((got, cells), (Err(Local), vec![prefix])),
                _ => assert_eq!((got, cells), (Err(Operand), vec![
                    Cell { op: Op::Sub, x: 1, y: 2 }, Cell { op: Op::Sub, x: 8, y: 3 },
                ])),
            }
        }
    }
}

#[test]
fn proof_rows_preserve_global_slots_and_reserve_the_closing_bytes() {
    use front::{Atom::Const, Function};
    use proof::{OUTPUT_BYTES, TRACE_CELLS};
    for (kind, limit, error) in [(1, OUTPUT_BYTES, 3), (2, OUTPUT_BYTES - 3, 4)] {
        assert_eq!(column::byte_space(kind, limit - 2, 2), 1);
        assert_eq!(column::byte_space(kind, limit - 1, 2), error);
        for used in [0, 1, limit - 1, limit, limit + 1, usize::MAX] {
            for pending in [0, 1, limit - 1, limit, limit + 1, usize::MAX] {
                let expected = if used as u128 + pending as u128 <= limit as u128 {
                    1
                } else {
                    error
                };
                assert_eq!(column::byte_space(kind, used, pending), expected);
            }
        }
    }
    let limit = TRACE_CELLS;
    for replay in [false, true] {
        assert_eq!(column::row_space(replay, limit, 1), (0, limit, 0));
        assert_eq!(column::row_space(replay, limit - 2, 2), (1, limit, 2));
        let full = if replay { 5 } else { 2 };
        assert_eq!(column::row_space(replay, limit - 1, 2), (full, limit - 1, 1));
        assert_eq!(column::row_space(replay, 1, limit), (full, 1, limit - 1));
        for count in [limit + 1, usize::MAX] {
            assert_eq!(column::row_space(replay, 1, count), (2, 1, limit - 1));
        }
    }
    assert_eq!(column::record_bounds(6, column::Bounds::Local(&[((Const(3), Const(2)), column::Origin::Width)]), &[], &[], &mut vec![]),
        Err(column::BoundError::Local));
    let mut f = Function {
        requires: vec![(Const(0), Const(0)); TRACE_CELLS / 2 + 1],
        ..Function::default()
    };
    let mut starts = vec![];
    proof::replay("", &f, &[vec![], vec![]], 255, |first, (target, _)| {
        assert_eq!(target.lines().count(), TRACE_CELLS / 2 + 1);
        assert!(target.ends_with('\n'));
        assert!(target.contains(&format!("replay{first}_sound")));
        starts.push(first);
        Ok(())
    }).unwrap();
    assert_eq!(starts, [255, 256]);
    f.requires.truncate(2);
    let (_, script) = single_replay("", &f, &[vec![]], 1).unwrap();
    let mut genesis = " ".repeat(OUTPUT_BYTES - script.len());
    let (_, full) = single_replay(&genesis, &f, &[vec![]], 1).unwrap();
    assert_eq!(full.len(), OUTPUT_BYTES);
    assert!(full.ends_with("};\n"));
    genesis.push(' ');
    assert_eq!(single_replay(&genesis, &f, &[vec![]], 1).unwrap_err(),
        "CAPACITY: proof.mm1 byte 8388608 at replay1_sound");
    let full = " ".repeat(OUTPUT_BYTES);
    assert_eq!(single_replay(&full, &f, &[vec![]], 1).unwrap_err(),
        "CAPACITY: target.mm0 byte 8388608 at replay1_witness");
}

#[test]
fn replay_cuts_before_a_whole_row_and_stops_on_the_first_failed_part() {
    use front::{Atom::Const, Function};
    use proof::TRACE_CELLS;
    let mut f = Function {
        requires: vec![(Const(0), Const(0)); TRACE_CELLS / 2],
        ..Function::default()
    };
    let rows = vec![vec![]; 5];
    let mut parts = vec![];
    proof::replay("", &f, &rows, 512, |start, (target, script)| {
        let mut ids = vec![];
        for i in 512..517 {
            let label = format!("replay{i}_sound");
            if target.contains(&label) {
                assert_eq!(script.matches(&label).count(), 1);
                ids.push(i);
            }
        }
        assert_eq!(target.lines().count(), ids.len() * TRACE_CELLS / 2);
        parts.push((start, ids));
        Ok(())
    }).unwrap();
    assert_eq!(parts, [(512, vec![512,513]), (514, vec![514,515]), (516, vec![516])]);
    let mut seen = vec![];
    let error = proof::replay("", &f, &rows, 512, |start, _| {
        seen.push(start);
        if start == 514 { Err("rejected part".into()) } else { Ok(()) }
    }).unwrap_err();
    assert_eq!(error, "rejected part");
    assert_eq!(seen, [512,514]);
    f.requires.resize(TRACE_CELLS + 1, (Const(0), Const(0)));
    assert_eq!(proof::replay("", &f, &rows, 512, |_, _| panic!("oversized row"))
        .unwrap_err(), "CAPACITY: trace replay512 cell 4072 (global 4072)");
}

#[test]
fn a_pending_row_keeps_its_absolute_number_and_stops_at_a_failed_consumer() {
    let f = front::parse("fn clear(x:U64)->U64 witness(x=5) requires x<=1024 ensures result==0 {
        while x>=1 invariant x<=1024 decreases x { x=x-1; } return x;
    }").unwrap().remove(0);
    let mut rows = vec![vec![1024], vec![1010], vec![0], vec![1024], vec![1011]];
    let start = usize::MAX - rows.len();
    let mut seen = vec![];
    proof::replay("prefix@", &f, &rows, start, |first, (target, script)| {
        assert!(target.starts_with(&format!("prefix@theorem replay{first}_witness:")));
        assert!(script.starts_with("prefix@\n"));
        assert!(script.ends_with("};\n"));
        let mut lines = script.lines().filter(|l| l.starts_with("  (arithmetic "));
        let count = match first - start { 0 | 2 => 2, 4 => 1, _ => panic!("wrong part") };
        for i in first..first + count {
            let x = rows[i - start][0];
            assert_eq!(lines.next().unwrap(), format!(
                "  (arithmetic 'replay{i}_witness 's 1024 {x} {})", 1024 - x));
            assert_eq!(lines.nth(2 * x as usize).unwrap(),
                format!("  (arithmetic 'replay{i}_sound 's 0 1 {{0 - 1}})"));
        }
        assert!(lines.next().is_none());
        seen.push((first - start, target.lines().count()));
        Ok(())
    }).unwrap();
    assert_eq!(seen, [(0, 4072), (2, 2052), (4, 2024)]);
    // The third row is ready when the first part is returned. Never
    // evaluate the invalid fourth row if the consumer rejects that part.
    rows[3].clear();
    let e = proof::replay("", &f, &rows, start, |first, _| {
        assert_eq!(first, start);
        Err("consumer failed".into())
    }).unwrap_err();
    assert_eq!(e, "consumer failed");
    let mut delivered = Vec::new();
    let e = proof::replay("", &f, &rows, start, |first, _| {
        delivered.push(first);
        Ok(())
    }).unwrap_err();
    assert_eq!(delivered, [start]);
    assert_eq!(e, format!("INVALID_INPUT: wrong arity for replay{}", start + 3));
}

#[test]
fn proof_files_keep_long_literal_resources_separate_on_every_open() {
    let t = column::proof_templates();
    let genesis = b"@\0s\n".repeat(73);
    let tactic = "算术@\n".as_bytes().repeat(41);
    let empty: &[u8] = &[];
    for (g, a) in [(genesis.as_slice(), tactic.as_slice()),
                   (empty, &tactic), (&genesis, empty), (empty, empty)] {
        let block = column::proof_block(&t, g, a).unwrap();
        assert_eq!(block.used, 0);
        assert_eq!(block.target, g);
        assert_eq!(block.script, [g, b"\n", a, b"\ndo {\n"].concat());
        let (target, script) = block.finish(&t).unwrap();
        assert_eq!(target, g);
        assert_eq!(script, [g, b"\n", a, b"\ndo {\n};\n"].concat());
    }
}

#[test]
fn proof_file_boundaries_check_both_fields_and_reject_extra_placeholders() {
    use column::{PairError, proof_block, proof_templates};
    let mut t = proof_templates();
    let bad = b'@' as u64;
    t[7][1] = bad;
    assert!(matches!(proof_block(&t,b"first",b"second"), Err(PairError::Layout(..))));
    let mut t = proof_templates();
    t[8][0] = bad;
    let block = proof_block(&t,b"first@",b"@second").unwrap();
    assert_eq!(block.target, b"first@");
    assert_eq!(block.script, b"first@\n@second\ndo {\n");
    assert!(matches!(block.finish(&t), Err(PairError::Layout(..))));
}

#[test]
fn witness_limit_keeps_the_first_pair_and_reports_the_local_slot() {
    use column::{BlockError, Cell, Op};
    let t = column::proof_templates();
    let mut block = column::proof_block(&t, b"g@", b"t@").unwrap();
    let cell = Cell { op: Op::Add, x: 2, y: 1 };
    block.witness(&t, b"first", &[cell, cell]).unwrap();
    let prior = (block.target.clone(), block.script.clone());
    assert!(matches!(block.witness(&t, b"short", &[cell]), Err(BlockError::Missing)));
    assert!(matches!(block.witness(&t, b"long", &vec![cell; 4071]), Err(BlockError::Capacity(4070))));
    assert_eq!(block.used, 2);
    assert_eq!((&block.target, &block.script), (&prior.0, &prior.1));
    let (target, script) = block.finish(&t).unwrap();
    assert_eq!(target, prior.0);
    assert!(script.starts_with(b"g@\nt@\ndo {\n"));
    assert!(script.ends_with(b"  (arithmetic 'first_sound 'a 2 1 3)\n};\n"));
}

#[test]
fn proof_rows_trace_limits_are_reported_before_publication() {
    use front::{Atom, Function};
    let mut f = Function {
        name: "edge".to_string(),
        requires: vec![(Atom::Const(0), Atom::Const(1)); proof::TRACE_CELLS],
        ..Function::default()
    };
    let (target, script) = proof::emit("", std::slice::from_ref(&f)).unwrap();
    let mut declarations = target.lines();
    let mut calls = script.lines().filter_map(|line| line.trim_start().strip_prefix("(arithmetic '"));
    for i in 0..proof::TRACE_CELLS {
        let name = match i {
            0 => "edge_witness".to_string(),
            4071 => "edge_sound".to_string(),
            _ => format!("edge_trace{i}"),
        };
        assert!(declarations.next().unwrap().starts_with(&format!("theorem {name}:")));
        assert!(calls.next().unwrap().starts_with(&format!("{name} 's ")));
    }
    assert_eq!(declarations.next(), None);
    assert_eq!(calls.next(), None);
    f.requires.push((Atom::Const(0), Atom::Const(1)));
    assert_eq!(
        proof::emit("", std::slice::from_ref(&f)).unwrap_err(),
        "CAPACITY: trace edge cell 4072 (global 4072)"
    );
    f.requires.truncate(2);
    f.name = "z".repeat(proof::OUTPUT_BYTES / 2);
    let err = proof::emit("", &[f]).unwrap_err();
    assert!(err.starts_with("CAPACITY: target.mm0 byte 8388608"));
    assert!(limits::fits(0, usize::MAX, usize::MAX));
    assert!(!limits::fits(1, usize::MAX, usize::MAX));
}

const CLASS: &str = "fn digit(c:U64)->U64 witness(c=48) requires c <= 255
    ensures result == select(c <= 47, 0, select(c <= 57, 1, 0))
    { let end = select(c <= 57, 1, 0); return select(c <= 47, 0, end); }";

#[test]
fn selects_are_scalar_and_trace_both_guard_and_value() {
    let mut f = front::parse(CLASS).unwrap();
    assert_eq!(f[0].nodes.len(), 2);
    for c in 0..=255u64 {
        let (_, out) = native::interpret(&f[0], &[c]).unwrap();
        assert_eq!(out, [u64::from((48..=57).contains(&c))]);
    }
    let (_, proof) = proof::emit("", &f).unwrap();
    assert!(proof.contains("(arithmetic 'digit_trace1 's 57 48 9)"));
    assert!(proof.contains("(arithmetic 'digit_trace3 's 47 48 {0 - 1})"));
    assert!(proof.contains("(arithmetic 'digit_sound 'a 1 0 1)"));
    f[0].witness = vec![47];
    assert!(
        proof::emit("", &f)
            .unwrap()
            .1
            .contains("(arithmetic 'digit_sound 'a 0 0 0)")
    );
    assert!(
        front::parse(
            &CLASS
                .replace("c:U64", "c:Reg[1]")
                .replace("c=48", "c=[48]")
                .replace("requires c", "requires c[0]")
        )
        .is_err()
    );
    assert!(front::parse(&CLASS.replace("c <= 47, 0, end", "c <= 47, 1, end")).is_err());
}

#[test]
fn selected_and_unselected_values_must_fit() {
    let src = "fn f(x:U64)->U64 witness(x=1) requires x <= 18446744073709551615
        ensures result == x {let y=select(x <= 1, x, x+1); return x;}";
    let f = front::parse(src).unwrap();
    assert!(
        proof::validate(&f[0])
            .unwrap_err()
            .contains("OBL_HORIZON_U64")
    );
    let src = src.replace("x+1);", "0)+1;");
    let mut f = front::parse(&src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    scout::prepare(&mut f, |_, _, _, _| panic!("bounded selection needs no model")).unwrap();
    assert_eq!(native::interpret(&f, &[u64::MAX]).unwrap(), (true, vec![u64::MAX]));
    let mut f = front::parse(&src.replace("1, x, 0", "1, 0, x"))
        .unwrap()
        .remove(0);
    let err = scout::prepare(&mut f, |_, _, text, _| {
        assert!(text.contains("(ite (bvule x0 (_ bv1 64)) (_ bv0 64) x0)"));
        Ok(model(0))
    }).unwrap_err();
    assert!(err.starts_with("SOLVER_MODEL"), "{err}");
    let err = scout::prepare(&mut f, |_, _, _, _| Ok(model(u64::MAX))).unwrap_err();
    assert!(err.starts_with("COUNTEREXAMPLE"), "{err}");
    let never = src.replace("x <= 1, x, 0)+1", "x <= 18446744073709551615, x, x+1)");
    let f = front::parse(&never).unwrap().remove(0);
    assert!(proof::validate(&f).unwrap_err().contains("OBL_HORIZON_U64"));
    assert!(native::interpret(&f, &[u64::MAX]).is_err());
}

#[test]
fn select_limits_keep_atom_identity_and_handle_zero_and_maximum() {
    use column::{Interval, select_interval, term};
    use front::Atom::{Const, Param, Temp};
    let literal = |n| term(Const(n), Interval { lo: n, hi: n }, None);
    let x = term(Param(0), Interval { lo: 0, hi: u64::MAX }, None);
    let (zero, seven, max) = (literal(0), literal(7), literal(u64::MAX));
    assert_eq!(select_interval([x, zero, x, zero]), zero.range);
    assert_eq!(select_interval([zero, x, zero, x]), zero.range);
    assert_eq!(select_interval([x, max, x, zero]), x.range);
    assert_eq!(select_interval([max, x, zero, x]).hi, u64::MAX - 1);
    assert_eq!(select_interval([x, max, max, x]), max.range);
    assert_eq!(select_interval([x, zero, max, x]).lo, 1);
    assert_eq!(select_interval([seven, x, x, seven]).lo, 7);
    assert_eq!(select_interval([x, seven, max, x]).lo, 8);
    for atom in [Temp(0), Param(1), Const(9)] {
        let other = term(atom, Interval { lo: 0, hi: 9 }, None);
        assert_eq!(select_interval([x, seven, other, zero]).hi, 9);
        assert_eq!(select_interval([seven, x, zero, other]).hi, 9);
        assert_eq!(select_interval([x, seven, max, other]).lo, 0);
        assert_eq!(select_interval([seven, x, other, max]).lo, 0);
    }
    for arm in ["0<=x,0,x", "x<=0,x,0", "18446744073709551615<=x,0,x"] {
        let src = format!("fn f(x:U64)->U64 witness(x=0) requires 0<=x
            ensures result==x {{let t=select({arm})+1; return x;}}");
        let f = front::parse(&src).unwrap().remove(0);
        proof::validate(&f).unwrap();
        for value in [0, 1, u64::MAX-1, u64::MAX] {
            assert_eq!(native::interpret(&f, &[value]).unwrap(), (true, vec![value]));
            assert_eq!(circuit_flags(&f, &[value]), (true, true, false));
        }
    }
}

#[test]
fn selected_call_uses_the_comparators_upper_endpoint() {
    let src = "fn small(t:U64)->U64 witness(t=0) requires t<=7 ensures result==t {return t;}
        fn check(x:U64,y:U64)->U64 witness(x=3,y=5) requires x<=9 && y<=9
        ensures result==small(select(x<=y,x,0)) {return small(select(x<=y,x,0));}";
    // Using y's lower endpoint (zero) here would silently admit x=8.
    let bad = front::parse(src).unwrap().remove(1);
    assert!(proof::validate(&bad).unwrap_err().contains("call precondition"));
    for input in [[8,8],[8,9]] {
        assert!(native::interpret(&bad, &input).unwrap_err().contains("call precondition"));
        assert_eq!(circuit_flags(&bad, &input), (true, true, true));
    }
    let good = front::parse(&src.replace("y<=9","y<=7")).unwrap().remove(1);
    proof::validate(&good).unwrap();
    let circuit = finite::encode(&good).unwrap();
    omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
    for x in 0..=9 {
        for y in 0..=7 {
            let expected = (true, vec![if x<=y { x } else { 0 }]);
            assert_eq!(native::interpret(&good, &[x,y]).unwrap(), expected);
            assert_eq!(circuit.observe(&[x,y]).unwrap(), expected);
        }
    }
}

#[test]
fn select_limits_cover_both_orders_and_keep_real_call_checks() {
    let src = "fn small(x:U64)->U64 witness(x=1) requires x<=7 ensures result==x {return x;}
        fn limited(y:U64)->U64 witness(y=0) requires y<=9
        ensures result==small(select(y<=7,y,7))
        {return small(select(y<=7,y,7));}";
    for choice in ["y<=7,y,7", "8<=y,7,y"] {
        let f = front::parse(&src.replace("y<=7,y,7", choice)).unwrap().remove(1);
        assert_eq!(check_reason(&f, (front::Atom::Temp(0), front::Atom::Const(7))),
            Some("call precondition"));
        proof::validate(&f).unwrap();
        let b = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
        for y in 0..=9 {
            let expected = (true, vec![y.min(7)]);
            assert_eq!(native::interpret(&f, &[y]).unwrap(), expected);
            assert_eq!(b.observe(&[y]).unwrap(), expected);
        }
        assert!(b.observe(&[10]).is_err());
    }
    for choice in ["y<=7,y,8", "y<=8,y,7", "7<=y,y,7", "y<=7,7,y", "9<=y,7,y"] {
        let f = front::parse(&src.replace("y<=7,y,7", choice)).unwrap().remove(1);
        assert!(proof::validate(&f).unwrap_err().contains("call precondition"), "{choice}");
        assert!(native::interpret(&f, &[8]).unwrap_err().contains("call precondition"));
        assert_eq!(circuit_flags(&f, &[8]), (true, true, true));
    }
}

#[test]
fn translated_endpoints_apply_strict_steps_before_saturation() {
    use column::generated_interval::omega_shift;
    let m = u64::MAX;
    let edges = [0, 1, 2, 1 << 63, m - 2, m - 1, m];
    for bound in edges {
        for from in edges {
            for to in edges {
                let shifted = bound as i128 - from as i128 + to as i128;
                for (step, delta) in [(0, 0), (1, -1), (2, 1)] {
                    let expected = (shifted + delta).clamp(0, m as i128) as u64;
                    let (_, [got]) = omega_shift([bound, 1, from, 0, to, 0, step]);
                    assert_eq!(got, expected, "{bound} - {from} + {to} + ({delta})");
                }
            }
        }
    }
}

#[test]
fn direct_offset_selection_matches_all_small_integer_ranges() {
    use column::{Atom::*, Compiled, Interval, Node, Op, Origin::Width, ValidationError::Check};
    let sum = Node::Binary(Op::Add, Param(0), Const(1));
    let atoms = [Param(0),Param(1),Param(2),Const(0),Const(1),Const(2),Temp(0)];
    for i in 0..7usize.pow(4) {
        let [a, b, y, n] = [i%7, i/7%7, i/49%7, i/343];
        let mut expected = Interval { lo: u64::MAX, hi: 0 };
        for x in 0..=3 {
            for v in 2..=4 {
                for z in 0..=2 {
                    let values = [x, v, z, 0, 1, 2, x+1];
                    let value = values[if values[a] <= values[b] { y } else { n }];
                    expected.lo = expected.lo.min(value);
                    expected.hi = expected.hi.max(value);
                }
            }
        }
        let choice = Node::Select { left: atoms[a], right: atoms[b], yes: atoms[y], no: atoms[n] };
        let check = |lo,hi| {
            let mut ranges = [Interval { lo: 0, hi: 3 }, Interval { lo: 2, hi: 4 }, Interval { lo: 0, hi: 2 }];
            let checks = [((Const(lo),Temp(1)),Width),((Temp(1),Const(hi)),Width)];
            Compiled { nodes: vec![sum,choice],checks: checks.to_vec(),..front::Function::default() }
                .validation_run(&mut ranges)
        };
        // The real SSA pass must prove both extrema and reject either
        // tighter bound, even if the same operand appears multiple times.
        assert_eq!(check(expected.lo,expected.hi),Ok(()),"{choice:?}");
        assert_eq!(check(expected.lo+1,expected.hi),Err(Check(0)),"{choice:?}");
        if expected.hi > 0 {
            assert_eq!(check(expected.lo,expected.hi-1),Err(Check(1)),"{choice:?}");
        }
    }
}

#[test]
fn selection_offsets_use_the_correct_arm_on_each_side_of_equality() {
    use column::{Atom::*,Node::*,Op::Add,Origin::Width,ValidationError::Check};
    let (x,k) = (Param(0),Const(7));
    // a=x+2 crosses 7 at x=5. The second offset changes the endpoint
    // by one, even when the comparison and branch have the same base.
    for (left,right,yes,no,lo,hi) in [
        (Temp(0),k,Temp(1),Const(5),3,8),
        (k,Temp(0),Const(5),Temp(1),3,7),
        (k,Temp(0),Temp(1),Const(9),8,15),
        (Temp(0),k,Const(9),Temp(1),9,15),
    ] {
        let mut f = front::Function {
            inputs: 1, witness: vec![5], requires: vec![(x,Const(12))],
            nodes: vec![Binary(Add,x,Const(2)),Binary(Add,Const(3),x),Select {left,right,yes,no}],
            ..Default::default()
        };
        f.checks = vec![((Const(lo),Temp(2)),Width),((Temp(2),Const(hi)),Width)];
        assert_eq!(f.validate(),Ok(()));
        f.checks[1] = ((Temp(2),Const(hi-1)),Width);
        assert_eq!(f.validate(),Err(Check(1)));
        f.checks[0] = ((Const(lo+1),Temp(2)),Width);
        assert_eq!(f.validate(),Err(Check(0)));
    }
}

#[test]
fn pull_site_must_clamp_before_decrementing_even_when_empty() {
    let src = include_str!("../bootstrap/rewrite.omega");
    let site = |s: &str| front::parse(s).unwrap().into_iter().find(|f|f.name == "pull_site").unwrap();
    let f = site(src);
    // A changed contract and body can agree on the wrong decrement.
    assert!(matches!(f.nodes[4], column::Node::Binary(column::Op::Sub, _, column::Atom::Const(1))));
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for (remaining,previous,bound) in [(0,0,0),(1,0,3),(2,1,3),(65535,65534,3)] {
        let inputs = [6,remaining,6,3];
        let expected = (true,vec![1,previous,bound]);
        assert_eq!(native::interpret(&f,&inputs).unwrap(),expected);
        assert_eq!(b.observe(&inputs).unwrap(),expected);
    }
    for wrong in ["remaining<=1,remaining,1","1<=remaining,1,remaining"] {
        let changed = site(&src.replace("remaining<=1,1,remaining",wrong));
        assert_eq!(proof::validate(&changed).unwrap_err(),"PROOF_GAP: OBL_SUB_EXACT node 4");
        assert_eq!(circuit_flags(&changed,&[6,0,6,3]),(true,true,true));
    }
}

#[test]
fn offset_selection_requires_checked_exact_addition() {
    use column::{Atom::*, Interval, Node, Op, select_interval, term};
    let src = "fn compare(x:U64)->U64 witness(x=0) requires x<=3
        ensures result==select(x<=x+1,1,0)-1 {return select(x<=x+1,1,0)-1;}";
    for arms in ["x<=x+1,1,0", "x+1<=x,0,1", "1+x<=x,0,1", "x+0<=x,1,0"] {
        let f = front::parse(&src.replace("x<=x+1,1,0", arms)).unwrap().remove(0);
        proof::validate(&f).unwrap();
        let b = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
        for x in 0..=3 {
            assert_eq!(native::interpret(&f, &[x]).unwrap(), (true, vec![0]));
            assert_eq!(b.observe(&[x]).unwrap(), (true, vec![0]));
        }
    }
    let f = front::parse(&src.replace("x<=3", "0<=x")).unwrap().remove(0);
    assert!(proof::validate(&f).unwrap_err().contains("OBL_HORIZON_U64"));
    assert_eq!(circuit_flags(&f, &[u64::MAX]), (true, true, true));
    let full = Interval { lo: 0, hi: u64::MAX };
    let x = term(Param(0), full, None);
    let wrapped = term(Temp(0), full, Some(Node::Limb {
        op: Op::Add, x: Param(0), y: Const(1), carry: Const(0), high: false,
    }));
    let literal = |k| term(Const(k), Interval { lo: k, hi: k }, None);
    assert_eq!(select_interval([x, wrapped, literal(1), literal(0)]), Interval { lo: 0, hi: 1 });
    let high = Interval { lo: u64::MAX-1, hi: u64::MAX };
    let t = term(Temp(0), high, Some(Node::Binary(Op::Add, Const(u64::MAX-1), Param(0))));
    let y = term(Param(1), high, None);
    assert_eq!(select_interval([t, y, t, y]), high);
}

#[test]
fn lrat_siblings_restore_comparisons_separately_from_assumptions() {
    use column::LratReturn::*;
    let prefix = [6,-8];
    let mut search = column::lrat_start(&prefix);
    search.comparisons.extend_from_slice(&[7,9,11]);
    search.lrat_fork(80,[11,-11]);
    search.comparisons.extend_from_slice(&[15,20]);
    search.lrat_fork(90,[20,-20]);
    search.comparisons.push(30);
    assert_eq!(search.lrat_return(41),Sibling(90));
    assert_eq!(search.assumed,[6,-8,11,-20]);
    assert_eq!(search.comparisons,[7,9,11,15,20]);
    assert_eq!(search.lrat_return(41),Invalid);
    assert_eq!(search.lrat_return(43),Parent([41,43]));
    assert_eq!(search.assumed,[6,-8,11]);
    assert_eq!(search.lrat_return(44),Sibling(80));
    assert_eq!(search.comparisons,[7,9,11]);
    assert_eq!(search.assumed,[6,-8,-11]);
    assert_eq!(search.lrat_return(45),Parent([44,45]));
    assert_eq!(search.lrat_return(46),Root(46));
    assert_eq!(search.assumed,prefix);
}

#[test]
fn lrat_last_available_assumption_preserves_the_entire_prefix() {
    use column::LratReturn::*;
    let prefix: Vec<_> = (1..=127).collect();
    let mut search = column::lrat_start(&prefix);
    let (action,signs) = column::rup_split(false,true,false,false,false,prefix.len(),65535);
    assert_eq!(action,4);
    search.lrat_fork(1,signs);
    assert_eq!(search.assumed[127],65535);
    assert_eq!(column::rup_split(false,true,false,false,false,search.assumed.len(),200).0,5);
    assert_eq!(search.lrat_return(7),Sibling(1));
    assert_eq!(search.assumed[127],-65535);
    assert_eq!(search.lrat_return(8),Parent([7,8]));
    assert_eq!(search.assumed,prefix);
}

#[test]
fn lrat_search_preserves_known_tests_and_rejects_bad_sources_or_writes() {
    use column::{Atom::*, LratError::*, LratSource::*, lrat_search};
    #[derive(Default)]
    struct Host {
        cycle: bool,
        repeat: bool,
        fail: bool,
        propagations: std::cell::RefCell<Vec<Vec<i32>>>,
        rows: Vec<(Vec<i32>,Vec<usize>)>,
    }
    impl column::LratHost for Host {
        fn propagate(&self, prefix: &[i32]) -> std::result::Result<Vec<usize>,Vec<[u8;2]>> {
            self.propagations.borrow_mut().push(prefix.to_vec());
            assert_eq!(prefix[0],12);
            if prefix.len() == 2 {
                return Ok(vec![if prefix[1] == 3 { 4 } else { 5 }]);
            }
            let mut states = vec![[1,1];13];
            states[8] = [2,0];
            states[7] = [0,2];
            Err(states)
        }
        fn choice(&self, atom: column::Atom) -> Option<(u16,column::Atom,column::Atom)> {
            match atom {
                Temp(2) => Some((8,Temp(1),if self.cycle { Temp(2) } else { Const(9) })),
                Temp(1) => Some((7,Const(8),Param(0))),
                Param(0) => None,
                _ => panic!("wrong arm"),
            }
        }
        fn inputs(&self, _: &[[u8;2]], roots: &[u16]) -> (Vec<u16>,usize) {
            assert_eq!(roots,[8,7]);
            (vec![7],4)
        }
        fn open(&self, _: &[[u8;2]], start: usize, end: usize) -> Option<u16> {
            assert_eq!((start,end),(3,4));
            Some(3)
        }
        fn record(&mut self, prefix: &[i32], hints: Vec<usize>) -> std::result::Result<usize,String> {
            if self.fail { return Err("write refused".into()); }
            self.rows.push((prefix.to_vec(),hints));
            Ok(if self.repeat { 21 } else { self.rows.len()+20 })
        }
    }
    let mut host = Host::default();
    let run = |h: &mut Host| lrat_search(h,&[12],Choice(Temp(2)),&[]);
    assert_eq!(run(&mut host),Ok(23));
    assert_eq!(*host.propagations.borrow(),[vec![12],vec![12,3],vec![12,-3]]);
    assert_eq!(host.rows,[(vec![12,3],vec![4]),(vec![12,-3],vec![5]),(vec![12],vec![21,22])]);
    assert_eq!(run(&mut Host { cycle: true, ..Default::default() }),Err(Reason));
    assert_eq!(run(&mut Host { repeat: true, ..Default::default() }),Err(Reason));
    assert_eq!(run(&mut Host { fail: true, ..Default::default() }),Err(Record("write refused".into())));
    assert_eq!(lrat_search(&mut host,&[12],Bits(false,0,0),&[]),Err(Conflict));
    assert_eq!(lrat_search(&mut host,&[12],Bits(false,1,0),&[]),Err(Reason));
    assert_eq!(lrat_search(&mut host,&[12;128],Bits(false,0,0),&[]),Err(Conflict));
    assert_eq!(lrat_search(&mut host,&[12;129],Bits(false,0,0),&[]),Err(Width));
    assert_eq!(column::search_entry(128,usize::MAX-1,usize::MAX),(true,true));
    assert_eq!(column::search_entry(129,usize::MAX,usize::MAX),(false,false));
    for ready in [false,true] {
        for conflict in [false,true] {
            assert_eq!(column::search_action(true,ready,conflict),1);
            let expected = if !ready { 2 } else if conflict { 3 } else { 4 };
            assert_eq!(column::search_action(false,ready,conflict),expected);
        }
    }
}

#[test]
fn selected_call_checks_remaining_inputs_at_choice_leaves() {
    let src = "fn zero(n:U64)->U64 witness(n=0) requires n<=0 ensures result==n {return n;}
        fn caller(x:U64)->U64 witness(x=0) requires x<=3
        ensures result==zero(select(x<=x+1,0,1))
        {return zero(select(x<=x+1,0,1));}";
    for arms in ["x<=x+1,0,1", "x+1<=x,1,0"] {
        let f = front::parse(&src.replace("x<=x+1,0,1", arms)).unwrap().remove(1);
        proof::validate(&f).unwrap();
        let bundle = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&bundle.ocirc, &bundle.witness, &bundle.lrat).unwrap();
        for x in 0..=3 {
            assert_eq!(bundle.observe(&[x]).unwrap(), (true, vec![0]));
        }
        let truncated = &bundle.lrat[..bundle.lrat.len() / 2];
        assert!(omegamm0_core::verify_finite(&bundle.ocirc, &bundle.witness, truncated).is_err());
    }
    // Neither argument order should spend the branch budget on y and z.
    for (params, witness) in [
        ("x:U64,y:U64,z:U64", "x=0,y=1,z=1"),
        ("y:U64,z:U64,x:U64", "y=1,z=1,x=0"),
    ] {
        let extra = src.replace("x:U64", params).replace("x=0", witness)
            .replace("requires x<=3", "requires x<=3 && 1<=y && 1<=z");
        let f = front::parse(&extra).unwrap().remove(1);
        proof::validate(&f).unwrap();
        let b = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    }
    let bad = front::parse(&src.replace("x<=x+1", "x+1<=x")).unwrap().remove(1);
    assert!(proof::validate(&bad).unwrap_err().contains("call precondition"));
    assert!(native::interpret(&bad, &[0]).unwrap_err().contains("call precondition"));
    assert!(finite::encode(&bad).is_err());
}

fn expected_kind(byte: u8) -> u64 {
    match byte {
        b'A'..=b'Z' | b'a'..=b'z' => 1,
        b'0'..=b'9' => 2,
        b'_' => 3,
        c if b"(){}[],.:;=+-<>@".contains(&c) => 4,
        c if c.is_ascii() && char::from(c).is_whitespace() => 5,
        _ => 0,
    }
}

fn expected_compound(first: u8, second: u8, third: u8) -> u64 {
    match &[first, second] {
        b"//" => 4,
        b"==" if third == b'>' => 3,
        b"::" | b"->" | b".." | b"=>" | b"<=" | b">=" | b"==" | b"&&" | b"<<" => 2,
        _ => 0,
    }
}

#[test]
fn bootstrap_lexer_agrees_with_the_byte_grammar() {
    let functions = front::parse(include_str!("../bootstrap/tokens.omega")).unwrap();
    proof::emit("", &functions).unwrap();
    for a in 0..=u8::MAX {
        let (_, v) = native::interpret(&functions[0], &[a.into()]).unwrap();
        assert_eq!(v, [expected_kind(a)], "byte {a}");
        for b in 0..=u8::MAX {
            for c in [0, b'>'] {
                let (_, v) =
                    native::interpret(&functions[1], &[a.into(), b.into(), c.into()]).unwrap();
                assert_eq!(v, [expected_compound(a, b, c)], "{a} {b} {c}");
            }
        }
    }
}

#[test]
fn select_depth_and_equality_at_machine_limits() {
    let src = "fn pick(c:U64)->U64 witness(c=0) requires c<=18446744073709551615
        ensures result==E {return E;}";
    let expr = "select(c == 18446744073709551615, 7, 6)";
    let f = front::parse(&src.replace('E', expr)).unwrap();
    for (x, expected) in [(0, 6), (u64::MAX - 1, 6), (u64::MAX, 7)] {
        assert_eq!(native::interpret(&f[0], &[x]).unwrap().1, [expected]);
    }
    let nested = format!(
        "{}0{}",
        "select(c<=1,1,".repeat(front::DEPTH + 1),
        ")".repeat(front::DEPTH + 1)
    );
    assert!(
        front::parse(&src.replace('E', &nested))
            .unwrap_err()
            .starts_with("CAPACITY: nesting")
    );
}

#[test]
fn linked_token_rules_cover_the_full_lookahead() {
    for a in 0..=u8::MAX {
        assert_eq!(column::omega_kind([a.into()]), (true, [expected_kind(a)]));
        for b in 0..=u8::MAX {
            for c in 0..=u8::MAX {
                assert_eq!(
                    column::omega_compound([a.into(), b.into(), c.into()]),
                    (true, [expected_compound(a, b, c)]),
                    "lookahead {a} {b} {c}"
                );
            }
        }
    }
}

#[test]
fn word_boundaries_comments_and_utf8_positions() {
    let src = format!("\u{2003}\t// ignored \u{03c0}\n{CLASS}// no newline");
    assert_eq!(front::parse(&src).unwrap()[0].name, "digit");
    for (tail, offset) in [("/", 0), ("&", 0), ("\u{2003}\u{03c0}", 3), ("=?", 1)] {
        let err = front::parse(&format!("{CLASS}{tail}")).unwrap_err();
        assert!(
            err.ends_with(&format!("at byte {}", CLASS.len() + offset)),
            "{err}"
        );
    }
    for name in ["_f", "3foo"] {
        assert!(front::parse(&CLASS.replace("digit", name)).is_err());
    }
    assert!(front::parse(&CLASS.replace("digit", "digit_3")).is_ok());
}

#[test]
fn all_byte_select_inputs_and_filter() {
    let f = front::parse(CLASS).unwrap().remove(0);
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for c in 0..=255 {
        assert_eq!(
            b.observe(&[c]).unwrap(),
            (true, vec![u64::from((48..=57).contains(&c))])
        );
    }
    for c in [256, 1 << 63, u64::MAX] {
        assert!(b.observe(&[c]).unwrap_err().contains("filter"));
    }
}

#[test]
fn carry_and_guarded_subtraction_on_packed_lanes() {
    let f = front::parse(FIRE).unwrap().remove(0);
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    let mut inputs = [1 << 62; 24];
    inputs[8..16].fill(0);
    assert_eq!(b.observe(&inputs).unwrap(), (true, vec![1 << 63; 8]));
    inputs[15] = 1 << 62;
    let mut expected = vec![1 << 63; 8];
    expected[7] = 1 << 62;
    assert_eq!(b.observe(&inputs).unwrap(), (true, expected));
    inputs[15] += 1;
    assert_eq!(b.observe(&inputs).unwrap(), (false, vec![1 << 62; 8]));
    inputs[15] = u64::MAX;
    assert_eq!(b.observe(&inputs).unwrap(), (false, vec![1 << 62; 8]));
    inputs[23] += 1;
    assert!(b.observe(&inputs).is_err());
}

// Evaluate the original NAND table before proof generation. Invalid
// obligations must set the fault wire even if no LRAT proof can exist.
fn circuit_flags(f: &front::Function, args: &[u64]) -> (bool, bool, bool) {
    let mut circuit = finite::Circuit::default();
    let (filter, active) = if let Some(spec) = f.countdown {
        let (filter, active, _, _) = circuit.countdown(&f, spec, 11).unwrap();
        (filter, active)
    } else {
        let (filter, active, _) = circuit.lower(&f).unwrap();
        (filter, active)
    };
    let bad = circuit.violation().unwrap();
    let bytes = circuit.bytes(filter, bad);
    let index = |b: &[u8]| u16::from_le_bytes([b[0], b[1]]) as usize;
    assert_eq!(index(&bytes[4..]), args.len() * 64);
    let mut wires = vec![false, false, true];
    for &x in args {
        wires.extend((0..64).map(|i| x & (1u64 << i) != 0));
    }
    for gate in bytes[12..].chunks_exact(4) {
        wires.push(!(wires[index(gate)] && wires[index(&gate[2..])]));
    }
    (wires[index(&bytes[8..])], wires[active as usize], wires[index(&bytes[10..])])
}

#[test]
fn connection_binds_each_source_and_rejects_invalid_addresses() {
    use column::{Atom::Const, Visit::*};
    let mut f = front::parse("fn inc(x:U64)->U64 witness(x=1) requires x<=3
        ensures result==x+1 {return x+1;}").unwrap().remove(0);
    let edge = |n| (Const(n), Const(n + 1));
    f.requires = vec![edge(10), edge(11)];
    f.guard = vec![edge(20)];
    f.checks = vec![(edge(30), column::Origin::Index)];
    f.post = vec![edge(40)];
    f.otherwise = vec![edge(50)];
    let request = |op,i,a,b| column::connection(op,i,a,b,&f,0,7,6).map(|r| r.source);
    for ((op,i,a,b),source) in [
        ((1,1,0,0), Bound(edge(11))), ((5,0,1,1), Bound(edge(20))),
        ((6,0,0,1), Local(edge(30))), ((7,0,2,1), Equality(edge(40))),
        ((7,0,3,2), Equality(edge(50))), ((9,0,3,2), Invert),
        ((10,0,0,0), Ssa(0,f.nodes[0],false)), ((10,0,1,0), Ssa(0,f.nodes[0],true)),
        ((12,1,3,1), State(3,1)), ((15,1,1,4), Update(1,4,6)),
    ] {
        assert_eq!(request(op,i,a,b), Some(source));
    }
    for (op,i,a,b) in [
        (0,0,0,0), (4,0,0,0), (16,0,0,0), (1,2,0,0), (5,u64::MAX,1,1),
        (6,1,0,1), (7,0,4,1), (8,0,4,2), (9,0,3,4), (10,0,2,0),
        (11,4,1,2), (12,0,3,1), (13,1,7,2), (14,1,0,u64::MAX), (15,1,1,7),
    ] {
        assert_eq!(request(op,i,a,b), None);
    }
    assert!(column::connection(10,0,0,0,&f,1,0,0).is_none());
    assert!(column::connection(15,1,1,4,&f,0,6,6).is_none());
}

#[test]
fn connection_checks_the_selected_extent_before_reading_or_writing() {
    use column::{Atom::Const, Visit::*};
    let edges = |n: u64| (0..n).map(|i| (Const(n), Const(i))).collect();
    let f = front::Function {
        requires: edges(0), guard: edges(1), post: edges(2), otherwise: edges(3),
        ..Default::default()
    };
    let lookup = |op, i, a, b, next| {
        column::connection(op, i, a, b, &f, 0, 2, next).map(|r| r.source)
    };
    for n in 0..4 {
        for i in [0, 1, 2, 3, u64::MAX] {
            let edge = (i < n).then_some((Const(n), Const(i)));
            assert_eq!(lookup(7, i, n, 2, 2), edge.map(Equality));
            assert_eq!(lookup(1, i, n, 0, 2), edge.map(Bound));
        }
    }
    for huge in [1 << 32, u64::MAX] {
        assert_eq!(lookup(7, 0, huge, 2, 0), None);
        assert_eq!(lookup(13, 1, 0, huge, 0), None);
    }
    assert_eq!(lookup(14, 1, 1, 0, 2), Some(State(1, 0)));
    assert_eq!(lookup(15, 1, 1, 0, 2), None);
    assert_eq!(lookup(15, 1, 1, 0, 1), Some(Update(1, 0, 1)));
}

#[test]
fn connection_inversion_reads_both_old_slots_before_saving_or_reporting() {
    let f = front::Function::default();
    for src in 0..4 {
        for dest in 0..4 {
            for op in [8, 9] {
                let row = column::connection(op, 0, src, dest, &f, 0, 0, 0).unwrap();
                let mut c = finite::Circuit::default();
                c.inputs = 4;
                let mut w = [3, 4, 5, 6];
                let fault = row.invert(&mut c, &mut w).unwrap();
                let bytes = c.bytes(2, fault);
                for flags in 0..16 {
                    let input = [1, 2, 4, 8].map(|bit| flags & bit != 0);
                    let pins = nand_values(&bytes, &input);
                    let mut expected = input;
                    let absent = !input[src as usize];
                    if op == 8 {
                        expected[dest as usize] = absent;
                    }
                    assert_eq!(w.map(|z| pins[z as usize]), expected);
                    assert_eq!(pins[fault as usize], op == 9 && absent && input[dest as usize]);
                }
            }
        }
    }
}

#[test]
fn circuit_rejects_inputs_outside_the_declared_or_completed_rows() {
    use column::{Atom::*, Node, Op, Origin};
    let mut f = front::parse("fn inc(x:U64)->U64 witness(x=1) requires x<=3
        ensures result==x+1 {return x+1;}").unwrap().remove(0);
    let reject = |bad: &front::Function| {
        let err = finite::Circuit::default().lower(&bad).err().unwrap();
        assert_eq!(err, "PROOF_GAP: invalid OC01 gate plan");
    };
    assert!(finite::Circuit::default().lower(&f).is_ok());
    let original = f.nodes[0];
    for missing in [Param(1), Temp(1), Temp(usize::MAX)] {
        let bad = &mut f;
        bad.nodes[0] = Node::Binary(Op::Add, missing, Const(1));
        reject(bad);
        bad.nodes[0] = Node::Select { left: Param(0), right: Const(3), yes: Param(0), no: missing };
        reject(bad);
        bad.nodes[0] = original;
        bad.post.push((Param(0), missing));
        reject(bad);
        bad.post.pop();
        bad.checks.push(((missing, Const(1)), Origin::Width));
        reject(bad);
        bad.checks.pop();
    }
    f.requires.push((Temp(0), Const(4)));
    reject(&f);
}

#[test]
fn circuit_obligations_visit_exact_ranges_and_stop_at_the_first_error() {
    struct Trace(Vec<(u64, u64, u64, u64)>, usize);
    impl column::WireHost for Trace {
        fn execute(&mut self, op: u64, i: u64, a: u64, b: u64) -> Result<()> {
            self.0.push((op, i, a, b));
            if self.0.len() == self.1 { Err("full".into()) } else { Ok(()) }
        }
    }
    let [input_pins, plan @ ..] = column::obligations(3, 1, 3, 2, [0, 2, 0, 2]);
    assert_eq!(input_pins, 192);
    for (words, prefix, pins) in [(0, 0, 0), (1, 0, 64), (1023, 0, 65472), (1024, 0, 0), (3, 4, 0)] {
        assert_eq!(column::obligations(words, prefix, 3, 2, [0, 2, 0, 2])[0], pins);
    }
    let expected = [
        (10, 0, 1, 0), (1, 0, 1, 1), (1, 1, 1, 1), (8, 0, 1, 2),
        (5, 0, 1, 1), (5, 1, 1, 1), (9, 0, 3, 2), (10, 1, 0, 0),
        (10, 2, 0, 0), (6, 0, 0, 1), (6, 1, 0, 1), (7, 0, 3, 2), (7, 1, 3, 2),
    ];
    let mut full = Trace(Vec::new(), 0);
    column::run_wires(&mut full, &plan).unwrap();
    assert_eq!(full.0, expected);
    let mut end = Trace(Vec::new(), 0);
    column::run_wires(&mut end, &[
        1, u64::MAX, u64::MAX, 2, 3,
        3, 2, 1, 4, 5,
        5, u64::MAX-1, u64::MAX, 6, 7,
    ]).unwrap();
    assert_eq!(end.0, [(5, u64::MAX-1, 6, 7)]);
    for n in 1..=expected.len() {
        let mut failed = Trace(Vec::new(), n);
        assert_eq!(column::run_wires(&mut failed, &plan).unwrap_err(), "full");
        assert_eq!(failed.0, expected[..n]);
    }
}

#[test]
fn wire_fault_sources_preserve_identity_and_priority() {
    use column::{Atom::*, FaultSource::*, fault_source};
    for a in [Param(0), Temp(0), Const(0), Const(u64::MAX)] {
        for b in [Param(0), Temp(0), Const(0), Const(u64::MAX)] {
            for known in [false,true] {
                let edge = Some((a,b));
                let source = if a == b { Reflexive(a) } else if known { Choice(a) } else { Plain };
                assert_eq!(fault_source(1,edge,known),None);
                assert_eq!(fault_source(2,edge,known),Some(source));
                assert_eq!(fault_source(u16::MAX,edge,known),Some(source));
            }
        }
    }
    assert_eq!(fault_source(1,None,true),None);
    assert_eq!(fault_source(3,None,true),Some(Plain));
}

#[test]
fn violation_matches_any_live_fault_and_preserves_gate_errors() {
    for pins in [&[][..], &[1], &[3,3], &[1,4,5,3], &[3,5,1,4,2]] {
        let mut c = finite::Circuit::default();
        c.inputs = 3;
        let out = column::violation(&mut c,pins).unwrap();
        let bytes = c.bytes(2,out);
        for args in 0..8 {
            let v = nand_values(&bytes,&[args & 1 != 0, args & 2 != 0, args & 4 != 0]);
            assert_eq!(v[out as usize],pins.iter().any(|&p| v[p as usize]));
        }
    }
    let mut full = finite::Circuit::default();
    full.inputs = u16::MAX - 2;
    assert_eq!(column::violation(&mut full,&[3,4]).unwrap_err(),"PROOF_GAP: OC01 wire capacity");
}

#[test]
fn comparison_visits_emit_ordered_faults_before_the_set_coalesces_them() {
    use column::{Atom,Atom::*,FaultSource,FaultSource::*};
    #[derive(Default)]
    struct Sink(finite::Circuit,Vec<(u16,FaultSource)>);
    impl GateHost for Sink {
        fn nand(&mut self,a:u16,b:u16) -> Result<u16> { self.0.nand(a,b) }
        fn complement(&self,x:u16) -> u16 { self.0.complement(x) }
        fn save_site(&mut self,site:[u16;5]) { self.0.save_site(site); }
    }
    impl column::WireSink for Sink {
        fn remember(&mut self,_:usize,_:(u16,Atom,Atom)) { unreachable!() }
        fn record(&mut self,w:u16,source:FaultSource,_:&[[u16;64]]) { self.1.push((w,source)); }
        fn has_choice(&self,x:Atom) -> bool { x == Temp(0) }
    }
    let pair = (Temp(0),Param(1));
    let f = front::Function {
        inputs: 2, requires: vec![(Const(2),Const(1))], guard: vec![pair],
        checks: vec![(pair,column::Origin::Index),((Temp(0),Temp(0)),column::Origin::Index)],
        post: vec![pair,(Const(1),Const(2)),(Const(2),Const(1))],
        ..Default::default()
    };
    let visit = |sink:&mut Sink,w:&mut [u16;4],op,i,a,b| {
        let mut values = vec![std::array::from_fn(|j| (3+j) as u16)];
        column::execute_wire(sink,&f,&mut values,&mut [],0,w,
            op,i,a,b,false,"full","invalid")
    };
    let mut sink = Sink::default();
    sink.0.inputs = 128;
    let mut w = [2,2,1,1];
    visit(&mut sink,&mut w,1,0,0,0).unwrap();
    assert_eq!(w,[1,2,1,1]);
    visit(&mut sink,&mut w,7,0,2,2).unwrap();
    assert!(sink.1.is_empty());
    visit(&mut sink,&mut w,7,0,2,1).unwrap();
    assert_eq!(w,[1,2,1,1]);
    assert_eq!(sink.1.len(),128);
    let bytes = sink.0.bytes(2,1);
    for i in 0..128 {
        let mut inputs = [false;128];
        inputs[i] = true;
        let v = nand_values(&bytes,&inputs);
        for (j,&(wire,source)) in sink.1.iter().enumerate() {
            assert_eq!(source,Plain);
            assert_eq!(v[wire as usize],j == (i%64)*2 + i/64);
        }
    }
    sink.1.clear();
    for i in [1,2] {
        visit(&mut sink,&mut w,7,i,2,1).unwrap();
        assert_eq!(sink.1,[(2,Plain),(2,Plain)]);
        sink.1.clear();
    }
    visit(&mut sink,&mut w,6,0,0,1).unwrap();
    visit(&mut sink,&mut w,6,1,0,1).unwrap();
    visit(&mut sink,&mut w,5,0,1,1).unwrap();
    assert_eq!(sink.1.iter().map(|x| x.1).collect::<Vec<_>>(),
        [Choice(Temp(0)),Reflexive(Temp(0)),Plain]);
    assert_eq!(w,[1,2,1,sink.1[2].0]);
    let mut full = Sink::default();
    full.0.inputs = u16::MAX - 2;
    assert!(visit(&mut full,&mut w,7,0,2,1).is_err());
    assert!(full.1.is_empty());
}

#[test]
fn circuit_faults_keep_both_directions_and_only_the_enabled_exit() {
    use column::Atom::{Const,Param};
    let mut f = front::Function { inputs: 3, guard: vec![(Param(2),Const(0))],
        ..Default::default() };
    let hi = 1u64 << 63;
    for (on,off) in [(false,false),(true,false),(false,true),(true,true)] {
        f.post = if on { vec![(Param(0),Param(1))] } else { vec![] };
        f.otherwise = if off { vec![(Param(1),Param(0))] } else { vec![] };
        for (x,y) in [(0,0),(1,0),(0,1),(hi,0),(0,hi),(1,hi),(hi,1),(hi+1,0),(hi,hi)] {
            for branch in [0,1] {
                let enabled = if branch == 0 { on } else { off };
                assert_eq!(circuit_flags(&f,&[x,y,branch]),(true,branch == 0,enabled && x != y),
                    "on={on} off={off} x={x} y={y} branch={branch}");
            }
        }
    }
}

#[test]
fn circuit_obligations_apply_only_on_the_corresponding_branch() {
    let src = "fn take(x:U64,d:U64)->(bool,U64)
        witness(x=3,d=2) requires x<=3 && d<=3
        ensures result.0==true ==> (x>=d && result.1==x-d)
        ensures result.0==false ==> (exists i in 0..1 => x<d) && result.1==x
        {if x>=d {return (true,x-d);} else {return (false,x);}}";
    let mut f = front::parse(src).unwrap().remove(0);
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    assert_eq!(b.observe(&[1, 2]).unwrap(), (false, vec![1]));
    assert_eq!(circuit_flags(&f, &[1, 2]), (true, false, false));
    assert_eq!(circuit_flags(&f, &[2, 2]), (true, true, false));
    assert!(!circuit_flags(&f, &[4, 2]).0);
    let mismatch = (front::Atom::Const(0), front::Atom::Const(1));
    f.guard.push((front::Atom::Param(0), front::Atom::Const(2)));
    assert_eq!(circuit_flags(&f, &[3, 2]), (true, false, false));
    f.guard.pop();
    f.post.push(mismatch);
    f.otherwise.push((mismatch.1, mismatch.0));
    for x in [1, 3] {
        assert_eq!(circuit_flags(&f, &[x, 2]), (true, x >= 2, true));
    }
    f.post.pop();
    f.otherwise.pop();
    f.checks.push(((mismatch.0, mismatch.1), column::Origin::Width));
    f.checks.push(((mismatch.1, mismatch.0), column::Origin::Index));
    assert_eq!(circuit_flags(&f, &[3, 2]), (true, true, true));
    assert_eq!(circuit_flags(&f, &[1, 2]), (true, false, false));
    f.checks.clear();
    let original = f.post[0];
    f.post[0].1 = front::Atom::Const(9);
    assert_eq!(circuit_flags(&f, &[3, 2]), (true, true, true));
    assert_eq!(circuit_flags(&f, &[1, 2]), (true, false, false));
    f.post[0] = original;
    f.otherwise[0].1 = front::Atom::Const(0);
    assert_eq!(circuit_flags(&f, &[3, 2]), (true, true, false));
    assert_eq!(circuit_flags(&f, &[1, 2]), (true, false, true));
    f.predicate_len = 1;
    assert!(matches!(finite::Circuit::default().lower(&f), Err(e) if e.contains("OC01 wire capacity")));
}

#[test]
fn circuit_obligations_keep_the_guard_separate_from_every_failed_slot() {
    let src = "fn pay(x:Reg[2],y:Reg[2])->(bool,Reg[2])
        witness(x=[1,1],y=[1,0]) requires forall i in 0..2 => x[i]<=2
        ensures result.0==true ==> (forall i in 0..2 => x[i]>=y[i] && result.1[i]==x[i]-y[i])
        ensures result.0==false ==> (exists i in 0..2 => x[i]<y[i]) && result.1==x
        {if x>=y {return (true,x-y);} else {return (false,x);}}";
    let mut f = front::parse(src).unwrap().remove(0);
    let bad = (front::Atom::Const(0), front::Atom::Const(1));
    for (x,y) in [(1,1),(1,0),(0,1),(0,0),(2,2),(3,1),(1,3)] {
        let args = [x,y,1,1];
        let pass = x >= 1 && y >= 1;
        let filter = x <= 2 && y <= 2;
        assert_eq!(circuit_flags(&f,&args), (filter,pass,false));
        f.post.push(bad);
        assert_eq!(circuit_flags(&f,&args), (filter,pass,pass));
        f.post.pop();
        f.otherwise.push(bad);
        assert_eq!(circuit_flags(&f,&args), (filter,pass,!pass));
        f.otherwise.pop();
    }
}

#[test]
fn circuit_obligations_keep_unused_arithmetic_and_call_bounds() {
    for (ty, maximum) in [("Nat[8]", 255), ("U64", u64::MAX)] {
        let src = format!("fn hidden(x:{ty})->{ty} witness(x=0) requires 0<=x
            ensures result==x {{let unused=x+1; return x;}}");
        let f = front::parse(&src).unwrap().remove(0);
        assert_eq!(circuit_flags(&f, &[maximum - 1]), (true, true, false));
        assert_eq!(circuit_flags(&f, &[maximum]), (true, true, true));
        assert!(native::interpret(&f, &[maximum]).is_err());
    }
    let src = "fn small(x:U64)->U64 witness(x=0) requires x<=7 ensures result==x {return x;}
        fn caller(y:U64)->U64 witness(y=0) requires y<=9 ensures result==y
        {let unused=small(y); return y;}";
    let f = front::parse(src).unwrap().remove(1);
    assert_eq!(circuit_flags(&f, &[7]), (true, true, false));
    assert_eq!(circuit_flags(&f, &[8]), (true, true, true));
}

#[test]
fn countdown_filter_visits_all_initial_bounds_and_keeps_state_independent() {
    use front::Atom::{Const, Param};
    let mut f = front::parse(COUNTDOWN).unwrap().remove(0);
    f.requires.clear();
    assert_eq!(circuit_flags(&f, &[4, 2]), (true, false, false));
    f.requires.extend([(Const(4), Param(0)), (Param(0), Const(7))]);
    for initial in [3, 4, 7, 8] {
        for state in [0, 2, 3, 11, 12] {
            assert_eq!(circuit_flags(&f, &[initial, state]),
                ((4..=7).contains(&initial) && state <= 11, state >= 3, false));
        }
    }
}

#[test]
fn circuit_obligations_check_independent_loop_states_and_faults() {
    let mut f = front::parse(COUNTDOWN).unwrap().remove(0);
    for state in 0..=11 {
        assert_eq!(circuit_flags(&f, &[11, state]), (true, state >= 3, false));
    }
    assert!(!circuit_flags(&f, &[10, 2]).0);
    assert!(!circuit_flags(&f, &[11, 12]).0);
    let spec = f.countdown.unwrap();
    for (bad, state, active) in [
        (front::Countdown { invariant: 10, ..spec }, 0, false),
        (front::Countdown { step: 4, ..spec }, 3, true),
        (front::Countdown { step: 0, ..spec }, 3, true),
        (front::Countdown { exit: 2, ..spec }, 2, false),
    ] {
        f.countdown = Some(bad);
        assert_eq!(circuit_flags(&f, &[11, state]), (true, active, true), "{bad:?}");
        assert!(finite::encode(&f).is_err());
    }
}

#[test]
fn countdown_certificates_cover_initial_state_step_and_exit() {
    for bound in [0u64,1,2,3,4,11,1023,1024,u64::MAX] {
        let visible = column::state_bits(bound.leading_zeros());
        assert_eq!(visible, (0..64).filter(|bit| bound >> bit != 0).count());
    }
    let check = omegamm0_core::verify_finite;
    let mut f = front::parse(COUNTDOWN).unwrap().remove(0);
    f.witness = vec![11];
    let b = finite::encode(&f).unwrap();
    assert_eq!(b.witness, [11u64.to_le_bytes(); 2].concat());
    check(&b.ocirc, &b.witness, &b.lrat).unwrap();
    // The state word is mandatory even when its initial value duplicates the input.
    assert!(check(&b.ocirc, &b.witness[..8], &b.lrat).is_err());
    assert_eq!(b.observe(&[11]).unwrap(), (true, vec![2]));
    assert!(b.observe(&[10]).is_err());
    for s in 0..=11u64 {
        let w = [11u64.to_le_bytes(), s.to_le_bytes()].concat();
        check(&b.ocirc, &w, &b.lrat).unwrap();
    }
    for (x, s) in [(10u64, 11u64), (11, 12)] {
        let w = [x.to_le_bytes(), s.to_le_bytes()].concat();
        assert!(check(&b.ocirc, &w, &b.lrat).is_err());
    }
    let mut damaged = b.lrat.clone();
    damaged.truncate(damaged.len() / 2);
    assert!(check(&b.ocirc, &b.witness, &damaged).is_err());

    let src = COUNTDOWN.replace("x <= 64", "x <= 1024");
    let f = front::parse(&src).unwrap().remove(1);
    let b = finite::encode(&f).unwrap();
    check(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for x in [0, 1, 63, 1023, 1024] {
        assert_eq!(b.observe(&[x]).unwrap(), (true, vec![0]));
    }
    assert!(b.observe(&[1025]).is_err());
}

#[test]
fn loop_bound_can_be_tighter_than_the_declared_invariant() {
    for bound in [0, 31] {
        let src = format!(
            "fn rem(x:U64)->U64 witness(x=0) requires x<={bound}
            ensures result < 5 {{
                while x >= 5 invariant x <= 100 decreases x {{ x = x - 3; }}
                return x;
            }}"
        );
        let f = front::parse(&src).unwrap().remove(0);
        let b = finite::encode(&f).unwrap();
        let check = omegamm0_core::verify_finite;
        check(&b.ocirc, &b.witness, &b.lrat).unwrap();
        for x in 0..=bound {
            let expected = if x < 5 { x } else { 2 + (x - 2) % 3 };
            assert_eq!(b.observe(&[x]).unwrap(), (true, vec![expected]));
        }
        let w = [0u64.to_le_bytes(), (bound + 1).to_le_bytes()].concat();
        assert!(check(&b.ocirc, &w, &b.lrat).is_err());
    }
}

#[test]
fn unsigned_overflow_and_invalid_postcondition_have_no_proof() {
    let src = "fn f(x:U64)->U64 witness(x=2) requires x<=18446744073709551615
        ensures result == x { let y=x+1; return x; }";
    for bad in [
        src.to_owned(),
        src.replace("x+1", "x-1"),
        ADD.replace("result == x + y", "result == x"),
        FIRE.replace("result.1 == s", "result.1 == den"),
    ] {
        let f = front::parse(&bad).unwrap().remove(0);
        let Err(reason) = finite::encode(&f) else {
            panic!("accepted {bad}")
        };
        assert!(reason.starts_with("PROOF_GAP"), "{reason}");
    }
}

#[test]
fn reject_tampered_circuit_witness_or_last_clause() {
    let f = front::parse(ADD).unwrap().remove(0);
    let b = finite::encode(&f).unwrap();
    let check = omegamm0_core::verify_finite;
    check(&b.ocirc, &b.witness, &b.lrat).unwrap();
    assert_eq!(
        b.witness,
        [1_u64.to_le_bytes(), 2_u64.to_le_bytes()].concat()
    );
    let mut circuit = b.ocirc.clone();
    circuit[10..12].copy_from_slice(&2_u16.to_le_bytes()); // violation always true
    assert!(check(&circuit, &b.witness, &b.lrat).is_err());
    let mut witness = b.witness.clone();
    witness[0] = 101;
    assert!(check(&b.ocirc, &witness, &b.lrat).is_err());
    let cut = b.lrat[..b.lrat.len() - 1]
        .iter()
        .rposition(|&c| c == b'\n')
        .unwrap()
        + 1;
    assert!(check(&b.ocirc, &b.witness, &b.lrat[..cut]).is_err());
}

#[test]
fn gate_writes_share_hits_and_only_tied_inputs_bind_inverses() {
    use column::GateHost;
    let mut c = finite::Circuit::default();
    c.inputs = 2;
    assert_eq!(c.nand(3, 4).unwrap(), 5);
    assert_eq!(c.nand(4, 3).unwrap(), 5);
    assert_eq!(c.complement(3), 0);
    assert_eq!(c.complement(5), 0);
    assert_eq!(c.nand(3, 3).unwrap(), 6);
    assert_eq!(c.nand(3, 3).unwrap(), 6);
    assert_eq!((c.complement(3), c.complement(6)), (6, 3));
    let bytes = c.bytes(2, 1);
    for x in [false, true] {
        for y in [false, true] {
            assert_eq!(&nand_values(&bytes, &[x, y])[5..], &[!(x && y), !x]);
        }
    }
}

#[test]
fn wire_capacity_cannot_wrap() {
    use column::wire_slot;
    let key = (3, 66);
    assert_eq!(wire_slot(64, 65468, key, 0), Some((u16::MAX, 1)));
    assert_eq!(wire_slot(64, 65469, key, 0), None);
    assert_eq!(wire_slot(64, 65469, key, 65535), Some((65535, 0)));
    assert_eq!(wire_slot(64, 65469, key, 67), Some((67, 0)));
    assert_eq!(wire_slot(64, 65470, key, 67), None);
    assert_eq!(wire_slot(64, usize::MAX, key, 0), None);
    assert_eq!(wire_slot(u16::MAX, 0, key, 0), None);
}

#[test]
fn wire_table_requires_an_existing_later_gate_on_hits() {
    use column::{inverse, wire_key, wire_slot};
    // Two input pins 3 and 4, then three existing gates 5, 6 and 7.
    for a in 0..=8 {
        for b in 0..=8 {
            let key = wire_key(a, b);
            assert_eq!(key, (a.min(b), a.max(b)));
            assert_eq!(key, wire_key(b, a));
            for cached in 0..=8 {
                let want = match cached {
                    _ if a == 0 || b == 0 || a > 7 || b > 7 => None,
                    0 => Some((8, if a == b { 2 } else { 1 })),
                    5..=7 if cached > a && cached > b => Some((cached, 0)),
                    _ => None,
                };
                assert_eq!(wire_slot(2, 3, key, cached), want);
            }
        }
    }
    assert_eq!(wire_slot(2, 3, (4, 3), 0), None);
    assert_eq!(inverse(1, 0), Some(2));
    assert_eq!(inverse(2, 0), Some(1));
    assert_eq!(inverse(3, 0), None);
    assert_eq!(inverse(3, 7), Some(7));
    assert_eq!(inverse(7, 3), Some(3));
}

#[test]
fn generated_scanner_actions() {
    for mode in 0..=2 {
        for class in 0..=5 {
            for compound in [0, 2, 3, 4] {
                for lf in [0, 1] {
                    let word = matches!(class, 1..=3);
                    let expected = match mode {
                        1 if word => 4,
                        1 => 5,
                        2 if lf == 1 => 6,
                        2 => 7,
                        _ if compound == 4 => 7,
                        _ if compound != 0 => compound,
                        _ if word => 4,
                        _ if class == 4 => 1,
                        _ if class == 5 => 6,
                        _ => 0,
                    };
                    assert_eq!(
                        column::omega_scan([mode, class, compound, lf]),
                        (true, [expected])
                    );
                }
            }
        }
    }
}

#[test]
fn terminal_slots_require_the_complete_spelling() {
    use column::{word_match, word_slot};
    assert_eq!(word_slot(&[0]), 7);
    assert_eq!(word_slot(&[255; 9]), 1083);
    assert_eq!(word_slot(b"result"), word_slot(b"resxlt"));
    assert!(!word_match(b"resxlt", b"result"));
    for raw in [&b""[..], b"invariants", &[255; 256]] {
        assert_eq!(word_slot(raw), 0);
        assert!(!word_match(raw, raw));
    }
    let word = b"invariant";
    for len in 1..=word.len() {
        let raw = &word[..len];
        assert_eq!(word_slot(raw), raw[0] as usize + 3 * raw[len - 1] as usize + 7 * len);
        assert!(word_match(raw, raw));
        for i in 0..len {
            let mut changed = raw.to_vec();
            changed[i] ^= 1;
            assert!(!word_match(raw, &changed));
        }
    }
    assert!(word_match(b"a\0b", b"a\0b"));
    assert!(!word_match(b"a", b"a\0"));
    assert!(!word_match(b"a\0", b"a"));
    assert!(!word_match(word, b"invariant\0"));
    assert!(!word_match(b"invariant\0", word));
}

#[test]
fn name_order_matches_byte_order_for_prefixes_and_first_differences() {
    use std::cmp::Ordering::{Equal, Greater, Less};
    let check = |a: &[u8], b: &[u8]| {
        let expected = match a.cmp(b) { Equal => 0, Less => 1, Greater => 2 };
        assert_eq!(column::name_order(a, b), expected);
        assert_eq!(column::same_name(a, Some(b)), a == b);
        assert!(!column::same_name(a, None));
    };
    let short: &[&[u8]] = &[b"", b"\0", b"\0\0", b"a", b"a\0", b"a\0b", b"a\0c", b"a\xff", b"b", b"\xff"];
    for &a in short {
        for &b in short {
            check(a, b);
        }
    }
    for n in [1, 7, 8, 9, 10, 15, 16, 17, 63, 64, 65, 4096, front::SOURCE_BYTES] {
        let a = vec![b'x'; n];
        let mut b = a.clone();
        check(&a, &b);
        check(&a, &b[..n - 1]);
        check(&a[..n - 1], &b);
        b[n - 1] = 0;
        check(&a, &b);
        check(&b, &a);
        b[n / 2] = 255;
        check(&a, &b);
        check(&b, &a);
    }
}

#[test]
fn terminal_matches_consume_only_complete_spans() {
    let rules = front::parse(include_str!("../bootstrap/terminal.omega")).unwrap();
    assert_eq!(native::render(&rules, true), include_str!("../src/generated_terminal.rs"));
    use column::{Cursor, Slot};
    let ts = front::lex(") -> ( bool ,").unwrap();
    let mut at = Cursor { tokens: &ts, position: 4091 };
    assert_ne!(ts[0].body, ts[0].operand);
    for (span, slot, code) in [(1, Slot::Operand(ts[0].operand + 1), 0), (6, Slot::Span, 2),
                               (6, Slot::Body(ts[0].body + 1), 2),
                               (1, Slot::Body(ts[0].body + 1), 0),
                               (1, Slot::Body(ts[0].operand), 0),
                               (1, Slot::Operand(ts[0].body), 0)] {
        assert_eq!(at.take(span, slot).err(), Some(code));
        assert!(std::ptr::eq(at.tokens, ts.as_slice()));
        assert_eq!(at.position, 4091);
    }
    for slot in [Slot::Body(ts[0].body), Slot::Operand(ts[0].operand)] {
        let mut matched = at;
        assert!(std::ptr::eq(matched.take(1, slot).unwrap(), &ts[..1]));
        assert!(std::ptr::eq(matched.tokens, &ts[1..]));
        assert_eq!(matched.position, 4092);
    }
    assert!(std::ptr::eq(at.take(5, Slot::Span).unwrap(), ts.as_slice()));
    for slot in [Slot::Body(0), Slot::Operand(0)] {
        assert!(at.take(1, slot).unwrap().is_empty());
    }
    assert_eq!(at.take(1, Slot::Operand(1)).err(), Some(2));
    assert!(at.tokens.is_empty());
    assert_eq!(at.position, 4096);

    let full = "x ".repeat(front::TOKENS);
    let ts = front::lex(&full).unwrap();
    let mut at = Cursor { tokens: &ts, position: 0 };
    assert_eq!(at.take(4096, Slot::Span).unwrap().len(), 4096);
    assert!(at.tokens.is_empty());
    assert_eq!(at.position, 4096);
}

#[test]
fn cursor_requests_the_mark_only_after_a_fitting_checked_span() {
    let rules = front::parse(include_str!("../bootstrap/terminal.omega")).unwrap();
    let consume = rules.iter().find(|f| f.name == "consume").unwrap();
    let circuit = finite::encode(consume).unwrap();
    omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
    for (pos,left) in [(0,0), (0,4096), (4095,1), (4096,0)] {
        for span in [1,2,4096] {
            for table in [0,1,2] {
                for want in [0,5,9] {
                    for reply in [None,Some(5),Some(9)] {
                        let event = if want == 0 { 1 } else if span > left { 2 }
                            else if table == 0 { 1 } else {
                                match reply { None => 3, Some(seen) if seen == want => 1, _ => 0 }
                            };
                        let consumed = if event == 1 && want != 0 { span } else { 0 };
                        let request = if event == 3 { table } else { 0 };
                        let input = [pos,left,span,table,want,reply.is_some() as u64,reply.unwrap_or(0)];
                        let expected = [event,consumed,pos + consumed,request];
                        assert_eq!(column::generated_terminal::omega_consume(input), (true,expected));
                        assert_eq!(circuit.observe(&input).unwrap(), (true,expected.to_vec()));
                    }
                }
            }
        }
    }
}

#[test]
fn delayed_contract_and_qualified_call_keep_original_token_ranges() {
    use column::{Cursor, Slot};
    let ts = front::lex("ensures result == x { return x; } { }").unwrap();
    let mut at = Cursor { tokens: &ts, position: 17 };
    let open = ts[4].body;
    assert_ne!(open, 0);
    let mut post = at.defer(open).unwrap();
    assert_eq!((post.position, at.position), (17, 22));
    assert!(std::ptr::eq(post.tokens, &ts[..4]));
    assert!(std::ptr::eq(at.tokens, &ts[5..]));
    assert!(post.defer(open).is_none());
    assert!(std::ptr::eq(post.tokens, &ts[..4]));
    assert_eq!(post.take(1, Slot::Span).unwrap()[0].raw, "ensures");
    assert_eq!((post.position, at.position), (18, 22));

    let quoted = front::lex(r#"ensures result == byte(0, "{") { return x; } { }"#).unwrap();
    let first = quoted.iter().position(|t| t.raw == "{").unwrap();
    let mut body = Cursor { tokens: &quoted, position: 31 };
    let saved = body.defer(quoted[first].body).unwrap();
    assert_eq!(saved.position, 31);
    assert!(saved.tokens.iter().any(|t| t.raw == r#""{""#));
    assert!(std::ptr::eq(saved.tokens, &quoted[..first]));
    assert!(std::ptr::eq(body.tokens, &quoted[first + 1..]));
    assert_eq!(body.position, 31 + first + 1);

    let decl = front::lex("module top::math; fn").unwrap();
    let start = Cursor { tokens: &decl, position: 7 };
    let path = start.enclosed_path(12, true).unwrap();
    assert!(std::ptr::eq(path, &decl[1..4]));
    for end in [6, 7, 9, 14, usize::MAX] { assert!(start.enclosed_path(end, true).is_none()); }
    let call = front::lex("top::math::add(").unwrap();
    let mut ci = Cursor { tokens: &call, position: 20 };
    let module = ci.enclosed_path(26, false).unwrap();
    assert!(std::ptr::eq(module, &call[..3]));
    assert!(column::same_path(path, module));
    for end in [0, 20, 23, 27, usize::MAX] { assert!(ci.enclosed_path(end, false).is_none()); }
    let short = front::lex("top::add(").unwrap();
    let single = Cursor { tokens: &short, position: 20 };
    assert!(!column::same_path(path, single.enclosed_path(24, false).unwrap()));
    assert!(!column::same_path(path, &front::lex("top::mathx").unwrap()));
    ci.take(5, Slot::Span).unwrap();
    assert_eq!(ci.take(1, Slot::Operand(1)).unwrap()[0].raw, "(");
    assert_eq!(ci.position, 26);
}

#[test]
fn contract_search_preserves_the_first_brace_and_the_original_cursor_on_failure() {
    use column::Cursor;
    let input = format!("{}{{", "x ".repeat(4095));
    let ts = front::lex(&input).unwrap();
    let open = ts[4095].body;
    let mut full = Cursor { tokens: &ts, position: 0 };
    let mut prefix = full.defer(open).unwrap();
    assert_eq!(full.position, 4096);
    assert!(full.tokens.is_empty());
    assert!(full.defer(open).is_none());
    assert_eq!(full.position, 4096);
    assert!(prefix.defer(open).is_none());
    assert!(std::ptr::eq(prefix.tokens, &ts[..4095]));
    assert_eq!(prefix.position, 0);
    let mut last = Cursor { tokens: &ts[4095..], position: 4095 };
    let empty = last.defer(open).unwrap();
    assert!(empty.tokens.is_empty());
    assert_eq!((empty.position, last.position), (4095,4096));
}

#[test]
fn module_and_call_match_only_when_all_path_components_match() {
    use column::{Cursor, same_path};
    let ts = front::lex("module top::math::limits;").unwrap();
    let path = Cursor { tokens: &ts, position: 4089 }.enclosed_path(4096, true).unwrap();
    for (s, equal) in [("top::math::limits::f(",true), ("Top::math::limits::f(",false),
        ("top::matx::limits::f(",false), ("top::math::limitz::f(",false),
        ("top::math::f(",false), ("top::math::limits::more::f(",false)] {
        let call = front::lex(s).unwrap();
        let mut at = Cursor { tokens: &call, position: 4096 - call.len() };
        let value = at.enclosed_path(4096,false).unwrap();
        let Ok(column::Primary::Qualified("f", parsed)) =
            at.read_primary(None, false, false, false) else { panic!("expected a call for {s}") };
        assert!(std::ptr::eq(parsed,value));
        assert_eq!(at.position, 4096);
        assert!(at.tokens.is_empty());
        assert_eq!(same_path(path,value),equal,"{s}");
        assert_eq!(same_path(value,path),equal,"{s}");
    }
    assert!(same_path(&[], &[]));
    assert!(!same_path(path, &[]));
    assert!(!same_path(&[], path));
}

#[test]
fn generated_prefix_requests_only_in_range_items() {
    use column::prefix_request;
    let program = front::parse(include_str!("../bootstrap/expr.omega")).unwrap();
    let rule = program.iter().find(|f| f.name == "prefix").unwrap();
    let circuit = finite::encode(rule).unwrap();
    for (mode, left, right, at, reply, expected) in [
        (0, 0, 0, 0, 0, (0, 0)),
        (0, 0, 1, 0, 0, (1, 0)),
        (0, 1, 0, 0, 0, (2, 0)),
        (0, 2, 1, 0, 0, (3, 0)),
        (0, 2, 1, 0, 1, (2, 1)),
        (0, 2, 1, 0, 2, (1, 0)),
        (0, 2, 1, 0, 3, (2, 0)),
        (1, 2, 3, 0, 0, (1, 0)),
        (1, 2, 2, 0, 1, (3, 1)),
        (1, 2, 2, 1, 1, (0, 2)),
        (1, 2, 2, 1, 2, (1, 1)),
        (0, usize::MAX, usize::MAX, usize::MAX - 1, 1, (0, usize::MAX)),
    ] {
        let words = [mode, left as u64, right as u64, at as u64, reply];
        assert_eq!(prefix_request(mode, left, right, at, reply), expected);
        assert_eq!(circuit.observe(&words).unwrap(),
            (true, vec![expected.0, expected.1 as u64]));
    }
}

#[test]
fn terminal_lookahead_preserves_complete_names_and_witness_order() {
    let prefix = "result".repeat(512);
    let src = format!("module m::modulex; type U64x=U64;
        fn choose({prefix}a:U64x,{prefix}b:U64x)->U64x
            witness({prefix}a=3,{prefix}b=9) requires {prefix}a<=9 && {prefix}b<=9
            ensures result==select({prefix}a<={prefix}b,{prefix}b,{prefix}a)
            {{let select={prefix}a; let resultx={prefix}b;
              return select(select<=resultx,resultx,select);}}");
    let f = front::parse(&src).unwrap().remove(0);
    assert_eq!(f.witness, [3, 9]);
    for (input, value) in [([1, 2], 2), ([9, 7], 9)] {
        assert_eq!(native::interpret(&f, &input).unwrap(), (true, vec![value]));
    }
    let mismatch = src.replace(&format!("{prefix}a=3"), &format!("{prefix}b=3"));
    assert_eq!(front::parse(&mismatch).unwrap_err(),
               format!("PARSE_ERROR: expected {prefix}a, got \"{prefix}b\""));
    let source = "@instantiate(W=[8,16]) fn<const W:usize> copy(Wx:Nat[W])->Nat[W]
        witness(Wx=3) requires Wx<=7 ensures result==Wx {return Wx;}";
    let fs = front::parse(source).unwrap();
    assert_eq!(fs.len(), 2);
    for (f, max) in fs.iter().zip([255, 65535]) {
        assert!(f.requires.contains(&(front::Atom::Param(0), front::Atom::Const(max))));
    }
    assert_eq!(front::parse(&source.replace("Wx", "W")).unwrap_err(),
               "TYPE_ERROR: cannot shadow width parameter W (copy W=8)");
}

#[test]
fn terminal_rejections_preserve_eof_and_error_priority() {
    let bad_signature = "PARSE_ERROR: expected another parameter or a return type";
    for (src, error) in [
        ("fn f(result:U64", "PARSE_ERROR: invalid identifier result"),
        ("fn f(x:U64,x:U64)->(boolx", "TYPE_ERROR: duplicate parameter"),
        ("fn f(x:U64)- >U64", bad_signature),
        ("fn f(x:U64)->(boolean,U64)", bad_signature),
        ("fn f(x:U64)->(bool", bad_signature),
        ("fn f(x:U64)->(bool,U64", "PARSE_ERROR: expected ), got \"\""),
        ("fn f(x:U64)->U64 witnessx(x=0)", "PARSE_ERROR: expected requires, got \"witnessx\""),
        ("fn f(x:U64)->U64 witness(x=", "PARSE_ERROR: unexpected end of file"),
        ("fn f(x:Reg[1])->U64 witness(x=1)", "PARSE_ERROR: expected [, got \"1\""),
        ("fn f(x:U64)->U64 requires x< =1", "PARSE_ERROR: expected <=, got \"<\""),
        ("fn f(x:U64)->U64 requires x<=0 ensures result==x {returnx x;}",
            "PARSE_ERROR: expected return, got \"returnx\""),
    ] {
        assert_eq!(front::parse(src).unwrap_err(), error, "{src}");
    }
    assert_eq!(front::parse(&CLIPPED.replace("result.1", "result.10")).unwrap_err(),
               "TYPE_ERROR: use result for a single value or result.1 for a pair");
}

#[test]
fn operand_names_and_local_indices_use_complete_tokens() {
    let fs = front::parse(include_str!("../bootstrap/operand.omega")).unwrap();
    assert_eq!(native::render(&fs, true), include_str!("../src/generated_operand.rs"));
    let source = r#"
fn fold(x:U64)->U64 witness(x=3) requires x<=255 ensures result==x {return x;}
fn bytecode(x:U64)->U64 witness(x=2) requires x<=2 ensures result==byte(x,"AZ") {return byte(x,"AZ");}
fn select_item(x:U64)->U64 witness(x=1) requires x<=2 ensures result==select(x==2,fold(x),bytecode(x)) {
    let select=x;
    return select(select==2,fold(select),bytecode(select));
}
fn total(x:Reg[2])->U64 witness(x=[1,2]) requires forall i in 0..2 => x[i]<=2
    ensures result==fold(i in 0..2,n:U64=0=>n+x[i])
{ return fold(i in 0..2,n:U64=0=>n+x[i]); }
    "#;
    let fs = front::parse(source).unwrap();
    for (i, expected) in [(0, 65), (1, 90), (2, 2)] {
        assert_eq!(native::interpret(&fs[2], &[i]).unwrap(), (true, vec![expected]));
    }
    assert_eq!(native::interpret(&fs[3], &[1, 2]).unwrap(), (true, vec![3]));
    for name in ["select_more", "folded", "bytes", "result2", "select", "byte", "fold"] {
        let src = format!("fn f({name}:U64)->U64 requires {name}<=1 ensures result=={name} {{return {name};}}");
        let f = front::parse(&src).unwrap().remove(0);
        assert_eq!(native::interpret(&f, &[1]).unwrap(), (true, vec![1]));
    }
}

#[test]
fn name_and_subscript_resolution_request_only_the_next_source() {
    let declarations = front::parse(include_str!("../bootstrap/decl.omega")).unwrap();
    let operands = front::parse(include_str!("../bootstrap/operand.omega")).unwrap();
    let reference = declarations.iter().find(|f| f.name == "reference").unwrap();
    let index = operands.iter().find(|f| f.name == "index").unwrap();
    let name_circuit = finite::encode(reference).unwrap();
    let index_circuit = finite::encode(index).unwrap();
    for (input, output) in [
        ([1,0,0,0,0], [1,0,1]), // Suffix call consumes its opening parenthesis.
        ([0,1,1,0,0], [2,0,0]), // Expanded subscript bypasses name lookup.
        ([9,0,1,0,0], [3,0,0]), // An expanded word cannot be indexed again.
        ([0,1,0,0,0], [8,0,0]), // Ask about the accumulator first.
        ([0,1,0,2,0], [7,1,0]),
        ([0,1,0,1,0], [9,0,0]), // Ask the surrounding scope after a miss.
        ([0,1,0,1,2], [7,2,0]),
        ([0,1,0,1,1], [6,0,0]),
        ([9,0,0,1,2], [4,2,0]),
        ([0,0,0,1,1], [5,0,0]),
    ] {
        let expected = (true, output.to_vec());
        assert_eq!(native::interpret(reference, &input).unwrap(), expected);
        assert_eq!(name_circuit.observe(&input).unwrap(), expected);
    }
    for (reg, source, numeric, value, left, close, output) in [
        (0,0,0,0,0,0,[0,0,8,0]), // A scalar rejects before any lookup.
        (1,0,0,0,3,10,[13,0,8,2]),
        (1,7,0,0,3,10,[3,0,8,3]), // A named slot never requests a decimal.
        (1,7,0,0,3,21,[14,0,8,3]), // An admissible named slot requests the close.
        (1,2,0,0,3,10,[1,2,8,3]),
        (1,2,0,0,3,21,[14,2,8,3]),
        (1,6,0,0,1,0,[10,0,8,0]),
        (1,6,0,0,3,10,[12,0,8,2]), // The numeric read requests the key, not the close.
        (1,6,1,0,3,21,[6,0,8,0]), // An invalid number never requests the close.
        (1,6,2,3,3,21,[14,3,8,3]),
        (1,6,2,3,3,0,[8,3,8,0]),
        (1,6,2,3,3,10,[9,3,8,0]),
        (1,6,2,2,3,10,[1,2,8,3]),
    ] {
        let input = [reg,8,3,source,2,numeric,value,u64::MAX,0,64,1,1,0,0,left,0,close];
        let expected = (true, output.to_vec());
        assert_eq!(native::interpret(index, &input).unwrap(), expected);
        assert_eq!(index_circuit.observe(&input).unwrap(), expected);
    }
}

#[test]
fn operand_tail_rules_request_tokens_only_after_earlier_fields_pass() {
    let operand = front::parse(include_str!("../bootstrap/operand.omega")).unwrap();
    let terminal = front::parse(include_str!("../bootstrap/terminal.omega")).unwrap();
    let text = operand.iter().find(|f| f.name == "text_end").unwrap();
    let component = terminal.iter().find(|f| f.name == "component").unwrap();
    let text_circuit = finite::encode(text).unwrap();
    let component_circuit = finite::encode(component).unwrap();
    for (input, want) in [
        ([1,8,21,2,21], [0,0,0,0]),
        ([0,65,21,2,21], [0,0,0,0]),
        ([0,64,21,2,21], [32,1,0,2]),
        ([0,64,0,2,21], [8,0,0,0]),
        ([0,64,8,2,21], [33,2,0,3]),
        ([0,64,8,0,21], [31,0,0,0]),
        ([0,64,8,1,21], [34,3,0,4]),
        ([0,64,8,1,0], [5,0,2,0]),
        ([0,64,8,1,5], [1,3,0,0]),
    ] {
        assert_eq!(native::interpret(text,&input).unwrap(), (true,want.to_vec()));
        assert_eq!(text_circuit.observe(&input).unwrap(), (true,want.to_vec()));
    }
    for (stage,count,at,name,separator,opening,expected) in [
        (0,0,0,0,false,false,(6,0,0,0)),
        (0,5,2,2,true,true,(5,2,1,1)),
        (1,3,2,0,true,true,(0,0,0,1)),
        (1,3,2,2,true,true,(2,0,0,1)),
        (1,3,2,1,false,false,(4,0,0,1)),
        (1,4096,4094,1,false,false,(7,4095,2,4093)),
        (2,6,2,1,true,true,(1,4,0,1)),
        (2,4096,4094,1,false,true,(3,4096,0,4093)),
        (2,6,4,1,false,false,(4,6,0,3)),
    ] {
        assert_eq!(column::component_request(stage,count,at,name,separator,opening),expected);
        let input = [stage,count as u64,at as u64,name,separator as u64,opening as u64];
        let (action,slot,next,path) = expected;
        let want = [action,slot as u64,next,path as u64];
        assert_eq!(native::interpret(component,&input).unwrap(), (true,want.to_vec()));
        assert_eq!(component_circuit.observe(&input).unwrap(), (true,want.to_vec()));
    }
}

#[test]
fn subscript_bindings_keep_width_lane_and_previous_value_distinct() {
    let src = "@instantiate(B=[1,2]) fn<const B:usize> walk(p:Reg[3,B])->Nat[B]
    witness(p=[1,0,1]) requires forall i in 0..3 => p[i]<=1
    ensures result==fold(i in 0..3,s:Nat[B]=p[B]=>select(p[i]<=0,s,p[s]))
    {return fold(i in 0..3,s:Nat[B]=p[B]=>select(p[i]<=0,s,p[s]));}";
    let functions = front::parse(src).unwrap();
    assert_eq!(functions.len(), 2);
    for (f, width) in functions.iter().zip([1, 2]) {
        proof::validate(f).unwrap();
        let circuit = finite::encode(f).unwrap();
        for mask in 0u64..8 {
            let p = [mask & 1, (mask >> 1) & 1, mask >> 2];
            let mut state = p[width];
            for bit in p {
                if bit == 1 {
                    state = p[state as usize];
                }
            }
            let expected = (true, vec![state]);
            assert_eq!(native::interpret(f, &p).unwrap(), expected);
            assert_eq!(circuit.observe(&p).unwrap(), expected);
        }
    }
    for (bad, expected) in [
        ("p[s", "PARSE_ERROR: expected ], got \")\""),
        ("p[sx", "TYPE_ERROR: expected U64 literal"),
        ("p[i[0]]", "PARSE_ERROR: expected ], got \"[\""),
        ("p[B0]", "TYPE_ERROR: expected U64 literal"),
        ("s[0]", "TYPE_ERROR: indexing a scalar"),
    ] {
        let input = src.replace("p[s]", bad);
        assert_eq!(front::parse(&input).unwrap_err(), format!("{expected} (walk B=1)"), "{bad}");
    }
}

#[test]
fn fixed_named_and_folded_subscripts_select_their_own_slots() {
    let src = "fn extract(p:Reg[3,8],axis:Nat[8])->Reg[3,8]
        witness(p=[3,5,8],axis=1) requires axis<=2
        ensures result==[p[2],p[axis],p[1]]
        {let k=axis; return [p[002],p[k],fold(i in 0..2,s:Nat[8]=0=>p[i])];}";
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    for (axis, value) in [(0,3), (1,5), (2,8)] {
        let args = [3,5,8,axis];
        let expected = (true, vec![8,value,5]);
        assert_eq!(native::interpret(&f, &args).unwrap(), expected);
        assert_eq!(circuit.observe(&args).unwrap(), expected);
    }
    for (term, message) in [
        ("p[3", "PARSE_ERROR: expected ], got \",\""),
        ("p[3]", "TYPE_ERROR: index out of range"),
        ("p[18446744073709551616", "TYPE_ERROR: expected U64 literal"),
        ("p[p", "TYPE_ERROR: register lookup requires a single-word scalar index"),
    ] {
        assert_eq!(front::parse(&src.replace("p[k]", term)).unwrap_err(), message, "{term}");
    }
}

#[test]
fn local_register_and_axis_resolve_before_the_closing_bracket() {
    let src = "fn coord(p:Reg[3,8],axis:Nat[8])->Nat[8] witness(p=[3,5,8],axis=1)
        requires axis<=2 ensures result==p[axis] {let q=p; let k=axis; return q[k];}";
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    for (i, value) in [(0,3), (1,5), (2,8)] {
        let args = [3,5,8,i];
        let wanted = (true, vec![value]);
        assert_eq!(native::interpret(&f, &args).unwrap(), wanted);
        assert_eq!(circuit.observe(&args).unwrap(), wanted);
    }
    for (term, message) in [
        ("u[3", "TYPE_ERROR: unbound u"),
        ("k[99", "TYPE_ERROR: indexing a scalar"),
        ("q[q", "TYPE_ERROR: register lookup requires a single-word scalar index"),
        ("q[miss", "TYPE_ERROR: expected U64 literal"),
        ("q[3", "PARSE_ERROR: expected ], got \";\""),
        ("q[k+0]", "PARSE_ERROR: expected ], got \"+\""),
        ("q[3]", "TYPE_ERROR: index out of range"),
    ] {
        assert_eq!(front::parse(&src.replace("q[k]",term)).unwrap_err(), message, "{term}");
    }
}

#[test]
fn indexed_register_uses_the_explicit_select_chain_and_a_separate_bound() {
    use front::Atom::*;
    let src = "fn coordinate(p:Reg[3,8],axis:Nat[8])->Nat[8] witness(p=[3,5,8],axis=1)
        requires axis<=2 ensures result==p[axis] {return p[axis];}";
    let explicit = "select(axis<=0,p[0],select(axis<=1,p[1],p[2]))";
    let direct = front::parse(&src.replace("p[axis]", explicit)).unwrap().remove(0);
    for code in [src.to_owned(), src.replacen("p[axis]", explicit, 1),
        src.replace("return p[axis]", &format!("return {explicit}"))] {
        let f = front::parse(&code).unwrap().remove(0);
        assert_eq!(f.nodes, direct.nodes);
        assert_eq!(f.result, direct.result);
        assert_eq!(f.requires, direct.requires);
        assert_eq!(check_reason(&f, (Param(3),Const(2))), Some("register index"));
        proof::validate(&f).unwrap();
        let b = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
        for (i, want) in [255,0,17].into_iter().enumerate() {
            let args = [255,0,17,i as u64];
            let expected = (true, vec![want]);
            assert_eq!(native::interpret(&f, &args).unwrap(), expected);
            assert_eq!(b.observe(&args).unwrap(), expected);
        }
        assert!(b.observe(&[255,0,17,3]).is_err());
    }
    let wrong = front::parse(&src.replace("result==p[axis]", "result==p[1]")).unwrap();
    assert!(proof::validate(&wrong[0]).unwrap_err().contains("postcondition"));
}

#[test]
fn indexed_register_checks_unused_singletons_and_calls_without_filtering() {
    use front::Atom::*;
    for n in [1,3] {
        let src = format!("fn read(p:Reg[{n}],i:U64)->U64 witness(p=[{}],i=0)
            requires i<=0 ensures result==p[0] {{let unused=p[i]; return p[0];}}",
            vec!["5";n].join(","));
        let good = front::parse(&src).unwrap().remove(0);
        assert_eq!(good.nodes.len(), n-1);
        assert!(check_reason(&good, (Param(n),Const(n as u64-1))).is_some());
        proof::validate(&good).unwrap();
        let bad = front::parse(&src.replace("i<=0", "0<=i")).unwrap().remove(0);
        assert_eq!(bad.requires, [(Const(0),Param(n))]);
        assert!(proof::validate(&bad).unwrap_err().contains("register index"));
        for i in [n as u64, u64::MAX] {
            let mut args = vec![5;n];
            args.push(i);
            assert_eq!(native::interpret(&bad,&args).unwrap_err(), "INVALID_INPUT: register index");
            assert_eq!(circuit_flags(&bad,&args), (true,true,true));
        }
    }
    let src = "fn read(p:Reg[3],i:U64)->U64 witness(p=[3,5,8],i=0)
        requires i<=1 ensures result==p[i] {return p[i];}
        fn caller(j:U64,p:Reg[3])->U64 witness(j=1,p=[3,5,8])
        requires j<=1 ensures result==p[0] {let unused=read(p,j);return p[0];}";
    let f = front::parse(src).unwrap().remove(1);
    assert_eq!(check_reason(&f, (Param(0),Const(2))), Some("register index"));
    assert_eq!(check_reason(&f, (Param(0),Const(1))), Some("call precondition"));
    proof::validate(&f).unwrap();
    let bad = front::parse(&src.replace("j<=1","j<=2")).unwrap().remove(1);
    assert!(proof::validate(&bad).unwrap_err().contains("call precondition"));
}

#[test]
fn indexed_register_is_confined_to_the_checked_branch() {
    let src = "fn pick(p:Reg[2],i:U64)->(bool,U64) witness(p=[11,22],i=1)
        requires 0<=i
        ensures result.0==true ==> (i<=1 && result.1==p[i])
        ensures result.0==false ==> (exists k in 0..1 => 1<i) && result.1==p[0]
        {if i<=1 {return (true,p[i]);} else {return (false,p[0]);}}";
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc,&b.witness,&b.lrat).unwrap();
    for (i,want) in [(0,11),(1,22),(2,11),(u64::MAX,11)] {
        let args = [11,22,i];
        let expected = (i<=1,vec![want]);
        assert_eq!(b.observe(&args).unwrap(), expected);
        assert_eq!(native::interpret(&f,&args).unwrap(), expected);
    }
    let single = src.replace("Reg[2]","Reg[1]").replace("[11,22]","[11]");
    assert!(front::parse(&single.replace("result.1==p[i]", "result.1==p[result]"))
        .unwrap_err().contains("result.1"));
    for bad in [
        single.replace("0<=i","0<=p[i]"), single.replace("if i<=1","if p[i]<=1"),
        single.replace("false,p[0]","false,p[i]"), single.replace("result.1==p[0]","result.1==p[i]"),
        single.replace("1<i","1<p[i]"),
    ] {
        assert!(front::parse(&bad).unwrap_err().contains("checked expression"), "{bad}");
    }
}

#[test]
fn indexed_register_preserves_computed_indices_literals_and_all_lanes() {
    let src = "fn pick(x:Nat[8])->Nat[8] witness(x=1) requires x<=1
        ensures result==select(x+1<=0,3,select(x+1<=1,5,8))
        {let p=[3,5,8];let j=x+1;return p[j];}";
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    for (x,want) in [(0,5),(1,8)] {
        assert_eq!(native::interpret(&f,&[x]).unwrap(), (true,vec![want]));
    }
    let bad = front::parse(&src.replace("x<=1","x<=2")).unwrap().remove(0);
    assert!(proof::validate(&bad).unwrap_err().contains("register index"));
    assert_eq!(circuit_flags(&bad,&[2]), (true,true,true));
    assert!(front::parse(&src.replace("[3,5,8]","[256,5,8]")).unwrap_err().contains("literal exceeds"));
    let dead = front::parse("fn f(x:Nat[8])->Nat[8] witness(x=1) requires x<=255
        ensures result==x {let p=[x,x+1];let i=0;let dead=p[i];return x;}").unwrap().remove(0);
    assert!(proof::validate(&dead).unwrap_err().contains("bit width"));
    assert!(native::interpret(&dead,&[255]).is_err());
    for (ty,index) in [("Nat[65]","U64"),("Reg[2]","Reg[1]"),("Reg[2]","Nat[65]")] {
        let bad = format!("fn f(p:{ty},i:{index})->U64 requires 0<=p[0] ensures result==0 {{return p[i];}}");
        assert!(front::parse(&bad).unwrap_err().contains("single-word scalar"), "{bad}");
    }
    for bad in ["p[unknown]", "p[x+1]", "p[1+x]"] {
        assert!(front::parse(&src.replace("p[j]",bad)).is_err());
    }
}

#[test]
fn indexed_register_keeps_expanded_slots_and_visits_every_lane_at_capacity() {
    let src = "@instantiate(B=[1,2]) fn<const B:usize> slot(p:Reg[3,B])->Nat[B]
        witness(p=[0,1,0]) requires forall i in 0..3 => p[i]<=1
        ensures result==p[B] {return p[B];}";
    for (f, expected) in front::parse(src).unwrap().iter().zip([1,0]) {
        assert!(f.nodes.is_empty() && f.checks.is_empty());
        assert_eq!(native::interpret(f,&[0,1,0]).unwrap().1, [expected]);
    }
    let fold = "fn carry(p:Reg[3],x:U64)->U64 witness(p=[1,2,0],x=0)
        requires x<=2 && p[0]<=2 && p[1]<=2 && p[2]<=2
        ensures result==fold(i in 0..2,n:U64=x=>p[n])
        {return fold(i in 0..2,n:U64=x=>p[n]);}";
    let f = front::parse(fold).unwrap().remove(0);
    proof::validate(&f).unwrap();
    assert_eq!(native::interpret(&f,&[1,2,0,0]).unwrap().1,[2]);
    let src = format!("fn read(p:Reg[64],i:U64)->U64 witness(p=[{}],i=63)
        requires i<=63 ensures result==p[i] {{return p[i];}}", vec!["0";64].join(","));
    let f = front::parse(&src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    assert_eq!(f.nodes.len(),63);
    let mut args = (0..=64).collect::<Vec<u64>>();
    for i in 0..64 {
        args[64] = i;
        assert_eq!(native::interpret(&f,&args).unwrap().1,[i]);
    }
}

#[test]
fn operand_slots_distinguish_registers_and_wide_words() {
    for (ty, out, inputs) in [
        ("Reg[2,8]", "Nat[8]", [11, 255]),
        ("Nat[65]", "U64", [u64::MAX, 1]),
    ] {
        let src = format!("fn f(x:{ty})->{out} requires x[0]<=x[0] ensures result==x[1] {{return x[1];}}");
        let f = front::parse(&src).unwrap().remove(0);
        assert_eq!(native::interpret(&f, &inputs).unwrap(), (true, vec![inputs[1]]));
        for pos in [2, u64::MAX] {
            let bad = src.replace("x[1]", &format!("x[{pos}]"));
            assert_eq!(front::parse(&bad).unwrap_err(), "TYPE_ERROR: index out of range");
        }
        let bad = src.replace("return x[1]", "return x[2");
        assert_eq!(front::parse(&bad).unwrap_err(), "PARSE_ERROR: expected ], got \";\"");
    }
    let scalar = "fn f(x:U64)->U64 requires x<=1 ensures result==x {return x[0];}";
    assert_eq!(front::parse(scalar).unwrap_err(), "TYPE_ERROR: indexing a scalar");
}

#[test]
fn operand_shift_checks_amount_and_value_before_execution() {
    let template = "fn f(x:U64)->U64 requires x<=1 ensures result==E {return E;}";
    for (expr, expected) in [("1<<63", 1u64<<63), ("18446744073709551615<<0", u64::MAX)] {
        let f = front::parse(&template.replace('E', expr)).unwrap().remove(0);
        assert_eq!(native::interpret(&f, &[1]).unwrap(), (true, vec![expected]));
    }
    for expr in ["0<<64", "2<<63", "9223372036854775808<<1", "1<<18446744073709551615"] {
        assert_eq!(front::parse(&template.replace('E', expr)).unwrap_err(), "TYPE_ERROR: shift overflow");
    }
    for amount in 0..64u64 {
        let cap = u64::MAX >> amount;
        for value in [0, 1, cap / 2, cap] {
            let expected = ((value as u128) << amount) as u64;
            assert_eq!(column::shifted_literal(value, amount), Some(expected));
        }
        if amount != 0 {
            assert_eq!(column::shifted_literal(cap + 1, amount), None);
        }
    }
    for amount in [64, 65, u64::MAX] {
        assert_eq!(column::shifted_literal(0, amount), None);
        assert_eq!(column::shifted_literal(1, amount), None);
    }
}

#[test]
fn literal_requests_choose_only_the_needed_token_and_number_source() {
    let statements = front::parse(include_str!("../bootstrap/statement.omega")).unwrap();
    let literal = finite::encode(statements.iter().find(|f| f.name == "literal").unwrap()).unwrap();
    for (stage, span, count, source, expected) in [
        (0, 1, 1, 0, (3, 0, 1, 0)),
        (0, 3, 2, 0, (3, 0, 1, 0)),
        (1, 1, 4, 1, (1, 0, 0, 1)),
        (1, 3, 2, 2, (2, 0, 0, 0)),
        (1, 3, 2, 0, (0, 0, 0, 0)),
        (1, 3, 3, 1, (3, 2, 2, 0)),
        (1, 3, 6, 2, (3, 2, 2, 0)),
        (1, 3, 6, 0, (0, 0, 0, 0)),
        (2, 3, 3, 0, (0, 0, 0, 0)),
        (2, 3, 3, 1, (4, 0, 0, 3)),
        (2, 3, 3, 2, (4, 0, 0, 3)),
    ] {
        assert_eq!(column::literal_request(stage, span, count, source), expected);
        let (action, slot, next, consumed) = expected;
        assert_eq!(literal.observe(&[stage, span, count as u64, source]).unwrap(),
            (true, vec![action, slot as u64, next, consumed as u64]));
    }
    let declarations = front::parse(include_str!("../bootstrap/decl.omega")).unwrap();
    let number = finite::encode(declarations.iter().find(|f| f.name == "number").unwrap()).unwrap();
    for (stage, present, hit, value, expected) in [
        (0, false, false, 0, [4, 0]),
        (0, true, false, 0, [3, 0]),
        (1, true, true, 8, [2, 8]),
        (1, true, false, 8, [4, 0]),
        (2, true, true, 8, [1, 8]),
        (2, false, true, u64::MAX, [1, u64::MAX]),
        (2, false, false, 0, [0, 0]),
    ] {
        assert_eq!(column::number_request(stage, present, hit, value), expected);
        assert_eq!(column::resolution(false,expected[0]), match expected[0] {
            3 => 1, 4 => 2, _ => 0,
        });
        assert_eq!(number.observe(&[stage, present as u64, hit as u64, value]).unwrap(),
            (true, expected.to_vec()));
    }
}

#[test]
fn operand_calls_retain_unused_limb_steps_and_transitive_checks() {
    let source = "fn leaf(x:Nat[128])->U64 requires x[0]<=x[0] ensures result==0 {
        let discarded=x+1; return 0;
    }
    fn middle(x:Nat[128])->U64 requires x[0]<=x[0] ensures result==0 {return leaf(x);}
    fn outer(x:Nat[128])->U64 requires x[0]<=x[0] ensures result==0 {
        let unused=middle(x); return 0;
    }";
    let f = front::parse(source).unwrap().pop().unwrap();
    assert_eq!(native::interpret(&f, &[u64::MAX, 0]).unwrap(), (true, vec![0]));
    assert!(native::interpret(&f, &[u64::MAX; 2]).unwrap_err().contains("multiword overflow"));
    assert!(proof::validate(&f).is_err());
    assert!(finite::encode(&f).is_err());
    use column::Atom::*;
    let (args, temps) = ([Const(7)], [Param(3)]);
    assert_eq!(column::call_source(Param(0), &args, &temps), Some(Const(7)));
    assert_eq!(column::call_source(Temp(0), &args, &temps), Some(Param(3)));
    assert_eq!(column::call_source(Const(u64::MAX), &args, &temps), Some(Const(u64::MAX)));
    for bad in [Param(1), Temp(1), Temp(usize::MAX)] {
        assert_eq!(column::call_source(bad, &args, &temps), None);
    }
    assert!(column::check_room(4096, 4096));
    assert!(!column::check_room(4097, 4096));
}

#[test]
fn reflexive_call_uses_checked_units_for_the_substituted_word() {
    use column::Atom::Param;
    let source = "fn pick(x:U64,y:U64)->U64
        witness(x=0,y=1) requires x<=x
        ensures result==select(x<=y,y,x)
        {return select(x<=y,y,x);}
    fn nested(x:U64,y:U64)->U64
        witness(x=0,y=1) requires x<=x
        ensures result==pick(y,x)
        {return pick(y,x);}";
    let f = front::parse(source).unwrap().pop().unwrap();
    assert_eq!(check_reason(&f, (Param(1), Param(1))), Some("call precondition"));
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    assert_eq!(&b.ocirc[..4], b"OC01");
    assert_eq!(b.witness, [0u64.to_le_bytes(), 1u64.to_le_bytes()].concat());
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    let split = b.lrat.iter().position(|&x| x == b'\n').unwrap() + 1;
    assert!(omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat[split..]).is_err());
    for x in [0, 1, 1<<63, u64::MAX] {
        for y in [0, 1, 1<<63, u64::MAX] {
            let expected = (true, vec![x.max(y)]);
            assert_eq!(b.observe(&[x, y]).unwrap(), expected);
            assert_eq!(native::interpret(&f, &[x, y]).unwrap(), expected);
        }
    }
    let invalid = "fn ident(z:U64)->U64 witness(z=0) requires z<=0 ensures result==z {return z;}
    fn outer(x:U64,y:U64)->U64 witness(x=0,y=1) requires 0<=x ensures result==ident(y) {return ident(y);}";
    let bad = front::parse(invalid).unwrap().pop().unwrap();
    assert!(native::interpret(&bad, &[0, 1]).unwrap_err().contains("call precondition"));
    assert!(proof::validate(&bad).unwrap_err().contains("call precondition"));
    assert!(finite::encode(&bad).is_err());
}

#[test]
fn a_reflexive_call_rebinds_its_operand_and_goal_after_nand_substitution() {
    let source = "fn pick(x:U64,y:U64)->U64
        witness(x=0,y=1) requires x<=x
        ensures result==select(x<=y,y,x)
        {return select(x<=y,y,x);}
    fn nested(x:U64,y:U64)->U64
        witness(x=1,y=3) requires x<=127
        ensures result==pick(y,x+x)
        {let t=x+x; return pick(y,t);}";
    let f = front::parse(source).unwrap().pop().unwrap();
    assert_eq!(check_reason(&f,(column::Atom::Param(1),column::Atom::Param(1))),Some("call precondition"));
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    assert_eq!(b.substitution.as_ref().unwrap().sites,64);
    assert_public_images(&b);
    omegamm0_core::verify_finite(&b.ocirc,&b.witness,&b.lrat).unwrap();
    for x in [0,1,63,127] {
        for y in [0,2*x,2*x+1,u64::MAX] {
            let expected = (true,vec![(2*x).max(y)]);
            assert_eq!(b.observe(&[x,y]).unwrap(),expected);
            assert_eq!(native::interpret(&f,&[x,y]).unwrap(),expected);
        }
    }
}

#[test]
fn wiring_order_and_result_arms_agree_with_integers() {
    use column::{Atom::*, Node::Select};
    let rules = front::parse(include_str!("../bootstrap/wiring.omega")).unwrap();
    assert_eq!(native::render(&rules, true), include_str!("../src/generated_wiring.rs"));
    let src = "fn pick(x:Nat[128],y:Nat[128])->Nat[128]
        witness(x=[0,1],y=[18446744073709551615,0]) requires x[0]<=x[0]
        ensures result==select(x<=y,y,x)
        {return select(x<=y,y,x);}
    fn classify(x:Nat[128],y:Nat[128])->U64
        witness(x=[0,1],y=[18446744073709551615,0]) requires x[0]<=x[0]
        ensures result==select(x==y,7,select(x<=y,11,13))
        {return select(x==y,7,select(x<=y,11,13));}
    fn nested(x:Nat[128],y:Nat[128])->Nat[128]
        witness(x=[0,1],y=[18446744073709551615,0]) requires x[0]<=x[0]
        ensures result==pick(y,x)
        {let unused=pick(y,x); return pick(y,x);}";
    let fs = front::parse(src).unwrap();
    assert_eq!(fs[0].nodes, [
        Select { left: Param(0), right: Param(2), yes: Const(1), no: Const(0) },
        Select { left: Param(3), right: Param(1), yes: Temp(0), no: Const(1) },
        Select { left: Param(1), right: Param(3), yes: Temp(1), no: Const(0) },
        Select { left: Const(1), right: Temp(2), yes: Param(2), no: Param(0) },
        Select { left: Const(1), right: Temp(2), yes: Param(3), no: Param(1) },
    ]);
    assert_eq!(fs[2].nodes.len(), 5);
    assert_eq!(check_reason(&fs[2], (Param(2), Param(2))), Some("call precondition"));
    assert_eq!(fs[2].nodes[0], Select { left: Param(2), right: Param(0), yes: Const(1), no: Const(0) });
    for (k, f) in fs.iter().enumerate() {
        proof::validate(f).unwrap();
        let circuit = finite::encode(f).unwrap();
        omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
        for x in [0u128, 1, (1<<64)-1, 1<<64, (1<<64)+1, u128::MAX] {
            for y in [0u128, 1, (1<<64)-1, 1<<64, (1<<64)+1, u128::MAX] {
                let input = [x as u64, (x>>64) as u64, y as u64, (y>>64) as u64];
                let max = x.max(y);
                let words = if k == 1 {
                    vec![if x == y { 7 } else if x < y { 11 } else { 13 }]
                } else {
                    vec![max as u64, (max>>64) as u64]
                };
                let expected = (true, words);
                assert_eq!(native::interpret(f, &input).unwrap(), expected);
                assert_eq!(circuit.observe(&input).unwrap(), expected);
            }
        }
    }
}

#[test]
fn wiring_substitution_reads_only_live_slots_in_original_order() {
    use column::{Atom::*, Node::*, Op::*};
    let args = [Const(8), Param(0)];
    let temps = [Temp(7)];
    for op in [Add, Sub] {
        assert_eq!(column::inline_node(Binary(op, Param(1), Param(0)), &args, &[]),
            Some(Binary(op, Param(0), Const(8))));
        for high in [false, true] {
            let node = Limb { op, x: Param(1), y: Param(0), carry: Temp(0), high };
            assert_eq!(column::inline_node(node, &args, &temps),
                Some(Limb { op, x: Param(0), y: Const(8), carry: Temp(7), high }));
            assert_eq!(column::inline_node(node, &args, &[]), None);
            assert_eq!(node.input_borrow(), op == Sub && high);
        }
    }
    let literals = Binary(Add, Const(2), Const(1));
    assert_eq!(column::inline_node(literals, &[], &[]), Some(literals));
    assert_eq!(column::inline_node(Select { left: Param(0), right: Param(1), yes: Temp(0), no: Temp(1) },
                                    &args, &temps), None);
    let f = front::parse(&byte_rule(r#""AZ""#)).unwrap().remove(0);
    assert_eq!(f.nodes, [
        Select { left: Param(0), right: Const(1), yes: Const(90), no: Const(0) },
        Select { left: Param(0), right: Const(0), yes: Const(65), no: Temp(0) },
    ]);
}

#[test]
fn swapped_call_binds_the_comparison_and_both_arms_in_both_tracks() {
    use column::{Atom::Param, Cell, Node::Select, Op::*};
    let src = "fn smaller(a:U64,b:U64)->U64 witness(a=1,b=2)
        requires a<=9 && b<=9 ensures result==select(a<=b,a,b)
        { return select(a<=b,a,b); }
        fn pair(x:U64,y:U64)->U64 witness(x=3,y=7)
        requires x<=9 && y<=9 ensures result==select(y<=x,y,x)
        { return smaller(y,x); }";
    let f = front::parse(src).unwrap().pop().unwrap();
    assert_eq!(f.nodes, [Select { left: Param(1), right: Param(0), yes: Param(1), no: Param(0) }]);
    proof::validate(&f).unwrap();
    let trace = column::trace_nodes(&f.nodes, 0);
    let circuit = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
    for x in 0..=9 {
        for y in 0..=9 {
            let v = x.min(y);
            let (mut words, mut cells) = (Vec::new(), Vec::new());
            trace[0].trace(&[x,y], &mut words, &mut cells).unwrap();
            assert_eq!(words, [v]);
            assert_eq!(cells, [Cell { op: Sub, x, y }, Cell { op: Add, x: v, y: 0 }]);
            assert_eq!(native::interpret(&f, &[x,y]).unwrap(), (true, vec![v]));
            assert_eq!(circuit.observe(&[x,y]).unwrap(), (true, vec![v]));
        }
    }
}

#[test]
fn wiring_rejects_computation_without_a_branch_path() {
    let arithmetic = CLIPPED.replace("return (false,0)", "let ignored=x+1; return (false,0)");
    assert_eq!(front::parse(&arithmetic).unwrap_err(), "PROOF_GAP: fallback arithmetic has no execution path");
    let reused = CLIPPED.replace("return (false,0)", "let ignored=x-y; return (false,0)");
    assert_eq!(front::parse(&reused).unwrap_err(), "PROOF_GAP: fallback arithmetic has no execution path");
    let guard = CLIPPED.replace("if x>=y", "if x+1>=y");
    assert_eq!(front::parse(&guard).unwrap_err(), "PROOF_GAP: computed predicate operand");
    let misplaced = CLIPPED.replace("result.1==0", "result.1==x-y");
    assert_eq!(front::parse(&misplaced).unwrap_err(), "PROOF_GAP: fallback contract requires inputs or constants");
    assert!(!column::fallback_source(column::Atom::Temp(0)));
    assert!(column::fallback_source(column::Atom::Const(0)));
}

#[test]
fn expression_returns_the_same_sources_through_parentheses_and_register_close() {
    use front::Atom::{Const, Param, Temp};
    let src = "fn keep(p:Reg[3,8])->Reg[3,8] requires p[2]<=254 ensures result==p {return ((p));}
        fn mix(p:Reg[3,8])->Reg[5,8] witness(p=[7,7,11]) requires p[2]<=254
        ensures result==[0,p[2]+1,p[0],p[1],p[0]]
        {let q=((keep((p)))); return (([0,((q[2]+1)),(q[0]),q[1],q[0]]));}";
    let f = front::parse(src).unwrap().pop().unwrap();
    assert_eq!((f.output.reg, f.output.bits, f.output.slots), (true, 8, 5));
    // Equal witness words must still refer to different parameters.
    assert_eq!(f.result, [Const(0), Temp(0), Param(0), Param(1), Param(0)]);
    proof::validate(&f).unwrap();
    for (input, expected) in [
        ([7,7,11], [0,12,7,7,7]),
        ([5,3,254], [0,255,5,3,5]),
    ] {
        assert_eq!(native::interpret(&f, &input).unwrap(), (true, expected.to_vec()));
    }
}

#[test]
fn expression_control_routes_actual_fetch_and_reduction_replies() {
    use column::expression_control;
    let rules = front::parse(include_str!("../bootstrap/control.omega")).unwrap();
    assert_eq!(native::render(&rules, true), include_str!("../src/generated_control.rs"));
    for code in 0..=20 {
        let initial = match code {
            20 => [1,1],
            1 => [3,0],
            _ => [2,2],
        };
        assert_eq!(expression_control(0,code),initial);
        let fetch = match code {
            0 | 1 => 4,
            7 => 5,
            2 => 6,
            _ => 0,
        };
        let reduced = match code {
            0 => 7,
            1 | 4 => 4,
            2 | 3 => 6,
            5 => 8,
            6 => 9,
            _ => 0,
        };
        assert_eq!(expression_control(1,code),[fetch,0]);
        assert_eq!(expression_control(2,code),[reduced,0]);
    }
}

#[test]
fn expression_reduction_owns_only_its_separators() {
    use column::{Cursor, Child::*, Op};
    for text in ["+", "-", ")", "<=", "==", ",", "=>", "(", "select", "1", "B", "[", "]", ";", ""] {
        let source = if text.is_empty() { String::new() } else { format!("{text} rest") };
        let tokens = front::lex(&source).unwrap();
        let c = Cursor { tokens: &tokens, position: 4096 - tokens.len() };
        for state in 1..=14 {
            for flags in 0..8 {
                let (reg, pending, ready) =
                    (flags & 1 != 0, flags & 2 != 0, flags & 4 != 0);
                let expected = match (text, state) {
                    _ if !ready => (Fetch, 0),
                    _ if pending => (Apply, 0),
                    ("+", _) => (Extend(Op::Add), 1),
                    ("-", _) => (Extend(Op::Sub), 1),
                    (_, 1) => (Return, 0),
                    (")", 2) => (Resume, 1),
                    ("<=" | "==", 3) | (",", 4 | 12) if reg => (InvalidComparison, 1),
                    ("<=", 3) => (Save(4), 1),
                    ("==", 3) => (Save(12), 1),
                    (",", 4 | 5 | 12 | 13) => (Save(state + 1), 1),
                    (")", 6) => (Select(false), 1),
                    (")", 14) => (Select(true), 1),
                    (_, 7) => (Lane, 0),
                    (_, 8) => (Byte, 0),
                    (_, 9) => (Argument, 0),
                    (_, 10) => (Start, 0),
                    (_, 11) => (Update, 0),
                    _ => (Reject, 0),
                };
                let plan = c.reduction(state,reg,pending,ready);
                assert_eq!((plan.action,plan.consume), expected,
                    "{text:?} in state {state}, flags {flags}");
                assert_eq!(plan.next, c.position + expected.1);
                for reply in 0..=3 {
                    for copy in 0..=2 {
                        let expected = match (expected.0,reply,copy) {
                            (Resume, _, _) | (Lane, 2, _) => (1,1),
                            (Select(_) | Byte, _, _) | (Argument, 2, _) => (2,1),
                            (Apply, _, _) => (3,0),
                            (Start | Update, 2, _) => (4,2),
                            (Start | Update, _, 0) => (6,0),
                            (Start | Update, _, _) => (5,0),
                            _ => (0,0),
                        };
                        assert_eq!(plan.continuation(reply,copy), expected,
                            "{text:?} in state {state}, flags {flags}, reply {reply}, copy {copy}");
                    }
                }
            }
        }
    }
}

#[test]
fn closing_a_lookup_inside_a_fold_preserves_the_call_and_its_register() {
    let src = r#"fn lanes(q:Reg[2],m:U64)->Reg[3]
        witness(q=[1,2],m=3) requires 0<=m
        ensures result==[q[0],m,q[1]]
        { return [q[0],m,q[1]]; }
        fn nested(i:U64)->Reg[3]
        witness(i=1) requires i<=1
        ensures result==[select(i==0,20-(7-3)-2,8),fold(k in 0..3,n:U64=0=>n+byte(k,"ABC")),i+1]
        { return lanes([select(i==0,20-(7-3)-2,8),i+1],fold(k in 0..3,n:U64=0=>n+byte(k,"ABC"))); }"#;
    let f = front::parse(src).unwrap().remove(1);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    for (i, first) in [(0, 14), (1, 8)] {
        let expected = (true, vec![first, 65 + 66 + 67, i + 1]);
        assert_eq!(native::interpret(&f, &[i]).unwrap(), expected);
        assert_eq!(circuit.observe(&[i]).unwrap(), expected);
    }
    let leaked = src.replace("i+1],fold", "k+1],fold");
    assert_eq!(front::parse(&leaked).unwrap_err(), "TYPE_ERROR: unbound k");
}


#[test]
fn fetched_values_and_requests_keep_their_own_sources() {
    let src = "fn identity(x:Nat[8])->Nat[8] witness(x=6)
        requires x<=15 ensures result==x {return x;}
        fn operands(v:Reg[2,8],i:Nat[8])->Reg[5,8] witness(v=[1,2],i=1)
        requires i<=1 && v[0]<=15 && v[1]<=15
        ensures result==[7,v[1],v[i],fold(k in 0..2,a:Nat[8]=0=>a+v[k]),v[0]]
        {let q=identity(v[0]); return [7,v[1],v[i],fold(k in 0..2,a:Nat[8]=0=>a+v[k]),q];}";
    let f = front::parse(src).unwrap().pop().unwrap();
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    for a in 0..=15 {
        for b in 0..=15 {
            for (axis, chosen) in [(0, a), (1, b)] {
                let input = [a, b, axis];
                let expected = (true, vec![7, b, chosen, a + b, a]);
                assert_eq!(native::interpret(&f, &input).unwrap(), expected);
                assert_eq!(circuit.observe(&input).unwrap(), expected);
            }
        }
    }
    for input in [[1,2,2], [16,2,0], [1,16,1]] {
        assert!(native::interpret(&f, &input).is_err());
        assert!(circuit.observe(&input).is_err());
    }
}

#[test]
fn nested_operands_restore_pending_arithmetic_and_each_selection() {
    let term = "[x-(7-3)-2, x-7-3-2, x-select(x==20,7-(4-1),select(x<=22,5,6))-2]";
    let src = format!("fn nested(x:U64)->Reg[3] witness(x=20) requires 20<=x && x<=23
        ensures result=={term} {{ return {term}; }}");
    let f = front::parse(&src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    for (x, last) in [(20,14), (21,14), (22,15), (23,15)] {
        assert_eq!(native::interpret(&f, &[x]).unwrap().1, [x-6, x-12, last]);
    }
    let pick = "select(select(x==20,1,2)==select(x<=21,1,2),[x,1],[2,x])";
    let src = src.replace(term, pick).replace("Reg[3]", "Reg[2]");
    let f = front::parse(&src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    for (x, answer) in [(20,[20,1]), (21,[2,21]), (22,[22,1])] {
        assert_eq!(native::interpret(&f, &[x]).unwrap().1, answer);
    }
}

#[test]
fn resume_register_after_nested_comparisons_and_byte_lookup() {
    let expr = r#"[x,30-(select(x==1,7-(4-1),select(x<=2,5,6)))-2,byte(x,"ABCD")]"#;
    let src = format!("fn mixed(x:U64)->Reg[3] witness(x=1) requires x<=3
        ensures result=={expr} {{ return {expr}; }}");
    let f = front::parse(&src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let cert = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
    for (x, middle) in [(0,23), (1,24), (2,23), (3,22)] {
        let expected = [x, middle, 65+x];
        assert_eq!(native::interpret(&f, &[x]).unwrap().1, expected);
        assert_eq!(cert.observe(&[x]).unwrap().1, expected);
    }
    for (bad, message) in [
        ("[x]", "TYPE_ERROR: incompatible lane types"),
        ("(4-1]", "PARSE_ERROR: unexpected \"]\" in expression"),
    ] {
        assert_eq!(front::parse(&src.replace("(4-1)", bad)).unwrap_err(), message);
    }
}

#[test]
fn nested_selection_preserves_saved_operands_and_register_order() {
    let term = "select(select(x==1,1,2)<=select(x==0,0,1),[x,2],[3,select(x==2,1,x)])";
    let src = format!("fn nest(x:U64)->Reg[2] witness(x=1) requires x<=3
        ensures result=={term} {{ return {term}; }}");
    let f = front::parse(&src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let cert = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
    for (x, expected) in [(0,[3,0]), (1,[1,2]), (2,[3,1]), (3,[3,3])] {
        assert_eq!(native::interpret(&f, &[x]).unwrap().1, expected);
        assert_eq!(cert.observe(&[x]).unwrap().1, expected);
    }
}

#[test]
fn child_errors_precede_later_operands_only_after_their_delimiter() {
    for (term, error) in [
        ("select([x]<=unknown,x,x)", "TYPE_ERROR: select requires scalar operands"),
        ("select(x<=[x],unknown,x)", "TYPE_ERROR: select requires scalar operands"),
        ("select([x],unknown,x)", "PARSE_ERROR: unexpected \",\" in expression"),
        ("select(x<=[x])", "PARSE_ERROR: unexpected \")\" in expression"),
        ("[x,[x],unknown]", "TYPE_ERROR: register lanes must be single-word scalars"),
    ] {
        let src = format!("fn f(x:U64)->U64 witness(x=1) requires x<=1
            ensures result==x {{ return {term}; }}");
        assert_eq!(front::parse(&src).unwrap_err(), error, "{term}");
    }
}

#[test]
fn infix_left_association_restarts_each_wide_chain() {
    let source = "fn delta(x:Nat[65],y:Nat[65])->Nat[65]
        witness(x=[0,1],y=[1,0]) requires x>=y
        ensures result==(x-y)+y { return x-y+y; }";
    let f = front::parse(source).unwrap().remove(0);
    let max = (1u128 << 65) - 1;
    for x in [0, 1, 1 << 64, max] {
        for y in [0, 1, (1 << 64)-1, 1 << 64, max] {
            let input = [x as u64, (x >> 64) as u64, y as u64, (y >> 64) as u64];
            let result = native::interpret(&f, &input);
            if y > x {
                assert!(result.is_err());
            } else {
                assert_eq!(result.unwrap().1, input[..2]);
            }
        }
    }
}

#[test]
fn generated_expression_parsing() {
    let program = "fn calc(a:U64,b:U64)->U64 witness(a=3,b=2) requires a<=9 && b<=4
        ensures result==E { return E; }";
    let expr = "select((a+b)==(1<<2), select(a<=b,b,a), a+b-b)";
    let f = front::parse(&program.replace('E', expr)).unwrap().remove(0);
    proof::validate(&f).unwrap();
    for a in 0..=9 {
        for b in 0..=4 {
            let expected = if a + b == 4 { a.max(b) } else { a };
            assert_eq!(native::interpret(&f, &[a, b]).unwrap().1, [expected]);
        }
    }
    for bad in [
        "(a+)",
        "(a+b",
        "select(a,b,a)",
        "select(a==b,b)",
        "select(a==b,b,a,a)",
        "a++b",
        "a<<2",
    ] {
        assert!(front::parse(&program.replace('E', bad)).is_err(), "{bad}");
    }
    for expr in ["a+b", "b+a", "select(a<=b,a,a)", "select(a<=a,b,b)"] {
        let src =
            "fn mix(a:U64,b:Reg[1])->U64 requires a<=1 && b[0]<=1 ensures result==a {return E;}";
        assert!(
            front::parse(&src.replace('E', expr))
                .unwrap_err()
                .contains("TYPE_ERROR"),
            "{expr}"
        );
    }
}

#[test]
fn expression_table_and_type_boundaries() {
    let expr = front::parse(include_str!("../bootstrap/expr.omega")).unwrap();
    assert_eq!(
        native::render(&expr, true),
        include_str!("../src/generated_expr.rs")
    );
    for mark in 0..=20 {
        for kind in 0..=3 {
            for next in 0..=20 {
                let expected = match mark {
                    1 => 3,
                    2 if next == 1 => 4,
                    2 => 1,
                    3..=8 => 0,
                    9 => 12,
                    _ if matches!(kind, 1 | 2) => kind,
                    _ => 0,
                };
                let read = |width| column::generated_vocabulary::omega_opening([
                    mark, kind, width, next, 0, 0, 0, 0, 0, 0,
                ]).1;
                let row = match (expected, mark, next) {
                    (1, 13, 1) => [6, 2],
                    (1, 14, 15) => [10, 3],
                    (2, _, 11) => [2, 3],
                    (4, _, _) => [4, 2],
                    _ => [expected, 1],
                };
                assert_eq!(read(0), row);
                assert_eq!(read(1), [2, if next == 11 { 3 } else { 1 }]);
            }
        }
    }

    for left in 0..=65 {
        for right in 0..=65 {
            for lreg in [false, true] {
                for rreg in [false, true] {
                    for scalar in [false, true] {
                        let allowed = match (lreg, rreg) {
                            (false, false) => true,
                            (true, true) => !scalar,
                            _ => false,
                        };
                        let expected = allowed && (1..=64).contains(&left) && left == right;
                        assert_eq!(
                            column::same_shape(lreg, left, rreg, right, scalar),
                            expected
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn qualified_call_distinguishes_the_last_word_after_a_shared_prefix() {
    let src = "module m::a;
        fn split(x:U64,x0:U64)->Reg[2] witness(x=01,x0=00)
        requires x<=1 && x0<=1
        ensures result==[select(x<=x0,7,0),select(x<=x0,7,18446744073709551615)]
        { return [select(x<=x0,7,00),select(x<=x0,7,018446744073709551615)]; }
        module m::a0;
        fn read(x:U64,x0:U64)->Reg[2] witness(x=1,x0=0)
        requires x<=1 && x0<=1
        ensures result==[select(x<=x0,7,0),select(x<=x0,7,18446744073709551615)]
        { return m::a::split(x,x0); }";
    let fs = front::parse(src).unwrap();
    assert_eq!(fs.len(), 2);
    for f in &fs {
        proof::validate(f).unwrap();
        assert_eq!(f.nodes.len(), 2);
        let a = f.nodes[0].lookup_key();
        let b = f.nodes[1].lookup_key();
        assert_eq!(a[..8], b[..8]);
        assert_eq!([a[8], b[8]], [0, u64::MAX]);
        let circuit = finite::encode(f).unwrap();
        omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
        for x in 0..=1 {
            for y in 0..=1 {
                let expected = if x <= y { vec![7, 7] } else { vec![0, u64::MAX] };
                assert_eq!(native::interpret(f, &[x, y]).unwrap().1, expected);
                assert_eq!(circuit.observe(&[x, y]).unwrap(), (true, expected));
            }
        }
    }
    for (from, to, reason) in [
        ("::a::split", "::a0::split", "no earlier function"),
        ("::a::split", "::a::a::split", "no earlier function"),
        ("018446744073709551615", "018446744073709551616", "U64 literal"),
        ("x0=00", "x=00", "expected x0, got \"x\""),
    ] {
        let err = front::parse(&src.replace(from, to)).unwrap_err();
        assert!(err.contains(reason), "{err}");
    }
}

#[test]
fn ssa_directory_compares_all_fields_and_preserves_the_first_slot() {
    use std::collections::BTreeMap;
    let mut directory = column::node_index();
    let mut expected = BTreeMap::new();
    let base = [1u64; 9];
    for pass in 0..2 {
        for i in (0..9).rev() {
            for v in [u64::MAX, 2, 0, 1, 1 << 63] {
                let mut key = base;
                key[i] = v;
                let slot = pass * 100 + i * 5 + (v % 5) as usize;
                assert_eq!(directory.get(&key), expected.get(&key).copied());
                assert_eq!(directory.first(key, slot), *expected.entry(key).or_insert(slot));
            }
        }
    }
    for (key, slot) in expected {
        assert_eq!(directory.get(&key), Some(slot));
    }
}

#[test]
fn ssa_binding_keeps_existing_checks_and_projected_sources_at_capacity() {
    use column::{Atom::*, Node::*, Op::Add, WordCache};
    let mut index = column::node_index();
    let mut views = column::projections();
    let mut nodes = Vec::new();
    let mut cache = WordCache::Off;
    let add = Binary(Add, Param(0), Const(1));
    let key = Some((Temp(0),Const(255)));
    assert_eq!(index.bind_ssa(&mut nodes,add,4095,0,&mut cache,&views,false,Some(8)),Some((Temp(0),key)));
    let flip = Binary(Add, Const(1), Param(0));
    assert_eq!(index.bind_ssa(&mut nodes,flip,4095,1,&mut cache,&views,false,Some(8)),Some((Temp(0),key)));
    let miss = Binary(Add, Param(1), Const(1));
    assert_eq!(index.bind_ssa(&mut nodes,miss,4095,1,&mut cache,&views,false,Some(8)),None);
    assert_eq!(nodes,[add]);

    let mut index = column::node_index();
    let mut nodes = Vec::new();
    let choose = |left| Select { left, right: Param(1), yes: Param(0), no: Const(0) };
    let plus = Binary(Add, Param(0), Const(0));
    let minus = Binary(column::Op::Sub, Param(0), Const(0));
    for (i,n) in [plus,minus,choose(Temp(0))].into_iter().enumerate() {
        assert_eq!(index.bind_ssa(&mut nodes,n,4093,0,&mut cache,&views,false,None),Some((Temp(i),None)));
    }
    let query = choose(Temp(1));
    assert_eq!(index.bind_ssa(&mut nodes,query,4093,3,&mut cache,&views,true,None),None);
    views.remember(0,1);
    assert_eq!(index.bind_ssa(&mut nodes,query,4093,3,&mut cache,&views,false,None),None);
    assert_eq!(index.bind_ssa(&mut nodes,query,4093,3,&mut cache,&views,true,None),Some((Temp(2),None)));
    assert_eq!(nodes,[plus,minus,choose(Temp(0))]);
}

#[test]
fn ssa_directory_rolls_back_only_the_temporary_suffix() {
    use column::{Atom::*, Intern::*, WordCache, Node::Binary, Op::Add};
    let mut index = column::node_index();
    let mut nodes = Vec::new();
    let item = |i: usize| Binary(Add, Param(1), Const((i * 4079 % 4096) as u64));
    for i in 0..4096 {
        let node = item(i);
        assert_eq!(index.record(&mut nodes, node, 0, 0, &mut WordCache::Off), Append(i));
    }
    for i in 0..4096 {
        let flipped = Binary(Add, Const((i * 4079 % 4096) as u64), Param(1));
        assert_eq!(index.record(&mut nodes, flipped, 0, 4096, &mut WordCache::Pending), Reuse(i));
        assert_eq!(nodes[i], item(i));
    }
    let other = Binary(Add, Const(1), Param(0));
    assert_eq!(index.record(&mut nodes, other, 0, 4096, &mut WordCache::Off), Full);
    for keep in [4096, 2047, 1, 0] {
        index.rewind(&mut nodes,keep);
        for i in 0..4096 {
            assert_eq!(index.get(&item(i).lookup_key()), (i < keep).then_some(i));
        }
    }
    let mut cache = WordCache::Pending;
    assert_eq!(index.record(&mut nodes, other, 0, 0, &mut cache), Append(0));
    assert!(matches!(cache, WordCache::Ready(_)));
    assert_eq!(index.get(&item(0).lookup_key()), None);
    assert_eq!(index.get(&other.lookup_key()), Some(0));
}

#[test]
fn ssa_intern_accounts_for_the_preceding_functions_at_every_split() {
    use column::{Atom::*, Intern::*, WordCache, Node, Op};
    let next = Node::Binary(Op::Sub, Param(0), Const(1));
    let mut nodes = Vec::new();
    let mut index = column::node_index();
    for i in 0..4096 {
        let node = Node::Binary(Op::Add, Param(0), Const(i as u64));
        assert_eq!(index.record(&mut nodes,node,0,0,&mut WordCache::Off), Append(i));
    }
    for base in 0..=4096 {
        let n = nodes.len();
        assert_eq!(base + n, 4096);
        assert_eq!(index.record(&mut nodes,next,base,n,&mut WordCache::Off), Full);
        let mut cache = WordCache::Pending;
        assert_eq!(index.record(&mut nodes,next,base,n,&mut cache), Full);
        assert!(matches!(cache, WordCache::Ready(_)));
        if n == 0 { break; }
        let prior = nodes[n-1];
        assert_eq!(index.record(&mut nodes,prior,base,n,&mut WordCache::Pending), Reuse(n-1));
        assert_eq!(nodes.len(), n);
        index.rewind(&mut nodes,n-1);
        assert_eq!(index.get(&prior.lookup_key()), None);
        assert_eq!(index.record(&mut nodes,next,base,0,&mut WordCache::Off), Append(n-1));
        assert_eq!(nodes[n-1], next);
        index.rewind(&mut nodes,n-1);
        assert_eq!(index.get(&next.lookup_key()), None);
    }
}

#[test]
fn ssa_binding_checks_materialized_slots_and_preserves_borrowed_sources() {
    use column::{Atom::*, Intern::*};
    for width in (0..=4096u16).map(Some).chain([None]) {
        assert_eq!(Full.binding(width), None);
        for a in [Const(0), Const(u64::MAX), Param(0), Param(4095), Temp(0), Temp(4095)] {
            assert_eq!(Source(a).binding(width), Some((a, None)));
        }
        for i in [0, 1, 4095] {
            let limit = width.filter(|&bits| bits < 64).map(|bits| (Temp(i), Const((1u64 << bits) - 1)));
            for action in [Reuse(i), Append(i)] {
                assert_eq!(action.binding(width), Some((Temp(i), limit)));
            }
        }
    }
}

#[test]
fn ssa_equation_reads_only_frozen_distinct_contract_sources() {
    use column::{Atom::*, Intern::Append, WordCache, Node::Binary, Op::*};
    let mut idx = column::node_index();
    let mut nodes = Vec::new();
    let mut views = column::projections();
    let first = Binary(Add, Param(0), Const(0));
    assert_eq!(idx.record(&mut nodes, first, 4095, 0, &mut WordCache::Off), Append(0));
    let pair = (Temp(0), Param(0));
    for (mode, equal) in [(false, false), (true, true), (true, false)] {
        let mut cache = if mode { WordCache::Pending } else { WordCache::Off };
        let input = if equal { (Temp(0), Temp(0)) } else { pair };
        let eq = idx.equation(&mut nodes, 1, &mut cache, &views, 0, input, false);
        assert_eq!(eq.0 == eq.1, mode);
        if !mode { assert_eq!(eq, pair); }
        assert_eq!(matches!(cache, WordCache::Ready(_)), mode && !equal);
        assert_eq!(nodes, [first]);
    }
    let second = Binary(Sub, Param(0), Const(0));
    assert_eq!(idx.record(&mut nodes, second, 4094, 1, &mut WordCache::Off), Append(1));
    views.remember(0, 1);
    for mut cache in [WordCache::Off, WordCache::Pending] {
        let before = matches!(cache, WordCache::Pending);
        let eq = idx.equation(&mut nodes, 2, &mut cache, &views, 0, (Temp(0), Temp(1)), false);
        assert_eq!(eq, (Temp(0), Temp(0)));
        assert_eq!(matches!(cache, WordCache::Pending), before);
    }
    let unrelated = (Param(1), Temp(1));
    let mut cache = WordCache::Pending;
    assert_eq!(idx.equation(&mut nodes, 1, &mut cache, &views, 0, unrelated, false), unrelated);
    assert!(matches!(cache, WordCache::Pending));
    assert_eq!(nodes, [first, second]);
}

#[test]
fn ssa_intern_probes_only_the_unextended_contract_and_preserves_bounds() {
    use column::{Atom::*, Intern::*, WordCache, Node::Binary, Op::*};
    let mut idx = column::node_index();
    let mut nodes = Vec::new();
    let add = Binary(Add, Param(1), Const(0));
    let sum = Binary(Add, Temp(0), Param(0));
    let other = Binary(Add, Param(0), Param(1));
    let zero = Binary(Sub, Param(0), Param(0));
    for (i,n) in [add,sum].into_iter().enumerate() {
        assert_eq!(idx.record(&mut nodes,n,4094,0,&mut WordCache::Off),Append(i));
    }
    let mut cache = WordCache::Pending;
    assert_eq!(idx.record(&mut nodes,add,4094,2,&mut cache),Reuse(0));
    assert!(matches!(cache,WordCache::Pending));
    let reused = idx.record(&mut nodes,other,4094,2,&mut cache);
    assert_eq!(reused,Reuse(1));
    assert_eq!(reused.binding(Some(8)),Some((Temp(1),Some((Temp(1),Const(255))))));
    assert!(matches!(cache,WordCache::Ready(_)));
    assert_eq!(idx.record(&mut nodes,zero,4094,2,&mut cache),Source(Const(0)));
    let source = idx.record(&mut nodes,Binary(Sub,Temp(0),Const(0)),4094,2,&mut cache);
    assert_eq!(source,Source(Param(1)));
    assert_eq!(source.binding(Some(8)),Some((Param(1),None)));
    assert_eq!(idx.record(&mut nodes,other,4094,2,&mut WordCache::Off),Full);
    assert_eq!(idx.record(&mut nodes,Binary(Sub,Param(0),Param(1)),4094,2,&mut cache),Full);
    assert_eq!(nodes,[add,sum]);
}

#[test]
fn ssa_contract_suffix_never_enters_the_frozen_index() {
    use column::{Atom::*, Intern::*, WordCache, Node::Binary, Op::*};
    let mut idx = column::node_index();
    let mut nodes = Vec::new();
    let mut cache = WordCache::Pending;
    let a = Binary(Add, Param(0), Const(1));
    let b = Binary(Add, Param(1), Const(0));
    assert_eq!(idx.record(&mut nodes,a,4094,0,&mut cache),Append(0));
    assert_eq!(idx.record(&mut nodes,b,4094,0,&mut cache),Append(1));
    assert_eq!(idx.record(&mut nodes,b,4094,0,&mut cache),Reuse(1));
    assert_eq!(nodes,[a,b]);
    idx.rewind(&mut nodes,0);
    assert_eq!(idx.record(&mut nodes,b,4094,0,&mut cache),Source(Param(1)));
    assert!(nodes.is_empty());
    assert_eq!(idx.get(&b.lookup_key()),None);
}

#[test]
fn disabled_branch_cannot_drop_nodes_or_read_success_temporaries() {
    let bad = FIRE.replace(
        "return (false, s)",
        "let unused = s - den; return (false, s)",
    );
    let cross = FIRE.replace("result.1 == s\n", "result.1 == s && s - den == s - den\n");
    for source in [bad, cross] {
        assert!(matches!(front::parse(&source), Err(e) if e.contains("PROOF_GAP: fallback")));
    }
    let alias = FIRE.replace("return (false, s)", "let saved=s; return (false, saved)");
    let f = front::parse(&alias).unwrap().remove(0);
    assert_eq!(
        native::interpret(&f, &[&[0; 8][..], &[1; 8], &[0; 8]].concat()).unwrap(),
        (false, vec![0; 8])
    );
    let scalar = "fn f(x:U64,y:U64)->(bool,U64) witness(x=0,y=1) requires x<=1 && y<=1
        ensures result.0 == true ==> x>=y && result.1==x
        ensures result.0 == false ==> (exists i in 0..1 => x<y) && result.1==0
        { if x>=y {return (true,x);} else {return (false,0);} }";
    let f = front::parse(scalar).unwrap().remove(0);
    assert_eq!(native::interpret(&f, &[0, 1]).unwrap(), (false, vec![0]));
}

fn byte_rule(literal: &str) -> String {
    format!(
        "fn bytes(i:U64)->U64 witness(i=2) requires i<=18446744073709551615 ensures result==byte(i,{literal}) {{ return byte(i,{literal}); }}"
    )
}

#[test]
fn lookup_arithmetic_preserves_index_and_distinguishes_text_padding() {
    let src = r#"fn mix(v:Reg[3],i:U64)->U64 witness(v=[5,8,13],i=2)
        requires i<=2 && v[0]<=100 && v[1]<=100 && v[2]<=100
        ensures result==v[i]+byte(i,"ab") {return v[i]+byte(i,"ab");}"#;
    let f = front::parse(src).unwrap().remove(0);
    let circuit = finite::encode(&f).unwrap();
    for (i,expected) in [(0,102), (1,106), (2,13)] {
        let input = [5,8,13,i];
        assert_eq!(native::interpret(&f, &input).unwrap().1, [expected]);
        assert_eq!(circuit.observe(&input).unwrap().1, [expected]);
    }
    let invalid = front::parse(&src.replace("i<=2", "i<=3")).unwrap().remove(0);
    assert!(native::interpret(&invalid, &[5,8,13,3]).unwrap_err().contains("register index"));
    assert!(proof::validate(&invalid).unwrap_err().contains("register index"));
}

#[test]
fn two_tables_keep_distinct_indices_across_a_local_binding() {
    // Both indices have the same value in the witness. Reusing it cannot
    // distinguish an exchanged request, but the off-diagonal inputs do.
    let src = r#"fn cross(p:Reg[3],a:U64,b:U64)->Reg[2] witness(p=[3,5,8],a=1,b=1)
        requires a<=2 && b<=3
        ensures result==[p[a],byte(b,"Aπ")]
        { let q=p; let i=a; return [q[i],byte((b),"Aπ")]; }"#;
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
    for (a, lane) in [3,5,8].into_iter().enumerate() {
        for (b, byte) in [65,207,128,0].into_iter().enumerate() {
            let args = [3,5,8,a as u64,b as u64];
            let expected = (true,vec![lane,byte]);
            assert_eq!(native::interpret(&f,&args).unwrap(),expected);
            assert_eq!(circuit.observe(&args).unwrap(),expected);
        }
    }
    assert!(circuit.observe(&[3,5,8,3,0]).is_err());
    assert_eq!(front::parse(&src.replace("byte((b)", "byte((i)")).unwrap_err(),
               "PROOF_GAP: unsupported contract or unmatched expression");
}

#[test]
fn finite_byte_lookup_and_literal_scanning() {
    let literal = r#""A//(\"\\\n)\u03c0$}""#;
    let bytes = "A//(\"\\\n)\u{03c0}$}".as_bytes();
    let f = front::parse(&byte_rule(literal)).unwrap().remove(0);
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for i in (0..=bytes.len() as u64).chain([255, u64::MAX]) {
        let expected = u64::from(*bytes.get(i as usize).unwrap_or(&0));
        assert_eq!(native::interpret(&f, &[i]).unwrap().1, [expected]);
        assert_eq!(b.observe(&[i]).unwrap().1, [expected]);
    }
    let empty = front::parse(&byte_rule("\"\"")).unwrap().remove(0);
    assert_eq!(native::interpret(&empty, &[0]).unwrap().1, [0]);
    for input in [r#""unclosed"#, r#""bad\z""#, r#""\u0000""#, "x", "1"] {
        assert!(front::parse(&byte_rule(input)).is_err(), "{input}");
    }
    let large = format!("\"{}\"", "a".repeat(129));
    assert!(
        front::parse(&byte_rule(&large))
            .unwrap_err()
            .contains("CAPACITY")
    );
    let valid = format!("\"{}\"", "b".repeat(128));
    let f = front::parse(&byte_rule(&valid)).unwrap().remove(0);
    assert_eq!(native::interpret(&f, &[127]).unwrap().1, [98]);
    assert_eq!(native::interpret(&f, &[128]).unwrap().1, [0]);
    let bad = byte_rule("\"A\"")
        .replace("i:U64", "i:Reg[1]")
        .replace("i=2", "i=[2]")
        .replace("i<=", "i[0]<=");
    assert!(front::parse(&bad).unwrap_err().contains("TYPE_ERROR"));
}

#[test]
fn emitted_templates_regenerate_and_keep_operand_order() {
    let functions = front::parse(include_str!("../bootstrap/emit.omega")).unwrap();
    assert_eq!(
        native::render(&functions, true),
        include_str!("../src/generated_emit.rs")
    );
    let src = "fn order(x:U64,y:U64)->U64 witness(x=3,y=5)
        requires x<=10 && y<=10
        ensures result==select(y<=x,x+y,x)-x
        { return select(y<=x,x+y,x)-x; }";
    let fs = front::parse(src).unwrap();
    let out = native::render(&fs, true);
    assert!(out.contains("    let t0 = x[0].checked_add(x[1]).unwrap();\n    let t1 = if x[1] <= x[0] { t0 } else { x[0] };\n    let t2 = t1.checked_sub(x[0]).unwrap();"));
    assert!(out.contains("let t2 = (t1 as int) - (x[0] as int);"));
    let src = src.replace("select(y<=x,x+y,x)-x", "select(y<=x,x+y,x)");
    let (target, proof) = proof::emit("", &front::parse(&src).unwrap()).unwrap();
    assert!(target.contains("theorem order_trace3: $ claim "));
    assert!(target.contains("theorem order_sound: $ claim "));
    assert!(proof.contains("(arithmetic 'order_trace3 's 3 5 {0 - 2})"));
    assert!(proof.contains("(arithmetic 'order_sound 'a 3 0 3)"));
    let mut text = Vec::new();
    column::render_row(&mut text, &column::proof_templates()[1],
        column::Fields::Text(&["s001", "@"])).unwrap();
    assert_eq!(text, b"s001_trace@");
}

#[test]
fn decimal_suffix_matches_signed_magnitudes_through_u128() {
    let check = |n: u128| {
        for negative in [false, true] {
            let (bytes, start) = column::decimal(n, negative);
            let expected = if negative && n != 0 { format!("-{n}") } else { n.to_string() };
            assert_eq!(start, 40 - expected.len());
            assert_eq!(&bytes[start..], expected.as_bytes());
        }
    };
    for n in 0..10_000 {
        check(n);
    }
    for power in 4..=38 {
        let p = 10u128.pow(power);
        check(p - 1);
        check(p);
        check(p + 1);
    }
    let high = 1u128 << 64;
    for n in [high - 1, high, high + 1, 100 * high, 100 * high + 1, 1 << 127, u128::MAX] {
        check(n);
    }
}

#[test]
fn decimal_token_commits_only_a_valid_digit_and_finishes_nonempty_input() {
    let last = u64::MAX / 10;
    for (at, size) in [(0, 0), (0, 2), (2, 2), (usize::MAX - 1, usize::MAX), (usize::MAX, usize::MAX)] {
        for prefix in [0, 1, 47, last - 1, last, last + 1, u64::MAX] {
            for c in 0..=u8::MAX {
                let digit = if c.is_ascii_digit() {
                    u64::try_from(10 * u128::from(prefix) + u128::from(c - b'0')).ok()
                } else {
                    None
                };
                let expected = if at == size {
                    (if size == 0 { 0 } else { 2 }, at, prefix)
                } else if let Some(value) = digit {
                    (1, at + 1, value)
                } else {
                    (0, at, prefix)
                };
                assert_eq!(column::decimal_event(at, size, prefix, c), expected, "{at}/{size} {prefix} {c}");
            }
        }
    }
}

#[test]
fn decimal_circuits_compose_at_the_last_digit_and_preserve_zero_pairs() {
    let tokens = front::parse(include_str!("../bootstrap/tokens.omega")).unwrap();
    let text = front::parse(include_str!("../bootstrap/text.omega")).unwrap();
    let inputs = finite::encode(tokens.iter().find(|f| f.name == "digit_inputs").unwrap()).unwrap();
    let token = finite::encode(tokens.iter().find(|f| f.name == "decimal_token").unwrap()).unwrap();
    let pair = finite::encode(text.iter().find(|f| f.name == "decimal_pair").unwrap()).unwrap();
    let limit = u64::MAX / 10;
    for prefix in [0, limit - 1, limit, limit + 1, u64::MAX] {
        for c in 0..=u8::MAX {
            let (active, parts) = inputs.observe(&[prefix, u64::from(c)]).unwrap();
            assert!(active);
            let n = c.is_ascii_digit().then(|| u128::from(prefix) * 10 + u128::from(c - b'0'))
                .and_then(|n| u64::try_from(n).ok());
            let next = u64::from(n.is_some());
            let args = [vec![4, 5, prefix], parts].concat();
            assert_eq!(token.observe(&args).unwrap(),
                (true, vec![next, 4 + next, n.unwrap_or(prefix)]));
        }
    }
    for value in [0, 9, 10, 99, 100, 10001, u64::MAX as u128, u128::MAX] {
        for negative in [false, true] {
            let mut v = value;
            let mut suffix = Vec::new();
            loop {
                let q = v / 100;
                let row = [q as u64, (q >> 64) as u64, (v / 10 % 10) as u64, (v % 10) as u64, negative as u64];
                let (active, fields) = pair.observe(&row).unwrap();
                assert!(active);
                let [low, high, sign, width, more] = fields[..] else { panic!("decimal fields") };
                suffix.push(low as u8);
                if width == 2 { suffix.push(high as u8); }
                if sign != 0 { suffix.push(sign as u8); }
                assert_eq!(more, (q != 0) as u64);
                if more == 0 { break; }
                v = q;
            }
            suffix.reverse();
            let expected = if negative && value != 0 { format!("-{value}") } else { value.to_string() };
            assert_eq!(suffix, expected.as_bytes());
        }
    }
}

#[test]
fn decimal_tokens_reject_overflow_before_use() {
    let source = "fn value(x:U64)->U64 witness(x=MAX) requires x<=MAX
                  ensures result == MAX { return MAX; }";
    let valid = source.replace("MAX", "00018446744073709551615");
    let f = front::parse(&valid).unwrap().remove(0);
    assert_eq!(f.witness, [u64::MAX]);
    assert_eq!(f.result, [front::Atom::Const(u64::MAX)]);
    assert_eq!(
        native::interpret(&f, &[u64::MAX]).unwrap(),
        (true, vec![u64::MAX])
    );
    for bad in ["18446744073709551616", "184467440737095516150", "1a", "1_0"] {
        let invalid = valid.replace("00018446744073709551615", bad);
        assert!(
            front::parse(&invalid)
                .unwrap_err()
                .contains("expected U64 literal")
        );
    }
    let oversized = FIRE.replacen("Reg[8]", "Reg[18446744073709551616]", 1);
    assert!(
        front::parse(&oversized)
            .unwrap_err()
            .contains("expected U64 literal")
    );
}

#[test]
fn decimal_carry_proof_checks_the_whole_input_range() {
    let f = front::parse(include_str!("../bootstrap/tokens.omega"))
        .unwrap()
        .into_iter()
        .find(|f| f.name == "decimal_append")
        .unwrap();
    let b = finite::encode(&f).unwrap();
    let check = omegamm0_core::verify_finite;
    check(&b.ocirc, &b.witness, &b.lrat).unwrap();
    assert_eq!(
        b.observe(&[u64::MAX / 10 - 1, 9]).unwrap(),
        (true, vec![u64::MAX - 6])
    );
    assert!(b.observe(&[u64::MAX / 10, 0]).is_err());
    assert!(check(&b.ocirc, &b.witness, &b.lrat[..b.lrat.len() / 2]).is_err());
}

#[test]
fn selector_capacity_keeps_a_fitting_layout_and_retries_only_a_full_one() {
    for (n, expected) in [(43,65293), (44,60795), (51,65282), (52,0)] {
        let extra = (0..n).map(|i| format!("let t{i}=select(p[{i}]<=i,p[{i}],i);")).collect::<String>();
        let src = format!("fn read(p:Reg[64],i:U64)->U64 witness(p=[{}],i=63)
            requires i<=63 ensures result==p[i] {{{extra}return p[i];}}", vec!["0";64].join(","));
        let f = front::parse(&src).unwrap().remove(0);
        proof::validate(&f).unwrap();
        let first = finite::Circuit::default().lower(&f);
        assert_eq!(first.is_ok(), n == 43);
        if n == 52 {
            assert!(matches!(finite::encode(&f), Err(e) if e == "PROOF_GAP: OC01 wire capacity"));
            continue;
        }
        let cert = finite::encode(&f).unwrap();
        assert_eq!((cert.ocirc.len()-12)/4 + 2 + 65*64, expected);
        omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
        let mut args = (0..=64).collect::<Vec<u64>>();
        for i in [0, 31, 63] {
            args[64] = i;
            assert_eq!(cert.observe(&args).unwrap(), (true, vec![i]));
        }
        assert!(column::retry_compact(1,true,65535,&f.nodes));
        assert!(!column::retry_compact(1,true,65535,&[]));
        let add = column::Node::Binary(column::Op::Add,column::Atom::Param(0),column::Atom::Const(1));
        assert!(!column::retry_compact(1,true,65535,&[add;64]));
        let select = f.nodes.iter().copied().find(|node| matches!(node,column::Node::Select { .. })).unwrap();
        let mut late = vec![add;64];
        late.push(select);
        assert!(column::retry_compact(1,true,65535,&late));
        assert!(!column::retry_compact(1,true,65534,&f.nodes));
        assert!(!column::retry_compact(1,false,65535,&f.nodes));
        assert!(!column::retry_compact(2,true,65535,&f.nodes));
    }
}

#[test]
fn substitution_stops_at_the_first_failed_transfer() {
    use column::{PortHost, ProofGroup, transfer_ports};
    struct Host { calls: Vec<u8>, fail: u8 }
    impl Host {
        fn step(&mut self, id: u8) -> Result<()> {
            self.calls.push(id);
            if self.fail == id { Err(format!("failure {id}")) } else { Ok(()) }
        }
    }
    impl PortHost for Host {
        type Checked = Vec<u16>;
        fn links(&mut self, groups: [ProofGroup;7], dest: Option<&mut Vec<u16>>) -> Result<()> {
            assert_eq!(groups.map(|g| g.kind), [1,0,3,4,0,6,7]);
            assert_eq!(groups.map(|g| g.rows), [4,0,1,2,0,1,2]);
            assert_eq!(groups.map(|g| g.width), [1,3,5,1,1,1,65]);
            if let Some(mapped) = dest {
                assert_eq!(*mapped, [7,12]);
                self.step(3)?;
                mapped.push(18);
                Ok(())
            } else {
                self.step(1)
            }
        }
        fn checked(&mut self) -> Result<Self::Checked> {
            self.step(2)?;
            Ok(vec![7,12])
        }
    }
    for sites in [0,1,128,usize::MAX] {
        for fail in 0..=3 {
            let mut host = Host { calls: Vec::new(), fail };
            let result = transfer_ports(&mut host,sites,[4,0,1,2,0,1,2]);
            if sites == 0 {
                assert_eq!(result, Ok(None));
                assert!(host.calls.is_empty());
            } else if fail == 0 {
                assert_eq!(result, Ok(Some(vec![7,12,18])));
                assert_eq!(host.calls,[1,2,3]);
            } else {
                assert_eq!(result, Err(format!("failure {fail}")));
                assert_eq!(host.calls,(1..=fail).collect::<Vec<_>>());
            }
        }
    }
}

#[test]
fn private_proof_rows_follow_the_public_prefix_and_cannot_use_missing_images() {
    use column::{proof_ports, proof_rows, map_ports, WireImages};
    struct Map(u16);
    impl WireImages for Map {
        fn lookup(&self, w: u16) -> Option<u16> { (w != self.0).then_some(w+3) }
    }
    assert_eq!(proof_ports(0, [1;7]).0, [0;3]);
    let mut roots = vec![1,2,3];
    let sizes = [2,2,1,1,2,1,2];
    let groups = proof_ports(1, sizes).1;
    for bind in [false,true] {
        let mut rows = proof_rows(groups,3).unwrap();
        let mut pos = 3;
        for (i,width) in [1,3,5,1,1,1,65].into_iter().enumerate() {
            let end = pos + sizes[i]*width;
            for j in 0..sizes[i] {
                let (g,index,limit) = rows.next().unwrap();
                assert_eq!((g.kind,index,limit), ((i+1) as u64,j,end));
                let base = pos as u16 + if bind { 4 } else { 1 };
                let expected: Vec<_> = (base..base+width as u16).collect();
                let mut value = if bind { vec![0;width] } else { expected.clone() };
                let mut key = value.split_off(width-usize::from(matches!(i,3|5|6)));
                let begin = pos;
                assert!(g.transfer(&mut roots,&mut pos,&mut key,&mut value,bind,limit));
                assert_eq!(pos,begin+width);
                assert_eq!([value,key].concat(),expected);
                assert_eq!(roots[begin..pos],expected);
                if !bind {
                    assert_eq!(map_ports(&mut roots.clone(),&Map(pos as u16)),Err(pos as u16));
                }
            }
        }
        assert_eq!(rows.next(),None);
        assert_eq!(pos,roots.len());
        if !bind { map_ports(&mut roots,&Map(0)).unwrap(); }
    }
    assert_eq!(&roots[..3], &[4,5,6]);
    let saved = roots.clone();
    for (start,bind) in [(roots.len(),true),(0,false),(usize::MAX,false),(usize::MAX,true)] {
        let mut pos = start;
        let mut value = [11];
        assert!(!groups[0].transfer(&mut roots,&mut pos,&mut [],&mut value,bind,usize::MAX));
        assert_eq!((pos,value),(start,[11]));
        assert_eq!(roots,saved);
    }
}

#[test]
fn proof_rows_skip_only_empty_tables_and_preflight_every_limit() {
    use column::{proof_ports, proof_rows};
    let widths = [1,3,5,1,1,1,65];
    for mask in 0..128 {
        let sizes = std::array::from_fn(|i| if mask & (1<<i) == 0 {0} else {2});
        let groups = proof_ports(1,sizes).1;
        let mut rows = proof_rows(groups,17).unwrap();
        let mut end = 17;
        for (i,width) in widths.into_iter().enumerate() {
            end += sizes[i]*width;
            assert_eq!(groups[i].kind,if sizes[i] == 0 {0} else {(i+1) as u64});
            for j in 0..sizes[i] {
                assert_eq!(rows.next(),Some((groups[i],j,end)));
            }
        }
        assert_eq!(rows.next(),None);
        assert_eq!(rows.next(),None);
    }
    for (i,width) in widths.into_iter().enumerate() {
        let mut sizes = [0;7];
        sizes[i] = usize::MAX / width;
        let gap = usize::MAX % width;
        let groups = proof_ports(1,sizes).1;
        assert_eq!(groups[i].end(gap),Some(usize::MAX));
        assert_eq!(groups[i].end(gap+1),None);
        assert!(proof_rows(groups,gap).is_some());
        assert!(proof_rows(groups,gap+1).is_none());
        if width > 1 {
            sizes[i] += 1;
            assert!(proof_rows(proof_ports(1,sizes).1,0).is_none());
        }
    }
}

#[test]
fn proof_groups_cannot_borrow_the_next_rows_or_groups_pins() {
    use column::proof_ports;
    for n in [1,2] {
        let groups = proof_ports(2,[0,n,1,0,0,0,0]).1;
        let first = 3+n*3;
        let last = first+5;
        // 4+4 crosses the group boundary. 4+2 fits the group but shifts row two.
        for bind in [false,true] {
            let mut roots: Vec<u16> = (1..=if bind {last as u16} else {3}).collect();
            let saved = roots.clone();
            let mut pos = 3;
            for mut row in [vec![90;4],vec![90;2]] {
                assert!(!groups[1].transfer(&mut roots,&mut pos,&mut [],&mut row,bind,first));
                assert_eq!(pos,3);
                assert!(row.iter().all(|&v| v==90));
                assert_eq!(roots,saved);
            }
            for _ in 0..n {
                assert!(groups[1].transfer(&mut roots,&mut pos,&mut [],&mut [90;3],bind,first));
            }
            assert_eq!(pos,first);
            assert!(!groups[1].transfer(&mut roots,&mut pos,&mut [],&mut [90;3],bind,first));
            assert!(groups[2].transfer(&mut roots,&mut pos,&mut [],&mut [80;5],bind,last));
            assert_eq!(pos,last);
        }
    }
}

#[test]
fn a_missing_reflexive_goal_leaves_all_sixty_four_operands_untouched() {
    let g = column::proof_ports(1,[0,0,0,0,0,0,1]).1[6];
    let mut roots: Vec<u16> = (1..=67).collect();
    let (mut pos,mut key,mut word) = (3,[901],[902;64]);
    assert!(!g.transfer(&mut roots,&mut pos,&mut key,&mut word,true,68));
    assert_eq!((pos,key,word),(3,[901],[902;64]));
    assert_eq!(roots,(1..=67).collect::<Vec<_>>());
    roots.push(68);
    assert!(!g.transfer(&mut roots,&mut pos,&mut word,&mut key,true,68));
    assert_eq!((pos,key,word),(3,[901],[902;64]));
    assert!(g.transfer(&mut roots,&mut pos,&mut key,&mut word,true,68));
    assert_eq!((pos,key),(68,[68]));
    assert_eq!(word[..],roots[3..67]);
}

#[test]
fn public_outputs_keep_both_exits_and_the_first_missing_image() {
    use column::{Atom::*, map_ports, public_wires, report_ports};
    let t = std::array::from_fn(|i| (900-i) as u16);
    let (w, mid) = public_wires(7, 6, 5, &[Temp(0), Param(2)], &[Const(1 << 63), Param(1)], &[t], None);
    assert_eq!(&w[..3], &[7, 6, 5]);
    assert_eq!(mid, 131);
    let (active, good, fallback) = report_ports(&w, mid);
    assert_eq!(active, 5);
    assert_eq!(good, [t.to_vec(), (131..195).collect()]);
    assert_eq!(fallback[1], (67..131).collect::<Vec<_>>());
    assert_eq!(fallback[0], [vec![1; 63], vec![2]].concat());

    struct Map(Option<u16>);
    impl column::WireImages for Map {
        fn lookup(&self, wire: u16) -> Option<u16> {
            (self.0 != Some(wire)).then_some(1000 - wire)
        }
    }
    for missing in [7, 6, 5, 900, 837, 131, 194, 1, 2, 67, 130] {
        let mut copy = w.clone();
        assert_eq!(map_ports(&mut copy, &Map(Some(missing))), Err(missing));
        let at = w.iter().position(|x| *x == missing).unwrap();
        assert_eq!(&copy[at..], &w[at..]);
    }
    let mut copy = w.clone();
    map_ports(&mut copy, &Map(None)).unwrap();
    assert_eq!(copy, w.iter().map(|i| 1000-i).collect::<Vec<_>>());

    let (looped, split) = public_wires(4, 1, 3, &[], &[], &[], Some((t, [65535;64])));
    assert_eq!(report_ports(&looped, split), (3, vec![t.to_vec()], vec![vec![65535;64]]));
}

#[test]
fn rewrite_observes_a_swapped_result_or_wrong_active_wire() {
    let fs = front::parse(include_str!("../bootstrap/rewrite.omega")).unwrap();
    let mut b = finite::encode(fs.iter().find(|f| f.name == "rewire").unwrap()).unwrap();
    let input = [14, 20, 0, 1];
    assert!(b.fallback.is_empty());
    assert_eq!(b.observe(&input).unwrap(), (true, vec![2,14,20]));
    b.result.swap(1,2);
    assert_eq!(b.observe(&input).unwrap(), (true, vec![2,20,14]));
    let mut fire = finite::encode(&front::parse(FIRE).unwrap()[0]).unwrap();
    let args = &front::parse(FIRE).unwrap()[0].witness;
    assert!(fire.observe(args).unwrap().0);
    fire.active = 1;
    assert!(!fire.observe(args).unwrap().0);
}

fn assert_public_images(b: &finite::Bundle) {
    let s = b.substitution.as_ref().unwrap();
    let map = s.checked(&b.ocirc).unwrap();
    assert_eq!(map.image(s.active), Some(b.active));
    for (old, new) in [(&s.result, &b.result), (&s.fallback, &b.fallback)] {
        assert_eq!(old.len(), new.len());
        for (src, dst) in old.iter().zip(new) {
            assert_eq!(
                src.iter()
                    .map(|&id| map.image(id).unwrap())
                    .collect::<Vec<_>>(),
                *dst
            );
        }
    }
}

#[test]
fn proof_chains_match_every_unsigned_prefix_and_split_pin() {
    let wire = |b: bool| 1 + u16::from(b);
    let word = |v: u64| std::array::from_fn(|i| wire((v >> i) & 1 != 0));
    let max = u64::MAX;
    let high = 1u64 << 63;
    for (a,b,c) in [
        (0,0,0), (1,1,0), (1,2,3), (3,2,1), (max,max,max), (high,high-1,high),
        (1,high-1,max), (high-1,1,high), (max,1,0), (max/3,max/5,max/7),
    ] {
        let mut circuit = finite::Circuit::default();
        let (x,y,z) = (word(a),word(b),word(c));
        let order = column::proof_chain(&mut circuit,false,&x,&y,&z).unwrap();
        let debit = column::proof_chain(&mut circuit,true,&x,&y,&z).unwrap();
        for i in 0..64 {
            let base = 1u128 << (i+1);
            let [l,m,h] = [a,b,c].map(|v| v as u128 % base);
            assert_eq!(order[i], [wire(m<l),wire(h<m),wire(h<l),x[i],y[i],z[i]]);
            let half = base/2;
            let incoming = l%half + m%half >= half;
            assert_eq!(debit[i], [wire(l+m>=base),wire((l+m)%base<m),1,x[i],y[i],wire(incoming)]);
        }
    }
}

#[test]
fn proof_chains_stop_at_the_first_failed_nand() {
    struct Stop(usize);
    impl GateHost for Stop {
        fn nand(&mut self, _: u16, _: u16) -> Result<u16> {
            self.0 += 1;
            assert!(self.0 <= 37);
            if self.0 == 37 { Err("wire table full".into()) } else { Ok(self.0 as u16 + 5) }
        }
        fn complement(&self, _: u16) -> u16 { 0 }
        fn save_site(&mut self, _: [u16;5]) {}
    }
    for debit in [false,true] {
        let mut host = Stop(0);
        let err = column::proof_chain(&mut host,debit,&[3;64],&[4;64],&[5;64]).unwrap_err();
        assert_eq!((host.0,err.as_str()),(37,"wire table full"));
    }
}

#[test]
fn finite_bit_plans_propagate_flags_and_gate_both_mismatches() {
    let wire = |bit: bool| 1 + u16::from(bit);
    let mut circuit = finite::Circuit::default();
    for x in [false, true] {
        for y in [false, true] {
            for c in [false, true] {
                let mut run = |plan| circuit.bits(&plan, wire(x), wire(y), wire(c)).unwrap();
                for sub in [false, true] {
                    let rhs = y as i32 + c as i32;
                    let value = if sub { x as i32 - rhs } else { x as i32 + rhs };
                    for high in [false, true] {
                        let expected = (wire(!high && value & 1 != 0), wire(!(0..=1).contains(&value)));
                        assert_eq!(run(column::ripple_plan(sub, high)), expected);
                    }
                }
                assert_eq!(run(column::branch_plan(false)), (wire(if c { x } else { y }), 1));
                assert_eq!(run(column::branch_plan(true)), (wire(c && x && !y), wire(c && y && !x)));
            }
        }
    }
    for (index, bad) in [(0, 11), (1, u64::MAX), (2, 5), (3, 4), (4, 9)] {
        let mut plan = column::ripple_plan(true, false);
        plan[index] = bad;
        assert_eq!(circuit.bits(&plan, 1, 2, 1).unwrap_err(), "PROOF_GAP: invalid OC01 gate plan");
    }
}

#[test]
fn operand_sources_keep_their_identity_in_every_consumer() {
    use column::{Atom::*, Interval};
    let input = Interval { lo: 3, hi: 8 };
    let prior = Interval { lo: 11, hi: 13 };
    let fixed = |x| Interval { lo: x, hi: x };
    let saved = [837u16; 64];
    for (a, bound, value, range, pins) in [
        (Param(0), Temp(7), 5, input, std::array::from_fn(|i| (i + 3) as u16)),
        (Temp(0), Param(9), 12, prior, saved),
        (Const(0), Const(0), 0, fixed(0), [1; 64]),
        (Const(u64::MAX), Const(u64::MAX), u64::MAX, fixed(u64::MAX), [2; 64]),
    ] {
        assert_eq!(column::call_source(a, &[Temp(7)], &[Param(9)]), Some(bound));
        assert_eq!(column::concrete(a, &[5], &[12]), Some(value));
        assert_eq!(column::validation_limit(a, &[input], &[prior]), Some(range));
        assert_eq!(column::checked_wires(a, 1, &[saved]), Some(pins));
    }
    let reversed = Interval { lo: 1, hi: 0 };
    assert_eq!(column::validation_limit(Param(0), &[reversed], &[reversed]),
        Some(Interval { lo: 0, hi: u64::MAX }));
    assert_eq!(column::validation_limit(Temp(0), &[reversed], &[reversed]), Some(reversed));
    for a in [Param(1), Temp(1), Param(usize::MAX), Temp(usize::MAX)] {
        assert_eq!(column::call_source(a, &[Temp(7)], &[Param(9)]), None);
        assert_eq!(column::concrete(a, &[5], &[12]), None);
        assert_eq!(column::validation_limit(a, &[input], &[prior]), None);
        assert_eq!(column::checked_wires(a, 1, &[saved]), None);
    }
    for i in 0..1023 {
        let expected = std::array::from_fn(|j| (3 + 64 * i + j) as u16);
        assert_eq!(column::checked_wires(Param(i), i + 1, &[]), Some(expected));
        assert_eq!(column::checked_wires(Param(i), i, &[]), None);
    }
    assert_eq!(column::checked_wires(Param(1023), 1024, &[]), None);
    assert_eq!(column::concrete(Param(1023), &[13; 1024], &[]), Some(13));
}

#[test]
fn arithmetic_on_an_unreachable_branch_uses_a_conservative_input_range() {
    let src = "fn unreachable(x:U64)->(bool,U64) witness(x=0) requires x<=0
        ensures result.0==true ==> (x>=1 && result.1==x+1)
        ensures result.0==false ==> (exists i in 0..1 => x<1) && result.1==x
        {if x>=1 {return (true,x+1);} else {return (false,x);}}";
    let f = front::parse(src).unwrap().pop().unwrap();
    assert_eq!(native::interpret(&f, &[0]).unwrap(), (false, vec![0]));
    assert_eq!(
        proof::validate(&f).unwrap_err(),
        "PROOF_GAP: OBL_HORIZON_U64 node 0",
    );
}

#[test]
fn operand_words_distinguish_neighbors_constants_and_saved_results() {
    use front::Atom::*;
    let a = column::operand_wires(Param(0), &[]);
    let b = column::operand_wires(Param(1), &[]);
    let last = column::operand_wires(Param(1022), &[]);
    assert_eq!((a[0],a[63],b[0],b[63],last[0],last[63]), (3,66,67,130,65411,65474));
    let high = column::operand_wires(Const(1 << 63), &[]);
    assert!(high[..63].iter().all(|&id| id == 1));
    assert_eq!(high[63],2);
    assert_eq!(column::operand_wires(Temp(1), &[last,high,b]),high);
    let f = front::parse("fn pick(x:U64,y:U64)->U64 witness(x=0,y=1)
        requires x<=18446744073709551615 && y<=18446744073709551615
        ensures result==select(x<=y,x,y) {return select(x<=y,x,y);}").unwrap().remove(0);
    let bundle = finite::encode(&f).unwrap();
    for (x,y) in [(1<<63,1),(1,1<<63),(1<<63,0),(u64::MAX,u64::MAX),(0,1)] {
        assert_eq!(bundle.observe(&[x,y]).unwrap(), (true,vec![x.min(y)]));
    }
}

#[test]
fn node_wiring_reads_only_declared_operands_before_writing_gates() {
    use column::{Atom::*, Node::*, Op::*};
    let zero = Const(0);
    let one = Const(1);
    let limb = |op,carry| Limb { op, x: one, y: zero, carry, high: true };
    let select = |[left,right,yes,no]: [column::Atom;4]| Select { left, right, yes, no };
    let emit = |node, predicate, inputs, rows: &[[u16;64]]| {
        let mut circuit = finite::Circuit::default();
        let empty = circuit.bytes(2,1);
        let result = column::emit_node(&mut circuit,node,predicate,inputs,0,
            &[2,2,1,1],rows,false,"gap","invalid");
        if result.is_err() {
            assert_eq!(circuit.bytes(2,1),empty);
        }
        result
    };
    for n in [Binary(Add,one,zero),limb(Sub,one),select([zero,one,one,zero])] {
        assert_eq!(column::inline_node(n,&[],&[]),Some(n));
        assert!(emit(n,false,0,&[]).unwrap().choice.is_none());
    }
    let rows = [[1u16;64]];
    for i in 0..4 {
        for bad in [Param(1),Temp(1)] {
            let mut slots = [zero,one,one,zero];
            slots[i] = bad;
            let n = select(slots);
            assert_eq!(column::inline_node(n,&[zero],&[one]),None);
            assert_eq!(emit(n,false,1,&rows).err().as_deref(),Some("invalid"));
            assert_eq!(emit(n,true,1,&rows).err().as_deref(),Some("gap"));
        }
    }
    assert_eq!(emit(Binary(Sub,one,Param(1023)),false,1024,&[]).err().as_deref(),Some("invalid"));
    assert_eq!(emit(limb(Add,Temp(0)),true,0,&[]).err().as_deref(),Some("gap"));
    assert_eq!(emit(limb(Sub,Temp(0)),true,0,&[]).err().as_deref(),Some("invalid"));
    assert_eq!(emit(limb(Sub,Temp(0)),true,0,&[[0;64]]).err().as_deref(),Some("invalid"));
    assert!(emit(limb(Sub,Temp(0)),true,0,&rows).is_ok());
    let diff = emit(Binary(Sub,Temp(0),zero),false,0,&rows).unwrap();
    assert!(diff.same.is_none());
}

#[test]
fn node_wiring_keeps_the_selected_source_and_masks_the_arithmetic_fault() {
    use front::{Atom::{Const, Param, Temp}, Node, Op};
    let mut circuit = finite::Circuit::default();
    circuit.inputs = 129;
    let mut rows = Vec::new();
    let w = [2,131,1,1];
    let mut emit = |node| {
        let result = column::emit_node(&mut circuit,node,false,2,1,&w,&rows,false,"full","invalid").unwrap();
        rows.push(result.out);
        result
    };
    let carry = emit(Node::Limb { op: Op::Add, x: Param(0), y: Param(1), carry: Const(0), high: true });
    let borrow = emit(Node::Limb { op: Op::Sub, x: Param(0), y: Param(1), carry: Temp(0), high: true });
    let pick = emit(Node::Select { left: Temp(1), right: Const(0), yes: Param(1), no: Param(0) });
    let sub = emit(Node::Binary(Op::Sub,Temp(2),Param(0)));
    let zero = emit(Node::Binary(Op::Sub,Temp(2),Temp(2)));
    assert_eq!(zero.same,Some((Temp(2),Temp(2))));
    assert!(sub.same.is_none());
    let (flag,yes,no) = pick.choice.unwrap();
    assert_eq!((yes,no),(Param(1),Param(0)));
    let bytes = circuit.bytes(2,sub.goal);
    for (x,y) in [(0,0),(1,0),(0,1),(u64::MAX,1),(1,u64::MAX),(u64::MAX,u64::MAX)] {
        for active in [true,false] {
            let values = nand_values(&bytes,&lane_inputs(x,y,active));
            let c = x.checked_add(y).is_none();
            let b = (x as u128) < y as u128 + c as u128;
            assert_eq!(read_lane(&carry.out,&values),c as u64);
            assert_eq!(read_lane(&borrow.out,&values),b as u64);
            assert_eq!(values[flag as usize],!b);
            let selected = if b { x } else { y };
            assert_eq!(read_lane(&pick.out,&values),selected);
            assert_eq!(read_lane(&sub.out,&values),selected.wrapping_sub(x));
            assert_eq!(values[sub.goal as usize],active && selected < x);
            assert_eq!(read_lane(&zero.out,&values),0);
        }
    }
}

#[test]
fn compare_routes_preserve_unrelated_wires_and_mask_faults() {
    let a = std::array::from_fn(|i| (3+i) as u16);
    let b = std::array::from_fn(|i| (67+i) as u16);
    for compact in [false,true] {
        let mut c = finite::Circuit::default();
        c.inputs = 130;
        let outputs: Vec<_> = (1..=6).map(|step|
            column::emit_compare(&mut c,step,&a,&b,132,131,compact).unwrap()).collect();
        let bytes = c.bytes(2,outputs[5].2);
        for (x,y) in [(0,0),(1,0),(0,1),(1<<63,1),(1,1<<63),(u64::MAX,u64::MAX)] {
            for active in [false,true] {
                for prior in [false,true] {
                    let mut args = lane_inputs(x,y,active);
                    args.push(prior);
                    let v = nand_values(&bytes, &args);
                    let actual: Vec<_> = outputs.iter().map(|&(a,b,c)|
                        (v[a as usize],v[b as usize],v[c as usize])).collect();
                    assert_eq!(actual,[
                        (prior && x <= y,active,false),
                        (prior,x <= y,false),
                        (prior,active,active && x <= y),
                        (prior,active,active && x > y),
                        (prior || x > y,active,active && x > y),
                        (prior,active,active && x > y),
                    ]);
                }
            }
        }
    }
}

fn lane_inputs(x: u64, y: u64, on: bool) -> Vec<bool> {
    [x, y].into_iter().flat_map(|word| (0..64).map(move |i| (word >> i) & 1 != 0))
        .chain([on]).collect()
}

fn read_lane(word: &[u16; 64], values: &[bool]) -> u64 {
    word.iter().enumerate().fold(0, |n,(i,&wire)| n | ((values[wire as usize] as u64) << i))
}

#[test]
fn whole_words_propagate_carry_borrow_and_comparison_polarity() {
    let a = std::array::from_fn(|i| (3+i) as u16);
    let b = std::array::from_fn(|i| (67+i) as u16);
    let max = u64::MAX;
    for (mode,sub,high) in [(0,false,false),(0,true,false),(1,false,false),(1,true,false),
        (1,false,true),(1,true,true),(2,false,false),(3,false,false)]
    {
        for compact in [false,true] {
            let mut c = finite::Circuit::default();
            c.inputs = 129;
            let (word,flag) = column::emit_lane(&mut c,&a,&b,mode,sub,high,131,compact).unwrap();
            let bytes = c.bytes(2,flag);
            for (x,y) in [(max,1),(max,0),(0,1),(0,max),(0,0),(max,max),
                (1<<63,(1<<63)-1),((1<<63)-1,1),(37,37),(54,17),(17,54)] {
                for on in [false,true] {
                    let v = nand_values(&bytes, &lane_inputs(x,y,on));
                    let carry = (mode == 1 && on) as i128;
                    let z = if sub { x as i128 - y as i128 - carry } else { x as i128 + y as i128 + carry };
                    let expected = match mode {
                        2 => x <= y,
                        3 => x > y,
                        _ => u64::try_from(z).is_err(),
                    };
                    assert_eq!(v[flag as usize],expected);
                    assert_eq!(read_lane(&word,&v),if high || mode >= 2 { expected as u64 } else { z as u64 });
                }
            }
        }
    }
}

#[test]
fn branch_wires_keep_each_position_and_both_fault_directions() {
    let a = std::array::from_fn(|i| (3+i) as u16);
    let b = std::array::from_fn(|i| (67+i) as u16);
    let mut c = finite::Circuit::default();
    c.inputs = 129;
    let (selected,unused) = column::emit_branch(&mut c,&a,&b,131,false).unwrap();
    let (ab,ba) = column::emit_branch(&mut c,&a,&b,131,true).unwrap();
    let (same,reverse) = column::emit_branch(&mut c,&a,&a,131,true).unwrap();
    let bytes = c.bytes(2,ab[0]);
    for i in 0..64 {
        let x = 1u64 << i;
        for y in [x, !x, x.rotate_left(1)] {
            for on in [false,true] {
                let v = nand_values(&bytes, &lane_inputs(x,y,on));
                assert_eq!(read_lane(&selected,&v),if on { x } else { y });
                assert_eq!(read_lane(&ab,&v),if on { x & !y } else { 0 });
                assert_eq!(read_lane(&ba,&v),if on { y & !x } else { 0 });
                for zero in [&unused,&same,&reverse] {
                    assert_eq!(read_lane(zero,&v),0);
                }
            }
        }
    }
}

fn nand_values(bytes: &[u8], inputs: &[bool]) -> Vec<bool> {
    assert_eq!(&bytes[..4], b"OC01");
    assert_eq!(u16::from_le_bytes([bytes[4], bytes[5]]) as usize, inputs.len());
    assert_eq!(bytes.len(), 12 + 4 * u16::from_le_bytes([bytes[6], bytes[7]]) as usize);
    let mut v = vec![false, false, true];
    v.extend_from_slice(inputs);
    for g in bytes[12..].chunks_exact(4) {
        let i = u16::from_le_bytes([g[0], g[1]]) as usize;
        let j = u16::from_le_bytes([g[2], g[3]]) as usize;
        assert!(i > 0 && i <= j && j < v.len());
        v.push(!(v[i] && v[j]));
    }
    v
}

#[test]
fn skipped_rows_still_require_prior_slots_and_borrow_keeps_its_input() {
    let mut c = finite::Circuit::default();
    c.inputs = 3;
    for row in 0..7 {
        for field in [1, 2] {
            let mut p = [0; 23];
            for i in 0..7 { p[2+3*i] = 4; }
            p[2+3*row+field] = (4+row) as u64;
            assert_eq!(c.bits(&p, 3, 4, 5).unwrap_err(), "PROOF_GAP: invalid OC01 gate plan");
        }
    }
    assert_eq!(column::emit_borrow(&mut c, 3, 3, 5).unwrap(), 5);
    assert_eq!(column::emit_borrow(&mut c, 3, 1, 1).unwrap(), 1);
    assert_eq!(c.bytes(2, 1).len(), 12);
    let out = column::emit_borrow(&mut c, 3, 4, 5).unwrap();
    let bytes = c.bytes(2, out);
    assert_eq!(bytes.len(), 12 + 5*4);
    for x in 0..2 {
        for y in 0..2 {
            for incoming in 0..2 {
                let v = nand_values(&bytes, &[x != 0, y != 0, incoming != 0]);
                assert_eq!(v[out as usize], x < y + incoming);
            }
        }
    }
}

#[test]
fn finite_branch_faults_reject_each_direction_independently() {
    for (actual, claimed) in [(1, 0), (0, 1)] {
        let source = format!("fn bad(x:U64)->U64 witness(x=0) requires x<=0
            ensures result=={claimed} {{ return {actual}; }}");
        let f = front::parse(&source).unwrap().remove(0);
        assert!(finite::encode(&f).is_err());
    }
}

#[test]
fn finite_debits_keep_observable_tags_out_of_the_split_prefix() {
    for phase in [false, true] {
        for live in [false, true] {
            for state in 0..=2 {
                let expected = if phase { state != 0 } else { live && state == 1 };
                assert_eq!(column::focus(phase, live, state), expected);
            }
        }
    }
    for (filter, result) in [("", "gap"), ("q<=255 && ", "gap"), ("", "[q,gap]")] {
        let tagged = result.starts_with('[');
        let ty = if tagged { "Reg[2]" } else { "U64" };
        let post = result.replace("gap", "x-(y+1)");
        let src = format!("fn debit(q:U64,x:U64,y:U64)->{ty} witness(q=0,x=5,y=1)
            requires {filter}5<=x && x<=12 && y<=4 ensures result=={post}
            {{let gap=x-(y+1);return {result};}}");
        let f = front::parse(&src).unwrap().remove(0);
        proof::validate(&f).unwrap();
        let b = finite::encode(&f).unwrap();
        let check = |p:&[u8]| omegamm0_core::verify_finite(&b.ocirc, &b.witness, p);
        check(&b.lrat).unwrap();
        // A primary split on any tag bit would put it in a derived clause.
        for line in std::str::from_utf8(&b.lrat).unwrap().lines() {
            for lit in line.split_whitespace().skip(1).take_while(|&word| word != "0") {
                assert!(!(3..67).contains(&lit.parse::<i32>().unwrap().unsigned_abs()));
            }
        }
        for q in [0, 255, 256, 1 << 63, u64::MAX] {
            for x in 5..=12 {
                for y in 0..=4 {
                    let got = b.observe(&[q, x, y]);
                    if !filter.is_empty() && q>255 {
                        assert!(got.is_err());
                    } else {
                        let gap = x-y-1;
                        assert_eq!(got.unwrap(), (true, if tagged {vec![q,gap]} else {vec![gap]}));
                    }
                }
            }
        }
        let last = b.lrat[..b.lrat.len()-1].iter().rposition(|&x| x==b'\n').unwrap();
        assert!(check(&b.lrat[..=last]).is_err());
    }
}

#[test]
fn finite_subtraction_uses_unassigned_inputs_after_the_first_word() {
    for (params, reverse) in [("x:U64,y:U64", false), ("y:U64,x:U64", true)] {
        let witness = if reverse { "y=1,x=5" } else { "x=5,y=1" };
        let source = format!("fn debit({params})->U64 witness({witness})
            requires 5<=x && x<=12 && y<=4
            ensures result==x-(y+1) {{return x-(y+1);}}");
        let f = front::parse(&source).unwrap().remove(0);
        let b = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
        for x in 5..=12 {
            for y in 0..=4 {
                let args = if reverse { [y, x] } else { [x, y] };
                assert_eq!(b.observe(&args).unwrap(), (true, vec![x - y - 1]));
            }
        }
        let last = b.lrat.iter().rposition(|&a| a == b'0').unwrap();
        assert!(omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat[..last]).is_err());
        let bad = front::parse(&source.replace("y<=4", "y<=5")).unwrap().remove(0);
        assert!(finite::encode(&bad).is_err());
    }
}

#[test]
fn cnf_order_keeps_tied_gate_ids_and_displaced_learning() {
    let empty = column::circuit_cnf(0, &[], 2, 1);
    assert_eq!(empty.clauses, [[-1,0,0],[2,0,0],[2,0,0],[1,0,0]]);
    assert_eq!(empty.units, [0,1,2,3]);
    let mut cnf = column::circuit_cnf(2, &[(3,3),(4,5)], 3, 6);
    assert_eq!(cnf.clauses, [
        [-1,0,0],[2,0,0],[3,5,0],[3,5,0],[-3,-5,0],
        [4,6,0],[5,6,0],[-4,-5,-6],[3,0,0],[6,0,0],
    ]);
    assert_eq!(cnf.incident[3], [vec![2,3,8],vec![4]]);
    assert_eq!(cnf.incident[5], [vec![2,3,6],vec![4,7]]);
    cnf.index_lemma(&[3,-4,5], 13);
    cnf.index_lemma(&[6], 17);
    assert_eq!(cnf.units, [0,1,8,9,11]);
    assert!(cnf.incident[0].iter().all(Vec::is_empty));
    assert_eq!(cnf.incident[5][1], [4,7,10]);
    assert_eq!(cnf.incident[6][1], [7,11]);
    assert_eq!(cnf.propagate(&[]).unwrap(), [10,17]);
    let top = column::circuit_cnf(65532, &[(3,65534)], 2, 65535);
    assert_eq!(top.clauses[4], [-3,-65534,-65535]);
    assert_eq!(top.incident[65535], [vec![2,3,6],vec![4]]);
}

#[test]
fn lrat_open_inputs_match_forward_dependencies() {
    // Propagate an input bit set forward, independently of the reverse walk.
    for a in 1..=4 {
        for b in 1..=4 {
            for c in 1..=5 {
                for d in 1..=5 {
                    let gates = [(a,b),(c,d)];
                    let mut mask = [0u8,0,0,1,2,0,0];
                    for (i,(x,y)) in gates.iter().enumerate() {
                        mask[5+i] = mask[*x as usize] | mask[*y as usize];
                    }
                    for roots in [&[][..], &[6], &[5,6], &[4,3,4], &[2,6,1,6]] {
                        let bits = roots.iter().fold(0, |m,&w| m | mask[w as usize]);
                        for x in 0..=2 {
                            for y in 0..=2 {
                                let states = [[0,0],[0,2],[2,0],[x,2-x],[y,2-y],[0,2],[1,1]];
                                let mut expected = Vec::new();
                                if bits & 1 != 0 && x == 1 { expected.push(3); }
                                if bits & 2 != 0 && y == 1 { expected.push(4); }
                                assert_eq!(column::cone_inputs(2,&gates,&states,roots),
                                           (expected,5), "{gates:?} {roots:?} {x} {y}");
                            }
                        }
                    }
                }
            }
        }
    }
    let mut states = vec![[1,1]; 65536];
    states[0] = [0,0];
    assert_eq!(column::cone_inputs(65533,&[],&states,&[65535,3,65535]), (vec![3,65535],65536));
    assert_eq!(column::cone_inputs(0,&[],&states[..3],&[1,2]), (vec![],3));
}

#[test]
fn lrat_nand_rows_keep_signed_order_and_tied_gate_ids() {
    for (a,b,z) in [(1,2,3),(1,1,3),(65533,65534,65535),(65534,65534,65535)] {
        let rows = column::nand_clauses(a,b,z);
        let (x,y,out) = (i32::from(a),i32::from(b),i32::from(z));
        assert_eq!(rows[0], [x,out,0]);
        assert_eq!(rows[1], [y,out,0]);
        assert_eq!(rows[2], if a == b { [-x,-out,0] } else { [-x,-y,-out] });
        for bits in 0..8 {
            let (left,right,result) = (bits & 1 != 0,bits & 2 != 0,bits & 4 != 0);
            if a == b && left != right { continue; }
            let holds = rows.iter().all(|row| row.iter().any(|&lit| {
                let wire = lit.abs();
                let value = if wire == x { left } else if wire == y { right } else { result };
                lit != 0 && value == (lit > 0)
            }));
            assert_eq!(holds, result == !(left && right));
        }
    }
    let mut c = finite::Circuit::default();
    c.inputs = 2;
    let z = c.nand(3,4).unwrap();
    let cnf = finite::Cnf::from(&c,3,z);
    // z and x force the negative literal of y. Making y true conflicts.
    assert_eq!(cnf.propagate(&[]).unwrap_err()[4], [0,2]);
    assert_eq!(cnf.propagate(&[4]).unwrap(), [6,7,5]);
}

#[test]
fn lrat_conflict_keeps_only_its_causes_in_trail_order() {
    let clauses = [[1,0,0],[-2,0,0],[-1,3,0],[2,4,0],[-3,5,0],[-5,-4,0],[6,0,0]];
    let ids = std::collections::BTreeMap::from([(5,19),(6,22)]);
    let mut trace = [(2,1),(1,0),(3,2),(4,3),(6,6),(5,4),(0,5)];
    assert_eq!(column::lrat_hints(&clauses,&ids,7,&trace), [2,1,3,4,5,19]);
    trace.swap(2,3);
    assert_eq!(column::lrat_hints(&clauses,&ids,7,&trace), [2,1,4,3,5,19]);
    assert_eq!(column::lrat_hints(&clauses,&ids,7,&[(0,5)]), [19]);
}

#[test]
fn signed_queues_keep_initial_units_and_learned_reasons_in_fifo_order() {
    for wire in [1, 7, 65535] {
        for assigned in [wire, -wire] {
            let state = column::assigned(false, assigned);
            let wake = column::wake(state[0]);
            assert_eq!(column::occurrence(-assigned), wake);
            assert_ne!(column::occurrence(assigned), wake);
            assert_eq!(state[wake], 0);
            assert_eq!(state[1-wake], 2);
        }
    }
    let mut c = finite::Circuit::default();
    c.inputs = 3;
    let mut cnf = finite::Cnf::from(&c, 2, 2);
    // Simulate the gaps left by child proofs. The two indexed rows are
    // (-3 or 4) and (-4 or -5). Both can be the first reason.
    cnf.index_lemma(&[3,-4], 11);
    cnf.index_lemma(&[4,5], 14);
    let high = [2,0];
    let low = [0,2];
    assert_eq!(&cnf.propagate(&[3]).unwrap_err()[3..], &[high,high,low]);
    assert_eq!(&cnf.propagate(&[5]).unwrap_err()[3..], &[low,low,high]);
    assert_eq!(cnf.propagate(&[3,5]).unwrap(), [11,14]);
    assert_eq!(cnf.propagate(&[5,3]).unwrap(), [14,11]);
    assert_eq!(cnf.propagate(&[3,5,-3]).unwrap_err()[3], low);
    cnf.index_lemma(&[-3], 17);
    assert_eq!(cnf.propagate(&[-3]).unwrap(), [17]);
    assert_eq!(cnf.propagate(&[5]).unwrap(), [17,14,11]);
}

#[test]
fn lrat_assumptions_use_final_values_and_first_wake_order() {
    let mut c = finite::Circuit::default();
    c.inputs = 3;
    let mut cnf = finite::Cnf::from(&c, 2, 2);
    // 3 implies 4, while 5 implies not 4. The first implication
    // reached determines which proof ID the conflict must cite last.
    cnf.index_lemma(&[3,-4], 11);
    cnf.index_lemma(&[4,5], 14);
    let mut cases = vec![Vec::<i32>::new()];
    for _ in 0..4 {
        cases = cases.into_iter().flat_map(|prefix| {
            [3,-3,5,-5].map(|lit| {
                let mut v = prefix.clone();
                v.push(lit);
                v
            })
        }).collect();
        for a in &cases {
            let value = |wire| match a.iter().rev().find(|x| x.abs() == wire) {
                Some(x) if *x > 0 => [2,0],
                Some(_) => [0,2],
                None => [1,1],
            };
            let (x,y) = (value(3),value(5));
            match (x[0],y[0]) {
                (2,2) => {
                    let ids = if a[0].abs() == 3 { [11,14] } else { [14,11] };
                    assert_eq!(cnf.propagate(a).unwrap(),ids,"{a:?}");
                }
                pair => {
                    let end = match pair {
                        (2,_) => [[2,0],[2,0],[0,2]],
                        (_,2) => [[0,2],[0,2],[2,0]],
                        _ => [x,[1,1],y],
                    };
                    assert_eq!(&cnf.propagate(a).unwrap_err()[3..], &end, "{a:?}");
                }
            }
        }
    }
    assert_eq!(&cnf.propagate(&[]).unwrap_err()[3..], &[[1,1];3]);
}

#[test]
fn tied_nands_keep_each_unit_reason_in_propagation_order() {
    let mut c = finite::Circuit::default();
    c.inputs = 1;
    let mut last = 3;
    let gates = 32767;
    for _ in 0..gates {
        last = c.nand(last, last).unwrap();
    }
    let start = std::time::Instant::now();
    let cnf = finite::Cnf::from(&c, 3, last);
    let build = start.elapsed();
    let start = std::time::Instant::now();
    let reasons = cnf.propagate(&[]).unwrap();
    eprintln!("{gates} tied gates, CNF {build:?}, propagation {:?}", start.elapsed());
    assert_eq!(reasons.len(), gates + 2);
    assert_eq!(&reasons[..4], &[3*gates+3, 3*gates+4, 5, 3*gates+2]);
}

#[test]
fn lrat_assignment_pairs_distinguish_negative_units_from_padding() {
    use column::assigned;
    for (value, pair) in [
        (0, [1,1]), (1, [2,0]), (-1, [0,2]), (65535, [2,0]), (-65535, [0,2]),
        (i32::MAX, [2,0]), (i32::MIN, [0,2]),
    ] {
        assert_eq!(assigned(false, value), pair);
        assert_eq!(assigned(true, value), [0,0]);
    }
    let mut c = finite::Circuit::default();
    c.inputs = 1;
    assert_eq!(c.nand(3,3).unwrap(), 4);
    let cnf = finite::Cnf::from(&c, 2, 2);
    // For z = !x, either negative assumption satisfies (-x or -z).
    for (input, expected) in [
        (-3, [[0,2],[2,0]]), (4, [[0,2],[2,0]]),
        (3, [[2,0],[0,2]]), (-4, [[2,0],[0,2]]),
    ] {
        let values = cnf.propagate(&[input]).unwrap_err();
        assert_eq!(values[0], [0,0]);
        assert_eq!(&values[3..], &expected);
    }
    assert_eq!(cnf.propagate(&[-3,-4]).unwrap(), [3]);
    assert_eq!(cnf.propagate(&[3,4]).unwrap(), [5]);
}

#[test]
fn lrat_decisions_match_partial_assignments_and_learned_ids() {
    let rules = front::parse(include_str!("../bootstrap/lrat.omega")).unwrap();
    assert_eq!(native::render(&rules, true), include_str!("../src/generated_lrat.rs"));
    for a in -1..=1 {
        for b in -1..=1 {
            for c in -1..=1 {
                let signed = (0..8).map(|mask| [
                    if mask & 1 == 0 { 1 } else { -1 },
                    if mask & 2 == 0 { 13 } else { -13 },
                    if mask & 4 == 0 { 65535 } else { -65535 },
                ]);
                for clause in signed.chain([[7,-13,0],[-1,-2,0],[1,0,0],[0;3]]) {
                    let mut states = [0; 3];
                    let mut open = vec![];
                    let mut satisfied = false;
                    for (i, value) in [a,b,c].into_iter().enumerate() {
                        let pair = column::assigned(clause[i] == 0, value);
                        states[i] = pair[column::occurrence(clause[i])] as u64;
                        let truth = if clause[i] == 0 { 0 } else if value == 0 { 1 }
                            else if clause[i] * value > 0 { 2 } else { 0 };
                        assert_eq!(states[i], truth);
                        if clause[i] != 0 && value == 0 { open.push(i + 1); }
                        satisfied |= clause[i] * value > 0;
                    }
                    let expected = if satisfied || open.len() > 1 { 4 }
                        else { open.first().copied().unwrap_or(0) };
                    let literal = if (1..=3).contains(&expected) { clause[expected-1] } else { 0 };
                    assert_eq!(column::propagation(clause, states), (expected as u64, literal));
                }
            }
        }
    }
    assert_eq!(column::propagation([7,-13,0], [0,1,0]), (2,-13));
    assert_eq!(column::propagation([i32::MIN,0,0], [1,0,0]), (1,i32::MIN));
    assert_eq!(column::propagation([-1,-2,i32::MAX], [0,0,1]), (3,i32::MAX));
    assert_eq!(column::reason(true, 7, 0), 8);
    assert_eq!(column::reason(true, 7, 10), 10);
    assert_eq!(column::reason(false, 7, 10), 0);
    assert!(!column::displaced(7, 8));
    assert!(column::displaced(7, 10));
    assert_eq!(column::rup_split(false, true, false, false, false, 127, 35), (4, [35, -35]));
    assert_eq!(column::rup_split(false, true, false, false, false, 128, 35).0, 5);
    assert_eq!(column::rup_split(false, true, false, true, false, 128, 35).0, 2);
    assert_eq!(column::rup_split(false, true, false, false, true, 128, 35).0, 3);
    assert_eq!(column::rup_split(true, false, false, false, false, 128, 0).0, 1);
    assert_eq!(column::rup_split(false, false, false, false, false, 0, 0).0, 0);
    assert_eq!(column::rup_split(false, false, true, false, false, 128, 0).0, 6);
    assert_eq!(column::rup_split(true, false, true, false, false, 128, 0).0, 1);
}

#[test]
fn proof_search_falls_back_to_open_inputs_once_the_path_is_exhausted() {
    use column::{probe, Probe::*};
    assert_eq!(column::root_begin(true,0),3);
    assert_eq!(column::root_begin(false,2),0);
    assert_eq!(column::root_begin(false,u16::MAX),u16::MAX);
    assert_eq!(probe(0, 0, 0), Choice);
    for n in [1, 2, 64, 65535] {
        assert_eq!(probe(1, n, 0), Listed(n - 1));
        assert_eq!(probe(2, n, 320), Comparison(n - 1));
    }
    let mut lists = vec![[vec![], vec![]]; 12];
    lists[2][0].push(0);
    lists[3][1].push(1);
    lists[6][0].push(2);
    lists[8] = [vec![3],vec![4]];
    lists[11][1].push(5);
    assert_eq!(column::open_input(&lists,&[[1,1];12],12,12),None);
    assert_eq!(column::open_input(&lists,&[[1,1];12],11,12),Some(11));
    for kind in [1, 2] {
        for end in [0, 1, 2, 3] { assert_eq!(probe(kind, 0, end), Empty); }
        let mut values = [[1, 1]; 12];
        let mut end = 11;
        for expected in [Some(8), Some(6), Some(3), None] {
            let Sweep(start, stop) = probe(kind, 0, end) else { panic!() };
            assert_eq!(column::open_input(&lists, &values, start, stop), expected);
            if let Some(bit) = expected {
                values[bit as usize] = if bit == 6 { [2, 0] } else { [0, 2] };
                assert_eq!(column::open_input(&lists, &values, start, stop),
                    column::open_input(&lists, &values, 3, bit as usize));
                end = (bit as usize).max(4);
            }
        }
    }
}

#[test]
fn lrat_schedule_only_retains_written_rows_and_stops_at_errors() {
    use column::{Atom, LratError, LratHost, LratTarget, OrderBit, lrat_proof};
    #[derive(Default)]
    struct Target {
        written: Vec<Vec<i32>>,
        retained: Vec<(Vec<i32>,usize)>,
        stop: Option<usize>,
        compared: bool,
    }
    impl LratHost for Target {
        fn propagate(&self, a: &[i32]) -> std::result::Result<Vec<usize>,Vec<[u8;2]>> {
            if a == [7] || a == [8] { Err(vec![[1,1];16]) } else { Ok(vec![1]) }
        }
        fn choice(&self, _: Atom) -> Option<(u16,Atom,Atom)> { unreachable!() }
        fn inputs(&self, _: &[[u8;2]], _: &[u16]) -> (Vec<u16>,usize) { unreachable!() }
        fn open(&self, _: &[[u8;2]], _: usize, _: usize) -> Option<u16> { unreachable!() }
        fn record(&mut self, a: &[i32], h: Vec<usize>) -> Result<usize> {
            assert_eq!(h,[1]);
            let id = 9 + self.written.len();
            if self.stop == Some(id) { return Err("write".into()); }
            self.written.push(a.to_vec());
            Ok(id)
        }
    }
    impl LratTarget for Target {
        fn retain(&mut self, row: &[i32], id: usize) {
            assert_eq!(self.written[id-9],row);
            self.retained.push((row.to_vec(),id));
        }
        fn call_goal(&self, _: u16) -> Option<Atom> { None }
        fn comparison(&mut self) -> Option<(u16,[u16;64])> {
            if self.compared { return None; }
            self.compared = true;
            let mut word = [3;64];
            word[63] = 6;
            Some((8,word))
        }
        fn complement(&self, wire: u16) -> Option<u16> { (wire == 6).then_some(10) }
    }
    let order = [OrderBit {borrow: [65535,4,5], inputs: [3,4,5]}];
    let debit = [[2,4,1,2,3],[6,5,2,3,4]];
    let run = |t: &mut Target,bits: &[u16],n| lrat_proof(t,bits,&order,&debit,&[3,7],n,8);
    let mut t = Target::default();
    assert_eq!(run(&mut t,&[],1),Ok(13));
    assert_eq!(t.written,[vec![-65535,-4,5],vec![-6,5],vec![3],vec![-10],vec![]]);
    assert_eq!(t.retained,[ (vec![-65535,-4,5],9),(vec![-6,5],10),(vec![3],11),(vec![-10],12) ]);
    for failed in 0..t.written.len() {
        let mut stopped = Target { stop: Some(9+failed), ..Target::default() };
        assert_eq!(run(&mut stopped,&[],1),Err(LratError::Record("write".into())));
        assert_eq!(stopped.written,t.written[..failed]);
        assert_eq!(stopped.retained,t.retained[..failed]);
        assert_eq!(stopped.compared,failed >= 3);
    }
    let mut countdown = Target::default();
    assert_eq!(run(&mut countdown,&[3,4],1),Ok(9));
    assert_eq!(countdown.written,[Vec::<i32>::new()]);
    assert!(countdown.retained.is_empty() && !countdown.compared);
    assert_eq!(run(&mut Target::default(),&[],2),Err(LratError::Reason));
}

#[test]
fn proof_passes_keep_dependencies_before_the_root_and_skip_them_for_induction() {
    let source = front::parse(include_str!("../bootstrap/emit.omega")).unwrap();
    let witness = finite::encode(source.iter().find(|f| f.name == "finite_pass").unwrap()).unwrap();
    for mask in 0..16 {
        let sizes = std::array::from_fn(|phase| if mask & (1 << phase) != 0 { phase + 1 } else { 0 });
        for phase in 0..=4 {
            for at in [0, 1, 3, 4, 5, usize::MAX - 1, usize::MAX] {
                for induction in [false,true] {
                    let want = if induction { (6,0,phase,at) }
                        else if phase == 4 { (5,0,phase,at) }
                        else if at >= sizes[phase] { (0,0,phase+1,0) }
                        else { (phase as u64+1,at,phase,at+1) };
                    assert_eq!(column::finite_pass(induction,phase,at,sizes),want);
                    let inputs = [induction as u64,phase as u64,at as u64,
                        sizes[0] as u64,sizes[1] as u64,sizes[2] as u64,sizes[3] as u64];
                    assert_eq!(witness.observe(&inputs).unwrap(),
                        (true,vec![want.0,want.1 as u64,want.2 as u64,want.3 as u64]));
                }
            }
        }
    }
    for first in 3..=u16::MAX {
        let (stop, end) = column::root_limits(first, u16::MAX - 2);
        assert_eq!(end, 65536);
        assert_eq!((stop - 4) / 64, (first as usize - 3) / 64);
        assert_eq!((stop - 3) % 64, 0);
    }
    for (at,end,wire,stop,want) in [
        (0,3,3,67,1), (1,3,66,67,2), (2,3,67,67,2), (3,3,0,67,3),
        (usize::MAX-1,usize::MAX,1,67,usize::MAX), (usize::MAX,usize::MAX,1,67,usize::MAX),
    ] {
        assert_eq!(column::root_shift(at,end,wire,stop),want);
    }
}

#[test]
fn lrat_resume_requires_both_children_in_order_and_only_finishes_at_root() {
    use column::{resume, Resume::*};
    assert_eq!(resume(0,0,17), Done(17));
    for depth in [1,2,127,128] {
        assert_eq!(resume(depth,0,17), Negative(17));
        assert_eq!(resume(depth,17,21), Merge([17,21]));
        assert_eq!(resume(depth,17,17), Invalid);
        assert_eq!(resume(depth,17,16), Invalid);
        assert_eq!(resume(depth,0,0), Invalid);
    }
    assert_eq!(resume(0,1,2), Invalid);
    assert_eq!(resume(0,0,0), Invalid);
    assert_eq!(resume(129,0,7), Invalid);
    assert_eq!(resume(129,5,7), Invalid);
}

#[test]
fn lrat_separates_assumptions_and_reasons_even_on_the_last_empty_clause() {
    let fs = front::parse(include_str!("../bootstrap/rewrite.omega")).unwrap();
    let f = fs.iter().find(|f| f.name == "xor_site").unwrap();
    let b = finite::encode(f).unwrap();
    let verify = |text: &[u8]| omegamm0_core::verify_finite(&b.ocirc, &b.witness, text);
    verify(&b.lrat).unwrap();
    let text = std::str::from_utf8(&b.lrat).unwrap();
    let first = text.lines().next().unwrap();
    let last = text.lines().last().unwrap();
    assert!(first.split_once(" 0 ").unwrap().0.contains(" -"));
    assert_eq!(last.split_once(" 0 ").unwrap().0.split_whitespace().count(), 1);
    for row in [first, last] {
        let sep = row.find(" 0 ").unwrap();
        let mut missing = row.to_owned();
        missing.replace_range(sep..sep + 2, "");
        let damaged = text.replacen(row, &missing, 1);
        assert!(verify(damaged.as_bytes()).is_err());
    }
}

#[test]
fn lrat_partial_row_failure_preserves_bytes_and_number() {
    let mut proof = finite::Lrat::new(998);
    assert_eq!(proof.append(&[], vec![1]).unwrap(), 999);
    let prefix = proof.text.clone();
    for at in [0, 1, 2] {
        for invalid in [0, 1000, usize::MAX] {
            let mut ids = vec![9, 10, 999];
            ids[at] = invalid;
            assert_eq!(proof.append(&[1,-65535],ids).unwrap_err(),"PROOF_GAP: invalid RUP reason");
            assert_eq!(proof.text,prefix);
        }
    }
    assert_eq!(proof.append(&[1,-65535],vec![9,10,999]).unwrap(),1000);
    assert_eq!(proof.text,b"999 0 1 0\n1000 -1 65535 0 9 10 999 0\n");
}

#[test]
fn lrat_rejects_missing_reasons_and_rolls_back_oversized_rows() {
    let mut proof = finite::Lrat::new(7);
    for hints in [vec![], vec![1,0], vec![1,8]] {
        assert!(proof.append(&[3], hints).is_err());
        assert!(proof.text.is_empty());
    }
    assert_eq!(proof.append(&[7, -4], vec![5, 3]).unwrap(), 8);
    assert_eq!(proof.append(&[], vec![8, 2]).unwrap(), 9);
    assert_eq!(proof.text, b"8 -7 4 0 5 3 0\n9 0 8 2 0\n");
    assert!(proof.append(&[1; 129], vec![1]).is_err());
    assert_eq!(proof.append(&[1; 128], vec![1]).unwrap(), 10);
    for n in 11..=7+16384 {
        assert_eq!(proof.append(&[], vec![1]).unwrap(), n);
    }
    assert_eq!(proof.append(&[], vec![1]).unwrap_err(), "PROOF_GAP: RUP clause limit");
    let mut exact = finite::Lrat::new(4);
    let cap = 16*1024*1024;
    exact.text = b" ".repeat(cap - "5 0 1 0\n".len());
    // A bad reference fails before the byte check. Neither error spends ID 5.
    assert_eq!(exact.append(&[3],vec![4,5]).unwrap_err(), "PROOF_GAP: invalid RUP reason");
    assert_eq!(exact.append(&[3],vec![4]).unwrap_err(), "PROOF_GAP: LRAT byte limit");
    assert!(exact.text.iter().all(|&c| c == b' '));
    assert_eq!(exact.append(&[], vec![1]).unwrap(), 5);
    assert_eq!(exact.text.len(), cap);
    assert_eq!(exact.append(&[], vec![1]).unwrap_err(), "PROOF_GAP: LRAT byte limit");
    assert_eq!(exact.text.len(), cap);
}

#[test]
fn generated_gate_plans_follow_the_oc01_truth_table() {
    for x in [false, true] {
        for y in [false, true] {
            let inputs = [(1, false), (2, true), (3, x), (u16::MAX, y)];
            for (a, left) in inputs {
                for (b, right) in inputs {
                    let expected = [!left, left && right, left || right, left ^ right];
                    for (op, want) in expected.into_iter().enumerate() {
                        let plan = column::gate_plan(op as u8, a, b);
                        let mut wires = vec![false, left, right];
                        for step in plan.chunks_exact(2) {
                            let i = step[0] as usize;
                            let j = step[1] as usize;
                            let value = match (i, j) {
                                (0, 0) => break,
                                (0, b) => wires[b],
                                (a, 0) => !wires[a],
                                (a, b) => !(wires[a] && wires[b]),
                            };
                            wires.push(value);
                        }
                        assert!(wires.len() > 3);
                        assert_eq!(*wires.last().unwrap(), want, "{op}({a}, {b})");
                    }
                }
            }
        }
    }
}

#[test]
fn actual_gate_outputs_follow_the_serialized_nands() {
    let mut c = finite::Circuit::default();
    c.inputs = 2;
    for a in 1..=4 {
        for b in 1..=4 {
            for op in 0..=3 {
                let out = column::emit_gate(&mut c, op, a, b).unwrap();
                let bytes = c.bytes(2, out);
                assert_eq!(column::emit_gate(&mut c, op, a, b).unwrap(), out);
                assert_eq!(c.bytes(2, out), bytes);
                for args in 0..4 {
                    let v = nand_values(&bytes, &[args & 1 != 0, args & 2 != 0]);
                    let (x, y) = (v[a as usize], v[b as usize]);
                    assert_eq!(v[out as usize], [!x, x && y, x || y, x ^ y][op as usize]);
                }
            }
        }
    }
    let mut full = finite::Circuit::default();
    full.inputs = u16::MAX - 3;
    let last = column::emit_gate(&mut full, 0, 3, 3).unwrap();
    assert_eq!(last, u16::MAX);
    assert_eq!(column::emit_gate(&mut full, 0, last, last).unwrap(), 3);
    assert_eq!(column::emit_gate(&mut full, 1, 2, last).unwrap(), last);
    assert_eq!(column::emit_gate(&mut full, 2, 3, 4).unwrap_err(), "PROOF_GAP: OC01 wire capacity");
}

#[test]
fn binary_records_match_little_endian_fields() {
    use column::{gate_record, oc_header, os_header, site_record, wire_record, witness_record};
    assert_eq!(oc_header(256, 0x1234, 255, u16::MAX), *b"OC01\x00\x01\x34\x12\xff\x00\xff\xff");
    assert_eq!(os_header(), *b"OS01");
    for w in 0..=u16::MAX {
        let [a, b] = w.to_le_bytes();
        assert_eq!(wire_record(w), [a, b]);
        assert_eq!(gate_record(w, w), [a, b, a, b]);
        assert_eq!(gate_record(w, !w), [a, b, !a, !b]);
    }
    assert_eq!(site_record([0x0201, 0x0403, 0x0605, 0x0807, 0x0a09]),
        [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]);
    for w in [0u64, 255, 256, 65535, 65536, 0xfedc_ba98_7654_3210, u64::MAX] {
        assert_eq!(witness_record(w), w.to_le_bytes());
    }
}

#[test]
fn os01_requires_a_complete_ordered_xor_and_keeps_only_used_inputs() {
    use column::{REBUILD, rewire, xor_site};
    assert_eq!(xor_site(3, 6, 3, 3, 4, 5, u16::MAX), Some([u16::MAX, 3, 4, 5, u16::MAX]));
    for (op, last, a, b, n, t, z) in [
        (2, 6, 3, 3, 4, 5, 6), (3, 5, 3, 3, 4, 5, 6),
        (3, 6, 1, 1, 4, 5, 6), (3, 6, 2, 2, 4, 5, 6),
        (3, 6, 3, 4, 5, 6, 7), (3, 6, 3, 3, 3, 5, 6),
        (3, 6, 3, 3, 5, 4, 6), (3, 6, 3, 3, 4, 5, 5),
    ] {
        assert_eq!(xor_site(op, last, a, b, n, t, z), None);
    }
    for live in [false, true] {
        assert_eq!(rewire(5, 5, 3, live), [1, 3, 0]);
    }
    assert_eq!(rewire(3, 4, 0, false), [0, 0, 0]);
    assert_eq!(rewire(3, 4, 0, true), [REBUILD, 3, 4]);
}

#[test]
fn os01_pull_site_consumes_only_the_current_output() {
    use column::pull_site;
    let max = u16::MAX;
    assert_eq!(pull_site(1, 0, 0, 0), Some((0, 0)));
    assert_eq!(pull_site(max, 65535, max, max), Some((65534, max)));
    assert_eq!(pull_site(max, 65535, max - 1, 3), Some((65535, 0)));
    for (last, x) in [(0, 3), (5, 0), (6, 0), (7, 3)] {
        assert_eq!(pull_site(6, 1, last, x), None);
    }

    let mut pending = &[(6, 3), (9, 4)][..];
    for (z, bound) in [(10, 0), (9, 4), (8, 0), (7, 0), (6, 3), (5, 0)] {
        let (last, x) = pending.last().copied().unwrap_or_default();
        let (left, input) = pull_site(z, pending.len(), last, x).unwrap();
        assert_eq!(input, bound);
        pending = &pending[..left];
    }
    assert!(pending.is_empty());
}

#[test]
fn os01_rewrites_both_lanes_only_after_aliasing_the_mediant_arguments() {
    let src = "module mm1::mediant;
        fn mediant(a:Reg[2,8],b:Reg[2,8])->Reg[2,8] witness(a=[1,3],b=[1,2])
        requires a[0]<=127 && 1<=a[1] && a[1]<=127 && b[0]<=127 && 1<=b[1] && b[1]<=127
        ensures forall i in 0..2 => result[i]==a[i]+b[i] {return a+b;}
        module mm1::scale;
        fn rescale(p:Reg[2,8])->Reg[2,8] witness(p=[1,3])
        requires p[0]<=127 && 1<=p[1] && p[1]<=127
        ensures forall i in 0..2 => result[i]==p[i]+p[i] {return mm1::mediant::mediant(p,p);}";
    let fs = front::parse(src).unwrap();
    let plain = finite::encode(&fs[0]).unwrap();
    assert!(plain.substitution.is_none());
    assert_eq!(plain.observe(&[1,3,1,2]).unwrap(), (true, vec![2,5]));
    let b = finite::encode(&fs[1]).unwrap();
    let sub = b.substitution.as_ref().unwrap();
    assert_eq!(sub.sites, 128);
    assert!(b.ocirc.len() < sub.before.len());
    assert_public_images(&b);
    assert_eq!([b.result[0][0], b.result[1][0]], [1, 1]);
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for [x,y] in [[1,3], [0,1], [127,127], [37,101]] {
        assert_eq!(b.observe(&[x,y]).unwrap(), (true, vec![2*x, 2*y]));
    }
    assert!(b.observe(&[128,1]).is_err());
    assert!(b.observe(&[0,0]).is_err());
}

#[test]
fn decimal_append_reuses_one_checked_rule_and_preserves_shared_gates() {
    let f = front::parse(include_str!("../bootstrap/tokens.omega"))
        .unwrap()
        .into_iter()
        .find(|f| f.name == "decimal_append")
        .unwrap();
    let b = finite::encode(&f).unwrap();
    assert_public_images(&b);
    let mut s = b.substitution.unwrap();
    let map = s.checked(&b.ocirc).unwrap();
    let old = u16::from_le_bytes([s.before[6], s.before[7]]) as usize;
    let start = 4 + 2 * old;
    assert_eq!(s.sites, 3 * 64);
    assert!(b.ocirc.len() < s.before.len());
    assert_eq!(s.plan.len(), start + 10 * s.sites);
    let mut shared = false;
    let mut dropped = false;
    for row in s.plan[start..].chunks_exact(10) {
        let field = |i: usize| u16::from_le_bytes([row[i], row[i + 1]]);
        assert_eq!(map.image(field(0)), Some(1));
        shared |= map.image(field(4)).is_some();
        dropped |= map.image(field(6)).is_none();
    }
    assert!(shared && dropped);
    assert_ne!(s.result, b.result);

    let last = s.plan.split_off(s.plan.len() - 10);
    assert!(s.checked(&b.ocirc).is_err());
    s.plan.extend(last);
    s.plan[start..start + 20].rotate_left(10);
    assert!(s.checked(&b.ocirc).is_err());
    s.plan[start..start + 20].rotate_left(10);
    s.checked(&b.ocirc).unwrap();

    let mut damaged = b.ocirc.clone();
    damaged[10..12].copy_from_slice(&1u16.to_le_bytes());
    assert!(s.checked(&damaged).is_err());
    s.plan[start + 2] ^= 1;
    assert!(s.checked(&b.ocirc).is_err());
    s.plan[start + 2] ^= 1;
    s.lemma[8] = 3;
    assert!(s.checked(&b.ocirc).is_err());
    s.lemma[8] = 2;
    s.lrat.clear();
    assert!(s.checked(&b.ocirc).is_err());
}

#[test]
fn xor_rewrite_checks_both_exits_and_skips_distinct_inputs() {
    let add = front::parse(ADD).unwrap().remove(0);
    let ordinary = finite::encode(&add).unwrap();
    assert!(ordinary.substitution.is_none());
    assert_eq!(ordinary.observe(&[0, 1]).unwrap(), (true, vec![1]));
    let src = FIRE
        .replace(
            "(s[i] - den[i]) + num[i]",
            "(s[i] - den[i]) + (s[i] - den[i])",
        )
        .replace("(s - den) + num", "(s - den) + (s - den)");
    let guarded = front::parse(&src).unwrap().remove(0);
    let b = finite::encode(&guarded).unwrap();
    assert_public_images(&b);
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    let mut args = [0; 24];
    args[0] = 3;
    args[8] = 2;
    assert_eq!(
        b.observe(&args).unwrap(),
        (true, vec![2, 0, 0, 0, 0, 0, 0, 0])
    );
    args[8] = 4;
    assert_eq!(
        b.observe(&args).unwrap(),
        (false, vec![3, 0, 0, 0, 0, 0, 0, 0])
    );
    let mut s = b.substitution.unwrap();
    let first = 3 + u16::from_le_bytes([s.before[4], s.before[5]]);
    let pos = 4 + 2 * usize::from(s.result[0][0] - first);
    s.plan[pos..pos + 2].fill(0);
    assert!(s.checked(&b.ocirc).is_err());
}

#[test]
fn inline_events_cover_empty_phases_and_the_last_check() {
    use column::CallItem::*;
    for args in 0..=3 {
        for nodes in 0..=2 {
            for pre in 0..=2 {
                for local in [0, 1, 3, 4096] {
                    for lanes in [0, 1, 3, 64] {
                        let mut call = column::Call { phase: 1, done: 0 };
                        let counts = [args, nodes, pre, local, lanes];
                        for i in 0..args {
                            assert_eq!(call.step(counts), Some(Argument(if i == 0 { 0 } else { 8 }, i)));
                        }
                        assert_eq!(call.step(counts), Some(Close(5)));
                        for i in 0..nodes { assert_eq!(call.step(counts), Some(Node(i))); }
                        for i in 0..pre { assert_eq!(call.step(counts), Some(Premise(i))); }
                        for i in 0..local { assert_eq!(call.step(counts), Some(Check(i))); }
                        for i in 0..lanes { assert_eq!(call.step(counts), Some(Result(i))); }
                        assert_eq!(call.step(counts), None);
                        assert_eq!(call.step(counts), None);
                    }
                }
            }
        }
    }
}

#[test]
fn inline_binds_nested_inputs_before_unused_checks_and_outputs() {
    let src = "fn advance(x:Nat[8])->Nat[8] requires x<=254
        ensures result==x+1 {return x+1;}
        fn pair(x:Nat[8],y:Nat[8])->Reg[2,8] requires x<=253 && y<=254
        ensures result==[y,x] {let ignored=advance(advance(x)); return [y,x];}
        fn outer(p:Reg[2,8])->Reg[2,8] witness(p=[10,11])
        requires p[1]<=253 && p[0]<=254 ensures result==p
        {return pair(p[1],p[0]);}";
    let f = front::parse(src).unwrap().pop().unwrap();
    use front::Atom::{Const, Param, Temp};
    assert_eq!(f.result, [Param(0), Param(1)]);
    assert_eq!(f.nodes.len(), 2);
    assert_eq!(check_reason(&f, (Temp(0), Const(254))), Some("call precondition"));
    assert_eq!(check_reason(&f, (Temp(1), Const(255))), Some("bit width"));
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
    for p in [[0,0], [10,11], [254,253]] {
        let expected = (true, p.to_vec());
        assert_eq!(native::interpret(&f, &p).unwrap(), expected);
        assert_eq!(circuit.observe(&p).unwrap(), expected);
    }
    for p in [[255,0], [0,254]] {
        assert!(native::interpret(&f, &p).is_err());
        assert!(circuit.observe(&p).is_err());
    }
}

#[test]
fn inline_permutations_keep_zero_node_results_and_repeated_arguments_in_order() {
    use front::Atom::Param;
    let src = "fn cycle_axes(p:Reg[3])->Reg[3]
        witness(p=[1,2,3]) requires forall i in 0..3 => p[i]<=9
        ensures result==[p[1],p[2],p[0]] {return [p[1],p[2],p[0]];}
        fn twice(p:Reg[3])->Reg[3]
        witness(p=[1,2,3]) requires forall i in 0..3 => p[i]<=9
        ensures result==[p[2],p[0],p[1]] {return cycle_axes(cycle_axes(p));}
        fn swap(x:U64,y:U64)->Reg[2] requires x<=9 && y<=9
        ensures result==[y,x] {return [y,x];}
        fn repeat(p:Reg[3])->Reg[3] witness(p=[1,2,3])
        requires forall i in 0..3 => p[i]<=9 ensures result==[p[2],p[0],p[0]]
        {let a=swap(p[0],p[2]); let b=swap(a[1],a[1]); return [a[0],b[0],b[1]];}";
    let fs = front::parse(src).unwrap();
    for (f, last) in [(&fs[1], 1), (&fs[3], 0)] {
        assert!(f.nodes.is_empty());
        assert_eq!(f.result, [Param(2), Param(0), Param(last)]);
        assert_eq!(f.checks.len(), 2 + last);
        proof::validate(f).unwrap();
        let b = finite::encode(f).unwrap();
        omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
        for p in [[1,2,3], [9,0,4], [6,6,6]] {
            let expected = (true, vec![p[2], p[0], p[last]]);
            assert_eq!(native::interpret(f, &p).unwrap(), expected);
            assert_eq!(b.observe(&p).unwrap(), expected);
        }
    }
}

#[test]
fn inline_inherited_pair_tracks_caller_temporaries_in_reverse_order() {
    use front::Atom::Temp;
    let source = "fn ordered(a:U64,b:U64)->U64 witness(a=1,b=2)
        requires a<=b ensures result==a {return a;}
    fn middle(a:U64,b:U64)->Reg[3] witness(a=1,b=7)
        requires a<=3 && 5<=b && b<=9 ensures result==[b+1,a+1,a+1] {
        let p=a+1; let q=b+1; let ignored=ordered(p,q);
        return [q,p,p];
    }
    fn enclosing(x:U64,y:U64)->Reg[3] witness(x=7,y=1)
        requires y<=3 && 5<=x && x<=9 ensures result==[x+1,y+1,y+1] {
        let first=x+1; return middle(y,x);
    }";
    let f = front::parse(source).unwrap().pop().unwrap();
    assert_eq!(f.nodes.len(), 2);
    assert_eq!(f.result, [Temp(0), Temp(1), Temp(1)]);
    assert_eq!(check_reason(&f, (Temp(1), Temp(0))), Some("call precondition"));
    assert!(!check_reason(&f, (Temp(0), Temp(1))).is_some());
    proof::validate(&f).unwrap();
    let cert = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
    for x in 5..=9 {
        for y in 0..=3 {
            let want = (true, vec![x+1, y+1, y+1]);
            assert_eq!(native::interpret(&f, &[x, y]).unwrap(), want);
            assert_eq!(cert.observe(&[x, y]).unwrap(), want);
        }
    }
    let wrong = front::parse(&source.replace("ordered(p,q)", "ordered(q,p)")).unwrap().pop().unwrap();
    assert_eq!(check_reason(&wrong, (Temp(0), Temp(1))), Some("call precondition"));
    assert!(native::interpret(&wrong, &[7,1]).unwrap_err().contains("call precondition"));
    assert!(proof::validate(&wrong).is_err());
    assert!(finite::encode(&wrong).is_err());
}

#[test]
fn local_word_obligations_preserve_the_operand_and_exact_limit() {
    use column::{Atom::{Const, Param, Temp}, Op, WordLimit::*};
    for a in [Param(3), Temp(4095), Const(u64::MAX)] {
        for bits in 0..=4096 {
            let expected = (bits < 64).then(|| ((a, Const((1u64 << bits) - 1)), 1));
            assert_eq!(column::obligation(a, Bits(bits)), expected);
        }
        for n in [0, 1, 63, 255, u64::MAX] {
            assert_eq!(column::obligation(a, Index(n)), Some(((a, Const(n)), 2)));
        }
        assert_eq!(column::obligation(a, Exact(Op::Add)), Some(((a, Const(0)), 3)));
        assert_eq!(column::obligation(a, Exact(Op::Sub)), Some(((a, Const(0)), 4)));
    }
}

#[test]
fn inline_unused_narrow_sum_keeps_the_first_bound_reason() {
    use front::Atom::{Const, Temp};
    let src = "fn sink(x:Nat[8])->U64 requires x<=255 ensures result==0 {return 0;}
        fn add(x:Nat[8])->U64 requires x<=255 ensures result==0 {
            let y=x+1; let z=sink(y); return 0;
        }
        fn caller(x:Nat[8])->U64 witness(x=1) requires x<=255 ensures result==0 {
            let unused=add(x); return 0;
        }";
    let f = front::parse(src).unwrap().pop().unwrap();
    assert_eq!(f.nodes.len(), 1);
    assert_eq!(check_reason(&f, (Temp(0), Const(255))), Some("bit width"));
    assert_eq!(native::interpret(&f, &[254]).unwrap(), (true, vec![0]));
    assert!(native::interpret(&f, &[255]).unwrap_err().contains("bit width"));
    assert!(proof::validate(&f).is_err());
    assert!(finite::encode(&f).is_err());
}

#[test]
fn inline_full_bound_table_accepts_only_duplicates() {
    let params = (0..65).map(|i| format!("x{i}:Reg[64,8]")).collect::<Vec<_>>().join(",");
    let calls = (0..64).map(|i| format!("let y{i}=sink(x{i});")).collect::<String>();
    let src = format!("fn sink(v:Reg[64,8])->U64 requires v[0]<=255 ensures result==0 {{return 0;}}
        fn caller({params})->U64 requires x0[0]<=255 ensures result==0 {{
            {calls} return sink(x0);
        }}");
    let f = front::parse(&src).unwrap().pop().unwrap();
    assert_eq!(f.checks.len(), 4096);
    let over = src.replace("return sink(x0)", "return sink(x64)");
    assert!(front::parse(&over).unwrap_err().starts_with("CAPACITY: local bounds at token "));
}

#[test]
fn local_bounds_share_capacity_in_either_order() {
    let params = (0..64).map(|i| format!("x{i}:Reg[64,8]")).collect::<Vec<_>>().join(",");
    let calls = (0..64).map(|i| format!("let y{i}=sink(x{i});")).collect::<String>();
    let parse = |body: &str| front::parse(&format!(
        "fn sink(v:Reg[64,8])->U64 requires v[0]<=255 ensures result==0 {{return 0;}}
         fn caller({params},a:Nat[128],b:Nat[128])->U64 requires x0[0]<=255 ensures result==0 {{
            {body} return 0;
         }}"));
    for expression in ["x0[0]+x0[0]", "a+b", "a-b"] {
        let extra = format!("let tail={expression};");
        for body in [format!("{calls}{extra}"),format!("{extra}{calls}")] {
            assert!(matches!(parse(&body), Err(e) if e.starts_with("CAPACITY: local bounds at token ")),
                "accepted an extra local check or reported the wrong error for {expression}");
        }
    }
    let duplicate = format!("{calls} let last=sink(x0);");
    assert_eq!(parse(&duplicate).unwrap().pop().unwrap().checks.len(),4096);
}

fn check_reason(f: &front::Function, key: front::Bound) -> Option<&'static str> {
    f.checks.iter().find(|r| r.0 == key).map(|r| r.1.text())
}

#[test]
fn local_order_matches_complete_keys_and_keeps_the_first_reason() {
    use front::Atom::*;
    let atoms = [Param(0), Param(1), Param(4095), Const(0), Const(1), Const(1 << 63),
        Const(u64::MAX), Temp(0), Temp(1), Temp(4095)];
    let mut keys = Vec::new();
    for a in atoms {
        for b in atoms { keys.push((a,b)); }
    }
    for &k in &keys {
        for &other in &keys {
            let want = if k < other { 1 } else if k > other { 2 } else { 0 };
            assert_eq!(column::edge_order(k,other),want);
        }
    }
    for step in [1, 37, 99] {
        let mut checks = column::empty_checks();
        let mut expected = std::collections::BTreeMap::new();
        for i in 0..200 {
            let key = keys[(i*step)%100];
            let why = if i%3 == 0 { column::Origin::Width } else { column::Origin::Call };
            assert!(column::register(&mut checks,key,why));
            expected.entry(key).or_insert(why);
            assert!(checks.ordered().iter().copied().eq(expected.iter().map(|(&k,&v)| (k,v))));
        }
    }
}

#[test]
fn inlined_checks_keep_the_first_origin_and_skip_empty_widths() {
    use column::{apply_local, Local, Origin::*, WordLimit};
    use front::Atom::*;
    let mut table = front::Checks::default();
    assert!(apply_local(&mut table,Local::Width(None)));
    assert!(apply_local(&mut table,Local::Word(Temp(18),WordLimit::Bits(64))));
    assert!(table.ordered().is_empty());
    assert_eq!(table.prefix,0);
    let reasons = [Width,Index,Overflow,Underflow,Call,Call];
    for (i,reason) in reasons.into_iter().enumerate() {
        let key = (Temp(i),Const(0));
        let inherited = (i < 5).then_some(reason);
        assert!(apply_local(&mut table,Local::Call((key,inherited))));
        assert!(apply_local(&mut table,Local::Width(Some(key))));
        assert_eq!(table.ordered()[i],(key,reason));
    }
    assert_eq!(table.prefix,6);
    assert_eq!(table.ordered().len(),6);
}

#[test]
fn bound_registration_preserves_reasons_and_both_ends_at_capacity() {
    use front::Atom::*;
    let mut table = front::Checks::default();
    let first = (Temp(2), Temp(7));
    assert!(column::register(&mut table,first,column::Origin::Call));
    assert_eq!(table.prefix,8);
    assert!(column::register(&mut table,(Temp(10),Param(2)),column::Origin::Width));
    assert_eq!(table.prefix,11);
    for i in 2..4096 {
        assert!(column::register(&mut table,(Param(i),Const(7)),column::Origin::Index));
    }
    let saved = table.ordered();
    assert!(column::apply_local(&mut table,column::Local::Call((first,Some(column::Origin::Underflow)))));
    assert!(!column::apply_local(&mut table,column::Local::Call(((Temp(7),Temp(2)),None))));
    assert!(!column::register(&mut table,(Const(10),Temp(12)),column::Origin::Call));
    assert_eq!(table.ordered(),saved);
    assert_eq!(table.prefix,11);
}

#[test]
fn checked_binding_separates_node_capacity_from_local_capacity() {
    use column::{Atom::*, Full, Node::Binary, Op::Add, WordCache};
    let mut table = front::Checks::default();
    let mut nodes = Vec::new();
    let mut index = column::node_index();
    let views = column::projections();
    let mut cache = WordCache::Off;
    let add = Binary(Add,Param(0),Const(1));
    let exchanged = Binary(Add,Const(1),Param(0));
    let miss = Binary(Add,Param(1),Const(1));
    let mut bind = |node, width, table: &mut front::Checks|
        index.bind_checked(&mut nodes,node,4095,0,&mut cache,&views,false,Some(width),table);
    assert_eq!(bind(add,8,&mut table), Ok(Temp(0)));
    for i in 1..4096 {
        assert!(column::register(&mut table,(Param(i),Const(7)),column::Origin::Index));
    }
    let prior = table.ordered();
    assert_eq!(bind(exchanged,8,&mut table), Ok(Temp(0)));
    assert_eq!(bind(add,7,&mut table), Err(Full::Bounds));
    assert_eq!(bind(miss,8,&mut table), Err(Full::Nodes));
    assert_eq!(bind(add,64,&mut table), Ok(Temp(0)));
    assert_eq!(nodes,[add]);
    assert_eq!(table.prefix,1);
    assert_eq!(table.ordered(),prior);
}

#[test]
fn rejected_width_does_not_insert_a_node_or_claim_its_slot() {
    use column::{Atom::*, Full, Node::Binary, Op::Add, WordCache};
    let mut checks = front::Checks::default();
    let mut nodes = Vec::new();
    let mut index = column::node_index();
    let views = column::projections();
    let mut cache = WordCache::Off;
    let first = Binary(Add, Param(0), Const(1));
    let second = Binary(Add, Param(1), Const(1));
    assert_eq!(
        index.bind_checked(&mut nodes, first, 4094, 0, &mut cache, &views, false, Some(8), &mut checks),
        Ok(Temp(0))
    );
    for i in 1..4096 {
        assert!(column::register(&mut checks, (Param(i), Const(7)), column::Origin::Index));
    }
    let prior = checks.ordered();
    assert_eq!(
        index.bind_checked(&mut nodes, second, 4094, 1, &mut cache, &views, false, Some(8), &mut checks),
        Err(Full::Bounds)
    );
    assert_eq!(nodes, [first]);
    assert_eq!(index.get(&second.lookup_key()), None);
    assert_eq!(checks.ordered(), prior);
    assert_eq!(checks.prefix, 1);
    assert_eq!(
        index.bind_checked(&mut nodes, second, 4094, 1, &mut cache, &views, false, Some(64), &mut checks),
        Ok(Temp(1))
    );
    assert_eq!(nodes, [first, second]);
    assert_eq!(index.get(&second.lookup_key()), Some(1));
    assert_eq!(checks.ordered(), prior);
}

#[test]
fn local_bounds_keep_the_first_reason_for_the_same_borrow() {
    for (body, reason) in [
        ("return gap(a,b);", "call precondition"),
        ("let t=gap(a,b); return a-b;", "call precondition"),
        ("let t=a-b; return gap(a,b);", "multiword underflow"),
    ] {
        let src = format!(
            "fn gap(x:Nat[128],y:Nat[128])->Nat[128] requires y<=x ensures result==x-y {{return x-y;}}
             fn outer(a:Nat[128],b:Nat[128])->Nat[128] requires 0<=a[0] ensures result==a-b {{ {body} }}");
        let f = front::parse(&src).unwrap().pop().unwrap();
        assert_eq!(f.checks.len(),1);
        assert_eq!(f.checks.first().map(|r| r.1.text()),Some(reason));
        assert_eq!(native::interpret(&f, &[0,1,1,0]).unwrap(), (true,vec![u64::MAX,0]));
        assert!(native::interpret(&f, &[0,0,1,0]).unwrap_err().contains(reason));
        assert!(proof::validate(&f).is_err());
    }
}

#[test]
fn a_hidden_pair_does_not_disclose_its_shape_before_the_path_matches() {
    let src = "module lib::pair;
        fn pick(x:U64)->(bool,U64) witness(x=3) requires x<=16
        ensures result.0==true ==> (1<=x && result.1==x)
        ensures result.0==false ==> (exists i in 0..1 => x<1) && result.1==0
        {if 1<=x {return (true,x);} else {return (false,0);}}
        module client; fn use(x:U64)->U64 witness(x=1) requires x<=3 ensures result==0 {return TARGET(bad);}";
    for name in ["pick", "lib::pairs::pick", "pair::pick"] {
        assert_eq!(front::parse(&src.replace("TARGET", name)).unwrap_err(),
            "TYPE_ERROR: no earlier function pick in scope at token 124");
    }
    assert_eq!(front::parse(&src.replace("TARGET", "lib::pair::pick")).unwrap_err(),
        "TYPE_ERROR: pick is not a straight-line function");
}

#[test]
fn inline_rejects_loops_and_paired_results_before_reading_arguments() {
    for def in [
        "fn f(x:U64)->U64 requires x<=16 ensures result<5
         {while x>=4 invariant x<=17 decreases x {x=x-2;} return x;}",
        "fn f(x:U64)->(bool,U64) requires x<=16
         ensures result.0==true ==> (1<=x && result.1==x)
         ensures result.0==false ==> (exists i in 0..1 => x<1) && result.1==0
         {if 1<=x {return (true,x);} else {return (false,0);}}",
    ] {
        let src = format!("{def} fn caller(x:U64)->U64 requires x<=1 ensures result==0 {{return f();}}");
        assert_eq!(front::parse(&src).unwrap_err(), "TYPE_ERROR: f is not a straight-line function");
    }
}

#[test]
fn nested_calls_share_checked_operations() {
    let src = "module m;
        fn inc(a:U64)->U64 witness(a=1) requires a<=10 ensures result==a+1 { return a+1; }
        fn pair(x:U64)->U64 witness(x=0) requires x<=9 ensures result==inc(inc(x)) {
            let other=inc(x);
            return inc(inc(x));
        }";
    let fs = front::parse(src).unwrap();
    let f = &fs[1];
    assert_eq!(f.nodes.len(), 2);
    proof::validate(f).unwrap();
    let b = finite::encode(f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for i in 0..=9 {
        let expected = (true, vec![i + 2]);
        assert_eq!(native::interpret(f, &[i]).unwrap(), expected);
        assert_eq!(b.observe(&[i]).unwrap(), expected);
    }
    assert!(b.observe(&[10]).is_err());
}

#[test]
fn call_bounds_are_checked_even_when_the_result_is_dead() {
    let src="fn entry(x:U64)->U64 witness(x=1) requires x<=255 ensures result==0 { return 0; }
             fn via(y:U64)->U64 witness(y=1) requires y<=255 ensures result==0 { let z=entry(y); return 0; }
             fn use_it(z:U64)->U64 witness(z=1) requires z<=256 ensures result==0 { return via(z); }";
    let mut f = front::parse(src).unwrap().pop().unwrap();
    assert_eq!(f.requires.len(), 1);
    assert_eq!(f.checks.len(), 1);
    assert_eq!(native::interpret(&f, &[255]).unwrap().1, [0]);
    assert!(
        native::interpret(&f, &[256])
            .unwrap_err()
            .contains("call precondition")
    );
    assert!(
        proof::validate(&f)
            .unwrap_err()
            .contains("call precondition")
    );
    assert!(finite::encode(&f).is_err());
    let err = scout::prepare(&mut f, |_, _, query, _| {
        assert!(query.contains("(and active (bvugt x0 (_ bv255 64)))"));
        Ok(model(256))
    })
    .unwrap_err();
    assert!(
        err.contains("COUNTEREXAMPLE") && err.contains("call precondition") && err.contains("256"),
        "{err}"
    );
}

#[test]
fn calls_respect_scope_arity_and_shape() {
    let register =
        "fn id(x:Reg[1])->Reg[1] witness(x=[2]) requires x<=x ensures result==x { return x; }";
    let call = "fn next(x:Reg[1])->Reg[1] witness(x=[1]) requires x<=x ensures result==x { return id(x); }";
    let f = front::parse(&format!("{register}{call}"))
        .unwrap()
        .pop()
        .unwrap();
    proof::validate(&f).unwrap();
    assert_eq!(native::interpret(&f, &[9]).unwrap().1, [9]);
    let first_argument = front::parse(&format!("{register}{}", call.replace("id(x)", "id(x[0])")))
        .unwrap_err();
    assert!(first_argument.starts_with("TYPE_ERROR: argument 1 of id at token "));
    assert_eq!(
        front::parse(&format!("{register}{}", call.replace("id(x)", "id(x[0],x)")))
            .unwrap_err(),
        first_argument,
    );
    for invalid in [
        format!("{call}{register}"),
        format!("{register} module other; {call}"),
        format!("{register}{}", call.replace("id(x)", "next(x)")),
        format!("{register}{}", call.replace("id(x)", "id(x,x)")),
        format!("{register}{}", call.replace("id(x)", "id()")),
    ] {
        assert!(front::parse(&invalid).is_err(), "{invalid}");
    }
}

#[test]
fn unused_inlined_arithmetic_still_consumes_capacity() {
    let decl = "fn big(x:Reg[64])->Reg[64] requires x<=x ensures result==x { let y=x";
    let caller =
        "fn outer(x:Reg[64])->Reg[64] requires x<=x ensures result==x { let z=big(x); return x; }";
    for (n, ok) in [(32, true), (33, false)] {
        let src = format!("{decl}{}; return x; }} {caller}", "+x".repeat(n));
        let parsed = front::parse(&src);
        if ok {
            assert_eq!(parsed.unwrap()[1].nodes.len(), 2048);
        } else {
            assert!(parsed.unwrap_err().starts_with("CAPACITY: SSA node"));
        }
    }
}

#[test]
fn call_proofs_split_on_the_argument_instead_of_the_first_parameter() {
    let src = "fn digit(a:U64)->U64 witness(a=1) requires a<=5 ensures result==a { return a; }
        fn pick(unused:U64, b:U64)->U64 witness(unused=0,b=7)
        requires unused<=1 && b<=255
        ensures result==select(b<=127,3,5) { return digit(select(b<=127,3,5)); }";
    let f = front::parse(src).unwrap().pop().unwrap();
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for i in 0..=255 {
        assert_eq!(
            b.observe(&[0, i]).unwrap().1,
            [if i <= 127 { 3 } else { 5 }]
        );
    }
    let bad = src.replace("3,5", "3,6");
    let rejected = front::parse(&bad).unwrap().pop().unwrap();
    assert!(proof::validate(&rejected).is_err());
    assert!(finite::encode(&rejected).is_err());
}

#[test]
fn composed_lexer_handles_words_operators_comments_and_unicode() {
    for a in 0..=u8::MAX {
        for b in 0..=u8::MAX {
            for c in [0, b'>'] {
                let class = expected_kind(a);
                let span = expected_compound(a, b, c);
                let symbol = match class {
                    1..=3 => 4,
                    4 => 1,
                    5 => 6,
                    _ => 0,
                };
                let start = match span {
                    4 => 7,
                    0 => symbol,
                    _ => span,
                };
                let word = if symbol == 4 { 4 } else { 5 };
                let comment = if a == b'\n' { 6 } else { 7 };
                for (mode, expected) in [(0, start), (1, word), (2, comment)] {
                    let actual = column::omega_action([mode, a.into(), b.into(), c.into(), 0]);
                    assert_eq!(actual, (true, [expected]), "{mode} {a} {b} {c}");
                    let (next, bytes, event) = match expected {
                        0 if mode == 0 && a == b'"' => (0, 0, 3),
                        0 => (0, 0, 0),
                        1..=3 => (0, expected, 2),
                        4 => (1, 1, 1),
                        5 => (0, 0, 2),
                        6 => (0, 1, 1),
                        7 => (2, 1, 1),
                        _ => unreachable!(),
                    };
                    let input = [mode, a.into(), b.into(), c.into(), 0, 1, 37, 10, 4095];
                    let origin = if mode == 0 { 37 } else { 10 };
                    assert_eq!(
                        column::omega_advance(input),
                        (true, [next, 37 + bytes, origin, event])
                    );
                }
            }
        }
    }
    for (mode, expected) in [(0, 6), (1, 5), (2, 7)] {
        assert_eq!(
            column::omega_action([mode, 0xe2, 0x80, 0x83, 1]),
            (true, [expected])
        );
    }
}

#[test]
fn register_bit_horizon_preserves_the_two_lanes() {
    let src = "fn mediant(a: Reg[2,8], b: Reg[2,8]) -> Reg[2,8]
    witness(a=[1,3], b=[1,2])
    requires forall i in 0..2 => a[i] <= 127 && b[i] <= 127 && 1 <= a[1] && 1 <= b[1]
    ensures forall i in 0..2 => result[i] == a[i] + b[i]
{
    return a + b;
}";
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for (input, want) in [([1, 3, 1, 2], [2, 5]), ([127; 4], [254; 2])] {
        assert_eq!(native::interpret(&f, &input).unwrap().1, want);
        assert_eq!(b.observe(&input).unwrap().1, want);
    }
    assert!(b.observe(&[0, 0, 0, 1]).is_err());
}

#[test]
fn bit_width_boundaries_and_explicit_input_domain() {
    use column::{Atom::*, Op::*, WordLimit};
    let a = Temp(3);
    for n in 0..=64u8 {
        let cap = ((1u128 << n) - 1) as u64;
        assert_eq!(column::limit(n.into()), cap);
        assert_eq!(
            column::obligation(a, WordLimit::Bits(n.into())),
            (n < 64).then_some(((a, Const(cap)), 1))
        );
        let mut rows = vec![(Const(0), Param(0))];
        column::append_limits(&mut rows, &[(0,n)]);
        assert_eq!(rows.get(1).copied(), (n < 64).then_some((Param(0), Const(cap))));
    }
    for n in 1..=64u8 {
        assert_eq!(read_builtin_type(&format!("Reg[64,{n}]")).unwrap().bits, n as u16);
    }
    for bits in [65, 128, 4096] {
        assert_eq!(column::limit(bits), 0);
        assert_eq!(column::obligation(a, WordLimit::Bits(bits)), None);
    }
    assert_eq!(column::obligation(a, WordLimit::Index(u64::MAX)), Some(((a, Const(u64::MAX)), 2)));
    assert_eq!(column::obligation(a, WordLimit::Exact(Add)), Some(((a, Const(0)), 3)));
    assert_eq!(column::obligation(a, WordLimit::Exact(Sub)), Some(((a, Const(0)), 4)));
    for x in [0, 65, u64::MAX] {
        assert_eq!(read_builtin_type(&format!("Reg[{x},8]")), Err(column::TypeError::Extent));
        assert_eq!(read_builtin_type(&format!("Reg[1,{x}]")), Err(column::TypeError::Extent));
    }
    let src = "type Byte=Nat[8]; fn id(x:Byte)->Byte witness(x=255) requires x<=x ensures result==x { return x; }";
    for typo in [
        "Nat[0]",
        "Nat[4097]",
        "Nat[18446744073709551615]",
        "Reg[0,8]",
        "Reg[1,65]",
    ] {
        assert!(front::parse(&src.replace("Nat[8]", typo)).is_err());
    }
    let f = front::parse(src).unwrap().remove(0);
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    assert_eq!(native::interpret(&f, &[255]).unwrap().1, [255]);
    assert!(native::interpret(&f, &[256]).is_err());
    assert!(b.observe(&[256]).is_err());
    let over = front::parse(&src.replace("x=255", "x=256")).unwrap();
    assert!(proof::emit("", &over).is_err());
    assert!(front::parse(&src.replace("return x", "return 256")).is_err());
    for n in [1, 64] {
        let text = src
            .replace("Nat[8]", &format!("Nat[{n}]"))
            .replace("255", &column::limit(n).to_string());
        let fs = front::parse(&text).unwrap();
        proof::emit("", &fs).unwrap();
    }
}

#[test]
fn an_explicit_limit_on_x_does_not_cover_y() {
    use column::Atom::{Const, Param};
    let src = "fn keep(x:Nat[8],y:Nat[8])->Nat[8]
        witness(x=3,y=255) requires x<=y && x<=255
        ensures result==x {return x;}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(f.requires, [
        (Param(0), Param(1)), (Param(0), Const(255)), (Param(1), Const(255)),
    ]);
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for (y, valid) in [(255, true), (256, false)] {
        assert_eq!(native::interpret(&f, &[3,y]).is_ok(), valid);
        assert_eq!(b.observe(&[3,y]).is_ok(), valid);
    }
}

#[test]
fn implicit_bounds_compare_both_operands_and_keep_explicit_order() {
    use column::Atom::{Const, Param, Temp};
    let src = "fn keep(x:Nat[8],y:Nat[8],z:Nat[8])->Nat[8]
        witness(x=255,y=254,z=1)
        requires 255<=x && y<=254 && z<=255 && z<=255
        ensures result==x {return x;}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(f.requires, [
        (Const(255), Param(0)), (Param(1), Const(254)),
        (Param(2), Const(255)), (Param(2), Const(255)),
        (Param(0), Const(255)), (Param(1), Const(255)),
    ]);
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for input in [[255,254,255], [254,0,0], [256,0,0], [255,255,0], [255,0,256]] {
        let ok = input == [255,254,255];
        assert_eq!(native::interpret(&f, &input).is_ok(), ok);
        assert_eq!(b.observe(&input).is_ok(), ok);
    }
    let mut rows = vec![(Temp(0), Const(255)), (Param(0), Param(255))];
    column::append_limits(&mut rows, &[(0,8), (1,64)]);
    assert_eq!(rows[2..], [(Param(0), Const(255))]);

    let mut bounds = vec![(Const(255), Param(0)), (Param(63), Const(255))];
    let widths = (0..64).map(|i| (i, 8)).collect::<Vec<_>>();
    column::append_limits(&mut bounds, &widths);
    assert_eq!(bounds.len(), 65);
    assert_eq!(bounds[1], (Param(63), Const(255)));
    for i in 0..63 {
        assert_eq!(bounds[i+2], (Param(i), Const(255)));
    }
}

#[test]
fn bit_width_cannot_be_recovered_after_a_bad_step() {
    let src = "fn f(x:Nat[8])->Nat[8] witness(x=1) requires x<=255
        ensures result==x { let dead=(x+1)-1; return x; }";
    let mut f = front::parse(src).unwrap().remove(0);
    assert_eq!(native::interpret(&f, &[254]).unwrap().1, [254]);
    assert!(
        native::interpret(&f, &[255])
            .unwrap_err()
            .contains("bit width")
    );
    assert!(proof::validate(&f).is_err());
    let error = scout::prepare(&mut f, |_, _, query, _| {
        assert!(query.contains("(bvugt t0 (_ bv255 64))"));
        Ok(model(255))
    })
    .unwrap_err();
    assert!(
        error.contains("bit width") && error.contains("255"),
        "{error}"
    );
    assert!(finite::encode(&f).is_err());
    let bad = src.replace("let dead=(x+1)-1;", "let dead=x+1;");
    let g = front::parse(&bad).unwrap().remove(0);
    assert!(proof::validate(&g).unwrap_err().contains("bit width"));
}

#[test]
fn bit_width_survives_inlining_selection_and_projection() {
    let src =
        "fn inc(x:Nat[8])->Nat[8] witness(x=1) requires x<=254 ensures result==x+1 { return x+1; }
        fn pick(v:Reg[1,8])->Nat[8] witness(v=[1]) requires v[0]<=254
        ensures result==select(v[0]<=10,inc(v[0]),0) { return select(v[0]<=10,inc(v[0]),0); }";
    let f = front::parse(src).unwrap().pop().unwrap();
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    assert_eq!(b.observe(&[10]).unwrap().1, [11]);
    assert_eq!(b.observe(&[11]).unwrap().1, [0]);
    assert!(front::parse(&src.replace("Reg[1,8]", "Reg[1,16]")).is_err());
    assert!(front::parse(&src.replace("inc(v[0]),0", "inc(v[0]),256")).is_err());
    let mixed = "fn f(a:Nat[8],b:Nat[16])->Nat[8] requires a<=b ensures result==a { return a+b; }";
    assert!(front::parse(mixed).is_err());
}

#[test]
fn bit_width_guard_skips_disabled_subtraction() {
    let src = "fn sub(a:Reg[1,8],b:Reg[1,8])->(bool,Reg[1,8]) witness(a=[2],b=[1]) requires a<=a
      ensures result.0==true ==> (forall i in 0..1 => a[i]>=b[i] && result.1[i]==a[i]-b[i])
      ensures result.0==false ==> (exists i in 0..1 => a[i]<b[i]) && result.1==a
      { if a>=b {return (true,a-b);} else {return (false,a);} }";
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for (args, answer) in [([1, 255], (false, vec![1])), ([255, 1], (true, vec![254]))] {
        assert_eq!(b.observe(&args).unwrap(), answer);
        assert_eq!(native::interpret(&f, &args).unwrap(), answer);
    }
}

const MIRROR: &str = "@instantiate(B = [8,16])
fn<const B: usize> reflect(x: Nat[B], span: Nat[B]) -> Nat[B]
    witness(x=3,span=10)
    requires x <= span
    ensures result == span - x
{
    return span - x;
}";

#[test]
fn declaration_heads_and_incomplete_paths_preserve_diagnostics() {
    let source = include_str!("../bootstrap/decl.omega");
    let functions = front::parse(source).unwrap();
    assert_eq!(native::render(&functions, true), include_str!("../src/generated_decl.rs"));
    for (src, diagnostic) in [
        ("moduleX a;", "PARSE_ERROR: expected fn, got \"moduleX\""),
        ("typeX A=U64;", "PARSE_ERROR: expected fn, got \"typeX\""),
        ("module a::", "PARSE_ERROR: unexpected end of file"),
        ("module a::b", "PARSE_ERROR: expected ;, got \"\""),
        ("module a::b; type T=U64;", "PARSE_ERROR: no functions"),
        ("type U64=Nat[8];", "TYPE_ERROR: cannot redefine built-in type U64"),
        ("@instantiateX", "PARSE_ERROR: expected instantiate, got \"instantiateX\""),
        ("@instantiate(", "PARSE_ERROR: missing width name"),
        ("@instantiate(B=[8,08])", "TYPE_ERROR: duplicate instance width 8"),
        ("@instantiate(B=[4097])", "TYPE_ERROR: instance width 4097 outside 1..4096"),
        ("@instantiate(B=[8]) fn<const BB:usize>", "PARSE_ERROR: expected B, got \"BB\""),
        ("@instantiate(B=[8]) fn<const B:usize", "PARSE_ERROR: expected >, got \"\""),
    ] {
        assert_eq!(front::parse(src).unwrap_err(), diagnostic, "{src}");
    }
}

#[test]
fn declaration_slots_request_only_the_facts_used_by_the_grammar() {
    for read in 0..=12 {
        let expected = match read {
            2 | 5 => [1, 0, 0],
            3 => [1, 1, 0],
            6 => [0, 0, 1],
            _ => [0, 0, 0],
        };
        assert_eq!(column::generated_scanner::omega_declaration_facts([read]).1, expected);
    }
    let missing = include_str!("../bootstrap/rewrite.omega").replacen(';', "", 1);
    assert_eq!(front::parse(&missing).unwrap_err(), "PARSE_ERROR: expected ;, got \"fn\"");
}

#[test]
fn declaration_reads_require_the_entire_terminal_before_changing_scope() {
    for (state, spelling, effect) in [
        (4, ";", 1), (7, "=", 0), (9, ";", 2), (11, "instantiate", 0),
        (12, "(", 0), (14, "=", 0), (15, "[", 0), (18, "]", 0), (19, ")", 0),
        (20, "fn", 0), (21, "<", 0), (22, "const", 0), (23, "WidthParameter", 0),
        (24, ":", 0), (25, "usize", 0), (26, ">", 3), (27, "fn", 3),
    ] {
        let read = |w: &[u8]| column::declaration_read(state, w, b"WidthParameter", 2, 5);
        let word = spelling.as_bytes();
        if state != 23 { assert_eq!(column::expected_terminal(state), word); }
        let expected = match effect {
            1 => (10, 1, 5, 5),
            2 => (10, 2, 2, 5),
            3 => (12, 0, 2, 5),
            _ => (1, 0, 2, 5),
        };
        assert_eq!(read(word), expected);
        let reject = (if state == 23 { 7 } else { 0 }, 0, 2, 5);
        for i in 0..word.len() {
            assert_eq!(read(&word[..i]), reject);
            let mut changed = word.to_vec();
            changed[i] ^= 1;
            assert_eq!(read(&changed), reject);
        }
        assert_eq!(read(&[word, b"\0"].concat()), reject);
        assert_eq!(read(&[word, b"x"].concat()), reject);
    }
}

fn namespace<'a>(first: usize) -> column::Namespace<'a> {
    column::Namespace { module: &[], first, types: column::symbols() }
}

#[test]
fn declaration_cursor_commits_paths_aliases_and_preserves_them_across_groups() {
    use column::{Cursor, Heading};
    let ts = front::lex("module a::b::c; type T=U64; @instantiate(W=[4096,01,8]) fn<const W:usize> f").unwrap();
    let mut at = Cursor { tokens: &ts, position: 33 };
    let mut scope = namespace(1);
    assert!(matches!(at.heading(&mut scope, 4), Ok(Heading::Updated)));
    assert!(std::ptr::eq(scope.module, &ts[1..6]));
    assert_eq!((scope.first, at.position), (4, 40));
    assert!(matches!(at.heading(&mut scope, 4), Ok(Heading::Updated)));
    let ty = *scope.types.get("T").unwrap();
    assert_eq!((ty.reg, ty.bits, at.tokens[0].raw), (false, 64, "@"));
    let Heading::Group(key, widths, column::CallRange { first: begin, limit }) = at.heading(&mut scope, 7).unwrap() else { panic!() };
    assert_eq!(scope.types.get("T"), Some(&ty));
    assert!(std::ptr::eq(scope.module, &ts[1..6]));
    assert_eq!((key, begin, limit), ("W", 4, 7));
    assert_eq!(widths, [4096, 1, 8]);
    assert_eq!((at.tokens.len(), at.tokens[0].raw), (1, "f"));
    assert_eq!(at.position, 33 + ts.len() - 1);
}

#[test]
fn operand_order_keeps_pending_subtraction_across_nested_choices() {
    let src = "fn nest(x:U64) -> U64 witness(x=3) requires x<=9
        ensures result==20-select(x<=4,select(x==4,7,8),9)-2
        { return 20-select(x<=4,select(x==4,7,8),9)-2; }";
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
    for x in 0..=9 {
        let expected = (true, vec![match x { 0..=3 => 10, 4 => 11, _ => 9 }]);
        assert_eq!(native::interpret(&f, &[x]).unwrap(), expected);
        assert_eq!(circuit.observe(&[x]).unwrap(), expected);
    }
    assert!(circuit.observe(&[10]).is_err());
}

#[test]
fn operand_order_preserves_source_width_and_first_error() {
    use column::{Atom::{Const, Param}, Value, expression_pairs};
    let literal = |n| Value { reg: false, bits: 0, lanes: vec![Const(n)] };
    let high = literal(256);
    let low = literal(1);
    let byte = Value { reg: false, bits: 8, lanes: vec![Param(0)] };
    let word = Value { reg: false, bits: 64, lanes: vec![Param(1)] };
    let reg = Value { reg: true, bits: 8, lanes: vec![Param(2); 64] };
    let long = Value { reg: true, bits: 8, lanes: vec![Param(3); 65] };
    let invalid = Value { reg: false, bits: 4097, lanes: vec![Param(4)] };
    let operands = [high.clone(), low.clone(), low.clone(), low.clone()];
    for width in [1, 8, 64, 65, 128, 4096] {
        let (cmp, arms) = expression_pairs(&operands, width).unwrap();
        let cmp = cmp.unwrap();
        assert_eq!((cmp.bits, cmp.count, cmp.at(0)), (64, 1, (Const(256), Const(1))));
        assert_eq!((arms.bits, arms.count), (width, usize::from(width.div_ceil(64))));
        let (test, sum) = expression_pairs(&operands[2..], width).unwrap();
        assert!(test.is_none());
        assert_eq!((sum.bits, sum.count), (arms.bits, arms.count));
    }
    let wide = [byte.clone(), low.clone(), reg.clone(), reg.clone()];
    let (_, lanes) = expression_pairs(&wide, 128).unwrap();
    assert_eq!((lanes.bits, lanes.count, lanes.at(63)), (8, 64, (Param(2), Param(2))));
    for (args, code) in [
        ([&byte, &word, &high, &low], 0),
        ([&high, &byte, &word, &byte], 1),
        ([&long, &reg, &word, &byte], 2),
        ([&invalid, &low, &high, &low], 2),
        ([&word, &low, &low, &invalid], 2),
        ([&word, &low, &long, &reg], 2),
        ([&high, &low, &high, &low], 1),
        ([&word, &low, &byte, &word], 0),
    ] {
        let parts = args.map(Value::clone);
        assert_eq!(expression_pairs(&parts, 8).err(), Some(code));
    }
}

#[test]
fn expression_requests_keep_the_index_and_both_comparison_directions() {
    let source = "fn read(p:Reg[2],i:U64)->U64 witness(p=[3,7],i=1)
        requires i<=1 && p[0]<=7 && p[1]<=7 ensures result==p[i]
        { return p[i]; }
        fn route(p:Reg[2],i:U64)->U64 witness(p=[3,7],i=1)
        requires i<=1 && p[0]<=7 && p[1]<=7
        ensures result==select(i==1,9-p[i],select(p[i]<=4,p[i]+2,1))
        { let x=read(p,i); return select(i==1,9-x,select(x<=4,x+2,1)); }";
    let f = front::parse(source).unwrap().remove(1);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    for a in 0..8 {
        for b in 0..8 {
            for (i, value) in [(0, if a < 5 { a+2 } else { 1 }), (1, 9-b)] {
                let expected = (true, vec![value]);
                assert_eq!(native::interpret(&f, &[a,b,i]).unwrap(), expected);
                assert_eq!(circuit.observe(&[a,b,i]).unwrap(), expected);
            }
            assert!(circuit.observe(&[a,b,2]).is_err());
        }
    }
}

#[test]
fn expression_requests_report_the_comparison_error_before_the_arms() {
    for (expr, reason) in [
        ("select(x<=y,x,256)", "incompatible bit widths"),
        ("select(x<=256,x,y)", "literal exceeds bit width"),
        ("select(x==0,x,256)", "literal exceeds bit width"),
        ("x-y", "incompatible bit widths"),
    ] {
        let source = format!("fn fail(x:Nat[8],y:U64)->Nat[8] witness(x=0,y=1)
            requires x<=1 ensures result==x {{return {expr};}}");
        assert_eq!(front::parse(&source).unwrap_err(), format!("TYPE_ERROR: {reason}"), "{expr}");
    }
}

#[test]
fn nested_select_restores_the_comparison_and_pops_only_its_own_values() {
    let f = front::parse(r#"fn choose(x:U64,y:U64)->U64 witness(x=3,y=2)
        requires x<=4 && y<=4
        ensures result==select(x==y,select(x<=2,9,8),select(y<=x,7-x,6-y))
        { return select(x==y,select(x<=2,9,8),select(y<=x,7-x,6-y)); }"#)
        .unwrap().remove(0);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    for x in 0..=4 {
        for y in 0..=4 {
            let answer = match x.cmp(&y) {
                std::cmp::Ordering::Equal if x <= 2 => 9,
                std::cmp::Ordering::Equal => 8,
                std::cmp::Ordering::Greater => 7 - x,
                std::cmp::Ordering::Less => 6 - y,
            };
            let expected = (true, vec![answer]);
            assert_eq!(native::interpret(&f, &[x, y]).unwrap(), expected);
            assert_eq!(circuit.observe(&[x, y]).unwrap(), expected);
        }
    }
}

#[test]
fn rewrite_site_preserves_both_comparisons_and_all_output_lanes() {
    use front::{Atom::{Const, Param, Temp}, Node::Select};
    let f = front::parse(include_str!("../bootstrap/rewrite.omega")).unwrap().remove(0);
    assert_eq!(f.name, "xor_site");
    proof::validate(&f).unwrap();
    let select = |left, right, yes, no| Select { left, right, yes, no };
    assert_eq!(f.nodes, [
        select(Param(6), Param(5), Const(0), Param(6)),
        select(Param(5), Param(4), Const(0), Temp(0)),
        select(Param(4), Param(2), Const(0), Temp(1)),
        select(Param(2), Const(2), Const(0), Temp(2)),
        select(Param(3), Param(2), Temp(3), Const(0)),
        select(Param(2), Param(3), Temp(4), Const(0)),
        select(Const(6), Param(1), Temp(5), Const(0)),
        select(Const(3), Param(0), Temp(6), Const(0)),
    ]);
    assert_eq!(f.result, [Temp(7), Param(2), Param(4), Param(5), Param(6)]);
    let circuit = finite::encode(&f).unwrap();
    for (out, first) in [(6, 6), (5, 0), (4, 0)] {
        let input = [3, 6, 3, 3, 4, 5, out];
        let expected = (true, vec![first, 3, 4, 5, out]);
        assert_eq!(native::interpret(&f, &input).unwrap(), expected);
        assert_eq!(circuit.observe(&input).unwrap(), expected);
    }
    for op in [2, 3] {
        for last in [5, 6] {
            for a in 2..=5 {
                for b in 2..=5 {
                    for out in [6, 7, u64::MAX] {
                        let input = [op, last, a, b, 5, 6, out];
                        let valid = op == 3 && last == 6 && a == b && (3..5).contains(&a) && out > 6;
                        let expected = (true, vec![if valid { out } else { 0 }, a, 5, 6, out]);
                        assert_eq!(native::interpret(&f, &input).unwrap(), expected);
                        assert_eq!(circuit.observe(&input).unwrap(), expected);
                    }
                }
            }
        }
    }
}

#[test]
fn rewrite_heading_and_incomplete_declarations_keep_their_source_positions() {
    use column::{Cursor, Heading};
    let ts = front::lex(include_str!("../bootstrap/rewrite.omega")).unwrap();
    let mut at = Cursor { tokens: &ts, position: 0 };
    let mut scope = namespace(1);
    assert!(matches!(at.heading(&mut scope, 3), Ok(Heading::Updated)));
    assert_eq!(scope.first, 3);
    assert_eq!(scope.module.iter().map(|t| t.raw).collect::<Vec<_>>(), ["compiler", "::", "rewrite"]);
    assert_eq!((at.position, at.tokens[0].raw), (5, "fn"));
    let Heading::Group("", widths, column::CallRange { first: 3, limit: 3 }) = at.heading(&mut scope, 3).unwrap() else { panic!() };
    assert!(widths.is_empty());
    assert_eq!((at.position, at.tokens[0].raw), (6, "xor_site"));

    for (src, first) in [
        ("module compiler::", "PARSE_ERROR: unexpected end of file"),
        ("module compiler::rewrite", "PARSE_ERROR: expected ;, got \"\""),
        ("module compiler::rewrite;", "PARSE_ERROR: no functions"),
        ("module compiler::7;", "PARSE_ERROR: invalid identifier 7"),
        ("@instantiate(", "PARSE_ERROR: missing width name"),
        ("type U64 = U64;", "TYPE_ERROR: cannot redefine built-in type U64"),
        ("type result =", "PARSE_ERROR: invalid identifier result"),
        ("@instantiate(W=[08,8]) fn<const X", "TYPE_ERROR: duplicate instance width 8"),
        ("@instantiate(W=[8,0", "TYPE_ERROR: instance width 0 outside 1..4096"),
        ("@instantiate(W=[8,", "PARSE_ERROR: unexpected end of file"),
        ("@instantiate(W=[8,]", "TYPE_ERROR: expected U64 literal"),
    ] {
        let ts = front::lex(src).unwrap();
        let mut at = Cursor { tokens: &ts, position: 11 };
        let mut scope = namespace(0);
        if let Ok(Heading::Updated) = at.heading(&mut scope, 0) {
            assert_eq!(src, "module compiler::rewrite;");
            assert!(at.tokens.is_empty());
            assert!(at.heading(&mut scope, 0).is_err());
            assert_eq!(at.position, 11 + ts.len());
        } else {
            assert_eq!(at.position, 11);
            assert!(std::ptr::eq(at.tokens, ts.as_slice()));
        }
        assert_eq!(front::parse(src).unwrap_err(), first, "{src}");
    }
}

#[test]
fn failed_scope_edits_keep_the_current_module_and_all_prior_types() {
    use column::{Cursor, Heading, StreamError};
    for (tail, duplicate) in [
        ("module dropped", false),
        ("module invalid::", false),
        ("type B=A fn", false),
        ("type A=U64", false),
        ("type A=Unknown;", false),
        ("type A=U64;", true),
    ] {
        let text = format!("module live; type A=Nat[8]; type C=A; {tail}");
        let ts = front::lex(&text).unwrap();
        let mut scope = namespace(0);
        let mut at = Cursor { tokens: &ts, position: 10 };
        for _ in 0..3 {
            assert!(matches!(at.heading(&mut scope, 2), Ok(Heading::Updated)));
        }
        let start = at;
        let failure = at.heading(&mut scope, 5);
        assert!(failure.is_err(), "{tail}");
        assert_eq!(matches!(failure, Err(StreamError::Duplicate)), duplicate, "{tail}");
        assert!(std::ptr::eq(at.tokens, start.tokens));
        assert_eq!(at.position, start.position);
        assert_eq!(scope.first, 2);
        assert!(std::ptr::eq(scope.module, &ts[1..2]));
        assert_eq!(scope.types.keys, [b"A", b"C"]);
        assert_eq!(scope.types.get("A").unwrap().bits, 8);
        assert_eq!(scope.types.get("A"), scope.types.get("C"));
    }
}

#[test]
fn reopening_the_same_module_also_starts_an_empty_alias_table() {
    use column::{Cursor, Heading};
    let ts = front::lex("module m; type Site=Reg[5]; module m; type Site=Nat[8];").unwrap();
    let mut scope = namespace(0);
    let mut at = Cursor { tokens: &ts, position: 0 };
    for _ in 0..2 {
        assert!(matches!(at.heading(&mut scope, 0), Ok(Heading::Updated)));
    }
    assert_eq!(scope.types.get("Site").unwrap().slots, 5);
    assert!(matches!(at.heading(&mut scope, 0), Ok(Heading::Updated)));
    assert_eq!(scope.first, 0);
    assert!(scope.types.values.is_empty());
    assert!(scope.types.get("Site").is_none());
    assert!(matches!(at.heading(&mut scope, 0), Ok(Heading::Updated)));
    assert_eq!(scope.types.get("Site").unwrap().bits, 8);
}

#[test]
fn incomplete_alias_never_commits_the_declaration_prefix() {
    use column::Cursor;
    for text in ["type T=", "type T=Unknown", "type T=U64", "type T=Reg[1,8] fn"] {
        let ts = front::lex(text).unwrap();
        let mut at = Cursor { tokens: &ts, position: 7 };
        assert!(at.heading(&mut namespace(0), 0).is_err(), "{text}");
        assert_eq!(at.position, 7);
        assert!(std::ptr::eq(at.tokens, ts.as_slice()));
    }
}

#[test]
fn rejected_declarations_keep_the_cursor_and_the_first_error() {
    use column::Cursor;
    for (text, error) in [
        ("module a::", "PARSE_ERROR: unexpected end of file"),
        ("type Nat", "TYPE_ERROR: cannot redefine built-in type Nat"),
        ("@instantiate(B=[8,08]) fn<const C:", "TYPE_ERROR: duplicate instance width 8"),
        ("@instantiate(B=[1,0,01])", "TYPE_ERROR: instance width 0 outside 1..4096"),
        ("@instantiate(B=[1,18446744073709551616])", "TYPE_ERROR: expected U64 literal"),
        ("@instantiate(B=[1,2]) fn<const BB", "PARSE_ERROR: expected B, got \"BB\""),
    ] {
        let ts = front::lex(text).unwrap();
        let mut at = Cursor { tokens: &ts, position: 21 };
        assert!(at.heading(&mut namespace(1), 3).is_err());
        assert_eq!(at.position, 21);
        assert!(std::ptr::eq(at.tokens, ts.as_slice()));
        assert_eq!(front::parse(text).unwrap_err(), error);
    }
    for (text, error) in [
        ("type T=Unknown", "TYPE_ERROR: unknown type"),
        ("type T=U64", "PARSE_ERROR: expected ;, got \"\""),
        ("type T=U64; type T=U64 fn", "PARSE_ERROR: expected ;, got \"fn\""),
    ] {
        assert_eq!(front::parse(text).unwrap_err(), error);
    }
}

#[test]
fn reopened_module_limits_calls_in_each_instance_and_its_contract() {
    let src = "module nums::lib;
        fn shift(x:U64)->U64 witness(x=2) requires x<=6 ensures result==x+1 {return x+1;}
        module nums::lib;
        fn local(x:U64)->U64 witness(x=2) requires x<=6 ensures result==x+2 {return x+2;}
        @instantiate(B=[8,16]) fn<const B:usize> sum(x:U64,z:Nat[B])->U64
            witness(x=2,z=1) requires x<=6 && z<=1
            ensures result==nums::lib::shift(x)+local(x)
            {return nums::lib::shift(x)+local(x);}";
    let fs = front::parse(src).unwrap();
    assert_eq!(fs.len(), 4);
    for (f, bits) in fs[2..].iter().zip([8,16]) {
        assert_eq!(f.name, format!("sum_b{bits}"));
        assert_eq!(f.params[1].bits, bits);
        proof::validate(f).unwrap();
        let graph = finite::encode(f).unwrap();
        for x in 0..=6 {
            for z in 0..=1 {
                let expected = (true, vec![2*x + 3]);
                assert_eq!(native::interpret(f, &[x,z]).unwrap(), expected);
                assert_eq!(graph.observe(&[x,z]).unwrap(), expected);
            }
        }
    }
    // The body runs before the saved contract, even when both are wrong.
    for (from, to, name, at) in [
        ("return nums::lib::shift", "return shift", "shift", 143),
        ("result==nums::lib::shift", "result==shift", "shift", 128),
        ("nums::lib::shift", "nums::other::shift", "shift", 143),
        ("nums::lib::shift", "nums::lib::absent", "absent", 143),
    ] {
        assert_eq!(front::parse(&src.replace(from,to)).unwrap_err(),
            format!("TYPE_ERROR: no earlier function {name} in scope at token {at} (sum B=8)"));
    }
}

#[test]
fn declaration_groups_share_the_original_scope_and_require_a_width_use() {
    let src = "module a::b; type T=U64;
        fn prior(x:T)->T witness(x=1) requires x<=1 ensures result==x {return x;}
        @instantiate(W=[16,8]) fn<const W:usize> copy(x:T)->Nat[W]
        witness(x=1) requires x<=1 ensures result==0 {let t=prior(x); return 0;}";
    let fs = front::parse(src).unwrap();
    assert_eq!(fs.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(),
               ["prior", "copy_b16", "copy_b8"]);
    let (op, edit, first, limit) = column::declaration_read(26, b">", b"W", 0, 1);
    assert_eq!((op, edit), (12, 0));
    assert_eq!(column::symbol_slot(1, first, limit, false), Some(0));
    assert_eq!(column::symbol_slot(2, first, limit, false), None);
    let self_call = src.replace("t=prior(x)", "t=copy_b16(x)");
    assert!(front::parse(&self_call).unwrap_err().contains("no earlier function copy_b16"));
    let isolated = src.replace("@instantiate", "module a::b; @instantiate");
    assert!(front::parse(&isolated).unwrap_err().contains("unknown type"));
    let unused = "@instantiate(W=[2]) fn<const W:usize> f(x:Reg[W])->U64
        witness(x=[0,0]) requires x[0]<=W ensures result==W {return W;}";
    assert_eq!(front::parse(unused).unwrap_err(), "TYPE_ERROR: W must specify a lane width");
    let shadow = src.replace("let t=", "let W=");
    assert_eq!(front::parse(&shadow).unwrap_err(),
               "TYPE_ERROR: cannot shadow width parameter W (copy W=16)");
}

#[test]
fn instance_requests_require_the_compiled_and_charged_instance() {
    for phase in 0..=2 {
        for loaded in 0..=1 {
            for ready in 0..=1 {
                let expected = match (phase,loaded,ready) {
                    (0,0,0) => [1,1],
                    (1,1,0) => [2,2],
                    (2,1,1) => [3,2],
                    _ => [0,phase],
                };
                assert_eq!(column::generated_statement::omega_group_stage([phase,loaded,ready]),
                    (true,expected));
            }
        }
    }
}

#[test]
fn exported_names_keep_the_whole_spelling_and_canonical_width() {
    use column::{ExportError,export_key};
    for name in ["copy","copy_b8","width_0",&"a".repeat(4096)] {
        assert_eq!(export_key(name,None,2).unwrap(),name.as_bytes());
        for w in [0,1,8,9,10,99,100,4096,u64::MAX] {
            assert_eq!(export_key(name,Some(w),3).unwrap(),format!("{name}_b{w}").as_bytes());
        }
    }
    assert_eq!(export_key("f",Some(8),0),Err(ExportError::Unused));
    assert_eq!(export_key("f",Some(8),1),Err(ExportError::Capacity));
    assert_eq!(export_key("f",None,3).unwrap(),b"f");
    let generic = "@instantiate(B=[008]) fn<const B:usize> copy(x:Nat[B])->Nat[B]
        witness(x=1) requires x<=5 ensures result==x {return x;}";
    let plain = "fn copy_b8(x:U64)->U64 witness(x=1) requires x<=5 ensures result==x {return x;}";
    for src in [format!("{generic} {plain}"),format!("{plain} {generic}")] {
        assert_eq!(front::parse(&src).unwrap_err(),"TYPE_ERROR: duplicate function copy_b8");
    }
}

#[test]
fn declaration_replays_use_the_same_scope_but_accumulate_retained_nodes() {
    use column::{Atom::{Const,Param,Temp}, Cursor, Node, Op};
    let tokens = front::lex("debit(x:Nat[B])->Nat[B] witness(x=1)
        requires 1<=x ensures result==x-1 {return x-1;} next").unwrap();
    let len = tokens.len()-1;
    for base in [4093,4094] {
        let mut at = Cursor { tokens: &tokens, position: 0 };
        let mut host = column::exports();
        let size = 4096 - 2*len;
        let r = at.expand_group(&mut host, &namespace(0), "B", &[16,8,32],
            column::CallRange { first: 0, limit: 0 }, size, base, &front::WORDS, front::Messages);
        let list = host.finish();
        if base == 4093 {
            assert_eq!(r, Ok((4096,4096)));
            assert_eq!((at.position,at.tokens[0].raw), (len,"next"));
            assert_eq!(list.len(),3);
        } else {
            let e = r.unwrap_err();
            assert!(e.starts_with("CAPACITY: SSA node 4096") && e.ends_with("(debit B=32)"), "{e}");
            assert_eq!(list.len(),2);
        }
        for (f,bits) in list.iter().zip([16,8,32]) {
            assert_eq!(f.name,format!("debit_b{bits}"));
            assert_eq!((f.params[0].bits,f.output.bits),(bits,bits));
            assert_eq!(f.nodes,[Node::Binary(Op::Sub,Param(0),Const(1))]);
            assert_eq!(f.result,[Temp(0)]);
            assert!(!f.checks.is_empty());
            assert_eq!(native::interpret(f,&[1]).unwrap(),(true,vec![0]));
        }
    }
}

#[test]
fn exported_pull_site_preserves_the_decrement_and_empty_cursor() {
    let fs = front::parse(include_str!("../bootstrap/rewrite.omega")).unwrap();
    let f = &fs[1];
    assert_eq!(f.name, "pull_site");
    // Reversing remaining <= 0 would fold away the last matching wire.
    let code = native::render(std::slice::from_ref(f), true);
    assert!(code.contains("if x[1] <= 0u64 { 0u64 } else { t7 }"));
    for (left,expected) in [(0,[1,0,0]),(1,[1,0,3]),(2,[1,1,3])] {
        assert_eq!(native::interpret(f,&[6,left,6,3]).unwrap(),(true,expected.to_vec()));
    }
}

#[test]
fn limb_check_reads_the_third_operand_including_its_origin() {
    use front::{Atom::*, Node::Limb, Op::*};
    for op in [Add, Sub] {
        for high in [false, true] {
            for (carry, check) in [(Const(0),false), (Const(1),false), (Const(2),true),
                                   (Param(0),true), (Temp(1),true)] {
                let node = Limb { op, high, x: Const(1), y: Param(0), carry };
                assert_eq!(node.statements(false).first == 0, check);
                assert_eq!(node.statements(true).first, 1);
            }
        }
    }
}

#[test]
fn visiting_the_last_operand_does_not_increment_a_finished_cursor() {
    let n = usize::MAX;
    use column::Walk::*;
    for (walk,reverse) in [(Forward,false),(Reverse,true),(Roots,false),(Expand,true),
                           (Path,true),(Checks,false)] {
        for size in [0,1,2,7,4096] {
            for done in 0..size {
                let slot = if reverse {size - done - 1} else {done};
                assert_eq!(column::operand_step(size,done,walk),Some((slot,done+1)));
            }
            assert_eq!(column::operand_step(size,size,walk),None);
        }
        assert_eq!(column::operand_step(n,n-1,walk),Some((if reverse {0} else {n-1}, n)));
        assert_eq!(column::operand_step(n,n,walk),None);
    }
    let last = u64::MAX;
    let compare = |at, left, right| column::generated_rewrite::omega_sum_equal_step([at,last,left,right]).1;
    assert_eq!(compare(last-1,last,last),[1,last]);
    assert_eq!(compare(last-1,last,last-1),[2,last-1]);
    assert_eq!(compare(last,0,last),[0,last]);
    let mut call = column::Call { phase:5, done:n-1 };
    assert_eq!(call.step([0,0,0,0,n]),Some(column::CallItem::Result(n-1)));
    assert_eq!(call.step([0,0,0,0,n]),None);
    let mut args = column::Call { phase:1, done:n-1 };
    assert_eq!(args.step([n,0,0,0,1]),Some(column::CallItem::Argument(8,n-1)));
    assert_eq!(args.step([n,0,0,0,1]),Some(column::CallItem::Close(5)));
    assert_eq!(args.step([n,0,0,0,1]),Some(column::CallItem::Result(0)));
    assert_eq!(args.step([n,0,0,0,1]),None);
}

#[test]
fn rejected_exports_leave_the_original_path_and_next_index_intact() {
    let a = front::lex("lib::a").unwrap();
    let b = front::lex("lib::b").unwrap();
    let unit = || front::parse("fn copy(x:U64)->U64 witness(x=1) requires x<=5 ensures result==x {return x;}").unwrap().remove(0);
    let mut table = column::exports();
    table.export::<front::Messages>(unit(), &a, "B", Some(8), 3).unwrap();
    for (action, message) in [(3, "TYPE_ERROR: duplicate function copy_b8"),
                              (0, "TYPE_ERROR: B must specify a lane width"),
                              (1, "CAPACITY: expanded token 4096 at copy")] {
        assert_eq!(table.export::<front::Messages>(unit(), &b, "B", Some(8), action).unwrap_err(), message);
    }
    table.export::<front::Messages>(unit(), &b, "B", Some(16), 3).unwrap();
    // The second instance has the first instance in storage but sees
    // only exports that preceded the group, even with a matching path.
    let during = column::Scope { exports: &table, range: column::CallRange { first: 0, limit: 1 } };
    assert!(matches!(during.resolve_call("copy_b16", &b), Err(column::CallError::Hidden)));
    assert!(matches!(during.resolve_call("copy_b16", &[]), Err(column::CallError::Hidden)));
    assert_eq!(during.resolve_call("copy_b8", &[]).unwrap().0.name, "copy_b8");
    let prior = column::Scope { exports: &table, range: column::CallRange { first: 2, limit: 2 } };
    for (name, here, elsewhere) in [("copy_b8", &a, &b), ("copy_b16", &b, &a)] {
        assert_eq!(prior.resolve_call(name, here).unwrap().0.name, name);
        assert!(matches!(prior.resolve_call(name, elsewhere), Err(column::CallError::Hidden)));
    }
    assert_eq!(table.finish().iter().map(|f| f.name.as_str()).collect::<Vec<_>>(), ["copy_b8", "copy_b16"]);
}

#[test]
fn declaration_stream_restarts_aliases_and_keeps_qualified_group_exports() {
    let source = "module sample::m;
        type Item=U64;
        fn prior(x:Item)->Item witness(x=1) requires x<=1 ensures result==x {return x;}
        @instantiate(W=[16,8,32]) fn<const W:usize> copy(x:Nat[W])->Nat[W]
        witness(x=1) requires x<=1 ensures result==x {return x;}
        module sample::n;
        type Item=Nat[8];
        fn last(x:Item)->Item witness(x=1) requires x<=1 ensures result==x {
            return sample::m::copy_b8(x);
        }";
    let fs = front::parse(source).unwrap();
    assert_eq!(fs.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(),
               ["prior", "copy_b16", "copy_b8", "copy_b32", "last"]);
    assert_eq!(native::interpret(&fs[4], &[1]).unwrap(), (true, vec![1]));
    let missing = source.replace("type Item=Nat[8];", "");
    assert_eq!(front::parse(&missing).unwrap_err(), "TYPE_ERROR: unknown type");
    let short = source.replace("sample::m::copy", "copy");
    assert!(front::parse(&short).unwrap_err().contains("no earlier function copy_b8"));
    let prior_export = "fn copy_b8(x:U64)->U64 witness(x=1) requires x<=1 ensures result==x {return x;}";
    let duplicate = format!("{prior_export} {source} type Bad=Unknown");
    assert_eq!(front::parse(&duplicate).unwrap_err(), "TYPE_ERROR: duplicate function copy_b8");
    for (tail, first) in [
        ("type A=Missing", "TYPE_ERROR: unknown type"),
        ("type A=U64", "PARSE_ERROR: expected ;, got \"\""),
        ("type A=U64;", "TYPE_ERROR: duplicate type"),
    ] {
        assert_eq!(front::parse(&format!("type A=U64; {tail}")).unwrap_err(), first);
    }
}

#[test]
fn declaration_expansion_charges_each_extra_body_once() {
    for instances in [2, 3, 4, 65, 113] {
        let widths = (1..=instances).map(|width| width.to_string()).collect::<Vec<_>>().join(" , ");
        let head = format!("@ instantiate ( B = [ {widths} ] ) fn < const B : usize >");
        let build = |lane: &str, expanded: usize| {
            let body = format!(
                "f ( x : {lane} ) -> {lane} requires x <= 1 ensures result == x {{ return x ; }}"
            );
            let pad = expanded
                - head.split_whitespace().count()
                - instances * body.split_whitespace().count();
            let aliases = (0..3).find(|n| (pad - 5 * n) % 3 == 0).unwrap();
            let mut src = "module a; ".repeat((pad - 5 * aliases) / 3);
            for i in 0..aliases {
                src.push_str(&format!("type Alias{i}=U64; "));
            }
            format!("{src}{head} {body}")
        };
        let functions = front::parse(&build("Nat [ B ]", 4096)).unwrap();
        assert_eq!(functions.len(), instances);
        assert_eq!(functions.last().unwrap().name, format!("f_b{instances}"));
        assert_eq!(
            front::parse(&build("Nat [ B ]", 4097)).unwrap_err(),
            "CAPACITY: expanded token 4096 at f"
        );
        assert_eq!(
            front::parse(&build("U64", 4097)).unwrap_err(),
            "TYPE_ERROR: B must specify a lane width"
        );
    }
}

#[test]
fn independent_horizon_instances() {
    let fs = front::parse(MIRROR).unwrap();
    assert_eq!(fs.len(), 2);
    let (spec, _) = proof::emit("", &fs).unwrap();
    for (i, f) in fs.iter().enumerate() {
        assert_eq!(f.name, ["reflect_b8", "reflect_b16"][i]);
        assert!(spec.contains(&f.name));
        let bundle = finite::encode(f).unwrap();
        omegamm0_core::verify_finite(&bundle.ocirc, &bundle.witness, &bundle.lrat).unwrap();
        for input in [
            [3, 10],
            [7, 10],
            [1, 255],
            [1, 256],
            [1, 65535],
            [1, 65536],
            [4, 2],
        ] {
            let [x, span] = input;
            let result = (x <= span && span <= [255, 65535][i]).then(|| (true, vec![span - x]));
            assert_eq!(native::interpret(f, &input).ok(), result);
            assert_eq!(bundle.observe(&input).ok(), result);
        }
    }
}

#[test]
fn invalid_or_unbounded_width_bindings_are_rejected() {
    for bad in [
        MIRROR.replace("8,16", ""),
        MIRROR.replace("8,16", "8,08"),
        MIRROR.replace("8,16", "1,4097"),
        MIRROR.replace("8,16", "0"),
        MIRROR.replace("8,16", "4098"),
        MIRROR.replace("const B", "const C"),
        MIRROR.replace("Nat[B]", "Nat[8]"),
        MIRROR.replace("return span", "let B = x; return span"),
        MIRROR.replace("x: Nat[B]", "B: Nat[B]"),
        format!(
            "{MIRROR} fn reflect_b8(x:U64)->U64 requires x<=x ensures result==x {{ return x; }}"
        ),
        format!("{MIRROR} fn f(x:Nat[B])->U64 requires x<=x ensures result==x {{ return x; }}"),
    ] {
        assert!(front::parse(&bad).is_err(), "{bad}");
    }
    let widths = (1..=64)
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let too_long = MIRROR.replace("8,16", &widths).replace(
        "return span",
        "let a=x; let b=x; let c=x; let d=x; let e=x; return span",
    );
    assert!(
        front::parse(&too_long)
            .unwrap_err()
            .contains("expanded token")
    );
}

#[test]
fn bindings_are_local_and_numeric() {
    let src = "@instantiate(W=[16,8]) fn<const W: usize> scale(x: Nat[W])->Nat[W]
        witness(x=W) requires x<=W ensures result==x+W {return x+W;}
        fn use_it(W: Nat[8])->Nat[8] witness(W=1) requires W<=8
        ensures result==W+8 { return scale_b8(W); }";
    let fs = front::parse(src).unwrap();
    assert_eq!(fs[0].name, "scale_b16");
    assert_eq!(fs[1].name, "scale_b8");
    assert_eq!(fs[0].witness, [16]);
    assert_eq!(fs[1].witness, [8]);
    proof::emit("", &fs).unwrap();
    assert_eq!(native::interpret(&fs[0], &[1]).unwrap().1, [17]);
    assert_eq!(native::interpret(&fs[2], &[1]).unwrap().1, [9]);
    let registers = MIRROR
        .replace("Nat[B]", "Reg[1,B]")
        .replace("x=3,span=10", "x=[3],span=[10]");
    let f = front::parse(&registers).unwrap().remove(0);
    assert!(native::interpret(&f, &[0, 256]).is_err());
}

#[test]
fn wide_instance_does_not_cover_a_narrow_overflow() {
    let src = "@instantiate(B=[16,8]) fn<const B: usize> inc(x: Nat[B])->Nat[B]
        witness(x=1) requires x<=255 ensures result==x+1 {return x+1;}";
    let mut fs = front::parse(src).unwrap();
    proof::validate(&fs[0]).unwrap();
    assert!(proof::emit("", &fs).is_err());
    let err = scout::prepare(&mut fs[1], |_, _, _, _| Ok(model(255))).unwrap_err();
    assert!(err.contains("inc_b8") && err.contains("255"), "{err}");
}

const WIDE_SUM: &str = "fn translate(x:Nat[128],d:Nat[128])->Nat[128]
    witness(x=[18446744073709551615,0],d=[1,0])
    requires x[1]<=9223372036854775807 && d[1]<=9223372036854775807
    ensures result==x+d { return x+d; }";
const WIDE_SUB: &str = "fn retreat(x: Nat[256], d: Nat[256]) -> Nat[256]
    witness(x=[0,0,0,1],d=[1,0,0,0])
    requires 1<=x[3] && d[3]<=0
    ensures result == x-d { return x-d; }";

#[test]
fn wide_order_agrees_across_preconditions_guards_and_selects() {
    for bits in [65usize, 128, 4096] {
        let n = bits.div_ceil(64);
        let zero = vec![0u64; n];
        let mut low = zero.clone();
        low[0] = u64::MAX;
        let mut high = zero.clone();
        high[n - 1] = 1;
        let mut both = high.clone();
        both[0] = u64::MAX;
        let mut middle = zero.clone();
        middle[(n - 1) / 2] = 1 << 37;
        let cases = [&zero, &low, &high, &both, &middle];
        let args = format!("(x:Nat[{bits}],y:Nat[{bits}])");
        let witness = format!("witness(x={low:?},y={high:?})");
        let src = format!(
            "fn filter{args}->U64 {witness} requires y>=x ensures result==1 {{return 1;}}
             fn guard{args}->(bool,U64) {witness} requires 0<=x
             ensures result.0==true ==> (y>=x && result.1==1)
             ensures result.0==false ==> (exists i in 0..1 => y<x) && result.1==0
             {{if x<=y {{return (true,1);}} else {{return (false,0);}}}}
             fn pick{args}->Nat[{bits}] {witness} requires 0<=x
             ensures result==select(x<=y,7,y) {{return select(x<=y,7,y);}}
             fn same{args}->U64 {witness} requires 0<=x
             ensures result==select(x==y,1,0) {{return select(x==y,1,0);}}"
        );
        let fs = front::parse(&src).unwrap();
        proof::emit("", &fs).unwrap();
        for (i, f) in fs.iter().enumerate() {
            let b = finite::encode(f).unwrap_or_else(|e| panic!("{bits} {}: {e}", f.name));
            omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
            assert_eq!(u16::from_le_bytes([b.ocirc[4], b.ocirc[5]]) as usize, 2 * n * 64);
            assert_eq!(b.result.len(), if i == 2 { n } else { 1 });
            assert!(b.result.iter().all(|word| word.len() == 64));
            for x in cases {
                for y in cases {
                    let le = x.iter().rev().le(y.iter().rev());
                    let input = [x.as_slice(), y.as_slice()].concat();
                    let expected = match i {
                        0 => le.then(|| (true, vec![1])),
                        1 => Some((le, vec![u64::from(le)])),
                        2 => {
                            let mut seven = zero.clone();
                            seven[0] = 7;
                            Some((true, if le { seven } else { y.clone() }))
                        }
                        _ => Some((true, vec![u64::from(x == y)])),
                    };
                    assert_eq!(native::interpret(f, &input).ok(), expected, "{bits} {}", f.name);
                    assert_eq!(b.observe(&input).ok(), expected, "{bits} {}", f.name);
                }
            }
        }
    }
}

#[test]
fn wide_literal_order_preserves_direction_and_rejects_computed_guards() {
    let src = "fn compare(x:Nat[65])->(bool,Nat[65]) witness(x=[1,0]) requires x<=18446744073709551615
        ensures result.0==true ==> (1<=x && result.1==select(1<=x,x,0))
        ensures result.0==false ==> (exists i in 0..1 => x<1) && result.1==x
        { if x>=1 {return (true,select(1<=x,x,0));} else {return (false,x);} }";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(native::interpret(&f, &[0, 0]).unwrap(), (false, vec![0, 0]));
    assert_eq!(native::interpret(&f, &[1, 0]).unwrap(), (true, vec![1, 0]));
    assert!(native::interpret(&f, &[0, 1]).is_err());
    for guard in ["x+1>=1", "1<=x-1", "select(x<=1,x,0)>=1"] {
        let bad = src.replace("if x>=1", &format!("if {guard}"));
        assert!(front::parse(&bad).unwrap_err().contains("computed predicate operand"));
    }
    for guard in ["x>1", "x==1", "x>=x[0]", "x>=[1,0]"] {
        assert!(front::parse(&src.replace("if x>=1", &format!("if {guard}"))).is_err());
    }
}

#[test]
fn wide_predicates_compare_whole_inputs_before_executing_the_body() {
    let src = "fn elapsed(x:Nat[128],y:Nat[128])->(bool,Nat[128])
        witness(x=[0,1],y=[1,0]) requires 1<=x
        ensures result.0==true ==> (x>=y && result.1==x-y)
        ensures result.0==false ==> (exists i in 0..1 => x<y) && result.1==x
        { if x>=y {return (true,x-y);} else {return (false,x);} }";
    let f = front::parse(src).unwrap().remove(0);
    proof::emit("", std::slice::from_ref(&f)).unwrap();
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    let m = u128::from(u64::MAX);
    for x in [0, 1, m, m+1, m+2, u128::MAX] {
        for y in [0, 1, m, m+1, m+2, u128::MAX] {
            let args = [x as u64, (x >> 64) as u64, y as u64, (y >> 64) as u64];
            let actual = native::interpret(&f, &args);
            let observed = b.observe(&args);
            if x == 0 {
                assert!(actual.is_err() && observed.is_err());
            } else {
                let n = x.checked_sub(y).unwrap_or(x);
                let want = (x>=y, vec![n as u64, (n >> 64) as u64]);
                assert_eq!(actual.unwrap(), want);
                assert_eq!(observed.unwrap(), want);
            }
        }
    }
    let wrong = src.replace("x<y", "y<x");
    assert!(front::parse(&wrong).is_err());
    let reversed = src.replace("if x>=y", "if y>=x");
    assert!(front::parse(&reversed).is_err());
    let bad = src.replace("x=[0,1]", "x=[0,0]");
    assert!(proof::emit("", &front::parse(&bad).unwrap()).is_err());
}

#[test]
fn sampling_optional_guard_keeps_the_same_draw_and_rng_stream() {
    let src = r#"module mm4::budget;

fn spend(budget:Nat[128],cost:Nat[128]) -> (bool,Nat[128])
    witness(budget=[1,0],cost=[1,0])
    requires 1 <= cost && budget[0] <= 1 && budget[1] <= 0
    ensures result.0 == true ==> (budget >= cost && result.1 == budget - cost)
    ensures result.0 == false ==> (exists i in 0..1 => budget < cost) && result.1 == budget
{
    if budget >= cost {
        return (true,budget-cost);
    } else {
        return (false,budget);
    }
}"#;
    let f = front::parse(src).unwrap().remove(0);
    let mut seed = 0x6a09e667f3bcc909u64;
    let mut reference = seed;
    let (mut active, mut repaired) = (0, 0);
    let sample = native::sampler(&f);
    for k in 0..5000 {
        let mut raw = || {
            reference ^= reference << 13;
            reference ^= reference >> 7;
            reference ^= reference << 17;
            reference
        };
        let mut expected = [1, 0, 1, 0];
        if k != 0 {
            let [budget, _, low, high] = [raw(), raw(), raw(), raw()];
            expected = match k {
                1 => [0, 0, 1, 0],
                2 => [1, 0, u64::MAX, u64::MAX],
                3 => [1, 0, 1, 1],
                4 => [0, 0, u64::MAX - 1, u64::MAX - 1],
                _ if k % 2 == 1 && budget & 1 == 1 => [1, 0, 1, 0],
                _ => {
                    repaired += usize::from(k % 2 == 1);
                    [budget & 1, 0, low.max(u64::from(high == 0)), high]
                }
            };
        }
        let args = sample(k, &mut seed).unwrap_or_else(|err| panic!("k={k}: {err}"));
        assert_eq!(args, expected, "case {k}");
        assert_eq!(seed, reference, "case {k}");
        let (taken, result) = native::interpret(&f, &args).unwrap();
        assert_eq!(taken, args[3] == 0 && args[2] <= args[0]);
        assert_eq!(result, [if taken { 0 } else { args[0] }, 0]);
        active += usize::from(taken);
    }
    assert_eq!((active, repaired), (1254, 1245));
}

#[test]
fn sampling_propagates_endpoints_and_refuses_impossible_rows() {
    use front::{Atom::*, Function};
    let mut f = Function {
        inputs: 5,
        requires: vec![
            (Param(0), Param(1)), (Param(1), Param(2)), (Const(2), Param(0)),
            (Param(2), Const(9)), (Const(u64::MAX), Param(3)), (Param(4), Const(0)),
        ],
        ..Default::default()
    };
    let mut seed = 17;
    {
        let sample = native::sampler(&f);
        for (k, value) in [(1, 2), (2, 9), (3, 3), (4, 8)] {
            let row = sample(k, &mut seed).unwrap();
            assert_eq!(row, [value, value, value, u64::MAX, 0]);
        }
    }
    f.requires.push((Const(10), Param(0)));
    let start = seed;
    let sample = native::sampler(&f);
    assert_eq!(sample(5, &mut seed).unwrap_err(),
        "VACUOUS_PRECONDITION: conflicting bounds");
    assert_eq!(seed, start);

    // Even after removing the guard there is no admissible wide input.
    let src = "fn impossible(x:Nat[128])->Nat[128] witness(x=[1,0])
        requires 1<=x && x[0]<=0 && x[1]<=0 ensures result==x {return x;}";
    let mut impossible = front::parse(src).unwrap().remove(0);
    impossible.guard = vec![(Param(0), Const(0))];
    let sample = native::sampler(&impossible);
    for k in [1, 5] {
        assert_eq!(sample(k, &mut seed).unwrap_err(),
            "PROOF_GAP: sampling failed");
    }
}

#[test]
fn token_delivery_keeps_only_complete_spans_and_advances_once() {
    use column::token_delivery;
    assert_eq!(token_delivery(false, false, 7, 0, 0, 8, 4096, 64), [0,7,7,0]);
    assert_eq!(token_delivery(true, true, 7, 8, 10, 11, 4095, 64), [1,8,10,64]);
    for (admit, start, end, used, depth) in [
        (false, 8,10,0,1), (true, 6,10,0,1), (true, 8,8,0,1),
        (true, 8,7,0,1), (true, 8,12,0,1), (true, 8,10,4096,1), (true, 8,10,0,65),
    ] {
        assert_eq!(token_delivery(true, admit, 7, start, end, 11, used, depth),
            [2,start as u64,7,0]);
    }
}

#[test]
fn sampling_uses_generated_slots_and_restarts_only_the_replay_stream() {
    use column::{draw_step, sample_borrow, sample_borrow_next};
    use front::{Atom::*,Node,Op};
    assert_eq!(draw_step(0,0,3,3,2,0), [0,0,0,0,0]);
    assert_eq!(draw_step(5,1,3,3,2,0), [1,1,2,2,0]);
    assert_eq!(draw_step(5,3,3,3,2,0), [2,3,3,2,0]);
    assert_eq!(draw_step(5,3,3,2,2,0), [4,0,0,0,1]);
    assert_eq!(draw_step(5,0,3,3,0,1), [1,0,1,0,1]);
    assert_eq!(draw_step(5,3,3,1,0,1), [3,3,3,0,1]);
    assert_eq!(draw_step(5,3,3,0,0,1), [5,3,3,0,1]);
    let limb = |x,y,carry| Node::Limb { op:Op::Sub, x, y, carry, high:true };
    assert_eq!(sample_borrow(limb(Param(2),Const(7),Temp(4)),5),
        Some((Param(2),Const(7),None,Some(2),Some(4))));
    assert_eq!(sample_borrow(limb(Const(7),Param(2),Temp(5)),5),
        Some((Const(7),Param(2),Some(2),None,None)));
    assert_eq!(sample_borrow(Node::Binary(Op::Add,Param(0),Param(1)),5),None);
    assert_eq!(sample_borrow_next(false,Some(4)),None);
    assert_eq!(sample_borrow_next(true,Some(4)),Some(4));
    assert_eq!(sample_borrow_next(true,None),None);
}

#[test]
fn sampling_follows_equal_high_words_and_leaves_ordered_tails_alone() {
    use column::sample_word;
    assert_eq!(sample_word(8, 7, 9, 6), (8, 7, false));
    assert_eq!(sample_word(7, 7, 9, 6), (7, 7, true));
    assert_eq!(sample_word(1, 9, 5, 3), (3, 3, true));
    assert_eq!(sample_word(1, 9, 2, 3), (2, 3, false));
    let src = "fn high(x:Nat[128],y:Nat[128])->Nat[128]
        witness(x=[0,1],y=[1,0])
        requires y<=x && 1<=x[1] && x[1]<=1 && x[0]<=0 && y[1]<=0
        ensures result==x-y {return x-y;}";
    let f = front::parse(src).unwrap().remove(0);
    let sample = native::sampler(&f);
    assert_eq!(sample(2, &mut 11).unwrap(), [0, 1, u64::MAX, 0]);
}

#[test]
fn wide_predicates_bind_witness_sampling_and_input_filters() {
    let src = "fn distance(x:Nat[128],y:Nat[128])->Nat[128]
        witness(x=[0,1],y=[1,0]) requires y<=x
        ensures result==x-y {return x-y;}";
    let f = front::parse(src).unwrap().remove(0);
    let mut seed = 7283;
    let draw = native::sampler(&f);
    for i in 0..128 {
        let sample = draw(i, &mut seed).unwrap();
        assert!((sample[3],sample[2]) <= (sample[1],sample[0]));
    }
    let mut bad = front::parse(&src.replace("y<=x", "x<=y")).unwrap().remove(0);
    bad.witness = vec![0,0,1,0];
    assert!(proof::validate(&bad).is_err());
    for wrong in ["x<=y+1", "x-1<=y", "x<=x[0]", "x<=select(x<=y,x,y)"] {
        assert!(front::parse(&src.replace("y<=x", wrong)).is_err());
    }
}

#[test]
fn wide_solver_replays_the_full_predicate_before_accepting_a_model() {
    let src = "fn diff(x:Nat[128],y:Nat[128])->Nat[128]
        requires y<=x ensures result==x-y {return x-y;}";
    let reply = |words: [u64; 4]| {
        let mut text = "sat\n(\n".to_string();
        for (i, v) in words.iter().enumerate() {
            text.push_str(&format!(" (define-fun x{i} () (_ BitVec 64) #b{v:064b})\n"));
        }
        response(&format!("{text})\n"))
    };
    let good = [0, 1, u64::MAX, 0];
    let mut f = front::parse(src).unwrap().remove(0);
    scout::prepare(&mut f, |_, _, _, _| Ok(reply(good))).unwrap();
    assert_eq!(f.witness, good);
    let mut bad = front::parse(src).unwrap().remove(0);
    let error = scout::prepare(&mut bad, |_, _, _, _| Ok(reply([u64::MAX, 0, 0, 1]))).unwrap_err();
    assert!(error.contains("violates requires"), "{error}");
    let mut wrong = front::parse(&src.replace("x-y", "y-x")).unwrap().remove(0);
    wrong.witness = vec![1, 0, 1, 0];
    let error = scout::prepare(&mut wrong, |_, _, _, _| Ok(reply(good))).unwrap_err();
    assert!(error.contains("COUNTEREXAMPLE") && error.contains("multiword underflow"), "{error}");
}

#[test]
fn select_full_width_keeps_the_highest_difference_for_every_result_lane() {
    for (op, equal) in [("<=", false), ("==", true)] {
        let expr = format!("select(x{op}y,[1,2,3],[4,5,6])");
        let src = format!("fn pick(x:Nat[4096],y:Nat[4096])->Reg[3,8]
            requires 0<=x[0] ensures result=={expr} {{return {expr};}}");
        let f = front::parse(&src).unwrap().remove(0);
        let mut input = [0u64; 128];
        let yes = (true, vec![1, 2, 3]);
        let no = (true, vec![4, 5, 6]);
        assert_eq!(native::interpret(&f, &input).unwrap(), yes);
        for i in 0..64 {
            input[..i].fill(u64::MAX);
            input[64..64+i].fill(0);
            input[i] = 0;
            input[64+i] = 1;
            assert_eq!(&native::interpret(&f, &input).unwrap(), if equal { &no } else { &yes });
            input[..i].fill(0);
            input[64..64+i].fill(u64::MAX);
            input[i] = 1;
            input[64+i] = 0;
            assert_eq!(native::interpret(&f, &input).unwrap(), no);
        }
    }
}

#[test]
fn selection_preserves_both_words_in_execution_circuit_and_trace() {
    use column::Cell;
    use front::Op::Add;
    let f = front::parse("fn pick(tag:U64,x:Nat[128],y:Nat[128])->Nat[128]
        witness(tag=0,x=[3,5],y=[7,9]) requires tag<=1
        ensures result==select(tag<=0,x,y) {return select(tag<=0,x,y);}").unwrap().remove(0);
    proof::validate(&f).unwrap();
    let cert = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
    let steps = column::trace_nodes(&f.nodes, 0);
    for (input, words) in [
        ([0, 3, 5, 7, 9], [3, 5]),
        ([1, 3, 5, 7, 9], [7, 9]),
        ([0, 0, u64::MAX, 0, 1], [0, u64::MAX]),
        ([1, u64::MAX, 0, 0, 1], [0, 1]),
    ] {
        assert_eq!(native::interpret(&f, &input).unwrap(), (true, words.to_vec()));
        assert_eq!(cert.observe(&input).unwrap().1, words);
        let (mut values, mut cells) = (Vec::new(), Vec::new());
        for step in &steps {
            step.trace(&input, &mut values, &mut cells).unwrap();
        }
        let writes: Vec<_> = cells.iter().filter(|c| c.op == Add).copied().collect();
        assert!(writes.ends_with(&words.map(|x| Cell { op: Add, x, y: 0 })));
    }
}

#[test]
fn wide_select_uses_the_highest_differing_word() {
    for bits in [65, 128] {
        for (expr, ty) in [
            ("select(x<=y,x,y)", format!("Nat[{bits}]")),
            ("select(x==y,7,9)", "U64".into()),
            ("select(x<=1,1,x)", format!("Nat[{bits}]")),
            ("select(x[0]<=y[0],y,0)", format!("Nat[{bits}]")),
        ] {
            let src = format!("fn choose(x:Nat[{bits}],y:Nat[{bits}])->{ty}
                witness(x=[18446744073709551615,0],y=[0,1]) requires 0<=x[0]
                ensures result=={expr} {{return {expr};}}");
            let f = front::parse(&src).unwrap().remove(0);
            proof::emit("", std::slice::from_ref(&f)).unwrap();
            let b = finite::encode(&f).unwrap();
            omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
            let m = u128::from(u64::MAX);
            let values = [0, 1, 2, m, m + 1, m + 2, u128::MAX >> (128 - bits)];
            let words = |n: u128| [n as u64, (n >> 64) as u64];
            for x in values {
                for y in values {
                    let input = [words(x), words(y)].concat();
                    let want = match expr {
                        "select(x<=y,x,y)" => words(x.min(y)).to_vec(),
                        "select(x==y,7,9)" => vec![if x == y { 7 } else { 9 }],
                        "select(x<=1,1,x)" => words(x.max(1)).to_vec(),
                        _ => words(if x as u64 <= y as u64 { y } else { 0 }).to_vec(),
                    };
                    assert_eq!(native::interpret(&f, &input).unwrap().1, want);
                    assert_eq!(b.observe(&input).unwrap().1, want);
                }
            }
        }
    }
}

#[test]
fn zero_contract_reuses_the_eight_word_fold_in_both_directions() {
    let sum = "x[0]+x[1]+x[2]+x[3]+x[4]+x[5]+x[6]+x[7]";
    let fold = "fold(i in 0..8,n:U64=0=>n+x[i])";
    for (body, contract, count) in [(fold,sum,8),(sum,fold,7)] {
        let parse = |post: &str| front::parse(&format!("fn total(x:Reg[8])->U64
            witness(x=[4,6,0,0,0,0,0,0]) requires forall i in 0..8 => x[i]<=65535
            ensures result=={post} {{return {body};}}")).unwrap().remove(0);
        let f = parse(contract);
        let reference = parse(body);
        assert_eq!(f.nodes.len(), count);
        assert_eq!(f.nodes, reference.nodes);
        assert_eq!(f.checks, reference.checks);
        assert_eq!(f.result, reference.result);
        assert_eq!(native::source(std::slice::from_ref(&f)), native::source(&[reference]));
        proof::validate(&f).unwrap();
        let b = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
        for row in [[0;8], [65535;8], [4,6,1,2,9,3,7,5]] {
            let expected = (true, vec![row.iter().sum()]);
            assert_eq!(native::interpret(&f,&row).unwrap(), expected);
            assert_eq!(b.observe(&row).unwrap(), expected);
        }
    }
}

#[test]
fn zero_contract_preserves_widths_guards_and_the_selected_source() {
    for bits in [1,8,64] {
        let high = u64::MAX >> (64-bits);
        for term in ["x+0","0+x","x-0","(0+x-0)+0"] {
            for (body, post) in [(term,"x"),("x",term)] {
                let src = format!("fn keep(x:Nat[{bits}])->Nat[{bits}] witness(x=1)
                    requires x<={high} ensures result=={post} {{return {body};}}");
                let f = front::parse(&src).unwrap().remove(0);
                proof::validate(&f).unwrap();
                assert_eq!(f.nodes.is_empty(), body == "x");
                assert_eq!(f.checks.len(), if bits < 64 { f.nodes.len() } else { 0 });
                assert_eq!(native::interpret(&f,&[high]).unwrap(), (true,vec![high]));
            }
        }
    }
    let src = "fn take(x:Nat[8],y:Nat[8])->(bool,Nat[8]) witness(x=7,y=6)
        requires x<=255 && y<=255
        ensures result.0==true ==> (y<=x && result.1==((x+0)-(0+y))-0)
        ensures result.0==false ==> (exists i in 0..1 => x<y) && result.1==x
        {if y<=x {return (true,x-y);} else {return (false,x);}}";
    let fs = front::parse(src).unwrap();
    let base = front::parse(&src.replace("((x+0)-(0+y))-0","x-y")).unwrap();
    assert_eq!(native::render(&fs,true), native::render(&base,true));
    assert_eq!(fs[0].checks, base[0].checks);
    assert_eq!(native::interpret(&fs[0],&[6,7]).unwrap(), (false,vec![6]));
    assert!(front::parse(&src.replace("result.1==x\n","result.1==x+0\n")).is_err());
}

#[test]
fn zero_contract_rejects_wrong_sources_and_preserves_call_and_overflow_checks() {
    for (body,post) in [("0-x","x"),("x+y","x"),("x+0","y"),("x+1","x"),
                        ("(x+0)-y","y-x"),("select(x+0<=y,x,y)","select(x<=y,y,x)")] {
        let src = format!("fn fail(x:U64,y:U64)->U64 witness(x=0,y=0)
            requires x<=15 && y<=15 ensures result=={post} {{return {body};}}");
        match front::parse(&src) {
            Ok(fs) => assert!(proof::validate(&fs[0]).is_err(), "{body} {post}"),
            Err(e) => assert!(e.contains("PROOF_GAP"), "{e}"),
        }
    }
    let bad = "fn small(x:U64)->U64 witness(x=1) requires x<=5 ensures result==x {return x;}
        fn call(x:U64)->U64 witness(x=7) requires x<=9 ensures result==small(x+0) {return x;}
        fn dead(x:Nat[8])->Nat[8] witness(x=0) requires x<=255
        ensures result==x {let unused=x+1;return x-0;}";
    let fs = front::parse(bad).unwrap();
    for (index, arg, message) in [(1,7,"call precondition"),(2,255,"bit width")] {
        let f = &fs[index];
        assert!(proof::validate(f).unwrap_err().contains(message));
        assert!(native::interpret(f,&[arg]).unwrap_err().contains(message));
        assert_eq!(circuit_flags(f,&[arg]), (true,true,true));
    }
    let wide = "fn wide(x:Nat[128])->Nat[128] witness(x=[0,0])
        requires x[1]<=0 ensures result==x {return x+0;}";
    assert!(proof::validate(&front::parse(wide).unwrap()[0]).is_err());
}

#[test]
fn selection_uses_the_requested_axis_and_preserves_the_other_lane() {
    let src = "fn pick(x:Reg[2,8],y:Reg[2,8],i:U64)->Reg[2,8] witness(x=[1,2],y=[5,7],i=0)
        requires i<=1 ensures forall j in 0..2 => result[j]==select(x[i]<=y[i],x[j],y[j])
        {return select(x[i]<=y[i],x,y);}";
    for equal in [false,true] {
        let program = if equal { src.replace("x[i]<=y", "x[i]==y") } else { src.to_owned() };
        let f = front::parse(&program).unwrap().remove(0);
        let cert = finite::encode(&f).unwrap();
        for (x,y) in [([0,255],[255,0]), ([3,5],[3,4]), ([8,7],[9,7])] {
            for i in 0..2 {
                let yes = if equal { x[i] == y[i] } else { x[i] <= y[i] };
                let expected = if yes { x } else { y };
                let input = [x[0],x[1],y[0],y[1],i as u64];
                assert_eq!(native::interpret(&f, &input).unwrap().1, expected);
                assert_eq!(cert.observe(&input).unwrap().1, expected);
            }
        }
    }
}

#[test]
fn selection_lookup_visits_only_available_views_in_source_order() {
    use column::{Atom::Temp, Intern, WordCache, Node::Select};
    let query = [Temp(0), Temp(1), Temp(2), Temp(3)];
    let node = |mask: usize| {
        let [left, right, yes, no] = std::array::from_fn(|i| {
            if mask & (8 >> i) == 0 { query[i] } else { Temp(4+i) }
        });
        Select { left, right, yes, no }
    };
    for available in 0usize..16 {
        let mut views = column::projections();
        for i in 0..4 {
            if available & (8 >> i) != 0 { views.remember(i, 4+i); }
        }
        // Insert in reverse order. A later key may have to win, and a key
        // already present may be unusable because its pair is missing.
        let mut index = column::node_index();
        let mut nodes = Vec::new();
        assert_eq!(views.selection(&index, query), None);
        for mask in (0..16).rev() {
            let slot = nodes.len();
            assert_eq!(index.record(&mut nodes,node(mask),0,0,&mut WordCache::Off), Intern::Append(slot));
            let want = (mask..16).find(|m| m & !available == 0).map(|m| Temp(15-m));
            assert_eq!(views.selection(&index,query), want, "{available} {mask}");
            assert_eq!(nodes.len(), slot+1);
        }
        index.rewind(&mut nodes,0);
        assert_eq!(views.selection(&index,query), None);
    }
}

#[test]
fn selection_pairs_keep_temp_zero_and_the_latest_partner() {
    use column::Atom::*;
    let mut views = column::projections();
    assert!(views.is_empty());
    views.remember(4095,0);
    assert_eq!(views.get(Temp(0)),Some(Temp(4095)));
    assert_eq!(views.get(Temp(4095)),Some(Temp(0)));
    for a in [Const(0),Param(0),Temp(1),Temp(4096),Temp(usize::MAX)] {
        assert_eq!(views.get(a),None);
    }
    views.remember(0,11);
    assert_eq!(views.get(Temp(0)),Some(Temp(11)));
    assert_eq!(views.get(Temp(11)),Some(Temp(0)));
    assert_eq!(views.get(Temp(4095)),Some(Temp(0)));
}

#[test]
fn equality_keeps_the_reverse_test_when_the_word_index_is_still_zero() {
    let src = "fn same(a:U64,b:U64) -> U64
        witness(a=3,b=3) requires a<=4 && b<=4
        ensures result==select(a==b,1,0) {return select(a==b,1,0);}";
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let bundle = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&bundle.ocirc, &bundle.witness, &bundle.lrat).unwrap();
    // The witness passes even if the second comparison discards the first.
    // In particular 3 <= 4 succeeds while 4 <= 3 fails.
    for a in 0..=4 {
        for b in 0..=4 {
            let want = [u64::from(a == b)];
            assert_eq!(native::interpret(&f, &[a, b]).unwrap().1, want);
            assert_eq!(bundle.observe(&[a, b]).unwrap().1, want);
        }
    }
}

#[test]
fn selection_chains_read_nonzero_limbs_and_real_carries() {
    let shared = "select(q<=limit,[3,4],[5,6])";
    let direct = "[select(q<=limit,3,5),select(q<=limit,4,6)]";
    for (post, body) in [(shared,direct), (direct,shared)] {
        for equal in [false,true] {
            let src = format!("fn sum_pick(x:Nat[128],y:Nat[128],limit:Nat[128])->Reg[2,8]
                witness(x=[1,0],y=[2,0],limit=[4,0])
                requires x[1]<=1 && y[1]<=1 && limit[1]<=4
                ensures result=={} {{let q=x+y;return {body};}}",post.replace("q","x+y"));
            let src = if equal { src.replace("<=limit","==limit") } else { src };
            let f = front::parse(&src).unwrap().remove(0);
            proof::validate(&f).unwrap();
            let bundle = finite::encode(&f).unwrap();
            omegamm0_core::verify_finite(&bundle.ocirc,&bundle.witness,&bundle.lrat).unwrap();
            let base = 1u128 << 64;
            for (x,y) in [(1,2), (base-1,1), (base+1,base-1), (2*base-1,2*base-1)] {
                for limit in [x+y-1,x+y,x+y+1] {
                    let args = [x,y,limit].map(|v| [v as u64,(v>>64) as u64]);
                    let want = if x+y == limit || (!equal && x+y < limit) { [3,4] } else { [5,6] };
                    assert_eq!(native::interpret(&f,args.as_flattened()).unwrap().1,want);
                    assert_eq!(bundle.observe(args.as_flattened()).unwrap().1,want);
                }
            }
        }
    }
}

#[test]
fn selection_stops_at_the_first_missing_projection_up_to_64_slots() {
    use column::{Atom::*, Intern, Node::Select, Value, WordCache};
    let rules = front::parse(include_str!("../bootstrap/ssa.omega")).unwrap();
    assert_eq!(native::render(&rules, true), include_str!("../src/generated_ssa.rs"));
    let v = |reg, lanes| Value { reg, bits: 8, lanes };
    let (x, y) = (v(false, vec![Param(0)]), v(false, vec![Const(7)]));
    let cond = column::pair(&x, &y, 8).unwrap();
    let yes = v(true, (2..66).map(Const).collect());
    let no = v(true, (66..130).map(Const).collect());
    let mut index = column::node_index();
    let mut nodes = Vec::new();
    let mut insert = |left, right, yes, no| {
        let n = Select { left, right, yes, no };
        let slot = nodes.len();
        assert_eq!(index.record(&mut nodes, n, 0, 0, &mut WordCache::Off), Intern::Append(slot));
    };
    insert(Param(0), Const(7), Const(1), Const(0));
    for i in 0..64 {
        insert(Param(0), Const(7), yes.lanes[i], no.lanes[i]);
        insert(Const(1), Temp(0), yes.lanes[i], no.lanes[i]);
    }
    for missing in 0..=64 {
        let mut other = v(true, no.lanes.clone());
        if missing < 64 { other.lanes[missing] = Const(255); }
        let out = column::pair(&yes, &other, 8).unwrap();
        let mut views = column::projections();
        let (hit, retry) = cond.selection(&out, false, 2, nodes.len(), nodes.len(), &index, &mut views);
        assert!(!retry);
        assert_eq!(hit, (missing == 64).then(|| (1..=64).map(|i| Temp(2*i)).collect()));
        for i in 0..64 {
            let (direct, shared) = (Temp(2*i+1), Temp(2*i+2));
            assert_eq!(views.get(direct), (i < missing).then_some(shared));
            assert_eq!(views.get(shared), (i < missing).then_some(direct));
        }
    }
}

#[test]
fn selection_partial_match_keeps_only_complete_pairs() {
    use column::{Atom::*, Intern, WordCache, Node::Select, Value};
    let v = |reg,lanes| Value { reg, bits:8, lanes };
    let (left,right) = (v(false,vec![Param(0)]),v(false,vec![Const(7)]));
    let (yes,no) = (v(true,vec![Const(2),Const(3)]),v(true,vec![Const(4),Const(5)]));
    let cond = column::pair(&left,&right,8).unwrap();
    let out = column::pair(&yes,&no,8).unwrap();
    let mut idx = column::node_index();
    let mut nodes = Vec::new();
    let mut views = column::projections();
    let cmp = |yes,no| Select { left:Param(0),right:Const(7),yes:Const(yes),no:Const(no) };
    for n in [cmp(1,0),cmp(2,4),Select { left:Const(1),right:Temp(0),yes:Const(2),no:Const(4) }] {
        let slot = nodes.len();
        assert_eq!(idx.record(&mut nodes,n,0,0,&mut WordCache::Off),Intern::Append(slot));
    }
    assert_eq!(cond.selection(&out,false,2,nodes.len(),nodes.len(),&idx,&mut views).0,None);
    assert_eq!(views.get(Temp(1)),Some(Temp(2)));
    assert_eq!(views.get(Temp(2)),Some(Temp(1)));
    assert_eq!(views.get(Temp(0)),None);
    assert_eq!(idx.record(&mut nodes,cmp(3,5),0,0,&mut WordCache::Off),Intern::Append(3));
    assert_eq!(cond.selection(&out,false,2,nodes.len(),nodes.len(),&idx,&mut views).0,Some(vec![Temp(2),Temp(3)]));
    assert_eq!(views.get(Temp(3)),None);
}

#[test]
fn selection_contract_matches_nested_layouts_in_both_directions() {
    for bits in [65, 128] {
        let group = "select(x<=y,select(x==y,p,[11,22]),q)";
        let lanes = "[select(x<=y,select(x==y,p[0],11),q[0]),select(x<=y,select(x==y,p[1],22),q[1])]";
        for (body, post) in [(group,lanes),(lanes,group)] {
            let program = |contract| format!("fn choose(x:Nat[{bits}],y:Nat[{bits}],p:Reg[2,8],q:Reg[2,8])->Reg[2,8]
                witness(x=[1,0],y=[0,1],p=[3,4],q=[5,6]) requires 0<=x[0]
                ensures result=={contract} {{return {body};}}");
            let f = front::parse(&program(post)).unwrap().remove(0);
            let base = front::parse(&program(body)).unwrap().remove(0);
            assert_eq!(f.nodes, base.nodes);
            assert_eq!(f.checks, base.checks);
            proof::validate(&f).unwrap();
            let b = finite::encode(&f).unwrap();
            omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
            let m = u128::from(u64::MAX);
            for x in [0, m, m+1, m+2] {
                for y in [0, m, m+1, m+2] {
                    let args = [x as u64,(x>>64) as u64,y as u64,(y>>64) as u64,3,4,5,6];
                    let expected = if x == y { [3,4] } else if x < y { [11,22] } else { [5,6] };
                    assert_eq!(native::interpret(&f,&args).unwrap().1, expected);
                    assert_eq!(b.observe(&args).unwrap().1, expected);
                }
            }
        }
    }
}

#[test]
fn selection_contract_reconciles_boolean_and_coexisting_outputs() {
    let group = "select(n==1,[1,2],[0,3])";
    let lanes = "[select(n==1,1,0),select(n==1,2,3)]";
    for (body, post) in [(group,lanes),(lanes,group)] {
        for extra in ["", &format!("let other={post};")] {
            let src = format!("fn states(n:Nat[1])->Reg[2,2] witness(n=1) requires n<=1
                ensures result=={post} {{{extra} return {body};}}");
            let f = front::parse(&src).unwrap().remove(0);
            proof::validate(&f).unwrap();
            let b = finite::encode(&f).unwrap();
            omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
            for (n, want) in [(0,[0,3]),(1,[1,2])] {
                assert_eq!(b.observe(&[n]).unwrap().1, want);
            }
        }
    }
    let nested = "fn choose(n:Nat[1])->Reg[2,2] witness(n=0) requires n<=1
        ensures result==fold(i in 0..1,v:Reg[2,2]=[select(n<=0,1,0),select(n<=0,2,3)]
            => [select(v[0]<=0,v[1],v[0]),select(v[0]<=0,v[0],v[1])])
        {let v=select(n<=0,[1,2],[0,3]);return select(v[0]<=0,[v[1],v[0]],v);}";
    let f = front::parse(nested).unwrap().remove(0);
    proof::validate(&f).unwrap();
    assert_eq!(native::interpret(&f,&[0]).unwrap().1, [1,2]);
    assert_eq!(native::interpret(&f,&[1]).unwrap().1, [3,0]);
}

#[test]
fn selection_contract_only_reuses_the_success_body() {
    let src = "fn choose(x:Nat[8])->(bool,Reg[2,8]) witness(x=4) requires x<=8
        ensures result.0==true ==> (x<=4 && result.1==[select(x<=2,x,2),select(x<=2,2,x)])
        ensures result.0==false ==> (exists i in 0..1 => 4<x) && result.1==[x,0]
        {if x<=4 {return (true,select(x<=2,[x,2],[2,x]));} else {return (false,[x,0]);}}";
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for x in 0..=8 {
        let lanes = if x <= 4 { vec![x.min(2),x.max(2)] } else { vec![x,0] };
        assert_eq!(b.observe(&[x]).unwrap(), (x<=4, lanes));
    }
    let bad = src.replace("result.1==[x,0]", "result.1==select(x<=2,[x,2],[2,x])");
    assert!(front::parse(&bad).unwrap_err().contains("fallback contract"));
}

#[test]
fn selection_contract_needs_exact_sources_and_keeps_unselected_failures() {
    let src = "fn states(n:Nat[1],m:Nat[1])->Reg[2,8] witness(n=1,m=1) requires n<=1
        ensures result==[select(n==1,0,2),select(n==1,2,0)]
        {let s=select(n==1,0,2);return select(n==1,[0,2],[2,0]);}";
    for wrong in [
        "select(m==1,0,2)", "select(n<=1,0,2)", "select(1==n,0,2)",
        "select(n==1,0,3)", "select(n==1,2,0)", "select(n==1,0,1+1)",
    ] {
        let bad = src.replacen("select(n==1,0,2)", wrong, 1);
        match front::parse(&bad) {
            Err(e) => assert!(e.contains("PROOF_GAP"), "{wrong}: {e}"),
            Ok(fs) => assert!(proof::validate(&fs[0]).is_err(), "{wrong}"),
        }
    }
    let bad = "fn bad(x:Nat[8])->Reg[2,8] witness(x=0) requires x<=255
        ensures result==[select(0<=x,x,0),select(0<=x,0,x+1)]
        {return select(0<=x,[x,0],[0,x+1]);}";
    let f = front::parse(bad).unwrap().remove(0);
    assert!(proof::validate(&f).unwrap_err().contains("bit width"));
    assert_eq!(circuit_flags(&f,&[255]), (true,true,true));
}

#[test]
fn register_select_shares_a_wide_decision_across_nested_lanes() {
    let expr = "select(x<=y,select(x==y,p,[11,22]),q)";
    let src = format!("fn choose(x:Nat[128],y:Nat[128],p:Reg[2,8],q:Reg[2,8])->Reg[2,8]
        witness(x=[0,1],y=[1,0],p=[1,2],q=[3,4]) requires 0<=x[0]
        ensures result=={expr} {{return {expr};}}");
    let f = front::parse(&src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    let m = u128::from(u64::MAX);
    let values = [0, 1, m, m + 1, m + 2, u128::MAX];
    for x in values {
        for y in values {
            let args = [x as u64, (x >> 64) as u64, y as u64, (y >> 64) as u64, 1, 2, 3, 4];
            let lanes = if x == y { vec![1,2] } else if x < y { vec![11,22] } else { vec![3,4] };
            let expected = (true, lanes);
            assert_eq!(native::interpret(&f, &args).unwrap(), expected);
            assert_eq!(b.observe(&args).unwrap(), expected);
        }
    }
}

#[test]
fn register_select_retains_the_shape_and_checks_each_lane_at_both_limits() {
    use front::Atom::{Const, Temp};
    for n in [1usize, 64] {
        let left: Vec<u64> = (0..n as u64).collect();
        let right: Vec<u64> = left.iter().map(|x| 255-x).collect();
        let expr = format!("select(bit<=0,{left:?},{right:?})");
        let src = format!("fn pick(bit:Nat[1])->Reg[{n},8] witness(bit=1) requires bit<=1
            ensures result=={expr} {{return {expr};}}");
        let f = front::parse(&src).unwrap().remove(0);
        assert_eq!(f.nodes.len(), n+1);
        for i in 1..=n {
            assert_eq!(check_reason(&f, (Temp(i), Const(255))), Some("bit width"));
        }
        proof::validate(&f).unwrap();
        let b = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
        for (bit, want) in [(0, left), (1, right)] {
            assert_eq!(native::interpret(&f, &[bit]).unwrap().1, want);
            assert_eq!(b.observe(&[bit]).unwrap().1, want);
        }
    }
}

#[test]
fn register_select_rejects_incompatible_layouts_even_when_unused() {
    for expr in [
        "select(p<=p,p,q)", "select(i==[0],p,q)", "select(i<=0,[i],i)",
        "select(i<=0,p,[0])", "select(i<=0,p,r)", "select(i<=0,[0,256],q)",
        "select(i<=0,p,x)", "select(i<=0,x,p)",
    ] {
        let src = format!("fn bad(i:Nat[8],p:Reg[2,8],q:Reg[2,8],r:Reg[2,7],x:Nat[128])->Nat[8]
            witness(i=0,p=[1,2],q=[3,4],r=[5,6],x=[7,8]) requires i<=1
            ensures result==i {{let unused={expr}; return i;}}");
        assert!(front::parse(&src).unwrap_err().contains("TYPE_ERROR"), "{expr}");
    }
}

#[test]
fn register_select_preserves_unselected_arithmetic_and_call_checks() {
    for (expr, error) in [
        ("select(0<=x,[x,0],[0,x+1])", "bit width"),
        ("select(x<=0,[small(x),0],[x,0])", "call precondition"),
    ] {
        let src = format!("fn small(x:Nat[8])->Nat[8] witness(x=0) requires x<=9
            ensures result==x {{return x;}}
            fn bad(x:Nat[8])->Nat[8] witness(x=0) requires x<=255
            ensures result==x {{let unused={expr}; return x;}}");
        let f = front::parse(&src).unwrap().remove(1);
        assert!(proof::validate(&f).unwrap_err().contains(error), "{expr}");
        assert!(native::interpret(&f, &[255]).unwrap_err().contains(error), "{expr}");
        assert_eq!(circuit_flags(&f, &[255]), (true, true, true), "{expr}");
    }
}

#[test]
fn wide_select_rejects_register_conditions_mismatched_results_and_conflicting_widths() {
    for expr in ["select(x<=y,x,x)", "select(x<=x,x,y)", "select(r<=r,x,x)",
                 "select(x<=x,r,r)", "select(x==[1,0],x,x)"] {
        let src = format!("fn bad(x:Nat[128],y:Nat[65],r:Reg[2])->Nat[128]
            witness(x=[1,0],y=[1,0],r=[1,0]) requires 0<=x[0]
            ensures result==x {{return {expr};}}");
        assert!(front::parse(&src).unwrap_err().contains("TYPE_ERROR"), "{expr}");
    }
}

#[test]
fn literal_bindings_preserve_the_declared_result_width_and_all_words() {
    use front::Atom::Const;
    for bits in [1usize, 8, 64, 65, 128, 4096] {
        let n = bits.div_ceil(64);
        let low = if bits < 64 { (1u64 << bits) - 1 } else { u64::MAX };
        let mut expected = vec![0; n];
        expected[0] = low;
        let src = format!(
            "fn give(x:U64)->Nat[{bits}] witness(x=0) requires x<=1
             ensures {low}==result {{return {low};}}"
        );
        let f = front::parse(&src).unwrap().remove(0);
        assert_eq!(f.result, expected.iter().copied().map(Const).collect::<Vec<_>>());
        assert_eq!(f.post, f.result.iter().map(|&a| (a, a)).collect::<Vec<_>>());
        proof::emit("", std::slice::from_ref(&f)).unwrap();
        let circuit = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
        assert_eq!(native::interpret(&f, &[1]).unwrap().1, expected);
        assert_eq!(circuit.observe(&[1]).unwrap().1, expected);
        if n > 1 {
            let indexed = src.replace("==result", &format!("==result && result[{}]==0", n - 1));
            front::parse(&indexed).unwrap();
        } else if bits < 64 {
            let bad = src.replace(&format!("{low}==result"), &format!("result=={}", low + 1));
            assert!(front::parse(&bad).unwrap_err().contains("literal exceeds"));
        }
    }
}

#[test]
fn literal_bindings_reach_calls_folds_and_both_guard_results() {
    let src = "fn first(x:Nat[128],y:U64)->Nat[128] witness(x=[7,0],y=2)
        requires x[1]<=0 && y<=2 ensures result==x {return x;}
        fn inline(x:U64)->Nat[128] witness(x=2) requires x<=2
        ensures result==7 {return first(7,x);}
        fn step(x:U64)->Nat[128] witness(x=0) requires x<=1
        ensures result==7 {return fold(i in 0..2,acc:Nat[128]=7=>acc);}
        fn reset(x:U64)->Nat[128] witness(x=0) requires x<=1
        ensures result==1 {return fold(i in 0..2,acc:Nat[128]=0=>i);}
        fn guard(x:U64)->(bool,Nat[128]) witness(x=0) requires x<=2
        ensures result.0==true ==> (x<=1 && result.1==7)
        ensures result.0==false ==> (exists i in 0..1 => 1<x) && result.1==0
        {if x<=1 {return (true,7);} else {return (false,0);}}";
    let fs = front::parse(src).unwrap();
    proof::emit("", &fs).unwrap();
    for (i, input, active, low) in [(1, 2, true, 7), (2, 1, true, 7), (3, 1, true, 1),
                                    (4, 1, true, 7), (4, 2, false, 0)] {
        let expected = (active, vec![low, 0]);
        let f = &fs[i];
        let circuit = finite::encode(f).unwrap();
        assert_eq!(native::interpret(f, &[input]).unwrap(), expected);
        assert_eq!(circuit.observe(&[input]).unwrap(), expected);
    }
}

#[test]
fn literal_equality_and_order_retain_high_words() {
    use front::Atom::{Const, Param};
    let src = "fn wide(x:Nat[128])->Nat[128] witness(x=[0,1])
        requires x[0]<=2 ensures result==0 {return x;}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(f.post, [(Param(0), Const(0)), (Param(1), Const(0))]);
    assert!(proof::validate(&f).is_err());
    assert!(finite::encode(&f).is_err());
    let diff = front::parse(&src.replace("return x;", "return x-x;")).unwrap().remove(0);
    assert_eq!(diff.post.len(), 2);
    assert_eq!(native::interpret(&diff, &[0, 1]).unwrap().1, [0, 0]);
    let cmp = "fn small(x:Nat[128])->U64 witness(x=[7,0]) requires x<=7
        ensures result==1 {return 1;}";
    let f = front::parse(cmp).unwrap().remove(0);
    let circuit = finite::encode(&f).unwrap();
    assert_eq!(native::interpret(&f, &[7, 0]).unwrap().1, [1]);
    assert!(native::interpret(&f, &[7, 1]).is_err());
    assert!(circuit.observe(&[7, 1]).is_err());
}

#[test]
fn literal_scan_checks_the_last_lane_and_preserves_a_left_failure() {
    use column::{Atom::*, Type, Value, pair};
    let src = "fn edge(x:Nat[8])->Nat[8] witness(x=1) requires x<=1
        ensures result==255 {return 255;}";
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    for x in [0, 1] {
        assert_eq!(native::interpret(&f, &[x]).unwrap(), (true, vec![255]));
        assert_eq!(circuit.observe(&[x]).unwrap(), (true, vec![255]));
    }
    assert_eq!(front::parse(&src.replace("255", "256")).unwrap_err(), "TYPE_ERROR: return shape");

    let ty = Type { reg: true, slots: 64, bits: 8 };
    let typed = Value { reg: true, bits: 8, lanes: (0..64).map(Param).collect() };
    let valid = Value { reg: true, bits: 0, lanes: vec![Const(255); 64] };
    assert_eq!(pair(&valid, &typed, 8).unwrap().at(63), (Const(255), Param(63)));
    for bad in [Const(256), Const(u64::MAX), Param(0), Temp(0)] {
        let mut invalid = valid.clone();
        invalid.lanes[63] = bad;
        assert!(invalid.clone().typed(ty).is_none());
        for other in [&typed, &valid] {
            assert!(matches!(pair(&invalid, other, 8), Err(1)));
            assert!(matches!(pair(other, &invalid, 8), Err(1)));
        }
    }
}

#[test]
fn literal_bindings_reject_out_of_range_and_mixed_shapes() {
    for pair in ["x<=256", "256>=x", "256<=x", "x>=256"] {
        let src = format!("fn small(x:Nat[8])->Nat[8] witness(x=0) requires {pair}
            ensures result==x {{return x;}}");
        assert!(front::parse(&src).unwrap_err().contains("literal exceeds"));
        front::parse(&src.replace("256", "255")).unwrap();
    }
    for (ty, expr) in [
        ("Nat[8]", "256"), ("Nat[8]", "fold(i in 0..1,n:Nat[8]=256=>0)"),
        ("Nat[8]", "fold(i in 0..1,n:Nat[8]=0=>256)"), ("Reg[1]", "0"),
        ("Reg[2,8]", "[0,256]"), ("Reg[2]", "w"), ("Nat[128]", "[0,0]"),
        ("Nat[128]", "r"), ("Nat[128]", "x"), ("Nat[65]", "w"),
        ("Nat[128]", "fold(i in 0..2,n:Nat[128]=7=>n[1])"),
    ] {
        let src = format!("fn bad(x:U64,w:Nat[128],r:Reg[2])->{ty}
            requires x<=1 ensures result==0 {{return {expr};}}");
        let err = front::parse(&src).unwrap_err();
        assert!(err.contains("return shape") || err.contains("fold"), "{expr}: {err}");
    }
}

#[test]
fn wide_sources_reject_malformed_shapes_and_extend_only_literals() {
    use column::{Atom::*, Type, Value, pair};
    let literal = Value { reg: false, bits: 0, lanes: vec![Const(7)] };
    for bits in [1u16, 3, 8, 63, 64, 65, 127, 128, 129, 255, 4095, 4096] {
        let slots = usize::from(bits).div_ceil(64);
        let ty = Type { reg: false, slots, bits };
        let x = Value { reg: false, bits, lanes: (0..slots).map(Param).collect() };
        if bits == 1 {
            assert!(literal.clone().typed(ty).is_none());
            assert!(matches!(pair(&literal, &x, 64), Err(1)));
            continue;
        }
        let l = pair(&literal, &x, 64).unwrap();
        let r = pair(&x, &literal, 64).unwrap();
        let bound = literal.clone().typed(ty).unwrap();
        assert_eq!(bound.lanes.len(), slots);
        assert_eq!((l.count, r.count, l.bits, r.bits), (slots, slots, bits, bits));
        for pos in 0..slots {
            let expected = Const(if pos == 0 { 7 } else { 0 });
            assert_eq!(bound.lanes[pos], expected);
            assert_eq!(l.at(pos), (expected, Param(pos)));
            assert_eq!(r.at(pos), (Param(pos), expected));
        }
        let mut short = x.clone();
        short.lanes.pop();
        assert!(short.clone().typed(ty).is_none());
        assert!(matches!(pair(&short, &x, 64), Err(2 | 3)));
        assert!(matches!(pair(&x, &short, 64), Err(2 | 3)));
    }
    let extra = Value { reg: false, bits: 0, lanes: vec![Const(7), Const(0)] };
    assert!(matches!(pair(&literal, &extra, 128), Err(3)));
    let reg = Value { reg: true, bits: 8, lanes: vec![Param(0), Param(1)] };
    assert!(literal.clone().typed(reg.ty()).is_none());
    assert!(matches!(pair(&reg, &literal, 8), Err(2)));
    let lanes = Value { reg: true, bits: 0, lanes: vec![Const(7), Const(3)] };
    assert_eq!(pair(&lanes, &reg, 8).unwrap().at(1), (Const(3), Param(1)));
    assert_eq!(lanes.clone().typed(reg.ty()).unwrap().lanes, lanes.lanes);
    let src = "fn bad(x:Nat[65])->Nat[65] witness(x=[1,0]) requires x[1]<=0
        ensures result==x {let unused=x+[1,2]; return x;}";
    assert!(front::parse(src).unwrap_err().contains("different multiword shapes"));
}

#[test]
fn wide_literal_carry_and_borrow_cross_all_64_words() {
    let mut below = [u64::MAX; 64];
    below[63] = 0;
    let mut above = [0; 64];
    above[63] = 1;
    for (expr, input, expected, invalid, reason, bound) in [
        ("1+x", below, above, [u64::MAX; 64], "multiword overflow", "x[63]<=0"),
        ("x-1", above, below, [0; 64], "multiword underflow", "1<=x[63]"),
    ] {
        let src = format!(
            "fn step(x:Nat[4096])->Nat[4096] witness(x={input:?}) requires 0<=x[0]
             ensures result=={expr} {{return {expr};}}"
        );
        let f = front::parse(&src).unwrap().remove(0);
        assert_eq!(native::interpret(&f, &input).unwrap().1, expected);
        assert!(native::interpret(&f, &invalid).unwrap_err().contains(reason));
        assert!(proof::emit("", &[f]).unwrap_err().contains(reason));
        let safe = front::parse(&src.replace("0<=x[0]", bound)).unwrap();
        proof::emit("", &safe).unwrap();
    }
}

#[test]
fn wide_dead_results_check_the_partial_word_and_final_borrow() {
    for (expr, valid, invalid) in [
        ("1+x", [u64::MAX, 0], [u64::MAX, 1]),
        ("x-1", [0, 1], [0, 0]),
        ("1-x", [1, 0], [0, 1]),
    ] {
        let src = format!(
            "fn dead(x:Nat[65])->Nat[65] witness(x={invalid:?}) requires x[1]<=1
             ensures result==x {{let unused={expr}; return x;}}"
        );
        let f = front::parse(&src).unwrap().remove(0);
        assert_eq!(native::interpret(&f, &valid).unwrap().1, valid);
        assert!(native::interpret(&f, &invalid).is_err());
        assert!(proof::validate(&f).is_err());
        assert!(finite::encode(&f).is_err());
    }
}

#[test]
fn single_words_and_registers_keep_independent_checked_arithmetic() {
    let fs = front::parse(
        "fn single(x:U64)->U64 witness(x=1) requires 0<=x ensures result==x+1 {return x+1;}
         fn lanes(x:Reg[2])->Reg[2] witness(x=[1,2]) requires 0<=x[0]
         ensures result==x+[1,0] {return x+[1,0];}",
    )
    .unwrap();
    assert_eq!(native::interpret(&fs[0], &[1]).unwrap().1, [2]);
    assert!(native::interpret(&fs[0], &[u64::MAX]).is_err());
    assert_eq!(native::interpret(&fs[1], &[1, 2]).unwrap().1, [2, 2]);
    assert!(native::interpret(&fs[1], &[u64::MAX, 0]).is_err());
}

#[test]
fn multiword_crosses_limbs_without_crossing_the_horizon() {
    let fs = front::parse(&format!("{WIDE_SUM}\n{WIDE_SUB}")).unwrap();
    proof::emit("", &fs).unwrap();
    for (f, want) in fs
        .iter()
        .zip([vec![0, 1], vec![u64::MAX, u64::MAX, u64::MAX, 0]])
    {
        let b = finite::encode(f).unwrap();
        omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
        assert_eq!(native::interpret(f, &f.witness).unwrap().1, want);
        assert_eq!(b.observe(&f.witness).unwrap().1, want);
    }
    let vector = WIDE_SUM.replace("Nat[128]", "Reg[2,64]");
    let f = front::parse(&vector).unwrap().remove(0);
    assert!(proof::validate(&f).is_err());
    assert!(native::interpret(&f, &f.witness).is_err());
}

#[test]
fn partial_word_horizon_is_checked_on_inputs_and_dead_temporaries() {
    let src = "@instantiate(B=[65,128]) fn<const B:usize> inc(x:Nat[B])->Nat[B]
        witness(x=[18446744073709551615,0]) requires x[1]<=0
        ensures result==x+1 {return x+1;}";
    let fs = front::parse(src).unwrap();
    assert_eq!(fs.len(), 2);
    proof::emit("", &fs).unwrap();
    for f in &fs {
        let b = finite::encode(f).unwrap();
        omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
        for n in [0, 1, u64::MAX - 1, u64::MAX] {
            let want = n as u128 + 1;
            let words = [want as u64, (want >> 64) as u64];
            assert_eq!(native::interpret(f, &[n, 0]).unwrap().1, words);
            assert_eq!(b.observe(&[n, 0]).unwrap().1, words);
        }
    }
    let mut f = front::parse(
        "fn extra(x:Nat[65])->Nat[65] witness(x=[18446744073709551615,0])
        requires x[1]<=1 ensures result==x { let dead=(x+1)-1; return x; }",
    )
    .unwrap()
    .remove(0);
    assert!(native::interpret(&f, &[0, 2]).is_err());
    assert!(native::interpret(&f, &[u64::MAX, 1]).is_err());
    assert!(proof::validate(&f).is_err());
    assert!(finite::encode(&f).is_err());
    let err=scout::prepare(&mut f,|_,_,_,_|Ok(response(&format!(
        "sat\n(\n (define-fun x0 () (_ BitVec 64) #b{:064b})\n (define-fun x1 () (_ BitVec 64) #b{:064b})\n)\n",u64::MAX,1)))).unwrap_err();
    assert!(
        err.contains("COUNTEREXAMPLE")
            && err.contains("bit width")
            && err.contains("18446744073709551615"),
        "{err}"
    );
    let zero = src.replace("x[1]<=0", "x<=0").replace("18446744073709551615", "0");
    for f in front::parse(&zero).unwrap() {
        assert_eq!(native::interpret(&f, &[0,0]).unwrap().1, [1,0]);
        for nonzero in [[1,0], [0,1]] {
            assert!(native::interpret(&f, &nonzero).is_err());
        }
    }
    let literal = src.replace("x+1", "select(x[0]<=1,1,0)+select(x[0]<=1,1,0)");
    for f in front::parse(&literal).unwrap() {
        assert_eq!(native::interpret(&f, &[1, 0]).unwrap().1, [2, 0]);
        assert_eq!(native::interpret(&f, &[2, 0]).unwrap().1, [0, 0]);
    }
}

#[test]
fn multiword_detects_terminal_carry_and_borrow() {
    for (op, inputs, reason) in [
        ("+", [u64::MAX, u64::MAX], "multiword overflow"),
        ("-", [0, 0], "multiword underflow"),
    ] {
        let src = format!(
            "fn bad(x:Nat[128])->Nat[128] witness(x=[1,0]) requires 0<=x[0] ensures result==x {{let unused=x{op}1;return x;}}"
        );
        let f = front::parse(&src).unwrap().remove(0);
        assert!(proof::validate(&f).unwrap_err().contains(reason));
        assert!(native::interpret(&f, &inputs).unwrap_err().contains(reason));
        assert!(finite::encode(&f).is_err());
    }
    let src = "fn both(x:Nat[65])->Nat[65] witness(x=[1,0]) requires 0<=x[0] ensures result==1+1 {return 1+1;}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(native::interpret(&f, &f.witness).unwrap().1, [2, 0]);
}

const COMPOSED: &str = "fn pair(x:Nat[8])->Reg[2,8] witness(x=10) requires x<=254
    ensures result[0]==x && result[1]==x+1 { return [x,x+1]; }
fn swap(p:Reg[2,8])->Reg[2,8] witness(p=[0,255]) requires p[0]<=255
    ensures result == [p[1],p[0]] { return [p[1],p[0]]; }
fn compose(x:Nat[8])->Reg[2,8] witness(x=10) requires x<=254
    ensures result == [x+1,x] { let p=pair(x); return swap([p[0],p[1]]); }";

#[test]
fn register_values_preserve_order_and_operand_proofs() {
    let fs = front::parse(COMPOSED).unwrap();
    proof::emit("", &fs).unwrap();
    for (f, want) in fs.iter().zip([[10, 11], [255, 0], [11, 10]]) {
        let circuit = finite::encode(f).unwrap();
        omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
        assert_eq!(native::interpret(f, &f.witness).unwrap().1, want);
        assert_eq!(circuit.observe(&f.witness).unwrap().1, want);
    }
    let wrong = front::parse(&COMPOSED.replace("return [x,x+1]", "return [x+1,x]")).unwrap();
    assert!(proof::validate(&wrong[0]).is_err());
    let unused=front::parse("fn f(x:Nat[8])->Nat[8] witness(x=10) requires x<=255 ensures result==x {let a=[x,x+1]; return a[0];}").unwrap();
    assert!(proof::validate(&unused[0]).is_err());
    assert!(native::interpret(&unused[0], &[255]).is_err());
}

mod binding_traces {
    use super::*;
    use column::{Atom, Atom::*, RelationHost, Node, WordHost, WordLimit};

    #[derive(Debug, PartialEq)]
    pub(super) enum Request { Bind(Node, Option<u16>), Check(Atom, WordLimit), View(Atom, Atom, bool) }
    use Request::*;
    pub(super) struct Log { pub(super) sent: Vec<Request>, pub(super) stop: usize }
    impl Log {
        fn send(&mut self, request: Request) -> Result<()> {
            self.sent.push(request);
            if self.sent.len() == self.stop { Err("first failure".into()) } else { Ok(()) }
        }
    }
    impl WordHost for Log {
        fn bind(&mut self, node: Node, width: Option<u16>) -> Result<Atom> {
            self.send(Bind(node, width))?;
            Ok(Temp(200 - self.sent.len()))
        }
        fn check(&mut self, a: Atom, limit: WordLimit) -> Result<()> {
            self.send(Check(a, limit))
        }
    }
    impl RelationHost for Log {
        fn equation(&mut self, (x,y): (Atom,Atom), sum: bool) -> (Atom,Atom) {
            self.sent.push(View(x,y,sum));
            (x,x)
        }
    }
    #[test]
    fn arithmetic_requests_bind_low_before_high_and_check_exact_before_width() {
        use column::{Node::*, Op::*, Value, pair};
        for (bits, words, reg) in [
            (8, 1, false), (16, 2, true), (64, 1, false), (65, 2, false),
            (128, 2, false), (129, 3, false), (4095, 64, false), (4096, 64, false),
        ] {
            let x = Value { reg, bits, lanes: (0..words).map(Param).collect() };
            let y = Value { reg, bits, lanes: (words..2*words).map(Param).collect() };
            let p = pair(&x, &y, 64).unwrap();
            for op in [Add, Sub] {
                let mut expected = Vec::new();
                let mut lows = Vec::new();
                let mut carry = Const(0);
                for i in 0..words {
                    let (x, y) = (x.lanes[i], y.lanes[i]);
                    let low = Temp(199 - expected.len());
                    lows.push(low);
                    if bits <= 64 {
                        expected.push(Bind(Binary(op, x, y), Some(bits)));
                    } else {
                        expected.push(Bind(Limb { op, x, y, carry, high: false }, None));
                        let next = Temp(199 - expected.len());
                        expected.push(Bind(Limb { op, x, y, carry, high: true }, None));
                        carry = next;
                    }
                }
                if bits > 64 {
                    expected.push(Check(carry, WordLimit::Exact(op)));
                    if bits % 64 != 0 {
                        expected.push(Check(*lows.last().unwrap(), WordLimit::Bits(bits % 64)));
                    }
                }
                let mut log = Log { sent: Vec::new(), stop: 0 };
                assert_eq!(p.arithmetic(op, &mut log).unwrap(), Value { reg, bits, lanes: lows });
                assert_eq!(log.sent, expected);
                for stop in 1..=expected.len() {
                    let mut log = Log { sent: Vec::new(), stop };
                    assert_eq!(p.arithmetic(op, &mut log).unwrap_err(), "first failure");
                    assert_eq!(log.sent, expected[..stop]);
                }
            }
        }
    }

    #[test]
    fn selection_keeps_one_flag_across_words_and_checks_each_reused_lane() {
        use column::{Value, pair};
        let value = |bits, reg, lanes| Value { reg, bits, lanes };
        let a = value(65, false, vec![Param(0), Param(1)]);
        let b = value(65, false, vec![Param(2), Param(3)]);
        let cond = pair(&a,&b,64).unwrap();
        for (reg,bits,n) in [
            (false,8,1), (false,65,2), (false,128,2), (false,4095,64), (false,4096,64),
            (true,7,1), (true,8,2), (true,64,64),
        ] {
            let x = value(bits, reg, (4..4+n).map(Param).collect());
            let y = value(bits, reg, (4+n..4+2*n).map(Param).collect());
            let result = pair(&x,&y,64).unwrap();
            for eq in [true,false] {
                for hit in [true,false] {
                    if hit && bits > 64 { continue; }
                    let cached = hit.then(|| (0..n).map(Temp).collect::<Vec<_>>());
                    let mut log = Log { sent: vec![], stop: 0 };
                    let v = cond.choose(eq,&result,cached.clone(),&mut log).unwrap();
                    assert_eq!((v.reg,v.bits,v.lanes.len()),(reg,bits,n));
                    if hit {
                        assert_eq!(v.lanes, cached.clone().unwrap());
                        assert_eq!(log.sent, v.lanes.iter().map(|&a| Check(a,WordLimit::Bits(bits))).collect::<Vec<_>>());
                    } else {
                        let start = if eq { 8 } else { 6 };
                        let flag = Temp(201-start);
                        let shared = reg || bits > 64;
                        assert_eq!(log.sent.len(),start + if shared { 2*n } else { 0 });
                        for j in (1..start).step_by(2) {
                            assert_eq!(log.sent[j],Check(Temp(200-j),WordLimit::Bits(if shared {64} else {bits})));
                        }
                        if shared {
                            for i in 0..n {
                                let at = start+2*i;
                                assert_eq!(log.sent[at],Bind(Node::Select {
                                    left:Const(1), right:flag, yes:x.lanes[i], no:y.lanes[i],
                                },None));
                                let width = if reg {bits} else if i+1<n {64} else {bits-64*i as u16};
                                assert_eq!(v.lanes[i], Temp(199-at));
                                assert_eq!(log.sent[at+1],Check(v.lanes[i],WordLimit::Bits(width)));
                            }
                        } else {
                            assert_eq!(v.lanes,[flag]);
                        }
                    }
                    for stop in 1..=log.sent.len() {
                        let mut fail = Log { sent: vec![], stop };
                        assert_eq!(cond.choose(eq,&result,cached.clone(),&mut fail).unwrap_err(),"first failure");
                        assert_eq!(fail.sent,log.sent[..stop]);
                    }
                }
            }
        }
    }

    #[test]
    fn table_shape_precedes_host_work_and_literal_width_follows_the_index() {
        use column::{Table, TableError};
        let mut log = Log { sent: vec![], stop: 1 };
        let axis = Temp(9);
        for bad in [Table::Register(&[], 8), Table::Register(&[Const(1);65], 8),
            Table::Register(&[Const(1)],65)] {
            assert_eq!(bad.read(axis,8,&mut log), Err(TableError::Shape));
        }
        assert_eq!(Table::Text(&[1;129]).read(axis,8,&mut log),Err(TableError::Text));
        assert!(log.sent.is_empty());
        let wide = Table::Register(&[Const(256)],0);
        assert_eq!(wide.read(axis,8,&mut log),Err(TableError::Host("first failure".into())));
        assert_eq!(log.sent,[Check(axis,WordLimit::Index(0))]);
        assert_eq!(wide.read(axis,4096,&mut log),Ok((Const(256),64)));
    }

    #[test]
    fn lookups_check_register_bounds_and_stop_on_the_first_failure() {
        use column::{Table, TableError};
        let lanes: Vec<_> = (0..64).map(Param).collect();
        let bytes: Vec<_> = (1..=128).collect();
        let axis = Param(64);
        for source in [
            Table::Register(&lanes[..1], 8), Table::Register(&lanes[..3], 16),
            Table::Register(&lanes, 64), Table::Register(&[Const(3), Const(5)], 0),
            Table::Text(&[]), Table::Text(b"a"), Table::Text("水".as_bytes()), Table::Text(&bytes),
        ] {
            let mut expected = vec![];
            let (items, mut word, bits) = match source {
                Table::Register(a, width) => {
                    let (&last, first) = a.split_last().unwrap();
                    expected.push(Check(axis, WordLimit::Index(first.len() as u64)));
                    (first.to_vec(), last, if width == 0 { 8 } else { width })
                }
                Table::Text(s) => (s.iter().map(|&b| Const(b as u64)).collect(), Const(0), 64),
            };
            for (i, &yes) in items.iter().enumerate().rev() {
                expected.push(Bind(Node::Select {
                    left: axis, right: Const(i as u64), yes, no: word,
                }, None));
                word = Temp(200 - expected.len());
                if matches!(source, Table::Register(..)) {
                    expected.push(Check(word, WordLimit::Bits(bits)));
                }
            }
            let mut log = Log { sent: vec![], stop: 0 };
            assert_eq!(source.read(axis, 8, &mut log), Ok((word, bits)));
            assert_eq!(log.sent, expected);
            for stop in 1..=expected.len() {
                let mut log = Log { sent: vec![], stop };
                assert_eq!(source.read(axis, 8, &mut log), Err(TableError::Host("first failure".into())));
                assert_eq!(log.sent, expected[..stop]);
            }
        }
        let mut log = Log { sent: vec![], stop: 0 };
        let too_large = Table::Register(&[Const(256)], 0);
        assert_eq!(too_large.read(axis, 8, &mut log), Err(TableError::Literal));
        assert_eq!(log.sent, [Check(axis, WordLimit::Index(0))]);
    }
}

#[test]
fn binary_steps_keep_the_borrow_direction_and_sum_boundary() {
    use binding_traces::{Log, Request::*};
    use column::{Atom::*, RelationError, Node, Op, Value, WordLimit, pair};
    // Vary the final live width independently of a whole-word boundary.
    let shapes = (1usize..=64).flat_map(|n| {
        let tail = n as u16;
        [(tail, true, n), (64 * (tail - 1) + tail, false, n)]
    });
    for (bits, reg, count) in shapes.chain([(8, true, 3), (64, true, 1), (64, false, 1),
        (65, false, 2), (128, false, 2), (4095, false, 64)])
    {
        let left = Value { reg, bits, lanes: (0..count).map(Param).collect() };
        let right = Value { reg, bits, lanes: (count..2*count).map(Param).collect() };
        let p = pair(&left, &right, 64).unwrap();
        let prefix = vec![(Const(7),Const(9))];
        for op in [1,2] {
            let mut expected = Vec::new();
            let mut bounds = prefix.clone();
            let mut carry = Const(0);
            for i in 0..count {
                let (a,b) = (Param(i), Param(count+i));
                let (lo,hi) = if op == 1 { (a,b) } else { (b,a) };
                if bits <= 64 {
                    bounds.push((lo,hi));
                } else {
                    expected.push(Bind(Node::Limb { op: Op::Sub, x:hi, y:lo, carry, high:true }, None));
                    carry = Temp(199-i);
                }
            }
            if bits > 64 { bounds.push((carry, Const(0))); }
            let (mut equal, mut ordered) = (prefix.clone(), prefix.clone());
            let mut log = Log { sent: vec![], stop: 0 };
            p.comparison(op, 8, 8, &mut equal, &mut ordered, &mut log).unwrap();
            assert_eq!((&log.sent, &ordered, &equal), (&expected, &bounds, &prefix));
            for stop in 1..=expected.len() {
                let mut log = Log { sent: vec![], stop };
                ordered.clone_from(&prefix);
                assert_eq!(p.comparison(op, 8, 8, &mut equal, &mut ordered, &mut log),
                    Err(RelationError::Host("first failure".into())));
                assert_eq!(log.sent, expected[..stop]);
                assert_eq!(ordered, prefix);

                let mut computed = right.clone();
                computed.lanes[stop-1] = Temp(100);
                let q = pair(&left, &computed, 64).unwrap();
                log.sent.clear();
                assert_eq!(q.comparison(op, 8, 8, &mut equal, &mut ordered, &mut log),
                    Err(RelationError::Computed));
                assert_eq!(log.sent, expected[..stop-1]);
                assert_eq!(ordered, prefix);
            }
        }
        for before in [8, 9] {
            let (mut equal, mut ordered) = (prefix.clone(), prefix.clone());
            let mut log = Log { sent: vec![], stop: 0 };
            p.comparison(3, before, 8, &mut equal, &mut ordered, &mut log).unwrap();
            let sum = !reg && bits == 64 && before == 8;
            assert_eq!(log.sent, (0..count).map(|i| View(Param(i), Param(count+i), sum)).collect::<Vec<_>>());
            let mut expected = prefix.clone();
            expected.extend((0..count).map(|i| (Param(i), Param(i))));
            assert_eq!(equal, expected);
            assert_eq!(ordered, prefix);
        }
        for op in [Op::Add, Op::Sub] {
            let mut expected = Vec::new();
            let mut lanes = Vec::new();
            let mut carry = Const(0);
            for i in 0..count {
                let (x, y) = (Param(i), Param(count+i));
                if bits <= 64 {
                    expected.push(Bind(Node::Binary(op, x, y), Some(bits)));
                    lanes.push(Temp(199-i));
                } else {
                    expected.push(Bind(Node::Limb { op, x, y, carry, high: false }, None));
                    expected.push(Bind(Node::Limb { op, x, y, carry, high: true }, None));
                    lanes.push(Temp(199-2*i));
                    carry = Temp(198-2*i);
                }
            }
            if bits > 64 {
                expected.push(Check(carry, WordLimit::Exact(op)));
                if bits % 64 != 0 {
                    expected.push(Check(*lanes.last().unwrap(), WordLimit::Bits(bits % 64)));
                }
            }
            let mut log = Log { sent: vec![], stop: 0 };
            let v = p.arithmetic(op, &mut log).unwrap();
            assert_eq!((v.reg, v.bits, v.lanes), (reg, bits, lanes));
            assert_eq!(log.sent, expected);
            for stop in 1..=expected.len() {
                let mut log = Log { sent: vec![], stop };
                assert_eq!(p.arithmetic(op, &mut log).unwrap_err(), "first failure");
                assert_eq!(log.sent, expected[..stop]);
            }
        }
    }
}

#[test]
fn expression_layout_keeps_carry_out_of_register_lanes_and_checks_unused_words() {
    let add = |ty| {
        let source = format!("fn add(x:{ty},y:{ty})->{ty}
            witness(x=[0,0],y=[0,0]) requires x[0]>=0
            ensures result==x+y {{return x+y;}}");
        front::parse(&source).unwrap().remove(0)
    };
    let args = [u64::MAX, 0, 1, 0];
    for ty in ["Nat[65]", "Nat[128]"] {
        assert_eq!(native::interpret(&add(ty), &args).unwrap(), (true, vec![0, 1]));
    }
    let reg = add("Reg[2,64]");
    assert_eq!(native::interpret(&reg, &args).unwrap_err(),
        "PROOF_GAP: invalid arithmetic in reference evaluator");
    assert_eq!(native::interpret(&reg, &[4, 2, 7, 3]).unwrap(), (true, vec![11, 5]));

    let dead = "fn unused(x:Nat[65])->Nat[65] witness(x=[0,0])
        requires x[1]<=1 ensures result==x {let t=select(x<=7,1,x)+1; return x;}";
    let f = front::parse(dead).unwrap().remove(0);
    assert_eq!(native::interpret(&f, &[u64::MAX, 0]).unwrap().1, [u64::MAX, 0]);
    assert_eq!(native::interpret(&f, &[u64::MAX, 1]).unwrap_err(), "INVALID_INPUT: bit width");
    assert!(proof::validate(&f).unwrap_err().contains("bit width"));
}

#[test]
fn expression_layout_reports_the_first_error_and_rejects_empty_storage() {
    use column::{Type, type_request};
    let literal = Type { reg: false, slots: 1, bits: 0 };
    for bits in [8, 65, 4096] {
        let empty = Type { slots: 0, bits, ..literal };
        assert_eq!(type_request(literal,literal,empty,true,[1,1])[0], if bits <= 64 { 2 } else { 3 });
    }
    let byte = Type { bits: 8, ..literal };
    let left = type_request(literal,literal,byte,true,[0,0]);
    let right = type_request(literal,literal,byte,true,[1,0]);
    assert_eq!((left[0],left[3]), (6,0));
    assert_eq!((right[0],right[3]), (7,1));
    assert_eq!(type_request(literal,literal,byte,true,[1,2])[0], 1);
    assert_eq!(type_request(literal,literal,byte,false,[1,2]), [4,2,1,0]);
    assert_eq!(type_request(literal,literal,literal,true,[2,2])[0], 0);
    for (expr, error) in [
        ("a+r", "incompatible bit widths"),
        ("b+256", "literal exceeds bit width"),
        ("b+255", "incompatible lane types"),
        ("x+[0,0]", "different multiword shapes"),
        ("select(a<=256,x,1)", "literal exceeds bit width"),
        ("select(a<=r,1,256)", "select requires scalar operands"),
        ("[256,a,r[0]]", "incompatible register lane widths"),
        ("[256,a,255]", "literal exceeds register lane width"),
        ("[a,255,256]", "literal exceeds register lane width"),
        ("[256,x]", "register lanes must be single-word scalars"),
    ] {
        let src = format!("fn bad(a:Nat[8],b:Reg[1,8],r:Reg[2,16],x:Nat[65])->Nat[8]
            requires a<=8 ensures result==a {{let t={expr}; return a;}}");
        assert_eq!(front::parse(&src).unwrap_err(), format!("TYPE_ERROR: {error}"), "{expr}");
    }
}

#[test]
fn register_literal_shape_and_width_limits() {
    let make = |n, words: &str| {
        format!(
            "fn f(x:Nat[8],y:U64)->Reg[{n},8] witness(x=0,y=0) requires x<=255 ensures result==[{words}] {{return [{words}];}}"
        )
    };
    for n in [1, 64] {
        let list = vec!["x"; n].join(",");
        let f = front::parse(&make(n, &list)).unwrap().remove(0);
        assert_eq!(native::interpret(&f, &[255, 0]).unwrap().1, vec![255; n]);
    }
    for (n, words) in [
        (1, ""),
        (1, "x,"),
        (1, "x,y"),
        (1, "[x]"),
        (1, "256"),
        (2, "x"),
        (2, "x,y"),
        (2, "256,x"),
        (2, "x,256"),
    ] {
        assert!(front::parse(&make(n, words)).is_err(), "{words}");
    }
    assert!(
        front::parse(&make(64, &vec!["x"; 65].join(",")))
            .unwrap_err()
            .contains("64 lanes")
    );
    let prefix = vec!["x"; 63].join(",");
    for (last, error) in [
        ("x x", "PARSE_ERROR: expected ,, got \"x\""),
        ("y )", "TYPE_ERROR: incompatible register lane widths"),
        ("256", "TYPE_ERROR: literal exceeds register lane width"),
        ("256,", "TYPE_ERROR: register literal exceeds 64 lanes"),
        ("[x])", "TYPE_ERROR: register lanes must be single-word scalars"),
    ] {
        assert_eq!(front::parse(&make(64, &format!("{prefix},{last}"))).unwrap_err(), error);
    }
    let deep = make(1, &format!("{}x{}", "[".repeat(64), "]".repeat(64)));
    assert!(front::parse(&deep).unwrap_err().contains("nesting"));
    assert!(
        front::parse(
            &make(1, "y")
                .replace("y:U64", "y:Nat[128]")
                .replace("y=0", "y=[0,0]")
        )
        .is_err()
    );
    let f = front::parse(&make(2, "0,x")).unwrap().remove(0);
    assert_eq!(native::interpret(&f, &[9, 0]).unwrap().1, [0, 9]);
}

#[test]
fn scanner_original_spans_keep_the_delimiter_and_pending_word() {
    for n in [1, 3, 7, 8, 9, 15, 16, 17, 64, 255] {
        let name = "a".repeat(n);
        let comment = "b".repeat(n);
        let text = r#""a\uD83D\uDE00\n水""#;
        let source = format!("{name},//{comment}水[\"\n\u{2003}x==>{text} {name}");
        let tokens = front::lex(&source).unwrap();
        assert_eq!(tokens.iter().map(|t| t.raw).collect::<Vec<_>>(),
                   [name.as_str(), ",", "x", "==>", text, name.as_str()]);
        assert_eq!(tokens[4].decoded.as_deref(), Some("a\u{1f600}\n水".as_bytes()));
        assert!(tokens.iter().enumerate().all(|(i,t)| (i == 4) == t.decoded.is_some()));
        for tail in ["", "//", "//comment", "\u{3000}", " //x\n"] {
            let src = format!("{name}{tail}");
            let t = front::lex(&src).unwrap();
            assert_eq!(t.len(), 1);
            assert_eq!(t[0].raw, name);
        }
    }
}

#[test]
fn scanner_token_delivery_only_borrows_complete_utf8_scalars() {
    let source = "one　x,\"水💧\"";
    let bytes = source.as_bytes();
    for start in 0..bytes.len() {
        for end in start + 1..=bytes.len() {
            let first = u64::from(bytes[start]);
            let after = u64::from(bytes.get(end).copied().unwrap_or(0));
            let (valid, [admit, _]) = column::generated_tokens::omega_token_span([first, after]);
            assert!(valid);
            assert_eq!(admit == 1, source.get(start..end).is_some(), "{start}..{end}");
        }
    }
    let tokens = front::lex(source).unwrap();
    assert_eq!(tokens.iter().map(|token| token.raw).collect::<Vec<_>>(),
               ["one", "x", ",", "\"水💧\""]);
    assert_eq!(tokens.last().unwrap().decoded.as_deref(), Some("水💧".as_bytes()));
}

#[test]
fn scanner_original_error_order_and_capacity() {
    let error = |s: &str| front::lex(s).err().unwrap();
    let full = ",".repeat(4096);
    assert_eq!(front::lex(&format!("{full} //end")).unwrap().len(), 4096);
    for tail in ["$", "word", "\"\\uD800", "("] {
        assert_eq!(error(&format!("{full}{tail}")), "CAPACITY: token 4096 at byte 4096");
    }
    assert_eq!(error(&format!("{}$", " ".repeat(65535))), "CAPACITY: source byte 65535");
    assert_eq!(front::lex(&"a".repeat(65535)).unwrap()[0].raw.len(), 65535);
    for n in [6, 7, 8, 9, 14, 15, 16] {
        let prefix = format!("{}\u{2003}", " ".repeat(n));
        for tail in [r#""\uD800"#, r#""\uD800\u1234""#, r#""\uDE00""#, r#""\"#] {
            assert_eq!(error(&format!("{prefix}{tail}")),
                       format!("PARSE_ERROR: invalid text at byte {}", prefix.len()));
        }
    }
    let max = "a".repeat(128);
    assert_eq!(error(&format!("\"{max}\\u0000\"")), "PARSE_ERROR: embedded zero at byte 0");
    assert_eq!(error(&format!("\"{max}\\uD800")), "PARSE_ERROR: invalid text at byte 0");
    assert_eq!(error(&format!("\"{max}\\uD83D\\uDE00\"")), "CAPACITY: text exceeds 128 bytes at byte 0");
}

#[test]
fn scanner_step_bounds_and_eof() {
    let fs = front::parse(include_str!("../bootstrap/tokens.omega")).unwrap();
    let f = fs.iter().find(|f| f.name == "advance").unwrap();
    let cert = finite::encode(f).unwrap();
    omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
    for (input, output) in [
        ([1, 0, 0, 0, 0, 1, 65535, 65000, 4095], [0, 65535, 65000, 2]),
        ([0, 0xe3, 0x80, 0x80, 1, 3, 20, 8, 4096], [0, 23, 20, 1]),
        ([0, 47, 47, 0, 0, 1, 7, 1, 4096], [2, 8, 7, 1]),
        ([2, 10, 0, 0, 0, 1, 18, 7, 4096], [0, 19, 7, 1]),
        ([0, 34, 0, 0, 0, 1, 4, 0, 4096], [0, 4, 4, 4]),
        ([0, 34, 0, 0, 0, 1, 4, 0, 4095], [0, 4, 4, 3]),
    ] {
        assert_eq!(column::omega_advance(input), (true, output));
        assert_eq!(cert.observe(&input).unwrap().1, output);
    }
    assert!(cert.observe(&[0, 0, 0, 0, 0, 0, 0, 0, 0]).is_err());
    let program = COMPOSED.replace("fn pair", "// hello\n// second\nfn\u{3000}pair");
    assert_eq!(front::parse(&program).unwrap().len(), 3);
}

#[test]
fn scanner_whitespace_and_eof_match_source_boundaries() {
    for ch in (0..=0x10ffff).filter_map(char::from_u32) {
        if ch.is_ascii() { continue; }
        let mut bytes = [0; 4];
        let size = ch.encode_utf8(&mut bytes).len();
        let (scalar, width) = column::source_scalar(bytes);
        let fields = [0, bytes[0] as u64, bytes[1] as u64, bytes[2] as u64,
                      scalar as u64, width, 0, 0, 4096];
        let row = column::scanner_step(size, fields, 0);
        assert_eq!((row[1], row[3]), if ch.is_whitespace() { (size as u64, 1) } else { (0, 4) });
    }
    for mode in 0..=2 {
        assert_eq!(column::cursor(65536, 0, mode), 0);
        assert_eq!(column::cursor(65535, 65534, mode), 1);
        assert_eq!(column::cursor(65535, 65535, mode), if mode == 1 { 1 } else { 2 });
    }
    let prefix = format!("{}\u{3000}last", "+".repeat(4095));
    let tail = format!("{prefix}// [\" \u{3000}");
    assert!(front::parse(&tail).unwrap_err().starts_with("PARSE_ERROR"));
    for extra in ["word", "\"unterminated", "+"] {
        let s = format!("{tail}\n\u{a0}");
        assert_eq!(front::parse(&format!("{s}{extra}")).unwrap_err(),
                   format!("CAPACITY: token 4096 at byte {}", s.len()));
    }
    assert_eq!(front::parse("word\u{3000}#").unwrap_err(),
               "PARSE_ERROR: invalid symbol Some('#') at byte 7");
}

#[test]
fn scanner_depth_ignores_comment_and_quoted_delimiters() {
    let brackets = "(".repeat(65);
    let source = byte_rule(&format!("\"{brackets}\""));
    front::parse(&format!("//{brackets}\n{source}//{brackets}")).unwrap();
    let prefix = format!("//{brackets}\n\u{2003}{}", "[".repeat(64));
    assert_eq!(front::parse(&format!("{prefix}(")).unwrap_err(),
               format!("CAPACITY: nesting 64 at byte {}", prefix.len()));
    let nested = |depth, c: u8| {
        column::checked_depth(column::generated_scanner::omega_nesting([depth, c as u64]).1[0])
    };
    assert_eq!(nested(0, b']'), Some(0));
    assert_eq!(nested(64, b')'), Some(63));
    assert_eq!(nested(64, b'['), None);
    assert_eq!(nested(64, b'{'), Some(64));
}

#[test]
fn scanner_span_only_stalls_for_a_word_flush() {
    let valid = |mode, [after, end, start, event]: [u64; 4]| {
        column::omega_span([mode, event, after, start, 9, end, 9]).1[0] == 1
    };
    assert!(valid(1, [0, 9, 0, 2]));
    for step in [[1, 9, 0, 2], [0, 9, 0, 1], [0, 8, 0, 2], [0, 10, 0, 2],
                 [0, 9, 10, 2], [0, 65536, 0, 2]] {
        assert!(!valid(1, step));
        assert_eq!(column::omega_deliver([
            step[0], step[1], step[2], step[3], 1, 9, 9, 64, 40,
        ]).1[3], 5);
    }
    assert!(!valid(0, [0, 9, 0, 2]));
    assert_eq!(column::omega_block([1, 3, 1, 8, 11, 3]).1, [1, 11, 1, 1, 0, 3]);
    assert_eq!(column::omega_block([1, 3, 1, 7, 11, 3]).1, [1, 10, 1, 1, 0, 3]);
    assert_eq!(column::omega_block([1, 3, 1, 8, 10, 3]).1, [1, 11, 1, 5, 0, 3]);
}

#[test]
fn scanner_circuits_preserve_delimiters_and_distinguish_raw_bytes_from_scalars() {
    let rules = front::parse(include_str!("../bootstrap/scanner.omega")).unwrap();
    let circuit = |name| {
        let f = rules.iter().find(|f| f.name == name).unwrap();
        let cert = finite::encode(f).unwrap();
        omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
        cert
    };
    let delivery = circuit("deliver");
    for (input, expected) in [
        ([0, 3, 0, 2, 1, 3, 4, 64, 40], [0, 3, 0, 2, 0, 64]),
        ([0, 4, 3, 2, 0, 3, 4, 64, 40], [0, 4, 3, 6, 0, 65]),
        ([0, 4, 3, 2, 0, 3, 3, 64, 40], [0, 4, 3, 5, 0, 64]),
        ([0, 3, 3, 3, 0, 3, 4, 64, 34], [0, 3, 3, 3, 2, 64]),
        ([0, 3, 3, 7, 0, 3, 3, 64, 0], [0, 3, 3, 7, 0, 64]),
    ] {
        assert_eq!(column::omega_deliver(input).1, expected);
        assert_eq!(delivery.observe(&input).unwrap().1, expected);
    }
    let output = circuit("output");
    for (event, used, action, count, bytes) in [
        (0, 128, 0, 0, [0, 0, 0, 0]),
        (2, 127, 2, 1, [128, 0, 0, 0]),
        (2, 128, 6, 0, [128, 0, 0, 0]),
        (4, 126, 2, 2, [194, 128, 0, 0]),
        (4, 127, 6, 0, [194, 128, 0, 0]),
    ] {
        for pos in [0, 65536, u64::MAX - 1, u64::MAX] {
            let row = output.observe(&[event, used, 2, 2, 0, 128, 194, 128, 0, 0, pos]).unwrap().1;
            let end = if count == 0 { pos } else { pos.saturating_add(1) };
            assert_eq!(&row[..4], &[action, end, 0, count]);
            if count != 0 { assert_eq!(&row[4..], &bytes); }
        }
    }
}

#[test]
fn scanner_batch_handoff_never_loses_the_first_delimiter() {
    let rules = front::parse(include_str!("../bootstrap/scanner.omega")).unwrap();
    assert_eq!(native::render(&rules, true), include_str!("../src/generated_scanner.rs"));
    for n in 0..=8 {
        let mut b = [b','; 8];
        b[..n].fill(b'a');
        let [mode, end, start, event, batch, depth] = column::scanner_block(20, 3, 0, 1, b, 4);
        assert_eq!((mode, end, start, event, batch, depth), (1, 3+n as u64, 0, 1, u64::from(n==8), 4));
        assert_eq!(column::scanner_block(19,3,0,1,b,4)[4], u64::from(n==8));
        assert_eq!(column::scanner_block(18,3,0,1,b,4)[4], 0);
        if n < 8 {
            let flush = column::scanner_step(20, [mode, 44, 0, 0, 0, 1, end, start, 0], 4);
            assert_eq!(flush, [0, end, 0, 2, 0, 4]);
            assert_eq!(column::scanner_step(20, [0, 44, 0, 0, 0, 1, end, 0, 1], 4),
                       [0, end+1, end, 2, 0, 4]);
        }
    }
}

#[test]
fn scanner_window_finishes_only_after_delivering_pending_words() {
    let fs = front::parse(include_str!("../bootstrap/tokens.omega")).unwrap();
    let cert = finite::encode(fs.iter().find(|f| f.name == "window").unwrap()).unwrap();
    omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
    for (mode,used,event) in [(0,4096,7),(1,4095,2),(2,4096,7)] {
        let fields = [mode,0,0,0,0,1,65535,65530,used,65535];
        assert_eq!(cert.observe(&fields).unwrap().1,[0,65535,65530,event]);
        let step = column::scanner_step(65535,fields[..9].try_into().unwrap(),64);
        assert_eq!(step,[0,65535,65530,event,0,64]);
    }
    for (scalar, width, event) in [(0x3000, 3, 1), (0x3001, 3, 4), (0x1fffff, 4, 4)] {
        let a = if width == 3 { 0xe3 } else { 0xf7 };
        let fields = [0, a, 0x80, 0x80, scalar, width, 0, 0, 4096, width];
        assert_eq!(cert.observe(&fields).unwrap().1[3], event);
        assert_eq!(column::scanner_step(width as usize, fields[..9].try_into().unwrap(), 0)[3], event);
    }
    for trailing in 0..=9 {
        let row=column::scanner_step(1+trailing,[0,97,0,0,0,1,0,0,4095],0);
        assert_eq!(row,[1,1,0,1,u64::from(trailing>=8),0]);
    }
    let full="x ".repeat(4096);
    assert_eq!(front::lex(&(full.clone()+"//end")).unwrap().len(),4096);
    assert_eq!(front::lex(&(full+"x")).err().unwrap(),"CAPACITY: token 4096 at byte 8192");
}

#[test]
fn scanner_zero_block_flush_and_open_quote_share_one_cursor() {
    let source = r#"abc"水\uD83D\uDE00"""x"#;
    let size = source.len();
    let bytes = source.as_bytes()[3..11].try_into().unwrap();
    assert_eq!(column::scanner_step(size,[1,99,34,230,0,1,2,0,0],5),[1,3,0,1,1,5]);
    assert_eq!(column::scanner_block(size, 3, 0, 1, bytes, 5), [1,3,0,1,0,5]);
    assert_eq!(column::scanner_step(size, [1,34,230,176,0,1,3,0,0], 5),
               [0,3,0,2,0,5]);
    assert_eq!(column::scanner_step(size, [0,34,230,176,0,1,3,0,1], 5),
               [0,3,3,3,2,5]);
    let words = front::lex(source).unwrap();
    assert_eq!(words.iter().map(|t| t.raw).collect::<Vec<_>>(),
               ["abc",r#""水\uD83D\uDE00""#,r#""""#,"x"]);
    assert_eq!(words[1].decoded.as_deref(), Some("水😀".as_bytes()));
    assert_eq!(words[2].decoded.as_deref(), Some(&[][..]));
    assert_eq!(front::quoted(source, 3).unwrap(), (size-3, "水😀".as_bytes().to_vec()));
    assert_eq!(front::lex(&format!("{source}#")).err().unwrap(),
               format!("PARSE_ERROR: invalid symbol Some('#') at byte {size}"));
    assert_eq!(front::lex(&format!("{source}\"\\uD800")).err().unwrap(),
               format!("PARSE_ERROR: invalid text at byte {size}"));
    let nested = format!("{}abc({source}", "(".repeat(64));
    assert_eq!(front::lex(&nested).err().unwrap(), "CAPACITY: nesting 64 at byte 67");
}

#[test]
fn standalone_quoted_stops_at_close_without_source_or_token_limits() {
    let prefix = ",".repeat(65536);
    let source = format!("{prefix}\"水\"\"\\uD800");
    assert_eq!(front::quoted(&source, prefix.len()).unwrap(), (65541, "水".as_bytes().to_vec()));
    assert_eq!(front::lex(&source).err().unwrap(), "CAPACITY: source byte 65535");
    for start in [65538, 65541, source.len(), usize::MAX] {
        assert_eq!(front::quoted(&source, start).unwrap_err(),
                   format!("PARSE_ERROR: invalid text at byte {start}"));
    }
    let full = r#""""#.repeat(4096);
    assert_eq!(front::lex(&full).unwrap().len(), 4096);
    assert_eq!(front::lex(&format!("{full}\"\\uD800")).err().unwrap(),
               "CAPACITY: token 4096 at byte 8192");
}

#[test]
fn quoted_limit_and_errors_point_to_the_opening_quote() {
    let prefix = "\u{3000}  ";
    for part in ["\u{1f600}", r"\ud83d\ude00"] {
        let exact = format!("{prefix}\"{}\"+", part.repeat(32));
        let (end, bytes) = front::quoted(&exact, prefix.len()).unwrap();
        assert_eq!(end, exact.len() - 1);
        assert_eq!(bytes.len(), 128);
        let over = format!("{prefix}\"x{}\"", part.repeat(32));
        assert_eq!(front::parse(&over).unwrap_err(), "CAPACITY: text exceeds 128 bytes at byte 5");
    }
    for tail in ["x", "", "\"", "\"\\", "\"\\u", "\"\\uD801", "\"\\uD801\\u1234\"", "\"\\uDC00\""] {
        assert_eq!(front::quoted(&format!("{prefix}{tail}"), prefix.len()).unwrap_err(),
                   "PARSE_ERROR: invalid text at byte 5");
    }
    assert_eq!(front::parse(&format!("{prefix}\"\\u0000\"")).unwrap_err(),
               "PARSE_ERROR: embedded zero at byte 5");
}

#[test]
fn quoted_bytes_preserve_escape_and_capacity_rules() {
    let cases = [
        (r#""\"\\\/\b\f\n\r\t""#, "\"\\/\x08\x0c\n\r\t"),
        (r#""\ud83D\uDE00\u0041""#, "\u{1f600}A"),
        (
            r#""\u0001\u007f\u0080\u07ff\u0800\ud7ff\ue000\uffff""#,
            "\u{1}\u{7f}\u{80}\u{7ff}\u{800}\u{d7ff}\u{e000}\u{ffff}",
        ),
        (r#""\ud800\udc00\uDBFF\uDFFF""#, "\u{10000}\u{10ffff}"),
        (r#""\u0022\u005c\u007d""#, "\"\\}"),
    ];
    for (literal, decoded) in cases {
        let f = front::parse(&byte_rule(literal)).unwrap().remove(0);
        for (i, b) in decoded.bytes().chain([0]).enumerate() {
            assert_eq!(
                native::interpret(&f, &[i as u64]).unwrap().1,
                [u64::from(b)]
            );
        }
    }
    let at_limit = format!("\"{}\"", r"\ud800\udc00".repeat(32));
    let valid = front::parse(&byte_rule(&at_limit)).unwrap().remove(0);
    assert_eq!(native::interpret(&valid, &[127]).unwrap().1, [128]);
    let over = format!("\"{}x\"", r"\ud800\udc00".repeat(32));
    assert!(
        front::parse(&byte_rule(&over))
            .unwrap_err()
            .contains("CAPACITY")
    );
    for bad in [
        r#""\uD800""#,
        r#""\uDC00""#,
        r#""\uD800\uD800""#,
        r#""\uD800x""#,
        r#""\uD800\u0041""#,
        r#""\uD800\\uDC00""#,
        r#""\udfff\ud800""#,
        r#""\u0000""#,
        r#""\u00gg""#,
        r#""\u00""#,
        r#""\x41""#,
        "\"\n\"",
        "\"\0\"",
    ] {
        assert!(front::parse(&byte_rule(bad)).is_err(), "{bad:?}");
    }
}

#[test]
fn utf8_windows_and_scalar_bytes_match_rust() {
    use column::{scalar_bytes, source_scalar};
    for code in 0..=0x10ffff {
        let c = u64::from(code);
        let Some(ch) = char::from_u32(code) else {
            assert_eq!(scalar_bytes(c), None);
            continue;
        };
        let mut bytes = [0; 4];
        let width = ch.encode_utf8(&mut bytes).len();
        assert_eq!(scalar_bytes(c), Some((bytes, width)));
        assert_eq!(source_scalar(bytes), (code, width as u64));
        bytes[width..].fill(b'x');
        assert_eq!(source_scalar(bytes), (code, width as u64));
    }
    for c in [0x110000, 0x200000, 1 << 32, u64::MAX] {
        assert_eq!(scalar_bytes(c), None);
    }
}

#[test]
fn every_nonzero_unicode_scalar_round_trips() {
    use std::fmt::Write;
    let mut encoded = String::with_capacity(16);
    let mut count = 0;
    for ch in (1..=0x10ffff).filter_map(char::from_u32) {
        encoded.clear();
        encoded.push_str("x\"");
        for u in ch.encode_utf16(&mut [0; 2]) {
            write!(encoded, "\\u{u:04x}").unwrap();
        }
        encoded.push_str("\",");
        let (end, bytes) = front::quoted(&encoded, 1).unwrap();
        assert_eq!(end, encoded.len() - 1);
        assert_eq!(bytes, ch.encode_utf8(&mut [0; 4]).as_bytes(), "{ch:?}");
        count += 1;
    }
    assert_eq!(count, 1_112_063);
    for u in 0xd800..=0xdfff {
        assert!(front::quoted(&format!("\"\\u{u:04x}\""), 0).is_err());
    }
    let pair = r#""\ud800\udc00""#;
    for i in 0..pair.len() {
        assert!(front::quoted(&pair[..i], 0).is_err());
    }
}

#[test]
fn quote_step_keeps_writes_progress_and_delivery_together() {
    use column::quote_step;
    for phase in [2, 3] {
        let step = |state, high, prefix, c, used| {
            quote_step(state, high, prefix, c, used, phase, 71, 72)
        };
        let close = if phase == 2 { 1 } else { 7 };
        assert_eq!(step(0, 0, 0, b'"', 128).0, [close, 72, 8, 0, 0, 0]);
        assert_eq!(step(8, 0, 0, b'"', 128).0, [2, 72, 0, 0, 0, 0]);
        assert_eq!(step(1, 0, 0, b'u', 128).0, [2, 72, 2, 0, 0, 0]);
        assert_eq!(step(5, 0, 0xd83, b'D', 128).0, [2, 72, 6, 0xd83d, 0, 0]);
        for (state, c, expected) in [(0, 0x80, 0x80), (1, b'n', b'\n'), (1, b'"', b'"')] {
            let (plan, bytes) = step(state, 0, 0, c, 127);
            assert_eq!(plan, [2, 72, 0, 0, 0, 1]);
            assert_eq!(bytes[0], expected);
            assert_eq!(step(state, 0, 0, c, 128).0, [6, 71, 0, 0, 0, 0]);
        }
        for (high, prefix, last, ch) in [
            (0, 4, b'1', 'A'), (0, 8, b'0', '\u{80}'),
            (0, 0x6c3, b'4', '\u{6c34}'), (0xd83d, 0xde0, b'0', '\u{1f600}'),
        ] {
            let mut expected = [0; 4];
            let n = ch.encode_utf8(&mut expected).len();
            assert_eq!(step(5, high, prefix, last, 128 - n),
                ([2, 72, 0, 0, 0, n as u64], expected));
            assert_eq!(step(5, high, prefix, last, 129 - n).0, [6, 71, 0, 0, 0, 0]);
        }
        assert_eq!(step(5, 0, 0, b'0', 128).0, [5, 71, 0, 0, 0, 0]);
        assert_eq!(step(5, 0, 0xdc0, b'0', 128).0[0], 0);
        for pos in [72, 73, usize::MAX] {
            for state in 0..=8 {
                let ([action, end, _, _, _, count], _) = quote_step(state, 0, 0, 0, 128, phase, pos, 72);
                assert_eq!((action, end, count), (0, pos as u64, 0));
            }
        }
    }
}

#[test]
fn generated_string_steps_match_the_byte_grammar() {
    use column::generated_text::{omega_escape, omega_hex, omega_text_step};
    let fs = front::parse(include_str!("../bootstrap/text.omega")).unwrap();
    assert_eq!(
        native::render(&fs, true),
        include_str!("../src/generated_text.rs")
    );
    let step = fs.iter().find(|f| f.name == "text_step").unwrap();
    let b = finite::encode(step).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for c in 0..=u8::MAX {
        let byte = u64::from(c);
        let hex = u64::from((c as char).to_digit(16).unwrap_or(16));
        let escape = match c {
            b'"' | b'/' | b'\\' => byte,
            b'b' => 8,
            b'f' => 12,
            b'n' => 10,
            b'r' => 13,
            b't' => 9,
            b'u' => 256,
            _ => 0,
        };
        assert_eq!(omega_hex([byte]), (true, [hex]));
        assert_eq!(omega_escape([byte]), (true, [escape]));
        for mode in 0..=7 {
            let (next, event, value) = match mode {
                0 => match c {
                    0..=31 => (0, 0, byte),
                    b'"' => (0, 1, byte),
                    b'\\' => (1, 3, byte),
                    _ => (0, 2, byte),
                },
                1 => match escape {
                    0 => (0, 0, 0),
                    256 => (2, 3, 256),
                    _ => (0, 2, escape),
                },
                2..=5 => (
                    if mode == 5 { 0 } else { mode + 1 },
                    if hex == 16 {
                        0
                    } else if mode == 5 {
                        5
                    } else {
                        4
                    },
                    hex,
                ),
                6 => (7, if c == b'\\' { 3 } else { 0 }, hex),
                _ => (2, if c == b'u' { 3 } else { 0 }, hex),
            };
            let want = [next, event, value];
            assert_eq!(omega_text_step([mode, byte]), (true, want));
            assert_eq!(b.observe(&[mode, byte]).unwrap().1, want);
        }
    }
}

const FOLD: &str = "fn digits(x:Reg[3])->U64
    witness(x=[1,2,3]) requires forall i in 0..3 => x[i]<=9
    ensures result==fold(i in 0..3, n:U64=0 => n+n+x[i])
    {return fold(i in 0..3, n:U64=0 => n+n+x[i]);}";

#[test]
fn expression_suffix_checks_the_child_before_the_delimiter() {
    let parse = |body: &str| front::parse(&format!(
        "fn take(a:U64,b:U64)->U64 witness(a=1,b=2) requires a<=255 && b<=255
             ensures result==a {{return a;}}
         fn f(x:U64)->U64 witness(x=1) requires x<=3 ensures result==x {{return {body};}}"
    )).unwrap_err();
    for (body, expected) in [
        ("byte([x],x)", "TYPE_ERROR: byte index must be scalar"),
        ("byte(x x)", r#"PARSE_ERROR: expected ,, got "x""#),
        ("byte(x,x)", "PARSE_ERROR: byte needs a text literal"),
        ("byte(x,)", "PARSE_ERROR: byte needs a text literal"),
        (r#"take(byte(x,"a" x),1)"#, r#"PARSE_ERROR: expected ), got "x""#),
        ("take(x 1)", r#"PARSE_ERROR: expected ,, got "1""#),
        ("take(x,1 x)", r#"PARSE_ERROR: expected ), got "x""#),
    ] {
        assert_eq!(parse(body), expected, "{body}");
    }
    for (body, n) in [("take([x] 1)", 1), ("take(x,[1] x)", 2)] {
        assert!(parse(body).starts_with(&format!("TYPE_ERROR: argument {n} of take at token ")), "{body}");
    }
}

#[test]
fn child_calls_resume_in_the_right_frame_across_fold_updates() {
    let src = r#"
        fn take(a:U64,b:U64)->U64 witness(a=1,b=2) requires a<=255 && b<=255
            ensures result==a {return a;}
        fn trace(x:U64)->U64 witness(x=1) requires x<=3
            ensures result==fold(i in 0..4,n:U64=byte(x,"abcd")=>n+byte(take(i,0),"ABCD"))
            { return fold(i in 0..4,n:U64=byte(x,"abcd")=>n+byte(take(i,0),"ABCD")); }
        fn out(x:U64)->U64 witness(x=1) requires x<=3
            ensures result==byte(x,"abcd")
            { return take(byte(x,"abcd"),take(x,fold(i in 0..2,n:U64=x=>take(n,i)))); }
    "#;
    let fs = front::parse(src).unwrap();
    for (f, extra) in [(&fs[1], 65+66+67+68), (&fs[2], 0)] {
        proof::validate(f).unwrap();
        let cert = finite::encode(f).unwrap();
        omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
        for x in 0..4 {
            let expected = [97+x+extra];
            assert_eq!(native::interpret(f, &[x]).unwrap().1, expected);
            assert_eq!(cert.observe(&[x]).unwrap().1, expected);
        }
    }
}

#[test]
fn nested_calls_and_backend_keep_equal_shape_definitions_distinct() {
    let sample = r#"module mm3::octarcon;

fn cycle_axes(p: Reg[3,8]) -> Reg[3,8]
    witness(p=[1,2,3])
    requires forall i in 0..3 => p[i] <= 255
    ensures result[0] == p[1] && result[1] == p[2] && result[2] == p[0]
{
    return [p[1], p[2], p[0]];
}
fn back(p: Reg[3,8]) -> Reg[3,8]
    witness(p=[1,2,3])
    requires forall i in 0..3 => p[i] <= 255
    ensures result[0] == p[2] && result[1] == p[0] && result[2] == p[1]
{
    return [p[2], p[0], p[1]];
}
module example::end;
fn twice(p:Reg[3,8])->Reg[3,8] witness(p=[1,2,3])
    requires forall i in 0..3 => p[i]<=255
    ensures result[0]==p[0] && result[1]==p[1] && result[2]==p[2]
{
    return mm3::octarcon::back(mm3::octarcon::cycle_axes(p));
}"#;
    let fs = front::parse(sample).unwrap();
    assert_eq!(fs.len(), 3);
    for (i, out) in [[2, 3, 1], [3, 1, 2], [1, 2, 3]].into_iter().enumerate() {
        let expected = (true, out.to_vec());
        proof::validate(&fs[i]).unwrap();
        assert_eq!(native::interpret(&fs[i], &[1, 2, 3]).unwrap(), expected);
        let circuit = finite::encode(&fs[i]).unwrap();
        assert_eq!(circuit.observe(&[1, 2, 3]).unwrap(), expected);
    }
    let wrong = front::parse(&sample.replace("::back(", "::cycle_axes(")).unwrap();
    assert_eq!(native::interpret(&wrong[2], &[1, 2, 3]).unwrap(), (true, vec![3, 1, 2]));
    assert!(proof::validate(&wrong[2]).is_err());
}

#[test]
fn call_sources_require_matching_word_counts_and_valid_results() {
    let fs = front::parse(r#"fn pair(a:Nat[65],b:U64)->Reg[2] witness(a=[3,0],b=5)
    requires b<=9 ensures result==[a[0],b] {return [a[0],b];}
fn flip(p:Reg[2])->Reg[2] witness(p=[3,5])
    requires p[1]<=9 ensures result==[p[1],p[0]] {return [p[1],p[0]];}
fn probe(x:U64)->Reg[2] witness(x=5) requires x<=9
    ensures result==[3,x] {return flip(flip(pair(3,x)));}"#).unwrap();
    let mut body = fs.into_iter().next().unwrap();
    let output = body.output;
    assert!(body.aligned(3));
    assert!(!body.aligned(2));
    assert!(!body.aligned(4));
    body.output.slots = 1;
    assert!(!body.aligned(3));
    body.output = output;
    for bits in [0, 4097] {
        body.output.bits = bits;
        assert!(!body.aligned(3));
    }
}

#[test]
fn nested_calls_preserve_the_returned_register_width_and_lane_order() {
    let source = "fn swap(x:Reg[2,8])->Reg[2,8] witness(x=[3,7])
        requires x[0]<=9 && x[1]<=9
        ensures result==[x[1],x[0]] { return [x[1],x[0]]; }
        fn once(x:Reg[2,8])->Reg[2,8] witness(x=[3,7])
        requires x[0]<=9 && x[1]<=9
        ensures result==[x[1],x[0]] { return swap(x); }
        fn twice(x:Reg[2,8])->Reg[2,8] witness(x=[3,7])
        requires x[0]<=9 && x[1]<=9
        ensures result==x { return once(swap(x)); }";
    let fs = front::parse(source).unwrap();
    for (i,expected) in [(1,[7,3]), (2,[3,7])] {
        let f = &fs[i];
        proof::validate(f).unwrap();
        let expected = (true,expected.to_vec());
        assert_eq!(native::interpret(f,&[3,7]).unwrap(), expected);
        assert_eq!(finite::encode(f).unwrap().observe(&[3,7]).unwrap(), expected);
    }
    // The two returned words alone cannot distinguish these types.
    for ty in ["Reg[2]", "Nat[128]"] {
        let wrong = source.replace("fn once(x:Reg[2,8])->Reg[2,8]",
            &format!("fn once(x:Reg[2,8])->{ty}"));
        assert_eq!(front::parse(&wrong).unwrap_err(),"TYPE_ERROR: return shape");
    }
}

#[test]
fn nested_call_results_reach_the_parent_and_unused_calls_keep_their_checks() {
    let pair = r#"fn pair(a:Nat[65],b:U64)->Reg[2] witness(a=[3,0],b=5)
    requires b<=9 ensures result==[a[0],b] {return [a[0],b];}
fn flip(p:Reg[2])->Reg[2] witness(p=[3,5])
    requires p[1]<=9 ensures result==[p[1],p[0]] {return [p[1],p[0]];}
fn probe(x:U64)->Reg[2] witness(x=5) requires x<=9
    ensures result==[3,x] {return flip(flip(pair(3,x)));}"#;
    for (src, odd) in [(pair.to_owned(), false),
        (pair.replace("flip(flip(pair(3,x)))", "flip(pair(3,x))").replace("[3,x]", "[x,3]"), true)]
    {
        let probe = front::parse(&src).unwrap().pop().unwrap();
        proof::validate(&probe).unwrap();
        let cert = finite::encode(&probe).unwrap();
        omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
        for x in 0..=9 {
            let expected = (true, if odd { vec![x,3] } else { vec![3,x] });
            assert_eq!(native::interpret(&probe, &[x]).unwrap(), expected);
            assert_eq!(cert.observe(&[x]).unwrap(), expected);
        }
    }
    let wrong = pair.replace("flip(flip(pair(3,x)))", "flip(pair(3,x))");
    let probe = front::parse(&wrong).unwrap().pop().unwrap();
    assert!(proof::validate(&probe).unwrap_err().contains("postcondition"));

    let nested = r#"fn pick(p:Reg[2],i:U64)->U64 witness(p=[3,5],i=1) requires i<=1
    ensures result==p[i] {return p[i];}
fn wrapper(j:U64)->U64 witness(j=0) requires j<=1
    ensures result==j {let ignored=pick([3,5],j); return j;}
fn outer(k:U64)->U64 witness(k=0) requires k<=1
    ensures result==k {return wrapper(k);}"#;
    let outer = front::parse(nested).unwrap().pop().unwrap();
    proof::validate(&outer).unwrap();
    let invalid = front::parse(&nested.replace("k<=1","k<=2")).unwrap().pop().unwrap();
    assert!(proof::validate(&invalid).unwrap_err().contains("call precondition"));
}

#[test]
fn nested_calls_bind_wide_literals_before_later_arguments() {
    let src = "fn pair(a:Nat[128],b:U64)->Reg[3] witness(a=[1,2],b=3)
        requires b<=255 ensures result==[a[0],a[1],b] {return [a[0],a[1],b];}
        fn take(p:Reg[3],n:U64)->U64 witness(p=[1,2,3],n=1)
        requires n<=2 ensures result==p[n] {return p[n];}
        fn probe(x:U64)->Reg[3] witness(x=9) requires x<=255
        ensures result==[7,0,x] {return pair(7,take(pair(0,x),2));}";
    let f = front::parse(src).unwrap().pop().unwrap();
    assert_eq!(f.nodes.len(), 2);
    proof::validate(&f).unwrap();
    let cert = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
    for x in 0..=255 {
        let expected = (true, vec![7,0,x]);
        assert_eq!(native::interpret(&f, &[x]).unwrap(), expected);
        assert_eq!(cert.observe(&[x]).unwrap(), expected);
    }
    for (from, to, message) in [
        ("pair(7,take", "pair(x,take", "argument 1 of pair"),
        ("take(pair(0,x),2)", "take([1],2,3)", "argument 1 of take"),
    ] {
        assert!(front::parse(&src.replace(from,to)).unwrap_err().contains(message));
    }
    let wrong = front::parse(&src.replace("pair(0,x),2", "pair(0,x),1")).unwrap().pop().unwrap();
    assert!(proof::validate(&wrong).unwrap_err().contains("postcondition"));
    assert_eq!(native::interpret(&wrong, &[9]).unwrap().1, [7,0,0]);
}

#[test]
fn nested_calls_resume_at_the_second_formal_after_a_vector_result() {
    let src = "fn pick(i:U64,values:Reg[2])->U64 witness(i=0,values=[3,5])
        requires i<=1 ensures result==values[1] {return values[1];}
        fn wrap(i:U64,values:Reg[2])->Reg[2] witness(i=0,values=[3,5])
        requires i<=1 ensures result==[values[1],values[0]]
        {return [values[1],values[0]];}
        fn apply(i:U64,values:Reg[2])->Reg[2] witness(i=0,values=[3,5])
        requires i<=1 ensures result==[values[1],values[0]]
        {return [pick(i,values),pick(i,wrap(i,values))];}";
    let f = front::parse(src).unwrap().pop().unwrap();
    proof::validate(&f).unwrap();
    let cert = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
    for i in [0,1] {
        for (a,b) in [(3,5),(u64::MAX,0),(0,u64::MAX),(9,9)] {
            let expected = (true, vec![b,a]);
            assert_eq!(native::interpret(&f,&[i,a,b]).unwrap(), expected);
            assert_eq!(cert.observe(&[i,a,b]).unwrap(), expected);
        }
    }
    for (bad, position) in [
        ("wrap(values,i)", "argument 1 of wrap"),
        ("wrap(i,i,unknown)", "argument 2 of wrap"),
        ("pick(i,values)", "argument 2 of pick"),
    ] {
        let error = front::parse(&src.replace("wrap(i,values)",bad)).unwrap_err();
        assert!(error.contains(position), "{error}");
    }
}

#[test]
fn constant_branches_preserve_unselected_checks_and_typed_fold_words() {
    let src = "fn lift(x:Nat[128])->Nat[128] witness(x=[1,2]) requires x[1]<=255
        ensures result==x {return x;}
        fn trace(x:U64)->Nat[128] witness(x=2) requires x<=3
        ensures result==7 {return fold(i in 0..4,n:Nat[128]=7=>lift(n));}";
    let f = front::parse(src).unwrap().pop().unwrap();
    proof::validate(&f).unwrap();
    assert_eq!(native::interpret(&f,&[2]).unwrap().1, [7,0]);
    for (from, to, error) in [
        ("128]=7", "128]=x", "fold initial state"),
        ("=>lift(n)", "=>x", "fold state at iteration 0"),
        ("=>lift(n)", "=>[1,2]", "fold state at iteration 0"),
    ] {
        assert!(front::parse(&src.replace(from,to)).unwrap_err().contains(error));
    }
    for (expr, error) in [
        ("select(0<=0,x,x+1)", "OBL_HORIZON_U64 node 0"),
        ("select(1<=0,small(x),x)", "call precondition"),
    ] {
        let code = format!("fn small(a:U64)->U64 witness(a=0) requires a<=3 ensures result==a {{return a;}}
            fn test(x:U64)->U64 witness(x=0) requires x<=18446744073709551615
            ensures result==x {{return {expr};}}");
        let f = front::parse(&code).unwrap().pop().unwrap();
        let actual = proof::validate(&f).unwrap_err();
        assert!(actual.contains(error), "{expr} {actual} {:?} {:?}", f.nodes, f.post);
        assert!(native::interpret(&f,&[u64::MAX]).is_err());
    }
}

#[test]
fn call_and_fold_progress_survive_inner_calls_and_the_last_lane() {
    let src = "fn take(a:U64,b:U64)->U64 witness(a=1,b=2)
        requires a<=255 && b<=255 ensures result==a {return a;}
        fn both(x:U64)->Reg[3] witness(x=1) requires x<=3
        ensures result==[
            take(fold(i in 0..4,n:U64=x=>n+take(i,0)),3),
            take(fold(i in 0..64,n:U64=take(x,0)=>take(i,n)),x),
            take(fold(i in 0..3,n:U64=x=>take(n+1,i)),fold(j in 0..2,m:U64=x=>take(m+j,j)))
        ]
        {return [
            take(fold(i in 0..4,n:U64=x=>n+take(i,0)),3),
            take(fold(i in 0..64,n:U64=take(x,0)=>take(i,n)),x),
            take(fold(i in 0..3,n:U64=x=>take(n+1,i)),fold(j in 0..2,m:U64=x=>take(m+j,j)))
        ];}";
    let f = front::parse(src).unwrap().pop().unwrap();
    proof::validate(&f).unwrap();
    let cert = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
    for x in 0..=3 {
        let expected = (true, vec![x + 6, 63, x + 3]);
        assert_eq!(native::interpret(&f, &[x]).unwrap(), expected);
        assert_eq!(cert.observe(&[x]).unwrap(), expected);
    }
}

#[test]
fn closed_groups_and_registers_resume_before_the_next_operation() {
    let src = "fn diff(p:Reg[2])->U64 witness(p=[1,2])
        requires p[0]<=255 && p[1]<=255 ensures result==p[0] {return p[0];}
        fn test(x:U64)->U64 witness(x=2) requires x<=3
        ensures result==x+1+2 {return ((diff(([(x+1),(x)]))))+2;}";
    let f = front::parse(src).unwrap().pop().unwrap();
    proof::validate(&f).unwrap();
    let cert = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
    for x in 0..=3 {
        let expected = (true, vec![x + 3]);
        assert_eq!(native::interpret(&f, &[x]).unwrap(), expected);
        assert_eq!(cert.observe(&[x]).unwrap(), expected);
    }
}

#[test]
fn operand_suspension_keeps_first_errors_and_the_scanner_depth_limit() {
    let program = |expr: &str| format!(
        "fn take(a:U64,b:U64)->U64 witness(a=1,b=2) requires a<=3 && b<=3
         ensures result==a {{return a;}}
         fn test(x:U64)->U64 witness(x=1) requires x<=3 ensures result==x {{return {expr};}}"
    );
    for (expr, first) in [
        ("take([x],unknown)", "TYPE_ERROR: argument 1 of take at token "),
        ("take(take(x,x))", "PARSE_ERROR: expected ,, got"),
        ("take(x,take(3,[x],x))", "TYPE_ERROR: argument 2 of take at token "),
        ("take(fold(i in 0..1,n:U64=x=>take(n,i)) x)", "PARSE_ERROR: expected ,, got"),
        ("take(fold(i in 0..1,n:U64=x=>take(n,i)),i)", "TYPE_ERROR: unbound i"),
        ("byte([x],unknown)", "TYPE_ERROR: byte index must be scalar"),
        ("take(fold(i in 0..1,n:U64=x=>n),n)", "TYPE_ERROR: unbound n"),
        ("fold(i in 0..2,n:U64=n=>n)", "TYPE_ERROR: unbound n"),
        ("fold(i in 0..2,n:U64=x=>[i])", "TYPE_ERROR: fold state at iteration 0"),
        ("fold(i in 0..2,n:U64=[x] x)", "TYPE_ERROR: fold initial state"),
        ("fold(i in 0..2,n:U64=x x)", "PARSE_ERROR: expected =>, got"),
        ("fold(i in 0..2,n:U64=x=>[n] x)", "TYPE_ERROR: fold state at iteration 0"),
        ("fold(i in 0..2,n:U64=x=>n x)", "PARSE_ERROR: expected ), got"),
    ] {
        let error = front::parse(&program(expr)).unwrap_err();
        assert!(error.starts_with(first), "{expr}: {error}");
    }
    let nested = |n| program(&format!("{}x{}", "take(".repeat(n), ",x)".repeat(n)));
    let fs = front::parse(&nested(front::DEPTH)).unwrap();
    assert_eq!(native::interpret(&fs[1], &[2]).unwrap().1, [2]);
    assert!(front::parse(&nested(front::DEPTH+1)).unwrap_err().starts_with("CAPACITY: nesting"));
}

#[test]
fn fold_is_left_to_right_and_certified() {
    let f = front::parse(FOLD).unwrap().remove(0);
    proof::emit("", std::slice::from_ref(&f)).unwrap();
    let cert = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
    for x in [[1, 2, 3], [3, 2, 1], [9, 0, 4]] {
        let expected = 4 * x[0] + 2 * x[1] + x[2];
        assert_eq!(native::interpret(&f, &x).unwrap().1, [expected]);
        assert_eq!(cert.observe(&x).unwrap().1, [expected]);
    }
}

#[test]
fn fold_header_preserves_seed_position_and_the_first_bad_binding() {
    let src = "type Word = U64;
        fn f(x:U64)->U64 requires x<=9 ensures result==x+1
        {return fold(ii in 0..2,i:Word=x=>i+ii);}";
    let f = front::parse(src).unwrap().remove(0);
    for x in 0..=9 {
        assert_eq!(native::interpret(&f, &[x]).unwrap().1, [x+1]);
    }
    for (from, to, error) in [
        ("i:Word", "ii:Missing", "fold binding shadows"),
        ("i:Word", "x:Missing", "fold binding shadows"),
        ("i:Word", "result:Missing", "invalid identifier result"),
        ("i:Word", "i Missing", "expected :, got"),
        ("i:Word", "i<Word", r#"expected :, got "<""#),
        ("i:Word", "i:Missing", "unknown type"),
        ("Word=x", "Word x", "expected =, got"),
        ("Word=x", "Word=i", "unbound i"),
    ] {
        let err = front::parse(&src.replace(from, to)).unwrap_err();
        assert!(err.contains(error), "{err}");
    }
}

#[test]
fn range_header_steps_come_from_the_generated_table() {
    let expected = [
        (3, 0), (1, 31), (1, 25), (1, 32), (4, 0),
        (2, 8), (5, 0), (2, 18), (6, 0), (2, 19),
    ];
    for (pc, &(action, mark)) in expected.iter().enumerate() {
        assert_eq!(column::range_header_step(2, pc), [action, mark]);
    }
    for pc in 0..6 {
        let row = column::range_header_step(1, pc);
        let (action, mark) = if pc == 5 { (1, 28) } else { expected[pc] };
        assert_eq!(row, [action, mark]);
    }
    assert_eq!(column::range_header_step(1, 6), [0, 0]);
    assert_eq!(column::range_header_step(2, 10), [0, 0]);
    for (pc, (action, _)) in expected.into_iter().enumerate() {
        for ok in [false, true] {
            for known in [false, true] {
                for same in [false, true] {
                    for value in [0, 1, 64, 65, u64::MAX] {
                        let event = match (ok, action) {
                            (false, _) => 7,
                            (true, 3) if known => 8,
                            (true, 5) if known || same => 9,
                            (true, 4) if !(1..=64).contains(&value) => 10,
                            _ => action,
                        };
                        let next = if event <= 6 { pc + 1 } else { pc };
                        assert_eq!(column::range_header_reply(action, pc, ok, known, same, value),
                            [event, next as u64, if event == 4 { value } else { 0 }]);
                    }
                }
            }
        }
    }
}

#[test]
fn fold_checks_local_state_and_all_expansion_limits() {
    let count = "fn count(x:U64)->U64 witness(x=0) requires x<=64
        ensures result==fold(i in 0..64,n:U64=x => n+1)
        {return fold(i in 0..64,n:U64=x => n+1);}";
    for k in [1, 64] {
        let f = front::parse(&count.replace("..64", &format!("..{k}")))
            .unwrap()
            .remove(0);
        assert_eq!(f.nodes.len(), k);
        proof::validate(&f).unwrap();
        assert_eq!(native::interpret(&f, &[1]).unwrap().1, [1 + k as u64]);
    }
    let too_many = count.replace("n+1", &format!("n{}", "+1".repeat(65)));
    assert!(
        front::parse(&too_many)
            .unwrap_err()
            .contains("CAPACITY: SSA")
    );
    let swap = "type Pair = Reg[2];
        fn rotate(x:Pair)->Pair witness(x=[1,2]) requires x[0]<=255
        ensures result==[x[1],x[0]] { return fold(i in 0..3, p:Pair=x => [p[1],p[0]]); }";
    let f = front::parse(swap).unwrap().remove(0);
    assert_eq!(native::interpret(&f, &[1, 2]).unwrap().1, [2, 1]);
    for (from, to) in [
        ("fold(i in 0..3", "fold(i in 0..0"),
        ("fold(i in 0..3", "fold(i in 0..65"),
        ("fold(i in 0..3", "fold(i in 0..4"),
        ("fold(i in", "fold(x in"),
        ("n:U64", "i:U64"),
        ("n:U64", "x:U64"),
        ("n:U64=0", "n:Nat[8]=256"),
        ("n:U64=0", "n:U64=x"),
        ("n:U64=0", "n:U64=n"),
        ("n:U64=0", "n:U64=fold(j in 0..1,t:U64=0=>t)"),
        ("n+n+x[i]", "fold(j in 0..1,t:U64=0=>t)"),
        ("n+n+x[i]", "x"),
        ("n+n+x[i]", "[x[i]]"),
    ] {
        let src = FOLD.replace(from, to);
        assert!(front::parse(&src).is_err(), "{src}");
    }
    let leak = FOLD
        .replace("{return fold", "{let a=fold")
        .replace(";}", ";return n;}");
    assert!(front::parse(&leak).unwrap_err().contains("unbound n"));
    let wrong = FOLD.replacen("n+n+x[i]", "n+x[i]", 1);
    assert!(
        front::parse(&wrong)
            .unwrap_err()
            .contains("unmatched expression")
    );
}

#[test]
fn fold_rejects_overwritten_overflow_in_every_position() {
    let src = "fn bad(x:Reg[3,8])->U64 witness(x=[0,0,0])
        requires forall j in 0..3 => x[j]<=255 ensures result==0
        {let dead=fold(i in 0..3,n:Nat[8]=0=>x[i]+1);return 0;}";
    let f = front::parse(src).unwrap().remove(0);
    assert!(proof::validate(&f).unwrap_err().contains("bit width"));
    assert!(finite::encode(&f).is_err());
    assert_eq!(native::interpret(&f, &[254; 3]).unwrap().1, [0]);
    for i in 0..3 {
        let mut values = [0; 3];
        values[i] = 255;
        assert!(
            native::interpret(&f, &values)
                .unwrap_err()
                .contains("bit width")
        );
    }
}

#[test]
fn ascii_blocks_stop_at_the_first_delimiter_in_all_modes() {
    for (mode, fill) in [(0, b' '), (1, b'A'), (2, b',')] {
        for index in 0..8 {
            for byte in 0..=u8::MAX {
                let mut input = [u64::from(fill); 9];
                input[0] = mode;
                input[index + 1] = u64::from(byte);
                let continues = match mode {
                    0 => matches!(byte, 9..=13 | 32),
                    1 => byte.is_ascii_alphanumeric() || byte == b'_',
                    _ => byte.is_ascii() && byte != b'\n',
                };
                let n = if continues { 8 } else { index as u64 };
                assert_eq!(
                    column::omega_ascii_run(input),
                    (true, [n]),
                    "mode {mode}, byte {byte}, position {index}"
                );
            }
        }
    }
}

#[test]
fn lexer_preserves_names_and_utf8_across_blocks() {
    for n in 0..=24 {
        let name = format!("a{}", "_2".repeat(n));
        let spaces = " ".repeat(n);
        let comment = format!("//{}π{}", "!".repeat(n), spaces);
        let src = format!(
            "{comment}\nfn{spaces}\u{2003}{name}(x:U64)->U64 witness(x=2) requires x<=9 ensures result==x {{return x;}}{comment}"
        );
        let fs = front::parse(&src).unwrap();
        assert_eq!(fs[0].name, name);
        let bad = format!("fn {name}π{x}", x = "x".repeat(8));
        assert!(
            front::parse(&bad)
                .unwrap_err()
                .ends_with(&format!("at byte {}", 3 + name.len()))
        );
    }
}

#[test]
fn generated_widths_preserve_literals_and_reject_conflicts() {
    for bits in 1..=4096u16 {
        assert_eq!(read_builtin_type(&format!("Nat[{bits}]")).unwrap().bits, bits);
        assert_eq!(column::common_width(bits, 0, 64), bits);
        assert_eq!(column::common_width(0, bits, 64), bits);
        assert_eq!(column::common_width(bits, bits, 64), bits);
        assert_eq!(column::common_width(0, 0, bits), bits);
        let other = if bits == 1 { 4096 } else { bits - 1 };
        assert_eq!(column::common_width(bits, other, 64), 0);
        assert_eq!(column::common_width(other, bits, 64), 0);
    }
    for bits in [0, 4097, u64::MAX] {
        assert_eq!(read_builtin_type(&format!("Nat[{bits}]")), Err(column::TypeError::Extent));
    }
    assert!(!column::same_shape(
        true,
        usize::MAX,
        true,
        usize::MAX,
        false
    ));
    let literal =
        "fn add(x:Nat[8])->Nat[8] witness(x=0) requires x<=0 ensures result==x+255 {return x+255;}";
    let f = front::parse(literal).unwrap().remove(0);
    assert_eq!(native::interpret(&f, &[0]).unwrap().1, [255]);
    assert!(
        front::parse(&literal.replace("255", "256"))
            .unwrap_err()
            .contains("literal exceeds")
    );
}

#[test]
fn two_machine_words_do_not_make_a_register_an_integer() {
    let wide = "fn wide(x:Nat[128])->Nat[128] witness(x=[1,0]) requires x[0]<=1 ensures result==x {return x;}";
    for (a, b) in [
        ("Nat[128]", "Reg[2,64]"),
        ("Reg[2,64]", "Nat[128]"),
        ("Nat[65]", "Nat[128]"),
    ] {
        let good = wide.replace("Nat[128]", a);
        let call = format!(
            "{good} fn pair(x:{a})->{a} witness(x=[1,0]) requires x[0]<=1 ensures result==x {{return wide(x);}}"
        );
        front::parse(&call).unwrap();
        let bad = call.replace(&format!("pair(x:{a}"), &format!("pair(x:{b}"));
        assert!(front::parse(&bad).is_err(), "{bad}");
        let step = format!(
            "fn f(x:{a},y:{b})->{a} requires x[0]<=1 ensures result==x {{return fold(i in 0..2,n:{a}=x=>y);}}"
        );
        assert!(front::parse(&step).unwrap_err().contains("fold state"));
    }
}

const CAPTURE: &str = "fn cap(i:U64,x:Reg[2])->U64
    witness(i=9,x=[9,9]) requires forall i in 0..2 => x[i]<=i
    ensures result==i { return i; }";

#[test]
fn fold_and_quantifier_share_extent_without_sharing_the_delimiter() {
    let src = "fn total(v:Reg[2])->U64 witness(v=[3,4])
        requires forall i in 0..002 => v[i]<=100
        ensures result==v[0]+v[1] {return fold(i in 0..2,s:U64=0=>s+v[i]);}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(native::interpret(&f, &[3,4]).unwrap().1, [7]);
    for (part, bad, expected) in [
        ("002 =>", "0 =>", "range must be nonempty and finite"),
        ("2,s", "65,s", "range must be nonempty and finite"),
        ("0..2,s", "1..2,s", "expected 0, got"),
        ("002 =>", "002 ,", "expected =>, got"),
        ("2,s", "2=>s", "expected ,, got"),
        ("002 =>", "18446744073709551616 =>", "expected U64 literal"),
        ("002 =>", "65 ,", "range must be nonempty and finite"),
        ("002 =>", "18446744073709551616 ,", "expected U64 literal"),
        ("i in 0..002 =>", "v in 0..65 ,", "range index v shadows"),
        ("2,s:U64=0", "2,i:Missing 0", "fold binding shadows"),
    ] {
        let error = front::parse(&src.replace(part, bad)).unwrap_err();
        assert!(error.contains(expected), "{bad}: {error}");
    }
    let width = "@instantiate(B=[2,3]) fn<const B:usize> count(x:U64)->U64
        witness(x=1) requires x<=1 ensures result==x {return fold(i in 0..B,s:U64=x=>s);}";
    assert!(front::parse(width).unwrap_err().contains("B must specify a lane width"));
    let instances = front::parse(&width.replace("x:U64", "x:Nat[B]").replace("s:U64", "s:Nat[B]").replace("->U64", "->Nat[B]")).unwrap();
    assert_eq!(instances.len(), 2);
    for f in instances {
        assert_eq!(native::interpret(&f, &[1]).unwrap().1, [1]);
    }
}

#[test]
fn range_binding_is_fresh_and_means_the_same_in_and_out_of_brackets() {
    for bad in [
        CAPTURE.to_owned(),
        "fn f(i:U64,x:Reg[2])->Reg[2] requires i<=1 ensures forall i in 0..2 => result[i]==x[i] {return x;}".into(),
        FIRE.replace("exists i in","exists s in"),
        FIRE.replace("if s >= den","if forall den in 0..8 => s[den]>=den[den]"),
        FIRE.replace("forall i in","forall den in"),
    ] {
        assert!(front::parse(&bad).unwrap_err().contains("shadow"),"{bad}");
    }
    let fixed = CAPTURE
        .replace("forall i", "forall j")
        .replace("x[i]<=i", "x[j]<=j");
    let invalid = front::parse(&fixed).unwrap().remove(0);
    assert!(
        proof::emit("", &[invalid])
            .unwrap_err()
            .contains("witness violates requires")
    );
    let good = fixed.replace("[9,9]", "[0,1]");
    let f = front::parse(&good).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let cert = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
    assert_eq!(native::interpret(&f, &[9, 0, 1]).unwrap().1, [9]);
    assert_eq!(cert.observe(&[9, 0, 1]).unwrap().1, [9]);
    for args in [[9, 1, 1], [9, 0, 2], [9, 9, 9]] {
        assert!(native::interpret(&f, &args).is_err());
    }
    assert!(
        front::parse(&good.replace("return i", "return j"))
            .unwrap_err()
            .contains("unbound j")
    );
}

#[test]
fn symbol_search_preserves_declaration_order_and_full_keys() {
    let mut table = column::symbols();
    let names = ["z", "axis1", "axis", "axis\0", "", "axis0", "a"];
    for (i, name) in names.iter().enumerate() {
        assert_eq!(table.get(name), None);
        assert_eq!(table.bind(name.as_bytes().to_vec(), i * 3), Some(i));
        assert_eq!(table.bind(name.as_bytes().to_vec(), usize::MAX), None);
    }
    for (i, name) in names.iter().enumerate() {
        assert_eq!(table.slot(name), Some(i + 1));
        assert_eq!(table.get(name), Some(&(i * 3)));
    }
    for missing in ["axis\0x", "axis00", "ax", "zz"] {
        assert_eq!(table.get(missing), None);
    }
}

#[test]
fn symbol_table_at_capacity_keeps_every_original_binding() {
    let mut table = column::symbols();
    let key = |i| format!("shared_{i:04}");
    for i in (0..4096).rev() {
        assert_eq!(table.bind(key(i).into_bytes(), i), Some(4095 - i));
    }
    assert_eq!(table.bind(key(4096).into_bytes(), 9), None);
    assert_eq!(table.bind(key(2048).into_bytes(), 9), None);
    assert_eq!(table.get(&key(4096)), None);
    for i in 0..4096 {
        assert_eq!(table.slot(&key(i)), Some(4096 - i));
        assert_eq!(table.get(&key(i)), Some(&i));
    }
}

#[test]
fn symbol_slots_respect_scope_and_capacity() {
    for end in [0usize, 1, 2, 4095, 4096, 4097, usize::MAX] {
        for start in [0, 1, end.saturating_sub(1), end, 4096, 4097, usize::MAX] {
            for slot in [0, 1, start, start.saturating_add(1), end, end.saturating_add(1), usize::MAX] {
                let read = if slot > start && slot <= end && end <= 4096 {
                    Some(slot - 1)
                } else {
                    None
                };
                assert_eq!(column::symbol_slot(slot, start, end, false), read);
                let insert = (slot == 0 && start <= 4096 && end < 4096).then_some(end);
                assert_eq!(column::symbol_slot(slot, start, end, true), insert);
            }
        }
    }
}

#[test]
fn qualified_calls_resolve_exact_prior_exports_and_retain_bounds() {
    let src = "module mm3::octarcon;
        fn turn(p:Reg[3,8])->Reg[3,8] witness(p=[1,2,3])
        requires forall i in 0..3 => p[i]<=255
        ensures result[0]==p[1] && result[1]==p[2] && result[2]==p[0]
        {return [p[1],p[2],p[0]];}
        module mm3::inverse;
        fn back(p:Reg[3,8])->Reg[3,8] witness(p=[3,2,1])
        requires forall i in 0..3 => p[i]<=255
        ensures result[0]==p[2] && result[1]==p[0] && result[2]==p[1]
        {return mm3 :: octarcon :: turn(mm3::octarcon::turn(p));}";
    let fs = front::parse(src).unwrap();
    let f = &fs[1];
    assert_eq!((f.nodes.len(),f.checks.len()),(0,3));
    proof::validate(f).unwrap();
    let circuit = finite::encode(f).unwrap();
    omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
    for input in [[0,0,0],[1,2,3],[0,255,127]] {
        let [x,y,z] = input;
        let expected = (true,vec![z,x,y]);
        assert_eq!(native::interpret(f,&input).unwrap(),expected);
        assert_eq!(circuit.observe(&input).unwrap(),expected);
    }
    for bad in ["turn","mm3::turn","octarcon::turn","mm3::octarconx::turn",
        "mm3::inverse::turn","mm3::inverse::back","mm3::::turn","mm3::octarcon::"] {
        let err = front::parse(&src.replace("mm3::octarcon::turn",bad)).unwrap_err();
        assert!(err.contains("TYPE_ERROR") || err.contains("PARSE_ERROR"),"{bad}: {err}");
    }
}

#[test]
fn qualified_calls_respect_export_order_templates_and_call_contracts() {
    let lib = "module math; type Small=U64;
        fn keep(x:Small)->Small witness(x=1) requires x<=5 ensures result==x {return x;}";
    let client = "module other; fn next(x:U64)->U64 witness(x=1) requires x<=5
        ensures result==math::keep(x) {return math::keep(x);}";
    let src = format!("{lib}{client}");
    let fs = front::parse(&src).unwrap();
    proof::validate(&fs[1]).unwrap();
    let invalid=front::parse(&format!("{lib}{}",client.replace("x<=5","x<=6"))).unwrap();
    assert!(proof::validate(&invalid[1]).unwrap_err().contains("call precondition"));
    assert!(native::interpret(&invalid[1], &[6]).is_err());
    for bad in [format!("{client}{lib}"),src.replace("module math;",""),
        src.replace("x:U64","x:Small"),src.replace("math::keep(x)","math::keep"),
        src.replace("module other;","module math;").replace("math::keep","keep")] {
        assert!(front::parse(&bad).is_err(),"{bad}");
    }
    let inst="module lib; @instantiate(B=[8,16])
        fn<const B:usize> copy(x:Nat[B])->Nat[B] witness(x=1) requires x<=5
        ensures result==x {return x;}
        module client; fn use8(x:Nat[8])->Nat[8] witness(x=2) requires x<=5
        ensures result==x {return lib::copy_b8(x);}";
    assert_eq!(front::parse(inst).unwrap().len(),3);
    for bad in ["lib::copy", "lib::copy_b16", "copy_b8"] {
        assert!(front::parse(&inst.replace("lib::copy_b8",bad)).is_err());
    }
    let self_call=inst.replace("return x;", "return lib::copy_b8(x);");
    assert!(front::parse(&self_call).is_err());
}

#[test]
fn exact_names_survive_long_prefixes_but_do_not_cross_module_boundaries() {
    let prefix = "k".repeat(2048);
    let a = format!("{prefix}a");
    let b = format!("{prefix}b");
    let src=format!("module a; type A=U64;
        fn base({prefix}:A,{a}:A)->A witness({prefix}=1,{a}=2)
        requires {prefix}<=4 && {a}<=4 ensures result=={a} {{let {b}={a};return {b};}}
        fn usebase(x:A)->A witness(x=3) requires x<=4 ensures result==x {{return base(0,x);}}
        module b; type A=Reg[1]; fn after(x:A)->A witness(x=[1]) requires x<=x ensures result==x {{return x;}}");
    let fs = front::parse(&src).unwrap();
    assert_eq!(native::interpret(&fs[0], &[1, 2]).unwrap().1, [2]);
    assert_eq!(native::interpret(&fs[1], &[3]).unwrap().1, [3]);
    assert_eq!(native::interpret(&fs[2], &[1]).unwrap().1, [1]);
    for (from, to, reason) in [
        ("module b; type A=Reg[1];", "module b;", "unknown type"),
        ("fn after", "fn base", "duplicate function"),
        (
            "fn usebase",
            "module hidden; type A=U64; fn usebase",
            "no earlier function",
        ),
        ("type A=U64;", "type A=U64;type A=U64;", "duplicate type"),
        (
            "fn usebase(x:A)",
            "fn usebase(x:A,x:A)",
            "duplicate parameter",
        ),
        ("return base(0,x);", "let x=x; return x;", "reassignment"),
    ] {
        let err = front::parse(&src.replace(from, to)).unwrap_err();
        assert!(err.contains(reason), "{err}");
    }
}

#[test]
fn exchanged_sums_share_the_first_node_and_keep_carries() {
    use front::{Atom::Param, Node::Binary, Op::Add};
    let sum = "fn sum(x:U64,y:U64)->U64 witness(x=3,y=5) requires x<=100 && y<=100
        ensures result==y+x { let first=x+y; return y+x; }";
    let narrow = "fn bit(x:Nat[1])->Nat[1] witness(x=1) requires x<=1
        ensures result==0+x { return x+0; }";
    let lanes = "fn plus(x:Reg[2,8], y:Reg[2,8])->Reg[2,8] witness(x=[2,4],y=[3,5])
        requires forall i in 0..2 => x[i]<=127 && y[i]<=127
        ensures forall i in 0..2 => result[i]==y[i]+x[i] { return x+y; }";
    let wide = WIDE_SUM.replace("result==x+d", "result==d+x");
    let partial = wide
        .replace("128", "65")
        .replace("9223372036854775807", "0");
    for (source, nodes, expected) in [
        (sum, 1, vec![8]),
        (narrow, 1, vec![1]),
        (lanes, 2, vec![5, 9]),
        (wide.as_str(), 4, vec![0, 1]),
        (partial.as_str(), 4, vec![0, 1]),
    ] {
        let f = front::parse(source).unwrap().remove(0);
        assert_eq!(f.nodes.len(), nodes);
        if source == sum {
            assert_eq!(f.nodes, [Binary(Add, Param(0), Param(1))]);
        }
        proof::validate(&f).unwrap();
        let bundle = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&bundle.ocirc, &bundle.witness, &bundle.lrat).unwrap();
        assert_eq!(native::interpret(&f, &f.witness).unwrap().1, expected);
        assert_eq!(bundle.observe(&f.witness).unwrap().1, expected);
    }
}

#[test]
fn lookup_keeps_the_first_operand_order_local_to_each_function() {
    use front::{Atom::*, Node::Binary, Op::Add};
    let fs = front::parse(
        "fn first(x:U64,y:U64)->U64 witness(x=1,y=2) requires x<=9 && y<=9
         ensures result==x+y {let a=y+x; return x+y;}
         fn second(x:U64,y:U64)->U64 witness(x=1,y=2) requires x<=9 && y<=9
         ensures result==y+x {let a=x+1; return x+y;}",
    )
    .unwrap();
    assert_eq!(fs[0].nodes, [Binary(Add, Param(1), Param(0))]);
    assert_eq!(fs[0].result, [Temp(0)]);
    assert_eq!(fs[1].nodes[1], Binary(Add, Param(0), Param(1)));
    assert_eq!(fs[1].result, [Temp(1)]);
    proof::emit("", &fs).unwrap();
}

#[test]
fn reuse_keeps_operand_origins_carries_and_ordered_operations_distinct() {
    use front::{
        Atom::{Const, Param, Temp},
        Node::{Binary, Limb, Select},
        Op::{Add, Sub},
    };
    let atoms = [Const(0), Param(0), Temp(0), Const(u64::MAX), Param(usize::MAX), Temp(usize::MAX)];
    for a in atoms {
        for b in atoms {
            assert_eq!(
                Binary(Add, a, Const(1)).lookup_key() == Binary(Add, Const(1), b).lookup_key(),
                a == b
            );
            let mut keys = std::collections::BTreeSet::new();
            for op in [Add, Sub] {
                let key = Binary(op, a, b).lookup_key();
                assert!(keys.insert(key));
                assert_eq!(key == Binary(op, b, a).lookup_key(), op == Add || a == b);
                for high in [false, true] {
                    for carry in atoms {
                        let limb = |x, y| Limb { op, x, y, carry, high }.lookup_key();
                        assert!(keys.insert(limb(a, b)));
                        assert_eq!(limb(a, b) == limb(b, a), op == Add || a == b);
                    }
                }
            }
            for yes in atoms {
                for no in atoms {
                    let select = |left, right| Select { left, right, yes, no }.lookup_key();
                    assert!(keys.insert(select(a, b)));
                    assert_eq!(select(a, b) == select(b, a), a == b);
                }
            }
        }
    }
    for (actual, wrong) in [
        ("x-y", "y-x"),
        ("select(x<=y,x,y)", "select(y<=x,x,y)"),
        ("select(x<=y,x,y)", "select(x<=y,y,x)"),
    ] {
        let src = format!(
            "fn f(x:U64,y:U64)->U64 witness(x=1,y=1)
            requires y<=x && x<=10 && y<=10 ensures result=={wrong} {{return {actual};}}"
        );
        assert!(
            front::parse(&src).unwrap_err().contains("PROOF_GAP"),
            "{src}"
        );
    }
}

#[test]
fn neutral_postcondition_keeps_the_sum_distinct_from_its_operand() {
    use front::{Atom::{Param, Temp}, Node::Binary, Op::Add};
    let src = "fn f(x:U64,y:U64)->U64 witness(x=1,y=1)
            requires y<=x && x<=10 && y<=10 ensures result==y+0 {return x+y;}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(f.nodes, [Binary(Add, Param(0), Param(1))]);
    assert_eq!(f.result, [Temp(0)]);
    assert_eq!(f.post, [(Temp(0), Param(1))]);
    assert_eq!(
        proof::validate(&f).unwrap_err(),
        "PROOF_GAP: SSA expression differs from postcondition"
    );
}

#[test]
fn reuse_cannot_hide_an_overflow_in_a_discarded_sum() {
    let src = "fn f(x:Nat[8])->Nat[8] witness(x=1) requires x<=255
        ensures result==x {let a=x+1; let b=1+x; return x;}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(f.nodes.len(), 1);
    assert!(proof::validate(&f).unwrap_err().contains("bit width"));
    assert!(native::interpret(&f, &[255]).is_err());
    assert!(finite::encode(&f).is_err());
}

#[test]
fn aliases_cannot_hide_builtin_types_or_widen_results() {
    let source = "type Byte=Nat[8]; fn inc(x:Byte)->Byte witness(x=255)
        requires x<=255 ensures result==x+1 { return x+1; }";
    for name in ["U64", "Reg", "Nat"] {
        let msg = front::parse(&source.replace("Byte", name)).unwrap_err();
        assert_eq!(
            msg,
            format!("TYPE_ERROR: cannot redefine built-in type {name}")
        );
    }
    for name in ["Byte", "U64x", "u64", "NAT", "Reg2", "Na"] {
        let src = source.replace("Byte", name);
        let f = front::parse(&src).unwrap().remove(0);
        assert!(proof::validate(&f).unwrap_err().contains("bit width"));
        assert!(native::interpret(&f, &[255]).is_err());
        let safe = front::parse(&src.replace("255", "254")).unwrap().remove(0);
        proof::validate(&safe).unwrap();
        assert_eq!(native::interpret(&safe, &[254]).unwrap().1, [255]);
        let b = finite::encode(&safe).unwrap();
        omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
        assert_eq!(b.observe(&[254]).unwrap().1, [255]);
    }
}

#[test]
fn fetched_literals_and_slots_keep_distinct_origins_even_at_equal_witnesses() {
    let src = "fn origins(p:Reg[2],i:U64)->Reg[5] witness(p=[7,7],i=1)
        requires p[0]<=7 && p[1]<=7 && i<=1
        ensures result==[7,p[1],p[0],p[i],1<<3]
        { let q=p; return [7,q[1],q[0],q[i],1<<3]; }";
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    for x in 0..=7 {
        for y in 0..=7 {
            for i in 0..=1 {
                let args = [x, y, i];
                let expected = (true, vec![7, y, x, args[i as usize], 8]);
                assert_eq!(native::interpret(&f, &args).unwrap(), expected);
                assert_eq!(circuit.observe(&args).unwrap(), expected);
            }
        }
    }
}

#[test]
fn mixed_operand_scopes_feed_the_same_ssa_operands() {
    let header = "module base;
        fn pick(a:U64,b:U64)->U64 witness(a=1,b=2) requires a<=255 && b<=255
        ensures result==a {return a;}
        module use;
        fn both(v:Reg[2],i:U64)->U64 witness(v=[3,5],i=1)
        requires i<=1 && v[0]<=255 && v[1]<=255";
    let expr = r#"base::pick(v[i],byte(i,"ab"))+fold(k in 0..2,s:U64=0 => s+v[k])+i"#;
    let source = |body: &str| format!("{header} ensures result=={expr} {{return {body};}}");
    let f = front::parse(&source(expr)).unwrap().remove(1);
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    for args in [[3, 5, 0], [3, 5, 1], [0, 255, 1], [255, 0, 1]] {
        let [x, y, i] = args;
        let expected = (true, vec![args[i as usize] + x + y + i]);
        assert_eq!(native::interpret(&f, &args).unwrap(), expected);
        assert_eq!(b.observe(&args).unwrap(), expected);
    }
    for (body, error) in [
        ("fold(k in 0..2,s:U64=0 => s+v[k])+k", "TYPE_ERROR: unbound k"),
        ("fold(k in 0..2,s:U64=k => s+v[k])", "TYPE_ERROR: unbound k"),
        ("fold(k in 0..2,s:U64=0 => s+v[k[0]])", "PARSE_ERROR: expected ], got \"[\""),
        ("base::pick[v[i]]", "PARSE_ERROR: expected (, got \"[\""),
    ] {
        assert_eq!(front::parse(&source(body)).unwrap_err(), error);
    }
}

#[test]
fn fold_accumulator_as_an_index_tracks_only_the_previous_round() {
    let key = "count".repeat(80);
    let table = format!("{key}Table");
    let expr = format!("fold(i in 0..3,{key}:U64=x=>{table}[{key}])");
    let src = format!(
        "fn walk({table}:Reg[2],x:U64)->U64 witness({table}=[1,0],x=0)
         requires {table}[0]<=1 && {table}[1]<=1 && x<=1
         ensures result=={expr} {{return {expr};}}"
    );
    let f = front::parse(&src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    for a in 0..=1 {
        for b in 0..=1 {
            for x in 0..=1 {
                let tab = [a,b];
                let mut expected = x;
                for _ in 0..3 { expected = tab[expected as usize]; }
                let result = (true,vec![expected]);
                assert_eq!(native::interpret(&f,&[a,b,x]).unwrap(),result);
                assert_eq!(circuit.observe(&[a,b,x]).unwrap(),result);
            }
        }
    }
    for (bad, expected) in [
        (format!("={key}=>"), format!("TYPE_ERROR: unbound {key}")),
        (format!("={table}[{key}]=>"), "TYPE_ERROR: expected U64 literal".to_owned()),
    ] {
        assert_eq!(front::parse(&src.replace("=x=>",&bad)).unwrap_err(),expected);
    }
}

#[test]
fn fold_binding_rejects_stale_rounds_and_wrong_widths() {
    use column::ir::generated_terminal::omega_fold_round;
    let resume = |[i,started,phase,prior,room,width,bits,words]: [u64;8]| {
        let (active,[event,mark,next,action,dest,source,state]) = omega_fold_round([
            64,i,1,started,phase,prior,room,width,bits,words,
        ]);
        assert_eq!((event,mark), (3, if i == 0 { 20 } else { 5 }));
        assert_eq!(state, 11);
        (active,[action,next,dest,source])
    };
    // A new fold need not inherit the previous span's cursor.
    assert_eq!(resume([0, 64, 1, 0, 1, 4, 4, 3]), (true, [1, 1, 1, 0]));
    assert_eq!(resume([63, 63, 2, 62, 1, 64, 64, 1]), (true, [2, 64, 0, 1]));
    assert_eq!(omega_fold_round([64,64,1,64,2,63,1,64,64,1]).1, [2,5,65,0,0,0,0]);
    assert_eq!(omega_fold_round([64,0,0,0,1,0,1,8,0,0]).1, [0,20,0,0,0,0,0]);
    assert_eq!(omega_fold_round([64,64,0,64,2,63,1,64,0,0]).1, [1,5,63,0,0,0,0]);
    for args in [
        [1, 1, 2, 1, 1, 4, 4, 3], // repeated accumulator
        [2, 2, 2, 0, 1, 4, 4, 3], // missing accumulator
        [2, 1, 2, 1, 1, 4, 4, 3], // cursor behind
        [0, 0, 2, 0, 1, 4, 4, 3], // update before seed
        [1, 1, 1, 0, 1, 4, 4, 3], // seed after an update
        [0, 0, 0, 0, 1, 4, 4, 3], // closed scope
        [0, 0, 1, 0, 0, 4, 4, 3], // no free slot
        [0, 0, 1, 0, 1, 4, 8, 3],
        [1, 1, 2, 0, 1, 4, 4, 0],
    ] {
        assert_eq!(resume(args).1[0], 0, "{args:?}");
    }
}

#[test]
fn full_fold_rewinds_inside_a_call_then_starts_a_fresh_span() {
    let sum = "m::inner::same(fold(i in 0..64,s:U64=x=>m::inner::same(s+1)))+fold(i in 0..2,s:U64=x=>s+1)";
    let src = format!("module m::inner;
        fn same(x:U64)->U64 witness(x=1) requires x<=255 ensures result==x {{return x;}}
        module other;
        fn run(x:U64)->U64 witness(x=1) requires x<=3 ensures result=={sum} {{return {sum};}}");
    let f = front::parse(&src).unwrap().remove(1);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    for x in 0..=3 {
        let expected = (true, vec![2*x+66]);
        assert_eq!(native::interpret(&f,&[x]).unwrap(), expected);
        assert_eq!(circuit.observe(&[x]).unwrap(), expected);
    }
    for extent in [0,65] {
        assert_eq!(front::parse(&src.replace("0..64", &format!("0..{extent}"))).unwrap_err(),
            "TYPE_ERROR: range must be nonempty and finite");
    }
}

#[test]
fn completed_folds_release_their_names_before_resuming_a_call() {
    let sum = "fold(i in 0..3,n:U64=x=>n+n+1)+fold(i in 0..2,n:U64=x=>n+1)";
    let source = |second: &str| format!(
        "fn take(a:U64,b:U64)->U64 witness(a=1,b=2) requires a<=255 && b<=255
         ensures result==a {{return a;}}
         fn f(x:U64)->U64 witness(x=1) requires x<=3 ensures result==1+({sum})
         {{return 1+take({sum},{second});}}"
    );
    let f = front::parse(&source(r#"byte(x,"abcd")"#)).unwrap().remove(1);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    for x in 0..=3 {
        let expected = (true, vec![9 * x + 10]);
        assert_eq!(native::interpret(&f, &[x]).unwrap(), expected);
        assert_eq!(circuit.observe(&[x]).unwrap(), expected);
    }
    for name in ["i", "n"] {
        assert_eq!(front::parse(&source(name)).unwrap_err(), format!("TYPE_ERROR: unbound {name}"));
    }
}

#[test]
fn primary_lookahead_requests_only_the_field_that_can_change_the_result() {
    let vocabulary = front::parse(include_str!("../bootstrap/vocabulary.omega")).unwrap();
    let rule = vocabulary.iter().find(|f| f.name == "lookahead").unwrap();
    let circuit = finite::encode(rule).unwrap();
    for (stage, head, kind, width, next, path, pair, want) in [
        (0, 12, 1, false, 0, false, false, 0),
        (0, 12, 1, true, 0, false, false, 1),
        (1, 1, 0, false, 0, false, false, 0),
        (1, 9, 0, false, 0, false, false, 0),
        (1, 0, 2, false, 0, false, false, 2),
        (1, 9, 0, true, 0, false, false, 2),
        (2, 2, 1, false, 1, false, false, 0),
        (2, 2, 1, false, 0, false, false, 3),
        (2, 0, 1, false, 1, false, false, 3),
        (2, 0, 2, false, 11, false, false, 0),
        (3, 14, 1, false, 15, false, false, 0),
        (3, 14, 1, false, 15, false, true, 3),
        (3, 14, 1, false, 15, true, true, 0),
        (3, 12, 1, false, 1, false, false, 4),
        (3, 12, 1, true, 1, false, false, 0),
    ] {
        assert_eq!(column::primary_request(stage,head,kind,width,next,path,pair),want);
        assert_eq!(circuit.observe(&[
            stage,head,kind,width as u64,next,path as u64,pair as u64
        ]).unwrap(), (true,vec![want as u64]));
    }
}

#[test]
fn operand_window_reads_only_the_visible_prefix() {
    use column::{Cursor, Primary::*, PrefixError};
    let ts = front::lex("x + fold(i in 0..2").unwrap();
    for n in 0..=4 {
        let visible = &ts[2..2 + n];
        let mut at = Cursor { tokens: visible, position: 2 };
        let result = at.read_primary(None, false, false, false);
        let used = match (n, result) {
            (0, Err(PrefixError::Operand)) => 0,
            (1..=3, Ok(Name("fold"))) => 1,
            (4, Ok(Fold)) => 2,
            _ => panic!("wrong prefix at {n} tokens"),
        };
        assert_eq!(at.position, 2 + used);
        assert!(std::ptr::eq(at.tokens, &visible[used..]));
    }

    let ts = front::lex("x + 2 << 63").unwrap();
    for (n, error) in [(2, PrefixError::Eof), (3, PrefixError::Shift)] {
        let visible = &ts[2..2 + n];
        let mut at = Cursor { tokens: visible, position: 2 };
        assert_eq!(at.read_primary(None, false, false, false).err(), Some(error));
        assert_eq!(at.position, 2);
        assert!(std::ptr::eq(at.tokens, visible));
    }
}

#[test]
fn operand_window_reports_the_bad_slot_before_the_next_expression() {
    let start = "fn read(x:U64,a:Reg[2])->U64 witness(x=0,a=[1,2]) requires x<=1 ensures result==x { return ";
    for (tail, message) in [
        ("byte(x \"AB\")", "PARSE_ERROR: expected ,, got \"\\\"AB\\\"\""),
        ("byte(x,7]", "PARSE_ERROR: byte needs a text literal"),
        ("byte(x,\"AB\"]+1", "PARSE_ERROR: expected ), got \"]\""),
        ("byte(x,\"AB\"", "PARSE_ERROR: expected ), got \"\""),
        ("a[1)+1", "PARSE_ERROR: expected ], got \")\""),
        ("a[", "PARSE_ERROR: unexpected end of file"),
        ("words::pair::pair[0]", "PARSE_ERROR: expected (, got \"[\""),
        ("18446744073709551616<<", "TYPE_ERROR: expected U64 literal"),
    ] {
        assert_eq!(front::parse(&format!("{start}{tail}")).unwrap_err(), message, "{tail}");
    }
}

#[test]
fn operand_window_keeps_both_indexed_texts_in_a_qualified_call() {
    // The byte differences are 1 and 2. All four input pairs have distinct sums.
    let src = r#"module words::pair;
        fn pair(p:Reg[2]) -> U64 witness(p=[1,0])
            requires p[0]<=1 && p[1]<=1
            ensures result==byte(p[0],"AB")+byte(p[1],"CE")
        { return byte(p[0],"AB")+byte(p[1],"CE"); }
        module words::pairs;
        fn project(p:Reg[2]) -> U64 witness(p=[1,0])
            requires p[0]<=1 && p[1]<=1
            ensures result==byte(p[0],"AB")+byte(p[1],"CE")
        { return words::pair::pair(p); }"#;
    let functions = front::parse(src).unwrap();
    assert_eq!(functions.len(), 2);
    for f in functions {
        proof::validate(&f).unwrap();
        let circuit = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
        for a in 0..=1 {
            for b in 0..=1 {
                let expected = (true, vec![132 + a + 2 * b]);
                assert_eq!(native::interpret(&f, &[a, b]).unwrap(), expected);
                assert_eq!(circuit.observe(&[a, b]).unwrap(), expected);
            }
        }
        assert!(circuit.observe(&[0, 2]).is_err());
    }
}

#[test]
fn primary_prefix_consumes_only_the_requested_tokens() {
    use column::{Cursor, Primary::*};
    for (expr, n) in [
        ("select +", 1), ("select(x", 2), ("m::select(x", 4),
        ("byte(x", 2), ("fold(x)", 1), ("fold(i in", 2),
        ("[x", 1), ("(x", 1), ("result.1[0]", 3), ("1<<B+", 3), ("B<<60)", 3),
    ] {
        let ts = front::lex(expr).unwrap();
        let mut at = Cursor { tokens: &ts, position: 17 };
        let result = at.read_primary(Some((b"B", 8)), true, false, false).unwrap();
        match (expr, result) {
            ("select +", Name("select")) | ("select(x", Child(3,false)) |
            ("byte(x", Child(8,false)) | ("fold(x)", Name("fold")) | ("fold(i in", Fold) |
            ("[x", Child(7,true)) | ("(x", Child(2,false)) | ("result.1[0]", Name("result")) |
            ("1<<B+", Literal(256)) | ("B<<60)", Literal(0x8000_0000_0000_0000)) => {}
            ("m::select(x", Qualified("select", path)) => assert!(std::ptr::eq(path, &ts[..1])),
            _ => panic!("unexpected prefix for {expr}"),
        }
        assert_eq!(at.position, 17 + n);
        assert!(std::ptr::eq(at.tokens, &ts[n..]));
    }
    let text = format!("{}byte(", "fold::".repeat(2047));
    let ts = front::lex(&text).unwrap();
    assert_eq!(ts.len(), 4096);
    let mut at = Cursor { tokens: &ts, position: 0 };
    let Qualified("byte", path) = at.read_primary(None, false, false, false).unwrap() else { panic!() };
    assert!(std::ptr::eq(path, &ts[..4093]));
    assert!(at.tokens.is_empty());
    assert_eq!(at.position, 4096);
}

#[test]
fn operand_prefix_precedence_and_exact_path_separator() {
    use column::{Cursor, PrefixError, Primary::*};
    for (s, context, count) in [
        ("byte +", false, 1),
        ("byte ( i", false, 2),
        ("fold (i in", false, 2),
        ("fold (i inx", false, 1),
        ("fold::byte(", false, 4),
        ("select::fold(", false, 4),
        ("byte : : f(", false, 1),
        ("select(", true, 1),
        ("fold(i in", true, 1),
        ("byte(", true, 1),
    ] {
        let ts = front::lex(s).unwrap();
        let mut at = Cursor { tokens: &ts, position: 2 };
        let bind = context.then_some((ts[0].raw.as_bytes(), 32));
        let h = at.read_primary(bind, false, false, false).unwrap();
        match (s, context, h) {
            (_, true, Literal(32)) | ("byte ( i", false, Child(8,false)) | ("fold (i in", false, Fold)
            | ("fold::byte(", false, Qualified("byte", _))
            | ("select::fold(", false, Qualified("fold", _)) => {}
            (_, false, Name(n)) if count == 1 && n == ts[0].raw => {}
            _ => panic!("wrong prefix for {s}"),
        }
        assert_eq!(at.position, 2 + count);
        assert!(std::ptr::eq(at.tokens, &ts[count..]));
    }
    let ts = front::lex("fold (i in").unwrap();
    for (lane, expected) in [(true, PrefixError::Range), (false, PrefixError::Fold)] {
        let mut at = Cursor { tokens: &ts, position: 5 };
        assert_eq!(at.read_primary(None, false, lane, true).err(), Some(expected));
        assert_eq!(at.position, 5);
        assert!(std::ptr::eq(at.tokens, ts.as_slice()));
    }
}

#[test]
fn primary_prefix_rejects_the_first_error_without_advancing() {
    use column::{Cursor, PrefixError::*};
    for (expr, expected) in [
        ("", Operand), ("+", Operand), ("result", Projection), ("result.01", Projection),
        ("m::", Eof), ("m::1(", Identifier("1")), ("result::x(", Identifier("result")),
        ("m::B(", Shadow("B")), ("m::f", Open("")), ("a::b::f[0]", Open("[")),
        ("a::b::", Eof), ("a::b::1", Identifier("1")), ("a::b::B[", Shadow("B")),
        ("a::b::f", Open("")), ("a::b::f ]", Open("]")),
        ("a::::f(", Identifier("::")), ("a::result::f(", Identifier("result")),
        ("1<<", Eof), ("1<<x", Literal), ("18446744073709551616<<", Literal),
        ("1<<64", Shift), ("B<<61", Shift), ("fold(i in", Range),
    ] {
        let ts = front::lex(expr).unwrap();
        let start = 4096 - ts.len();
        let mut at = Cursor { tokens: &ts, position: start };
        assert_eq!(at.read_primary(Some((b"B", 8)), true, true, true).err(), Some(expected), "{expr}");
        assert_eq!(at.position, start);
        assert!(std::ptr::eq(at.tokens, ts.as_slice()));
    }
}

#[test]
fn type_cursor_binds_only_the_selected_width_and_returns_the_suffix() {
    use column::{Cursor, TypeUse, TypeError};
    use front::Type;
    for (text, n, reg, slots, bits, used) in [
        ("U64", 1, false, 1, 64, false),
        ("Nat[00065]", 4, false, 2, 65, false),
        ("Nat[B]", 4, false, 1, 7, true),
        ("Reg[B]", 4, true, 7, 64, false),
        ("Reg[B,8]", 6, true, 7, 8, false),
        ("Reg[2,B]", 6, true, 2, 7, true),
        ("Reg[B,B]", 6, true, 7, 7, true),
    ] {
        let src = format!("{text}, tail");
        let ts = front::lex(&src).unwrap();
        for prior in [false, true] {
            let mut at = Cursor { tokens: &ts, position: 80 };
            assert_eq!(at.read_type(Some((b"B",7)), prior),
                Ok((TypeUse::Builtin(Type { reg, slots, bits }), prior || used)));
            assert_eq!(at.position, 80 + n);
            assert!(std::ptr::eq(at.tokens, &ts[n..]));
        }
        for end in 0..n {
            let mut at = Cursor { tokens: &ts[..end], position: 80 };
            let error = if end == 0 { TypeError::Eof } else { TypeError::Malformed };
            assert_eq!(at.read_type(Some((b"B",7)), false), Err(error));
            assert!(std::ptr::eq(at.tokens, &ts[..end]));
            assert_eq!(at.position, 80);
        }
    }
    let ts = front::lex("Bx B").unwrap();
    let mut at = Cursor { tokens: &ts, position: 4094 };
    assert_eq!(at.read_type(Some((b"B",7)), true), Ok((TypeUse::Alias("Bx"), true)));
    assert_eq!(at.read_type(Some((b"B",7)), true), Err(TypeError::Shadow));
    assert_eq!((at.position, at.tokens[0].raw), (4095,"B"));
}

#[test]
fn equal_numbers_keep_their_role_in_the_type_and_the_shift() {
    use column::{Cursor, PrefixError, Primary, TypeUse};
    let binding = Some((&b"B"[..], 2));
    for (text, uses_width) in [
        ("Reg[2,2]", false), ("Reg[B,02]", false),
        ("Reg[2,B]", true), ("Reg[B,B]", true),
    ] {
        let input = format!("{text} B << B, tail");
        let tokens = front::lex(&input).unwrap();
        let mut at = Cursor { tokens: &tokens, position: 0 };
        assert_eq!(at.read_type(binding, false),
            Ok((TypeUse::Builtin(front::Type { reg: true, slots: 2, bits: 2 }), uses_width)));
        assert!(matches!(at.read_primary(binding, false, false, false), Ok(Primary::Literal(8))));
        assert_eq!((at.position, at.tokens[0].raw), (9, ","));
    }
    for (text, expected, used) in [("2, tail", 2, 1), ("B << B, tail", 8, 3)] {
        let tokens = front::lex(text).unwrap();
        let start = 4096 - tokens.len();
        let mut at = Cursor { tokens: &tokens, position: start };
        assert!(matches!(at.read_primary(binding, false, false, false),
            Ok(Primary::Literal(value)) if value == expected));
        assert_eq!(at.position, start + used);
        assert!(std::ptr::eq(at.tokens, &tokens[used..]));
    }
    for (text, error) in [
        ("18446744073709551616 << B", PrefixError::Literal),
        ("B <<", PrefixError::Eof),
        ("B << Bx", PrefixError::Literal),
        ("B << 63", PrefixError::Shift),
        ("B << 64", PrefixError::Shift),
    ] {
        let tokens = front::lex(text).unwrap();
        let start = 4096 - tokens.len();
        let mut at = Cursor { tokens: &tokens, position: start };
        assert_eq!(at.read_primary(binding, false, false, false).err(), Some(error), "{text}");
        assert_eq!(at.position, start);
        assert!(std::ptr::eq(at.tokens, tokens.as_slice()));
    }
}

#[test]
fn default_register_width_preserves_each_full_word_through_an_alias() {
    let source = "type Regx=Reg[5]; type Words=Regx;
        fn take(x:Words)->Reg[5,64] witness(x=[1,2,3,4,5])
        requires x[0]<=1 ensures result==x {return x;}";
    for text in [source.to_owned(), source.replace("Reg[5]", "Reg[5,64]")] {
        let f = front::parse(&text).unwrap().remove(0);
        proof::validate(&f).unwrap();
        let x = [1, 256, 1 << 32, 1 << 63, u64::MAX];
        let expected = (true, x.to_vec());
        assert_eq!(native::interpret(&f, &x).unwrap(), expected);
        assert_eq!(finite::encode(&f).unwrap().observe(&x).unwrap(), expected);
    }
}

#[test]
fn type_read_rejects_the_first_error_without_eating_a_following_type() {
    use column::{Cursor, TypeError::{Extent, Literal, Malformed}};
    for (text, error) in [
        ("Nat[bad,0]", Malformed),
        ("Reg[0,bad)", Malformed),
        ("Reg[0,bad]", Literal),
        ("Reg[bad,65]", Literal),
        ("Reg[0,8]", Extent),
        ("Reg[65]", Extent),
        ("Reg[2,65]", Extent),
        ("Nat[0]", Extent),
        ("Nat[4097]", Extent),
    ] {
        let source = format!("{text}, Reg[2]");
        let tokens = front::lex(&source).unwrap();
        let mut at = Cursor { tokens: &tokens, position: 1 };
        assert_eq!(at.read_type(None, false), Err(error), "{text}");
        assert_eq!(at.position, 1);
        assert!(std::ptr::eq(at.tokens, tokens.as_slice()));
    }
}

#[test]
fn signature_fields_preserve_flattened_order_and_witness_names() {
    let text = "type Wide=Nat[128]; type Duo=Reg[2,8];
        fn read(x:Wide,y:Duo,z:U64)->Wide witness(x=[1,2],y=[3,4],z=5)
        requires z<=100 ensures result==x { return x; }";
    let f = front::parse(text).unwrap().remove(0);
    assert_eq!(f.inputs, 5);
    assert_eq!(f.params.iter().map(|t| (t.reg,t.slots,t.bits)).collect::<Vec<_>>(),
        [(false,2,128),(true,2,8),(false,1,64)]);
    assert_eq!(f.output, f.params[0]);
    assert_eq!(f.witness, [1,2,3,4,5]);
    assert_eq!(native::interpret(&f, &[9,8,7,6,5]).unwrap(), (true, vec![9,8]));
    let swapped = text.replace("x=[1,2],y=[3,4]", "y=[3,4],x=[1,2]");
    assert_eq!(front::parse(&swapped).unwrap_err(), r#"PARSE_ERROR: expected x, got "y""#);
}

#[test]
fn signature_field_errors_precede_later_delimiter_errors() {
    for (source, error) in [
        ("fn f result=U64", r#"PARSE_ERROR: expected (, got "result""#),
        ("fn f(", "PARSE_ERROR: unexpected end of file"),
        ("fn f(result=U64", "PARSE_ERROR: invalid identifier result"),
        ("fn f(x=Missing,y:U64", r#"PARSE_ERROR: expected :, got "=""#),
    ] {
        assert_eq!(front::parse(source).unwrap_err(), error, "{source}");
    }
    for (suffix, error) in [
        ("", "PARSE_ERROR: unexpected end of file"),
        ("result", "PARSE_ERROR: invalid identifier result"),
        ("x=", r#"PARSE_ERROR: expected :, got "=""#),
        ("x:Missing", "TYPE_ERROR: unknown type"),
        ("x:U64", "TYPE_ERROR: duplicate parameter"),
        ("y:U64", "PARSE_ERROR: expected another parameter or a return type"),
        ("y:U64)->(bool,Missing witness", "TYPE_ERROR: unknown type"),
        ("y:U64)->(bool,U64 witness", r#"PARSE_ERROR: expected ), got "witness""#),
    ] {
        let source = format!("fn f(x:U64,{suffix}");
        assert_eq!(front::parse(&source).unwrap_err(), error, "{source}");
    }
}

#[test]
fn signature_rows_request_each_operation_and_keep_the_original_reply() {
    for prior in 0..=3 {
        for reply in 0..=4 {
            for (phase, expected) in [
                (0, [1, 1]),
                (1, [2, 2]),
                (2, [if prior < 2 { 3 } else { 4 }, if prior < 2 { 3 } else { 2 }]),
                (3, [match reply { 0 => 6, 4 => 7, _ => 5 }, 3]),
            ] {
                assert_eq!(column::generated_validation::omega_signature_row([prior,phase,reply]),
                    (true, expected));
            }
        }
    }
}

#[test]
fn signature_windows_distinguish_a_type_from_the_following_witness() {
    let src = "type Pair=Reg[2,8]; fn f(a:Pair,b:U64)->(bool,Pair) witness(a=[3,5],b=7)";
    for (input, expected) in [
        (src.replace("Pair) witness(", "Pair witness("), "PARSE_ERROR: expected ), got \"witness\""),
        (src.replace("witness(", "witness "), "PARSE_ERROR: expected (, got \"a\""),
        (src.replace("b:U64", "a:Missing"), "TYPE_ERROR: unknown type"),
        (src.replace("b:U64)->", "a:U64 "), "TYPE_ERROR: duplicate parameter"),
        (src.replace("(bool,Pair)", "Pair").replace("witness(", "witness "), "PARSE_ERROR: expected (, got \"a\""),
    ] {
        assert_eq!(front::parse(&input).unwrap_err(), expected, "{input}");
    }
}

#[test]
fn signature_uses_whole_tokens_and_leaves_the_next_field_intact() {
    use column::Cursor;
    for (text, action, rest) in [
        (", x:U64", 1, "x"),
        (") -> boolx", 2, "boolx"),
        (") -> ( bool , U64", 3, "U64"),
        (") -> ( boolx , U64", 0, ")"),
        (") -> ( bool [ U64", 0, ")"),
        (") => ( bool , U64", 0, ")"),
        ("[ x:U64", 0, "["),
    ] {
        let ts = front::lex(text).unwrap();
        let mut at = Cursor { tokens: &ts, position: 4096 - ts.len() };
        assert_eq!(at.after_parameter(false), 4, "{text}");
        assert_eq!(at.tokens.len(), ts.len());
        assert_eq!(at.after_parameter(true), action, "{text}");
        assert_eq!(at.tokens[0].raw, rest, "{text}");
        assert_eq!(at.position + at.tokens.len(), 4096);
    }
    for (text, pair, entry, rest) in [
        (") witness ( x", 1, Ok(true), "x"),
        (") wxtness ( x", 1, Ok(false), "wxtness"),
        ("witness ( x", 0, Ok(true), "x"),
        ("witnessx ( x", 0, Ok(false), "witnessx"),
        (") witness [ x", 1, Err((1,2)), ")"),
        ("] witness ( x", 1, Err((5,0)), "]"),
    ] {
        let ts = front::lex(text).unwrap();
        let mut at = Cursor { tokens: &ts, position: 4096 - ts.len() };
        assert_eq!(at.after_result(pair, pair+1), entry, "{text}");
        assert_eq!(at.tokens[0].raw, rest, "{text}");
        assert_eq!(at.position + at.tokens.len(), 4096);
    }
}

#[test]
fn signature_cursor_checks_arity_and_reports_the_first_wrong_delimiter() {
    use column::Cursor;
    let ts = front::lex(") -> ( bool , U64 ) witness ( x = 1 )").unwrap();
    for (n, action) in [(0,0),(1,0),(2,2),(3,0),(4,0),(5,3)] {
        let mut at = Cursor { tokens: &ts[..n], position: 5 };
        assert_eq!(at.after_parameter(false), 4);
        assert_eq!(at.position, 5);
        assert_eq!(at.after_parameter(true), action);
        assert_eq!(at.position, if action == 0 { 5 } else { 5+n });
    }
    for (n, expected) in [(0, Err((5,0))), (1, Ok(false)), (2, Err((1,2))), (3, Ok(true))] {
        let mut at = Cursor { tokens: &ts[6..6+n], position: 70 };
        assert_eq!(at.after_result(1, 2), expected);
        assert_eq!(at.position, if expected.is_ok() { 70+n } else { 70 });
    }
    for (pair, text, error) in [
        (true, "witness x", "PARSE_ERROR: expected ), got \"witness\""),
        (true, ") witness x", "PARSE_ERROR: expected (, got \"x\""),
        (false, "witness x", "PARSE_ERROR: expected (, got \"x\""),
    ] {
        let ret = if pair { "(bool,U64" } else { "U64" };
        let src = format!("fn f(x:U64)->{ret} {text}");
        assert_eq!(front::parse(&src).unwrap_err(), error);
    }
}

#[test]
fn type_arguments_keep_aliases_defaults_and_bound_dimensions() {
    use front::Type;
    let src = "type Word=Nat[00064]; type Pair=Reg[2]; type Duo=Pair;
        fn first(x:Duo)->Word witness(x=[5,9]) requires x[0]<=15
        ensures result==x[0] {return x[0];}";
    let explicit = src.replace("x:Duo", "x:Reg[2,64]").replace("->Word", "->U64");
    for source in [src, &explicit] {
        let f = front::parse(source).unwrap().remove(0);
        assert_eq!(f.params, [Type { reg: true, slots: 2, bits: 64 }]);
        assert_eq!(f.output, Type { reg: false, slots: 1, bits: 64 });
        assert_eq!(native::interpret(&f, &[5, 9]).unwrap().1, [5]);
    }

    let bound = "type Word=U64; @instantiate(B=[2,4]) fn<const B:usize>
        pick(x:Reg[1,B],y:Reg[B])->Word requires x[0]<=1
        ensures result==y[0] {return y[0];}";
    let fs = front::parse(bound).unwrap();
    assert_eq!(fs.len(), 2);
    for (f, b) in fs.iter().zip([2, 4]) {
        assert_eq!(f.params, [
            Type { reg: true, slots: 1, bits: b },
            Type { reg: true, slots: b as usize, bits: 64 },
        ]);
        assert_eq!(f.inputs, 1 + b as usize);
    }
    assert_eq!(front::parse(&bound.replace("Reg[1,B]", "Reg[1,4]")).unwrap_err(),
               "TYPE_ERROR: B must specify a lane width");
}

#[test]
fn type_arguments_report_syntax_then_numbers_then_range() {
    let range = "TYPE_ERROR: expected Nat[1..4096] or Reg with 1..64 slots of 1..64 bits";
    let literal = "TYPE_ERROR: expected U64 literal";
    for (ty, error) in [
        ("Missing", "TYPE_ERROR: unknown type"),
        ("Nat[bad,0]", "PARSE_ERROR: malformed Nat type"),
        ("Reg[bad,]", "PARSE_ERROR: malformed Reg type"),
        ("Reg[unknown,0]", literal),
        ("Reg[0,18446744073709551616]", literal),
        ("Nat[18446744073709551616]", literal),
        ("Reg[18446744073709551615,64]", range),
        ("Reg[2,65]", range),
        ("Nat[4097]", range),
    ] {
        let src = format!("type A={ty}; type A=U64;");
        assert_eq!(front::parse(&src).unwrap_err(), error, "{ty}");
    }
}

#[test]
fn type_grammar_keeps_register_and_natural_arguments_distinct() {
    let src = "type Item=Nat[8]; type Pair=Reg[2,8];
        fn head(x:Pair)->Item witness(x=[255,1]) requires x[0]<=255
        ensures result==x[0] {return x[0];}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(native::interpret(&f, &[255, 1]).unwrap().1, [255]);
    for (from, to) in [
        ("Nat[8]", "Nat[8,1]"),
        ("Nat[8]", "Nat[]"),
        ("Reg[2,8]", "Reg[2 8]"),
        ("Reg[2,8]", "Reg(2,8)"),
        ("Reg[2,8]", "Reg[2,]"),
        ("Reg[2,8]", "Reg[2,8,1]"),
        ("Reg[2,8]", "Reg[2,8)"),
        ("Reg[2,8]", "Reg[2,width]"),
    ] {
        assert!(front::parse(&src.replace(from, to)).is_err(), "{to}");
    }
    let parametric = "@instantiate(B=[8,16]) fn<const B:usize> head(x:Reg[2,B])->Nat[B]
        witness(x=[1,2]) requires x[0]<=1 ensures result==x[0] {return x[0];}";
    let functions = front::parse(parametric).unwrap();
    assert_eq!(functions.len(), 2);
    assert!(native::interpret(&functions[0], &[1, 256]).is_err());
    assert_eq!(native::interpret(&functions[1], &[1, 256]).unwrap().1, [1]);
}

#[test]
fn supplied_input_must_reproduce_the_failure_before_skipping_search() {
    let source = "type Byte=Nat[8]; fn inc(x:Byte)->Byte witness(x=255)
        requires x<=255 ensures result==x+1 {return x+1;}";
    let mut f = front::parse(source).unwrap().remove(0);
    let error = scout::prepare(&mut f, |_, _, _, _| Err("unexpected search".into())).unwrap_err();
    assert!(
        error.starts_with("COUNTEREXAMPLE:")
            && error.contains("255")
            && error.contains("bit width"),
        "{error}"
    );
    f.witness[0] = 256;
    let error = scout::prepare(&mut f, |_, _, _, _| Ok(model(255))).unwrap_err();
    assert!(
        error.starts_with("COUNTEREXAMPLE:") && error.contains("255") && !error.contains("256"),
        "{error}"
    );
}

#[test]
fn result_projection_must_match_the_declared_return_shape() {
    let wrong = "TYPE_ERROR: use result for a single value or result.1 for a pair";
    let scalar = "fn id(x:U64)->U64 witness(x=2) requires x<=100 ensures result==x {return x;}";
    for name in ["result.1", "result.0", "result.2"] {
        let error = front::parse(&scalar.replace("result", name)).unwrap_err();
        assert_eq!(error, wrong);
    }
    for (from, to) in [
        ("result.1[i]", "result[i]"),
        ("result.1 == s", "result == s"),
        ("result.1 == s", "result.0 == s"),
        ("result.1[i]", "result.2[i]"),
    ] {
        let changed = FIRE.replace(from, to);
        assert_ne!(changed, FIRE);
        let error = front::parse(&changed).unwrap_err();
        assert_eq!(error, wrong);
    }
    for from in ["bool,", "(bool,", "->", ", State)", "result.0 == false ==>"] {
        let changed = FIRE.replacen(from, "", 1);
        assert_ne!(changed, FIRE);
        assert!(front::parse(&changed).is_err(), "{from}");
    }
    for post in ["result < result.1", "result.1 == missing"] {
        assert_eq!(front::parse(&scalar.replace("result==x", post)).unwrap_err(), wrong);
    }
    assert_eq!(front::parse(&scalar.replace("result", "result::f()")).unwrap_err(),
        "PARSE_ERROR: invalid identifier result");
    for valid in [scalar.replace("result==x", "x==result"), FIRE.replace("result.1 == s", "s == result.1")] {
        proof::validate(&front::parse(&valid).unwrap()[0]).unwrap();
    }
    for src in [scalar, FIRE] {
        let f = front::parse(src).unwrap().remove(0);
        let proof = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&proof.ocirc, &proof.witness, &proof.lrat).unwrap();
    }
}

#[test]
fn assembled_premises_reach_the_native_assertion_and_the_witness_in_order() {
    use front::Atom::{Const, Param};
    let fs = front::parse("fn premise(x:Nat[8],y:Nat[8])->Nat[8] witness(x=3,y=6)
        requires y>=x && y<=255 && x<=3 ensures result==x {return x;}").unwrap();
    let f = &fs[0];
    assert_eq!(f.requires, [
        (Param(0), Param(1)), (Param(1), Const(255)),
        (Param(0), Const(3)), (Param(0), Const(255)),
    ]);
    assert_eq!(native::interpret(f, &[3, 6]).unwrap(), (true, vec![3]));
    for bad in [[3, 2], [3, 256], [4, 6]] {
        assert!(native::interpret(f, &bad).is_err());
    }
    assert!(native::source(&fs).contains(
        "assert!(x[0] <= x[1] && x[1] <= 255u64 && x[0] <= 3u64 && x[0] <= 255u64);"));
    let (_, script) = proof::emit("", &fs).unwrap();
    let steps: Vec<_> = script.lines().map(str::trim)
        .filter(|s| s.starts_with("(arithmetic 'premise_")).collect();
    assert_eq!(steps, [
        "(arithmetic 'premise_witness 's 6 3 3)",
        "(arithmetic 'premise_trace1 's 255 6 249)",
        "(arithmetic 'premise_trace2 's 3 3 0)",
        "(arithmetic 'premise_sound 's 255 3 252)",
    ]);
}

#[test]
fn comparison_terms_share_the_range_lane_and_keep_the_literal_on_its_own_side() {
    use front::Atom::{Const, Param};
    let source = "fn cap(p:Reg[2],q:Reg[2])->Reg[2] witness(p=[3,1],q=[3,2])
        requires forall i in 0..2 => (p[i]<=q[i]) && ((003)>=q[i])
        ensures result==p {return p;}";
    let fs = front::parse(source).unwrap();
    let f = &fs[0];
    assert_eq!(f.requires, [
        (Param(0), Param(2)), (Param(2), Const(3)),
        (Param(1), Param(3)), (Param(3), Const(3)),
    ]);
    let circuit = finite::encode(f).unwrap();
    omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
    let valid = [3, 1, 3, 2];
    assert_eq!(native::interpret(f, &valid).unwrap(), (true, vec![3, 1]));
    assert_eq!(circuit.observe(&valid).unwrap(), (true, vec![3, 1]));
    for bad in [[3, 1, 2, 2], [3, 3, 3, 2], [3, 1, 4, 2], [3, 1, 3, 4]] {
        assert!(native::interpret(f, &bad).is_err());
        assert!(circuit.observe(&bad).is_err());
    }
    let (_, script) = proof::emit("", &fs).unwrap();
    let steps: Vec<_> = script.lines().map(str::trim)
        .filter(|s| s.starts_with("(arithmetic 'cap_")).collect();
    assert_eq!(steps, [
        "(arithmetic 'cap_witness 's 3 3 0)",
        "(arithmetic 'cap_trace1 's 3 3 0)",
        "(arithmetic 'cap_trace2 's 2 1 1)",
        "(arithmetic 'cap_sound 's 3 2 1)",
    ]);
}

#[test]
fn assembled_functions_keep_only_their_own_limits_and_obligations() {
    use front::Atom::{Const, Param};
    let src = "fn bounded(x:Nat[8])->Nat[8] witness(x=3) requires x<=6 ensures result==x {return x;}
        fn caller(y:Nat[8])->Nat[8] witness(y=4) requires y<=5 && y<=255
            ensures result==y {let z=bounded(y); return z;}
        fn down(x:Nat[8])->Nat[8] witness(x=7) requires x<=10 ensures result<2
            {while x>=2 invariant x<=10 decreases x {x=x-2;} return x;}";
    let fs = front::parse(src).unwrap();
    assert_eq!(fs.len(), 3);
    assert_eq!(fs[0].requires, [(Param(0),Const(6)), (Param(0),Const(255))]);
    assert_eq!(fs[1].requires, [(Param(0),Const(5)), (Param(0),Const(255))]);
    assert_eq!(check_reason(&fs[1], (Param(0),Const(6))), Some("call precondition"));
    assert!(fs[2].checks.is_empty());
    assert_eq!(fs[2].requires, [(Param(0),Const(10)), (Param(0),Const(255))]);
    assert_eq!(fs[2].witness, [7]);
    assert_eq!(fs[2].countdown.unwrap().step, 2);
    for f in &fs { proof::validate(f).unwrap(); }
    let bad = src.replace("y<=5 && y<=255", "y<=7 && y<=255");
    let f = front::parse(&bad).unwrap().remove(1);
    assert!(proof::validate(&f).unwrap_err().contains("call precondition"));
    assert!(native::interpret(&f, &[7]).unwrap_err().contains("call precondition"));
}

#[test]
fn definition_entry_reuses_the_wide_precondition_for_the_guard() {
    let src = "fn read(x:Nat[128],y:Nat[128])->(bool,Nat[128])
        witness(x=[0,1],y=[1,0]) requires x>=y
        ensures result.0==true ==> (x>=y && result.1==x-y)
        ensures result.0==false ==> (exists i in 0..1 => x<y) && result.1==x
        {if x>=y {return (true,x-y);} else {return (false,x);}}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(f.requires, f.guard);
    assert_eq!(f.predicate_len, 2);
    assert_eq!(native::interpret(&f,&[0,1,1,0]).unwrap(),(true,vec![u64::MAX,0]));
    assert!(native::interpret(&f,&[0,0,1,0]).is_err());
}

#[test]
fn function_reader_skips_only_empty_tables_and_stops_on_fault() {
    for (widths, nodes, requests) in [
        (0, 0, &[1, 2, 8, 9, 5, 6, 7][..]),
        (1, 0, &[1, 2, 8, 3, 9, 5, 6, 7]),
        (0, usize::MAX, &[1, 2, 8, 9, 4, 5, 6, 7]),
        (usize::MAX, 1, &[1, 2, 8, 3, 9, 4, 5, 6, 7]),
    ] {
        let mut done = 0;
        let mut width_reply = None;
        let mut node_reply = None;
        for &expected in requests {
            let (next, clause) = column::function_step(done, width_reply, node_reply);
            assert_eq!(next, expected);
            assert_eq!(clause, (expected == 2).then_some(column::ReadPlan {
                calls: false, mode: 0, detached: false, views: false,
            }));
            match expected {
                8 => width_reply = Some(widths),
                9 => node_reply = Some(nodes),
                7 => assert_eq!(done, 6),
                _ => {
                    let before = 41;
                    let after = if next == 3 || next == 4 { before } else { before + 17 };
                    assert_eq!(column::function_receipt(done,next,before,after,false), (1,expected));
                    assert_eq!(column::function_receipt(done,next,before,after,true), (0,done));
                    assert_eq!(column::function_receipt(done,next,before,before-1,false), (2,done));
                    let wrong = if after == before { before + 1 } else { before };
                    assert_eq!(column::function_receipt(done,next,before,wrong,false), (2,done));
                    done = next;
                    width_reply = None;
                    node_reply = None;
                }
            }
        }
    }
}

#[test]
fn requires_uses_the_input_scope_even_after_an_earlier_definition() {
    let prefix = "module scope::calls;
        fn keep(x:U64) -> U64 witness(x=1)
            requires x<=9 ensures result==x { return x; }
        fn read(x:U64) -> U64 witness(x=1) ";
    let pre = format!("{prefix}requires keep(x)<=9 ensures result==x {{ return x; }}");
    assert_eq!(front::parse(&pre).unwrap_err(),
        "TYPE_ERROR: no earlier function keep in scope at token 49");
    let body = format!("{prefix}requires x<=9 ensures result==x {{ return keep(x); }}");
    let read = front::parse(&body).unwrap().pop().unwrap();
    proof::validate(&read).unwrap();
    assert_eq!(native::interpret(&read, &[9]).unwrap(), (true, vec![9]));
    assert!(native::interpret(&read, &[10]).is_err());
}

#[test]
fn function_reader_keeps_the_first_error_and_the_next_header_separate() {
    let prefix = "fn ok(x:U64)->U64 witness(x=1) requires x<=2 ensures result==x {return x;}";
    let head = "fn read(x:Nat[8])->Nat[8] witness(";
    for (input, error) in [
        ("y=1) requires lost<=2 ensures result==unknown {return bad;}", "PARSE_ERROR: expected x, got \"y\""),
        ("x=1) requires lost<=2 ensures result==unknown {return bad;}", "TYPE_ERROR: unbound lost"),
        ("x=1) requires x<=2 ensures result==unknown {return bad;}", "TYPE_ERROR: unbound bad"),
        ("x=1) requires x<=2 ensures result==unknown {return x;}", "TYPE_ERROR: unbound unknown"),
    ] {
        let src = format!("{prefix} {head}{input} fn invalid(");
        assert_eq!(front::parse(&src).unwrap_err(), error, "{input}");
    }
}

#[test]
fn definition_entry_checks_the_predicate_before_the_saved_clause() {
    let head = "fn read(x:U64)->U64 witness(x=1) requires";
    for (rest, first) in [
        ("lost<=2 ensures result==x", "TYPE_ERROR: unbound lost"),
        ("lost<=2 ensures result==x {let x=x; return x;}", "TYPE_ERROR: unbound lost"),
        ("x<=2 ensures result==unknown", "PARSE_ERROR: missing body"),
        ("x<=2 ensures result==unknown {return bad;}", "TYPE_ERROR: unbound bad"),
        ("x<=2 ensures result==unknown {return x;}", "TYPE_ERROR: unbound unknown"),
    ] {
        let src = format!("{head} {rest}");
        assert_eq!(front::parse(&src).unwrap_err(), first, "{src}");
    }
}

#[test]
fn definition_entry_preserves_wide_preconditions_across_adjacent_functions() {
    use front::Atom::{Const, Param};
    let src = "fn low(x:Nat[65],i:Nat[8])->Nat[8] witness(x=[0,1],i=7)
            requires i<=255 && 1<=x && i<=255 ensures result==i {return i;}
        fn pass(y:U64)->U64 witness(y=2) requires y<=3 ensures result==y {return y;}";
    let fs = front::parse(src).unwrap();
    assert_eq!(fs.len(), 2);
    let first = &fs[0];
    assert_eq!(first.requires[0], (Param(2),Const(255)));
    assert_eq!(&first.requires[2..], &[(Param(2),Const(255)),(Param(1),Const(1))]);
    assert!(first.predicate_len > 0);
    assert_eq!(first.nodes.len(),first.predicate_len);
    assert_eq!(first.result, [Param(2)]);
    assert_eq!(fs[1].requires, [(Param(0),Const(3))]);
    assert_eq!(fs[1].predicate_len,0);
    assert_eq!(fs[1].result,[Param(0)]);
    let proof = finite::encode(first).unwrap();
    for (args, ok) in [
        ([0,0,7],false), ([1,0,7],true), ([0,1,255],true),
        ([3,2,0],false), ([1,0,256],false),
    ] {
        let native = native::interpret(first, &args);
        let circuit = proof.observe(&args);
        if ok {
            assert_eq!(native.unwrap(), (true,vec![args[2]]));
            assert_eq!(circuit.unwrap(), (true,vec![args[2]]));
        } else {
            assert!(native.is_err() && circuit.is_err());
        }
    }
}

#[test]
fn contract_replies_advance_only_accepted_clauses_and_release_checked_results() {
    use column::contract_commit as reply;
    for pair in [false, true] {
        assert_eq!(reply(1, 0, 2, 1, 1, 4, pair), [1, 1, 1, 0, 0]);
        assert_eq!(reply(1, 0, 0, 1, 1, 4, pair), [4, 0, 0, 0, 0]);
        assert_eq!(reply(1, 0, 2, 1, 0, 4, pair), [4, 0, 0, 0, 0]);
        let done = if pair { 3 } else { 1 };
        assert_eq!(reply(4, done, 1, 4, 4, 0, pair), [6, done, 0, 0, 0]);
        assert_eq!(reply(4, done, 0, 4, 5, 0, pair), [6, done, 0, 0, 0]);
        let outputs = if pair { [3, 3, 0, 2, 1] } else { [3, 1, 0, 1, 0] };
        assert_eq!(reply(4, done, 0, 4, 4, 0, pair), outputs);
    }
    assert_eq!(reply(2, 1, 0, 1, 0, 4, true), [0, 2, 1, 0, 0]);
    assert_eq!(reply(3, 2, 2, 1, 0, 1, true), [5, 2, 0, 0, 0]);
    assert_eq!(reply(3, 2, 2, 1, 0, 0, true), [2, 3, 0, 0, 0]);
}

#[test]
fn deferred_contracts_use_formals_and_leave_the_next_definition_intact() {
    let source = "fn prior(x:U64)->U64 witness(x=5) requires x<=9 ensures result==x {return x;}
        @instantiate(W=[16,8]) fn<const W:usize> take(x:Nat[W],y:Nat[W])->(bool,Nat[W])
        witness(x=4,y=9) requires x<=15 && y<=15
        ensures result.0==true ==> (x>=y && result.1==x-y)
        ensures result.0==false ==> (exists i in 0..1 => x<y) && result.1==x
        { if x>=y {let t=x-y; return (true,t);} else {return (false,x);} }
        fn last(x:U64)->U64 witness(x=5) requires x<=9 ensures result==prior(x) {return prior(x);}";
    let functions = front::parse(source).unwrap();
    assert_eq!(functions.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(),
               ["prior", "take_b16", "take_b8", "last"]);
    for f in &functions[1..3] {
        proof::validate(f).unwrap();
        assert_eq!(native::interpret(f, &[9,4]).unwrap(), (true, vec![5]));
        assert_eq!(native::interpret(f, &[4,9]).unwrap(), (false, vec![4]));
    }
    assert_eq!(native::interpret(&functions[3], &[7]).unwrap(), (true, vec![7]));
    for (from, to, error) in [
        ("result.1==x-y", "result.1==t", "TYPE_ERROR: unbound t"),
        ("x<y)", "x<y", "PARSE_ERROR: expected ), got \"&&\""),
        ("&& result.1==x\n", "&& result.1==prior(x)\n",
         "TYPE_ERROR: no earlier function prior in scope at token 133"),
    ] {
        assert_eq!(front::parse(&source.replace(from, to)).unwrap_err(), format!("{error} (take W=16)"));
    }
    let two_errors = source.replace("x-y)", "x-)").replace("x<y)", "x<y");
    assert_eq!(front::parse(&two_errors).unwrap_err(), "PARSE_ERROR: expected operand, got \")\" (take W=16)");
    assert_eq!(front::parse(&two_errors.replace("let t", "let W")).unwrap_err(),
               "TYPE_ERROR: cannot shadow width parameter W (take W=16)");
}

#[test]
fn deferred_width_use_cannot_qualify_an_otherwise_unused_parameter() {
    let source = "@instantiate(W=[64]) fn<const W:usize> first(x:U64)->U64 witness(x=4)
        requires x<=9 ensures result==0 { return 0; }";
    let fold = "fold(i in 0..2,s:Nat[W]=0=>s)";
    let post = source.replace("result==0", &format!("result=={fold}"));
    assert_eq!(front::parse(&post).unwrap_err(), "TYPE_ERROR: W must specify a lane width");
    for valid in [
        source.replace("x<=9", &format!("{fold}<=x && x<=9")),
        source.replace("return 0", &format!("let t={fold}; return 0")),
        post.replace("return 0", &format!("let t={fold}; return 0")),
    ] {
        let f = front::parse(&valid).unwrap().remove(0);
        assert_eq!(f.name, "first_b64");
        proof::validate(&f).unwrap();
        assert_eq!(native::interpret(&f, &[5]).unwrap(), (true, vec![0]));
    }
}

#[test]
fn definitions_preserve_their_own_slots_across_widths_branches_and_loops() {
    let source = r#"
        fn difference(x:U64,y:U64)->U64 witness(x=9,y=4)
            requires y<=x && x<=15 ensures result==x-y { return x-y; }
        @instantiate(W=[16,8]) fn<const W:usize> take(x:Nat[W],y:Nat[W])->(bool,Nat[W])
            witness(x=4,y=9) requires x<=15 && y<=15
            ensures result.0==true ==> (x>=y && result.1==x-y)
            ensures result.0==false ==> (exists i in 0..1 => x<y) && result.1==x
            { if x>=y {return (true,x-y);} else {return (false,x);} }
        fn clear(x:U64)->U64 witness(x=12) requires x<=64 ensures result==0 {
            while x>=1 invariant x<=64 decreases x {x=x-1;}
            return x;
        }
    "#;
    let fs = front::parse(source).unwrap();
    assert_eq!(fs.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(),
               ["difference", "take_b16", "take_b8", "clear"]);
    for (f, (bits, args, taken, answer)) in fs.iter().zip([
        (64, vec![9,4], true, 5), (16, vec![4,9], false, 4),
        (8, vec![4,9], false, 4), (64, vec![12], true, 0),
    ]) {
        assert_eq!((f.output.bits, f.inputs), (bits, args.len()));
        assert_eq!(f.witness, args);
        proof::validate(f).unwrap();
        let circuit = finite::encode(f).unwrap();
        let expected = (taken, vec![answer]);
        assert_eq!(native::interpret(f, &args).unwrap(), expected);
        assert_eq!(circuit.observe(&args).unwrap(), expected);
        if !taken {
            assert_eq!(circuit.observe(&[9,4]).unwrap(), (true, vec![5]));
        }
    }
    let mut wrong = fs.into_iter().next().unwrap();
    wrong.witness.swap(0, 1);
    assert!(native::interpret(&wrong, &wrong.witness).is_err());
    let malformed = source.replace("x=4,y=9", "y=9,x=4");
    assert_eq!(front::parse(&malformed).unwrap_err(),
               "PARSE_ERROR: expected x, got \"y\" (take W=16)");
}

#[test]
fn opening_binds_the_exact_state_type_and_stops_after_requires() {
    let cases = [
        ("x:Nat[8]", "Nat[8]", true),
        ("x:Nat[8]", "Nat[9]", false),
        ("x:Reg[1,8]", "Nat[8]", false),
        ("x:Nat[8]", "Reg[1,8]", false),
        ("x:Nat[65]", "Nat[65]", true),
        ("x:U64,y:U64", "U64", false),
        ("x:Reg[2,8]", "Reg[1,8]", false),
    ];
    for (args, ret, same) in cases {
        let s = format!("down({args})->{ret} requires x");
        let tokens = front::lex(&s).unwrap();
        let mut at = column::Cursor { tokens: &tokens, position: 4096 - tokens.len() };
        let h = at.opening(&column::symbols(), None, false).unwrap();
        assert_eq!(h.name, "down");
        assert_eq!(h.same, same, "{s}");
        assert_eq!(at.position, 4095);
        assert_eq!(at.tokens[0].raw, "x");
    }
    let body = "fn down(x:Nat[8])->Nat[9] witness(x=7) requires x<=10 ensures result<2
        {while x>=2 invariant x<=10 decreases x {x=x-2;} return x;}";
    assert_eq!(front::parse(body).unwrap_err(), "PROOF_GAP: countdown needs one scalar input and output");
    let f = front::parse(&body.replace("Nat[9]", "Nat[8]")).unwrap().remove(0);
    assert_eq!(native::interpret(&f, &[7]).unwrap(), (true, vec![1]));
}

#[test]
fn generated_header_route_controls_the_exact_cursor_effect() {
    for full in [false,true] {
        for given in [false,true] {
            let expected = if full {
                [[1,1,1],[2,3,2],[5,1,3],[6,3,3]]
            } else {
                [[3,3,1],[4,if given {3} else {2},2],[6,3,2],[6,3,3]]
            };
            for (phase, route) in expected.into_iter().enumerate() {
                assert_eq!(column::header_route(full,phase as u64,given),route);
            }
        }
    }
}

#[test]
fn signature_witness_preserves_inputs_across_every_natural_width() {
    use column::{Atom::Param, Cursor};
    for bits in 1usize..=4096 {
        let n = bits.div_ceil(64);
        let tail = (bits - 1) % 64 + 1;
        let mut xs: Vec<_> = (1..=n as u64).collect();
        xs[n - 1] = 1;
        let body = if n == 1 { "1".to_owned() } else { format!("{xs:?}") };
        let source = format!("(z:Nat[{bits}],a:Reg[1,8],m:U64)->U64 witness(z={body},a=[5],m=7) requires");
        let tokens = front::lex(&source).unwrap();
        let mut at = Cursor { tokens: &tokens, position: 4096 - tokens.len() };
        let input = at.read_inputs(&column::symbols(), None, false).unwrap();
        assert_eq!(input.sig.names, ["z","a","m"]);
        assert_eq!(input.count, n + 2);
        xs.extend([5,7]);
        assert_eq!(input.witness, xs);
        assert_eq!(input.symbols.get("z").unwrap().lanes, (0..n).map(Param).collect::<Vec<_>>());
        assert_eq!(input.symbols.get("a").unwrap().lanes, [Param(n)]);
        assert_eq!(input.symbols.get("m").unwrap().lanes, [Param(n + 1)]);
        let mut limits = Vec::new();
        if tail < 64 { limits.push((n - 1, tail as u8)); }
        limits.push((n,8));
        assert_eq!(input.implicit, limits);
        assert_eq!(at.position, 4095);
        assert_eq!(at.tokens[0].raw, "requires");
    }
}

#[test]
fn signature_witness_binds_aliases_without_consuming_the_next_clause() {
    use column::{Atom::Param, Cursor, Type};
    let mut types = column::symbols();
    types.bind(b"Z".to_vec(),Type { reg: true, slots: 3, bits: 8 }).unwrap();
    for given in ["", " witness(z=[5,4,3],a=[1,0])"] {
        let source = format!("(z:Z,a:Nat[B])->(bool,Z){given} requires z[0]<=5");
        let ts = front::lex(&source).unwrap();
        let mut at = Cursor { tokens: &ts, position: 0 };
        let input = at.read_inputs(&types, Some((b"B",65)), false).unwrap();
        assert!(input.sig.used && input.sig.pair);
        assert_eq!(input.sig.given, !given.is_empty());
        assert_eq!(input.witness, if given.is_empty() { vec![] } else { vec![5,4,3,1,0] });
        assert_eq!(input.implicit, [(0,8),(1,8),(2,8),(4,1)]);
        assert_eq!(input.symbols.get("a").unwrap().lanes, [Param(3),Param(4)]);
        assert_eq!(at.tokens[0].raw, "requires");
        assert!(std::ptr::eq(at.tokens, &ts[at.position..]));
    }
}

#[test]
fn mixed_witness_consumes_exactly_the_named_entries_or_none() {
    use column::{Atom::Param, Cursor, Type, Value};
    let ts = front::lex("x=[256,1],xr=[B],z=0,w=[3,4]) requires").unwrap();
    let types = [
        Type { reg: false, bits: 65, slots: 2 },
        Type { reg: true, bits: 7, slots: 1 },
        Type { reg: false, bits: 64, slots: 1 },
        Type { reg: false, bits: 127, slots: 2 },
    ];
    for given in [true, false] {
        let mut values = types.map(|t| Value { reg: t.reg, bits: t.bits, lanes: vec![] });
        let (mut words, mut limits) = (vec![], vec![]);
        let mut at = Cursor { tokens: &ts, position: 4096-ts.len() };
        assert_eq!(at.bind_inputs(&types, &["x","xr","z","w"], given, Some((b"B",7)),
            &mut values, &mut words, &mut limits), Ok(6));
        assert_eq!(values.map(|v| v.lanes), [
            vec![Param(0),Param(1)], vec![Param(2)], vec![Param(3)], vec![Param(4),Param(5)]
        ]);
        assert_eq!(limits, [(1,1),(2,7),(5,63)]);
        assert_eq!(words, if given { vec![256,1,7,0,3,4] } else { vec![] });
        let used = if given { ts.len()-1 } else { 0 };
        assert_eq!(at.position, 4096-ts.len()+used);
        assert!(std::ptr::eq(at.tokens, &ts[used..]));
    }
}

#[test]
fn witness_names_and_values_leave_the_cursor_at_the_first_unread_token() {
    use column::{Cursor, InputError::*, Type, Value};
    let tokens = front::lex(", wrong = 9)").unwrap();
    for (done, next) in [(0, 1), (1, 2), (2, 0)] {
        let mut at = Cursor { tokens: &tokens, position: 4096 - tokens.len() };
        assert_eq!(at.input_header(&["x", "y"], done, false), Ok((next, done)));
        assert_eq!(at.position, 4096 - tokens.len());
        assert!(std::ptr::eq(at.tokens, tokens.as_slice()));
    }
    for (text, done, want, used) in [
        ("", 0, Err(Name), 0),
        ("w = 9", 0, Err(Name), 0),
        ("xx = 9", 0, Err(Name), 0),
        ("x == 9", 0, Err(Mark(19)), 1),
        ("x =", 0, Ok(1), 2),
        ("xx = 9", 1, Err(Mark(8)), 0),
        (", xx 9", 1, Err(Name), 1),
        (", x 9", 1, Err(Mark(19)), 2),
        (", x = 9", 1, Ok(2), 3),
        (", x = 9", 2, Err(Mark(5)), 0),
        (") requires", 2, Ok(0), 1),
    ] {
        let ts = front::lex(text).unwrap();
        let mut at = Cursor { tokens: &ts, position: 4096 - ts.len() };
        let names = if done == 0 { ["x","y"] } else { ["y","x"] };
        assert_eq!(at.input_header(&names, done, true), want.map(|next| (next,done)), "{text}");
        assert_eq!(at.position, 4096 - ts.len() + used);
        assert!(std::ptr::eq(at.tokens, &ts[used..]));
    }

    // The second word is missing, malformed, supplied by a width binding
    // or followed by the wrong delimiter. Keep the first word in each case.
    let ty = Type { reg: false, bits: 65, slots: 2 };
    for (text, want, used, high) in [
        ("x=[3,", Err((0,Eof)), 5, false),
        ("x=[3,] tail", Err((0,Literal)), 6, false),
        ("x=[3,18446744073709551616] tail", Err((0,Literal)), 6, false),
        ("x=[3,B,9] tail", Err((0,Mark(10))), 6, true),
        ("x=[3,B]) requires", Ok(2), 8, true),
    ] {
        let ts = front::lex(text).unwrap();
        let mut at = Cursor { tokens: &ts, position: 29 };
        let mut values = [Value { reg: false, bits: 65, lanes: vec![] }];
        let (mut words, mut limits) = (vec![], vec![]);
        assert_eq!(at.bind_inputs(&[ty], &["x"], true, Some((b"B",1)),
            &mut values, &mut words, &mut limits), want, "{text}");
        assert_eq!(at.position, 29 + used);
        assert!(std::ptr::eq(at.tokens, &ts[used..]));
        assert_eq!(words, if high { vec![3,1] } else { vec![3] });
        assert_eq!(limits, if high { vec![(1,1)] } else { vec![] });
    }
}

#[test]
fn witness_rejects_every_truncation_and_reports_the_displaced_token() {
    use column::{Cursor, InputError, Type, Value};
    let types = [
        Type { reg: true, bits: 8, slots: 2 },
        Type { reg: false, bits: 64, slots: 1 },
    ];
    let ts = front::lex("x=[2,3],xx=9)").unwrap();
    for end in 0..ts.len() {
        let mut at = Cursor { tokens: &ts[..end], position: 17 };
        let mut values = types.map(|t| Value { reg: t.reg, bits: t.bits, lanes: vec![] });
        let err = at.bind_inputs(&types, &["x","xx"], true, None,
            &mut values, &mut vec![], &mut vec![]).unwrap_err();
        assert_eq!(at.position, 17 + end);
        assert_eq!(err.0, if end < 7 { 0 } else if end < 11 { 1 } else { 2 });
        assert_eq!(err.1, match end {
            0 | 8 => InputError::Name,
            3 | 5 | 10 => InputError::Eof,
            _ => InputError::Mark(ts[end].operand),
        });
    }
    for (text, msg) in [
        ("x=[2,3],x=9)", "PARSE_ERROR: expected xx, got \"x\""),
        ("x=[2,3],xx 9)", "PARSE_ERROR: expected =, got \"9\""),
        ("x=[2,3],xx=18446744073709551616)", "TYPE_ERROR: expected U64 literal"),
        ("x=[2,3],xx=9,xx=1)", "PARSE_ERROR: expected ), got \",\""),
    ] {
        let s = format!("fn pair(x:Reg[2,8],xx:U64)->U64 witness({text}");
        assert_eq!(front::parse(&s).unwrap_err(), msg);
    }
}

#[test]
fn signature_preserves_parameter_boundaries_with_the_same_word_count() {
    let src = "fn wide(x:Nat[128])->U64 witness(x=[2,3]) requires x[1]<=5
            ensures result==x[1] {return x[1];}
        fn split(x:Nat[64],y:Nat[64])->U64 witness(x=2,y=3) requires y<=5
            ensures result==y {return y;}
        fn lanes(x:Reg[2,8])->Nat[8] witness(x=[2,3]) requires x[1]<=5
            ensures result==x[1] {return x[1];}";
    let fs = front::parse(src).unwrap();
    assert_eq!(fs[0].params.len(), 1);
    assert_eq!(fs[1].params.len(), 2);
    assert!(fs[2].params[0].reg);
    for f in &fs {
        assert_eq!(f.inputs, 2);
        assert_eq!(f.witness, [2,3]);
        assert_eq!(native::interpret(f, &[1,4]).unwrap(), (true, vec![4]));
        assert!(native::interpret(f, &[1,6]).is_err());
    }
    assert!(native::interpret(&fs[0], &[256,4]).is_ok());
    assert!(native::interpret(&fs[2], &[256,4]).is_err());
    let omitted = src.replace("witness(x=[2,3])", "").replace("witness(x=2,y=3)", "");
    for (parsed, original) in front::parse(&omitted).unwrap().iter().zip(&fs) {
        assert!(parsed.witness.is_empty());
        assert_eq!(parsed.params, original.params);
        assert_eq!(parsed.requires, original.requires);
        assert_eq!(parsed.result, original.result);
    }
    for (from, to, expected) in [
        ("x=2,y=3", "y=3,x=2", "expected x, got \"y\""),
        ("x=2,y=3", "x=2", "expected ,, got \")\""),
        ("x=[2,3]", "x=[2]", "expected ,, got \"]\""),
        ("x=[2,3]", "x=[2,3,4]", "expected ], got \",\""),
    ] {
        let error = front::parse(&src.replacen(from, to, 1)).unwrap_err();
        assert_eq!(error, format!("PARSE_ERROR: {expected}"));
    }
}

#[test]
fn signature_reaches_the_last_word_and_rejects_a_displaced_witness() {
    use column::{Atom::*, InputStep, Type};
    let words = (0..64).map(|i| i.to_string()).collect::<Vec<_>>().join(",");
    let src = format!("fn last(x:Nat[4096],y:Nat[65])->U64 witness(x=[{words}],y=[9,1])
        requires x[63]<=63 ensures result==y[0] {{return y[0];}}");
    let f = front::parse(&src).unwrap().remove(0);
    assert_eq!(f.inputs, 66);
    assert_eq!(&f.witness[63..], &[63,9,1]);
    assert_eq!(f.requires, [(Param(63),Const(63)), (Param(65),Const(1))]);
    assert_eq!(f.result, [Param(64)]);
    let ty = Type { reg: false, bits: 65, slots: 2 };
    for pos in 0..=2 {
        assert!(matches!(column::input_step(ty, 64, pos, true, 63+pos).1, InputStep::Invalid));
    }
    assert!(matches!(column::input_step(ty, 64, 2, true, 66), (10, InputStep::End(66))));
    assert!(matches!(column::input_step(ty, 64, 1, false, 0),
        (0, InputStep::Word { index: 65, next: 2, read: false, narrow: Some(1) })));
}

#[test]
fn witness_word_publishes_only_after_the_requested_read_succeeds() {
    use column::{Atom::Param, Cursor, InputError, Type};
    let ty = Type { reg: false, bits: 65, slots: 2 };
    for (source, result, position, count) in [
        ("[9,bad]", Err(InputError::Literal), 4, 1),
        ("[9,", Err(InputError::Eof), 3, 1),
        ("[9 0]", Err(InputError::Mark(8)), 2, 1),
        ("[18446744073709551616,1]", Err(InputError::Literal), 2, 0),
        ("[9,0]", Ok(3), 5, 2),
    ] {
        let tokens = front::lex(source).unwrap();
        let mut cursor = Cursor { tokens: &tokens, position: 0 };
        let mut lanes = Vec::new();
        let mut words = vec![17];
        let mut limits = vec![(0,8)];
        assert_eq!(cursor.bind_words(ty,1,true,None,&mut lanes,&mut words,&mut limits), result);
        assert_eq!(cursor.position, position);
        assert_eq!(lanes, [Param(1),Param(2)][..count], "{source}");
        assert_eq!(words, [17,9,0][..count + 1], "{source}");
        assert_eq!(limits, [(0,8),(2,1)][..if count == 2 { 2 } else { 1 }], "{source}");
    }
    let mut cursor = Cursor { tokens: &[], position: 0 };
    let (mut lanes,mut words,mut limits) = (Vec::new(),Vec::new(),Vec::new());
    assert_eq!(cursor.bind_words(ty,1,false,None,&mut lanes,&mut words,&mut limits), Ok(3));
    assert_eq!(cursor.position, 0);
    assert_eq!(lanes, [Param(1),Param(2)]);
    assert!(words.is_empty());
    assert_eq!(limits, [(2,1)]);
}

#[test]
fn layout_mixed_inputs_keep_bounds_and_witness_positions() {
    use column::Atom::{Const, Param};
    let src = "fn mixed(x:Nat[65],r:Reg[2,8],z:Nat[128],b:Nat[1])->Nat[65]
        witness(x=[256,1],r=[255,0],z=[1,2],b=1)
        requires r[0]<=255 && b<=1
        ensures result==x {return x;}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(f.inputs, 7);
    assert_eq!(f.witness, [256, 1, 255, 0, 1, 2, 1]);
    assert_eq!(f.requires, [
        (Param(2), Const(255)), (Param(6), Const(1)),
        (Param(1), Const(1)), (Param(3), Const(255)),
    ]);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
    for input in [[0; 7], [256, 1, 255, 0, 1, 2, 1], [u64::MAX, 1, 255, 255, u64::MAX, u64::MAX, 1]] {
        let expected = (true, input[..2].to_vec());
        assert_eq!(native::interpret(&f, &input).unwrap(), expected);
        assert_eq!(circuit.observe(&input).unwrap(), expected);
    }
    for (pos, value) in [(1, 2), (2, 256), (3, 256), (6, 2)] {
        let mut input = [0; 7];
        input[pos] = value;
        assert!(native::interpret(&f, &input).is_err());
        assert!(circuit.observe(&input).is_err());
    }
    for (old, new, failure) in [
        ("256,1", "256,2", "2 > 1"),
        ("255,0", "256,0", "256 > 255"),
        ("255,0", "0,256", "256 > 255"),
        ("b=1", "b=2", "2 > 1"),
    ] {
        let bad = front::parse(&src.replace(old, new)).unwrap();
        assert_eq!(proof::emit("", &bad).unwrap_err(),
            format!("INVALID_INPUT: mixed witness violates requires ({failure})"));
        assert_eq!(native::interpret(&bad[0], &bad[0].witness).unwrap_err(),
            format!("INVALID_INPUT: requires ({failure})"));
    }
}

fn read_builtin_type(source: &str) -> std::result::Result<column::Type, column::TypeError> {
    use column::{Cursor, TypeUse};
    let tokens = front::lex(source).unwrap();
    let mut cursor = Cursor { tokens: &tokens, position: 0 };
    match cursor.read_type(None, false)? {
        (TypeUse::Builtin(ty), false) => {
            assert_eq!(cursor.position, tokens.len());
            Ok(ty)
        }
        _ => panic!("expected a builtin type in {source}"),
    }
}

#[test]
fn layout_word_widths_cover_full_and_partial_storage() {
    use column::Atom::{Const, Param};
    use column::Type;
    let literal_type = Type { reg: false, slots: 1, bits: 0 };
    let mut rows = Vec::new();
    for bits in 1..=4096u64 {
        let words = bits.div_ceil(64) as usize;
        let ty = Type { reg: false, slots: words, bits: bits as u16 };
        assert_eq!(read_builtin_type(&format!("Nat[{bits}]")), Ok(ty));
        assert_eq!(column::expression_type(literal_type, literal_type, bits as u16),
            ty);
        for pos in 0..words {
            let used = (bits as usize - pos * 64).min(64) as u16;
            assert_eq!(column::live_width(false, bits as u16, words, pos), used);
            rows.clear();
            let width = [(pos, used as u8)];
            column::append_limits(&mut rows, &width);
            assert_eq!(rows.len(), (used < 64) as usize);
            if used < 64 {
                assert_eq!(rows[0], (Param(pos), Const((1u64 << used) - 1)));
            }
            column::append_limits(&mut rows, &width);
            assert_eq!(rows.len(), (used < 64) as usize);
        }
    }
    for bits in 1..=64 {
        for slots in 1..=64 {
            let ty = Type { reg: true, slots: slots as usize, bits: bits as u16 };
            assert_eq!(read_builtin_type(&format!("Reg[{slots},{bits}]")), Ok(ty));
            for pos in 0..slots as usize {
                assert_eq!(column::live_width(true, bits as u16, slots as usize, pos), bits as u16);
            }
        }
    }
    for text in ["Nat[0]", "Nat[4097]", "Reg[0,8]", "Reg[65,8]", "Reg[1,65]",
                 "Reg[18446744073709551615,1]", "Reg[1,18446744073709551615]"] {
        assert_eq!(read_builtin_type(text), Err(column::TypeError::Extent));
    }
    let wide = Type { reg: false, slots: 2, bits: 65 };
    let word = Type { reg: false, slots: 1, bits: 64 };
    let pair = Type { reg: true, slots: 2, bits: 8 };
    assert_eq!(column::expression_type(wide, word, 64), Type { reg: false, slots: 0, bits: 0 });
    assert_eq!(column::expression_type(pair, word, 64), Type { reg: true, slots: 2, bits: 0 });
}

#[test]
fn layout_discarded_results_keep_local_bounds() {
    let src = "fn f(x:Reg[2,8])->Reg[2,8] witness(x=[255,0]) requires x[0]<=255
        ensures result==x {let discarded=x+[1,1]; return x;}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(f.checks.len(), 2);
    assert!(native::interpret(&f, &[254, 254]).is_ok());
    for input in [[255, 0], [0, 255]] {
        assert!(native::interpret(&f, &input).unwrap_err().contains("bit width"));
    }
    assert!(proof::validate(&f).unwrap_err().contains("bit width"));
    assert!(finite::encode(&f).is_err());
    let src = "fn f(x:Nat[65])->Nat[65] witness(x=[256,1]) requires x[1]<=1
        ensures result==x {let unused=select(x==x,x,0); return x;}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(f.checks.len(), 1);
    assert!(f.checks.iter().any(|&((_, b),_)| b == column::Atom::Const(1)));
    assert_eq!(native::interpret(&f, &[u64::MAX, 1]).unwrap(), (true, vec![u64::MAX, 1]));
}

#[test]
fn witness_words_follow_the_declared_parameters() {
    let src = "fn value(x:U64,y:Reg[1],z:Nat[65])->U64
        witness(x=1,y=[2],z=[3,1]) requires x<=10 ensures result==x {return x;}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(f.witness, [1, 2, 3, 1]);
    let implicit = src.replace("witness(x=1,y=[2],z=[3,1])", "");
    assert!(front::parse(&implicit).unwrap()[0].witness.is_empty());
    for (from, to) in [
        ("x=1", "x=[1]"),
        ("y=[2]", "y=2"),
        ("y=[2]", "y=[]"),
        ("z=[3,1]", "z=3"),
        ("z=[3,1]", "z=[3]"),
        ("z=[3,1]", "z=[3,1,0]"),
        ("x=1,y=[2]", "y=[2],x=1"),
        ("x=1,y=[2]", "x=1,x=[2]"),
    ] {
        assert!(front::parse(&src.replace(from, to)).is_err(), "{to}");
    }
    for n in 1..=64 {
        let words = (0..n).map(|x| x.to_string()).collect::<Vec<_>>().join(",");
        let input = format!(
            "fn lane(v:Reg[{n}])->U64 witness(v=[{words}]) requires v[0]<=1 ensures result==v[0] {{return v[0];}}"
        );
        assert_eq!(
            front::parse(&input).unwrap()[0].witness,
            (0..n).collect::<Vec<_>>()
        );
    }
}

#[test]
fn expansion_consumes_fields_once_and_stops_at_the_template_bound() {
    // A full 128-byte template can end exactly at the last permitted position.
    fn bytes([kind, i]: [u64; 2]) -> (bool, [u64; 1]) {
        let ch = if i < 128 || kind == 2 {
            if kind == 1 { b'@' } else { b'x' }
        } else {
            0
        };
        (true, [ch as u64])
    }
    assert_eq!(emit::expand(bytes, 0, &[]), "x".repeat(128));
    assert_eq!(emit::expand(bytes, 1, &["@x"; 128]), "@x".repeat(128));
    assert!(std::panic::catch_unwind(|| emit::expand(bytes, 0, &["extra"])).is_err());
    assert!(std::panic::catch_unwind(|| emit::expand(bytes, 1, &["missing"; 127])).is_err());
    assert!(std::panic::catch_unwind(|| emit::expand(bytes, 2, &[])).is_err());
    for ch in 0..=u8::MAX {
        let want = match ch {
            0 => (0, 9, 0),
            b'@' => (2, 9, 1),
            _ => (1, 9, 0),
        };
        assert_eq!(column::render_step(8, 0, 1, ch.into()), want);
    }
    assert_eq!(column::render_step(128, 128, 128, 0).0, 3);
    assert_eq!(column::render_step(129, 0, 0, 0).0, 0);
    assert_eq!(column::render_step(0, 0, 129, 0).0, 0);
}

#[test]
fn expansion_checks_the_raw_value_before_fields_and_termination() {
    use column::render_step;
    for raw in [256, 320, 511, 1 << 32, u64::MAX] {
        for (pos, slot, count) in [(0, 0, 0), (1, 1, 2), (128, 128, 128), (128, 0, usize::MAX)] {
            assert_eq!(render_step(pos, slot, count, raw), (4, pos, slot));
        }
        assert_eq!(render_step(129, 0, 0, raw), (0, 129, 0));
        assert_eq!(render_step(0, 129, 129, raw), (0, 0, 129));
    }
    for raw in [0, 64, 255] {
        assert_eq!(render_step(0, 0, usize::MAX, raw), (0, 0, 0));
    }
    assert_eq!(render_step(127, 127, 128, 64), (2, 128, 128));
    assert_eq!(render_step(128, 127, 128, 64).0, 0);
    assert_eq!(render_step(128, 128, 128, 255).0, 0);

    for pos in [0, 1, 127, 128, 129, usize::MAX] {
        for slot in [0, 1, 127, 128, 129, usize::MAX] {
            for count in [0, 1, 127, 128, 129, usize::MAX] {
                for raw in [0, 1, 63, 64, 65, 255, 256, u64::MAX] {
                    let expected = if pos > 128 || slot > 128 {
                        (0, pos, slot)
                    } else if raw > 255 {
                        (4, pos, slot)
                    } else if count > 128 {
                        (0, pos, slot)
                    } else {
                        let event = match raw {
                            0 if slot == count => 3,
                            0 => 0,
                            _ if pos == 128 => 0,
                            64 if slot < count => 2,
                            64 => 0,
                            _ => 1,
                        };
                        (event, pos + 1, slot + usize::from(raw == 64))
                    };
                    assert_eq!(render_step(pos, slot, count, raw), expected);
                }
            }
        }
    }

    fn invalid([raw, pos]: [u64; 2]) -> (bool, [u64; 1]) {
        (true, [if pos == 0 { raw } else { 0 }])
    }
    for raw in [256, 320] {
        let failure = std::panic::catch_unwind(|| emit::expand(invalid, raw, &[""; 129])).unwrap_err();
        assert_eq!(failure.downcast_ref::<&str>(), Some(&"non-byte in compiler layout"));
    }
}

#[test]
fn wide_generation_distinguishes_biased_execution_from_signed_contracts() {
    let templates = front::parse(include_str!("../bootstrap/word.omega")).unwrap();
    assert_eq!(
        native::render(&templates, true),
        include_str!("../src/generated_word.rs")
    );
    let source = format!("{WIDE_SUM}\n{WIDE_SUB}");
    let code = native::render(&front::parse(&source).unwrap(), true);
    for line in [
        "let w0 = (x[0] as u128) + (x[2] as u128) + (0u64 as u128);",
        "let t1 = if w1 >= 18446744073709551616u128 { 1u64 } else { 0u64 };",
        "let w0 = 18446744073709551616u128 + (x[0] as u128) - (x[4] as u128) - (0u64 as u128);",
        "let w0 = (x[0] as int) - (x[4] as int) - (0u64 as int);",
        "let t0 = if w0 < 0 { w0 + 18446744073709551616int } else { w0 };",
        "let t1 = if w1 < 0 { 1u64 } else { 0u64 };",
        "let t1 = if w1 < 18446744073709551616u128 { 1u64 } else { 0u64 };",
    ] {
        assert!(code.contains(line), "{line}");
    }
    // The second limb of both functions checks the incoming carry for each of its two outputs.
    assert_eq!(code.matches("assert!(t1 <= 1u64);").count(), 4);
    assert!(!code.contains("assert!(0u64 <= 1u64);"));
}

#[test]
fn adjacent_guards_prove_distant_borrows_through_the_real_circuit() {
    let source = "module clocks;
        fn span(a:Nat[8],b:Nat[8],c:Nat[8],d:Nat[8])->Nat[8]
        witness(a=1,b=1,c=2,d=127)
        requires c<=d && b<=c && a<=b && d<=127
        ensures result==(d-a)+(d-a) {let gap=d-a;return gap+gap;}";
    let fs = front::parse(source).unwrap();
    proof::validate(&fs[0]).unwrap();
    let b = finite::encode(&fs[0]).unwrap();
    assert_public_images(&b);
    let check = |proof: &[u8]| omegamm0_core::verify_finite(&b.ocirc, &b.witness, proof);
    check(&b.lrat).unwrap();
    assert_eq!(b.observe(&[0, 10, 51, 127]).unwrap(), (true, vec![254]));
    assert_eq!(b.observe(&[7;4]).unwrap(), (true, vec![0]));
    assert!(b.observe(&[0, 6, 5, 8]).is_err());
    let (_, rest) = std::str::from_utf8(&b.lrat).unwrap().split_once('\n').unwrap();
    assert!(check(rest.as_bytes()).is_err());
}

#[test]
fn computed_zero_reaches_the_next_word_without_erasing_the_actual_operations() {
    for (ty, max) in [("Nat[8]", 255), ("U64", u64::MAX)] {
        let src = format!("fn keep(x:{ty},y:{ty})->{ty} witness(x=1,y=1)
            requires x<={max} && y<={max} ensures result==x {{return x+(y-y);}}");
        let f = front::parse(&src).unwrap().remove(0);
        proof::validate(&f).unwrap();
        assert_eq!(f.nodes.len(), 2);
        assert_eq!(f.result, [front::Atom::Temp(1)]);
        let b = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
        for x in [0, 1, max - 1, max] {
            for y in [0, 1, max - 1, max] {
                assert_eq!(b.observe(&[x, y]).unwrap(), (true, vec![x]));
                assert_eq!(native::interpret(&f, &[x, y]).unwrap(), (true, vec![x]));
            }
        }
        if max < u64::MAX {
            assert!(b.observe(&[max, max + 1]).is_err());
        }
    }
}

#[test]
fn word_representatives_resolve_nested_operations_and_contract_lookups() {
    let parse = |body: &str, claim: &str| {
        let src = format!("fn keep(x:U64,y:U64,z:U64)->U64 witness(x=1,y=1,z=1)
            requires x<=3 && y<=3 && z<=3 ensures result=={claim} {{return {body};}}");
        front::parse(&src).unwrap().remove(0)
    };
    for (body, claim, n, sum) in [
        ("x-((0+y)-(y-0))", "x", 4, false),
        ("x-(0+0)", "x", 2, false),
        ("x", "x+(y-y)", 0, false),
        ("(x+(y-y))+z", "z+x", 3, true),
        ("(y+z)-((0+z)+y)", "0", 4, false),
    ] {
        let f = parse(body, claim);
        proof::validate(&f).unwrap();
        assert_eq!(f.nodes.len(), n, "{body}");
        let b = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
        for x in 0..4 {
            for y in 0..4 {
                for z in 0..4 {
                    let expected = if sum { x + z } else if claim == "0" { 0 } else { x };
                    assert_eq!(b.observe(&[x, y, z]).unwrap(), (true, vec![expected]));
                }
            }
        }
    }
}

#[test]
fn zero_in_a_later_word_does_not_hide_different_sources_or_an_invalid_input() {
    for (body, why, row) in [
        ("x+(y-z)", "postcondition", [0, 1, 0]),
        ("x+((y+1)-(y+1))", "bit width", [1, 255, 1]),
        ("x+(small(y)-small(y))", "call precondition", [0, 2, 0]),
    ] {
        let src = format!("fn small(q:Nat[8])->Nat[8] witness(q=1)
            requires q<=1 ensures result==q {{return q;}}
            fn keep(x:Nat[8],y:Nat[8],z:Nat[8])->Nat[8] witness(x=1,y=1,z=1)
            requires x<=255 && y<=255 && z<=y ensures result==x {{return {body};}}");
        let f = front::parse(&src).unwrap().remove(1);
        assert!(proof::validate(&f).unwrap_err().contains(why), "{why}");
        assert_eq!(circuit_flags(&f, &row), (true, true, true));
    }
}

#[test]
fn neutral_operands_keep_subtraction_checks_and_zero_results() {
    let parse = |expr: &str| {
        let source = format!("fn delta(x:U64,y:U64)->U64 witness(x=0,y=0)
            requires x<=255 && y<=x ensures result==0 {{return {expr};}}");
        front::parse(&source).unwrap().remove(0)
    };
    for expr in ["(x-x)+0", "(x+0)-x", "x-(x-0)", "(0+x)-(x+0)"] {
        let f = parse(expr);
        proof::validate(&f).unwrap();
        let b = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
        for x in 0..=255 {
            assert_eq!(b.observe(&[x, 0]).unwrap(), (true, vec![0]));
            assert_eq!(native::interpret(&f, &[x, 0]).unwrap(), (true, vec![0]));
        }
    }
    for expr in ["(x-y)+0", "(x+0)-y", "x-(y-0)"] {
        let f = parse(expr);
        assert_eq!(native::interpret(&f, &[1, 0]).unwrap(), (true, vec![1]));
        assert!(proof::validate(&f).is_err());
    }
}

#[test]
fn regrouping_preserves_every_check_endpoint_at_the_cutoff() {
    use front::Atom::*;
    let prefix_for = |prior, key| column::registration(4095,prior,key,true).1;
    for used in [0,1,4095,4096,4097,usize::MAX] {
        let key = (Temp(4095),Temp(3));
        assert_eq!(column::registration(used,7,key,true),if used<4096 {(2,4096)} else {(0,7)});
        assert_eq!(column::registration(used,7,key,false),(u64::from(used<=4096),7));
    }
    for body in 0..=4096 {
        let mut prefix = prefix_for(0,(Const(u64::MAX),Param(usize::MAX)));
        assert_eq!(prefix,0);
        if body != 0 {
            prefix = prefix_for(prefix,(Temp(body-1),Const(0)));
            assert_eq!(prefix,body);
        }
        for ends in [(Temp(body),Const(0)),(Param(2),Temp(body))] {
            let needed = prefix_for(prefix,ends);
            assert_eq!(needed,body+1);
            assert_eq!(prefix_for(needed,(Const(0),Temp(0))),needed);
        }
    }
    assert_eq!(prefix_for(0,(Temp(usize::MAX),Param(0))),4097);
}

#[test]
fn regrouping_rewinds_both_tables_only_for_a_self_contained_equation() {
    use column::{Atom::*, Intern::*, Node::Binary, Op::Add, WordCache};
    let a = Binary(Add,Param(0),Param(1));
    let b = Binary(Add,Temp(0),Param(2));
    let c = Binary(Add,Param(1),Param(2));
    let d = Binary(Add,Param(0),Temp(2));
    let mut idx = column::node_index();
    let mut nodes = Vec::new();
    let views = column::projections();
    for (i,n) in [a,b].into_iter().enumerate() {
        assert_eq!(idx.record(&mut nodes,n,4092,0,&mut WordCache::Off),Append(i));
    }
    let mut cache = WordCache::Pending;
    for pair in [(Temp(1),Temp(3)),(Temp(3),Temp(1))] {
        assert_eq!(idx.record(&mut nodes,c,4092,2,&mut cache),Append(2));
        assert_eq!(idx.record(&mut nodes,d,4092,2,&mut cache),Append(3));
        let identity = (Temp(1),Temp(1));
        assert_eq!(idx.equation(&mut nodes,2,&mut cache,&views,2,identity,true),identity);
        assert_eq!(nodes,[a,b,c,d]);
        assert_eq!(idx.get(&d.lookup_key()),Some(3));
        for (prefix,enabled) in [(3,true),(4,true),(2,false)] {
            assert_eq!(idx.equation(&mut nodes,2,&mut cache,&views,prefix,pair,enabled),pair);
            assert_eq!(nodes,[a,b,c,d]);
            assert_eq!(idx.get(&d.lookup_key()),Some(3));
        }
        assert_eq!(idx.equation(&mut nodes,2,&mut cache,&views,2,pair,true),(Temp(1),Temp(1)));
        assert_eq!(nodes,[a,b]);
        for (i,n) in [a,b,c,d].into_iter().enumerate() {
            assert_eq!(idx.get(&n.lookup_key()),(i<2).then_some(i));
        }
    }
}

#[test]
fn regrouped_contracts_discard_only_the_current_equations_scratch_additions() {
    use front::Atom::Temp;
    let source = "fn total(x:U64,y:U64,z:U64)->U64 witness(x=1,y=1,z=1)
        requires x<=3 && y<=3 && z<=3 ensures CLAIM {return x+y+z;}";
    for claim in [
        "(y+z)+x==result",
        "((y+z)+x)==result",
        "(result==x+(y+z))",
        "result==x+(y+z) && (x+z)+y==result && result==x+(y+z)",
    ] {
        let f = front::parse(&source.replace("CLAIM", claim)).unwrap().remove(0);
        proof::validate(&f).unwrap();
        assert_eq!(f.nodes.len(), 2);
        assert_eq!(f.result, [Temp(1)]);
        assert_eq!(f.post, vec![(Temp(1), Temp(1)); claim.matches("==").count()]);
        let b = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
        for x in 0..4 {
            for y in 0..4 {
                for z in 0..4 {
                    assert_eq!(b.observe(&[x, y, z]).unwrap(), (true, vec![x+y+z]));
                }
            }
        }
    }
    for claim in [
        "result==x+(y-z)",
        "result==x+(y+y)",
        "result==x+(y+z) && result==x+(y+y)",
        "x+(y+y)==x+(y+y) && result==x+(y+z)",
        "(result==x+(y+z)",
    ] {
        assert!(front::parse(&source.replace("CLAIM", claim)).is_err(), "{claim}");
    }
}

#[test]
fn regrouping_keeps_call_checks_intermediate_widths_and_unused_operations() {
    let cap = "fn cap(t:U64)->U64 witness(t=1) requires t<=1 ensures result==t {return t;}";
    let src = "fn total(x:U64,y:U64,z:U64)->U64 witness(x=1,y=1,z=1)
        requires x<=3 && y<=3 && z<=3 ensures result==x+(y+z) {return x+y+z;}";
    // An obligation on the grouped temporary cannot survive removal of its definition.
    let dependent = src.replace("(y+z)", "cap(y+z)");
    assert!(front::parse(&format!("{cap}{dependent}")).unwrap_err().contains("unmatched"));
    let after = src.replace("result==x+(y+z)", "result==x+(y+z) && cap(y+z)+x==result");
    for condition in ["t<=1", "1<=t"] {
        let program = format!("{}{after}",cap.replace("t<=1",condition));
        assert!(front::parse(&program).unwrap_err().contains("unmatched"));
    }
    let direct = src.replace("==x+", "==cap(x)+");
    let f = front::parse(&format!("{cap}{direct}")).unwrap().remove(1);
    assert!(proof::validate(&f).unwrap_err().contains("call precondition"));
    assert!(native::interpret(&f, &[2, 0, 0]).unwrap_err().contains("call precondition"));
    let dead = src.replace("return", "let bad=x+18446744073709551615; return");
    let f = front::parse(&dead).unwrap().remove(0);
    assert!(proof::validate(&f).unwrap_err().contains("OBL_HORIZON_U64 node 0"));
    assert!(native::interpret(&f, &[1, 1, 1]).is_err());
    assert!(front::parse(&src.replace("U64", "Nat[8]")).unwrap_err().contains("unmatched"));
}

#[test]
fn regrouping_keeps_both_branch_contracts() {
    let src = "fn positive(x:U64,y:U64,z:U64)->(bool,U64)
        witness(x=2,y=1,z=1) requires x<=3 && y<=3 && z<=3
        ensures result.0 == true ==> (x>=y && result.1==x+(y+z))
        ensures result.0 == false ==> (exists i in 0..1 => x<y) && result.1==0
        { if x>=y {return (true,x+y+z);} else {return (false,0);} }";
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    assert_eq!(b.observe(&[1, 1, 2]).unwrap(), (true, vec![4]));
    assert_eq!(b.observe(&[0, 1, 2]).unwrap(), (false, vec![0]));
    for (from, to) in [("x>=y &&", "x>=z &&"), ("x<y)", "x<z)"), ("result.1==0", "result.1==0+0")] {
        assert!(front::parse(&src.replace(from, to)).is_err());
    }
}

#[test]
fn condition_groups_consume_only_the_open_prefix_around_the_relation() {
    for total in 1..=front::DEPTH {
        for groups in 0..=total {
            let operand = total - groups;
            let text = format!("{}x{}+(select(1<=y,y,0))==result{}",
                "(".repeat(total), ")".repeat(operand), ")".repeat(groups));
            if groups + 2 > front::DEPTH {
                assert!(front::lex(&text).is_err());
            } else {
                let tokens = front::lex(&text).unwrap();
                assert_eq!(column::condition_groups(&tokens), Some(groups as u64), "{text}");
            }
        }
    }
    for (text, n) in [
        ("((x)+(y))==result", 0), ("((x)+(y)==result)", 1),
        ("(((x)+(y))==result)", 1), ("((x[i]<=1))", 2),
        ("(fold(i in 0..2,n:U64=x => n+i))", 0),
        ("((forall i in 0..2 => ((x[i])<=1)))", 2),
        ("(select(x<=y,x,y)", 0), ("(", 0), ("", 0),
    ] {
        assert_eq!(column::condition_groups(&front::lex(text).unwrap()), Some(n), "{text}");
    }
}

#[test]
fn condition_groups_replay_all_slots_and_close_the_binder_once() {
    use front::Atom::{Const, Param};
    for n in 1..=64 {
        let witness = vec!["1"; n].join(",");
        let src = format!("fn keep(x:Reg[{n}])->Reg[{n}] witness(x=[{witness}])
            requires ((forall i in 0..{n} => ((1<=x[i]) && ((x[i])<=7))))
            ensures (forall i in 0..{n} => ((result[i])==x[i]))
            {{return x;}}");
        let f = front::parse(&src).unwrap().remove(0);
        assert_eq!(f.requires.len(), 2 * n);
        assert_eq!(f.post.len(), n);
        for i in 0..n {
            assert_eq!(f.requires[2*i], (Const(1), Param(i)));
            assert_eq!(f.requires[2*i+1], (Param(i), Const(7)));
            assert_eq!(f.post[i], (Param(i), Param(i)));
        }
        proof::validate(&f).unwrap();
    }
}

#[test]
fn condition_groups_keep_operand_parentheses_and_nested_operators() {
    let source = "fn pick(x:U64,y:U64)->U64 witness(x=1,y=2)
        requires ((x)<=3) && ((y<=3) && (0<=x))
        ensures ((CLAIM) && ((result==select(x<=y,x,y)+1)))
        {return select(x<=y,x,y)+1;}";
    for claim in [
        "(select(x<=y,x,y))+1==result",
        "((select(x<=y,x,y))+1)==result",
        "(fold(i in 0..1,n:U64=select(x<=y,x,y) => n+1))==result",
    ] {
        let f = front::parse(&source.replace("CLAIM", claim)).unwrap().remove(0);
        proof::validate(&f).unwrap();
        assert_eq!(f.post.len(), 2);
        assert_eq!(f.requires.len(), 3);
        let b = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
        for x in 0..4 {
            for y in 0..4 {
                assert_eq!(b.observe(&[x,y]).unwrap(), (true, vec![x.min(y)+1]));
            }
        }
    }
    let named = "fn keep(exists:U64,forall:U64)->U64 witness(exists=1,forall=1)
        requires (forall)<=3 && (exists)<=3
        ensures ((exists)+(forall)==result) {return exists+forall;}";
    proof::validate(&front::parse(named).unwrap()[0]).unwrap();
}

#[test]
fn condition_groups_preserve_lane_order_scope_and_strict_complements() {
    use front::Atom::{Const, Param};
    let source = "fn debit(x:Reg[2],y:Reg[2])->(bool,Reg[2])
        witness(x=[2,2],y=[1,2])
        requires ((forall i in 0..2 => ((x[i]<=3) && (y[i]<=2))))
        ensures result.0==true ==> ((forall i in 0..2 =>
            ((x[i]>=y[i]) && ((result.1[i]==x[i]-y[i])))))
        ensures result.0==false ==> (exists i in 0..2 => ((x[i]<y[i]))) && ((result.1==x))
        {if ((x>=y)) {return (true,x-y);} else {return (false,x);}}";
    let f = front::parse(source).unwrap().remove(0);
    assert_eq!(f.requires, [(Param(0),Const(3)), (Param(2),Const(2)),
                           (Param(1),Const(3)), (Param(3),Const(2))]);
    assert_eq!(f.guard, [(Param(2),Param(0)), (Param(3),Param(1))]);
    assert_eq!(f.post.len(), 2);
    assert_eq!(f.otherwise.len(), 2);
    for (from, to, message) in [
        ("x[i]<=3", "x[i]==bad", r#"PARSE_ERROR: expected <=, got "==""#),
        ("x[i]<y[i]", "x[i]<=bad", r#"PARSE_ERROR: expected <, got "<=""#),
        ("result.1==x", "result.1>=bad", r#"PARSE_ERROR: expected ==, got ">=""#),
        ("result.1[i]==x[i]-y[i]", "result.1[i]<bad", "TYPE_ERROR: unbound bad"),
    ] {
        assert_eq!(front::parse(&source.replace(from, to)).unwrap_err(), message);
    }
    proof::validate(&f).unwrap();
    let b = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    for (input, expected) in [
        ([3,2,1,2], (true, vec![2,0])),
        ([1,2,2,2], (false, vec![1,2])),
        ([3,1,1,2], (false, vec![3,1])),
    ] {
        assert_eq!(native::interpret(&f, &input).unwrap(), expected);
        assert_eq!(b.observe(&input).unwrap(), expected);
    }
    for invalid in [[3,4,1,1], [3,1,1,3]] {
        assert!(native::interpret(&f, &invalid).is_err());
        assert!(b.observe(&invalid).is_err());
    }
    for (from, to) in [
        ("y[i]<=2))))", "y[i]<=2)))) && x[0]<=1"),
        ("x[i]>=y[i]", "x[0]>=y[0]"),
        ("x[i]<y[i]", "y[i]<x[i]"),
        ("x[i]<y[i]", "x[i]<y[i] && x[i]<y[i]"),
        ("exists i in 0..2", "exists i in 0..1"),
        ("(x[i]<=3)", "()"),
        ("(x[i]<=3)", "(x[i]<=3 &&)"),
    ] {
        assert!(front::parse(&source.replace(from, to)).is_err(), "{to}");
    }
}

#[test]
fn condition_groups_bind_the_full_range_name_before_replaying() {
    use front::Atom::{Const, Param};
    let stem = "slot".repeat(96);
    let name = format!("{stem}a");
    let next = format!("{stem}b");
    let src = format!("fn keep(x:Reg[2])->Reg[2] witness(x=[1,2])
        requires ((forall {name} in 0..2 => ((x[{name}]<=5))))
        ensures (forall {next} in 0..2 => (result[{next}]==x[{next}]))
        {{return x;}}");
    let f = front::parse(&src).unwrap().remove(0);
    assert_eq!(f.requires, [(Param(0),Const(5)),(Param(1),Const(5))]);
    assert_eq!(f.post, [(Param(0),Param(0)),(Param(1),Param(1))]);
    proof::validate(&f).unwrap();
    let err = |s: String| front::parse(&s).unwrap_err();
    assert_eq!(err(src.replacen(&name,"x",1)), "TYPE_ERROR: range index x shadows an existing name");
    assert_eq!(err(src.replacen("2 =>","2",1)), "TYPE_ERROR: unbound forall");
    let bare = src.replacen("((forall","forall",1).replacen("))))","))",1);
    assert_eq!(err(bare.replacen("2 =>","2",1)), r#"PARSE_ERROR: expected =>, got "(""#);
    assert_eq!(err(bare.replacen("2 =>","65",1)), "TYPE_ERROR: range must be nonempty and finite");
    assert!(front::parse(&src.replace(&format!("result[{next}]"), &format!("result[{name}]"))).is_err());
}

#[test]
fn comparison_reads_keep_the_first_error_in_each_mode() {
    let reject = |pre: &str, post: &str| {
        let src = format!("fn id(x:U64)->U64 witness(x=1) requires {pre} ensures {post} {{return x;}}");
        front::parse(&src).unwrap_err()
    };
    assert_eq!(reject("x==missing","result==x"), r#"PARSE_ERROR: expected <=, got "==""#);
    for post in ["result < missing", "result bogus missing", "missing < bad"] {
        assert_eq!(reject("x<=9",post), "TYPE_ERROR: unbound missing");
    }
    assert_eq!(reject("x<=9","result"), "PARSE_ERROR: unexpected end of file");
    assert_eq!(reject("x<=9","result <"), r#"PARSE_ERROR: expected operand, got """#);
    assert_eq!(reject("x<=9","result < x"), "PROOF_GAP: unsupported postcondition");
    for (old, new, expected) in [
        ("s[i] >= den[i]", "s[i] < missing", "TYPE_ERROR: unbound missing"),
        ("s[i] >= den[i]", "s[i] < den[i]", "PROOF_GAP: unsupported postcondition"),
        ("s[i] < den[i]", "s[i] == missing", r#"PARSE_ERROR: expected <, got "==""#),
        ("result.1 == s", "result.1 <= missing", r#"PARSE_ERROR: expected ==, got "<=""#),
    ] {
        assert_eq!(front::parse(&FIRE.replace(old, new)).unwrap_err(), expected, "{new}");
    }
}

#[test]
fn comparison_defaults_to_a_full_word_only_when_both_operands_lack_width() {
    use front::Atom::{Const, Param};
    let src = "fn edge(x:Nat[8])->Nat[8] witness(x=3)
        requires (256<=257 && 18446744073709551615>=18446744073709551614) && 3>=x
        ensures result==x {return x;}";
    let f = front::parse(src).unwrap().remove(0);
    assert_eq!(f.requires, [
        (Const(256), Const(257)), (Const(u64::MAX-1), Const(u64::MAX)),
        (Param(0), Const(3)), (Param(0), Const(255)),
    ]);
    let circuit = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
    for x in 0..=256 {
        let run = native::interpret(&f, &[x]);
        let gates = circuit.observe(&[x]);
        if x <= 3 {
            assert_eq!(run.unwrap(), (true, vec![x]));
            assert_eq!(gates.unwrap(), (true, vec![x]));
        } else {
            assert!(run.is_err() && gates.is_err(), "x={x}");
        }
    }
    for term in ["256>=x", "x<=256"] {
        assert_eq!(front::parse(&src.replace("3>=x",term)).unwrap_err(),
            "TYPE_ERROR: literal exceeds bit width");
    }
}

#[test]
fn condition_groups_match_every_strict_slot_before_closing_the_binder() {
    let source = |wrong: Option<usize>| {
        let check = (0..64).map(|i| {
            let limit = if Some(i) == wrong { 2 } else { 1 };
            format!("x[{i}] >= {limit}")
        }).collect::<Vec<_>>().join(" && ");
        let witness = ["1"; 64].join(",");
        format!("fn keep(x:Reg[64])->(bool,Reg[64]) witness(x=[{witness}])
            requires forall i in 0..64 => x[i] <= 2
            ensures result.0 == true ==> (({check}) && result.1 == x)
            ensures result.0 == false ==> ((exists i in 0..64 => ((x[i] < 1)))) && result.1 == x
            {{if {check} {{return (true,x);}} else {{return (false,x);}}}}")
    };
    let f = front::parse(&source(None)).unwrap().remove(0);
    proof::validate(&f).unwrap();
    assert_eq!(f.guard.len(), 64);
    assert_eq!(native::interpret(&f, &[1; 64]).unwrap(), (true, vec![1; 64]));
    for i in 0..64 {
        let mut input = vec![1; 64];
        input[i] = 0;
        assert_eq!(native::interpret(&f, &input).unwrap(), (false, input));
        assert_eq!(front::parse(&source(Some(i))).unwrap_err(),
            "PROOF_GAP: failure guard differs from contract", "slot {i}");
    }
}

#[test]
fn condition_groups_enforce_the_scanner_limit_and_require_every_delimiter() {
    let src = |n: usize, m: usize| format!(
        "fn id(x:U64)->U64 witness(x=1) requires x<=2 ensures {}result==x{} {{return x;}}",
        "(".repeat(n), ")".repeat(m));
    let max = front::DEPTH;
    proof::validate(&front::parse(&src(max,max)).unwrap()[0]).unwrap();
    assert!(front::parse(&src(max+1,max+1)).unwrap_err().contains("CAPACITY: nesting"));
    for (n,m) in [(max,max-1), (max-1,max), (1,0), (0,1)] {
        assert!(front::parse(&src(n,m)).is_err(), "{n} {m}");
    }
}

#[test]
fn condition_groups_supply_the_close_mark_and_keep_the_binder_until_the_last_lane() {
    let step = |done, depth, next| {
        column::generated_body::omega_advance([0, 2, done, 0, depth, next, 3, 7]).1
    };
    for depth in 1..=64 {
        for done in 1..=2 {
            let close = step(done, depth, 9);
            assert_eq!(close[0], 4);
            assert_eq!(&close[3..], &[1, 9, depth - 1]);
            let join = step(done, depth, 29);
            assert_eq!((join[0], join[3]), (5, 1));
        }
    }
    for done in 0..2 {
        let read = step(done, 0, 22);
        assert_eq!((read[0], read[5]), (2, 7));
    }
    assert_eq!(&step(2, 0, 22)[..], &[0, 0, 3, 3, 9, 7]);

    // Check the first unconsumed word for both the last comparison
    // and the outer group. In particular, a closer must not eat &&.
    for (body, got) in [
        ("(x[i]<=2 && (1<=x[i] tail", "tail"),
        ("(x[i]<=2 && (1<=x[i])) end", "end"),
        ("(x[i]<=2 && (1<=x[i])) ) && x[0]<=2", "&&"),
    ] {
        let src = format!("fn keep(x:Reg[2])->Reg[2] witness(x=[1,2])
            requires ((forall i in 0..2 => {body}
            ensures result==x {{return x;}}");
        assert_eq!(front::parse(&src).unwrap_err(),
            format!("PARSE_ERROR: expected ), got \"{got}\""));
    }
}

#[test]
fn condition_groups_join_new_opens_at_the_existing_depth() {
    for depth in 0..=64 {
        for extra in 0..=64 {
            let n = column::generated_body::omega_deepen([depth, extra]).1[0];
            assert_eq!(column::checked_depth(n), (depth + extra <= 64).then_some(depth + extra));
        }
    }
    for outer in [1, 32, 63] {
        for total in [64, 65] {
            let src = format!("fn id(x:U64)->U64 witness(x=1)
                requires {}x<=7 && {}1<=x{} ensures result==x {{return x;}}",
                "(".repeat(outer), "(".repeat(total - outer), ")".repeat(total));
            if total == 64 {
                let f = front::parse(&src).unwrap().remove(0);
                assert_eq!(f.requires.len(), 2);
                proof::validate(&f).unwrap();
            } else {
                assert!(front::parse(&src).unwrap_err().starts_with("CAPACITY: nesting"));
            }
        }
    }
}

#[test]
fn bit_proof_nests_alternating_branches_around_the_exact_remainder() {
    use column::{Cell, Op::*};
    // The even bits produce a carry or borrow and the odd bits clear it.
    let even = 0x5555_5555_5555_5555;
    let odd = 0xaaaa_aaaa_aaaa_aaaa;
    for (op, x, y, n, open, close, tail) in [
        (Add, even, even, odd, "( a110 dead ( a001 ", " dead ) )", "( a110 dead ( b1 n0 ) )"),
        (Sub, odd, even, even, "( s010 dead ( s101 ", " dead ) )", "( s010 dead ( s101 n0 dead ) )"),
    ] {
        let cell = Cell { op, x, y };
        let (_, actual, _) = cell.expressions(n as i128).unwrap();
        assert_eq!(actual, format!("{}{tail}{}", open.repeat(31), close.repeat(31)));
        for bit in 0..64 {
            assert!(cell.expressions((n as i128) ^ (1i128 << bit)).is_err());
        }
    }
}

#[test]
fn grammar_registration_preserves_prior_marks_on_rejection() {
    let mut words = column::vocabulary(0);
    assert!(words.register(b"result", 0, 14));
    assert!(words.register(b"result", 1, 23));
    assert_eq!(column::word_slot(b"result"), column::word_slot(b"resxlt"));
    for (word, table, pos) in [
        ("resxlt", 2, 2), ("other", 0, 14), ("result", 0, 1), ("result", 1, 22),
        ("result", 2, 4), ("x", 0, 21), ("x", 1, 34), ("x", 2, 0),
        ("x", 3, 1), ("x", usize::MAX, usize::MAX), ("", 2, 1), ("0123456789", 2, 1),
    ] {
        assert!(!words.register(word.as_bytes(), table, pos));
        assert_eq!(words.recognize(b"result"), [14, 23, 0]);
        assert_eq!(words.word(0, 14), b"result");
        assert_eq!(words.word(1, 23), b"result");
        assert_eq!(words.recognize(b"other"), [0; 3]);
        assert_eq!(words.recognize(b"resxlt"), [0; 3]);
        assert_eq!(words.recognize(b"x"), [0; 3]);
    }
    assert!(words.register(b"x", 0, 20));
    assert!(words.register(b"x", 1, 33));
    assert!(words.register(b"x", 2, 3));
    assert_eq!(words.recognize(b"x"), [20, 33, 3]);
}

#[test]
fn grammar_registers_a_full_word_but_never_appends_a_tenth_byte() {
    for n in [1, 33, 34] {
        for len in [0, 8, 9] {
            for c in 0..=255 {
                let (_, [_, _, _, table, mark, byte, action]) =
                    column::generated_vocabulary::omega_dictionary([1, 0, n, c, len]);
                assert_eq!((table, mark), (1, n));
                let expected = match (n, c, len) {
                    (34, _, _) => 0,
                    (_, 0 | 32, _) => 2,
                    (_, _, 9) => 0,
                    _ => 1,
                };
                assert_eq!(action, expected, "mark={n} c={c} len={len}");
                if action == 1 { assert_eq!(byte, c); }
            }
        }
    }
    let words = column::grammar().unwrap();
    let tokens = column::lex("invariant invariantX", &words).ok().unwrap();
    assert_eq!(tokens.len(), 2);
    assert_ne!(tokens[0].body, 0);
    assert_eq!((tokens[1].raw, tokens[1].body), ("invariantX", 0));
}

#[test]
fn grammar_crosses_body_fragments_without_resetting_marks() {
    let words = &*front::WORDS;
    assert_eq!(words.word(1, 21), b"-");
    assert_eq!(words.word(1, 22), b"ensures");
    assert_eq!(words.word(1, 23), words.word(0, 14));
    for (table, last) in [(0, 20), (1, 33), (2, 3)] {
        for pos in 1..=last {
            let raw = words.word(table, pos);
            assert!(!raw.is_empty());
            assert_eq!(words.recognize(raw)[table], pos as u64);
        }
        for unused in last+1..=33 { assert!(words.word(table, unused).is_empty()); }
    }
    let src = "module sample; fn unit(x:U64) -> U64 witness(x=1) requires x<=2 ensures result==x {return x;}";
    let valid = front::parse(src).unwrap();
    assert_eq!(valid[0].post, vec![(front::Atom::Param(0), front::Atom::Param(0))]);
    assert_eq!(front::parse(&src.replace("ensures", "enxures")).unwrap_err(),
               "PARSE_ERROR: expected ensures, got \"enxures\"");
    assert_eq!(front::parse(&src.replace("result", "resxlt")).unwrap_err(),
               "TYPE_ERROR: unbound resxlt");
}

#[test]
fn grammar_collection_keeps_original_slices_and_decoded_text_in_order() {
    let source = "result\u{3000}resxlt\"水\"// skip\n\"\\u6c34\"result -> (bool, witness wxtness";
    let tokens = front::lex(source).unwrap();
    let expected = [
        ("result", 14, 23), ("resxlt", 0, 0), ("\"水\"", 0, 0), ("\"\\u6c34\"", 0, 0),
        ("result", 14, 23), ("->", 0, 0), ("(", 1, 5), ("bool", 0, 0),
        (",", 8, 8), ("witness", 0, 0), ("wxtness", 0, 0),
    ];
    assert_eq!(tokens.len(), expected.len());
    let mut start = 0;
    for (i, (t, (raw, operand, body))) in tokens.iter().zip(expected).enumerate() {
        let offset = start + source[start..].find(raw).unwrap();
        assert_eq!(t.raw.as_ptr(), source[offset..].as_ptr());
        assert_eq!((t.raw, t.operand, t.body), (raw, operand, body));
        start = offset + raw.len();
        assert_eq!(t.decoded.as_deref(), matches!(i, 2 | 3).then_some("水".as_bytes()));
        assert_eq!(t.header, match i { 5 => 1, 7 => 2, 9 => 3, _ => 0 });
    }
}

#[test]
fn grammar_marks_require_exact_spelling_across_all_three_tables() {
    let mut words = std::collections::BTreeMap::new();
    for (group, table) in [
        "( select + - ) <= == , [ ] << fold byte result . 1 in : = =>",
        "let = ; return ( true false , ) } if { else while >= <= == < invariant decreases - ensures result . 0 ==> exists => && forall in .. requires",
        "-> bool witness",
    ].iter().enumerate() {
        assert_eq!(front::WORDS.word(group, 0), b"");
        for (i, word) in table.split_ascii_whitespace().enumerate() {
            assert_eq!(front::WORDS.word(group, i+1), word.as_bytes());
            words.entry(word.as_bytes()).or_insert([0; 3])[group] = (i + 1) as u64;
        }
    }
    let check = |raw: &[u8]| {
        let expected = words.get(raw).copied().unwrap_or_default();
        assert_eq!(front::WORDS.recognize(raw), expected, "{raw:?}");
    };
    for &word in words.keys() {
        check(word);
        let mut changed = word.to_vec();
        for (i, &original) in word.iter().enumerate() {
            check(&word[..i]);
            for b in 0..=u8::MAX {
                changed[i] = b;
                check(&changed);
            }
            changed[i] = original;
        }
        changed.push(0);
        check(&changed);
    }
    check(&[b'x'; front::SOURCE_BYTES]);
}

#[test]
fn grammar_candidates_keep_distinct_parameter_names() {
    let source = "fn choose(resxlt:U64,sexect:U64)->U64 witness(resxlt=2,sexect=3)
        requires resxlt<=3 && sexect<=3
        ensures result==select(resxlt<=sexect,resxlt,sexect)
        {return select(resxlt<=sexect,resxlt,sexect);}";
    let f = front::parse(source).unwrap().remove(0);
    proof::validate(&f).unwrap();
    for x in 0..4 {
        for y in 0..4 {
            assert_eq!(native::interpret(&f, &[x, y]).unwrap(), (true, vec![x.min(y)]));
        }
    }
    for (word, near) in [("witness", "witxess"), ("requires", "reqxires"), ("ensures", "ensxres")] {
        assert!(front::parse(&source.replace(word, near)).is_err());
    }
    assert!(front::parse(&source.replace("resxlt", "result")).is_err());
}

#[test]
fn qualified_calls_keep_distinct_slots_after_many_shared_prefixes() {
    let stem = "binding".repeat(19);
    let values = (0..24).map(|i| i.to_string()).collect::<Vec<_>>().join(",");
    let signature = format!("(p:Reg[24,8])->Nat[8] witness(p=[{values}])
        requires forall i in 0..24 => p[i]<=255 ensures result==p[17]");
    let mut src = format!("module m::{stem}; fn take{signature} {{");
    for i in (0..24).rev() {
        src.push_str(&format!("let {stem}{i}=p[{i}];"));
    }
    src.push_str(&format!("return {stem}17;}} module m::{stem}1;
        fn read{signature} {{return m::{stem}::take(p);}}"));
    let fs = front::parse(&src).unwrap();
    let input: Vec<u64> = (0..24).map(|i| 200-i).collect();
    for f in &fs {
        assert_eq!(f.result, [front::Atom::Param(17)]);
        proof::validate(f).unwrap();
        let cert = finite::encode(f).unwrap();
        omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
        assert_eq!(native::interpret(f, &input).unwrap().1, [183]);
        assert_eq!(cert.observe(&input).unwrap().1, [183]);
    }
    for (from, to, reason) in [
        ("::take(p)", "1::take(p)", "no earlier function"),
        ("::take(p)", "::extra::take(p)", "no earlier function"),
        ("17=p[17]", "1=p[17]", "reassignment"),
        ("17;}", "170;}", "unbound"),
    ] {
        let err = front::parse(&src.replace(from, to)).unwrap_err();
        assert!(err.contains(reason), "{err}");
    }
}

#[test]
fn utf8_windows_and_escapes_keep_byte_indices_and_certificates() {
    let value = "A\u{80}\u{800}\u{10000}\u{10ffff}";
    let raw = byte_rule(&format!("\"{value}\""));
    let escaped = byte_rule(r#""\u0041\u0080\u0800\ud800\udc00\udbff\udfff""#);
    let prefix = "//\u{10ffff}\u{800}\u{80}\n\u{85}\u{3000}";
    let build = |source: &str| {
        let f = front::parse(source).unwrap().remove(0);
        proof::validate(&f).unwrap();
        let cert = finite::encode(&f).unwrap();
        omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
        for (i, b) in value.bytes().chain([0]).enumerate() {
            let input = [i as u64];
            let expected = (true, vec![u64::from(b)]);
            assert_eq!(native::interpret(&f, &input).unwrap(), expected);
            assert_eq!(cert.observe(&input).unwrap(), expected);
        }
        (cert.ocirc, cert.witness, cert.lrat)
    };
    assert_eq!(build(&raw), build(&format!("{prefix}{escaped}")));
    for c in ['\u{80}', '\u{800}', '\u{10000}', '\u{10ffff}'] {
        let source = format!("{prefix}{c}\"\\uD800");
        assert_eq!(front::lex(&source).err().unwrap(),
            format!("PARSE_ERROR: invalid symbol {:?} at byte {}", Some(c), prefix.len()));
    }
}

#[test]
fn decimal_fields_keep_unsigned_bounds_and_absolute_row_numbers() {
    let mut f = front::parse(
        "fn keep(x:U64)->U64 requires 100<=x && x<=18446744073709551615 ensures result==x {return x;}"
    ).unwrap().remove(0);
    scout::prepare(&mut f, |_, _, query, _| {
        assert_eq!(query, concat!(
            "(set-logic QF_BV)\n(declare-fun x0 () (_ BitVec 64))\n",
            "(assert (bvule (_ bv100 64) x0))\n",
            "(assert (bvule x0 (_ bv18446744073709551615 64)))\n(check-sat)\n",
        ));
        Ok(model(100))
    }).unwrap();
    let (_, script) = single_replay("", &f, &[vec![100], vec![u64::MAX]], 99).unwrap();
    assert!(script.contains("(arithmetic 'replay99_witness 's 100 100 0)"));
    assert!(script.contains("(arithmetic 'replay100_witness 's 18446744073709551615 100 18446744073709551515)"));
}

#[test]
fn decimal_fields_preserve_lrat_signs_and_retry_the_same_line() {
    let mut proof = finite::Lrat::new(98);
    let assumptions = [637, -65535];
    assert_eq!(proof.append(&assumptions, vec![9, 10]).unwrap(), 99);
    assert_eq!(proof.append(&assumptions, vec![99, 100]).unwrap_err(),
        "PROOF_GAP: invalid RUP reason");
    assert_eq!(proof.text, b"99 -637 65535 0 9 10 0\n");
    assert_eq!(proof.append(&[], vec![99, 10]).unwrap(), 100);
    assert_eq!(proof.text, b"99 -637 65535 0 9 10 0\n100 0 99 10 0\n");
}

#[test]
fn binary_records_preserve_gate_order_and_wide_ids() {
    let mut circuit = finite::Circuit::default();
    circuit.inputs = 256;
    let mut expected = b"OC01\x00\x01\x01\x01\x03\x01\x03\x02".to_vec();
    for i in 3..=258u16 {
        assert_eq!(circuit.nand(i, i).unwrap(), i + 256);
        expected.extend(i.to_le_bytes());
        expected.extend(i.to_le_bytes());
    }
    assert_eq!(circuit.nand(514, 255).unwrap(), 515);
    assert_eq!(circuit.nand(255, 514).unwrap(), 515);
    expected.extend([255, 0, 2, 2]);
    assert_eq!(circuit.bytes(259, 515), expected);
}

#[test]
fn binary_records_keep_distinct_witness_bytes_in_input_order() {
    let x = 0x0807_0605_0403_0201u64;
    let y = 0x100f_0e0d_0c0b_0a09u64;
    let src = format!("fn keep(x:U64,y:U64)->U64 witness(x={x},y={y})
        requires x<={x} && y<={y} ensures result==x {{return x;}}");
    let f = front::parse(&src).unwrap().remove(0);
    let mut b = finite::encode(&f).unwrap();
    assert_eq!(b.witness, (1..=16u8).collect::<Vec<_>>());
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).unwrap();
    let repeated = b.witness.repeat(2);
    assert!(omegamm0_core::verify_finite(&b.ocirc, &repeated, &b.lrat).is_err());
    b.witness.swap(0, 8);
    assert!(omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat).is_err());
}

#[test]
fn continuous_scan_last_word_and_last_quote_use_separate_slots() {
    let full = ",".repeat(4094);
    for n in 1..=17 {
        let word = "x".repeat(n);
        let prefix = format!("{full}{word}");
        let src = format!("{prefix}\"水\"// skipped");
        let tokens = front::lex(&src).unwrap();
        assert_eq!(tokens.len(), 4096);
        assert_eq!(tokens[4094].raw, word);
        assert_eq!(tokens[4095].decoded.as_deref(), Some("水".as_bytes()));
        let bad = format!("{prefix}\"水\"\"\\u0000\"");
        assert_eq!(front::lex(&bad).err().unwrap(),
                   format!("CAPACITY: token 4096 at byte {}", prefix.len() + 5));
    }
}

#[test]
fn continuous_scan_capacity_after_a_surrogate_and_next_token() {
    let prefix = "//\u{3000}\nabcdefghij";
    let pair = r"\uD83D\uDE00";
    for n in 122..=125 {
        let s = format!("{prefix}\"{}{pair}\"#","x".repeat(n));
        let err = front::lex(&s).err().unwrap();
        if n <= 124 {
            assert_eq!(front::quoted(&s, prefix.len()).unwrap().1.len(), n + 4);
            assert_eq!(err, format!("PARSE_ERROR: invalid symbol Some('#') at byte {}", s.len()-1));
        } else {
            assert_eq!(err, format!("CAPACITY: text exceeds 128 bytes at byte {}", prefix.len()));
        }
    }
}

#[test]
fn layout_append_keeps_the_prefix_even_after_partial_failure() {
    let layout = |[kind, i]: [u64; 2]| {
        (true, [match i { 0 => 64, 1 => 33, 2 => kind, _ => 0 }])
    };
    let mut out = b"earlier;".to_vec();
    column::render(&mut out, layout, 0, column::Fields::Text(&["a@"])).unwrap();
    assert_eq!(out, b"earlier;a@!");
    let initial = out.clone();
    assert_eq!(column::render(&mut out, layout, 64, column::Fields::Text(&["x"])), Err((2, 1, false)));
    assert_eq!(out, initial);
    assert_eq!(column::render(&mut out, layout, 256, column::Fields::Text(&["x"])), Err((2, 1, true)));
    assert_eq!(out, initial);
    assert_eq!(column::render(&mut out, |_| (true, [33]), 0, column::Fields::Text(&[])), Err((128, 0, false)));
    assert_eq!(out, initial);
    column::render(&mut out, layout, 64, column::Fields::Text(&["b", "c"])).unwrap();
    assert_eq!(out, b"earlier;a@!b!c");
}

#[test]
fn layout_stream_keeps_opaque_fields_and_rejects_nonbytes() {
    fn layout([kind, i]: [u64; 2]) -> (bool, [u64; 1]) {
        let template: &[u8] = match kind {
            0 => b"@/@",
            1 => b"@@<@>@@",
            2 => b"@\0@",
            _ => return (true, [if i == 0 { kind } else { 0 }]),
        };
        (true, [template.get(i as usize).copied().unwrap_or_default() as u64])
    }
    assert_eq!(emit::expand(layout, 0, &["a@", "水"]), "a@/水");
    assert_eq!(emit::expand(layout, 1, &["", "a", "@\0", "😀", ""]), "a<@\0>😀");
    assert_eq!(emit::expand(layout, 2, &["a"]), "a");
    for raw in [256, 320, u64::MAX] {
        assert!(std::panic::catch_unwind(|| emit::expand(layout, raw, &[])).is_err());
    }
    assert!(std::panic::catch_unwind(|| emit::expand(layout, 0, &["a"])).is_err());
    assert!(std::panic::catch_unwind(|| emit::expand(layout, 2, &["a", "b"])).is_err());
}

#[test]
fn os01_reverse_walk_preserves_shared_inputs_and_consumes_every_site() {
    use column::{REBUILD, replacement_demand, replacement_modes};
    // Wire 11 keeps the first private negation alive. The second is unused.
    let gates = [(3, 3), (3, 5), (6, 6), (4, 4), (4, 8), (9, 9), (5, 10)];
    let a = [7, 3, 5, 6, 7];
    let b = [10, 4, 8, 9, 10];
    assert_eq!(replacement_demand(5,12,&[],&[]),Some(vec![REBUILD;12]));
    assert!(replacement_demand(5,12,&[a,b],&[0]).is_none());
    assert!(replacement_demand(5,12,&[a,b],&[12]).is_none());
    let public = replacement_demand(5,12,&[a,b],&[5,11,5]).unwrap();
    assert_eq!([public[5],public[6],public[11]],[REBUILD,0,REBUILD]);
    let mut demand = vec![REBUILD; 12];
    for z in [5, 6, 8, 9] {
        demand[z] = 0;
    }
    let walk = |sites: &[[u16; 5]]| replacement_modes(5, &gates, sites, demand.clone());
    assert_eq!(walk(&[a, b]).unwrap()[5..], [2, 0, 1, 0, 0, 1, 2]);
    assert_eq!(walk(&[b, a]), None);
    assert_eq!(walk(&[a, a]), None);
    assert_eq!(walk(&[[4, 3, 0, 0, 4]]), None);
    assert_eq!(walk(&[[7, 0, 5, 6, 7]]), None);
    let top = [[65535, 256, 65533, 65534, 65535]];
    let gates = [(256, 256), (256, 65533), (65534, 65534)];
    let end = replacement_modes(65533, &gates, &top, vec![0; 65536]).unwrap();
    assert_eq!(end[256], REBUILD);
    assert_eq!(end[65533..], [0, 0, 1]);
}

#[test]
fn os01_public_and_proof_roots_keep_every_required_gate() {
    let gates = [(3,3), (3,4), (5,5), (4,4), (4,7), (8,8)];
    let sites = [[6,3,4,5,6], [9,4,7,8,9]];
    for mask in 0..64 {
        let mut roots = vec![2,3];
        for i in 0..6 {
            if mask & (1 << i) != 0 { roots.extend([i+4,i+4]); }
        }
        let demand = column::replacement_demand(4, 10, &sites, &roots).unwrap();
        let plan = column::replacement_modes(4, &gates, &sites, demand).unwrap();
        // The second site binds wire 4 even if neither root mentions it.
        let keep = |z| if roots.contains(&z) { 2 } else { 0 };
        assert_eq!(plan[4..], [2, keep(5), 1, keep(7) | keep(8), keep(8), 1]);
        let mut dest = finite::Circuit::default();
        dest.inputs = 1;
        let images = column::rebuild_images(&mut dest,4,&gates,plan,"gap").unwrap();
        for w in roots { assert_ne!(images[w as usize], 0); }
    }
    for bad in [0,10,65535] {
        assert!(column::replacement_demand(4,10,&sites,&[bad]).is_none());
    }
    for bad in [[6,3,3,5,6], [6,3,4,4,6], [6,3,4,6,6], [10,3,4,5,10]] {
        assert!(column::replacement_demand(4,10,&[bad],&[]).is_none());
    }
}

#[test]
fn os01_rebuild_binds_live_dependencies_and_rejects_a_deleted_operand() {
    let rules = front::parse(include_str!("../bootstrap/rewrite.omega")).unwrap();
    assert_eq!(native::render(&rules, true), include_str!("../src/generated_rewrite.rs"));
    let gates = [(3, 3), (3, 5), (6, 6), (4, 4), (4, 8), (9, 9), (5, 10), (10, 5)];
    let rebuild = |mut modes: Vec<u16>| {
        let mut dest = finite::Circuit::default();
        dest.inputs = 2;
        modes.splice(..0, [2; 5]);
        column::rebuild_images(&mut dest, 5, &gates, modes, "missing input")
    };
    // The final two gates share the same unordered pair after translation.
    assert_eq!(rebuild(vec![2,0,1,0,0,1,2,2]).unwrap(), [0,1,2,3,4,5,0,1,0,0,1,6,6]);
    for invalid in [0, 3, u16::MAX] {
        assert_eq!(rebuild(vec![invalid,0,1,0,0,1,2,2]).unwrap_err(), "missing input");
    }
    let mut dest = finite::Circuit::default();
    dest.inputs = 65532;
    let mut modes = vec![2; 65536];
    let result = column::rebuild_images(&mut dest, 65535, &[(65534,1)], modes.clone(), "gap").unwrap();
    assert_eq!(result[65534..], [65534,65535]);
    modes.push(2);
    assert_eq!(column::rebuild_images(&mut dest, 65535, &[(65534,1),(65535,2)], modes, "gap")
        .unwrap_err(), "PROOF_GAP: OC01 wire capacity");
}

#[test]
fn os01_table_starts_sites_at_the_end_of_the_gate_map() {
    assert_eq!(column::substitution_bytes(&[], &[]), b"OS01");
    let sites = [[257, 3, 255, 256, 257], [65535, 256, 257, 65280, 65535]];
    let plan = column::substitution_bytes(&[0, 1, 256, 65535], &sites);
    assert_eq!(plan, [
        79, 83, 48, 49, 0, 0, 1, 0, 0, 1, 255, 255,
        1, 1, 3, 0, 255, 0, 0, 1, 1, 1,
        255, 255, 0, 1, 1, 1, 0, 255, 255, 255,
    ]);
}

#[test]
fn decimal_tokens_require_the_full_byte_sequence() {
    let long = format!("{}{}", "0".repeat(65000), u64::MAX);
    assert_eq!(column::read_decimal(long.as_bytes()), Some(u64::MAX));
    assert_eq!(column::read_decimal(&[]), None);
    for prefix in ["", "0", "1844674407370955161", "18446744073709551615"] {
        for c in 0..=255 {
            let mut s = prefix.as_bytes().to_vec();
            s.push(c);
            let expected = c.is_ascii_digit().then(|| {
                std::str::from_utf8(&s).unwrap().parse::<u64>().ok()
            }).flatten();
            assert_eq!(column::read_decimal(&s), expected, "{s:?}");
        }
    }
    for s in ["+1", "-1", "1_0", "1 2", "0\0", "12b", "１２"] {
        assert_eq!(column::read_decimal(s.as_bytes()), None);
    }
}

#[test]
fn high_word_order_alone_cannot_discharge_a_possible_low_borrow() {
    let source = "module compiler::carry;
        fn debit(x:Nat[65],y:Nat[65])->Nat[65] witness(x=[3,1],y=[1,1])
        requires y[1]<=x[1] ensures result==x-y { return x-y; }";
    let weak = front::parse(source).unwrap().remove(0);
    assert_eq!(weak.validate(),Err(column::ValidationError::Check(0)));
    assert_eq!(native::interpret(&weak, &[3,1,1,1]).unwrap(), (true, vec![2,0]));
    assert!(native::interpret(&weak, &[0,0,1,0]).is_err());
    let strong = front::parse(&source.replace("y[1]<=x[1]", "y<=x")).unwrap().remove(0);
    strong.validate().unwrap();
    assert_eq!(native::interpret(&strong, &[0,1,1,0]).unwrap(), (true, vec![u64::MAX,0]));
    assert!(native::interpret(&strong, &[0,0,1,0]).is_err());
}

#[test]
fn partial_limb_respects_the_actual_final_borrow() {
    let source = "@instantiate(B=[65,128]) fn<const B:usize> reflect(x:Nat[B],span:Nat[B])->Nat[B]
        witness(x=[3,0],span=[0,1]) requires x<=span ensures result==span-x {return span-x;}";
    let fs = front::parse(source).unwrap();
    assert_eq!(fs.len(), 2);
    for f in &fs {
        proof::validate(f).unwrap();
        let circuit = finite::encode(f).unwrap();
        omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
        for (x, span, expect) in [(3, 1u128 << 64, u64::MAX as u128 - 2),
            (1u128 << 64, 1u128 << 64, 0), (0, (1u128 << 65) - 1, (1u128 << 65) - 1)] {
            let input = [x as u64, (x >> 64) as u64, span as u64, (span >> 64) as u64];
            let result = (true, vec![expect as u64, (expect >> 64) as u64]);
            assert_eq!(native::interpret(f, &input).unwrap(), result);
            assert_eq!(circuit.observe(&input).unwrap(), result);
        }
        assert!(circuit.observe(&[1, 0, 0, 0]).is_err());
    }
    let reversed = source.replace("x<=span", "span<=x");
    let invalid = front::parse(&reversed).unwrap().remove(0);
    assert!(proof::validate(&invalid).is_err());
    assert!(native::interpret(&invalid, &[1, 0, 0, 0]).is_err());
}

#[test]
fn partial_limb_requires_the_same_inputs_and_active_borrow() {
    use column::{Atom::{Const, Param, Temp}, Node, Op, cleared_borrow};
    let step = Node::Limb { op: Op::Sub, x: Param(1), y: Param(3), carry: Temp(0), high: true };
    let low = Node::Limb { op: Op::Sub, x: Param(0), y: Param(2), carry: Const(0), high: true };
    let prefix = [low, step];
    let active = [(Temp(1), Const(0))];
    assert!(cleared_borrow(&prefix, &active, Param(1), Param(3), Temp(0)));
    for (a, b, c) in [(Param(3), Param(1), Temp(0)), (Const(1), Param(3), Temp(0)),
        (Param(1), Param(4), Temp(0)), (Param(1), Param(3), Const(0))] {
        assert!(!cleared_borrow(&prefix, &active, a, b, c));
    }
    for bound in [(Temp(1), Const(1)), (Const(0), Temp(1)), (Temp(0), Const(0)), (Temp(2), Const(0))] {
        assert!(!cleared_borrow(&prefix, &[bound], Param(1), Param(3), Temp(0)));
    }
    let src = "fn clip(x:Nat[65],y:Nat[65])->(bool,Nat[65]) witness(x=[0,1],y=[1,0])
        requires 0<=x[0] ensures result.0==true ==> (x>=y && result.1==x-y)
        ensures result.0==false ==> (exists i in 0..1 => x<y) && result.1==0
        {if x>=y {return (true,x-y);} else {return (false,0);}}";
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
    for (input, expect) in [
        ([0, 1, 1, 0], (true, vec![u64::MAX, 0])),
        ([1, 0, 0, 1], (false, vec![0, 0])),
        ([1, 1, 2, 1], (false, vec![0, 0])),
    ] {
        assert_eq!(native::interpret(&f, &input).unwrap(), expect);
        assert_eq!(circuit.observe(&input).unwrap(), expect);
    }
}

#[test]
fn borrow_evidence_skips_unrelated_bounds_and_preserves_operand_order() {
    use column::{Atom::{Const, Param, Temp}, Node::Limb, Op::{Add, Sub}, cleared_borrow};
    let (x,y,carry) = (Param(1),Param(3),Temp(0));
    let row = |op,x,y,carry,high| Limb { op,x,y,carry,high };
    let rows = [
        row(Sub,Param(0),Param(2),Const(0),true),
        row(Add,x,y,carry,true), row(Sub,x,y,carry,false),
        row(Sub,y,x,carry,true), row(Sub,x,y,Const(0),true),
        row(Sub,x,y,carry,true),
    ];
    let mut bounds = vec![
        (Param(5),Const(0)), (Temp(usize::MAX),Const(0)),
        (Temp(5),Param(0)), (Temp(5),Const(u64::MAX)),
    ];
    for i in 0..5 {
        bounds.push((Temp(i),Const(0)));
    }
    assert!(!cleared_borrow(&rows,&bounds,x,y,carry));
    bounds.push((Temp(5),Const(0)));
    assert!(!cleared_borrow(&rows[..5],&bounds,x,y,carry));
    assert!(cleared_borrow(&rows,&bounds,x,y,carry));
    assert!(cleared_borrow(&rows,&bounds[bounds.len()-1..],x,y,carry));
    assert!(!cleared_borrow(&rows,&bounds[bounds.len()-1..],y,x,carry));
}

#[test]
fn grammar_only_finishes_after_the_last_header_word() {
    let rules = front::parse(include_str!("../bootstrap/vocabulary.omega")).unwrap();
    assert_eq!(native::render(&rules, true), include_str!("../src/generated_vocabulary.rs"));
    for (fragment, offset, last, len, action) in [
        (0, 60, 20, 2, 2), (1, 82, 21, 1, 2), (2, 57, 33, 8, 2), (3, 15, 3, 7, 3),
    ] {
        let next = |mark, byte| {
            column::generated_vocabulary::omega_dictionary([fragment, offset, mark, byte, len]).1
        };
        assert_eq!(next(last, 0)[6], action);
        assert_eq!(next(last, b' ' as u64)[6], 2);
        if fragment != 1 {
            assert_eq!(next(last - 1, 0)[6], 0);
            assert_eq!(next(last + 1, 0)[6], 0);
        }
    }
}

#[test]
fn expression_scope_reports_the_first_bad_fold_value_before_the_delimiter() {
    let source = |tail: &str| format!(
        "fn last(x:U64)->Nat[6] witness(x=0) requires x<=1 ensures result==63
         {{return fold(i in {tail};}}"
    );
    for (tail, expected) in [
        ("0..3,s:Nat[8]=256=s+1)", "TYPE_ERROR: fold initial state"),
        ("0..3,s:Nat[8]=0=>[i]}", "TYPE_ERROR: fold state at iteration 0"),
        ("0..3,s:Nat[8]=0=>256)", "TYPE_ERROR: fold state at iteration 0"),
        ("0..3,s:Nat[1]=0=>i)", "TYPE_ERROR: fold state at iteration 2"),
        ("0..64,s:Nat[5]=0=>i)", "TYPE_ERROR: fold state at iteration 32"),
        ("0..3,s:Nat[8]=0=>i]", "PARSE_ERROR: expected ), got \"]\""),
    ] {
        assert_eq!(front::parse(&source(tail)).unwrap_err(), expected, "{tail}");
    }
    let f = front::parse(&source("0..64,s:Nat[6]=0=>i)")).unwrap().remove(0);
    proof::validate(&f).unwrap();
    assert_eq!(native::interpret(&f, &[0]).unwrap(), (true, vec![63]));
}

#[test]
fn expression_scope_restores_outer_width_and_reuses_both_projections() {
    let src = "fn width(p:Reg[2,8],k:Nat[8])->Reg[2] witness(p=[5,0],k=1)
        requires k<=1 ensures result==[select(k==0,256,257),select(k==0,257,256)]
        {let a=fold(i in 0..2,s:Nat[8]=p[k]=>p[i]); return select(k==0,[256,257],[257,256]);}";
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let circuit = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&circuit.ocirc, &circuit.witness, &circuit.lrat).unwrap();
    for k in 0..=1 {
        let input = [255, 0, k];
        let expected = (true, vec![256 + k, 257 - k]);
        assert_eq!(native::interpret(&f, &input).unwrap(), expected);
        assert_eq!(circuit.observe(&input).unwrap(), expected);
    }
    assert!(circuit.observe(&[0, 1, 2]).is_err());
    let swapped = src.replace("return select(k==0,[256,257],[257,256])",
                              "return select(k==0,[257,256],[256,257])");
    assert!(proof::validate(&front::parse(&swapped).unwrap()[0]).is_err());
}

#[test]
fn selection_only_retries_a_scalar_under_the_original_success_contract() {
    use column::{Atom::*, Intern, Node::Select, WordCache, Value};
    let v = |a| Value { reg:false, bits:8, lanes:vec![a] };
    let (x,y,on,off)=(v(Param(0)),v(Const(7)),v(Const(2)),v(Const(4)));
    let cond = column::pair(&x,&y,8).unwrap();
    let out = column::pair(&on,&off,8).unwrap();
    let mut nodes = Vec::new();
    let mut idx = column::node_index();
    for (i, node) in [
        Select { left:Param(0),right:Const(7),yes:Const(1),no:Const(0) },
        Select { left:Const(1),right:Temp(0),yes:Const(2),no:Const(4) },
        Select { left:Param(0),right:Const(7),yes:Const(2),no:Const(4) },
    ].into_iter().enumerate() {
        assert_eq!(idx.record(&mut nodes,node,0,0,&mut WordCache::Off),Intern::Append(i));
        for mode in 0..=4 {
            for n in [nodes.len()-1,nodes.len()] {
                let mut views = column::projections();
                let eligible = (mode==2 || mode==3) && n==nodes.len();
                let (hit,retry) = cond.selection(&out,false,mode,n,nodes.len(),&idx,&mut views);
                assert_eq!(hit, (eligible && i==1).then(||vec![Temp(1)]));
                assert_eq!(retry, eligible && i==2);
                assert_eq!(views.get(Temp(2)), (eligible && i==2).then_some(Temp(1)));
            }
        }
    }
}

#[test]
fn nested_selection_uses_the_equivalent_scalar_only_for_its_own_lane() {
    let source = r#"fn nested(n:Nat[1])->Nat[8] witness(n=1) requires n<=1
        ensures result==select(select(n==1,3,4)<=3,7,8)
    {
        let direct = select(n==1,3,4);
        let grouped = select(n==1,[3,5],[4,6]);
        return select(grouped[0]<=3,7,8);
    }"#;
    let f = front::parse(source).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let cert = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
    for (n, value) in [(0, 8), (1, 7)] {
        let expected = (true, vec![value]);
        assert_eq!(native::interpret(&f, &[n]).unwrap(), expected);
        assert_eq!(cert.observe(&[n]).unwrap(), expected);
    }
    let other = source.replace("grouped[0]", "grouped[1]");
    assert_eq!(front::parse(&other).and_then(|fs| proof::validate(&fs[0])).unwrap_err(),
               "PROOF_GAP: unsupported contract or unmatched expression");
}

#[test]
fn selection_register_combines_a_shared_first_lane_and_a_direct_second_lane() {
    let src = r#"fn mixed(x:Nat[4]) -> Reg[2,4]
        witness(x=7) requires x<=15
        ensures result == select(x<=7,[2,3],[4,5])
    {
        let shared = select(x<=7,[2,6],[4,7]);
        return [shared[0],select(x<=7,3,5)];
    }"#;
    let f = front::parse(src).unwrap().remove(0);
    proof::validate(&f).unwrap();
    let cert = finite::encode(&f).unwrap();
    omegamm0_core::verify_finite(&cert.ocirc, &cert.witness, &cert.lrat).unwrap();
    for x in 0..=15 {
        let expected = (true, if x <= 7 { vec![2,3] } else { vec![4,5] });
        assert_eq!(native::interpret(&f, &[x]).unwrap(), expected);
        assert_eq!(cert.observe(&[x]).unwrap(), expected);
    }
    let wrong = front::parse(&src.replace("shared[0]", "shared[1]")).unwrap().remove(0);
    assert_eq!(native::interpret(&wrong, &[7]).unwrap(), (true, vec![6,3]));
    assert!(proof::validate(&wrong).is_err());
}

#[test]
fn selection_resumes_after_a_missing_flag_but_stops_on_a_missing_lane() {
    use column::{Atom::*, Intern, Node::Select, Value, WordCache};

    let scalar = |a| Value { reg: false, bits: 8, lanes: vec![a] };
    let (x, bound) = (scalar(Param(0)), scalar(Const(7)));
    let cond = column::pair(&x, &bound, 8).unwrap();
    let a = Value { reg: true, bits: 8, lanes: vec![Const(2), Const(3), Const(4)] };
    let b = Value { reg: true, bits: 8, lanes: vec![Const(5), Const(6), Const(7)] };
    let out = column::pair(&a, &b, 8).unwrap();
    // A flag can be absent with any subset of direct lanes. With a flag,
    // each lane can independently have a shared node, a direct node or both.
    for with_flag in [false, true] {
        for mask in 0..if with_flag { 64 } else { 8 } {
            let mut idx = column::node_index();
            let mut nodes = Vec::new();
            let mut insert = |left, right, yes, no| {
                let n = Select { left, right, yes, no };
                let slot = nodes.len();
                assert_eq!(idx.record(&mut nodes, n, 0, 0, &mut WordCache::Off), Intern::Append(slot));
                Temp(slot)
            };
            let flag = with_flag.then(|| insert(Param(0), Const(7), Const(1), Const(0)));
            let mut available = Vec::new();
            for i in 0..3 {
                let (yes, no) = (a.lanes[i], b.lanes[i]);
                let direct = (mask & (1 << i) != 0).then(|| insert(Param(0), Const(7), yes, no));
                let shared = (mask & (8 << i) != 0).then(|| insert(Const(1), flag.unwrap(), yes, no));
                available.push((shared, direct));
            }
            let mut views = column::projections();
            let got = cond.selection(&out, false, 3, nodes.len(), nodes.len(), &idx, &mut views);
            let expected: Option<Vec<_>> = available.iter().map(|&(shared, direct)| shared.or(direct)).collect();
            assert_eq!(got, (expected, false), "flag {with_flag}, mask {mask}");
            let missing = available.iter().position(|p| *p == (None, None)).unwrap_or(3);
            for (i, &(shared, direct)) in available.iter().enumerate() {
                if let (Some(s), Some(d)) = (shared, direct) {
                    assert_eq!(views.get(s), (i < missing).then_some(d));
                    assert_eq!(views.get(d), (i < missing).then_some(s));
                }
            }
        }
    }
}

#[test]
fn generated_commits_keep_the_original_table_until_admission() {
    use column::{publication, receipt_slots, witness_step};
    for fresh in [false,true] {
        assert_eq!(publication(false,fresh,false,false),0);
        assert_eq!(publication(true,fresh,false,false),1);
        assert_eq!(publication(true,fresh,true,false),2);
        assert_eq!(publication(true,fresh,true,true),if fresh { 3 } else { 4 });
    }
    assert_eq!(witness_step(3,0,0,false),(0,0));
    assert_eq!(witness_step(3,2,2,true),(1,0));
    assert_eq!(witness_step(3,4,4,true),(1,0));
    assert_eq!(witness_step(3,3,3,true),(2,2));
    assert_eq!(witness_step(3,3,2,false),(3,1));
    assert_eq!(witness_step(3,3,1,true),(2,0));
    assert_eq!(witness_step(3,3,0,false),(0,0));
    assert_eq!(receipt_slots(0,2),Some((2,0,Some(1))));
    assert_eq!(receipt_slots(4,1),Some((5,4,None)));
    assert_eq!(receipt_slots(4,2),None);
    assert_eq!(receipt_slots(5,0),None);
    assert_eq!(receipt_slots(5,1),None);
}
