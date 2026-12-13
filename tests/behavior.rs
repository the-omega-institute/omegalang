#[rustfmt::skip]
#[path="../src/column.rs"]
mod column;
#[path = "../src/front.rs"]
mod front;
#[path = "../src/limits.rs"]
mod limits;
#[path = "../src/native.rs"]
mod native;
#[path = "../src/proof.rs"]
mod proof;
type Result<T> = std::result::Result<T, String>;
const FIRE: &str = include_str!("../examples/fire.omega");
const ADD: &str = include_str!("../examples/workspace.omega");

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
    for k in 0..1000 {
        let args = native::sample(f, k, &mut seed).unwrap();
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
        ("x=1", "x=101", "VACUOUS_PRECONDITION"),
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
    for a in 0..=1 {
        for b in 0..=1 {
            for c in 0..=1 {
                for op in [front::Op::Add, front::Op::Sub] {
                    let (carry, digit) = column::column(op == front::Op::Sub, a, b, c);
                    let n = match op {
                        front::Op::Add => (a + b + c) as i64,
                        front::Op::Sub => a as i64 - b as i64 - c as i64,
                    };
                    assert_eq!((carry, digit), (!(0..2).contains(&n), (n & 1) as u64));
                }
            }
        }
    }
}

// Verify the source used in the executable against the compiler's projection.
// Proof attributes and the standalone stdin driver are outside the generated functions.
#[test]
fn compiler_links_the_generated_functions() {
    let src = include_str!("../bootstrap/column.omega");
    let generated = native::source(&front::parse(src).unwrap());
    let linked = include_str!("../src/column.rs");
    let mut count = 0;
    for function in generated
        .split("\n\n")
        .take_while(|part| !part.starts_with("fn main()"))
    {
        let (_, body) = function.split_once("pub fn ").expect("generated function");
        assert!(linked.contains(&format!("pub fn {body}")));
        count += 1;
    }
    assert_eq!(count, 2);
}
