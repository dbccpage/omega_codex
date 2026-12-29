use checks_g07::check_admission_replay::{
    receive_boundary_frame, run, run_lean_driver, run_walk, BoundaryReceipt,
};
use checks_g09::admission_replay_checks::step;
use checks_g09::pyjson::{parse, J};

enum PresentedEvent<'a> {
    Supply(BoundaryReceipt),
    Move(&'a J),
}

fn receive_event(frame: &[u8]) -> Option<PresentedEvent<'_>> {
    receive_boundary_frame(frame).map(PresentedEvent::Supply)
}

fn replay<'a>(
    initial: &J,
    events: impl IntoIterator<Item = PresentedEvent<'a>>,
) -> Option<J> {
    let mut state = initial.clone();
    for event in events {
        match event {
            PresentedEvent::Supply(BoundaryReceipt::Mark) => {}
            PresentedEvent::Move(item) => state = step(&state, item).expect("well-formed fixture")?,
        }
    }
    Some(state)
}

const LEAN_CENSUS: &str = r#"
import WitnessedDifference.BoundaryReceipt

open WitnessedDifference.BoundaryReceipt

def classify (frame : List UInt8) : Char :=
  match receiveEvent frame with
  | none => '0'
  | some (.supply token) => if token = "<>" then '1' else '2'
  | some (.move _) => '2'

def main : IO Unit := do
  let bytes := (List.range 256).map UInt8.ofNat
  let frames := [[]] ++ bytes.map (fun b => [b]) ++
    bytes.flatMap (fun a => bytes.map (fun b => [a, b]))
  let longer : List (List UInt8) :=
    [[0x3C, 0x3E, 0x20], [0x3C, 0x3E, 0], [0x3C, 0x3E, 0x0A],
      [0x3C, 0x3E, 0x3C, 0x3E], [0x20, 0x3C, 0x3E]]
  IO.println (String.ofList ((frames ++ longer).map classify))
"#;

#[test]
fn every_short_frame_matches_lean_and_the_literal_oracle() {
    let build = run(&["lake", "build", "+WitnessedDifference.BoundaryReceipt:olean"])
        .expect("build boundary receipt");
    assert_eq!(build.code, Some(0), "{}{}", build.stdout, build.stderr);
    let lean = run_lean_driver(LEAN_CENSUS).expect("run Lean byte census");
    let mut lean_bytes = lean.trim_end().bytes();
    let mut counts = [0; 3];
    let mut accepted = 0;
    let mut check = |frame: &[u8]| {
        let receipt = receive_boundary_frame(frame);
        let expected = (frame == b"<>").then_some("<>");
        assert_eq!(receipt.map(BoundaryReceipt::literal), expected, "{frame:?}");
        let actual = if receipt.is_some() { b'1' } else { b'0' };
        assert_eq!(lean_bytes.next(), Some(actual), "Lean differs on {frame:?}");
        accepted += usize::from(receipt.is_some());
    };
    check(&[]);
    counts[0] += 1;
    for a in u8::MIN..=u8::MAX {
        check(&[a]);
        counts[1] += 1;
    }
    for a in u8::MIN..=u8::MAX {
        for b in u8::MIN..=u8::MAX {
            check(&[a, b]);
            counts[2] += 1;
        }
    }
    for frame in [b"<> ".as_slice(), b"<>\0", b"<>\n", b"<><>", b" <>"] {
        check(frame);
    }
    assert_eq!(lean_bytes.next(), None);
    assert_eq!(counts, [1, 256, 65_536]);
    assert_eq!(counts.iter().sum::<usize>(), 65_793);
    assert_eq!(accepted, 1);
    println!("65,793 short frames and five longer controls compared individually with Lean");
}

#[test]
fn receipt_preserves_each_replay_fixture_including_refusals() {
    let build = run(&["lake", "build", "AdmissionReplay"]).expect("build replay fixtures");
    assert_eq!(build.code, Some(0), "{}{}", build.stdout, build.stderr);
    let walk = run_walk().expect("run the existing Lean fixture driver");
    let fixtures = parse(&walk).expect("fixture JSON");
    let mut accepted = 0;
    let mut refused = 0;

    let bounded = fixtures.get("bounded").and_then(J::as_arr).unwrap();
    let named = fixtures.get("fixtures").and_then(J::as_arr).unwrap();
    for row in bounded.iter().chain(named) {
        let initial = row.get("initial").unwrap();
        let events = row.get("events").and_then(J::as_arr).unwrap();
        let moves = || events.iter().map(PresentedEvent::Move);
        let with_receipt = receive_event(b"<>").into_iter().chain(moves());
        assert_eq!(replay(initial, receive_event(b"<>")), Some(initial.clone()));
        let expected = row.get("result").unwrap();
        let expected = if expected == &J::Null { None } else { Some(expected.clone()) };
        assert_eq!(replay(initial, moves()), expected);
        assert_eq!(replay(initial, with_receipt), expected);
    }
    for row in bounded {
        if row.get("result") == Some(&J::Null) {
            refused += 1;
        } else {
            accepted += 1;
        }
    }
    assert_eq!((bounded.len(), named.len(), accepted, refused), (365, 13, 97, 268));
    println!("365 bounded suffixes and 13 named fixtures checked, including 268 bounded refusals");
}
