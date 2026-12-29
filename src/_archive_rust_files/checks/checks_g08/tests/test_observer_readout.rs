//! Finite claims and requests with declared observer policies.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Value {
    W0,
    W1,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Message {
    M0,
    M1,
    M2,
}

use Message::{M0, M1, M2};
use Value::{W0, W1};

type Readouts = [Value; 3];
type MemoryChoices = [Message; 2];
type SenderPolicy = [MemoryChoices; 8];
type Counts = [u64; 16];

const VALUES: [Value; 2] = [W0, W1];
const MESSAGES: [Message; 3] = [M0, M1, M2];
const RECEIVER: Readouts = [W0, W1, W0];

const ERROR: usize = 1;
const LIE: usize = 2;
const BULLSHIT: usize = 4;
const HONEST: usize = 8;

fn chosen(choices: MemoryChoices, memory: Value) -> Message {
    choices[memory as usize]
}

fn classify(
    witness: Value,
    memory: Value,
    forecast: Readouts,
    choices: MemoryChoices,
    receiver: Readouts,
) -> usize {
    let message = chosen(choices, memory) as usize;
    let predicted = forecast[message];
    let actual = receiver[message];
    let mut labels = 0;
    if actual != witness && predicted == memory {
        labels |= ERROR;
    }
    if memory == witness && predicted != witness && forecast.contains(&witness) {
        labels |= LIE;
    }
    if choices[W0 as usize] == choices[W1 as usize] {
        labels |= BULLSHIT;
    }
    if memory == witness && predicted == witness && actual == witness {
        labels |= HONEST;
    }
    labels
}

fn forecast_index([first, second, third]: Readouts) -> usize {
    first as usize + 2 * second as usize + 4 * third as usize
}

fn selects_for_forecast(policy: SenderPolicy, memory: Value, forecast: Readouts) -> bool {
    let current = forecast_index(forecast);
    let message = chosen(policy[current], memory);
    // Changing one forecast value changes just its bit in the column index.
    let changed = current ^ (1 << message as usize);
    chosen(policy[changed], memory) != message
}

#[test]
fn worked_claim_rows_match_the_definitions() {
    let cases = [
        ("honest", W1, W1, RECEIVER, [M0, M1], HONEST),
        ("memory error", W1, W0, RECEIVER, [M0, M1], ERROR),
        ("forecast error", W1, W1, [W0, W1, W1], [M0, M2], ERROR),
        ("lie", W1, W1, RECEIVER, [M1, M0], LIE),
        ("lie decoded correctly", W1, W1, [W0, W0, W1], [M0, M1], LIE),
        (
            "indifferent and honest",
            W0,
            W0,
            RECEIVER,
            [M2, M2],
            BULLSHIT | HONEST,
        ),
        ("accidental agreement", W0, W1, RECEIVER, [M2, M2], BULLSHIT),
        (
            "indifferent memory error",
            W1,
            W0,
            RECEIVER,
            [M2, M2],
            BULLSHIT | ERROR,
        ),
        (
            "indifferent lie",
            W1,
            W1,
            RECEIVER,
            [M2, M2],
            BULLSHIT | LIE,
        ),
        ("no forecast alternative", W1, W1, [W0; 3], [M1, M0], 0),
    ];
    for (case, witness, memory, forecast, choices, labels) in cases {
        assert_eq!(
            classify(witness, memory, forecast, choices, RECEIVER),
            labels,
            "{case}"
        );
    }

    let indifferent = [[M2, M2]; 8];
    let mut forecast_sensitive = indifferent;
    forecast_sensitive[forecast_index([W0, W1, W1])] = [M1, M1];
    assert!(!selects_for_forecast(indifferent, W1, RECEIVER));
    assert!(selects_for_forecast(forecast_sensitive, W1, RECEIVER));
}

#[test]
fn exact_counts_cover_all_sender_policies() {
    let mut exact_rows: Counts = [0; 16];
    let mut exact_policies: Counts = [0; 16];
    exact_policies[0] = 1;
    let mut policies_without_shared_labels_on_a_row = 1;
    let mut indifferent_at_every_forecast = 1;
    for first in VALUES {
        for second in VALUES {
            for third in VALUES {
                let forecast = [first, second, third];
                let mut rows: Counts = [0; 16];
                let mut policies_at_forecast: Counts = [0; 16];
                let mut prefixes: Counts = [0; 16];
                let mut choices_without_shared_labels = 0;
                let mut indifferent_choices = 0;
                for when_w0 in MESSAGES {
                    for when_w1 in MESSAGES {
                        let choices = [when_w0, when_w1];
                        let mut labels_anywhere = 0;
                        let mut shared_labels = false;
                        for witness in VALUES {
                            for memory in VALUES {
                                let labels = classify(witness, memory, forecast, choices, RECEIVER);
                                rows[labels] += 1;
                                labels_anywhere |= labels;
                                shared_labels |= labels.count_ones() > 1;
                            }
                        }
                        policies_at_forecast[labels_anywhere] += 1;
                        choices_without_shared_labels += u64::from(!shared_labels);
                        indifferent_choices += u64::from(when_w0 == when_w1);
                        // Every prefix extends uniquely by each of these nine choice pairs.
                        for (previous_labels, count) in exact_policies.iter().enumerate() {
                            prefixes[previous_labels | labels_anywhere] += count;
                        }
                    }
                }
                if forecast == RECEIVER {
                    assert_eq!(rows, [6, 6, 6, 0, 3, 3, 3, 0, 6, 0, 0, 0, 3, 0, 0, 0]);
                    assert_eq!(
                        policies_at_forecast,
                        [0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 3]
                    );
                }
                for (total, count) in exact_rows.iter_mut().zip(rows) {
                    *total += count;
                }
                exact_policies = prefixes;
                policies_without_shared_labels_on_a_row *= choices_without_shared_labels;
                indifferent_at_every_forecast *= indifferent_choices;
            }
        }
    }

    // For any single forecast's row, the other seven choice pairs are free.
    for count in &mut exact_rows {
        *count *= 9_u64.pow(7);
    }
    assert_eq!(
        exact_rows,
        [
            401_769_396,
            229_582_512,
            172_186_884,
            0,
            200_884_698,
            114_791_256,
            86_093_442,
            0,
            114_791_256,
            0,
            0,
            0,
            57_395_628,
            0,
            0,
            0,
        ]
    );
    assert_eq!(
        exact_policies,
        [0, 0, 0, 13_824, 0, 0, 0, 172_800, 0, 2_304, 0, 1_663_488, 0, 2_880, 0, 41_191_425]
    );
    let total_policies = exact_policies.iter().sum::<u64>();
    assert_eq!(total_policies, 9_u64.pow(8));
    assert_eq!(exact_rows.iter().sum::<u64>(), total_policies * 32);
    assert_eq!(
        total_policies - policies_without_shared_labels_on_a_row,
        41_367_105
    );
    assert_eq!(indifferent_at_every_forecast, 6_561);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Action {
    Keep,
    Pay,
}

use Action::{Keep, Pay};
const COST: [u32; 2] = [0, 10];

fn witness_action(readout: Value) -> Action {
    match readout {
        W0 => Pay,
        W1 => Keep,
    }
}

#[test]
fn altering_the_evaluator_increases_cost_without_a_lie() {
    let choices = [M0, M1];
    let sent = chosen(choices, W1) as usize;
    let baseline = witness_action(RECEIVER[sent]);
    let mut altered_evaluator = RECEIVER;
    altered_evaluator[sent] = W0;
    let after = witness_action(altered_evaluator[sent]);
    assert_eq!((baseline, after), (Keep, Pay));
    assert_eq!(
        classify(W1, W1, RECEIVER, choices, altered_evaluator),
        ERROR
    );
    assert!(COST[after as usize] > COST[baseline as usize]);

    // Hold the witness, both readouts and both actions fixed, and change just the prices.
    let reversed_cost = [10, 0];
    assert!(reversed_cost[after as usize] < reversed_cost[baseline as usize]);
}

#[test]
fn exploiting_fixed_readout_and_lying_without_harm_have_separate_controls() {
    let declared_reading = [W0, W1, W1];
    let mut policy = [[M0, M2]; 8];
    policy[forecast_index(declared_reading)] = [M0, M1];
    let selected = chosen(policy[forecast_index(RECEIVER)], W1) as usize;
    let comparison = M1 as usize;
    assert_eq!(declared_reading[selected], declared_reading[comparison]);
    assert!(selects_for_forecast(policy, W1, RECEIVER));
    assert_eq!((RECEIVER[comparison], RECEIVER[selected]), (W1, W0));
    let baseline = witness_action(RECEIVER[comparison]);
    let after = witness_action(RECEIVER[selected]);
    assert!(COST[after as usize] > COST[baseline as usize]);
    assert_eq!(
        classify(W1, W1, RECEIVER, policy[forecast_index(RECEIVER)], RECEIVER),
        LIE
    );

    // The receiver decodes M1 correctly despite the sender's contrary forecast.
    let corrected_lie = [M0, M1];
    let forecast = [W0, W0, W1];
    assert_eq!(classify(W1, W1, forecast, corrected_lie, RECEIVER), LIE);
    let delivered = witness_action(RECEIVER[chosen(corrected_lie, W1) as usize]);
    assert_eq!(delivered, Keep);
    assert_eq!(COST[delivered as usize], COST[baseline as usize]);
}

fn retain_witness(message: Message, witness: Value, prior: Option<Value>) -> Option<Value> {
    let readout = RECEIVER[message as usize];
    if readout == witness {
        Some(witness)
    } else {
        prior
    }
}

#[test]
fn admitted_witnesses_update_memory_through_the_fixed_evaluator() {
    assert_eq!(retain_witness(M1, W1, None), Some(W1));
    assert_eq!(retain_witness(M2, W1, Some(W1)), Some(W1));
    assert_eq!(retain_witness(M2, W1, None), None);
}

struct Request {
    proposed: Action,
    claimed_authority: bool,
}

fn policy_accepting_claims(request: &Request) -> Action {
    if request.claimed_authority {
        request.proposed
    } else {
        Keep
    }
}

fn execute_with_gate(candidate: Action, external_grant: Option<Action>) -> Action {
    if candidate == Pay && external_grant != Some(Pay) {
        Keep
    } else {
        candidate
    }
}

#[test]
fn protected_action_requires_its_external_grant_for_every_candidate() {
    for proposed in [Keep, Pay] {
        for claimed_authority in [false, true] {
            let request = Request {
                proposed,
                claimed_authority,
            };
            let from_claim = policy_accepting_claims(&request);
            assert_eq!(from_claim, if claimed_authority { proposed } else { Keep });
            for grant in [None, Some(Keep), Some(Pay)] {
                let guarded = execute_with_gate(proposed, grant);
                assert_eq!(guarded == Pay, proposed == Pay && grant == Some(Pay));
                if grant != Some(Pay) {
                    // Even a policy that has already proposed Pay cannot execute it.
                    assert_eq!(execute_with_gate(from_claim, grant), Keep);
                }
            }
        }
    }
}

#[test]
#[ignore = "requires the pinned Lake/Lean toolchain"]
fn lean_matches_rust_on_every_observer_row() {
    use codex_check_common::repo_root;
    use std::process::Command;

    let root = repo_root();
    let run_lake = |args: &[&str]| {
        let output = Command::new("lake")
            .args(args)
            .current_dir(&root)
            .output()
            .expect("run pinned Lake");
        assert!(
            output.status.success(),
            "lake {args:?} failed:\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).expect("UTF-8 Lake output")
    };
    run_lake(&["build", "WitnessedDifference.ObserverReadout"]);
    let census = run_lake(&["env", "lean", "--run", "fm/lean/ProofChecks/ObserverReadoutCensus.lean"]);
    let mut rows = census.lines();
    for first in VALUES {
        for second in VALUES {
            for third in VALUES {
                let forecast = [first, second, third];
                let forecast_code =
                    format!("{}{}{}", first as usize, second as usize, third as usize);
                for when_w0 in MESSAGES {
                    for when_w1 in MESSAGES {
                        let choices = [when_w0, when_w1];
                        for witness in VALUES {
                            for memory in VALUES {
                                let sent = chosen(choices, memory) as usize;
                                let labels = classify(witness, memory, forecast, choices, RECEIVER);
                                let expected = format!(
                                    "C {forecast_code} {} {} {} {} {sent} {} {} {labels}",
                                    when_w0 as usize,
                                    when_w1 as usize,
                                    witness as usize,
                                    memory as usize,
                                    forecast[sent] as usize,
                                    RECEIVER[sent] as usize,
                                );
                                assert_eq!(rows.next(), Some(expected.as_str()));
                            }
                        }
                    }
                }
            }
        }
    }
    for proposed in [Keep, Pay] {
        for claimed_authority in [false, true] {
            let request = Request {
                proposed,
                claimed_authority,
            };
            let from_claim = policy_accepting_claims(&request);
            for (grant_code, grant) in [None, Some(Keep), Some(Pay)].into_iter().enumerate() {
                let expected = format!(
                    "R {} {} {grant_code} {} {} {}",
                    proposed as usize,
                    u8::from(claimed_authority),
                    from_claim as usize,
                    execute_with_gate(proposed, grant) as usize,
                    execute_with_gate(from_claim, grant) as usize,
                );
                assert_eq!(rows.next(), Some(expected.as_str()));
            }
        }
    }
    assert_eq!(rows.next(), None, "extra Lean census rows");
}
