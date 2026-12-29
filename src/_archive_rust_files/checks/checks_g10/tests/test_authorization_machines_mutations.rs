//! Statement mutations of AuthorizationMachines that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests. The
//! module imports nothing beyond Lean core.
//!
//! Ported from `tests/test_authorization_machines_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["lean4/Computation/AuthorizationMachines.lean"],
    mutant_file: "AuthorizationMachinesMutant.lean",
    lake_build: None,
    timeout: Timeout::Env { var: "OMEGA_MUTATION_TIMEOUT", default: 600 },
    mutations: &[
        Mutation {
            label: "M1_step_halted_iff_stuck",
            source: 0,
            old: "    step machine configuration = .halted ↔ DeclaredHalt machine configuration := by",
            new: "    step machine configuration = .stuck ↔ DeclaredHalt machine configuration := by",
        },
        Mutation {
            label: "M2_execute_zero_fuel_swaps_halt",
            source: 0,
            old: "    | true => .halted\n    | false => .fuelExhausted configuration",
            new: "    | true => .fuelExhausted configuration\n    | false => .halted",
        },
        Mutation {
            label: "M3_decoder_swaps_symbols",
            source: 0,
            old: "            some (Rule.mk state scanned nextState written move :: rules)",
            new: "            some (Rule.mk state written nextState scanned move :: rules)",
        },
        Mutation {
            label: "M4_decoder_accepts_truncated_frame",
            source: 0,
            old: "move :: rules)\n  | _ => none",
            new: "move :: rules)\n  | _ => some []",
        },
        Mutation {
            label: "M5_move_decoder_accepts_tag_3",
            source: 0,
            old: "  | 2 => some .stay\n  | _ => none",
            new: "  | 2 => some .stay\n  | 3 => some .stay\n  | _ => none",
        },
        Mutation {
            label: "M6_policy_leave_all_open_accepts",
            source: 0,
            old: "def leaveAllOpen : TerminalPolicy where\n  decide := fun _ => false",
            new: "def leaveAllOpen : TerminalPolicy where\n  decide := fun _ => true",
        },
        Mutation {
            label: "M7_content_contract_accepts_marked",
            source: 0,
            old: "  | .marked => false\n\nstructure TerminalPolicy",
            new: "  | .marked => true\n\nstructure TerminalPolicy",
        },
        Mutation {
            label: "M8_transition_marked_stays_marked",
            source: 0,
            old: "  | .runningMarked => { outcome := .advance, next := .runningBlank }",
            new: "  | .runningMarked => { outcome := .advance, next := .runningMarked }",
        },
        Mutation {
            label: "M9_transition_halted_marked_reports_halt",
            source: 0,
            old: "  | .haltedMarked => { outcome := .stay, next := .haltedBlank }",
            new: "  | .haltedMarked => { outcome := .halt, next := .haltedBlank }",
        },
        Mutation {
            label: "M10_replay_skips_binding_check",
            source: 0,
            old: "  if observed = receipt.boundSubmission then",
            new: "  if True then",
        },
        Mutation {
            label: "M11_binding_reads_self_pass",
            source: 0,
            old: "    (submission.claimedContractVersion == root.contractVersion)\n",
            new: "    (submission.claimedContractVersion == root.contractVersion) && !submission.selfPass\n",
        },
        Mutation {
            label: "M12_execute_halted_weakens_hypothesis",
            source: 0,
            old: "    (halted : DeclaredHalt machine configuration) :\n    execute machine fuel configuration = .halted := by",
            new: "    (halted : True) :\n    execute machine fuel configuration = .halted := by",
        },
        Mutation {
            label: "M13_encoded_length_off_by_one",
            source: 0,
            old: "    (encodeMachine machine).length = 5 * machine.rules.length + 1 := by",
            new: "    (encodeMachine machine).length = 5 * machine.rules.length := by",
        },
    ],
};

#[test]
fn anchors_are_unique() {
    mutations::assert_anchors(&SUITE);
}

#[test]
fn original_compiles() {
    mutations::assert_originals_compile(&SUITE);
}

#[test]
fn mutations_fail_to_compile() {
    mutations::assert_mutations_fail(&SUITE);
}
