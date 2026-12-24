//! Terminal + disposition gate.
//!
//! Ownership during migration (temporary duplication, named): three
//! copies of this gate currently exist — this module (authoritative for
//! `_v0` consumers), `experiments/nvidia/omega_engine/gate/src/lib.rs`
//! (the gate crate the Python shell was built against), and
//! `experiments/nvidia/omega_engine/gate.py` (authoritative for the
//! Python shell's own records, including the `diagnostic_or_inconclusive`
//! reason string its controller consumes). This is not a single-owner
//! move; retirement of the experiments copies is owed when the Python
//! shell thins to an adapter over `_v0`. Until then, semantic changes
//! here must be reconciled against the Python copies deliberately, not
//! assumed to propagate.
//!
//! AuthorityEffect: None. Inputs are host-derived only; assertion-only
//! rejects are not an input and cannot move the result. Precedence:
//! effective obstruction > budget exhaustion > stall > host PASS >
//! non-PASS harness verdict. Budget exhaustion is never VERIFIED.
//!
//! The input domain is 4 verdicts x 2^3 booleans = 32 combinations.
//! (An earlier `diagnostic` boolean was removed: no consumer read it and
//! it changed no output, so carrying it overstated the interface. The
//! Python copies still accept it; see ownership note above.)
//!
//! The terminal is a projection: Fail / Inconclusive / absent verdicts
//! share `DiagnosticOnly` + Reject, because disposition does not
//! distinguish them. The distinction is retained in the record via
//! `GateOutput::harness_verdict` and distinct reason strings, so the
//! projection forgets only what disposition does not use.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HarnessVerdict {
    Pass,
    Fail,
    Inconclusive,
    None,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Terminal {
    Verified,
    OpenObstruction,
    DiagnosticOnly,
    Stalled,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Disposition {
    Accept,
    Reject,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GateInput {
    pub harness_verdict: HarnessVerdict,
    pub effective_reject: bool,
    pub budget_exhausted: bool,
    pub stalled: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GateOutput {
    pub terminal: Terminal,
    pub reason: &'static str,
    /// The harness verdict as supplied, retained so the terminal
    /// projection does not erase Fail vs Inconclusive vs absent.
    pub harness_verdict: HarnessVerdict,
    pub host_disposition: Disposition,
    pub authority_effect: Option<()>,
}

pub fn gate(input: GateInput) -> GateOutput {
    let (terminal, reason) = if input.effective_reject {
        (Terminal::OpenObstruction, "effective_counter_witness")
    } else if input.budget_exhausted {
        (Terminal::Stalled, "budget_exhausted")
    } else if input.stalled {
        (Terminal::Stalled, "stall_rule")
    } else {
        match input.harness_verdict {
            HarnessVerdict::Pass => (Terminal::Verified, "host_pass_no_effective_reject"),
            HarnessVerdict::Fail => (Terminal::DiagnosticOnly, "harness_fail"),
            HarnessVerdict::Inconclusive => (Terminal::DiagnosticOnly, "harness_inconclusive"),
            HarnessVerdict::None => (Terminal::DiagnosticOnly, "harness_absent"),
        }
    };
    GateOutput {
        terminal,
        reason,
        harness_verdict: input.harness_verdict,
        host_disposition: if terminal == Terminal::Verified {
            Disposition::Accept
        } else {
            Disposition::Reject
        },
        authority_effect: None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(v: HarnessVerdict, eff: bool, budget: bool, stalled: bool) -> GateOutput {
        gate(GateInput {
            harness_verdict: v,
            effective_reject: eff,
            budget_exhausted: budget,
            stalled,
        })
    }

    /// Independently specified decision table. Rows are stated as
    /// (effective_reject, budget_exhausted, stalled, verdict) patterns
    /// with the expected (terminal, reason, disposition); `None` in a
    /// boolean column means the row covers both values. This table is
    /// the specification, written as data; it does not re-implement
    /// the gate's conditional structure.
    #[rustfmt::skip]
    const DECISION_TABLE: &[(Option<bool>, Option<bool>, Option<bool>, Option<HarnessVerdict>, Terminal, &str, Disposition)] = &[
        // Effective obstruction dominates everything: 16 combinations.
        (Some(true), None, None, None, Terminal::OpenObstruction, "effective_counter_witness", Disposition::Reject),
        // Budget exhaustion next: 8 combinations, never Verified.
        (Some(false), Some(true), None, None, Terminal::Stalled, "budget_exhausted", Disposition::Reject),
        // Stall next: 4 combinations.
        (Some(false), Some(false), Some(true), None, Terminal::Stalled, "stall_rule", Disposition::Reject),
        // Unobstructed, funded, unstalled: verdict decides. 4 combinations.
        (Some(false), Some(false), Some(false), Some(HarnessVerdict::Pass), Terminal::Verified, "host_pass_no_effective_reject", Disposition::Accept),
        (Some(false), Some(false), Some(false), Some(HarnessVerdict::Fail), Terminal::DiagnosticOnly, "harness_fail", Disposition::Reject),
        (Some(false), Some(false), Some(false), Some(HarnessVerdict::Inconclusive), Terminal::DiagnosticOnly, "harness_inconclusive", Disposition::Reject),
        (Some(false), Some(false), Some(false), Some(HarnessVerdict::None), Terminal::DiagnosticOnly, "harness_absent", Disposition::Reject),
    ];

    #[test]
    fn exhaustive_32_combinations_match_decision_table() {
        let verdicts = [
            HarnessVerdict::Pass,
            HarnessVerdict::Fail,
            HarnessVerdict::Inconclusive,
            HarnessVerdict::None,
        ];
        let mut n = 0;
        let mut row_hits = vec![0usize; DECISION_TABLE.len()];
        for v in verdicts {
            for bits in 0..8u8 {
                let (eff, budget, stalled) = (bits & 1 != 0, bits & 2 != 0, bits & 4 != 0);
                let matching: Vec<usize> = DECISION_TABLE
                    .iter()
                    .enumerate()
                    .filter(|(_, (e, b, s, verdict, ..))| {
                        e.is_none_or(|e| e == eff)
                            && b.is_none_or(|b| b == budget)
                            && s.is_none_or(|s| s == stalled)
                            && verdict.is_none_or(|verdict| verdict == v)
                    })
                    .map(|(i, _)| i)
                    .collect();
                assert_eq!(
                    matching.len(),
                    1,
                    "exactly one decision row must cover v={v:?} bits={bits}, got {matching:?}"
                );
                let row = &DECISION_TABLE[matching[0]];
                row_hits[matching[0]] += 1;
                let out = run(v, eff, budget, stalled);
                assert_eq!(out.terminal, row.4, "terminal v={v:?} bits={bits}");
                assert_eq!(out.reason, row.5, "reason v={v:?} bits={bits}");
                assert_eq!(
                    out.host_disposition, row.6,
                    "disposition v={v:?} bits={bits}"
                );
                assert_eq!(
                    out.harness_verdict, v,
                    "verdict retained v={v:?} bits={bits}"
                );
                assert_eq!(out.authority_effect, None);
                // Invariants independent of the table:
                assert_eq!(
                    out.host_disposition == Disposition::Accept,
                    out.terminal == Terminal::Verified
                );
                if budget {
                    assert_ne!(out.terminal, Terminal::Verified);
                }
                if eff {
                    assert_eq!(out.terminal, Terminal::OpenObstruction);
                }
                n += 1;
            }
        }
        assert_eq!(n, 32);
        // Row coverage counts stated in the table comments.
        assert_eq!(row_hits, vec![16, 8, 4, 1, 1, 1, 1]);
    }

    /// Rows copied by hand from `FIXTURES` in
    /// `experiments/nvidia/omega_engine/gate.py` (the Python shell's
    /// table), with its `diagnostic` column dropped. This test
    /// establishes that these copied rows produce the same terminals
    /// here; it does not load the Python fixture and does not establish
    /// program equivalence between the copies.
    #[test]
    fn copied_fixture_rows_from_python_gate_match_terminals() {
        let rows = [
            (
                HarnessVerdict::Pass,
                false,
                false,
                false,
                Terminal::Verified,
            ),
            (
                HarnessVerdict::Pass,
                true,
                false,
                false,
                Terminal::OpenObstruction,
            ),
            (HarnessVerdict::Pass, false, true, false, Terminal::Stalled),
            (
                HarnessVerdict::Fail,
                true,
                false,
                false,
                Terminal::OpenObstruction,
            ),
            (
                HarnessVerdict::Fail,
                false,
                false,
                false,
                Terminal::DiagnosticOnly,
            ),
            (
                HarnessVerdict::Inconclusive,
                false,
                false,
                false,
                Terminal::DiagnosticOnly,
            ),
            (HarnessVerdict::None, false, false, true, Terminal::Stalled),
            (
                HarnessVerdict::Pass,
                true,
                true,
                true,
                Terminal::OpenObstruction,
            ),
            (HarnessVerdict::None, false, true, false, Terminal::Stalled),
        ];
        for (v, eff, budget, stalled, terminal) in rows {
            assert_eq!(run(v, eff, budget, stalled).terminal, terminal);
        }
    }

    #[test]
    fn non_pass_verdicts_share_terminal_but_keep_distinct_records() {
        let fail = run(HarnessVerdict::Fail, false, false, false);
        let inconclusive = run(HarnessVerdict::Inconclusive, false, false, false);
        let absent = run(HarnessVerdict::None, false, false, false);
        for out in [fail, inconclusive, absent] {
            assert_eq!(out.terminal, Terminal::DiagnosticOnly);
            assert_eq!(out.host_disposition, Disposition::Reject);
        }
        assert_eq!(fail.reason, "harness_fail");
        assert_eq!(inconclusive.reason, "harness_inconclusive");
        assert_eq!(absent.reason, "harness_absent");
        assert_ne!(fail, inconclusive);
        assert_ne!(inconclusive, absent);
    }

    #[test]
    fn assertion_only_reject_has_no_input_and_no_effect() {
        // There is no field by which an assertion-only reject could be
        // supplied; a host PASS with no effective reject verifies.
        let out = run(HarnessVerdict::Pass, false, false, false);
        assert_eq!(out.terminal, Terminal::Verified);
        assert_eq!(out.host_disposition, Disposition::Accept);
        assert_eq!(out.authority_effect, None);
    }
}
