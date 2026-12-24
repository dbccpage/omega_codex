//! Canonical terminal + disposition gate.
//!
//! Single Rust owner moved from `experiments/nvidia/omega_engine/gate/src/lib.rs`.
//! AuthorityEffect: None. Inputs are host-derived only; assertion-only
//! rejects are not an input and cannot move the result. Precedence:
//! effective obstruction > budget exhaustion > stall > host PASS >
//! diagnostic/inconclusive. Budget exhaustion is never VERIFIED.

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
    pub diagnostic: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GateOutput {
    pub terminal: Terminal,
    pub reason: &'static str,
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
    } else if input.harness_verdict == HarnessVerdict::Pass {
        (Terminal::Verified, "host_pass_no_effective_reject")
    } else {
        (Terminal::DiagnosticOnly, "diagnostic_or_inconclusive")
    };
    GateOutput {
        terminal,
        reason,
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

    fn run(v: HarnessVerdict, eff: bool, budget: bool, stalled: bool, diag: bool) -> Terminal {
        gate(GateInput {
            harness_verdict: v,
            effective_reject: eff,
            budget_exhausted: budget,
            stalled,
            diagnostic: diag,
        })
        .terminal
    }

    fn spec(
        v: HarnessVerdict,
        eff: bool,
        budget: bool,
        stalled: bool,
        diag: bool,
    ) -> (Terminal, &'static str, Disposition) {
        let _ = diag;
        if eff {
            (
                Terminal::OpenObstruction,
                "effective_counter_witness",
                Disposition::Reject,
            )
        } else if budget {
            (Terminal::Stalled, "budget_exhausted", Disposition::Reject)
        } else if stalled {
            (Terminal::Stalled, "stall_rule", Disposition::Reject)
        } else if v == HarnessVerdict::Pass {
            (
                Terminal::Verified,
                "host_pass_no_effective_reject",
                Disposition::Accept,
            )
        } else {
            (
                Terminal::DiagnosticOnly,
                "diagnostic_or_inconclusive",
                Disposition::Reject,
            )
        }
    }

    #[test]
    fn exhaustive_finite_domain_matches_spec() {
        let verdicts = [
            HarnessVerdict::Pass,
            HarnessVerdict::Fail,
            HarnessVerdict::Inconclusive,
            HarnessVerdict::None,
        ];
        let mut n = 0;
        for v in verdicts {
            for bits in 0..16u8 {
                let (eff, budget, stalled, diag) =
                    (bits & 1 != 0, bits & 2 != 0, bits & 4 != 0, bits & 8 != 0);
                let out = gate(GateInput {
                    harness_verdict: v,
                    effective_reject: eff,
                    budget_exhausted: budget,
                    stalled,
                    diagnostic: diag,
                });
                let (t, r, d) = spec(v, eff, budget, stalled, diag);
                assert_eq!(out.terminal, t, "terminal v={v:?} bits={bits}");
                assert_eq!(out.reason, r, "reason v={v:?} bits={bits}");
                assert_eq!(out.host_disposition, d, "disposition v={v:?} bits={bits}");
                assert_eq!(out.authority_effect, None);
                n += 1;
            }
        }
        assert_eq!(n, 64);
    }

    #[test]
    fn shared_fixture_table_matches_python() {
        assert_eq!(
            run(HarnessVerdict::Pass, false, false, false, false),
            Terminal::Verified
        );
        assert_eq!(
            run(HarnessVerdict::Pass, true, false, false, false),
            Terminal::OpenObstruction
        );
        assert_eq!(
            run(HarnessVerdict::Pass, false, true, false, false),
            Terminal::Stalled
        );
        assert_eq!(
            run(HarnessVerdict::Fail, true, false, false, false),
            Terminal::OpenObstruction
        );
        assert_eq!(
            run(HarnessVerdict::Fail, false, false, false, false),
            Terminal::DiagnosticOnly
        );
        assert_eq!(
            run(HarnessVerdict::Inconclusive, false, false, false, false),
            Terminal::DiagnosticOnly
        );
        assert_eq!(
            run(HarnessVerdict::None, false, false, true, false),
            Terminal::Stalled
        );
        assert_eq!(
            run(HarnessVerdict::Pass, true, true, true, true),
            Terminal::OpenObstruction
        );
        assert_eq!(
            run(HarnessVerdict::None, false, true, false, false),
            Terminal::Stalled
        );
    }

    #[test]
    fn assertion_only_reject_has_no_effect() {
        let out = gate(GateInput {
            harness_verdict: HarnessVerdict::Pass,
            effective_reject: false,
            budget_exhausted: false,
            stalled: false,
            diagnostic: false,
        });
        assert_eq!(out.terminal, Terminal::Verified);
        assert_eq!(out.host_disposition, Disposition::Accept);
        assert_eq!(out.authority_effect, None);
    }

    #[test]
    fn budget_exhausted_never_verified() {
        assert_ne!(
            run(HarnessVerdict::Pass, false, true, false, false),
            Terminal::Verified
        );
    }

    #[test]
    fn witness_effective_obstruction_beats_pass() {
        assert_eq!(
            run(HarnessVerdict::Pass, true, false, false, false),
            Terminal::OpenObstruction
        );
    }
}
