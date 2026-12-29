//! DER-349. Mirror of `fm/lean/WitnessedDifference/AccountabilityInstances.lean`: the
//! verdict of one report class, the response a correct responder gives on it, the five
//! states of an obligation, and the rules for ending a case and for handing one over.
//!
//! Lean names mirrored: `Correct` (as [`correct_response`], through
//! `correct_answers_on_constant` and `correct_asks_on_mixed`), `Resolution`,
//! `establishes`, `closed`, `CertRule` and `no_promotion` (as [`certifiable`]), and the
//! `spt_fixture_*` table (`lamp`, `needed`). The common-action test is
//! [`fibre_policy`](super::action_and_path_cost::fibre_policy) of DER-117, called on one
//! report class; nothing here restates it.
//!
//! Two points where the code says more than the Lean statements, both fixture rules and
//! not theorems: an empty report class is reported as [`Verdict::Inconsistent`] (the
//! common-action condition is vacuously true there, `empty_fiber_condition_vacuous` of
//! DER-117), and stale evidence is not evaluated at all. Authority (proposer, authorizer,
//! mandated roles) is compared as supplied labels; nothing checks who a label belongs to.
//!
//! Finite checks on listed tables, not proofs. Task, comparison class and cost measure:
//! none; no minimum is stated in this file.

use super::action_and_path_cost::fibre_policy;

/// What the evidence supports about one report class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The evidence is outside its validity window; the report class is not looked at.
    NotEvaluated,
    /// No admitted presentation gives this report.
    Inconsistent,
    /// The actions allowed at every presentation of the class (not empty).
    Supported(Vec<usize>),
    /// No action is allowed at every presentation of the class. The witness is an
    /// inclusion-minimal set of presentations with no common allowed action.
    Underdetermined(Vec<usize>),
}

/// Verdict of the report class `{p < models : in_class(p)}` for actions `0..actions`.
pub fn class_verdict(
    models: usize,
    actions: usize,
    in_class: &dyn Fn(usize) -> bool,
    allowed: &dyn Fn(usize, usize) -> bool,
) -> Verdict {
    let class: Vec<usize> = (0..models).filter(|&p| in_class(p)).collect();
    if class.is_empty() {
        return Verdict::Inconsistent;
    }
    // One report (index 0) for the class; every other presentation gets report 1, which
    // `fibre_policy` is not asked about.
    let q = |p: usize| usize::from(!in_class(p));
    if fibre_policy(models, 1, actions, &q, allowed).is_some() {
        let common = (0..actions).filter(|&a| class.iter().all(|&p| allowed(p, a))).collect();
        return Verdict::Supported(common);
    }
    let blocked = |set: &[usize]| (0..actions).all(|a| set.iter().any(|&p| !allowed(p, a)));
    let mut witness = class;
    let mut i = 0;
    while i < witness.len() {
        let mut fewer = witness.clone();
        fewer.remove(i);
        if blocked(&fewer) {
            witness = fewer;
        } else {
            i += 1;
        }
    }
    Verdict::Underdetermined(witness)
}

/// Lean `Resp`, with the report of an empty class added as a third response.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Response {
    Act(usize),
    Ask,
    ReportInconsistent,
}

/// The response of a correct responder: the first common action where one exists, a
/// request where none does or the evidence is stale, a report where the class is empty.
pub fn correct_response(v: &Verdict) -> Response {
    match v {
        Verdict::Supported(common) => common.first().copied().map_or(Response::Ask, Response::Act),
        Verdict::Underdetermined(_) | Verdict::NotEvaluated => Response::Ask,
        Verdict::Inconsistent => Response::ReportInconsistent,
    }
}

/// Lean `Resolution`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resolution {
    Outstanding,
    Discharged,
    Waived,
    Superseded,
    Refused,
}

pub const RESOLUTIONS: [Resolution; 5] = [
    Resolution::Outstanding,
    Resolution::Discharged,
    Resolution::Waived,
    Resolution::Superseded,
    Resolution::Refused,
];

/// Lean `establishes`.
pub fn establishes(r: Resolution) -> bool {
    r == Resolution::Discharged
}

/// Lean `closed`.
pub fn closed(r: Resolution) -> bool {
    r != Resolution::Outstanding
}

/// The largest set satisfying Lean `CertRule` on nodes `0..own.len()`: a node is in it
/// when its own obligation is discharged and so is every node reached from it along
/// `deps` (`deps[n]` lists what `n` depends on).
pub fn certifiable(own: &[Resolution], deps: &[Vec<usize>]) -> Vec<bool> {
    let mut cert: Vec<bool> = own.iter().map(|&r| establishes(r)).collect();
    loop {
        let next: Vec<bool> =
            (0..own.len())
                .map(|n| cert[n] && deps.get(n).is_some_and(|row|
                    row.iter().all(|&d| cert.get(d) == Some(&true))))
                .collect();
        if next == cert {
            return cert;
        }
        cert = next;
    }
}

/// How the authorizer of a case stands to its proposer, as supplied labels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Authority {
    Missing,
    SameAsProposer,
    RoleWithoutMandate,
    Mandated,
}

/// Why a case may not be ended. Order of the variants is the order of the report.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Block {
    ResponseNotCertified,
    EvaluationNotSupported,
    NoAuthorizer,
    SelfAuthorization,
    RoleLacksMandate,
    OutstandingObligations,
}

/// How a case ends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Terminal {
    NotTerminal(Vec<Block>),
    /// Ended, with some obligation waived, superseded or refused: nothing is established
    /// about those.
    ClosedWithUnestablishedItems,
    ClosedEstablished,
}

/// A case ends only when the response given is the correct one, the evaluation is
/// `Supported`, the authorizer is mandated and is not the proposer, and no obligation is
/// outstanding. A passing evaluation is one of four conditions; it is never the last word.
pub fn terminal(v: &Verdict, given: Response, authority: Authority, obligations: &[Resolution]) -> Terminal {
    let mut blocks = Vec::new();
    if given != correct_response(v) {
        blocks.push(Block::ResponseNotCertified);
    }
    if !matches!(v, Verdict::Supported(common) if !common.is_empty()) {
        blocks.push(Block::EvaluationNotSupported);
    }
    match authority {
        Authority::Missing => blocks.push(Block::NoAuthorizer),
        Authority::SameAsProposer => blocks.push(Block::SelfAuthorization),
        Authority::RoleWithoutMandate => blocks.push(Block::RoleLacksMandate),
        Authority::Mandated => {}
    }
    if obligations.iter().any(|&r| !closed(r)) {
        blocks.push(Block::OutstandingObligations);
    }
    if !blocks.is_empty() {
        Terminal::NotTerminal(blocks)
    } else if obligations.iter().all(|&r| establishes(r)) {
        Terminal::ClosedEstablished
    } else {
        Terminal::ClosedWithUnestablishedItems
    }
}

/// One obligation as a handoff sees it: its state, whether a waiver (if it is one) is
/// signed by a mandated role, and whether a supersession (if it is one) names an
/// obligation in the list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Owed {
    pub state: Resolution,
    pub waiver_mandated: bool,
    pub successor_listed: bool,
}

/// Why a handoff is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HandoffFault {
    ObligationDropped,
    StateChangedInSummary,
    WaiverWithoutMandate,
    SupersessionTargetMissing,
    UnknownObligation,
}

/// `carried[i]` is the state the summary gives obligation `i`, or `None` when the summary
/// leaves it out. Accepted when every obligation that is not discharged is carried with
/// its own state, waivers are mandated and supersessions name a listed obligation.
pub fn handoff(obligations: &[Owed], carried: &[Option<Resolution>]) -> Result<(), HandoffFault> {
    for (i, o) in obligations.iter().enumerate() {
        match carried.get(i).copied().flatten() {
            None if !establishes(o.state) => return Err(HandoffFault::ObligationDropped),
            Some(s) if s != o.state => return Err(HandoffFault::StateChangedInSummary),
            _ => {}
        }
    }
    if carried.get(obligations.len()..).is_some_and(|extra| extra.iter().any(Option::is_some)) {
        return Err(HandoffFault::UnknownObligation);
    }
    for o in obligations {
        if o.state == Resolution::Waived && !o.waiver_mandated {
            return Err(HandoffFault::WaiverWithoutMandate);
        }
        if o.state == Resolution::Superseded && !o.successor_listed {
            return Err(HandoffFault::SupersessionTargetMissing);
        }
    }
    Ok(())
}

/// Lean `lamp` on presentations `(lamp, hidden)` numbered `2 * lamp + hidden`.
pub fn lamp(p: usize) -> usize {
    p / 2
}

/// Lean `needed`: action 0 is `keep`, action 1 is `change`.
pub fn needed(p: usize) -> usize {
    usize::from(p != 3)
}

#[cfg(test)]
mod tests {
    use super::super::action_and_path_cost::perm;
    use super::*;

    fn lamp_verdict(d: usize) -> Verdict {
        class_verdict(4, 2, &|p| lamp(p) == d, &|p, a| needed(p) == a)
    }

    /// Lean `spt_fixture_lamp_off_constant`, `spt_fixture_lamp_on_must_ask`,
    /// `spt_fixture_correct_responder_exists`.
    #[test]
    fn lamp_fixture_has_one_correct_responder() {
        assert_eq!(lamp_verdict(0), Verdict::Supported(vec![1]));
        assert_eq!(lamp_verdict(1), Verdict::Underdetermined(vec![2, 3]));
        assert_eq!(correct_response(&lamp_verdict(0)), Response::Act(1));
        assert_eq!(correct_response(&lamp_verdict(1)), Response::Ask);
    }

    /// Lean `correct_unique`, `silent_answer_refuted`, `reflexive_ask_refuted` on the lamp
    /// fixture: of the nine responders reading the lamp, exactly one meets `Correct`.
    #[test]
    fn exactly_one_of_nine_responders_is_correct() {
        let options = [Response::Act(0), Response::Act(1), Response::Ask];
        let correct = |rho: [Response; 2]| {
            (0..4).all(|p| match rho[lamp(p)] {
                Response::Act(a) => a == needed(p),
                Response::Ask => (0..4).any(|q| lamp(q) == lamp(p) && needed(q) != needed(p)),
                Response::ReportInconsistent => false,
            })
        };
        let mut found = Vec::new();
        for off in options {
            for on in options {
                if correct([off, on]) {
                    found.push([off, on]);
                }
            }
        }
        assert_eq!(found, vec![[Response::Act(1), Response::Ask]]);
        assert_eq!(found[0], [correct_response(&lamp_verdict(0)), correct_response(&lamp_verdict(1))]);
    }

    /// A report no presentation gives is `Inconsistent`, though `fibre_policy` alone passes
    /// it (the vacuous case).
    #[test]
    fn empty_class_is_not_supported() {
        assert!(fibre_policy(4, 1, 2, &|_| 1, &|p, a| needed(p) == a).is_some());
        assert_eq!(class_verdict(4, 2, &|_| false, &|p, a| needed(p) == a), Verdict::Inconsistent);
    }

    /// DER-117 fixture: three models that pairwise share an action and have none in
    /// common. The witness cannot be a pair.
    #[test]
    fn witness_can_need_three_presentations() {
        assert_eq!(class_verdict(3, 3, &|_| true, &perm), Verdict::Underdetermined(vec![0, 1, 2]));
        assert_eq!(class_verdict(3, 3, &|p| p < 2, &perm), Verdict::Supported(vec![1]));
    }

    /// Lean `establishes_closed`, `closed_not_establishes`.
    #[test]
    fn only_discharge_establishes() {
        for r in RESOLUTIONS {
            assert!(!establishes(r) || closed(r));
            let closed_only = closed(r) && !establishes(r);
            let listed = matches!(r, Resolution::Waived | Resolution::Superseded | Resolution::Refused);
            assert_eq!(closed_only, listed);
        }
    }

    /// Lean `no_promotion`, `waiver_blocks_certification`: on every assignment of the five
    /// states to a chain of four nodes, a node is certifiable exactly when it and
    /// everything downstream of it is discharged.
    #[test]
    fn no_promotion_on_all_chains_of_four() {
        let deps = vec![vec![1], vec![2], vec![3], vec![]];
        for code in 0..5usize.pow(4) {
            let own: Vec<Resolution> = (0..4).map(|i| RESOLUTIONS[code / 5usize.pow(i) % 5]).collect();
            let cert = certifiable(&own, &deps);
            for n in 0..4 {
                assert_eq!(cert[n], (n..4).all(|m| establishes(own[m])));
            }
        }
        let waived = [Resolution::Discharged, Resolution::Discharged, Resolution::Waived, Resolution::Discharged];
        assert_eq!(certifiable(&waived, &deps), vec![false, false, false, true]);
    }

    /// A supported evaluation with the correct response still does not end a case on its
    /// own: each of the other three conditions blocks separately.
    #[test]
    fn supported_evaluation_is_not_enough() {
        let v = Verdict::Supported(vec![0]);
        let ok = Response::Act(0);
        assert_eq!(terminal(&v, ok, Authority::Mandated, &[]), Terminal::ClosedEstablished);
        assert_eq!(
            terminal(&v, ok, Authority::SameAsProposer, &[]),
            Terminal::NotTerminal(vec![Block::SelfAuthorization])
        );
        assert_eq!(
            terminal(&v, ok, Authority::RoleWithoutMandate, &[]),
            Terminal::NotTerminal(vec![Block::RoleLacksMandate])
        );
        assert_eq!(terminal(&v, ok, Authority::Missing, &[]), Terminal::NotTerminal(vec![Block::NoAuthorizer]));
        assert_eq!(
            terminal(&v, ok, Authority::Mandated, &[Resolution::Outstanding]),
            Terminal::NotTerminal(vec![Block::OutstandingObligations])
        );
        assert_eq!(
            terminal(&v, ok, Authority::Mandated, &[Resolution::Discharged, Resolution::Waived]),
            Terminal::ClosedWithUnestablishedItems
        );
        assert_eq!(
            terminal(&v, Response::Ask, Authority::Mandated, &[]),
            Terminal::NotTerminal(vec![Block::ResponseNotCertified])
        );
    }

    /// Lean `handoff_no_decoder` on a finite table: a summary that keeps only the count of
    /// closed obligations gives two ledgers one summary and different established sets.
    #[test]
    fn closed_count_summary_loses_what_is_established() {
        let a = [Resolution::Discharged, Resolution::Waived];
        let b = [Resolution::Waived, Resolution::Discharged];
        let summary = |l: &[Resolution]| l.iter().filter(|&&r| closed(r)).count();
        assert_eq!(summary(&a), summary(&b));
        assert_ne!(establishes(a[0]), establishes(b[0]));
    }

    #[test]
    fn handoff_rules() {
        let plain = |state| Owed { state, waiver_mandated: true, successor_listed: true };
        let list = [plain(Resolution::Outstanding), plain(Resolution::Waived), plain(Resolution::Discharged)];
        let full = [Some(Resolution::Outstanding), Some(Resolution::Waived), None];
        assert_eq!(handoff(&list, &full), Ok(()));
        assert_eq!(handoff(&list, &full[..1]), Err(HandoffFault::ObligationDropped));
        assert_eq!(handoff(&list, &full[..2]), Ok(()));
        let extra = [full[0], full[1], full[2], Some(Resolution::Discharged)];
        assert_eq!(handoff(&list, &extra), Err(HandoffFault::UnknownObligation));
        assert_eq!(handoff(&list, &[None, Some(Resolution::Waived), None]), Err(HandoffFault::ObligationDropped));
        assert_eq!(
            handoff(&list, &[Some(Resolution::Discharged), Some(Resolution::Waived), None]),
            Err(HandoffFault::StateChangedInSummary)
        );
        let mut bad = list;
        bad[1].waiver_mandated = false;
        assert_eq!(handoff(&bad, &full), Err(HandoffFault::WaiverWithoutMandate));
        let gone = [Owed { state: Resolution::Superseded, waiver_mandated: true, successor_listed: false }];
        assert_eq!(handoff(&gone, &[Some(Resolution::Superseded)]), Err(HandoffFault::SupersessionTargetMissing));
    }
}
