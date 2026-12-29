//! DER-250 (PRIMITIVE-PASSAGE-FOUR-GATE-OBSTRUCTION-AND-STEP).
//!
//! Lean module mirrored on finite instances: `fm/lean/WitnessedDifference/PrimitivePassage.lean`
//! (`zeroP_cons`, `obstP_factors`, `obst_of_gates`, `gates_of_obst`,
//! `obstP_reads_three_stores`, `undeclared_gates`, `obs_gates_not_both_false`,
//! `strict_gate_entails_declared`, `obst_requires_observation`, `obst_agrees_when_declared`,
//! `obst_policies_agree_when_declared`, `obst_policies_differ`,
//! `obst_conditions_independent`, `replay_append`, `step_of_disabled`,
//! `availability_invisible_in_step`, `retention_persists`, `assertion_persists`,
//! `retention_requires_assertion`, `asserted_offdiag`, `retained_sub_asserted`,
//! `protected_sub_retained`, `retention_gate_entailed_on_reachable`, `reach_witnesses`,
//! `kernel_enters_preretained`, `retention_not_free`, `retention_completes`,
//! `witness_no_protection`, `sepCol_irrefl/symm/trans`, `zero_refl/symm/trans`,
//! `extension_always_available`, `two_rule`, `proposal_not_execution`,
//! `budget_gates_execution`, `refusal_object_inert`, `refusal_not_terminal`, `step_halted`,
//! `terminal_absorbing`, `extension_resolves`, `nextFamilyP_stop`, `nextFamilyP_nonempty`,
//! `refine_fixture`, `unlicensed_fixture`).
//!
//! Legacy source: reconstructed from the Lean definitions, which the Lean header describes
//! as a core-only reconstruction of 19L57G1@45bb098 `lean4/Derivation/PrimitivePassage.lean`
//! with TFQM@127b151 `code/rust/src/wdp/genesis_passage.rs` and `genesis_carrier.rs`. Rust
//! counterparts were located at anomalon@cdbd787a
//! `omega_engine/crates_rs/omega_wdp/src/genesis_passage.rs` and at TFQM@e45ed2e1 (the local
//! checkout, a later revision than the one the Lean cites) `code/rust/src/wdp/`; neither was
//! read and no code is ported from them.
//!
//! Layer: an operational specification (a guarded step function) with a structural
//! obstruction predicate read from three stores. A refusal is a recorded object; recording
//! it is not performed witnessing of anything beyond the record. Universal statements are
//! checked on the Lean fixtures and on every state reachable from `genesisP` within 8 events
//! of a listed 14-event alphabet. A mirror, not a proof.

/// `PState`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PState {
    pub occ: Vec<u32>,
    pub asserted: Vec<(u32, u32)>,
    pub wit: Vec<(u32, u32)>,
    pub prot: Vec<(u32, u32)>,
    pub obs: Option<Vec<Vec<u32>>>,
    pub budget: u32,
    pub licensed: bool,
    pub refusals: Vec<(u32, u32)>,
    pub halted: bool,
}

/// `PEvent`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PEvent {
    AdmitOcc(u32),
    AssertWit(u32, u32),
    AdmitWit(u32, u32),
    Protect(u32, u32),
    DeclareObs,
    RefineCol(Vec<u32>, u32),
    AddCol(Vec<u32>),
    Refuse(u32, u32),
    SetBudget(u32),
    SetLicense(bool),
    Halt,
}

/// `genesisP`.
pub fn genesis() -> PState {
    PState {
        occ: vec![],
        asserted: vec![],
        wit: vec![],
        prot: vec![],
        obs: None,
        budget: 0,
        licensed: true,
        refusals: vec![],
        halted: false,
    }
}

/// `sepCol c i j`.
pub fn sep_col(c: &[u32], i: u32, j: u32) -> bool {
    c.contains(&i) != c.contains(&j)
}

/// `sepP cols i j`.
pub fn sep(cols: &[Vec<u32>], i: u32, j: u32) -> bool {
    cols.iter().any(|c| sep_col(c, i, j))
}

/// `zeroP cols i j`.
pub fn zero(cols: &[Vec<u32>], i: u32, j: u32) -> bool {
    !sep(cols, i, j)
}

/// `refineCols cols v p`.
pub fn refine_cols(cols: &[Vec<u32>], v: &[u32], p: u32) -> Vec<Vec<u32>> {
    cols.iter()
        .map(|c| if c == v { std::iter::once(p).chain(c.iter().copied()).collect() } else { c.clone() })
        .collect()
}

impl PState {
    /// `retainedP`.
    pub fn retained(&self, i: u32, j: u32) -> bool {
        self.wit.contains(&(i, j))
    }

    /// `protectedP`.
    pub fn protected(&self, i: u32, j: u32) -> bool {
        self.prot.contains(&(i, j))
    }

    /// `declaredP`.
    pub fn declared(&self) -> bool {
        self.obs.is_some()
    }

    /// `zeroDeclP`: vacuously true with no declared observation.
    pub fn zero_decl(&self, i: u32, j: u32) -> bool {
        self.obs.as_ref().is_none_or(|cols| zero(cols, i, j))
    }

    /// `zeroStrictP`: false with no declared observation.
    pub fn zero_strict(&self, i: u32, j: u32) -> bool {
        self.obs.as_ref().is_some_and(|cols| zero(cols, i, j))
    }

    /// `obstP`: retained, protected, and zero under a declared observation.
    pub fn obst(&self, i: u32, j: u32) -> bool {
        self.retained(i, j) && self.protected(i, j) && self.zero_strict(i, j)
    }

    /// `obstEmptyObs`: the other policy, reading an undeclared observation as empty.
    pub fn obst_empty_obs(&self, i: u32, j: u32) -> bool {
        self.retained(i, j) && self.protected(i, j) && zero(self.obs.as_deref().unwrap_or(&[]), i, j)
    }

    /// `wfPair`.
    pub fn wf_pair(&self, i: u32, j: u32) -> bool {
        i != j && (i as usize) < self.occ.len() && (j as usize) < self.occ.len()
    }

    /// `refineOk`.
    pub fn refine_ok(&self, v: &[u32], p: u32) -> bool {
        let Some(cols) = &self.obs else { return false };
        let pv: Vec<u32> = std::iter::once(p).chain(v.iter().copied()).collect();
        let refined = refine_cols(cols, v, p);
        cols.iter().any(|c| c == v)
            && (p as usize) < self.occ.len()
            && !v.contains(&p)
            && self.prot.iter().any(|r| self.obst(r.0, r.1) && sep_col(&pv, r.0, r.1))
            && self.prot.iter().all(|r| !sep(cols, r.0, r.1) || sep(&refined, r.0, r.1))
    }

    /// `colOk`.
    pub fn col_ok(&self, c: &[u32]) -> bool {
        let Some(cols) = &self.obs else { return false };
        c.iter().all(|&p| (p as usize) < self.occ.len())
            && !cols.iter().any(|d| d == c)
            && self.prot.iter().any(|r| self.obst(r.0, r.1) && sep_col(c, r.0, r.1))
    }

    /// `enabledP`.
    pub fn enabled(&self, e: &PEvent) -> bool {
        let live = !self.halted;
        match e {
            PEvent::Halt => true,
            PEvent::AdmitOcc(_) | PEvent::DeclareObs | PEvent::SetBudget(_) | PEvent::SetLicense(_) => live,
            PEvent::AssertWit(i, j) => live && self.wf_pair(*i, *j),
            PEvent::AdmitWit(i, j) => live && self.wf_pair(*i, *j) && self.asserted.contains(&(*i, *j)),
            PEvent::Protect(i, j) => live && self.wit.contains(&(*i, *j)),
            PEvent::RefineCol(v, p) => live && self.refine_ok(v, *p) && self.budget > 0,
            PEvent::AddCol(c) => live && self.col_ok(c) && self.licensed && self.budget > 0,
            PEvent::Refuse(i, j) => live && self.obst(*i, *j),
        }
    }

    /// `step`: total; a guard that fails leaves the state unchanged.
    pub fn step(&self, e: &PEvent) -> PState {
        let mut s = self.clone();
        if let PEvent::Halt = e {
            s.halted = true;
            return s;
        }
        if self.halted {
            return s;
        }
        match e {
            PEvent::Halt => {}
            PEvent::AdmitOcc(t) => {
                if !s.occ.contains(t) {
                    s.occ.push(*t);
                }
            }
            PEvent::AssertWit(i, j) => {
                if self.wf_pair(*i, *j) && !s.asserted.contains(&(*i, *j)) {
                    s.asserted.push((*i, *j));
                }
            }
            PEvent::AdmitWit(i, j) => {
                if self.wf_pair(*i, *j) && s.asserted.contains(&(*i, *j)) && !s.wit.contains(&(*i, *j)) {
                    s.wit.push((*i, *j));
                }
            }
            PEvent::Protect(i, j) => {
                if s.wit.contains(&(*i, *j)) && !s.prot.contains(&(*i, *j)) {
                    s.prot.push((*i, *j));
                }
            }
            PEvent::DeclareObs => {
                if s.obs.is_none() {
                    s.obs = Some(Vec::new());
                }
            }
            PEvent::RefineCol(v, p) => {
                if self.refine_ok(v, *p) && self.budget > 0 {
                    s.obs = Some(refine_cols(self.obs.as_ref().unwrap(), v, *p));
                    s.budget -= 1;
                }
            }
            PEvent::AddCol(c) => {
                if self.col_ok(c) && self.licensed && self.budget > 0 {
                    s.obs.as_mut().unwrap().push(c.clone());
                    s.budget -= 1;
                }
            }
            PEvent::Refuse(i, j) => {
                if self.obst(*i, *j) && !s.refusals.contains(&(*i, *j)) {
                    s.refusals.push((*i, *j));
                }
            }
            PEvent::SetBudget(n) => s.budget = *n,
            PEvent::SetLicense(b) => s.licensed = *b,
        }
        s
    }

    /// `repairFamily s i j`: the menu entries whose refinement is allowed and separates.
    pub fn repair_family(&self, i: u32, j: u32) -> Vec<(Vec<u32>, u32)> {
        let Some(cols) = &self.obs else { return Vec::new() };
        cols.iter()
            .flat_map(|v| (0..self.occ.len() as u32).map(move |p| (v.clone(), p)))
            .filter(|(v, p)| self.refine_ok(v, *p) && sep(&refine_cols(cols, v, *p), i, j))
            .collect()
    }

    /// `extensionProposals s i j`: singleton columns that are allowed and separate.
    pub fn extension_proposals(&self, i: u32, j: u32) -> Vec<Vec<u32>> {
        (0..self.occ.len() as u32)
            .map(|p| vec![p])
            .filter(|c| self.col_ok(c) && sep_col(c, i, j))
            .collect()
    }

    /// `nextFamilyP s`.
    pub fn next_family(&self) -> Vec<Vec<PEvent>> {
        let mut out = Vec::new();
        for r in self.prot.iter().filter(|r| self.obst(r.0, r.1)) {
            out.extend(self.repair_family(r.0, r.1).into_iter().map(|(v, p)| vec![PEvent::RefineCol(v, p)]));
            out.extend(
                self.extension_proposals(r.0, r.1)
                    .into_iter()
                    .map(|c| vec![PEvent::SetBudget(1), PEvent::AddCol(c)]),
            );
        }
        out
    }
}

/// `replayP h s`.
pub fn replay(h: &[PEvent], s: &PState) -> PState {
    h.iter().fold(s.clone(), |acc, e| acc.step(e))
}

#[cfg(test)]
mod tests {
    use super::*;
    use PEvent::*;

    fn fixture(wit: bool, prot: bool, obs: Option<Vec<Vec<u32>>>) -> PState {
        PState {
            occ: vec![0, 1],
            asserted: vec![(0, 1)],
            wit: if wit { vec![(0, 1)] } else { vec![] },
            prot: if prot { vec![(0, 1)] } else { vec![] },
            obs,
            ..genesis()
        }
    }

    fn hist_all() -> Vec<PEvent> {
        vec![AdmitOcc(0), AdmitOcc(1), AssertWit(0, 1), AdmitWit(0, 1), Protect(0, 1), DeclareObs]
    }

    #[test]
    fn four_gates_are_independent_and_reachable() {
        let no_zero = fixture(true, true, Some(vec![vec![0]]));
        let no_decl = fixture(true, true, None);
        let no_prot = fixture(true, false, Some(vec![]));
        let no_ret = fixture(false, true, Some(vec![]));
        let all = fixture(true, true, Some(vec![]));
        let gates = |s: &PState| (s.retained(0, 1), s.protected(0, 1), s.declared(), s.zero_decl(0, 1), s.obst(0, 1));
        // obst_conditions_independent
        assert_eq!(gates(&no_zero), (true, true, true, false, false));
        assert_eq!(gates(&no_decl), (true, true, false, true, false));
        assert_eq!(gates(&no_prot), (true, false, true, true, false));
        assert_eq!(gates(&no_ret), (false, true, true, true, false));
        assert_eq!(gates(&all), (true, true, true, true, true));
        // obst_policies_differ
        assert!(no_decl.obst_empty_obs(0, 1) && !no_decl.obst(0, 1));
        // reach_witnesses
        let g = genesis();
        assert_eq!(replay(&hist_all(), &g), all);
        assert_eq!(replay(&hist_all()[..5], &g), no_decl);
        let mut h = hist_all();
        h.remove(4);
        assert_eq!(replay(&h, &g), no_prot);
        let mut h = hist_all();
        h.extend([SetBudget(1), AddCol(vec![0])]);
        assert_eq!(replay(&h, &g), no_zero);
        // The no-retention fixture is not reachable in the sense of
        // retention_gate_entailed_on_reachable; see the bounded check below.
    }

    #[test]
    fn retention_fixtures() {
        let g = genesis();
        let pre = replay(&[AdmitOcc(0), AdmitOcc(1), AssertWit(0, 1)], &g);
        // kernel_enters_preretained
        assert!(pre.asserted.contains(&(0, 1)) && pre.wit.is_empty());
        // retention_not_free
        let bare = replay(&[AdmitOcc(0), AdmitOcc(1)], &g);
        assert!(bare.asserted.is_empty() && bare.wit.is_empty());
        assert_eq!(bare.step(&AdmitWit(0, 1)), bare);
        // retention_completes, witness_no_protection
        assert_eq!(pre.step(&AdmitWit(0, 1)).wit, vec![(0, 1)]);
        assert_eq!(pre.step(&AdmitWit(0, 1)).prot, pre.prot);
        // availability_invisible_in_step
        let av = PState { occ: vec![0], ..genesis() };
        assert!(av.enabled(&AdmitOcc(0)) && !av.enabled(&AssertWit(0, 0)));
        assert_eq!(av.step(&AdmitOcc(0)), av);
        assert_eq!(av.step(&AssertWit(0, 0)), av);
    }

    #[test]
    fn refine_and_unlicensed_fixtures() {
        let rf = PState {
            occ: vec![0, 1, 2],
            asserted: vec![(0, 1), (1, 2)],
            wit: vec![(0, 1), (1, 2)],
            prot: vec![(0, 1), (1, 2)],
            obs: Some(vec![vec![0]]),
            budget: 1,
            licensed: false,
            ..genesis()
        };
        assert!(!rf.refine_ok(&[0], 1) && rf.refine_ok(&[0], 2));
        let after = rf.step(&RefineCol(vec![0], 2));
        assert_eq!(after.obs, Some(vec![vec![2, 0]]));
        assert_eq!(after.budget, 0);
        assert!(rf.obst(1, 2));
        assert_eq!(rf.step(&Refuse(1, 2)).refusals, vec![(1, 2)]);

        let ul = PState {
            occ: vec![0, 1],
            wit: vec![(0, 1)],
            prot: vec![(0, 1)],
            obs: Some(vec![]),
            licensed: false,
            ..genesis()
        };
        assert_eq!(
            ul.next_family(),
            vec![vec![SetBudget(1), AddCol(vec![0])], vec![SetBudget(1), AddCol(vec![1])]]
        );
        let funded = ul.step(&SetBudget(1));
        assert!(!funded.enabled(&AddCol(vec![0])) && !funded.enabled(&AddCol(vec![1])));
        // proposal_not_execution
        assert_eq!(funded.step(&AddCol(vec![0])), funded);
    }

    #[test]
    fn separation_is_an_equivalence_complement() {
        let cols_list = [vec![], vec![vec![0]], vec![vec![0, 1], vec![2]], vec![vec![1], vec![1, 2], vec![]]];
        for cols in &cols_list {
            for i in 0..4 {
                assert!(zero(cols, i, i));
                for j in 0..4 {
                    assert_eq!(zero(cols, i, j), zero(cols, j, i));
                    for k in 0..4 {
                        assert!(!(zero(cols, i, j) && zero(cols, j, k)) || zero(cols, i, k));
                    }
                }
            }
            if let Some((c, rest)) = cols.split_first() {
                // zeroP_cons
                assert_eq!(zero(cols, 0, 1), !sep_col(c, 0, 1) && zero(rest, 0, 1));
            }
        }
    }

    fn alphabet() -> Vec<PEvent> {
        vec![
            AdmitOcc(0),
            AdmitOcc(1),
            AssertWit(0, 1),
            AssertWit(0, 0),
            AdmitWit(0, 1),
            Protect(0, 1),
            DeclareObs,
            AddCol(vec![0]),
            AddCol(vec![1]),
            RefineCol(vec![0], 1),
            Refuse(0, 1),
            SetBudget(1),
            SetLicense(false),
            Halt,
        ]
    }

    fn reachable(depth: usize) -> Vec<PState> {
        let mut seen = vec![genesis()];
        let mut frontier = vec![genesis()];
        for _ in 0..depth {
            let mut next = Vec::new();
            for s in &frontier {
                for e in alphabet() {
                    let t = s.step(&e);
                    if !seen.contains(&t) {
                        seen.push(t.clone());
                        next.push(t);
                    }
                }
            }
            frontier = next;
        }
        seen
    }

    #[test]
    fn invariants_and_step_laws_on_reachable_states() {
        let states = reachable(8);
        assert!(states.len() > 100);
        let mut obstructed = 0;
        for s in &states {
            // asserted_offdiag, retained_sub_asserted, protected_sub_retained
            assert!(s.asserted.iter().all(|p| p.0 != p.1));
            assert!(s.wit.iter().all(|p| s.asserted.contains(p)));
            assert!(s.prot.iter().all(|p| s.wit.contains(p)));
            for (i, j) in [(0, 1), (1, 0), (0, 0)] {
                // obstP_factors, obs_gates_not_both_false, strict_gate_entails_declared
                assert_eq!(s.obst(i, j), s.retained(i, j) && s.protected(i, j) && s.declared() && s.zero_decl(i, j));
                assert!(s.declared() || s.zero_decl(i, j));
                assert!(!s.zero_strict(i, j) || s.declared());
                // obst_requires_observation, obst_policies_agree_when_declared
                if s.declared() {
                    assert_eq!(s.obst(i, j), s.obst_empty_obs(i, j));
                } else {
                    assert!(!s.obst(i, j));
                }
                // retention_gate_entailed_on_reachable
                assert!(!s.protected(i, j) || s.retained(i, j));
                // refusal_object_inert, refusal_not_terminal
                let r = s.step(&Refuse(i, j));
                assert_eq!((&r.occ, &r.wit, &r.prot, &r.obs, r.budget, r.halted), (&s.occ, &s.wit, &s.prot, &s.obs, s.budget, s.halted));
                if s.obst(i, j) {
                    obstructed += 1;
                    // two_rule / nextFamilyP_nonempty: an obstructed off-diagonal pair has
                    // the singleton extension on offer.
                    if i != j {
                        assert!(s.extension_proposals(i, j).contains(&vec![i]));
                        assert!(s.next_family().contains(&vec![SetBudget(1), AddCol(vec![i])]));
                    }
                }
            }
            // nextFamilyP_stop
            if s.prot.iter().all(|r| !s.obst(r.0, r.1)) {
                assert!(s.next_family().is_empty());
            }
            for e in alphabet() {
                let t = s.step(&e);
                // step_of_disabled
                if !s.enabled(&e) {
                    assert_eq!(t, *s);
                }
                // retention_persists, assertion_persists
                assert!(s.wit.iter().all(|p| t.wit.contains(p)));
                assert!(s.asserted.iter().all(|p| t.asserted.contains(p)));
                // step_halted, terminal_absorbing
                if s.halted {
                    assert_eq!(t, *s);
                }
                assert_eq!(s.step(&Halt).step(&e), s.step(&Halt));
                // budget_gates_execution
                if let AddCol(c) = &e {
                    if s.budget == 0 || !s.licensed {
                        assert_eq!(t, *s);
                    }
                    // extension_resolves
                    if s.enabled(&e) {
                        for (i, j) in [(0, 1), (1, 0)] {
                            if sep_col(c, i, j) {
                                assert!(!t.obst(i, j));
                            }
                        }
                    }
                }
            }
        }
        assert!(obstructed > 0);
    }

    #[test]
    fn replay_append() {
        let a = alphabet();
        for i in 0..a.len() {
            for j in 0..a.len() {
                let h1 = [hist_all(), vec![a[i].clone()]].concat();
                let h2 = vec![a[j].clone(), SetBudget(1), a[i].clone()];
                let cat = [h1.clone(), h2.clone()].concat();
                assert_eq!(replay(&cat, &genesis()), replay(&h2, &replay(&h1, &genesis())));
            }
        }
    }
}
