import Mathlib
import Gln.ZilberPink.Modular.AxSchanuel.Rank
import Gln.ZilberPink.Tori.Lemmas
import Gln.ZilberPink.EllipticPowers.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticPowers.TranscendenceDegreeRank

open Filter Topology ZilberPinkModularCurves IsogenyEstimate
open ZilberPinkModular.Z (hyp)
open ZilberPinkTori (td st tdS dg hS)

noncomputable section

theorem coe_trdeg_eq_rank {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ((td C x : ℕ) : ℕ∞) = ZilberPinkModular.rk C (Set.range x) :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne
    ((AlgebraicIndependent.matroid C F).eRk_le_encard _))

theorem trdeg_le_of_isAlgebraic {C F ι κ : Type} [Field C] [Field F] [Algebra C F] [Finite ι] [Finite κ] (c : κ → F)
    (P : ι → F) (h : ∀ l, IsAlgebraic (IntermediateField.adjoin C (Set.range P)) (c l)) : td C c ≤ td C P := by
  have h1 := ZilberPinkModular.S.R1Rank.R1b_holds C F (Set.range c) (Set.range P) (by rintro _ ⟨l, rfl⟩; exact h l)
  have h2 : ((td C c : ℕ) : ℕ∞) ≤ (td C P : ℕ) := by
    rw [coe_trdeg_eq_rank, coe_trdeg_eq_rank, ← h1]
    exact (AlgebraicIndependent.matroid C F).eRk_mono Set.subset_union_left
  exact_mod_cast h2

theorem alg_of_mem {C F : Type} [Field C] [Field F] [Algebra C F] {K : IntermediateField C F} {u : F}
    (h : u ∈ K) : IsAlgebraic K u := isAlgebraic_algebraMap (⟨u, h⟩ : K)

theorem mem_adj {C F ι : Type} [Field C] [Field F] [Algebra C F] (P : ι → F) (i : ι) :
    P i ∈ IntermediateField.adjoin C (Set.range P) := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

theorem germ_eq {F : Type} (f g : ℕ → F) :
    (Germ.ofFun f : ZilberPinkModular.Z.Star F) = Germ.ofFun g ↔ ∀ᶠ m in hyp, f m = g m := Germ.coe_eq

theorem germ_zero {F : Type} [Field F] (f : ℕ → F) :
    (Germ.ofFun f : ZilberPinkModular.Z.Star F) = 0 ↔ ∀ᶠ m in hyp, f m = 0 := germ_eq f fun _ => 0

theorem aeval_st {R F ι : Type} [CommRing R] [Field F] [Algebra R F] [Algebra R (ZilberPinkModular.Z.Star F)]
    [Subsingleton (R →+* ZilberPinkModular.Z.Star F)] (v : ℕ → ι → F) (G : MvPolynomial ι R) :
    MvPolynomial.aeval (st v) G = Germ.ofFun fun m => MvPolynomial.aeval (v m) G :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext' (f := (MvPolynomial.aeval (st v)).toRingHom)
    (g := (Germ.coeRingHom hyp).comp (Pi.ringHom fun m => (MvPolynomial.aeval (v m)).toRingHom))
    (Subsingleton.elim _ _) fun i => (MvPolynomial.aeval_X _ _).trans
      (congrArg Germ.ofFun (funext fun m => (MvPolynomial.aeval_X (v m) i).symm))) G

theorem trdeg_st_le_of_relations {F F' ι : Type} [Field F] [Field F'] [CharZero F] [CharZero F'] [Fintype ι]
    (v : ℕ → ι → F) (w : ℕ → ι → F') (h : ∀ G : MvPolynomial ι ℚ,
      (∀ᶠ m in hyp, MvPolynomial.aeval (v m) G = 0) → ∀ᶠ m in hyp, MvPolynomial.aeval (w m) G = 0) :
    td ℚ (st w) ≤ td ℚ (st v) :=
  ZilberPinkTori.P3.B4_holds.1 ℚ _ _ ι _ _ fun G hG => by
    rw [aeval_st, germ_zero] at hG ⊢
    exact h G hG

theorem trdeg_st_eq_of_eventually_map {F F' ι : Type} [Field F] [Field F'] [CharZero F] [CharZero F'] [Fintype ι]
    (v : ℕ → ι → F) (w : ℕ → ι → F') (φ : ℕ → F →+* F') (h : ∀ᶠ m in hyp, ∀ i, w m i = φ m (v m i)) :
    td ℚ (st w) = td ℚ (st v) := by
  have h1 : ∀ᶠ m in hyp, ∀ G : MvPolynomial ι ℚ,
      MvPolynomial.aeval (w m) G = φ m (MvPolynomial.aeval (v m) G) := h.mono fun m hm G => by
    rw [funext hm]; exact (MvPolynomial.comp_aeval_apply (f := v m) (φ m).toRatAlgHom G).symm
  exact le_antisymm (trdeg_st_le_of_relations v w fun G hG => (hG.and h1).mono fun m hm => by rw [hm.2, hm.1, map_zero])
    (trdeg_st_le_of_relations w v fun G hG => (hG.and h1).mono fun m hm => (map_eq_zero (φ m)).mp (hm.2 G ▸ hm.1))

theorem trdeg_empty (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (p : Empty → F) : td C p = 0 := by
  simp [td, ZilberPinkModular.rk, Set.range_eq_empty]

theorem trdeg_add_trdeg_const_le {C F ι κ : Type} [Field C] [Field F] [CharZero C] [CharZero F] [Algebra C F] [Fintype ι]
    [Fintype κ] (P : ι → F) (c : κ → F) (h1 : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range P)) (c l))
    (h2 : ∀ l, ∃ u : C, algebraMap C F u = c l) : td C P + td ℚ c ≤ td ℚ P := by
  classical
  have h3 : ZilberPinkTori.pw (fun l => Pi.single (Sum.inr l) 1) (Sum.elim P c) = c := funext fun l => by
    unfold ZilberPinkTori.pw ZilberPinkTori.mn
    rw [Finset.prod_eq_single (Sum.inr l) (fun j _ h => by simp [h]) (by simp)]; simp
  have h4 := ZilberPinkTori.P3.B4_holds.2.2.1 C F (ι ⊕ κ) κ Empty Empty.elim (Sum.elim P c)
    (fun l => Pi.single (Sum.inr l) 1) (fun l => by
      obtain ⟨u, hu⟩ := h2 l
      rw [h3, ← hu]; exact IntermediateField.algebraMap_mem _ _)
  have h6 : td ℚ (Sum.elim P c) ≤ td ℚ P := trdeg_le_of_isAlgebraic _ _ (Sum.rec (fun i => alg_of_mem (mem_adj P i)) h1)
  have h7 : td C P ≤ td C (Sum.elim Empty.elim (Sum.elim P c)) := trdeg_le_of_isAlgebraic _ _
    fun i => alg_of_mem (mem_adj (Sum.elim Empty.elim (Sum.elim P c)) (Sum.inr (Sum.inl i)))
  rw [h3, trdeg_empty] at h4
  omega

variable {E : LegendreCurveWithLattice} {s : ℕ} {κ : Fin s → ℂ}

theorem hasCoordsIn_dot (ac : GaloisActionOnPoints₂ E κ) (F : Subfield ℂ) (hF : ∀ i, κ i ∈ F) {ι : Type} [Fintype ι] (a : ι → LatticeEndRing E)
    {P : ι → TT E} (hP : ∀ i, HasCoordsIn F (P i)) : HasCoordsIn F (dot a P) :=
  Finset.sum_induction _ (HasCoordsIn F) (fun u v hu hv => ((ac.2.2.1 F hF u v 0).2.1 hu).2 hv)
    (ac.2.2.1 F hF 0 0 0).1 fun i _ => ((ac.2.2.1 F hF (P i) 0 (a i)).2.1 (hP i)).1

theorem g0_fix (σ : G0 κ) (i : Fin s) : σ.toAlgHom.toRingHom (κ i) = κ i :=
  σ.commutes ⟨κ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

theorem co_acts (ac : GaloisActionOnPoints₂ E κ) (σ : G0 κ) {ι : Type} (P : ι → TT E) (i : ι ⊕ ι) :
    co (acts σ P) i = σ.toAlgHom.toRingHom (co P i) := by
  rcases i with i | i
  exacts [(ac.1 _ (g0_fix σ) (P i) 0 0).2.1, (ac.1 _ (g0_fix σ) (P i) 0 0).2.2.1]

theorem dot_single {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → TT E) (i : ι) :
    dot (Pi.single i 1) P = P i := by
  unfold dot
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp), Pi.single_eq_same, one_smul]

theorem dot_mk {ι : Type} [Fintype ι] (a : ι → LatticeEndRing E) (z : ι → ℂ) :
    dot a (fun i => (Submodule.Quotient.mk (z i) : TT E)) = Submodule.Quotient.mk (∑ i, (a i : ℂ) * z i) :=
  (map_sum (periodLatticeSubmodule E).mkQ (fun i => a i • z i) Finset.univ).symm

theorem rk_mono {n : ℕ} {A B : Submodule (LatticeEndRing E) (Fin n → LatticeEndRing E)} (b2 : B2 E) (h : A ≤ B) : rkR A ≤ rkR B :=
  (b2.1 (Fin n) B A).2.2.2.2.1 fun a ha => ⟨1, one_ne_zero, by rw [one_smul]; exact h ha⟩

theorem c4_holds : ∀ E {s} (κ : Fin s → ℂ), Base E κ → M2 E κ → EllipticWeakZilberPink E → C4 E κ := by
  rintro E s κ bs m2 wz n P0 hb0 ⟨σ, η, hG, hO⟩
  have hb := (m2.1 n P0 hb0).1 σ
  have t1 : trdegPointSequence η ≤ trdegPointSequence fun m => acts (σ m) (P0 m) := (trdeg_st_le_of_relations _ _ hG).trans (trdeg_st_eq_of_eventually_map (fun m => co (P0 m))
    (fun m => co (acts (σ m) (P0 m))) (fun m => (σ m).toAlgHom.toRingHom)
    (.of_forall fun m => co_acts bs.act (σ m) (P0 m))).ge
  obtain ⟨P, hP⟩ : ∃ P, P = fun m => acts (σ m) (P0 m) := ⟨_, rfl⟩
  replace hO : ∀ᶠ m in hyp, GenOut (P m) (η m) := by rw [hP]; exact hO
  rw [← hP] at hb t1
  obtain ⟨b, hi, hs, -⟩ := (bs.b2.1 (Fin n) (EventualEllipticRelationsModAlgebraic η) ⊥).2.1
  obtain ⟨-, h1, -, h2⟩ := (bs.act.2.2.2.1 (Fin n)).2 η
  have t2 : trdegPointSequence (fun m => dots b (η m)) = trdegPointSequence fun m => dots b (P m) :=
    trdeg_st_eq_of_eventually_map _ _ (fun _ => RingHom.id ℂ) ((h2.and hO).mono fun m hm =>
      congrFun (congrArg co (funext fun l => hm.2.2.2 _ (hm.1 (hs l)))))
  have t3 : tdS Qb (fun m => co (η m)) + trdegPointSequence (fun m => dots b (η m)) ≤ trdegPointSequence η := by
    let _ := ZilberPinkTori.algS Qb ℂ
    refine trdeg_add_trdeg_const_le (C := ZilberPinkModular.Z.Star Qb) _ _ (fun l => ?_) fun l => ?_
    · obtain ⟨θ, hat, h3, h4⟩ := bs.hat
      let F := (algebraicClosure (IntermediateField.adjoin ℚ (Set.range (st fun m => co (η m))))
        (ZilberPinkModular.Z.Star ℂ)).toSubfield.map θ.toRingHom
      have h5 : ∀ l, HasCoordsIn F (hat fun m => dot (b l) (η m)) := fun l => by
        have h6 := hasCoordsIn_dot bs.act F (fun i => ⟨ZilberPinkModular.Z.constC (κ i), mem_algebraicClosure_iff.2
          (((bs.kap.1 i).algHom ZilberPinkModular.Z.constC.toRatAlgHom).tower_top _), h3 _ (bs.kap.1 i)⟩) (b l)
          (P := fun i => hat fun m => η m i) fun i =>
          ⟨⟨_, mem_algebraicClosure_iff.2 (alg_of_mem (mem_adj _ (Sum.inl i))), (h4 _).2.1.symm⟩,
            ⟨_, mem_algebraicClosure_iff.2 (alg_of_mem (mem_adj _ (Sum.inr i))), (h4 _).2.2.symm⟩⟩
        simp only [dot, ← map_smul, ← map_sum] at h6
        rwa [show (fun m => dot (b l) (η m)) = ∑ i, b l i • fun m => η m i from
          funext fun m => by rw [Finset.sum_apply]; rfl]
      rcases l with l | l
      · obtain ⟨u, hu, e⟩ := (h5 l).1
        obtain rfl := θ.injective (e.trans (h4 _).2.1)
        exact mem_algebraicClosure_iff.1 hu
      · obtain ⟨u, hu, e⟩ := (h5 l).2
        obtain rfl := θ.injective (e.trans (h4 _).2.2)
        exact mem_algebraicClosure_iff.1 hu
    · have h3 : ∀ᶠ m in hyp, ∃ u : Qb, algebraMap Qb ℂ u = co (dots b (η m)) l := by
        rcases l with l | l
        · exact ((h1 _).1 (hs l)).mono fun m hm => ⟨⟨_, mem_algebraicClosure_iff.2 hm.1⟩, rfl⟩
        · exact ((h1 _).1 (hs l)).mono fun m hm => ⟨⟨_, mem_algebraicClosure_iff.2 hm.2⟩, rfl⟩
      obtain ⟨u, hu⟩ := h3.choice
      exact ⟨Germ.ofFun u, (germ_eq _ _).mpr hu⟩
  have t5 : rkR (EventualEllipticRelationsModAlgebraic η) < n := (h2.and hO).exists.elim fun m hm => (rk_mono bs.b2 hm.1).trans_lt hm.2.1
  obtain ⟨m, ⟨⟨e2, e3⟩, e4⟩, e5⟩ := (((h2.and hO).and (wz _ η)).and (hb.2.2.2 _ b t5 hi)).exists
  have t6 := (rk_mono bs.b2 (sup_le_sup_right ((Submodule.span_le.mpr
    (Set.range_subset_iff.mpr hs)).trans e2) (Lam (P m)))).trans e3.2.1
  omega

end

end EllipticPowers.TranscendenceDegreeRank
