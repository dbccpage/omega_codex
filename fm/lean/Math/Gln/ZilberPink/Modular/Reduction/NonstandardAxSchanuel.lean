import Mathlib
import Gln.ZilberPink.Modular.Reduction.Statement
import Gln.ZilberPink.Modular.AxSchanuel.Statement
import Gln.ZilberPink.ModularCurves.JInvariant.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Z.AnalyticArcRankLemmas

open ZilberPinkModularCurves (ModRel IsCMValue Qb)

noncomputable section

abbrev nonstandardComplexAlgebra (K0 : IntermediateField ℚ ℂ) : Algebra K0 (Star ℂ) :=
  (constC.comp (algebraMap K0 ℂ)).toAlgebra

theorem rkStar_eq (K0 : IntermediateField ℚ ℂ) (s : Set (Star ℂ)) :
    rkStar K0 s = @ZilberPinkModular.rk K0 (Star ℂ) _ _ (nonstandardComplexAlgebra K0) s := rfl

theorem aeval_xStar {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ)
    (F : MvPolynomial (Fin n) K0) :
    @MvPolynomial.aeval K0 (Star ℂ) (Fin n) _ _ (nonstandardComplexAlgebra K0) (xStar x) F =
      ((fun m => MvPolynomial.aeval (x m) F : ℕ → ℂ) : Star ℂ) := by
  letI : Algebra K0 (Star ℂ) := nonstandardComplexAlgebra K0
  induction F using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp]; rfl

theorem germ_eq_zero (f : ℕ → ℂ) : ((f : Star ℂ) = 0) ↔ ∀ᶠ m in hyp, f m = 0 :=
  Filter.Germ.coe_eq

theorem rkStar_congr (hR1e : ZilberPinkModular.S.R1e) {n : ℕ} (K0 : IntermediateField ℚ ℂ)
    (x y : ℕ → Fin n → ℂ) (h : idealStar K0 x = idealStar K0 y) :
    rkStar K0 (Set.range (xStar x)) = rkStar K0 (Set.range (xStar y)) := by
  rw [rkStar_eq, rkStar_eq]
  letI : Algebra K0 (Star ℂ) := nonstandardComplexAlgebra K0
  have hxy : ∀ p : MvPolynomial (Fin n) K0,
      MvPolynomial.aeval (xStar x) p = 0 ↔ MvPolynomial.aeval (xStar y) p = 0 := by
    intro p
    rw [aeval_xStar, aeval_xStar, germ_eq_zero, germ_eq_zero]
    exact Set.ext_iff.1 h p
  have := hR1e K0 (Star ℂ) (Star ℂ) (Fin n) (xStar x) (xStar y) hxy Set.univ
  rwa [Set.image_univ, Set.image_univ] at this

theorem ev_const {β : Type} [Finite β] (f : ℕ → β) : ∃ b, ∀ᶠ m in hyp, f m = b := by
  by_contra h
  have h' : ∀ b, ∀ᶠ m in hyp, f m ≠ b := fun b =>
    (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 (fun hb => h ⟨b, hb⟩)
  obtain ⟨m, hm⟩ := (Filter.eventually_all.2 h').exists
  exact hm (f m) rfl

theorem countable_adjoin {F : Type} [Field F] [Algebra F ℂ] [Countable F] (S : Set ℂ)
    (hS : S.Countable) : Countable (IntermediateField.adjoin F S) := by
  have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap F ℂ) ∪ S)
  have h2 : Cardinal.mk ↥(Set.range (algebraMap F ℂ) ∪ S) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.2 ((Set.countable_range _).union hS).to_subtype
  have h3 := Cardinal.mk_le_aleph0_iff.1 (h1.trans (max_le h2 le_rfl))
  exact h3

theorem rk_tower_add {C C' F : Type} [Field C] [Field C'] [Field F] [Algebra C C'] [Algebra C' F]
    [Algebra C F] [IsScalarTower C C' F] (A B : Set F)
    (hB : AlgebraicIndependent C ((↑) : B → F)) (hBA : B ⊆ A)
    (hBr : B ⊆ Set.range (algebraMap C' F)) :
    ZilberPinkModular.rk C' A + B.encard ≤ ZilberPinkModular.rk C A := by
  obtain ⟨J, hJ⟩ := (AlgebraicIndependent.matroid C' F).exists_isBasis' A
  have hJi : AlgebraicIndependent C' ((↑) : J → F) :=
    AlgebraicIndependent.matroid_indep_iff.mp hJ.indep
  have hU := hB.sumElim_of_tower (by rw [Subtype.range_coe]; exact hBr) hJi
  have hrange : Set.range (Sum.elim ((↑) : J → F) ((↑) : B → F)) = J ∪ B := by
    rw [Set.Sum.elim_range, Subtype.range_coe, Subtype.range_coe]
  have hdisj : Disjoint J B := by
    rw [Set.disjoint_left]
    intro z hzJ hzB
    exact Sum.inl_ne_inr (hU.injective (show Sum.elim ((↑) : J → F) ((↑) : B → F)
      (Sum.inl ⟨z, hzJ⟩) = Sum.elim ((↑) : J → F) ((↑) : B → F) (Sum.inr ⟨z, hzB⟩) from rfl))
  have hind : (AlgebraicIndependent.matroid C F).Indep (J ∪ B) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hU.to_subtype_range' hrange
  have h1 := hind.encard_le_eRk_of_subset (Set.union_subset hJ.subset hBA)
  rw [Set.encard_union_eq hdisj, hJ.encard_eq_eRk] at h1
  exact h1

theorem isAlg_of_rk_zero {C F : Type} [Field C] [Field F] [Algebra C F] (A : Set F)
    (h : ZilberPinkModular.rk C A = 0) (a : F) (ha : a ∈ A) : IsAlgebraic C a := by
  by_contra hna
  have hind : (AlgebraicIndependent.matroid C F).Indep {a} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact algebraicIndependent_unique_type_iff.mpr hna
  have h1 := hind.encard_le_eRk_of_subset (Set.singleton_subset_iff.2 ha)
  rw [Set.encard_singleton] at h1
  have h2 : (1 : ℕ∞) ≤ 0 := h1.trans h.le
  exact absurd h2 (by norm_num)

theorem rk_image_le (K0 : IntermediateField ℚ ℂ) (σ : ℂ →ₐ[K0] ℂ) (s : Set ℂ) :
    ZilberPinkModular.rk K0 (σ '' s) ≤ ZilberPinkModular.rk K0 s := by
  have hinj : Function.Injective σ := σ.toRingHom.injective
  obtain ⟨J, hJ⟩ := (AlgebraicIndependent.matroid K0 ℂ).exists_isBasis' (σ '' s)
  have hJJ' : σ '' (s ∩ σ ⁻¹' J) = J := by
    ext z
    constructor
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩
      exact hy
    · intro hz
      obtain ⟨y, hy, rfl⟩ := hJ.subset hz
      exact ⟨y, ⟨hy, hz⟩, rfl⟩
  have hJi : AlgebraicIndependent K0 ((↑) : J → ℂ) :=
    AlgebraicIndependent.matroid_indep_iff.mp hJ.indep
  rw [← hJJ'] at hJi
  have h1 : AlgebraicIndependent K0 (fun y : ↥(s ∩ σ ⁻¹' J) => σ (y : ℂ)) :=
    (algebraicIndependent_image hinj.injOn).2 hJi
  have h2 : AlgebraicIndependent K0 ((↑) : ↥(s ∩ σ ⁻¹' J) → ℂ) :=
    AlgebraicIndependent.of_comp σ h1
  have h3 : (AlgebraicIndependent.matroid K0 ℂ).Indep (s ∩ σ ⁻¹' J) :=
    AlgebraicIndependent.matroid_indep_iff.mpr h2
  show (AlgebraicIndependent.matroid K0 ℂ).eRk (σ '' s) ≤ (AlgebraicIndependent.matroid K0 ℂ).eRk s
  rw [← hJ.encard_eq_eRk, ← hJJ', hinj.encard_image]
  exact h3.encard_le_eRk_of_subset Set.inter_subset_left

theorem indep_of_basis {K0 : IntermediateField ℚ ℂ} {n : ℕ} {y : Fin n → ℂ} {I : Set (Fin n)}
    (hb : ((AlgebraicIndependent.matroid K0 ℂ).comap y).IsBasis' I Set.univ) :
    AlgebraicIndependent K0 (fun i : I => y i) := by
  have h := hb.indep
  rw [Matroid.comap_indep_iff] at h
  exact (algebraicIndependent_image h.2).2 (AlgebraicIndependent.matroid_indep_iff.mp h.1)

theorem rk_of_basis {K0 : IntermediateField ℚ ℂ} {n : ℕ} {y : Fin n → ℂ} {I : Set (Fin n)}
    (hb : ((AlgebraicIndependent.matroid K0 ℂ).comap y).IsBasis' I Set.univ) :
    ZilberPinkModular.rk K0 (Set.range y) = I.encard := by
  rw [hb.encard_eq_eRk, Matroid.eRk_comap, Set.image_univ]
  rfl

theorem exists_move (secondDescentImplication : T3b) (hT3c : T3c) (K0 : IntermediateField ℚ ℂ) [Countable K0]
    {n : ℕ} (y : Fin n → ℂ) (I : Set (Fin n)) (hI : AlgebraicIndependent K0 (fun i : I => y i))
    (t : I → ℂ) (ht : AlgebraicIndependent K0 t) :
    ∃ σ : ℂ →ₐ[K0] ℂ, ∀ i : I, σ (y i) = t i := by
  let L : IntermediateField K0 ℂ := IntermediateField.adjoin K0 (y '' I)
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  let b : Fin (Nat.card I) → L := fun j =>
    ⟨y (e.symm j), IntermediateField.subset_adjoin K0 _ ⟨_, (e.symm j).2, rfl⟩⟩
  have hb : AlgebraicIndependent K0 b :=
    AlgebraicIndependent.of_comp L.val (hI.comp e.symm e.symm.injective)
  have hrange : L.val '' Set.range b = y '' I := by
    ext z
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨e.symm j, (e.symm j).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨b (e ⟨i, hi⟩), ⟨_, rfl⟩, ?_⟩
      show y ((e.symm (e ⟨i, hi⟩)) : Fin n) = y i
      rw [Equiv.symm_apply_apply]
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin K0 (Set.range b)) L := by
    constructor
    intro a
    have ha : (a : ℂ) ∈ (IntermediateField.adjoin K0 (Set.range b)).map L.val := by
      rw [IntermediateField.adjoin_map, hrange]
      exact a.2
    obtain ⟨c, hc, hca⟩ := ha
    have hca' : c = a := Subtype.ext hca
    rw [← hca']
    exact isAlgebraic_algebraMap (⟨c, hc⟩ : IntermediateField.adjoin K0 (Set.range b))
  have hL : Countable L := by
    have h := countable_adjoin (F := K0) (y '' I) ((Set.toFinite _).image y).countable
    exact h
  obtain ⟨ι, hι⟩ := secondDescentImplication K0 L (Nat.card I) b hb halg (t ∘ e.symm) (ht.comp e.symm e.symm.injective)
  obtain ⟨σ, -, hσ, -⟩ := hT3c K0 L hL ι
  let σ' : ℂ →ₐ[K0] ℂ :=
    { σ with
      commutes' := fun c => by
        have h1 := hσ (algebraMap K0 L c)
        rw [ι.commutes] at h1
        exact h1 }
  refine ⟨σ', fun i => ?_⟩
  have h2 := hσ (b (e i))
  rw [hι (e i)] at h2
  have h3 : ((b (e i) : L) : ℂ) = y i := by
    show y ((e.symm (e i)) : Fin n) = y i
    rw [Equiv.symm_apply_apply]
  rw [h3] at h2
  show σ (y i) = t i
  rw [h2]
  show t (e.symm (e i)) = t i
  rw [Equiv.symm_apply_apply]

theorem K1_of (hR1e : ZilberPinkModular.S.R1e) (firstDescentImplication : T3a) (secondDescentImplication : T3b) (hT3c : T3c) (hT3e : T3e) : K1 := by
  intro n hAlg K0 hFG x r w hC
  obtain ⟨S, hS⟩ := hFG
  have hK0c : Countable K0 := by
    rw [← hS]
    exact countable_adjoin _ S.countable_toSet
  have hbas : ∀ m, ∃ I : Set (Fin n),
      ((AlgebraicIndependent.matroid K0 ℂ).comap (x m)).IsBasis' I Set.univ :=
    fun m => Matroid.exists_isBasis' _ _
  choose bas hbas using hbas
  obtain ⟨I, hI⟩ := ev_const bas
  obtain ⟨tt, htt⟩ := firstDescentImplication K0 hK0c (Nat.card I)
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  let t : I → ℂ := tt ∘ e
  have ht : AlgebraicIndependent K0 t := htt.comp e e.injective
  have hmove : ∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, bas m = I → ∀ i : I, σ (x m i) = t i := by
    intro m
    by_cases hm : bas m = I
    · have hb := hbas m
      rw [hm] at hb
      obtain ⟨σ, hσ⟩ := exists_move secondDescentImplication hT3c K0 (x m) I (indep_of_basis hb) t ht
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨AlgHom.id K0 ℂ, fun h => absurd h hm⟩
  choose σ hσ using hmove
  obtain ⟨hC', hid⟩ := hT3e n K0 x r w σ
  have hC'' := hC' hC
  let x' : ℕ → Fin n → ℂ := fun m i => σ m (x m i)
  let K0' : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((S : Set ℂ) ∪ Set.range t)
  have hle : K0 ≤ K0' := by
    rw [← hS]
    exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  have hFG' : K0'.FG := by
    refine ⟨S ∪ (Set.finite_range t).toFinset, ?_⟩
    simp only [K0', Finset.coe_union, Set.Finite.coe_toFinset]
  letI : Algebra K0 K0' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower K0 K0' ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have htmem : ∀ i : I, t i ∈ K0' := fun i =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have htK : Set.range t ⊆ Set.range (algebraMap K0' ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨t i, htmem i⟩, rfl⟩
  have hBt : AlgebraicIndependent K0 ((↑) : Set.range t → ℂ) := ht.to_subtype_range
  have tinj : Function.Injective t := ht.injective
  have hencI : (Set.range t).encard = I.encard := by
    rw [← Set.image_univ, tinj.encard_image, Set.encard_univ, ENat.card_coe_set_eq]
  have hIfin : I.encard ≠ ⊤ := (Set.toFinite I).encard_lt_top.ne
  have halg : ∀ᶠ m in hyp, ∀ i, IsAlgebraic K0' (x' m i) := by
    filter_upwards [hI] with m hm
    intro i
    apply isAlg_of_rk_zero (Set.range (x' m)) _ _ ⟨i, rfl⟩
    have hsub : Set.range t ⊆ Set.range (x' m) := by
      rintro _ ⟨j, rfl⟩
      exact ⟨j, hσ m hm j⟩
    have h1 := rk_tower_add (C := K0) (C' := K0') (Set.range (x' m)) (Set.range t) hBt hsub htK
    have hb := hbas m
    rw [hm] at hb
    have h2 : ZilberPinkModular.rk K0 (Set.range (x' m)) ≤ I.encard := by
      have hr : Set.range (x' m) = σ m '' Set.range (x m) := (Set.range_comp _ _)
      rw [hr, ← rk_of_basis hb]
      exact rk_image_le K0 (σ m) _
    rw [hencI] at h1
    have h3 := h1.trans h2
    generalize ZilberPinkModular.rk K0' (Set.range (x' m)) = a at h3 ⊢
    generalize I.encard = k at h3 hIfin
    induction a using ENat.recTopCoe with
    | top => rw [top_add] at h3; exact (hIfin (top_le_iff.1 h3)).elim
    | coe a =>
      induction k using ENat.recTopCoe with
      | top => exact absurd rfl hIfin
      | coe k =>
        norm_cast at h3 ⊢
        omega
  have hCalg : CoreHyp K0' x' r 0 :=
    ⟨by filter_upwards [hC''.1] with m hm; exact ⟨hm.1, by simp⟩, hC''.2⟩
  have hmain := hAlg K0' hFG' x' r hCalg halg
  have hrk := rkStar_congr hR1e K0 x' x hid
  rw [← hrk]
  rw [rkStar_eq] at hmain ⊢
  letI iK : Algebra K0 (Star ℂ) := nonstandardComplexAlgebra K0
  letI iK' : Algebra K0' (Star ℂ) := nonstandardComplexAlgebra K0'
  have hTw := @IsScalarTower.of_algebraMap_eq K0 K0' (Star ℂ) _ _ _ _ (nonstandardComplexAlgebra K0') (nonstandardComplexAlgebra K0)
    (fun _ => rfl)
  let cK : ℂ →ₐ[K0] Star ℂ := { constC with commutes' := fun _ => rfl }
  have cinj : Function.Injective cK := cK.toRingHom.injective
  have hBs : AlgebraicIndependent K0 ((↑) : Set.range (cK ∘ t) → Star ℂ) :=
    (ht.map' cinj).to_subtype_range
  have hBA : Set.range (cK ∘ t) ⊆ Set.range (xStar x') := by
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    show (Filter.Germ.ofFun (fun m => x' m i) : Star ℂ) = (((fun _ => t i) : ℕ → ℂ) : Star ℂ)
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [hI] with m hm
    exact hσ m hm i
  have hBr : Set.range (cK ∘ t) ⊆ Set.range (algebraMap K0' (Star ℂ)) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨t i, htmem i⟩, rfl⟩
  have hstar := @rk_tower_add K0 K0' (Star ℂ) _ _ _ _ (nonstandardComplexAlgebra K0') (nonstandardComplexAlgebra K0) hTw
    (Set.range (xStar x')) _ hBs hBA hBr
  have hencB : (Set.range (cK ∘ t)).encard = I.encard := by
    rw [← Set.image_univ, (cinj.comp tinj).encard_image, Set.encard_univ, ENat.card_coe_set_eq]
  rw [hencB] at hstar
  have hw : (w : ℕ∞) ≤ I.encard := by
    obtain ⟨m, hm1, hm2⟩ := (hI.and hC.1).exists
    have hb := hbas m
    rw [hm1] at hb
    rw [← rk_of_basis hb]
    exact hm2.2
  calc ((n : ℕ) : ℕ∞) + w ≤ (r + ZilberPinkModular.rk K0' (Set.range (xStar x'))) + I.encard :=
        add_le_add hmain hw
    _ = r + (ZilberPinkModular.rk K0' (Set.range (xStar x')) + I.encard) := add_assoc _ _ _
    _ ≤ r + ZilberPinkModular.rk K0 (Set.range (xStar x')) := add_le_add le_rfl hstar

open Filter Topology

def evS (s : OpenUnitInterval) : AnalyticOnUnitIntervalAlgebra →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : OpenUnitInterval => ℂ) s).comp AnalyticOnUnitIntervalAlgebra.val

theorem evS_apply (s : OpenUnitInterval) (f : AnalyticOnUnitIntervalAlgebra) : evS s f = (f : OpenUnitInterval → ℂ) s := rfl

theorem analyticOnUnitInterval_eq_zero_iff (f : AnalyticOnUnitIntervalAlgebra) : f = 0 ↔ ∀ s, (f : OpenUnitInterval → ℂ) s = 0 := by
  constructor
  · rintro rfl s
    rfl
  · intro h
    exact Subtype.ext (funext h)

theorem aeval_analyticOnUnitInterval_apply {σ : Type} (f : σ → AnalyticOnUnitIntervalAlgebra) (H : MvPolynomial σ ℂ) (s : OpenUnitInterval) :
    (MvPolynomial.aeval f H : OpenUnitInterval → ℂ) s = MvPolynomial.eval (fun j => (f j : OpenUnitInterval → ℂ) s) H := by
  have h := MvPolynomial.comp_aeval_apply f (evS s) H
  rw [evS_apply] at h
  rw [h]
  rfl

theorem aeval_algebraMap_fractionRing_analytic [IsDomain AnalyticOnUnitIntervalAlgebra] {σ : Type} (f : σ → AnalyticOnUnitIntervalAlgebra) (H : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (fun j => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (f j)) H =
      algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (MvPolynomial.aeval f H) :=
  (MvPolynomial.comp_aeval_apply f (IsScalarTower.toAlgHom ℂ AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra)) H).symm

theorem aeval_fractionRing_analytic_eq_zero_iff [IsDomain AnalyticOnUnitIntervalAlgebra] {σ : Type} (f : σ → AnalyticOnUnitIntervalAlgebra) (H : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (fun j => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (f j)) H = 0 ↔
      ∀ s : OpenUnitInterval, MvPolynomial.eval (fun j => (f j : OpenUnitInterval → ℂ) s) H = 0 := by
  rw [aeval_algebraMap_fractionRing_analytic, map_eq_zero_iff _ (IsFractionRing.injective AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra)), analyticOnUnitInterval_eq_zero_iff]
  simp only [aeval_analyticOnUnitInterval_apply]

theorem pair_fun {β : Type} (u v : β) (f : Fin 2 → β) (hf0 : f 0 = u) (hf1 : f 1 = v) :
    f = ![u, v] := by
  funext j
  fin_cases j
  · exact hf0
  · exact hf1

theorem aeval_pair_fractionRing_analytic_eq_zero_iff [IsDomain AnalyticOnUnitIntervalAlgebra] (f1 f2 : AnalyticOnUnitIntervalAlgebra) (H : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.aeval ![algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) f1, algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) f2] H = 0 ↔
      ∀ s : OpenUnitInterval, MvPolynomial.eval ![(f1 : OpenUnitInterval → ℂ) s, (f2 : OpenUnitInterval → ℂ) s] H = 0 := by
  have h := aeval_fractionRing_analytic_eq_zero_iff ![f1, f2] H
  have e1 : (fun j => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (![f1, f2] j)) =
      ![algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) f1, algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) f2] :=
    pair_fun _ _ _ rfl rfl
  rw [e1] at h
  rw [h]
  refine forall_congr' fun s => ?_
  have e2 : (fun j => ((![f1, f2] j : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) s) = ![(f1 : OpenUnitInterval → ℂ) s, (f2 : OpenUnitInterval → ℂ) s] :=
    pair_fun _ _ _ rfl rfl
  rw [e2]

theorem mem_analyticOnUnitIntervalAlgebra_of_analyticOnNhd (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Set.Ioo 0 1)) :
    (fun s : OpenUnitInterval => f s) ∈ AnalyticOnUnitIntervalAlgebra := by
  show ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : OpenUnitInterval, (fun s : OpenUnitInterval => f s) t = F t
  exact ⟨f, hf, fun _ => rfl⟩

theorem jC_eq_modularCurves_jC {w : ℂ} (hw : 0 < w.im) : ZilberPinkModular.modularJComplex w = ZilberPinkModularCurves.modularJComplex₂ w := by
  unfold ZilberPinkModular.modularJComplex ZilberPinkModularCurves.modularJComplex₂
  rw [dif_pos hw, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem modularJComplex_eq_jF_of_im_pos {w : ℂ} (hw : 0 < w.im) : ZilberPinkModular.modularJComplex w = ZilberPinkModularCurves.modularJ ⟨w, hw⟩ := by
  unfold ZilberPinkModular.modularJComplex
  rw [dif_pos hw]

theorem modRel_one_modularJComplex_self {w : ℂ} (hw : 0 < w.im) : ModRel 1 (ZilberPinkModular.modularJComplex w) (ZilberPinkModular.modularJComplex w) := by
  rw [modularJComplex_eq_jF_of_im_pos hw]
  exact ZilberPinkModularCurves.modRel_one _

theorem analyticAt_jInvariant_of_im_pos (hJ1 : ZilberPinkModularCurves.P.J1) {w : ℂ} (hw : 0 < w.im) : AnalyticAt ℂ ZilberPinkModular.modularJComplex w := by
  have hopen : IsOpen ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
    show IsOpen {u : ℂ | 0 < u.im}
    exact isOpen_lt continuous_const Complex.continuous_im
  have hmem : ZilberPinkModularCurves.UpperHalfPlaneSet₅ ∈ 𝓝 w := hopen.mem_nhds hw
  have h1 : AnalyticAt ℂ ZilberPinkModularCurves.modularJComplex₂ w := hJ1.1.1.analyticAt hmem
  refine h1.congr ?_
  filter_upwards [hmem] with u hu
  exact (jC_eq_modularCurves_jC hu).symm

theorem analyticAt_jInvariant_comp (hJ1 : ZilberPinkModularCurves.P.J1) (f : ℝ → ℂ) (t : ℝ) (hf : AnalyticAt ℝ f t)
    (hw : 0 < (f t).im) : AnalyticAt ℝ (fun s => ZilberPinkModular.modularJComplex (f s)) t :=
  ((analyticAt_jInvariant_of_im_pos hJ1 hw).restrictScalars (𝕜 := ℝ)).comp hf

theorem continuousOn_jInvariant_comp (hJ1 : ZilberPinkModularCurves.P.J1) (f : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc 0 1))
    (him : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (f t).im) :
    ContinuousOn (fun t => ZilberPinkModular.modularJComplex (f t)) (Set.Icc 0 1) :=
  fun t ht => ((analyticAt_jInvariant_of_im_pos hJ1 (him t ht)).continuousAt).comp_continuousWithinAt (hf t ht)

theorem eq_on_Icc {f g : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = g t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = g t :=
  Set.EqOn.of_subset_closure h hf hg Set.Ioo_subset_Icc_self
    (closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)).symm.subset

theorem evalEval_cont (p : Polynomial (Polynomial ℂ)) :
    Continuous (fun z : ℂ × ℂ => p.evalEval z.1 z.2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.evalEval_add]
    exact hp.add hq
  | monomial n a =>
    have h : (fun z : ℂ × ℂ => (Polynomial.monomial n a).evalEval z.1 z.2) =
        fun z => a.eval z.1 * z.2 ^ n := by
      funext z
      simp [Polynomial.evalEval, Polynomial.eval_monomial]
    rw [h]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

theorem modRel_Icc (hJ4b : ZilberPinkModularCurves.J.J4b) (N : ℕ) (f g : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ModRel N (f t) (g t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ModRel N (f t) (g t) := by
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd (h (1 / 2) ⟨by norm_num, by norm_num⟩) (ZilberPinkModularCurves.not_modRel_zero _ _)
    · exact h0
  obtain ⟨Φ, -, hΦ⟩ := hJ4b N hN
  have hc : ContinuousOn (fun t => Φ.evalEval (f t) (g t)) (Set.Icc 0 1) :=
    (evalEval_cont Φ).comp_continuousOn (hf.prodMk hg)
  have h2 := eq_on_Icc hc continuousOn_const (fun t ht => (hΦ _ _).2 (h t ht))
  intro t ht
  exact (hΦ _ _).1 (h2 t ht)

theorem const_of_Ioo {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (h : ∀ s s' : OpenUnitInterval, f s = f s') : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 := by
  have s0 : OpenUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h2 := eq_on_Icc hf continuousOn_const (fun t ht => h ⟨t, ht⟩ s0)
  intro t ht
  rw [h2 t ht, h2 0 ⟨le_rfl, zero_le_one⟩]

theorem mem_cl_iff {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (a : F) :
    a ∈ (AlgebraicIndependent.matroid C F).closure S ↔
      IsAlgebraic (IntermediateField.adjoin C S) a := by
  rw [AlgebraicIndependent.matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  exact Iff.rfl

theorem mem_cl_of_mem_adjoin {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u : F)
    (hu : u ∈ IntermediateField.adjoin C S) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  rw [mem_cl_iff]
  exact isAlgebraic_algebraMap (⟨u, hu⟩ : IntermediateField.adjoin C S)

theorem mem_cl_lin {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u A B : F)
    (hA : A ∈ IntermediateField.adjoin C S) (hB : B ∈ IntermediateField.adjoin C S)
    (hAB : A ≠ 0 ∨ B ≠ 0) (h : A * u = B) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  have hA0 : A ≠ 0 := by
    intro h0
    rcases hAB with h' | h'
    · exact h' h0
    · exact h' (by rw [← h, h0, zero_mul])
  have hu : u = B / A := (eq_div_iff hA0).2 (by rw [mul_comm]; exact h)
  apply mem_cl_of_mem_adjoin
  rw [hu]
  exact div_mem hB hA

theorem mem_cl_quad {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u c2 c1 c0 : F)
    (h2 : c2 ∈ IntermediateField.adjoin C S) (h1 : c1 ∈ IntermediateField.adjoin C S)
    (h0 : c0 ∈ IntermediateField.adjoin C S) (hc2 : c2 ≠ 0)
    (h : c2 * u ^ 2 + c1 * u + c0 = 0) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  rw [mem_cl_iff]
  set E := IntermediateField.adjoin C S
  refine ⟨Polynomial.C (⟨c2, h2⟩ : E) * Polynomial.X ^ 2 + Polynomial.C (⟨c1, h1⟩ : E) * Polynomial.X +
    Polynomial.C (⟨c0, h0⟩ : E), ?_, ?_⟩
  · intro hp
    have h3 : (Polynomial.C (⟨c2, h2⟩ : E) * Polynomial.X ^ 2 + Polynomial.C (⟨c1, h1⟩ : E) *
        Polynomial.X + Polynomial.C (⟨c0, h0⟩ : E)).coeff 2 = (⟨c2, h2⟩ : E) := by
      simp
    rw [hp, Polynomial.coeff_zero] at h3
    exact hc2 (by simpa using congrArg Subtype.val h3.symm)
  · simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      IntermediateField.algebraMap_apply]
    exact h

theorem not_indep_pair {C F : Type} [Field C] [Field F] [Algebra C F] {u v : F} (huv : u ≠ v)
    (hI : (AlgebraicIndependent.matroid C F).Indep {u, v}) (H : MvPolynomial (Fin 2) C)
    (hH : H ≠ 0) (h : MvPolynomial.aeval ![u, v] H = 0) : False := by
  have hi : AlgebraicIndependent C ((↑) : ({u, v} : Set F) → F) :=
    AlgebraicIndependent.matroid_indep_iff.mp hI
  let f : Fin 2 → ({u, v} : Set F) := ![⟨u, by simp⟩, ⟨v, by simp⟩]
  have hf : Function.Injective f := by
    intro a b hab
    have hv := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hv huv
    · exact absurd hv.symm huv
    · rfl
  have hcomp : ((↑) : ({u, v} : Set F) → F) ∘ f = ![u, v] := pair_fun _ _ _ rfl rfl
  have h2 : MvPolynomial.aeval ((↑) : ({u, v} : Set F) → F) (MvPolynomial.rename f H) = 0 := by
    rw [MvPolynomial.aeval_rename, hcomp]
    exact h
  have h3 := (algebraicIndependent_iff.1 hi) _ h2
  exact hH (MvPolynomial.rename_injective f hf (by rw [h3, map_zero]))

theorem rk_le_one_of_pairs {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F)
    (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ MvPolynomial.aeval ![u, v] H = 0) :
    ZilberPinkModular.rk C S ≤ 1 := by
  by_contra hlt
  have h2 : (2 : ℕ∞) ≤ ZilberPinkModular.rk C S := by
    have h1 : (1 : ℕ∞) < ZilberPinkModular.rk C S := lt_of_not_ge hlt
    have h3 := Order.add_one_le_of_lt h1
    rwa [one_add_one_eq_two] at h3
  obtain ⟨I, hIS, hI, hIc⟩ := Matroid.le_eRk_iff.1 h2
  obtain ⟨u, v, huv, rfl⟩ := Set.encard_eq_two.1 hIc
  obtain ⟨H, hH, hH0⟩ := h u (hIS (by simp)) v (hIS (by simp)) huv
  exact not_indep_pair huv hI H hH hH0

theorem dep_of_rk_pair {C F : Type} [Field C] [Field F] [Algebra C F] (u v : F)
    (h : ZilberPinkModular.rk C {u, v} ≤ 1) :
    ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ MvPolynomial.aeval ![u, v] H = 0 := by
  by_cases huv : u = v
  · subst huv
    refine ⟨MvPolynomial.X 0 - MvPolynomial.X 1, ?_, by simp⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → C)) h0
    simp at h1
  · by_contra hne
    have hind : AlgebraicIndependent C ![u, v] := by
      rw [algebraicIndependent_iff]
      intro p hp
      by_contra hp0
      exact hne ⟨p, hp0, hp⟩
    have hr : Set.range ![u, v] = {u, v} := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hI : (AlgebraicIndependent.matroid C F).Indep {u, v} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact hind.to_subtype_range' hr
    have h1 := hI.encard_le_eRk_of_subset subset_rfl
    rw [Set.encard_pair huv] at h1
    have h2 : (2 : ℕ∞) ≤ 1 := h1.trans h
    exact absurd h2 (by norm_num)

theorem scale_pair {C F : Type} [Field C] [Field F] [Algebra C F] (c : C) (hc : c ≠ 0) (u v : F)
    (H : MvPolynomial (Fin 2) C) (hH : H ≠ 0)
    (h : MvPolynomial.aeval ![algebraMap C F c * u, algebraMap C F c * v] H = 0) :
    ∃ H' : MvPolynomial (Fin 2) C, H' ≠ 0 ∧ MvPolynomial.aeval ![u, v] H' = 0 := by
  refine ⟨MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) H, ?_, ?_⟩
  · intro h0
    apply hH
    have h1 := congrArg (MvPolynomial.bind₁ (fun j : Fin 2 => MvPolynomial.C c⁻¹ * MvPolynomial.X j)) h0
    rw [MvPolynomial.bind₁_bind₁, map_zero] at h1
    have hid : (fun j : Fin 2 => MvPolynomial.bind₁ (fun j : Fin 2 => MvPolynomial.C c⁻¹ *
        MvPolynomial.X j) (MvPolynomial.C c * MvPolynomial.X j)) = MvPolynomial.X := by
      funext j
      rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, ← mul_assoc,
        ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
    rw [hid, MvPolynomial.bind₁_X_left, AlgHom.id_apply] at h1
    exact h1
  · rw [MvPolynomial.aeval_bind₁]
    have hf : (fun j : Fin 2 => MvPolynomial.aeval ![u, v] (MvPolynomial.C c * MvPolynomial.X j)) =
        ![algebraMap C F c * u, algebraMap C F c * v] := by
      apply pair_fun <;> simp
    rw [hf]
    exact h

theorem exists_generic (hR3b : R3b) (k0 : IntermediateField ℚ ℂ) [Countable k0] {n : ℕ}
    (JZ : Fin n → AnalyticOnUnitIntervalAlgebra) :
    ∃ s0 : OpenUnitInterval, ∀ p : MvPolynomial (Fin n) k0,
      MvPolynomial.aeval (fun i => (JZ i : OpenUnitInterval → ℂ) s0) p = 0 →
        ∀ s : OpenUnitInterval, MvPolynomial.aeval (fun i => (JZ i : OpenUnitInterval → ℂ) s) p = 0 := by
  let fp : MvPolynomial (Fin n) k0 → AnalyticOnUnitIntervalAlgebra := fun p =>
    MvPolynomial.aeval JZ (MvPolynomial.map (algebraMap k0 ℂ) p)
  have hfp : ∀ p s, (fp p : OpenUnitInterval → ℂ) s = MvPolynomial.aeval (fun i => (JZ i : OpenUnitInterval → ℂ) s) p := by
    intro p s
    simp only [fp]
    rw [aeval_analyticOnUnitInterval_apply, MvPolynomial.eval_map, MvPolynomial.aeval_def]
  haveI : Countable (MvPolynomial (Fin n) k0) :=
    Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let Bad : Set OpenUnitInterval := ⋃ p ∈ {p : MvPolynomial (Fin n) k0 | fp p ≠ 0},
    {s | (fp p : OpenUnitInterval → ℂ) s = 0}
  have hBad : Bad.Countable :=
    Set.Countable.biUnion (Set.to_countable _) (fun p hp =>
      hR3b (fp p : OpenUnitInterval → ℂ) (fp p).2 (fun h => hp (Subtype.ext h)))
  have hunc : ¬ (Set.univ : Set OpenUnitInterval).Countable := by
    intro h
    have h1 := Cardinal.mk_Ioo_real (a := 0) (b := 1) (by norm_num)
    have h2 : Cardinal.mk OpenUnitInterval ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.2 (Set.countable_univ_iff.1 h)
    rw [h1] at h2
    exact absurd h2 (not_le.2 Cardinal.aleph0_lt_continuum)
  obtain ⟨s0, hs0⟩ : ∃ s0 : OpenUnitInterval, s0 ∉ Bad := by
    by_contra hc
    push_neg at hc
    exact hunc (hBad.mono (fun s _ => hc s))
  refine ⟨s0, fun p hp s => ?_⟩
  by_contra hne
  have hp0 : fp p ≠ 0 := by
    intro h
    apply hne
    rw [← hfp, h]
    rfl
  exact hs0 (Set.mem_biUnion hp0 (by show (fp p : OpenUnitInterval → ℂ) s0 = 0; rw [hfp]; exact hp))

theorem aeval_fractionRing_eq_aeval_map_algebraMap [IsDomain AnalyticOnUnitIntervalAlgebra] (k0 : IntermediateField ℚ ℂ) {n : ℕ}
    (y : Fin n → FractionRing AnalyticOnUnitIntervalAlgebra) (p : MvPolynomial (Fin n) k0) :
    MvPolynomial.aeval y p = MvPolynomial.aeval y (MvPolynomial.map (algebraMap k0 ℂ) p) :=
  (MvPolynomial.aeval_map_algebraMap ℂ y p).symm

theorem countable_k0 (K0 : IntermediateField ℚ ℂ) (hFG : K0.FG) {n : ℕ} (xm : Fin n → ℂ)
    (J : Finset (Fin n)) : Countable (algebraicCoordAdjoinField K0 xm J) := by
  obtain ⟨S, hS⟩ := hFG
  have hK0 : (K0 : Set ℂ).Countable := by
    have h := countable_adjoin (F := ℚ) (S : Set ℂ) S.countable_toSet
    rw [hS] at h
    exact Set.countable_coe_iff.1 h
  have hQb : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ).Countable :=
    (Algebraic.countable ℚ ℂ).mono (fun x hx => (mem_algebraicClosure_iff).1 hx)
  exact countable_adjoin (F := ℚ) _ ((hQb.union hK0).union ((Set.toFinite _).image xm).countable)

theorem alg_tower_k0 (k0 : IntermediateField ℚ ℂ)
    (hQb : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ⊆ k0) (x y : ℂ)
    (h : IsAlgebraic (IntermediateField.adjoin Qb ({x} : Set ℂ)) y) :
    IsAlgebraic (IntermediateField.adjoin k0 ({x} : Set ℂ)) y := by
  have hle : ∀ u ∈ IntermediateField.adjoin Qb ({x} : Set ℂ),
      u ∈ IntermediateField.adjoin k0 ({x} : Set ℂ) := by
    intro u hu
    have e1 := IntermediateField.restrictScalars_adjoin (F := ℚ)
      (algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) ({x} : Set ℂ)
    have e2 := IntermediateField.restrictScalars_adjoin (F := ℚ) k0 ({x} : Set ℂ)
    have h1 : u ∈ IntermediateField.adjoin ℚ
        (((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪ {x}) := by
      rw [← e1]
      exact hu
    have h2 : u ∈ IntermediateField.adjoin ℚ ((k0 : Set ℂ) ∪ {x}) := by
      refine IntermediateField.adjoin.mono _ _ _ ?_ h1
      intro v hv
      rcases hv with hv | hv
      · left
        exact hQb hv
      · right
        exact hv
    rw [← e2] at h2
    exact h2
  let φ : IntermediateField.adjoin Qb ({x} : Set ℂ) →+* IntermediateField.adjoin k0 ({x} : Set ℂ) :=
    { toFun := fun u => ⟨u, hle u u.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (IntermediateField.adjoin Qb ({x} : Set ℂ))
      (IntermediateField.adjoin k0 ({x} : Set ℂ)) := φ.toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin Qb ({x} : Set ℂ))
      (IntermediateField.adjoin k0 ({x} : Set ℂ)) ℂ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact h.tower_top (IntermediateField.adjoin k0 ({x} : Set ℂ))

theorem D_eq [IsDomain AnalyticOnUnitIntervalAlgebra] (D : Derivation ℂ (FractionRing AnalyticOnUnitIntervalAlgebra) (FractionRing AnalyticOnUnitIntervalAlgebra))
    (hD : ∀ f : AnalyticOnUnitIntervalAlgebra, ∃ g : AnalyticOnUnitIntervalAlgebra, (g : OpenUnitInterval → ℂ) = dt f ∧
      D (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) f) = algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) g)
    (f u w : AnalyticOnUnitIntervalAlgebra) (h : ∀ s, dt f s = dt u s * (w : OpenUnitInterval → ℂ) s) :
    D (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) f) =
      D (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) u) * algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) w := by
  obtain ⟨gf, hgf, hDf⟩ := hD f
  obtain ⟨gu, hgu, hDu⟩ := hD u
  have hg : gf = gu * w := by
    apply Subtype.ext
    funext s
    show (gf : OpenUnitInterval → ℂ) s = (gu : OpenUnitInterval → ℂ) s * (w : OpenUnitInterval → ℂ) s
    rw [hgf, hgu]
    exact h s
  rw [hDf, hDu, hg, map_mul]

theorem xOf_eq_algebraMap_of_pointwise [IsDomain AnalyticOnUnitIntervalAlgebra] (Q R X : AnalyticOnUnitIntervalAlgebra) (hQR : ∀ s, (Q : OpenUnitInterval → ℂ) s ^ 3 ≠ (R : OpenUnitInterval → ℂ) s ^ 2)
    (hX : ∀ s, 1728 * (Q : OpenUnitInterval → ℂ) s ^ 3 / ((Q : OpenUnitInterval → ℂ) s ^ 3 - (R : OpenUnitInterval → ℂ) s ^ 2) =
      (X : OpenUnitInterval → ℂ) s) (s0 : OpenUnitInterval) :
    1728 * algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) Q ^ 3 /
        (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) Q ^ 3 - algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) R ^ 2) =
      algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) X := by
  have ιinj := IsFractionRing.injective AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra)
  have hden : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) Q ^ 3 - algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) R ^ 2 ≠ 0 := by
    rw [← map_pow, ← map_pow, ← map_sub]
    intro h0
    have h1 : Q ^ 3 - R ^ 2 = 0 := ιinj (by rw [h0, map_zero])
    have h2 := congrArg (fun f : AnalyticOnUnitIntervalAlgebra => (f : OpenUnitInterval → ℂ) s0) h1
    simp only [Subalgebra.coe_sub, Subalgebra.coe_pow, Pi.sub_apply, Pi.pow_apply,
      ZeroMemClass.coe_zero, Pi.zero_apply] at h2
    exact hQR s0 (sub_eq_zero.1 h2)
  rw [div_eq_iff hden]
  have h3 : (1728 : AnalyticOnUnitIntervalAlgebra) * Q ^ 3 = X * (Q ^ 3 - R ^ 2) := by
    apply Subtype.ext
    funext s
    have hs := hX s
    have hd : (Q : OpenUnitInterval → ℂ) s ^ 3 - (R : OpenUnitInterval → ℂ) s ^ 2 ≠ 0 := sub_ne_zero.2 (hQR s)
    rw [div_eq_iff hd] at hs
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow, Pi.mul_apply,
      Pi.sub_apply, Pi.pow_apply]
    rw [← hs]
    rfl
  have h4 := congrArg (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra)) h3
  simp only [map_mul, map_sub, map_pow, map_ofNat] at h4
  exact h4

theorem exists_reps {n : ℕ} (U : Finset (Fin n)) (Rl : Fin n → Fin n → Prop)
    (hsymm : ∀ i k, Rl i k → Rl k i) (hrefl : ∀ i, Rl i i) :
    ∃ T1 : Finset (Fin n), T1 ⊆ U ∧ (∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ¬ Rl i k) ∧
      ∀ i ∈ U, ∃ k ∈ T1, Rl i k := by
  classical
  let P : Finset (Finset (Fin n)) :=
    U.powerset.filter (fun A => ∀ i ∈ A, ∀ k ∈ A, i ≠ k → ¬ Rl i k)
  have hP : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨T1, hT1P, hmax⟩ := Finset.exists_max_image P Finset.card hP
  simp only [P, Finset.mem_filter, Finset.mem_powerset] at hT1P
  refine ⟨T1, hT1P.1, hT1P.2, fun i hi => ?_⟩
  by_cases hiT : i ∈ T1
  · exact ⟨i, hiT, hrefl i⟩
  by_contra hno
  push_neg at hno
  have hins : insert i T1 ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hi hT1P.1, fun x hx y hy hxy => ?_⟩
    rw [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hno y hy
    · exact fun h => hno x hx (hsymm _ _ h)
    · exact hT1P.2 x hx y hy hxy
  have h1 := hmax _ hins
  rw [Finset.card_insert_of_notMem hiT] at h1
  omega


section gen
variable [IsDomain AnalyticOnUnitIntervalAlgebra] [FaithfulSMul ℂ (FractionRing AnalyticOnUnitIntervalAlgebra)]

theorem cl_lin_gen (S : Set (FractionRing AnalyticOnUnitIntervalAlgebra)) (p q r s w v : AnalyticOnUnitIntervalAlgebra) (s0 : OpenUnitInterval)
    (hp : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) s ∈ IntermediateField.adjoin ℂ S)
    (hw : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) w ∈ IntermediateField.adjoin ℂ S)
    (hm : p * w + q = v * (r * w + s))
    (hdet : (p : OpenUnitInterval → ℂ) s0 * (s : OpenUnitInterval → ℂ) s0 - (q : OpenUnitInterval → ℂ) s0 * (r : OpenUnitInterval → ℂ) s0 ≠ 0) :
    algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) v ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing AnalyticOnUnitIntervalAlgebra)).closure S := by
  have ιinj := IsFractionRing.injective AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra)
  have hA : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (r * w + s) ∈ IntermediateField.adjoin ℂ S := by
    rw [map_add, map_mul]
    exact add_mem (mul_mem hr hw) hs
  have hB : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (p * w + q) ∈ IntermediateField.adjoin ℂ S := by
    rw [map_add, map_mul]
    exact add_mem (mul_mem hp hw) hq
  refine mem_cl_lin S _ _ _ hA hB ?_ ?_
  · by_contra hc
    push_neg at hc
    obtain ⟨hA0, hB0⟩ := hc
    have hA1 : (r : OpenUnitInterval → ℂ) s0 * (w : OpenUnitInterval → ℂ) s0 + (s : OpenUnitInterval → ℂ) s0 = 0 :=
      congrArg (fun f : AnalyticOnUnitIntervalAlgebra => (f : OpenUnitInterval → ℂ) s0) (ιinj (hA0.trans (map_zero _).symm))
    have hB1 : (p : OpenUnitInterval → ℂ) s0 * (w : OpenUnitInterval → ℂ) s0 + (q : OpenUnitInterval → ℂ) s0 = 0 :=
      congrArg (fun f : AnalyticOnUnitIntervalAlgebra => (f : OpenUnitInterval → ℂ) s0) (ιinj (hB0.trans (map_zero _).symm))
    apply hdet
    linear_combination ((p : OpenUnitInterval → ℂ) s0) * hA1 - ((r : OpenUnitInterval → ℂ) s0) * hB1
  · rw [← map_mul]
    exact congrArg (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra)) (by rw [hm]; exact mul_comm _ _)

theorem cl_quad_gen (S : Set (FractionRing AnalyticOnUnitIntervalAlgebra)) (p q r s v : AnalyticOnUnitIntervalAlgebra) (s0 : OpenUnitInterval)
    (hp : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) s ∈ IntermediateField.adjoin ℂ S)
    (hm : p * v + q = v * (r * v + s)) (hr0 : (r : OpenUnitInterval → ℂ) s0 ≠ 0) :
    algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) v ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing AnalyticOnUnitIntervalAlgebra)).closure S := by
  have ιinj := IsFractionRing.injective AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra)
  refine mem_cl_quad S _ (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) r)
    (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) s - algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) p)
    (- algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) q) hr (sub_mem hs hp) (neg_mem hq) ?_ ?_
  · intro h0
    exact hr0 (congrArg (fun f : AnalyticOnUnitIntervalAlgebra => (f : OpenUnitInterval → ℂ) s0) (ιinj (h0.trans (map_zero _).symm)))
  · have h2 := congrArg (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra)) hm
    simp only [map_add, map_mul] at h2
    linear_combination (-1 : FractionRing AnalyticOnUnitIntervalAlgebra) * h2

theorem cl_const_gen (S : Set (FractionRing AnalyticOnUnitIntervalAlgebra)) (p q r s w : AnalyticOnUnitIntervalAlgebra) (c : ℂ) (s0 : OpenUnitInterval)
    (hp : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) s ∈ IntermediateField.adjoin ℂ S)
    (hm : p * w + q = algebraMap ℂ AnalyticOnUnitIntervalAlgebra c * (r * w + s))
    (hdet : (p : OpenUnitInterval → ℂ) s0 * (s : OpenUnitInterval → ℂ) s0 - (q : OpenUnitInterval → ℂ) s0 * (r : OpenUnitInterval → ℂ) s0 ≠ 0) :
    algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) w ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing AnalyticOnUnitIntervalAlgebra)).closure S := by
  have ιinj := IsFractionRing.injective AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra)
  have hc : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (algebraMap ℂ AnalyticOnUnitIntervalAlgebra c) ∈ IntermediateField.adjoin ℂ S := by
    rw [← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ _
  have hA : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (p - algebraMap ℂ AnalyticOnUnitIntervalAlgebra c * r) ∈
      IntermediateField.adjoin ℂ S := by
    rw [map_sub, map_mul]
    exact sub_mem hp (mul_mem hc hr)
  have hB : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (algebraMap ℂ AnalyticOnUnitIntervalAlgebra c * s - q) ∈
      IntermediateField.adjoin ℂ S := by
    rw [map_sub, map_mul]
    exact sub_mem (mul_mem hc hs) hq
  refine mem_cl_lin S _ _ _ hA hB ?_ ?_
  · by_contra hcon
    push_neg at hcon
    obtain ⟨hA0, hB0⟩ := hcon
    have hA1 : (p : OpenUnitInterval → ℂ) s0 - c * (r : OpenUnitInterval → ℂ) s0 = 0 :=
      congrArg (fun f : AnalyticOnUnitIntervalAlgebra => (f : OpenUnitInterval → ℂ) s0) (ιinj (hA0.trans (map_zero _).symm))
    have hB1 : c * (s : OpenUnitInterval → ℂ) s0 - (q : OpenUnitInterval → ℂ) s0 = 0 :=
      congrArg (fun f : AnalyticOnUnitIntervalAlgebra => (f : OpenUnitInterval → ℂ) s0) (ιinj (hB0.trans (map_zero _).symm))
    apply hdet
    linear_combination ((s : OpenUnitInterval → ℂ) s0) * hA1 + ((r : OpenUnitInterval → ℂ) s0) * hB1
  · rw [← map_mul]
    exact congrArg (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra)) (by linear_combination hm)

end gen

theorem cl_bound [IsDomain AnalyticOnUnitIntervalAlgebra] [FaithfulSMul ℂ (FractionRing AnalyticOnUnitIntervalAlgebra)] {n : ℕ} (T Cm : Finset (Fin n)) (a : Fin n → Fin n)
    (Gs : Finset (MvPolynomial (Fin n) ℂ)) (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (z : ℝ → Fin n → ℂ) (xm : Fin n → ℂ) (hSh : Shape T Cm a xm) (hArc : IsArc Gs a Cm g z)
    (J : Finset (Fin n)) (hJ : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i)
    (Z : Fin n → AnalyticOnUnitIntervalAlgebra) (hZ : ∀ i s, (Z i : OpenUnitInterval → ℂ) s = z s i) :
    ∃ S : Set (FractionRing AnalyticOnUnitIntervalAlgebra),
      ZilberPinkModular.rk ℂ S ≤ 1 + ((T.card - ((J \ Cm).image a).card : ℕ) : ℕ∞) ∧
      ∀ i, algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (Z i) ∈
        (AlgebraicIndependent.matroid ℂ (FractionRing AnalyticOnUnitIntervalAlgebra)).closure S := by
  classical
  obtain ⟨hgA, -, -, hpt, hH⟩ := hArc
  obtain ⟨-, hCma, -, hoff⟩ := hSh
  have hIoo : ∀ s : OpenUnitInterval, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  let s0 : OpenUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ιinj := IsFractionRing.injective AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra)
  let M := AlgebraicIndependent.matroid ℂ (FractionRing AnalyticOnUnitIntervalAlgebra)
  let Gm : Fin n → Fin 2 → Fin 2 → AnalyticOnUnitIntervalAlgebra := fun i r s =>
    ⟨fun u => g u i r s, mem_analyticOnUnitIntervalAlgebra_of_analyticOnNhd _ (hgA i r s).2⟩
  let Gset : Set (FractionRing AnalyticOnUnitIntervalAlgebra) :=
    Set.range (fun q : Fin n × Fin 2 × Fin 2 => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (Gm q.1 q.2.1 q.2.2))
  let X := (J \ Cm).image a
  let Zs : Set (FractionRing AnalyticOnUnitIntervalAlgebra) := (fun k => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (Z k)) '' ↑(T \ X)
  have hXT : X ⊆ T := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    exact (hoff j (Finset.mem_sdiff.1 hj).2).1
  have hGmem : ∀ S : Set (FractionRing AnalyticOnUnitIntervalAlgebra), Gset ⊆ S → ∀ i r s,
      algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (Gm i r s) ∈ IntermediateField.adjoin ℂ S :=
    fun S hS i r s => IntermediateField.subset_adjoin ℂ S (hS ⟨(i, r, s), rfl⟩)
  have hmob : ∀ i, Gm i 0 0 * Z (a i) + Gm i 0 1 = Z i * (Gm i 1 0 * Z (a i) + Gm i 1 1) := by
    intro i
    apply Subtype.ext
    funext s
    show g s i 0 0 * (Z (a i) : OpenUnitInterval → ℂ) s + g s i 0 1 =
      (Z i : OpenUnitInterval → ℂ) s * (g s i 1 0 * (Z (a i) : OpenUnitInterval → ℂ) s + g s i 1 1)
    rw [hZ, hZ]
    exact ((hpt s (hIoo s)).2 i).2.2.1
  have hdet : ∀ i (s : OpenUnitInterval), g s i 0 0 * g s i 1 1 - g s i 0 1 * g s i 1 0 ≠ 0 := by
    intro i s
    rw [← Matrix.det_fin_two]
    exact ((hpt s (hIoo s)).2 i).2.1
  have hdet' : ∀ i, (Gm i 0 0 : OpenUnitInterval → ℂ) s0 * (Gm i 1 1 : OpenUnitInterval → ℂ) s0 -
      (Gm i 0 1 : OpenUnitInterval → ℂ) s0 * (Gm i 1 0 : OpenUnitInterval → ℂ) s0 ≠ 0 := fun i => hdet i s0
  have hlin : ∀ i, ∀ S : Set (FractionRing AnalyticOnUnitIntervalAlgebra), Gset ⊆ S →
      algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (Z (a i)) ∈ S →
        algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (Z i) ∈ M.closure S := fun i S hGS hZS =>
    cl_lin_gen S _ _ _ _ _ _ s0 (hGmem S hGS _ _ _) (hGmem S hGS _ _ _) (hGmem S hGS _ _ _)
      (hGmem S hGS _ _ _) (IntermediateField.subset_adjoin ℂ S hZS) (hmob i) (hdet' i)
  have hcm : ∀ i ∈ Cm, ∀ S : Set (FractionRing AnalyticOnUnitIntervalAlgebra), Gset ⊆ S →
      algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (Z i) ∈ M.closure S := by
    intro i hi S hGS
    have hm := hmob i
    rw [hCma i hi] at hm
    exact cl_quad_gen S _ _ _ _ _ s0 (hGmem S hGS _ _ _) (hGmem S hGS _ _ _) (hGmem S hGS _ _ _)
      (hGmem S hGS _ _ _) hm (((hpt s0 (hIoo s0)).2 i).2.2.2 hi)
  have hjc : ∀ j ∈ J, j ∉ Cm → ∀ S : Set (FractionRing AnalyticOnUnitIntervalAlgebra), Gset ⊆ S →
      algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (Z (a j)) ∈ M.closure S := by
    intro j hj _ S hGS
    have hconst : Z j = algebraMap ℂ AnalyticOnUnitIntervalAlgebra (z 0 j) := by
      apply Subtype.ext
      funext s
      show (Z j : OpenUnitInterval → ℂ) s = z 0 j
      rw [hZ]
      exact (hJ j).1 hj s (hIoo s)
    have hm := hmob j
    rw [hconst] at hm
    exact cl_const_gen S _ _ _ _ _ _ s0 (hGmem S hGS _ _ _) (hGmem S hGS _ _ _) (hGmem S hGS _ _ _)
      (hGmem S hGS _ _ _) hm (hdet' j)
  have hZcl : ∀ i, algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (Z i) ∈ M.closure (Gset ∪ Zs) := by
    intro i
    by_cases hi : i ∈ Cm
    · exact hcm i hi _ Set.subset_union_left
    · obtain ⟨haT, -, -⟩ := hoff i hi
      have hZa : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (Z (a i)) ∈ M.closure (Gset ∪ Zs) := by
        by_cases hX : a i ∈ X
        · obtain ⟨j, hj, hja⟩ := Finset.mem_image.1 hX
          rw [Finset.mem_sdiff] at hj
          rw [← hja]
          exact hjc j hj.1 hj.2 _ Set.subset_union_left
        · exact M.subset_closure _ (Set.subset_univ _)
            (Or.inr ⟨a i, Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨haT, hX⟩), rfl⟩)
      have h1 := hlin i (Gset ∪ {algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (Z (a i))})
        Set.subset_union_left (Or.inr rfl)
      exact M.closure_subset_closure_of_subset_closure
        (Set.union_subset (Set.subset_union_left.trans (M.subset_closure _ (Set.subset_univ _)))
          (Set.singleton_subset_iff.2 hZa)) h1
  have hG1 : ZilberPinkModular.rk ℂ Gset ≤ 1 := by
    apply rk_le_one_of_pairs
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ _
    obtain ⟨H, hH0, hHe⟩ := hH p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2
    exact ⟨H, hH0, (aeval_pair_fractionRing_analytic_eq_zero_iff _ _ H).2 (fun s => hHe s (hIoo s))⟩
  have hZs : ZilberPinkModular.rk ℂ Zs ≤ ((T.card - X.card : ℕ) : ℕ∞) := by
    refine (M.eRk_le_encard Zs).trans ((Set.encard_image_le _ _).trans ?_)
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_sdiff_of_subset hXT]
  refine ⟨Gset ∪ Zs, ?_, hZcl⟩
  calc ZilberPinkModular.rk ℂ (Gset ∪ Zs) ≤ ZilberPinkModular.rk ℂ Gset + ZilberPinkModular.rk ℂ Zs := M.eRk_union_le_eRk_add_eRk _ _
    _ ≤ 1 + ((T.card - X.card : ℕ) : ℕ∞) := add_le_add hG1 hZs

theorem axSchanuel_j_for_analytic_arcs [IsDomain AnalyticOnUnitIntervalAlgebra] [FaithfulSMul ℂ (FractionRing AnalyticOnUnitIntervalAlgebra)] (hASj : ZilberPinkModular.AxSchanuelModularJ) (hR3c : R3c)
    (hR4 : R4) (hT1 : T1) (hJ4b : ZilberPinkModularCurves.J.J4b) (hJ1 : ZilberPinkModularCurves.P.J1) {n : ℕ} (T Cm : Finset (Fin n))
    (a : Fin n → Fin n) (Gs : Finset (MvPolynomial (Fin n) ℂ))
    (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) (xm : Fin n → ℂ)
    (hSh : Shape T Cm a xm) (hArc : IsArc Gs a Cm g z) (J : Finset (Fin n))
    (hJ : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i) (T1 : Finset (Fin n))
    (hT1J : Disjoint T1 J) (hT1ne : T1.Nonempty)
    (hpw : ∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, ModRel N (ZilberPinkModular.modularJComplex (z t i)) (ZilberPinkModular.modularJComplex (z t k)))
    (Z JZ : Fin n → AnalyticOnUnitIntervalAlgebra) (hZ : ∀ i s, (Z i : OpenUnitInterval → ℂ) s = z s i)
    (hJZ : ∀ i s, (JZ i : OpenUnitInterval → ℂ) s = ZilberPinkModular.modularJComplex (z s i)) :
    (T1.card : ℕ∞) ≤ ((T.card - ((J \ Cm).image a).card : ℕ) : ℕ∞) +
      ZilberPinkModular.rk ℂ ((fun i => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (JZ i)) '' ↑T1) := by
  classical
  have hArc0 := hArc
  obtain ⟨-, hzA, -, hpt, -⟩ := hArc
  have him : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < (z t i).im := fun t ht i => ((hpt t ht).2 i).1
  have hIoo : ∀ s : OpenUnitInterval, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  let s0 : OpenUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ιinj := IsFractionRing.injective AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra)
  let M := AlgebraicIndependent.matroid ℂ (FractionRing AnalyticOnUnitIntervalAlgebra)
  have hz : ∀ i (s : OpenUnitInterval), 0 < ((Z i : OpenUnitInterval → ℂ) s).im := fun i s => by
    rw [hZ]
    exact him s (hIoo s) i
  have hncI : ∀ i, i ∉ J → ∃ s s' : OpenUnitInterval, (Z i : OpenUnitInterval → ℂ) s ≠ (Z i : OpenUnitInterval → ℂ) s' := by
    intro i hi
    by_contra hc
    push_neg at hc
    apply hi
    rw [hJ]
    exact const_of_Ioo (hzA i).1 (fun s s' => by
      show z s i = z s' i
      rw [← hZ, ← hZ]
      exact hc s s')
  have hR4i := fun i => hR4 (Z i : OpenUnitInterval → ℂ) (Z i).2 (hz i)
  let tA : Fin n → AnalyticOnUnitIntervalAlgebra := fun i => ⟨_, (hR4i i).1⟩
  let PA : Fin n → AnalyticOnUnitIntervalAlgebra := fun i => ⟨_, (hR4i i).2.1⟩
  let QA : Fin n → AnalyticOnUnitIntervalAlgebra := fun i => ⟨_, (hR4i i).2.2.1⟩
  let RA : Fin n → AnalyticOnUnitIntervalAlgebra := fun i => ⟨_, (hR4i i).2.2.2.1⟩
  have heqs : ∀ i (s : OpenUnitInterval),
      dt (PA i) s = dt (tA i) s * ((PA i : OpenUnitInterval → ℂ) s ^ 2 - (QA i : OpenUnitInterval → ℂ) s) ∧
      dt (QA i) s = dt (tA i) s * (4 * ((PA i : OpenUnitInterval → ℂ) s * (QA i : OpenUnitInterval → ℂ) s -
        (RA i : OpenUnitInterval → ℂ) s)) ∧
      dt (RA i) s = dt (tA i) s * (6 * ((PA i : OpenUnitInterval → ℂ) s * (RA i : OpenUnitInterval → ℂ) s -
        (QA i : OpenUnitInterval → ℂ) s ^ 2)) ∧
      (QA i : OpenUnitInterval → ℂ) s ^ 3 ≠ (RA i : OpenUnitInterval → ℂ) s ^ 2 ∧
      1728 * (QA i : OpenUnitInterval → ℂ) s ^ 3 / ((QA i : OpenUnitInterval → ℂ) s ^ 3 - (RA i : OpenUnitInterval → ℂ) s ^ 2) =
        (JZ i : OpenUnitInterval → ℂ) s := by
    intro i s
    have h := (hR4i i).2.2.2.2.1 s
    dsimp only at h
    obtain ⟨e1, e2, e3, e4, e5⟩ := h
    refine ⟨e1, e2, e3, e4, ?_⟩
    rw [hJZ, ← hZ]
    exact e5
  set c0 : ℂ := 2 * ↑Real.pi * Complex.I / 12 with hyp372
  have hc0 : c0 ≠ 0 := by
    rw [hyp372]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) (by norm_num)
  have htA : ∀ j, tA j = algebraMap ℂ AnalyticOnUnitIntervalAlgebra c0 * Z j := by
    intro j
    apply Subtype.ext
    funext s
    show 2 * ↑Real.pi * Complex.I * (Z j : OpenUnitInterval → ℂ) s / 12 = c0 * (Z j : OpenUnitInterval → ℂ) s
    rw [hyp372]
    ring
  have htt : ∀ j, algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (tA j) =
      algebraMap ℂ (FractionRing AnalyticOnUnitIntervalAlgebra) c0 * algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (Z j) := by
    intro j
    rw [htA, map_mul, ← IsScalarTower.algebraMap_apply]
  unfold R3c at hR3c
  obtain ⟨D, hD1, hD2⟩ := @hR3c inferInstance
  haveI : Nonempty T1 := ⟨⟨hT1ne.choose, hT1ne.choose_spec⟩⟩
  have hDt : ∀ i : T1, D (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (tA i)) ≠ 0 := by
    intro i h0
    obtain ⟨c, hc⟩ := hD2 _ h0
    rw [IsScalarTower.algebraMap_apply ℂ AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra)] at hc
    have hc2 := ιinj hc
    obtain ⟨s, s', hss⟩ := hncI i (Finset.disjoint_left.1 hT1J i.2)
    have e1 : c = 2 * ↑Real.pi * Complex.I * (Z i : OpenUnitInterval → ℂ) s / 12 :=
      congrArg (fun f : AnalyticOnUnitIntervalAlgebra => (f : OpenUnitInterval → ℂ) s) hc2
    have e2 : c = 2 * ↑Real.pi * Complex.I * (Z i : OpenUnitInterval → ℂ) s' / 12 :=
      congrArg (fun f : AnalyticOnUnitIntervalAlgebra => (f : OpenUnitInterval → ℂ) s') hc2
    apply hss
    have h3 := e1.symm.trans e2
    rw [div_left_inj' (by norm_num : (12 : ℂ) ≠ 0)] at h3
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) h3
  have hQR : ∀ i : T1, algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (QA i) ^ 3 ≠
      algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (RA i) ^ 2 := by
    intro i h0
    rw [← map_pow, ← map_pow] at h0
    have h1 := ιinj h0
    have h2 : (QA i : OpenUnitInterval → ℂ) s0 ^ 3 = (RA i : OpenUnitInterval → ℂ) s0 ^ 2 :=
      congrArg (fun f : AnalyticOnUnitIntervalAlgebra => (f : OpenUnitInterval → ℂ) s0) h1
    exact (heqs i s0).2.2.2.1 h2
  have hEq : ∀ i : T1,
      D (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (PA i)) = D (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (tA i)) *
        (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (PA i) ^ 2 - algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (QA i)) ∧
      D (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (QA i)) = D (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (tA i)) *
        (4 * (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (PA i) * algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (QA i) -
          algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (RA i))) ∧
      D (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (RA i)) = D (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (tA i)) *
        (6 * (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (PA i) * algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (RA i) -
          algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (QA i) ^ 2)) := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [D_eq D hD1 (PA i) (tA i) (PA i ^ 2 - QA i) (fun s => (heqs i s).1), map_sub, map_pow]
    · rw [D_eq D hD1 (QA i) (tA i) (algebraMap ℂ AnalyticOnUnitIntervalAlgebra 4 * (PA i * QA i - RA i))
        (fun s => (heqs i s).2.1), map_mul, ← IsScalarTower.algebraMap_apply, map_ofNat,
        map_sub, map_mul]
    · rw [D_eq D hD1 (RA i) (tA i) (algebraMap ℂ AnalyticOnUnitIntervalAlgebra 6 * (PA i * RA i - QA i ^ 2))
        (fun s => (heqs i s).2.2.1), map_mul, ← IsScalarTower.algebraMap_apply, map_ofNat,
        map_sub, map_mul, map_pow]
  have hxx : ∀ i : T1, ZilberPinkModular.jInvariantOfEisenstein (fun j : T1 => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (QA j))
      (fun j : T1 => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (RA j)) i =
        algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (JZ i) := fun i =>
    xOf_eq_algebraMap_of_pointwise (QA i) (RA i) (JZ i) (fun s => (heqs i s).2.2.2.1) (fun s => (heqs i s).2.2.2.2) s0
  rcases hASj ℂ (FractionRing AnalyticOnUnitIntervalAlgebra) D hD2 T1 (fun i => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (tA i))
      (fun i => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (PA i)) (fun i => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (QA i))
      (fun i => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (RA i)) hDt hQR hEq with hA | ⟨i, k, hik, hr1, hr2⟩
  · have hrx : Set.range (ZilberPinkModular.jInvariantOfEisenstein (fun j : T1 => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (QA j))
        (fun j : T1 => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (RA j))) =
          (fun i => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (JZ i)) '' ↑T1 := by
      ext u
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, i.2, (hxx i).symm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, hxx ⟨i, hi⟩⟩
    obtain ⟨S, hS, hZS⟩ := cl_bound T Cm a Gs g z xm hSh hArc0 J hJ Z hZ
    have htS : Set.range (fun i : T1 => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (tA i)) ⊆ M.closure S := by
      rintro _ ⟨i, rfl⟩
      have h1 : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (tA i) ∈
          M.closure {algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (Z i)} := by
        apply mem_cl_of_mem_adjoin
        rw [htt]
        exact mul_mem (IntermediateField.algebraMap_mem _ _)
          (IntermediateField.subset_adjoin _ _ rfl)
      exact M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.2 (hZS i)) h1
    have hrt : ZilberPinkModular.rk ℂ (Set.range fun i : T1 => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (tA i)) ≤
        1 + ((T.card - ((J \ Cm).image a).card : ℕ) : ℕ∞) :=
      ((M.eRk_mono htS).trans (M.eRk_closure_eq S).le).trans hS
    rw [hrx, Fintype.card_coe] at hA
    have h := hA.trans (add_le_add hrt le_rfl)
    generalize ZilberPinkModular.rk ℂ ((fun i => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (JZ i)) '' ↑T1) = r at h ⊢
    induction r using ENat.recTopCoe with
    | top => simp
    | coe r =>
      norm_cast at h ⊢
      omega
  · exfalso
    have hik' : (i : Fin n) ≠ k := fun h => hik (Subtype.ext h)
    beta_reduce at hr1 hr2
    obtain ⟨H, hH0, hHe⟩ := dep_of_rk_pair _ _ hr1
    rw [htt, htt] at hHe
    obtain ⟨H', hH'0, hH'e⟩ := scale_pair c0 hc0 _ _ H hH0 hHe
    rw [aeval_pair_fractionRing_analytic_eq_zero_iff] at hH'e
    obtain ⟨G, hG0, hGe⟩ := dep_of_rk_pair _ _ hr2
    rw [hxx, hxx, aeval_pair_fractionRing_analytic_eq_zero_iff] at hGe
    obtain ⟨N, -, hN⟩ := hT1 (Z i) (Z k) (Z i).2 (Z k).2 (hz i) (hz k)
      (hncI i (Finset.disjoint_left.1 hT1J i.2)) (hncI k (Finset.disjoint_left.1 hT1J k.2))
      H' G hH'0 hG0 hH'e (fun s => by rw [hZ, hZ, ← hJZ, ← hJZ]; exact hGe s)
    refine hpw i i.2 k k.2 hik' N (modRel_Icc hJ4b N _ _
      (continuousOn_jInvariant_comp hJ1 _ (hzA i).1 (fun t ht => him t ht i))
      (continuousOn_jInvariant_comp hJ1 _ (hzA k).1 (fun t ht => him t ht k)) (fun t ht => ?_))
    have h5 := hN ⟨t, ht⟩
    rw [hZ, hZ] at h5
    exact h5

theorem K3_of (hR1d : ZilberPinkModular.S.R1d) (hR1e : ZilberPinkModular.S.R1e) (hR3a : R3a) (hR3b : R3b) (hR3c : R3c)
    (hR3d : R3d) (hR4 : R4) (hT1 : T1) (hT6 : T6) (hJ1 : ZilberPinkModularCurves.P.J1) (hJ4b : ZilberPinkModularCurves.J.J4b)
    (hModularRelSymm : ZilberPinkModularCurves.J.ModularRelSymm) : K3 := by
  intro hASj n K0 hFG T Cm a Gs g z xm hSh hArc hz0
  classical
  haveI : IsDomain AnalyticOnUnitIntervalAlgebra := hR3a
  haveI : FaithfulSMul ℂ (FractionRing AnalyticOnUnitIntervalAlgebra) :=
    (faithfulSMul_iff_algebraMap_injective ℂ (FractionRing AnalyticOnUnitIntervalAlgebra)).2
      (algebraMap ℂ (FractionRing AnalyticOnUnitIntervalAlgebra)).injective
  have hArc0 := hArc
  obtain ⟨-, hzA, hnc, hpt, -⟩ := hArc
  have him : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < (z t i).im := fun t ht i => ((hpt t ht).2 i).1
  have hIoo : ∀ s : OpenUnitInterval, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  have ιinj := IsFractionRing.injective AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra)
  let Z : Fin n → AnalyticOnUnitIntervalAlgebra := fun i => ⟨fun s => z s i, mem_analyticOnUnitIntervalAlgebra_of_analyticOnNhd _ (hzA i).2⟩
  have hZ : ∀ i s, (Z i : OpenUnitInterval → ℂ) s = z s i := fun _ _ => rfl
  let JZ : Fin n → AnalyticOnUnitIntervalAlgebra := fun i => ⟨fun s => ZilberPinkModular.modularJComplex (z s i), mem_analyticOnUnitIntervalAlgebra_of_analyticOnNhd _ (fun t ht =>
    analyticAt_jInvariant_comp hJ1 _ t ((hzA i).2 t ht) (him t (Set.Ioo_subset_Icc_self ht) i))⟩
  have hJZ : ∀ i s, (JZ i : OpenUnitInterval → ℂ) s = ZilberPinkModular.modularJComplex (z s i) := fun _ _ => rfl
  let J : Finset (Fin n) :=
    Finset.univ.filter (fun i => ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i)
  have hJ : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i := fun i => by simp [J]
  have hJne : J ≠ Finset.univ := by
    intro h
    obtain ⟨t, ht, hne⟩ := hnc
    apply hne
    funext i
    exact (hJ i).1 (h ▸ Finset.mem_univ i) t ht
  have hncZ : ∀ i, i ∉ J → ∃ s s' : OpenUnitInterval, z s i ≠ z s' i := by
    intro i hi
    by_contra hc
    push_neg at hc
    apply hi
    rw [hJ]
    exact const_of_Ioo (hzA i).1 hc
  let Rl : Fin n → Fin n → Prop := fun i k =>
    ∃ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ModRel N (ZilberPinkModular.modularJComplex (z t i)) (ZilberPinkModular.modularJComplex (z t k))
  obtain ⟨T1, hT1U, hyp298, hyp296⟩ := exists_reps (Finset.univ \ J) Rl
    (fun i k ⟨N, h⟩ => ⟨N, fun t ht => hModularRelSymm _ _ _ (h t ht)⟩)
    (fun i => (⟨1, fun t ht => modRel_one_modularJComplex_self (him t ht i)⟩ :
      ∃ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ModRel N (ZilberPinkModular.modularJComplex (z t i)) (ZilberPinkModular.modularJComplex (z t i))))
  have hT1J : Disjoint T1 J := by
    rw [Finset.disjoint_left]
    intro i hi hiJ
    exact (Finset.mem_sdiff.1 (hT1U hi)).2 hiJ
  have hT1ne : T1.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, i ∉ J := by
      by_contra h
      push_neg at h
      exact hJne (Finset.eq_univ_of_forall h)
    obtain ⟨k, hk, -⟩ := hyp296 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)
    exact ⟨k, hk⟩
  have hpw : ∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, ModRel N (ZilberPinkModular.modularJComplex (z t i)) (ZilberPinkModular.modularJComplex (z t k)) :=
    fun i hi k hk hik N hN => hyp298 i hi k hk hik ⟨N, hN⟩
  have hcore := axSchanuel_j_for_analytic_arcs hASj hR3c hR4 hT1 hJ4b hJ1 T Cm a Gs g z xm hSh hArc0 J hJ T1 hT1J
    hT1ne hpw Z JZ hZ hJZ
  haveI : Countable (algebraicCoordAdjoinField K0 xm J) := countable_k0 K0 hFG xm J
  obtain ⟨s0, hs0⟩ := exists_generic hR3b (algebraicCoordAdjoinField K0 xm J) JZ
  let x0 : Fin n → ℂ := fun i => ZilberPinkModular.modularJComplex (z s0 i)
  have hiff : ∀ p : MvPolynomial (Fin n) (algebraicCoordAdjoinField K0 xm J), MvPolynomial.aeval x0 p = 0 ↔
      MvPolynomial.aeval (fun i => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (JZ i)) p = 0 := by
    intro p
    rw [aeval_fractionRing_eq_aeval_map_algebraMap, aeval_fractionRing_analytic_eq_zero_iff]
    constructor
    · intro h s
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact hs0 p h s
    · intro h
      have h1 := h s0
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at h1
      exact h1
  have hrkeq := hR1e (algebraicCoordAdjoinField K0 xm J) ℂ (FractionRing AnalyticOnUnitIntervalAlgebra) (Fin n) x0
    (fun i => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (JZ i)) hiff ↑T1
  have hrkle := hR1d (algebraicCoordAdjoinField K0 xm J) ℂ (FractionRing AnalyticOnUnitIntervalAlgebra)
    ((fun i => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (JZ i)) '' ↑T1)
  obtain ⟨I', hI'⟩ :=
    ((AlgebraicIndependent.matroid (algebraicCoordAdjoinField K0 xm J) ℂ).comap x0).exists_isBasis' (↑T1 : Set (Fin n))
  obtain ⟨I, rfl⟩ : ∃ I : Finset (Fin n), (↑I : Set (Fin n)) = I' :=
    ⟨(Set.toFinite I').toFinset, Set.Finite.coe_toFinset _⟩
  have hIT1 : I ⊆ T1 := fun i hi => Finset.mem_coe.1 (hI'.subset (Finset.mem_coe.2 hi))
  have hIcard : (I.card : ℕ∞) = ZilberPinkModular.rk (algebraicCoordAdjoinField K0 xm J) (x0 '' ↑T1) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, hI'.encard_eq_eRk, Matroid.eRk_comap]
    rfl
  have hxrk : ZilberPinkModular.rk ℂ ((fun i => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (JZ i)) '' ↑T1) ≤ (I.card : ℕ∞) :=
    hrkle.trans (hrkeq.symm.trans hIcard.symm).le
  have hindep : AlgebraicIndependent (algebraicCoordAdjoinField K0 xm J) (fun i : I => x0 i) := by
    have h := hI'.indep
    rw [Matroid.comap_indep_iff] at h
    exact (algebraicIndependent_image h.2).2 (AlgebraicIndependent.matroid_indep_iff.mp h.1)
  have hcl : ∀ k ∈ T1, x0 k ∈ (AlgebraicIndependent.matroid (algebraicCoordAdjoinField K0 xm J) ℂ).closure (x0 '' ↑I) := by
    intro k hk
    have h1 : (↑T1 : Set (Fin n)) ⊆
        ((AlgebraicIndependent.matroid (algebraicCoordAdjoinField K0 xm J) ℂ).comap x0).closure ↑I := by
      rw [hI'.closure_eq_closure]
      exact Matroid.subset_closure _ _ (by simp)
    have h := h1 (Finset.mem_coe.2 hk)
    rw [Matroid.comap_closure_eq] at h
    exact h
  have hIne : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hI0
    obtain ⟨k, hk⟩ := hT1ne
    have hkJ : k ∉ J := Finset.disjoint_left.1 hT1J hk
    have hnc4 := (hR4 (Z k : OpenUnitInterval → ℂ) (Z k).2 (fun s => him s (hIoo s) k)).2.2.2.2.2
    obtain ⟨s, s', hss⟩ := hnc4 (hncZ k hkJ)
    have htr : Transcendental ℂ (JZ k) := hR3d (JZ k) ⟨s, s', hss⟩
    have htr' : Transcendental ℂ (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (JZ k)) :=
      (transcendental_algebraMap_iff ιinj).2 htr
    have hind : (AlgebraicIndependent.matroid ℂ (FractionRing AnalyticOnUnitIntervalAlgebra)).Indep
        {algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (JZ k)} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact algebraicIndependent_unique_type_iff.mpr htr'
    have hsub : {algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (JZ k)} ⊆
        (fun i => algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (JZ i)) '' ↑T1 :=
      Set.singleton_subset_iff.2 ⟨k, hk, rfl⟩
    have h1 := hind.encard_le_eRk_of_subset hsub
    rw [Set.encard_singleton] at h1
    have h2 : (1 : ℕ∞) ≤ (I.card : ℕ∞) := h1.trans hxrk
    rw [hI0] at h2
    exact absurd h2 (by simp)
  have hQbk0 : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ⊆ algebraicCoordAdjoinField K0 xm J :=
    fun x hx => IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inl hx))
  have hxmk0 : ∀ i ∈ J, xm i ∈ algebraicCoordAdjoinField K0 xm J := fun i hi =>
    IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, Finset.mem_coe.2 hi, rfl⟩)
  have hx0J : ∀ i ∈ J, x0 i = xm i := by
    intro i hi
    show ZilberPinkModular.modularJComplex (z s0 i) = xm i
    rw [(hJ i).1 hi s0 (hIoo s0)]
    exact congrFun hz0 i
  have halg : ∀ i, x0 i ∈ (AlgebraicIndependent.matroid (algebraicCoordAdjoinField K0 xm J) ℂ).closure (x0 '' ↑I) := by
    intro i
    by_cases hiJ : i ∈ J
    · rw [mem_cl_iff]
      have hmem : x0 i ∈ IntermediateField.adjoin (algebraicCoordAdjoinField K0 xm J) (x0 '' ↑I) := by
        rw [hx0J i hiJ]
        exact IntermediateField.algebraMap_mem _ (⟨xm i, hxmk0 i hiJ⟩ : algebraicCoordAdjoinField K0 xm J)
      exact isAlgebraic_algebraMap
        (⟨x0 i, hmem⟩ : IntermediateField.adjoin (algebraicCoordAdjoinField K0 xm J) (x0 '' ↑I))
    · obtain ⟨k, hk, N, hN⟩ := hyp296 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hiJ⟩)
      have h1 : ModRel N (x0 k) (x0 i) := hModularRelSymm _ _ _ (hN s0 (hIoo s0))
      have h2 := alg_tower_k0 (algebraicCoordAdjoinField K0 xm J) hQbk0 _ _ (hT6 N _ _ h1)
      have h3 : x0 i ∈ (AlgebraicIndependent.matroid (algebraicCoordAdjoinField K0 xm J) ℂ).closure {x0 k} :=
        (mem_cl_iff _ _).2 h2
      exact (AlgebraicIndependent.matroid (algebraicCoordAdjoinField K0 xm J) ℂ).closure_subset_closure_of_subset_closure
        (Set.singleton_subset_iff.2 (hcl k hk)) h3
  have hF : ∀ F : MvPolynomial (Fin n) (algebraicCoordAdjoinField K0 xm J),
      MvPolynomial.aeval x0 F = 0 → MvPolynomial.aeval xm F = 0 := by
    intro F hF0
    have hall := hs0 F hF0
    let y : ℝ → Fin n → ℂ := fun t i => ZilberPinkModular.modularJComplex (z t i)
    have hc : ContinuousOn y (Set.Icc 0 1) :=
      continuousOn_pi.2 (fun i => continuousOn_jInvariant_comp hJ1 _ (hzA i).1 (fun t ht => him t ht i))
    have he : (fun t => MvPolynomial.aeval (y t) F) =
        fun t => MvPolynomial.eval (y t) (MvPolynomial.map (algebraMap (algebraicCoordAdjoinField K0 xm J) ℂ) F) := by
      funext t
      rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
    have hyc : ContinuousOn (fun t => MvPolynomial.aeval (y t) F) (Set.Icc 0 1) := by
      rw [he]
      exact (MvPolynomial.continuous_eval _).comp_continuousOn hc
    have h0 := eq_on_Icc hyc continuousOn_const (fun t ht => hall ⟨t, ht⟩) 0 ⟨le_rfl, zero_le_one⟩
    have hxm : xm = y 0 := hz0.symm
    exact (congrArg (fun v : Fin n → ℂ => MvPolynomial.aeval v F) hxm).trans h0
  refine ⟨J, T1, I, x0, hJ, hJne, hT1J, ?_, hpw, hIT1, hIne, ?_, (hpt s0 (hIoo s0)).1, hx0J,
    hindep, fun i => (mem_cl_iff _ _).1 (halg i), hF⟩
  · intro i hi
    obtain ⟨k, hk, N, hN⟩ := hyp296 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)
    exact ⟨k, hk, N, hN, hN s0 (hIoo s0)⟩
  · have hXT : ((J \ Cm).image a) ⊆ T := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
      exact (hSh.2.2.2 j (Finset.mem_sdiff.1 hj).2).1
    have hXc := Finset.card_le_card hXT
    have h1 := hcore.trans (add_le_add le_rfl hxrk)
    norm_cast at h1
    omega

end

end ZilberPinkModular.Z.AnalyticArcRankLemmas
