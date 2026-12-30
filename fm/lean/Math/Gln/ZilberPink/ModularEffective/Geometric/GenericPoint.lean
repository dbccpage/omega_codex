import Mathlib
import Gln.ZilberPink.ModularEffective.Defs
import Gln.ZilberPink.ModularEffective.Geometric.BaseChangeStatement
import Gln.ZilberPink.Modular.Reduction.Arcs
import Gln.ZilberPink.Modular.Reduction.FieldEmbeddings
import Gln.ZilberPink.Modular.Reduction.Main
import Gln.ZilberPink.ModularCurves.JInvariant.Lemmas
import Gln.ZilberPink.Tori.Lemmas
import Gln.ZilberPink.EllipticPowers.TranscendenceDegreeRank
import Gln.ZilberPink.Modular.AxSchanuel.Rank

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective.C

open ZilberPinkModularCurves ZilberPinkModular ModularCurvesEffective MvPolynomial
open ZilberPinkTori (td)

noncomputable section

theorem exists_k0 (S : Finset ℂ) : ∃ k0 : IntermediateField ℚ ℂ, Countable k0 ∧
    (∀ z : ℂ, IsAlgebraic k0 z → z ∈ k0) ∧ ∀ c ∈ S, c ∈ k0 := by
  let K1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (S : Set ℂ)
  have hK1 : Countable K1 := by
    have e : (K1 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ)) : Set ℂ) := by
      show ((K1.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ))
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ)) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union S.countable_toSet)
    have h3 : ((K1 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  let E : IntermediateField K1 ℂ := algebraicClosure K1 ℂ
  refine ⟨E.restrictScalars ℚ, ?_, ?_, ?_⟩
  · have h1 : {z : ℂ | IsAlgebraic K1 z}.Countable := Algebraic.countable K1 ℂ
    have h2 : ((E.restrictScalars ℚ : IntermediateField ℚ ℂ) : Set ℂ).Countable :=
      h1.mono fun z hz => mem_algebraicClosure_iff.mp hz
    exact h2.to_subtype
  · intro z hz
    have h1 : IsAlgebraic E z := hz
    have h2 : z ∈ algebraicClosure E ℂ := mem_algebraicClosure_iff.mpr h1
    rw [algebraicClosure.algebraicClosure_eq_bot] at h2
    obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp h2
    rw [← hw]
    exact w.2
  · intro c hc
    have h1 : c ∈ K1 := IntermediateField.subset_adjoin ℚ (S : Set ℂ) hc
    show c ∈ E
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (R := K1) (A := ℂ) ⟨c, h1⟩

theorem algebraicClosure_le_of_isAlgebraic_mem {k0 : IntermediateField ℚ ℂ} (h : ∀ z : ℂ, IsAlgebraic k0 z → z ∈ k0) :
    algebraicClosure ℚ ℂ ≤ k0 := by
  intro z hz
  exact h z ((mem_algebraicClosure_iff.mp hz).tower_top _)

theorem span_low {n δ : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : CutBy Set.univ δ p) :
    ∃ bs : Finset (MvPolynomial (Fin n) ℂ), (∀ b ∈ bs, b ∈ p ∧ b.totalDegree ≤ δ) ∧
      p ≤ (Ideal.span (bs : Set (MvPolynomial (Fin n) ℂ))).radical := by
  classical
  set A : Set (MvPolynomial (Fin n) ℂ) :=
    {F | F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ (Set.univ : Set ℂ)} with hA
  have hfg : (Submodule.span (MvPolynomial (Fin n) ℂ) A).FG := IsNoetherian.noetherian _
  obtain ⟨bs, hbsA, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset A).mp hfg
  refine ⟨bs, fun b hb => ⟨(hbsA hb).1, (hbsA hb).2.1⟩, ?_⟩
  refine le_trans (le_of_eq h) ?_
  show (Ideal.span A).radical ≤ _
  rw [Ideal.span, hspan]

theorem mem_range_of_coeffs {n : ℕ} {k0 : IntermediateField ℚ ℂ} {g : MvPolynomial (Fin n) ℂ}
    (h : ∀ c ∈ g.coeffs, c ∈ k0) : g ∈ Set.range (MvPolynomial.map (algebraMap k0 ℂ)) := by
  rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
  intro c hc
  exact ⟨⟨c, h c hc⟩, rfl⟩

theorem totalDegree_map_k0 {n : ℕ} {k0 : IntermediateField ℚ ℂ} (G : MvPolynomial (Fin n) k0) :
    (MvPolynomial.map (algebraMap k0 ℂ) G).totalDegree = G.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective G (RingHom.injective (algebraMap k0 ℂ))]

theorem vars_map_k0 {n : ℕ} {k0 : IntermediateField ℚ ℂ} (G : MvPolynomial (Fin n) k0) :
    (MvPolynomial.map (algebraMap k0 ℂ) G).vars = G.vars :=
  MvPolynomial.vars_map_of_injective (p := G) (RingHom.injective (algebraMap k0 ℂ))

theorem card_le_transcendenceDegree {n : ℕ} {k0 : IntermediateField ℚ ℂ} {ξ : Fin n → ℂ} {S : Finset (Fin n)}
    (h : AlgebraicIndependent k0 (fun i : S => ξ i)) : S.card ≤ td k0 ξ := by
  have h1 : ((S.card : ℕ) : ℕ∞) ≤ ZilberPinkModular.rk k0 (Set.range ξ) := by
    unfold ZilberPinkModular.rk
    calc ((S.card : ℕ) : ℕ∞) = ENat.card S := by simp
      _ ≤ (Set.range (fun i : S => ξ i)).encard := h.injective.encard_range.ge
      _ ≤ (AlgebraicIndependent.matroid k0 ℂ).eRk (Set.range ξ) := by
        refine Matroid.le_eRk_iff.2 ⟨Set.range (fun i : S => ξ i), ?_, ?_, rfl⟩
        · rintro _ ⟨s, rfl⟩
          exact ⟨s, rfl⟩
        · rw [AlgebraicIndependent.matroid_indep_iff]
          exact h.to_subtype_range
  rw [← ZilberPinkTori.P3.coe_trdeg_eq_rank_range] at h1
  exact_mod_cast h1

theorem alg_mono {K1 K2 : Type} [Field K1] [Field K2] [Algebra K1 ℂ] [Algebra K2 ℂ] (φ : K1 →+* K2)
    (hφ : ∀ c, algebraMap K2 ℂ (φ c) = algebraMap K1 ℂ c) {z : ℂ} (h : IsAlgebraic K1 z) :
    IsAlgebraic K2 z := by
  obtain ⟨p, hp0, hpz⟩ := h
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have e : (algebraMap K2 ℂ).comp φ = algebraMap K1 ℂ := RingHom.ext hφ
  rw [e, ← Polynomial.aeval_def]
  exact hpz

theorem alg_trans {k0 : IntermediateField ℚ ℂ} {A B : Set ℂ} {a : ℂ}
    (ha : IsAlgebraic (IntermediateField.adjoin k0 A) a) (hA : ∀ b ∈ A, IsAlgebraic (IntermediateField.adjoin k0 B) b) :
    IsAlgebraic (IntermediateField.adjoin k0 B) a := by
  rw [← ZilberPinkModular.S.R1Rank.mem_closure_iff] at ha ⊢
  have h1 : A ⊆ (AlgebraicIndependent.matroid k0 ℂ).closure B := fun b hb =>
    (ZilberPinkModular.S.R1Rank.mem_closure_iff B b).2 (hA b hb)
  exact (AlgebraicIndependent.matroid k0 ℂ).closure_subset_closure_of_subset_closure h1 ha

theorem isAlgebraic_of_td_eq_zero {n : ℕ} {k0 : IntermediateField ℚ ℂ} {x : Fin n → ℂ} (h : td k0 x = 0) (i : Fin n) :
    IsAlgebraic k0 (x i) := by
  by_contra hi
  have h1 : AlgebraicIndependent k0 (fun j : ({i} : Finset (Fin n)) => x j) := by
    have : Subsingleton ({i} : Finset (Fin n)) := ⟨fun a b => Subtype.ext
      ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
    exact (algebraicIndependent_singleton_iff ⟨i, Finset.mem_singleton_self i⟩).mpr
      (show Transcendental k0 (x i) from hi)
  have h2 := card_le_transcendenceDegree h1
  simp [h] at h2

theorem isAlgebraic_adjoin_of_modRel {n : ℕ} {k0 : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ k0) {x : Fin n → ℂ}
    {T1 : Finset (Fin n)} {a i : Fin n} (ha : a ∈ T1) {N : ℕ} (h : ModRel N (x a) (x i)) :
    IsAlgebraic (IntermediateField.adjoin k0 (x '' (T1 : Set (Fin n)))) (x i) := by
  have h1 := ZilberPinkModular.Z.FieldEmbeddingLifts.T6_holds N (x a) (x i) h
  have hsub : ((IntermediateField.adjoin Qb {x a}).toSubfield : Set ℂ) ⊆
      (IntermediateField.adjoin k0 (x '' (T1 : Set (Fin n)))).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_mono
    apply Set.union_subset_union
    · rintro _ ⟨c, rfl⟩
      exact ⟨⟨c, hQb c.2⟩, rfl⟩
    · rintro _ rfl
      exact ⟨a, ha, rfl⟩
  let φ : IntermediateField.adjoin Qb {x a} →+* IntermediateField.adjoin k0 (x '' (T1 : Set (Fin n))) :=
    { toFun := fun c => ⟨c, hsub c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact alg_mono φ (fun _ => rfl) h1

theorem exists_basis_in {n : ℕ} (k0 : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (T1 : Finset (Fin n))
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin k0 (x '' (T1 : Set (Fin n)))) (x i)) :
    ∃ I : Finset (Fin n), I ⊆ T1 ∧ AlgebraicIndependent k0 (fun i : I => x i) ∧
      (∀ i, IsAlgebraic (IntermediateField.adjoin k0 (x '' (I : Set (Fin n)))) (x i)) ∧ I.card = td k0 x := by
  classical
  obtain ⟨I', hI'c, hI'ind, hI'alg⟩ := ZilberPinkTori.P3.exists_transcendenceBasis_subfamily k0 ℂ T1 (fun t : T1 => x t)
  let I : Finset (Fin n) := I'.map (Function.Embedding.subtype _)
  have hIimg : x '' (I : Set (Fin n)) = Set.range (fun t : I' => x t) := by
    ext z
    simp only [I, Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨⟨t, ht⟩, rfl⟩
      exact ⟨t, ⟨t, ht, rfl⟩, rfl⟩
  have himageEqRange : x '' (T1 : Set (Fin n)) = Set.range (fun t : T1 => x t) := by
    ext z
    simp
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [I, Finset.mem_map, Function.Embedding.coe_subtype] at hi
    obtain ⟨t, _, rfl⟩ := hi
    exact t.2
  · have hf : ∀ i : I, ∃ t : I', (t : T1).1 = i.1 := fun i => by
      have h2 := i.2
      simp only [I, Finset.mem_map, Function.Embedding.coe_subtype] at h2
      obtain ⟨t, ht, he⟩ := h2
      exact ⟨⟨t, ht⟩, he⟩
    choose f hf using hf
    have hfinj : Function.Injective f := fun i j hij =>
      Subtype.ext ((hf i).symm.trans ((congrArg (fun t : I' => (t : T1).1) hij).trans (hf j)))
    have h3 := hI'ind.comp f hfinj
    have e : (fun i : I => x i) = (fun t : I' => x t) ∘ f := by
      funext i
      simp only [Function.comp]
      rw [hf i]
    rw [e]
    exact h3
  · intro i
    rw [hIimg]
    refine alg_trans (h i) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hI'alg ⟨t, ht⟩
  · have hcard : I.card = I'.card := Finset.card_map _
    rw [hcard, hI'c]
    apply le_antisymm
    · exact EllipticPowers.TranscendenceDegreeRank.trdeg_le_of_isAlgebraic _ _ fun t => (isAlgebraic_algebraMap (R := IntermediateField.adjoin k0 (Set.range x))
        (A := ℂ) ⟨x t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩)
    · exact EllipticPowers.TranscendenceDegreeRank.trdeg_le_of_isAlgebraic _ _ fun i => by rw [← himageEqRange]; exact h i

theorem exists_maximal_not_modRel_finset {n : ℕ} (ξ : Fin n → ℂ) (J : Finset (Fin n)) :
    ∃ S : Finset (Fin n), Disjoint S J ∧ (∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ ModRel N (ξ i) (ξ a)) ∧
      ∀ i, i ∉ J → i ∉ S → ∃ s ∈ S, ∃ N, ModRel N (ξ s) (ξ i) := by
  classical
  let U : Finset (Finset (Fin n)) := (Finset.univ.filter (fun i => i ∉ J)).powerset.filter
    (fun S => ∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ ModRel N (ξ i) (ξ a))
  have hU0 : (∅ : Finset (Fin n)) ∈ U := by simp [U]
  obtain ⟨S, hSU, hSmax⟩ := Finset.exists_max_image U Finset.card ⟨∅, hU0⟩
  simp only [U, Finset.mem_filter, Finset.mem_powerset] at hSU
  obtain ⟨hSJ, hSun⟩ := hSU
  refine ⟨S, ?_, hSun, ?_⟩
  · rw [Finset.disjoint_left]
    intro i hi hiJ
    have := hSJ hi
    simp at this
    exact this hiJ
  · intro i hiJ hiS
    by_contra hno
    push Not at hno
    have hmem : insert i S ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset (by simpa using hiJ) hSJ, ?_⟩
      intro u hu v hv huv N hN
      rw [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact huv rfl
      · exact hno v hv N (ZilberPinkModularCurves.J.modularRelSymm_holds₂ N _ _ hN)
      · exact hno u hu N hN
      · exact hSun u hu v hv huv N hN
    have := hSmax _ hmem
    rw [Finset.card_insert_of_notMem hiS] at this
    omega

theorem mem_VC_map_ker_aeval {n : ℕ} (k0 : IntermediateField ℚ ℂ) (ξ : Fin n → ℂ) :
    ξ ∈ ComplexZeroSet (Ideal.map (MvPolynomial.map (algebraMap k0 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) k0 →ₐ[k0] ℂ))) := by
  have h : Ideal.map (MvPolynomial.map (algebraMap k0 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) k0 →ₐ[k0] ℂ)) ≤
      RingHom.ker (aeval ξ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.map_le_iff_le_comap]
    intro F hF
    rw [Ideal.mem_comap, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact RingHom.mem_ker.mp hF
  intro F hF
  exact RingHom.mem_ker.mp (h hF)

theorem weaklyOptimalDegreeBound_of_primeRelationsBaseChange (hB : PrimeRelationsBaseChange) (hWZ : ZilberPinkAuxStatement) (_hPHI : EffectiveModularPolynomials) : WeaklyOptimalDegreeBound := by
  intro n δ p q hδ hcut hopt
  classical
  obtain ⟨hq, hpq, hmin⟩ := hopt
  obtain ⟨gs, hgs⟩ : q.FG := IsNoetherian.noetherian q
  obtain ⟨bs, hbs, hpbs⟩ := span_low hcut
  let cst : Fin n → ℂ := fun i => if h : ∃ c : ℂ, ∀ y ∈ ComplexZeroSet q, y i = c then h.choose else 0
  have hcst : ∀ i, (∃ c : ℂ, ∀ y ∈ ComplexZeroSet q, y i = c) → ∀ y ∈ ComplexZeroSet q, y i = cst i := by
    intro i h y hy
    simp only [cst, dif_pos h]
    exact h.choose_spec y hy
  obtain ⟨k0, hk0c, hk0a, hk0S⟩ := exists_k0
    (gs.biUnion (fun g => g.coeffs) ∪ bs.biUnion (fun g => g.coeffs) ∪ Finset.univ.image cst)
  have hQb : algebraicClosure ℚ ℂ ≤ k0 := algebraicClosure_le_of_isAlgebraic_mem hk0a
  have hgsk : ∀ g ∈ gs, g ∈ Set.range (MvPolynomial.map (algebraMap k0 ℂ)) := fun g hg =>
    mem_range_of_coeffs fun c hc => hk0S c (by
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inl ⟨g, hg, hc⟩))
  obtain ⟨x, hxq, -, hrel⟩ := ZilberPinkModular.Z.ArcsAndGenericRelations.exists_point ZilberPinkModular.Z.FieldEmbeddingLifts.T3a_holds
    ZilberPinkModular.Z.FieldEmbeddingLifts.T3b_holds k0 hk0c q hq gs hgs hgsk
  have hqx : Ideal.map (MvPolynomial.map (algebraMap k0 ℂ))
      (RingHom.ker (aeval x : MvPolynomial (Fin n) k0 →ₐ[k0] ℂ)) = q := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro F hF
      exact hrel F (RingHom.mem_ker.mp hF)
    · rw [← hgs, Ideal.span_le]
      intro g hg
      obtain ⟨g0, rfl⟩ := hgsk g hg
      apply Ideal.mem_map_of_mem
      rw [RingHom.mem_ker]
      have h1 := hxq _ (hgs ▸ Ideal.subset_span hg)
      rwa [MvPolynomial.aeval_map_algebraMap] at h1
  have hdimq : transcendenceDimension q = td k0 x := by
    have h := (hB n k0 hk0a x).2
    rwa [hqx] at h
  let J : Finset (Fin n) := Finset.univ.filter fun i => IsAlgebraic k0 (x i)
  have hJmem : ∀ i, i ∈ J ↔ IsAlgebraic k0 (x i) := fun i => by simp [J]
  have hlin : ∀ i, i ∈ J → ∃ c : k0, (c : ℂ) = x i := fun i hi =>
    ⟨⟨x i, hk0a _ ((hJmem i).mp hi)⟩, rfl⟩
  have hJc : ∀ i ∈ J, ∀ y ∈ ComplexZeroSet q, y i = x i := by
    intro i hi y hy
    obtain ⟨c, hc⟩ := hlin i hi
    have h1 : MvPolynomial.map (algebraMap k0 ℂ) (X i - C c) ∈ q := hrel _ (by simp [hc])
    have h2 := hy _ h1
    simp at h2
    rw [← hc]
    exact sub_eq_zero.mp h2
  have hJn : ∀ i, i ∉ J → ¬ ∃ c : ℂ, ∀ y ∈ ComplexZeroSet q, y i = c := by
    intro i hi h
    apply hi
    rw [hJmem, hcst i h x hxq]
    have h2 : cst i ∈ k0 := hk0S _ (by simp)
    exact isAlgebraic_algebraMap (R := k0) (A := ℂ) ⟨cst i, h2⟩
  have hwne : {r : ℕ | InWeaklySpecialOfDimLe (ComplexZeroSet q) r}.Nonempty :=
    ⟨n, Finset.univ, by simp, fun i => Or.inr ⟨i, Finset.mem_univ _, 1, fun y _ => ZilberPinkModular.Z.MainReduction₂.modRel_one_self _⟩⟩
  obtain ⟨T1, hT1c, hT1⟩ := Nat.sInf_mem hwne
  have hyp496 : ∀ i, i ∉ J → ∃ a ∈ T1, ∃ N, ModRel N (x i) (x a) := by
    intro i hi
    rcases hT1 i with h | ⟨a, ha, N, hN⟩
    · exact absurd h (hJn i hi)
    · exact ⟨a, ha, N, ZilberPinkModularCurves.J.modularRelSymm_holds₂ N _ _ (hN x hxq)⟩
  have halgT : ∀ i, IsAlgebraic (IntermediateField.adjoin k0 (x '' (T1 : Set (Fin n)))) (x i) := by
    intro i
    by_cases hi : i ∈ J
    · exact ((hJmem i).mp hi).tower_top _
    · obtain ⟨a, ha, N, hN⟩ := hyp496 i hi
      exact isAlgebraic_adjoin_of_modRel hQb ha (ZilberPinkModularCurves.J.modularRelSymm_holds₂ N _ _ hN)
  obtain ⟨I, hIT, hIind, hIalg, hIcard⟩ := exists_basis_in k0 x T1 halgT
  by_cases hd0 : transcendenceDimension q = 0
  · have hall : ∀ i, i ∈ J := fun i => (hJmem i).mpr (isAlgebraic_of_td_eq_zero (hdimq ▸ hd0) i)
    refine ⟨?_, ?_⟩
    · intro S hS
      rw [hd0] at hS
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS
      obtain ⟨c, hc⟩ := hlin i (hall i)
      have h1 : MvPolynomial.map (algebraMap k0 ℂ) (X i - C c) ∈ q := hrel _ (by simp [hc])
      refine ⟨MvPolynomial.map (algebraMap k0 ℂ) (X i - C c), h1, ?_, ?_, ?_, fun _ => trivial⟩
      · intro h0
        have h2 := congrArg (MvPolynomial.eval (fun _ => (c : ℂ) + 1)) h0
        simp at h2
      · rw [totalDegree_map_k0]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_X]
          exact Nat.one_le_pow _ _ (by omega)
        · rw [MvPolynomial.totalDegree_C]
          exact Nat.zero_le _
      · rw [vars_map_k0]
        intro j hj
        have h2 : j ∈ (X i : MvPolynomial (Fin n) k0).vars ∪ (C c : MvPolynomial (Fin n) k0).vars :=
          MvPolynomial.vars_sub_subset (X i) hj
        simp [MvPolynomial.vars_X, MvPolynomial.vars_C] at h2
        simpa using h2
    · rintro i k N ⟨y1, hy1, y2, hy2, hne⟩ -
      exact absurd ((hJc i (hall i) y1 hy1).trans (hJc i (hall i) y2 hy2).symm) hne
  have hIne : I.Nonempty := by
    rw [← Finset.card_pos, hIcard, ← hdimq]
    exact Nat.pos_of_ne_zero hd0
  have hpos : Pos k0 x J T1 I :=
    { cnt := hk0c, qb := hQb, mem := hJmem, sub := hIT, ne := hIne, ind := hIind, alg := hIalg, existsModularRelation := hyp496 }
  obtain ⟨ξ, hD, hlev, hcl⟩ := hWZ n δ k0 k0 x J T1 I le_rfl hpos hδ
  obtain ⟨hQp, hQd⟩ := hB n k0 hk0a ξ
  set Q := Ideal.map (MvPolynomial.map (algebraMap k0 ℂ))
    (RingHom.ker (aeval ξ : MvPolynomial (Fin n) k0 →ₐ[k0] ℂ)) with hQdef
  have hξQ : ξ ∈ ComplexZeroSet Q := mem_VC_map_ker_aeval k0 ξ
  have hPmem : ∀ F : MvPolynomial (Fin n) k0, aeval ξ F = 0 → MvPolynomial.map (algebraMap k0 ℂ) F ∈ Q :=
    fun F hF => Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hF)
  have hQq : Q ≤ q := by
    rw [hQdef, Ideal.map_le_iff_le_comap]
    intro F hF
    exact hrel F (hD.1 F (RingHom.mem_ker.mp hF))
  have hpQ : p ≤ Q := by
    refine hpbs.trans ((Ideal.radical_mono ?_).trans hQp.isRadical.radical.le)
    rw [Ideal.span_le]
    intro b hb
    have hbk : b ∈ Set.range (MvPolynomial.map (algebraMap k0 ℂ)) := mem_range_of_coeffs fun c hc => hk0S c (by
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inr ⟨b, hb, hc⟩))
    obtain ⟨b0, rfl⟩ := hbk
    apply hPmem
    refine hD.2.1 b0 ?_ ?_
    · rw [← totalDegree_map_k0]
      exact (hbs _ hb).2
    · have h1 := hxq _ (hpq (hbs _ hb).1)
      rwa [MvPolynomial.aeval_map_algebraMap] at h1
  have hgenQ : ∀ F : MvPolynomial (Fin n) Qb, aeval ξ F = 0 → MvPolynomial.map (algebraMap Qb ℂ) F ∈ Q := by
    intro F hF
    have h1 := hPmem (MvPolynomial.map (IntermediateField.inclusion hQb : _ →+* k0) F)
      (by rw [ZilberPinkModular.Z.ArcsAndGenericRelations.aeval_map_incl hQb]; exact hF)
    rwa [ZilberPinkModular.Z.ArcsAndGenericRelations.map_map_incl] at h1
  have hJξ : ∀ i ∈ J, ∀ y ∈ ComplexZeroSet Q, y i = x i := by
    intro i hi y hy
    obtain ⟨c, hc⟩ := hlin i hi
    have h0 : aeval ξ (X i - C c : MvPolynomial (Fin n) k0) = 0 := by
      refine hD.2.1 _ ?_ (by simp [hc])
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_X]
        omega
      · rw [MvPolynomial.totalDegree_C]
        omega
    have h2 := hy _ (hPmem _ h0)
    simp at h2
    rw [← hc]
    exact sub_eq_zero.mp h2
  obtain ⟨S, hSJ, hSun, hSmax⟩ := exists_maximal_not_modRel_finset ξ J
  have hwQ : InWeaklySpecialOfDimLe (ComplexZeroSet Q) S.card := by
    refine ⟨S, le_rfl, fun i => ?_⟩
    by_cases hi : i ∈ J
    · exact Or.inl ⟨x i, fun y hy => hJξ i hi y hy⟩
    · by_cases hiS : i ∈ S
      · exact Or.inr ⟨i, hiS, 1, fun y _ => ZilberPinkModular.Z.MainReduction₂.modRel_one_self _⟩
      · obtain ⟨s, hs, N, hN⟩ := hSmax i hi hiS
        exact Or.inr ⟨s, hs, N, fun y hy => ZilberPinkModular.Z.ArcsAndGenericRelations.modRel_spread Q ξ hgenQ N s i hN y hy⟩
  have hcl' := hcl S hSJ hSun
  have hgd : geodesicDefect Q ≤ geodesicDefect q := by
    have h1 : sInf {r : ℕ | InWeaklySpecialOfDimLe (ComplexZeroSet Q) r} ≤ S.card := Nat.sInf_le hwQ
    unfold geodesicDefect
    rw [hQd, hdimq, ← hIcard]
    omega
  have hQeq : Q = q := by
    by_contra hne
    have h1 := hmin Q hQp hpQ (lt_of_le_of_ne hQq hne)
    exact absurd (lt_of_lt_of_le h1 hgd) (lt_irrefl _)
  have hdQ : transcendenceDimension q = td k0 ξ := hQeq ▸ hQd
  refine ⟨?_, ?_⟩
  · intro S' hS'
    rcases hD.2.2 S' with hind' | ⟨G, hG0, hGdeg, hGvars, hGz⟩
    · have h1 := card_le_transcendenceDegree hind'
      omega
    · refine ⟨MvPolynomial.map (algebraMap k0 ℂ) G, hQeq ▸ hPmem G hGz, ?_, ?_, ?_, fun _ => trivial⟩
      · exact fun h0 => hG0 (MvPolynomial.map_injective _ (RingHom.injective (algebraMap k0 ℂ))
          (h0.trans (map_zero _).symm))
      · rw [totalDegree_map_k0]
        exact hGdeg
      · rw [vars_map_k0]
        intro i hi
        exact hGvars i hi
  · rintro i k N ⟨y1, hy1, y2, hy2, hne⟩ hN
    have hiJ : i ∉ J := fun hi => hne ((hJc i hi y1 hy1).trans (hJc i hi y2 hy2).symm)
    have hξq : ξ ∈ ComplexZeroSet q := hQeq ▸ hξQ
    exact hlev i k N hiJ (hN ξ hξq)

end

end ModularEffective.C
