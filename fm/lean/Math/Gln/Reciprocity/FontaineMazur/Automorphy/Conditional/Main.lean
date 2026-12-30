import Gln.Reciprocity.FontaineMazur.Automorphy.GoodPrimes.Main
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Automorphy.Conditional.Hypothesis

open NumberField IsDedekindDomain Filter Topology MeasureTheory
open scoped Pointwise

namespace FontaineMazurTheory

namespace Automorphy.OtherFields

open Completion Character Character.Euler Traces.Galois

section

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ w : ℕ} [Fact ℓ.Prime]
  {bad : Finset ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {v : Place F} {φ φ' : Gal(Ω/ℚ)} {Z : Completion.System F}

theorem exists_smul_eq {𝔓 𝔔 : Ideal (𝓞 Ω)} [𝔓.IsPrime] [𝔔.IsPrime] (h : 𝔓.LiesOver v.asIdeal) (h' : 𝔔.LiesOver v.asIdeal) :
    ∃ γ ∈ (inclusion Ω F).range, 𝔔 = γ • 𝔓 := by
  have : IsGalois F Ω := .tower_top_of_isGalois ℚ F Ω
  let : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  have : ContinuousSMul Gal(Ω/F) (𝓞 Ω) := continuousSMul_iff_stabilizer_isOpen.2 fun x =>
    Subgroup.isOpen_mono (fun _ h => RingOfIntegers.ext h) (stabilizer_isOpen_of_isIntegral (x : Ω))
  have : Algebra.IsInvariant (𝓞 F) (𝓞 Ω) Gal(Ω/F) := ⟨fun x fixed => by
    obtain ⟨r, eq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (x : Ω)).2 fun τ => congrArg RingOfIntegers.val (fixed τ)
    exact ⟨⟨r, (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F Ω).injective).1 (by rw [eq]; exact x.isIntegral_coe)⟩, RingOfIntegers.ext eq⟩⟩
  obtain ⟨γ, e⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 F) (G := Gal(Ω/F)) 𝔓 𝔔 (h.over.symm.trans h'.over)
  exact ⟨_, ⟨γ, rfl⟩, e⟩

theorem apply_pow_eq (h : IsPureTrace bad (inclusion Ω F).range w τ) (good : v.residueChar ∉ bad) (hφ : IsFrobeniusOver v φ)
    (hφ' : IsFrobeniusOver v φ') (i : ℕ) : τ (φ ^ i) = τ (φ' ^ i) := by
  obtain ⟨γ, mem, s, hs, rfl⟩ : ∃ γ ∈ (inclusion Ω F).range, ∃ s ∈ inertiaOutside Ω bad, φ' = γ⁻¹ * φ * γ * s := by
    obtain ⟨𝔓, max, lies, acts⟩ := hφ
    obtain ⟨𝔔, max', lies', acts'⟩ := hφ'
    obtain ⟨γ, mem, rfl⟩ := exists_smul_eq lies' lies
    refine ⟨γ, mem, γ⁻¹ * φ⁻¹ * γ * φ', inertia_le_inertiaOutside good v.residueChar_prime max' (residueChar_mem lies') fun x => ?_, by group⟩
    simpa [mul_smul, smul_sub] using 𝔔.sub_mem (Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 (acts (γ • φ' • x))) (acts' (φ' • x))
  rw [← h.isTrace.conj γ mem, ← inv_mul_mul_pow]
  exact h.apply_eq_of_coe_eq (by rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.mk_mul_of_mem _ hs])

theorem exists_twist (σ : PadicAlgCl ℓ ≃+* ℂ) (h : IsPureTrace bad (inclusion Ω F).range w τ) {ψ : Gal(Ω/F) →* ℂˣ}
    (isOpen : IsOpen (ψ.ker : Set Gal(Ω/F))) : ∃ (bad' : _) (χ : _ → PadicAlgCl ℓ), bad ⊆ bad' ∧ IsArithmetic bad' (inclusion Ω F).range 0 χ ∧
      (∀ s, σ (χ (inclusion Ω F s)) = ψ s) ∧ ∀ p ∉ bad, (∀ u : Place F, u.residueChar = p → ∃ c, HasFrobeniusValue ψ u c) → p ∉ bad' := by
  classical
  have : IsGalois F Ω := .tower_top_of_isGalois ℚ F Ω
  let ρ : Gal(Ω/F) →* GL (Fin 1) (PadicAlgCl ℓ) := (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp ((Units.map σ.symm.toMonoidHom).comp ψ)
  have value (s) : extendedTrace ρ (inclusion Ω F s) = σ.symm (ψ s) := by rw [extendedTrace_inclusion]; simp [ρ]
  have cont : Continuous ρ := continuous_of_continuousAt_one ρ <| tendsto_nhds_of_eventually_eq <|
    (isOpen.eventually_mem ψ.ker.one_mem).mono fun s (hs : ψ s = 1) => by simp only [ρ, MonoidHom.comp_apply, hs, map_one]
  have isOpen' : IsOpen (ψ.ker.map (inclusion Ω F) : Set Gal(Ω/ℚ)) := (isOpenEmbedding_inclusion Ω F).isOpenMap _ isOpen
  obtain ⟨big, le⟩ := (eventually_inertiaOutside_le isOpen').exists
  let bad' := bad ∪ {p ∈ big | ¬∀ u : Place F, u.residueChar = p → ∃ c, HasFrobeniusValue ψ u c}
  have inertia : inertiaOutside Ω bad' ≤ ψ.ker.map (inclusion Ω F) := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) (Subgroup.isClosed_of_isOpen _ isOpen')
    rintro s ⟨p, good, hp, 𝔓, max, mem, hs⟩
    rw [Finset.notMem_union, Finset.mem_filter, not_and_not_right] at good
    by_cases! out : p ∉ big
    · exact le (inertia_le_inertiaOutside out hp max mem hs)
    obtain ⟨s, rfl⟩ := h.inertia_le (inertia_le_inertiaOutside good.1 hp max mem hs)
    obtain ⟨u, eq, char⟩ := exists_eq_comap hp mem (algebraMap (𝓞 F) _)
    obtain ⟨c, hc⟩ := good.2 out u char
    exact ⟨s, (hc 𝔓 max ⟨eq⟩).1 s hs, rfl⟩
  obtain ⟨k, pos, root⟩ : ∃ k > 0, ∀ s, σ.symm (ψ s) ^ k = 1 := by
    have := Subgroup.quotient_finite_of_isOpen _ isOpen
    refine ⟨ψ.ker.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, fun s => ?_⟩
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, MonoidHom.mem_ker.1 (ψ.ker.pow_index_mem s), Units.val_one, map_one]
  refine ⟨bad', extendedTrace ρ, Finset.subset_union_left, ⟨⟨Finset.mem_union_left _ h.ell_mem, h.isOpen, inertia.trans (Subgroup.map_le_range ..),
    isTrace_extendedTrace ρ, continuous_extendedTrace cont, fun s hs g => ?_, fun {p φ} _ i ⟨s, e⟩ α hα => ?_⟩,
    .adjoin ℚ (Polynomial.nthRootsFinset k (1 : PadicAlgCl ℓ)), IntermediateField.finiteDimensional_adjoin fun x hx =>
      .of_pow pos (((Polynomial.mem_nthRootsFinset pos _).1 hx).symm ▸ isIntegral_one), fun {p φ} _ i => ?_⟩,
    fun s => by rw [value, σ.apply_symm_apply], fun p good all => Finset.notMem_union.2 ⟨good, fun k => (Finset.mem_filter.1 k).2 all⟩⟩
  · obtain ⟨u, hu : ψ u = 1, rfl⟩ := inertia hs
    by_cases mem : g ∈ (inclusion Ω F).range
    · obtain ⟨g, rfl⟩ := mem
      rw [← map_mul, value, value, map_mul ψ, hu, mul_one]
    · rw [extendedTrace_of_notMem ρ g mem, extendedTrace_of_notMem ρ _ (mt ((inclusion Ω F).range.mul_mem_cancel_right ⟨u, rfl⟩).1 mem)]
  · rw [← e, eigenvalues_eq (Z := {σ.symm (ψ s)}) fun j => by rw [← map_pow, value]; simp, Multiset.mem_singleton] at hα
    have one : α ^ k = 1 := hα ▸ root s
    exact ⟨.of_pow pos (one ▸ isIntegral_one), fun e => by
      simp [Complex.norm_eq_one_of_pow_eq_one (show e α ^ k = 1 by rw [← map_pow, one, map_one]) pos.ne']⟩
  · by_cases mem : φ ^ i ∈ (inclusion Ω F).range
    · obtain ⟨s, e⟩ := mem
      rw [← e, value]
      exact IntermediateField.subset_adjoin _ _ ((Polynomial.mem_nthRootsFinset pos _).2 (root s))
    · rw [extendedTrace_of_notMem ρ _ mem]; exact zero_mem _

theorem sum_inducedAt (Z : Completion.System F) (v : Place ℚ) (i : ℕ) :
    ((inducedAt Z v).map (· ^ i)).sum = ∑ u ∈ primesAbove F {v.residueChar}, residueDegree u * powerSum (residueDegree u) (Z u) i := by
  rw [inducedAt, show {u : Place F | u.under (𝓞 ℚ) = v} = ↑(primesAbove F {v.residueChar}) from
    Set.ext fun u => Descent.under_eq_iff.trans mem_primesAbove_singleton.symm, finsum_mem_coe_finset]
  refine (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun z : ℂ => z ^ i)) _ _).trans (Finset.sum_congr rfl fun u _ => ?_)
  change (((Z u).bind (Polynomial.nthRoots (residueDegree u))).map (· ^ i)).sum = _
  simp only [Multiset.map_bind, Multiset.sum_bind, Poles.sum_nthRoots (residueDegree_pos u), powerSum]
  split_ifs <;> simp [Multiset.sum_map_mul_left]

variable [IsAlgClosed Ω]

theorem exists_eigenvalues (σ : PadicAlgCl ℓ →+* ℂ) (h : IsPureTrace bad (inclusion Ω F).range w τ) (v : Place F) (good : v.residueChar ∉ bad)
    (unramified : ¬(v.residueChar : ℤ) ∣ discr F) : ∃ Y : Multiset ℂ, σ (τ 1) = Y.card ∧ (∀ z ∈ Y, ‖z‖ = 1) ∧
      ∀ φ, IsFrobeniusOver v φ → ∀ i : ℕ, σ (τ (φ ^ i)) / (√v.residueChar : ℝ) ^ (i * w) = powerSum (residueDegree v) Y i := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Gal(Ω/ℚ), IsFrobeniusOver v φ := exists_isFrobeniusOver ..
  obtain ⟨Y, unit, eq⟩ := exists_unitary_eigenvalues (σ := σ) h ⟨v.residueChar_prime, good, hφ.imp fun _ h => ⟨h.1, residueChar_mem h.2.1, h.2.2⟩⟩
    ((hφ.pow_mem_iff unramified _).2 dvd_rfl)
  refine ⟨Y, by simpa using eq 0, unit, fun φ' hφ' i => ?_⟩
  rw [apply_pow_eq h good hφ' hφ]
  by_cases d : residueDegree v ∣ i
  · obtain ⟨k, rfl⟩ := d
    rw [eq, powerSum_mul (residueDegree_pos v)]
  · rw [h.isTrace.zero _ (mt (hφ.pow_mem_iff unramified i).1 d), powerSum, if_neg d, map_zero, zero_div]

theorem exists_form {σ : PadicAlgCl ℓ →+* ℂ} (h : Matches σ w τ Z) (irr : IsIrreducibleTrace (inclusion Ω F).range τ) {π : RamanujanSelberg.RealIsobaricSum F}
    (unitary : π.Unitary) (sat : ∀ᶠ v in cofinite, π.HasIsobaricSatakeParameters v (Z v)) : ∃ f : RamanujanSelberg.Form F, ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (Z v) := by
  have one : Descent.HasInner (fun v => (Z v).sum) (fun v => (Z v).sum) 1 := by
    obtain ⟨K, _, _, law, χ, curve, -, models⟩ := exists_models (J := Unit) (ι := Unit) (F := fun _ => F) (isRational_one Ω σ) fun _ _ => h
    obtain ⟨M, has⟩ := models ()
    obtain ⟨g, hg, norm⟩ := has ()
    have cont := M.continuous hg
    obtain ⟨m, hm, mean⟩ := (M.shows (M.mul hg (M.conjugate hg))).exists_mean curve
    simp only [fieldSums_one, sum_product_conjugate, Complex.ofReal_pow, ← Complex.mul_conj'] at mean
    refine Eq.subst (motive := PrimeMean _) ((Complex.ofReal_injective (hm.trans ?_)).trans (norm irr)) mean
    rw [← integral_finsetSum _ fun r _ => integrable_of_sheet (f := fun x => ‖g r x‖ ^ 2) (by fun_prop) _, ← integral_complex_ofReal]
    simp [Complex.mul_conj']
  obtain ⟨r, f, x⟩ := π
  obtain rfl : x = 0 := funext unitary
  replace sat : ∀ᶠ v in cofinite, ∃ b : Fin r → Multiset ℂ, (∀ i, RamanujanSelberg.Sat v (f i).φ (b i)) ∧ Z v = ∑ i, b i :=
    sat.mono fun v k => k.imp fun b k => ⟨k.1, k.2.trans (Finset.sum_congr rfl fun i _ => by simp)⟩
  have tempered (i) : (f i).IsTemperedAtAlmostAllPlaces := (sat.and h.eventually_unitary).mono fun v ⟨⟨b, hb, e⟩, k⟩ =>
    ⟨b i, hb i, fun z hz => k.2 z (e ▸ Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, hz⟩)⟩
  have traces : ∀ᶠ v in cofinite, residueDegree v = 1 → (Z v).sum = ∑ i, Descent.trace (f i) v := sat.mono fun v ⟨b, hb, e⟩ _ => by
    simp only [e, Multiset.sum_sum, Descent.trace, Descent.satake_eq (hb _)]
  choose m nonneg inner _ using fun i k => Descent.exists_hasInner (tempered i) (tempered k)
  have total : ∑ i, ∑ k, m i k = 1 :=
    PrimeMean.unique (Descent.HasInner.sum fun i => (Descent.HasInner.sum (inner i)).symm) ((one.congr traces).symm.congr traces)
  obtain rfl : r = 1 := by
    have le := (Finset.sum_le_sum fun i _ => (PrimeMean.unique (Descent.hasInner_self (tempered i)) (inner i i)).trans_le
      (Finset.single_le_sum (fun k _ => nonneg i k) (Finset.mem_univ i))).trans_eq total
    exact le_antisymm (by simpa using le) (Nat.pos_of_ne_zero (by rintro rfl; simp at total))
  exact ⟨f 0, sat.mono fun v ⟨b, hb, e⟩ => by rw [e, Fin.sum_univ_one]; exact hb 0⟩

theorem exists_form_of_criterion [Borrowed] (criterion : InductionCriterion F Ω) (σ : PadicAlgCl ℓ ≃+* ℂ)
    (h : IsArithmetic bad (inclusion Ω F).range w τ) (irr : IsIrreducibleTrace (inclusion Ω F).range τ) :
    ∃ (f : RamanujanSelberg.Form F) (Z : Completion.System F), Matches σ.toRingHom w τ Z ∧ ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (Z v) := by
  obtain ⟨N, pos, dvd, good⟩ : ∃ N > (0 : ℕ), discr F ∣ N ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N → p ∉ bad ∧ ¬(p : ℤ) ∣ discr F :=
    ⟨(discr F).natAbs * (bad.sup id).factorial, Nat.mul_pos (Int.natAbs_pos.2 (discr_ne_zero F)) (Nat.factorial_pos _),
      Int.dvd_natCast.2 (dvd_mul_right ..), fun p hp no => ⟨fun mem => no ((hp.dvd_factorial.2 (Finset.le_sup (f := id) mem)).mul_left _),
        fun d => no ((Int.natCast_dvd.1 d).mul_right _)⟩⟩
  choose! Z card unit eq using fun (u : Place F) no => (good _ u.residueChar_prime no).elim (exists_eigenvalues σ.toRingHom h.1 u)
  have hZ : Matches σ.toRingHom w τ Z := ⟨⟨bad, h⟩, (tendsto_residueChar.eventually N.divisors.eventually_cofinite_notMem).mono fun u no =>
    eq u fun d => no (Nat.mem_divisors.2 ⟨d, pos.ne'⟩)⟩
  have := Subgroup.quotient_finite_of_isOpen _ h.isOpen
  have : (inclusion Ω F).range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, hn, rank, -⟩ := irr.exists_rank
  refine (criterion N n Z pos dvd hn (fun u no => ?_) fun ψ isOpen => ?_).elim fun π hπ => (exists_form hZ irr hπ.1 hπ.2).imp fun _ k => ⟨Z, hZ, k⟩
  · rw [natCast_mem_iff] at no
    exact ⟨by simpa [rank] using (card u no).symm, fun k => by simpa using unit u no 0 k⟩
  obtain ⟨bad', χ, sub, twist, value, still⟩ := exists_twist σ h.1 isOpen
  have product := (h.mono sub).mul twist
  obtain ⟨_, ρ, trace⟩ := product.induce.isTrace.exists_rep
  obtain ⟨r, part, hpart, sum, -⟩ := Completion.exists_constituents ρ product.induce.isTrace.zero trace
  obtain ⟨f, -, sat⟩ := exists_exact_sum σ (fun i => product.induce.of_isSummand (hpart i).2) fun i => (hpart i).1
  refine ⟨⟨r, f, 0⟩, fun _ => rfl, fun v no c hc => ?_⟩
  rw [natCast_mem_iff] at no
  simp only [Descent.under_eq_iff] at hc
  have hp := v.residueChar_prime
  have frob := isGoodFrobenius_frob Ω hp (still _ (good _ hp no).1 fun u e => ⟨_, hc u e⟩)
  refine sat v _ _ frob fun i => ?_
  have ne : ((√v.residueChar : ℝ) : ℂ) ^ (i * w) ≠ 0 := by simp [hp.ne_zero]
  rw [← sum, sum_inducedAt, add_zero, div_eq_iff ne, ind_pow_eq_sum product.isTrace.conj hp (good _ hp no).2 frob.isFrobenius
    (c := fun u => σ.symm (powerSum (residueDegree u) ((Z u).map (c u * ·)) i * (√v.residueChar : ℝ) ^ (i * w))) fun u φ e hφ => ?_]
  · simp [Finset.sum_mul, mul_assoc]
  have own := eq u (e ▸ no) φ hφ i
  rw [e, div_eq_iff ne] at own
  rw [σ.eq_symm_apply, Pi.mul_apply, map_mul, show σ (τ (φ ^ i)) = _ from own, mul_right_comm]
  congr 1
  by_cases d : residueDegree u ∣ i
  · obtain ⟨k, rfl⟩ := d
    obtain ⟨s, pow, 𝔓, max, lies, acts⟩ := hφ.exists_pow_eq (e ▸ (good _ hp no).2)
    rw [pow_mul, pow, ← map_pow, value, map_pow, Units.val_pow_eq_pow_val, (hc u e 𝔓 max lies).2 s acts, mul_comm]
    simp [powerSum_mul (residueDegree_pos u), mul_pow, Multiset.sum_map_mul_left]
  · simp [powerSum, d]

end

theorem automorphic [Borrowed] {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (criterion : InductionCriterion F Ω) : PureRepresentationsAreAutomorphic F RamanujanSelberg.Form.IsTemperedAtAlmostAllPlaces := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : IsAlgClosure ℚ Ω := ⟨‹_›, .trans ℚ F Ω⟩
  exact automorphic_of_irreducible (Ω := Ω) F fun _ _ σ _ _ _ => exists_form_of_criterion criterion σ

end Automorphy.OtherFields

theorem automorphic_of_inductionCriterion [Automorphy.Borrowed] (F : Type) [Field F] [NumberField F]
    (criterion : Automorphy.InductionCriterion F (AlgebraicClosure F)) : PureRepresentationsAreAutomorphic F RamanujanSelberg.Form.IsTemperedAtAlmostAllPlaces :=
  Automorphy.OtherFields.automorphic criterion

end FontaineMazurTheory
