import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Curves

noncomputable section

open NumberField Filter
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.EllipticTwists

open Completion Completion.Descent Character Character.Euler

open Traces.Galois

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [CharZero Ω] {ℓ w w' : ℕ} [Fact ℓ.Prime]
  {bad bad' : Finset ℕ} {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ} {Z Z' : Completion.System F} {σ : PadicAlgCl ℓ →+* ℂ}

structure MatchesOutside (σ : PadicAlgCl ℓ →+* ℂ) (bad : Finset ℕ) (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (Z : Completion.System F) : Prop where
  arithmetic : IsArithmetic bad (inclusion Ω F).range w τ
  nonempty : ∀ v : Place F, v.residueChar ∉ bad → ∃ z, z ∈ Z v
  unit : ∀ v : Place F, v.residueChar ∉ bad → ∀ z ∈ Z v, ‖z‖ = 1
  eq : ∀ v : Place F, v.residueChar ∉ bad → ∀ φ, IsFrobeniusOver v φ → ∀ i : ℕ,
    σ (τ (φ ^ i)) / (√v.residueChar : ℝ) ^ (i * w) = powerSum (residueDegree v) (Z v) i

private theorem mem_induced {v : Place ℚ} {z : ℂ} :
    z ∈ inducedAt Z v ↔ ∃ u : Place F, u.residueChar = v.residueChar ∧ z ^ residueDegree u ∈ Z u := by
  rw [inducedAt, show {u : Place F | u.under (𝓞 ℚ) = v} = ↑(primesAbove F {v.residueChar}) from
    Set.ext fun u => under_eq_iff.trans mem_primesAbove_singleton.symm, finsum_mem_coe_finset, Multiset.mem_sum]
  refine exists_congr fun u => and_congr mem_primesAbove_singleton ?_
  change z ∈ (Z u).bind (Polynomial.nthRoots (residueDegree u)) ↔ _
  simp [Polynomial.mem_nthRoots (residueDegree_pos u)]

private theorem unramified_of_notMem (small : Finset.Iic (discr F).natAbs ⊆ bad) {p : ℕ} (good : p ∉ bad) : ¬(p : ℤ) ∣ discr F := fun dvd =>
  good (small (Finset.mem_Iic.2 (Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) (Int.natCast_dvd.1 dvd))))

open Polynomial in
private theorem curveSystem_eq_map {W : WeierstrassCurve (𝓞 F)} [(W.baseChange F).IsElliptic] {v : Place F} (h : (reduction W v).Δ ≠ 0) :
    curveSystem W v = (Elliptic.eigenvalues (W.baseChange F) v).map fun α : ℂ => α / (√(Ideal.absNorm v.asIdeal) : ℝ) := by
  obtain ⟨good, trace⟩ := isGood_of_reduction h
  obtain ⟨α, e, sum, norm⟩ := good.exists_eigenvalue
  set c : ℝ := √(Ideal.absNorm v.asIdeal) with hc
  have add : α / c + conj α / c = normalisedTrace (reduction W v) := by
    rw [← add_div, sum, trace, normalisedTrace, Complex.ofReal_div]
    rfl
  have mul : α / c * (conj α / c) = 1 := by
    rw [div_mul_div_comm, Complex.mul_conj, norm, ← Complex.ofReal_mul, hc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    exact div_self (by exact_mod_cast Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)
  refine Eq.trans ?_ (roots_multiset_prod_X_sub_C _)
  rw [curveSystem, parameters, e, ← add, ← C_1, ← mul]
  congr 1
  simp
  ring

namespace MatchesOutside

theorem mono (h : MatchesOutside σ bad w τ Z) (le : bad ⊆ bad') : MatchesOutside σ bad' w τ Z :=
  ⟨h.arithmetic.mono le, fun v k => h.nonempty v (mt (@le _) k), fun v k => h.unit v (mt (@le _) k), fun v k => h.eq v (mt (@le _) k)⟩

theorem mul (h : MatchesOutside σ bad w τ Z) (h' : MatchesOutside σ bad w' τ' Z') : MatchesOutside σ bad (w + w') (τ * τ') (product Z Z') where
  arithmetic := h.arithmetic.mul h'.arithmetic
  nonempty v good := by
    obtain ⟨a, ha⟩ := h.nonempty v good
    obtain ⟨b, hb⟩ := h'.nonempty v good
    exact ⟨a * b, Multiset.mem_bind.2 ⟨a, ha, Multiset.mem_map_of_mem _ hb⟩⟩
  unit v good z hz := by
    obtain ⟨a, ha, hz⟩ := Multiset.mem_bind.1 hz
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, h.unit v good a ha, h'.unit v good b hb, one_mul]
  eq v good φ hφ i := by
    rw [powerSum_product, ← h.eq v good φ hφ, ← h'.eq v good φ hφ, Pi.mul_apply, map_mul, mul_add, pow_add, div_mul_div_comm]

end MatchesOutside

variable [IsGalois ℚ Ω] [IsAlgClosed Ω]

theorem MatchesOutside.isAutomorphic [Borrowed] {σ : PadicAlgCl ℓ ≃+* ℂ} (h : MatchesOutside σ.toRingHom bad w τ Z)
    (small : Finset.Iic (discr F).natAbs ⊆ bad) : IsAutomorphic bad (inducedAt Z) := by
  have := Subgroup.quotient_finite_of_isOpen _ h.arithmetic.isOpen
  have : (inclusion Ω F).range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have induced := h.arithmetic.induce
  obtain ⟨_, ρ, trace⟩ := induced.isTrace.exists_rep
  obtain ⟨r, part, hpart, sum, -⟩ := Completion.exists_constituents ρ induced.isTrace.zero trace
  obtain ⟨f, -, sat⟩ := exists_exact_sum σ (fun i => induced.of_isSummand (hpart i).2) fun i => (hpart i).1
  refine .isAutomorphic_of_isobaric (π := ⟨r, f, 0⟩) (fun _ => rfl) fun v good => ?_
  have hp := v.residueChar_prime
  have frob := isGoodFrobenius_frob Ω hp good
  refine ⟨sat v _ _ frob fun i => ?_, fun zero => ?_, fun z hz => ?_⟩
  · have ne : ((√v.residueChar : ℝ) : ℂ) ^ (i * w) ≠ 0 := by simp [hp.ne_zero]
    rw [← sum, OtherFields.sum_inducedAt, div_eq_iff ne, ind_pow_eq_sum h.arithmetic.isTrace.conj hp (unramified_of_notMem small good) frob.isFrobenius
      (c := fun u => σ.symm (powerSum (residueDegree u) (Z u) i * (√v.residueChar : ℝ) ^ (i * w))) fun u φ e hφ => ?_]
    · simp [Finset.sum_mul, mul_assoc]
    have own := h.eq u (e ▸ good) φ hφ i
    rw [e, div_eq_iff ne] at own
    exact σ.eq_symm_apply.2 own
  · obtain ⟨𝔓, max, mem, -⟩ := frob.isFrobenius
    obtain ⟨u, -, e⟩ := exists_eq_comap hp mem (algebraMap (𝓞 F) _)
    obtain ⟨a, ha⟩ := h.nonempty u (e ▸ good)
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (residueDegree_pos u)
    exact Multiset.notMem_zero z (zero ▸ mem_induced.2 ⟨u, e, ha⟩)
  · obtain ⟨u, e, mem⟩ := mem_induced.1 hz
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (residueDegree_pos u).ne').1 (norm_pow z _ ▸ h.unit u (e ▸ good) _ mem)

variable (Ω σ) in
theorem exists_matchesOutside_curveSystem {W : WeierstrassCurve (𝓞 F)} (ne : W.Δ ≠ 0) (ell : ℓ ∈ bad)
    (small : Finset.Iic (discr F).natAbs ⊆ bad) (le : badPrimes W ⊆ bad) :
    ∃ χ : Gal(Ω/ℚ) → PadicAlgCl ℓ, MatchesOutside σ bad 1 χ (curveSystem W) := by
  have := isElliptic_baseChange ne
  have : IsAlgClosure F Ω := ⟨‹_›, .tower_top (K := ℚ) F⟩
  have e := IsAlgClosure.equiv F Ω (AlgebraicClosure F)
  have smooth (v : Place F) (good : v.residueChar ∉ bad) : (reduction W v).Δ ≠ 0 := (notMem_badPrimes ne).1 (mt (@le _) good) v rfl
  have isGood (v : Place F) (out : v ∉ primesAbove F bad) := (isGood_of_reduction (smooth v (mt mem_primesAbove.2 out))).1
  obtain ⟨ρ, tate⟩ := Elliptic.exists_isTateRep ℓ (W.baseChange F)
  have polynomials : HasPolynomials (primesAbove F bad) (Elliptic.cohomology ρ) fun v => (Elliptic.polynomial (W.baseChange F) v).map (Rat.castHom _) :=
    fun v out => tate.polynomials _ ⟨isGood v out, fun mem => out <| mem_primesAbove.2 <| by
      rwa [(Nat.prime_dvd_prime_iff_eq v.residueChar_prime Fact.out).1 ((natCast_mem_iff v ℓ).1 mem)]⟩
  replace polynomials := polynomials.comp e
  have sub : Character.Euler.badPrimes ℓ (primesAbove F bad) ⊆ bad :=
    Finset.insert_subset ell (Finset.union_subset small (Finset.image_subset_iff.2 fun _ => mem_primesAbove.1))
  refine ⟨_, (polynomials.isArithmetic (tate.continuous_cohomology.comp (Character.Euler.continuous_autCongr e))
    (fun v _ => Elliptic.isIntegral_polynomial _ v) fun v out => by simpa only [absNorm_rpow] using (isGood v out).pure).mono sub,
    fun v _ => Multiset.card_pos_iff_exists_mem.1 (two_pos.trans_eq (card_parameters _).symm),
    fun v good => norm_curveSystem (smooth v good), fun v good φ hφ i => ?_⟩
  have root : √(Ideal.absNorm v.asIdeal) = √v.residueChar ^ (residueDegree v * 1) := by rw [← absNorm_rpow, Real.sqrt_eq_rpow, Nat.cast_one]
  rw [curveSystem_eq_map (smooth v good), root, Elliptic.eigenvalues, ← Elliptic.map_polynomial (σ.comp (Rat.castHom _)), ← Polynomial.map_map,
    (IsAlgClosed.splits _).roots_map, Complex.ofReal_pow, powerSum_map_div _ (residueDegree_pos v),
    ← polynomials.extendedTrace_pow (mt (@sub _) good) hφ]

theorem hasInner_of_irreducible (h : Matches σ w τ Z) (irr : IsIrreducibleTrace (inclusion Ω F).range τ) : HasInner (traces Z) (traces Z) 1 := by
  obtain ⟨K, _, _, law, χ, curve, -, models⟩ := exists_models (J := Unit) (ι := Unit) (F := fun _ => F) (isRational_one Ω σ) fun _ _ => h
  obtain ⟨M, has⟩ := models ()
  obtain ⟨g, hg, norm⟩ := has ()
  have cont := M.continuous hg
  obtain ⟨m, hm, mean⟩ := (M.shows (M.mul hg (M.conjugate hg))).exists_mean curve
  simp only [fieldSums_one, sum_product_conjugate, Complex.ofReal_pow, ← Complex.mul_conj'] at mean
  refine Eq.subst (motive := PrimeMean _) ((Complex.ofReal_injective (hm.trans ?_)).trans (norm irr)) mean
  rw [← MeasureTheory.integral_finsetSum _ fun r _ => integrable_of_sheet (f := fun x => ‖g r x‖ ^ 2) (by fun_prop) _, ← integral_complex_ofReal]
  simp [Complex.mul_conj']

theorem exists_system [Borrowed] (σ : PadicAlgCl ℓ ≃+* ℂ) (h : IsArithmetic bad (inclusion Ω F).range w τ)
    (irr : IsIrreducibleTrace (inclusion Ω F).range τ) : ∃ (Z : Completion.System F) (bad' : Finset ℕ), Matches σ.toRingHom w τ Z ∧
      HasInner (traces Z) (traces Z) 1 ∧ IsAutomorphic bad' (inducedAt Z) ∧
      ∀ W : WeierstrassCurve (𝓞 F), W.Δ ≠ 0 → IsAutomorphic (bad' ∪ badPrimes W) (inducedAt (product Z (curveSystem W))) := by
  obtain ⟨bad, h, small⟩ : ∃ bad, IsArithmetic bad (inclusion Ω F).range w τ ∧ Finset.Iic (discr F).natAbs ⊆ bad :=
    ⟨_, h.mono Finset.subset_union_left, Finset.subset_union_right⟩
  choose! Z card unit eq using fun (v : Place F) good => OtherFields.exists_eigenvalues σ.toRingHom h.1 v good (unramified_of_notMem small good)
  have := Subgroup.quotient_finite_of_isOpen _ h.isOpen
  have : (inclusion Ω F).range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, pos, rank, -⟩ := irr.exists_rank
  have exact : MatchesOutside σ.toRingHom bad w τ Z :=
    ⟨h, fun v good => Multiset.card_pos_iff_exists_mem.1 (lt_of_lt_of_eq pos (by simpa [rank] using card v good)), unit, eq⟩
  have almost : Matches σ.toRingHom w τ Z := ⟨⟨bad, h⟩, (tendsto_residueChar.eventually bad.eventually_cofinite_notMem).mono eq⟩
  refine ⟨Z, bad, almost, hasInner_of_irreducible almost irr, exact.isAutomorphic small, fun W ne => ?_⟩
  have le : bad ⊆ bad ∪ badPrimes W := Finset.subset_union_left
  obtain ⟨χ, curve⟩ := exists_matchesOutside_curveSystem Ω σ.toRingHom ne (le h.ell_mem) (small.trans le) Finset.subset_union_right
  exact ((exact.mono le).mul curve).isAutomorphic (small.trans le)

end FontaineMazurTheory.Automorphy.EllipticTwists
