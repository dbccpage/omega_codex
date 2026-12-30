import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.EulerFactors.Statement
import Gln.Reciprocity.FontaineMazur.WeightMonodromyStatement
import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.Main

set_option autoImplicit false

open NumberField IsDedekindDomain Polynomial Matrix

namespace MainClauses.ArithmeticGeometry.Variety

theorem exists_prime {F Ω Ω' : Type} [Field F] [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω'] (c : Ω ≃ₐ[F] Ω') {𝔭 : Ideal (𝓞 F)} {𝔔 : Ideal (𝓞 Ω')}
    (max : 𝔔.IsMaximal) (lies : 𝔔.LiesOver 𝔭) : ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      (∀ g ∈ 𝔔.inertia Gal(Ω'/F), c.autCongr.symm g ∈ 𝔓.inertia Gal(Ω/F)) ∧
      ∀ (g : Gal(Ω'/F)) (n : ℕ), (∀ x : 𝓞 Ω', g • x - x ^ n ∈ 𝔔) → ∀ x : 𝓞 Ω, c.autCongr.symm g • x - x ^ n ∈ 𝔓 := by
  let f : 𝓞 Ω ≃ₐ[𝓞 F] 𝓞 Ω' := RingOfIntegers.mapAlgEquiv c
  have smul (g : Gal(Ω'/F)) (x : 𝓞 Ω) : f (c.autCongr.symm g • x) = g • f x := RingOfIntegers.ext (c.apply_symm_apply (g (c x)))
  refine ⟨𝔔.comap f, inferInstance, inferInstance, fun g hg x => Ideal.mem_comap.2 ?_, fun g n hg x => Ideal.mem_comap.2 ?_⟩
  · rw [map_sub, smul]
    exact hg (f x)
  · rw [map_sub, map_pow, smul]
    exact hg (f x)

theorem sq_rpow (q : ℕ) (k : ℤ) : ((q : ℝ) ^ ((k : ℝ) / 2)) ^ 2 = (q : ℝ) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show (k : ℝ) / 2 * (2 : ℕ) = k by push_cast; ring, Real.rpow_intCast]

theorem exists_integer {Z : Multiset ℂ} {q : ℕ} (one : 1 < q) (int : ∀ α ∈ Z, IsIntegral ℤ α) {Q₀ : ℚ[X]}
    (h : ∀ s : ℂ, (Z.map fun α => 1 - α * (q : ℂ) ^ (-s)).prod = aeval ((q : ℂ) ^ (-s)) Q₀) : ∃ Q : ℤ[X], Q.Monic ∧ Q.aroots ℂ = Z := by
  set p := (Z.map fun α => X - C α).prod with hp
  have fixed (γ : ℂ ≃+* ℂ) : p.map γ.toRingHom = p := by
    refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((q ^ n : ℕ) : ℂ))
      (Nat.cast_injective.comp (Nat.pow_right_injective one)) fun n => ?_)
    have ne : ((q ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (by omega))
    have value : p.eval ((q ^ n : ℕ) : ℂ) = ((((q ^ n : ℕ) : ℚ) ^ Z.card * Q₀.eval ((q ^ n : ℕ) : ℚ)⁻¹ : ℚ) : ℂ) := by
      have := h n
      rw [Complex.cpow_neg, Complex.cpow_natCast, ← Nat.cast_pow] at this
      have e : ((Q₀.eval ((q ^ n : ℕ) : ℚ)⁻¹ : ℚ) : ℂ) = aeval ((q ^ n : ℕ) : ℂ)⁻¹ Q₀ := by
        rw [← map_natCast (algebraMap ℚ ℂ), ← map_inv₀, aeval_algebraMap_apply_eq_algebraMap_eval]
        rfl
      rw [Rat.cast_mul, e, ← this, Rat.cast_pow, Rat.cast_natCast, ← Multiset.prod_replicate Z.card, ← Multiset.map_const', ← Multiset.prod_map_mul, hp,
        eval_multiset_prod, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun α _ => by
        rw [Function.comp_apply, eval_sub, eval_X, eval_C, mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ ne, mul_one])
    rw [Set.mem_ofPred_eq, eval_natCast_map, value, map_ratCast]
  have coeffs : ∀ n, IsIntegral ℤ (p.coeff n) := by
    refine Multiset.prod_induction (fun p : ℂ[X] => ∀ n, IsIntegral ℤ (p.coeff n)) _ (fun a b ha hb n => ?_) (fun n => ?_) fun a mem n => ?_
    · rw [coeff_mul]
      exact IsIntegral.sum _ fun c _ => (ha _).mul (hb _)
    · simp [coeff_one, apply_ite, isIntegral_one, isIntegral_zero]
    · obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 mem
      rw [coeff_sub]
      exact .sub (by simp [coeff_X, apply_ite, isIntegral_one, isIntegral_zero]) (by simp [coeff_C, apply_ite, isIntegral_zero, int α hα])
  obtain ⟨Q, eq, -, monic⟩ := lifts_and_degree_eq_and_monic (f := algebraMap ℤ ℂ) (p := p) ((lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨a, e⟩ := IntermediateField.mem_bot.1 (ReciprocityAllWeights.GaloisConjugates.mem_of_fixed ReciprocityAllWeights.GaloisConjugates.extension ⊥ fun γ _ => show γ (p.coeff n) = p.coeff n by
      have := congrArg (·.coeff n) (fixed γ)
      rwa [Polynomial.coeff_map] at this)
    have k := coeffs n
    rw [← e, isIntegral_algebraMap_iff] at k
    obtain ⟨z, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral k
    exact ⟨z, (IsScalarTower.algebraMap_apply ℤ ℚ ℂ z).trans e⟩) (monic_multiset_prod_of_monic _ _ fun α _ => monic_X_sub_C α)
  exact ⟨Q, monic, by rw [aroots_def, eq, roots_multiset_prod_X_sub_C]⟩

variable {L : Type} [Field L] {r : ℕ} {M N : Matrix (Fin r) (Fin r) L} {U : Submodule L (Fin r → L)} {Q : L[X]}

theorem eq_charpoly (h : FontaineMazurTheory.HasCharpolyOn M U Q) (all : ∀ v, v ∈ U) : Q = M.charpoly := by
  obtain rfl : U = ⊤ := eq_top_iff.2 fun v _ => all v
  obtain ⟨keeps, rfl⟩ := h
  rw [← LinearEquiv.charpoly_conj Submodule.topEquiv, ← Matrix.charpoly_toLin']
  rfl

variable [CharZero L]

theorem one_le_of_conjugates {α : L} (int : IsIntegral ℤ α) (ne : α ≠ 0) {t : ℝ} (pos : 0 ≤ t) (h : ∀ z ∈ (minpoly ℚ α).aroots ℂ, ‖z‖ = t) : 1 ≤ t := by
  have rat : IsIntegral ℚ α := int.tower_top
  have zero := minpoly.coeff_zero_ne_zero rat ne
  have e := congrArg normHom ((IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ ℂ))).eval_eq_prod_roots_of_monic ((minpoly.monic rat).map _) 0)
  rw [map_multiset_prod, Multiset.map_map, Multiset.map_congr (g := fun _ => t) rfl fun z hz => by simpa using h z hz, Multiset.map_const',
    Multiset.prod_replicate, IsAlgClosed.card_roots_eq_natDegree, natDegree_map, ← coeff_zero_eq_eval_zero, coeff_map] at e
  rw [← one_le_pow_iff_of_nonneg pos (minpoly.natDegree_pos rat).ne', ← e]
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int, coeff_map] at zero ⊢
  have : (1 : ℝ) ≤ |(((minpoly ℤ α).coeff 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs fun k => zero (by rw [k, map_zero])
  simpa using this

theorem weights {q w : ℕ} (one : 1 < q) (span : ⨆ i : ℤ, FontaineMazurTheory.weightSpace M q (w + i) = ⊤)
    (bij : ∀ i : ℕ, Set.InjOn (N ^ i).mulVec (FontaineMazurTheory.weightSpace M q (w + (i : ℤ)))) (h : FontaineMazurTheory.HasCharpolyOn M U Q) (zero : ∀ v ∈ U, N *ᵥ v = 0)
    (σ : L →+* ℂ) {α : L} (root : Q.IsRoot α) : IsIntegral ℤ α ∧ ∃ j ≤ w, ‖σ α‖ ^ 2 = (q : ℝ) ^ j := by
  obtain ⟨keeps, rfl⟩ := h
  obtain ⟨u, hu⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 root).exists_hasEigenvector
  have ne : u.val ≠ 0 := fun k => hu.2 (Subtype.ext k)
  have mem : u.val ∈ Module.End.maxGenEigenspace M.mulVecLin α := (Module.End.mem_maxGenEigenspace ..).2
    ⟨1, by rw [pow_one]; exact sub_eq_zero.2 (congrArg Subtype.val hu.apply_eq_smul)⟩
  obtain ⟨i, hi⟩ : ∃ i : ℤ, IsIntegral ℤ α ∧ ∀ z ∈ (minpoly ℚ α).aroots ℂ, ‖z‖ = (q : ℝ) ^ (((w + i : ℤ) : ℝ) / 2) := by
    by_contra no
    refine ne (Submodule.disjoint_def.1 (Module.End.independent_maxGenEigenspace M.mulVecLin α) _ mem
      ((span.ge.trans (iSup_le fun i => iSup₂_le fun β hβ => ?_)) Submodule.mem_top))
    exact le_iSup₂_of_le β (fun e => no ⟨i, e ▸ hβ⟩) le_rfl
  have rat : IsIntegral ℚ α := hi.1.tower_top
  have size := hi.2 (σ α) (mem_aroots.2 ⟨minpoly.ne_zero rat, (aeval_algHom_apply σ.toRatAlgHom α _).trans (by rw [minpoly.aeval, map_zero])⟩)
  have q1 : (1 : ℝ) < q := by exact_mod_cast one
  have pos := Real.rpow_pos_of_pos (zero_lt_one.trans q1) (((w + i : ℤ) : ℝ) / 2)
  have lo : 0 ≤ (w : ℤ) + i := by
    have := one_le_pow₀ (n := 2) (one_le_of_conjugates hi.1 (fun k => by rw [k, map_zero, norm_zero] at size; exact pos.ne size) pos.le hi.2)
    rwa [sq_rpow, one_le_zpow_iff_right₀ q1] at this
  have hi' : i ≤ 0 := by
    by_contra! k
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n + 1 : ℕ) := ⟨(i - 1).toNat, by omega⟩
    refine ne (bij (n + 1) (Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hi mem)) (zero_mem _) ?_)
    rw [pow_succ, ← mulVec_mulVec, zero _ u.2, mulVec_zero, mulVec_zero]
  obtain ⟨j, e⟩ := Int.eq_ofNat_of_zero_le lo
  exact ⟨hi.1, j, by omega, by rw [size, sq_rpow, e, zpow_natCast]⟩

end MainClauses.ArithmeticGeometry.Variety
