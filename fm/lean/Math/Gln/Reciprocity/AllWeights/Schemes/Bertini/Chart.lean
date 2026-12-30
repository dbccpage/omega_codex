import Gln.Reciprocity.AllWeights.Schemes.Bertini.DimensionCount
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.AllWeights.Schemes.Bertini.JacobianCriterion

noncomputable section

open MvPolynomial RingHom TensorProduct

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {O B : Type} [CommRing O] [CommRing B] [Algebra O B] {N : ℕ} {u : Fin (N + 1) → B}


namespace BertiniChart

def baseChange (R : Type) [CommRing R] [Algebra O R] (δ : Derivation O B B) : Derivation R (R ⊗[O] B) (R ⊗[O] B) :=
  Derivation.mk' (δ.toLinearMap.baseChange R) fun x y => by
    induction x with
    | zero => simp
    | add a b ha hb => simp only [add_mul, map_add, ha, hb, smul_eq_mul]; ring
    | tmul r a =>
      induction y with
      | zero => simp
      | add a b ha hb => simp only [mul_add, map_add, ha, hb, smul_eq_mul]; ring
      | tmul s b => simp [tmul_add, mul_comm r s]

theorem baseChange_tmul (R : Type) [CommRing R] [Algebra O R] (δ : Derivation O B B) (r : R) (b : B) :
    baseChange R δ (r ⊗ₜ b) = r ⊗ₜ δ b := rfl

theorem exists_primitive [IsDomain O] [IsDiscreteValuationRing O] (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]
    {f : MvPolynomial (Fin (N + 1)) K} (hf : f ≠ 0) :
    ∃ (g : MvPolynomial (Fin (N + 1)) O) (c : K), g.map (IsLocalRing.residue O) ≠ 0 ∧ g.map (algebraMap O K) = C c * f := by
  let := MvPolynomial.algebraMvPolynomial (σ := Fin (N + 1)) (R := O) (S := K)
  obtain ⟨⟨g, _, m, hm, rfl⟩, e⟩ := IsLocalization.surj ((nonZeroDivisors O).map (C (σ := Fin (N + 1)))) f
  replace e : f * C (algebraMap O K m) = g.map (algebraMap O K) := by
    rw [← map_C]; exact e
  have inj := IsFractionRing.injective O K
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero, C_eq_zero, map_eq_zero_iff _ inj] at e
    exact e.elim hf (nonZeroDivisors.ne_zero hm)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have nu : ¬ IsUnit (C ϖ : MvPolynomial (Fin (N + 1)) O) := fun hu =>
    hϖ.not_isUnit (by simpa using hu.map constantCoeff)
  obtain ⟨n, a, ha, rfl⟩ := WfDvdMonoid.max_power_factor' hg nu
  have h0 : algebraMap O K ϖ ≠ 0 := (map_ne_zero_iff _ inj).mpr hϖ.ne_zero
  refine ⟨a, (algebraMap O K ϖ ^ n)⁻¹ * algebraMap O K m, fun H => ha ?_, ?_⟩
  · rw [CompatibilityTheory.MvPolynomial.C_dvd_iff_dvd_coeff]
    intro i
    have := congrArg (coeff i) H
    rwa [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_zero, IsLocalRing.residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at this
  · rw [map_mul, mul_assoc, mul_comm _ f, e, map_mul, map_pow, map_C, ← C_pow, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ (pow_ne_zero n h0), map_one, one_mul]

theorem exists_relation_integral [IsDomain O] [IsDiscreteValuationRing O] {n : ℕ}
    [Algebra.IsStandardSmoothOfRelativeDimension n O B] {i : Fin (N + 1)} (one : u i = 1)
    (span : Submodule.span B (Set.range fun l => KaehlerDifferential.D O B (u l)) = ⊤) :
    ∃ Δ : MvPolynomial (Fin (N + 1)) O, Δ.map (IsLocalRing.residue O) ≠ 0 ∧
      ∀ (Ω : Type) [Field Ω] (x : B →+* Ω) (t : Fin (N + 1) → Ω), ∑ l, t l * x (u l) = 0 →
      (∀ D : Derivation O B B, ∑ l, t l * x (D (u l)) = 0) → Δ.eval₂ (x.comp (algebraMap O B)) t = 0 := by
  obtain ⟨f₁, h₁, H₁⟩ := exists_relation (n := n) one span (IsLocalRing.ResidueField O)
  obtain ⟨f₂, h₂, H₂⟩ := exists_relation (n := n) one span (FractionRing O)
  obtain ⟨g₁, rfl⟩ := map_surjective (IsLocalRing.residue O) IsLocalRing.residue_surjective f₁
  obtain ⟨g₂, c, hg₂, e⟩ := exists_primitive (O := O) (FractionRing O) h₂
  refine ⟨g₁ * g₂, by rw [map_mul]; exact mul_ne_zero h₁ hg₂, fun Ω _ x t ht hD => ?_⟩
  rw [eval₂_mul, mul_eq_zero]
  by_cases inj : Function.Injective (x.comp (algebraMap O B))
  · right
    have hκ : x.comp (algebraMap O B) = (IsFractionRing.lift inj : FractionRing O →+* Ω).comp (algebraMap O _) := by
      ext a; simp
    have := H₂ Ω _ x t hκ ht hD
    rw [hκ, ← eval₂_map, e, eval₂_mul, this, mul_zero]
  · left
    have hm : (RingHom.ker (x.comp (algebraMap O B))).IsMaximal :=
      (RingHom.ker_isPrime _).isMaximal (by rwa [Ne, ← RingHom.injective_iff_ker_eq_bot])
    let κ : IsLocalRing.ResidueField O →+* Ω := Ideal.Quotient.lift _ (x.comp (algebraMap O B)) fun a ha => by
      rwa [← IsLocalRing.eq_maximalIdeal hm] at ha
    have hκ : x.comp (algebraMap O B) = κ.comp (algebraMap O _) := by
      ext a; rfl
    have := H₁ Ω κ x t hκ ht hD
    rw [eval₂_map] at this
    rw [hκ]; exact this

end BertiniChart

theorem exists_discriminant [IsDomain O] [IsDiscreteValuationRing O] {d : ℕ} [Algebra.IsStandardSmoothOfRelativeDimension (d + 1) O B]
    {i : Fin (N + 1)} (one : u i = 1) (span : Submodule.span B (Set.range fun l => KaehlerDifferential.D O B (u l)) = ⊤) :
    ∃ Δ : MvPolynomial (Fin (N + 1)) O, Δ.map (IsLocalRing.residue O) ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [Algebra O R] (t : Fin (N + 1) → R), IsUnit (aeval t Δ) →
        Locally (IsStandardSmoothOfRelativeDimension d) (algebraMap R ((R ⊗[O] B) ⧸ Ideal.span {∑ l, t l ⊗ₜ[O] u l})) := by
  obtain ⟨Δ, hΔ, H⟩ := BertiniChart.exists_relation_integral (n := d + 1) one span
  refine ⟨Δ, hΔ, fun R _ _ t ht => locally_smooth_quotient fun 𝔭 _ mem => ?_⟩
  by_contra hD
  let ψ : R ⊗[O] B →+* 𝔭.ResidueField := algebraMap _ _
  let ρ : R →+* 𝔭.ResidueField := ψ.comp Algebra.TensorProduct.includeLeftRingHom
  let x : B →+* 𝔭.ResidueField := ψ.comp (Algebra.TensorProduct.includeRight (R := O) (A := R) (B := B)).toRingHom
  have key (v : Fin (N + 1) → B) (hv : ∑ l, t l ⊗ₜ[O] v l ∈ 𝔭) : ∑ l, ρ (t l) * x (v l) = 0 := by
    rw [← Ideal.algebraMap_residueField_eq_zero, map_sum] at hv
    rw [← hv]
    refine Finset.sum_congr rfl fun l _ => ?_
    change ψ (t l ⊗ₜ 1) * ψ (1 ⊗ₜ v l) = ψ _
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have zero := H _ x (fun l => ρ (t l)) (key u mem) fun δ => key (fun l => δ (u l)) (by
    by_contra hn
    refine hD ⟨BertiniChart.baseChange R δ, ?_⟩
    rw [map_sum]
    exact hn)
  have comp : x.comp (algebraMap O B) = ρ.comp (algebraMap O R) := by
    ext a
    change ψ (1 ⊗ₜ algebraMap O B a) = ψ (algebraMap O R a ⊗ₜ 1)
    rw [Algebra.algebraMap_eq_smul_one a, Algebra.algebraMap_eq_smul_one a, smul_tmul]
  refine (ht.map ρ).ne_zero ?_
  rw [aeval_def, eval₂_comp_left, ← comp]
  exact zero

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
