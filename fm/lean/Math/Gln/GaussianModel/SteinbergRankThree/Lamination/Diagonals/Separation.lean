import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Functions
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

noncomputable section

namespace SteinbergRankThree.Lam

open Half Matrix

variable [Datum]

theorem exists_left_eigenvector_of_no_fixed_point {γ : GL (Fin 3) ℚ_[ℓ]} (h : ∀ z : Hs, γ • z ≠ z) : ∃ a ≠ 0, ∃ c : ℚ_[ℓ], a ᵥ* γ.1 = c • a := by
  obtain ⟨μ, e⟩ := Module.End.exists_eigenvalue (γ.1.map (algebraMap _ Cl)).mulVecLin
  obtain ⟨v, e⟩ := e.exists_hasEigenvector
  let F : (Fin 3 → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Cl := Fintype.linearCombination _ v
  have row (i) : F (γ i) = μ * v i := by
    simpa [F, Fintype.linearCombination_apply, mulVec, dotProduct, Algebra.smul_def] using congrFun e.apply_eq_smul i
  have k (a) : F (a ᵥ* γ.1) = μ * F a := by
    simp only [vecMul_eq_sum, map_sum, map_smul, row]; simp [F, Fintype.linearCombination_apply, Finset.mul_sum]
  obtain ⟨a, z, n⟩ : ∃ a, F a = 0 ∧ a ≠ 0 := by
    by_contra! q
    have i : LinearIndependent ℚ_[ℓ] v := Fintype.linearIndependent_iff.2 fun a z => congrFun (q a z)
    have f (j) : (Hs.of v i).form (γ j) = μ * (Hs.of v i).vec j := by
      have := row j
      simp only [F, Fintype.linearCombination_apply] at this
      simp only [Hs.form_apply, Hs.of, Pi.smul_apply, smul_eq_mul, ← mul_smul_comm, ← Finset.mul_sum, this, mul_left_comm]
    have z := Hs.factor_ne_zero γ (Hs.of v i)
    refine h (.of v i) (Hs.ext (funext fun j => ?_))
    simp_all [Hs.vec_smul, Hs.factor]
  by_cases p : ∃ c : ℚ_[ℓ], a ᵥ* γ.1 = c • a
  · exact ⟨a, n, p⟩
  have i : LinearIndependent ℚ_[ℓ] ![(⟨a, z⟩ : F.ker), ⟨a ᵥ* γ.1, by simp [k, z]⟩] :=
    (LinearIndependent.pair_iff' (by simpa [Subtype.ext_iff])).2 fun c e => p ⟨c, (congrArg Subtype.val e).symm⟩
  have r : Module.finrank ℚ_[ℓ] F.range ≤ 1 := by
    have := i.fintype_card_le_finrank; have := F.finrank_range_add_finrank_ker
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at *; omega
  obtain ⟨⟨_, b, rfl⟩, r⟩ := finrank_le_one_iff.1 r
  have r (a) : ∃ c : ℚ_[ℓ], c • F b = F a := (r ⟨_, a, rfl⟩).imp fun _ => congrArg Subtype.val
  obtain ⟨c, q⟩ := r (b ᵥ* γ.1)
  by_contra! no
  let M : Module.End ℚ_[ℓ] (Fin 3 → ℚ_[ℓ]) := γ.1.vecMulLinear - c • LinearMap.id
  have s : Function.Surjective M :=
    LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero M).2 fun a z => by_contra fun n => no a n c (sub_eq_zero.1 z))
  refine e.2 (funext fun j => ?_)
  obtain ⟨a, s⟩ := s (Pi.single j 1)
  obtain ⟨d, r⟩ := r a
  have : F (a ᵥ* γ.1 - c • a) = v j := (congrArg F s).trans (by simp [F])
  rw [← this, map_sub, map_smul, k, ← r, smul_comm c, q, k, mul_smul_comm, sub_self]; rfl

theorem exists_separator {γ δ : GL (Fin 3) ℚ_[ℓ]} (h : ∀ z : Hs, γ • z ≠ δ • z) :
    ∃ e : Hs × Hs → Cl, IsFn ⊥ e ∧ ∀ z, e (z, γ • z) = 1 ∧ e (z, δ • z) = 0 := by
  obtain ⟨γ, rfl⟩ := mul_left_surjective δ γ
  have h (z : Hs) : γ • z ≠ z := by simpa [mul_smul] using h z
  obtain _ | ⟨⟨y⟩⟩ := isEmpty_or_nonempty Hs
  · exact ⟨_, isFn_zero, isEmptyElim⟩
  obtain ⟨a, n, c, e⟩ := exists_left_eigenvector_of_no_fixed_point h
  have p : c ≠ 0 := by rintro rfl; simpa [e, n] using Hs.form_smul γ y a
  obtain ⟨b, m⟩ : ∃ b, b ᵥ* γ.1 - c • b ≠ 0 := by
    by_contra! q
    have f (j) : y.form (γ j) = c • y.vec j := by
      have := congrArg y.form (sub_eq_zero.1 (q (Pi.single j 1)))
      rwa [single_one_vecMul, map_smul, Hs.form, Fintype.linearCombination_apply_single, one_smul] at this
    exact h y (by ext j; simp [Hs.vec_smul, Hs.factor, f, Algebra.smul_def, p])
  refine ⟨fun z => c • z.1.form a / z.1.form (b ᵥ* γ.1 - c • b) * ((δ⁻¹ • z.2).form b / (δ⁻¹ • z.2).form a - z.1.form b / z.1.form a), by is_fn,
    fun z => ⟨?_, by simp⟩⟩
  have n := (Hs.form_eq_zero (z := z)).not.2 n
  have m := (Hs.form_eq_zero (z := z)).not.2 m
  have p : algebraMap _ Cl c ≠ 0 := by simpa
  have := Hs.factor_ne_zero γ z
  simp only [mul_smul, inv_smul_smul, Hs.form_smul, e, map_sub, map_smul] at m ⊢
  simp only [Algebra.smul_def] at m ⊢
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq m]; field_simp

end SteinbergRankThree.Lam
