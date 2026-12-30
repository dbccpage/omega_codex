import Mathlib
import Gln.GaussianModel.Foundations.Statement.GaloisSystems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Motives (Qbar GalQ)
variable (p : ℕ) [Fact p.Prime]

abbrev PadicAbsoluteGaloisGroup := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p

variable {p} in
@[simp] theorem PadicAbsoluteGaloisGroup.norm_apply (σ : PadicAbsoluteGaloisGroup p) (x) : ‖σ x‖ = ‖x‖ := (spectralNorm_eq_of_equiv σ x).symm

theorem PadicAbsoluteGaloisGroup.norm_pow_sub_le {F : Type*} [NormedField F] [IsUltrametricDist F] {x y : F} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_)
  simpa using mul_le_mul (pow_le_one₀ (n := i) (norm_nonneg _) a) (pow_le_one₀ (n := n - 1 - i) (norm_nonneg _) b) (by positivity) zero_le_one

def WeilGroup : Subgroup (PadicAbsoluteGaloisGroup p × Multiplicative ℤ) where
  carrier := {w | ∃ a b : ℕ, w.2.toAdd = a - b ∧ ∀ x, ‖x‖ ≤ 1 → ‖w.1 x ^ p ^ b - x ^ p ^ a‖ < 1}
  one_mem' := ⟨0, 0, rfl, by simp⟩
  mul_mem' := fun {v w} ⟨a, b, e, h⟩ ⟨c, d, f, j⟩ => ⟨c + a, b + d, by simp [e, f]; ring, fun x l => by
    rw [← sub_add_sub_cancel _ ((w.1 x ^ p ^ a) ^ p ^ d), pow_add, pow_add, pow_mul, pow_mul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · refine (PadicAbsoluteGaloisGroup.norm_pow_sub_le ?_ ?_ _).trans_lt (h (w.1 x) (by simpa)) <;> simpa using pow_le_one₀ (norm_nonneg _) l
    · rw [pow_right_comm]
      refine (PadicAbsoluteGaloisGroup.norm_pow_sub_le ?_ ?_ _).trans_lt (j x l) <;> simpa using pow_le_one₀ (norm_nonneg _) l⟩
  inv_mem' := fun {w} ⟨a, b, e, h⟩ => ⟨b, a, by simp [e], fun x l => by simpa [norm_sub_rev] using h (w.1.symm x) (by simpa)⟩

variable {p}

def WeilGroup.gal : WeilGroup p →* PadicAbsoluteGaloisGroup p := (MonoidHom.fst _ _).comp (WeilGroup p).subtype

def WeilGroup.deg (w : WeilGroup p) : ℤ := w.1.2.toAdd

def PadicAbsoluteGaloisGroup.restrict (ι : Qbar →ₐ[ℚ] PadicAlgCl p) : PadicAbsoluteGaloisGroup p →* GalQ :=
  letI := ι.toAlgebra
  (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := PadicAlgCl p) Qbar).comp (.mk' (AlgEquiv.restrictScalars ℚ) fun _ _ => rfl)

@[simp] theorem PadicAbsoluteGaloisGroup.restrict_apply (ι : Qbar →ₐ[ℚ] PadicAlgCl p) (σ : PadicAbsoluteGaloisGroup p) (x : Qbar) : ι (restrict ι σ x) = σ (ι x) :=
  letI := ι.toAlgebra
  (σ.restrictScalars ℚ).restrictNormal_commutes Qbar x

variable (L : IntermediateField ℚ_[p] (PadicAlgCl p))

def PadicAbsoluteGaloisGroup.primeNorm : ℝ := sSup (norm '' {x : PadicAlgCl p | x ∈ L ∧ ‖x‖ < 1})

def PadicAbsoluteGaloisGroup.lower (u : ℝ) : Subgroup (PadicAbsoluteGaloisGroup p) where
  carrier := {σ | ∀ x ∈ L, ‖x‖ ≤ 1 → ‖σ x - x‖ ≤ primeNorm L ^ (u + 1)}
  one_mem' _ _ _ := by simpa [primeNorm] using Real.rpow_nonneg (Real.sSup_nonneg (by simp +contextual [eq_comm])) _
  mul_mem' {σ τ} s t x m l := by
    rw [← sub_add_sub_cancel _ (σ x), AlgEquiv.mul_apply, ← map_sub]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_apply σ _).trans_le (t x m l)) (s x m l))
  inv_mem' {σ} s x m l := by rw [← norm_apply σ, map_sub, norm_sub_rev]; simpa using s x m l

def PadicAbsoluteGaloisGroup.herbrand (u : ℝ) : ℝ := ∫ t in 0..u, ((lower L t).relIndex (lower L 0) : ℝ)⁻¹

variable (p)

def PadicAbsoluteGaloisGroup.upper (s : ℝ) : Subgroup (PadicAbsoluteGaloisGroup p) :=
  ⨅ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] L) (_ : IsGalois ℚ_[p] L) (u ≥ 0) (_ : herbrand L u ≤ s), lower L u

def WeilGroup.inertia : Subgroup (WeilGroup p) := ((MonoidHom.snd _ _).comp (WeilGroup p).subtype).ker

def WeilGroup.ramificationGroup (s : ℝ) : Subgroup (WeilGroup p) := inertia p ⊓ (PadicAbsoluteGaloisGroup.upper p (s - 1)).comap gal

end QuaternionForms
