import Gln.GaussianModel.Foundations.Motives.Arithmetic.PadicFractionalParts

noncomputable section
namespace GaussianFoundations.Motives
variable {ℓ r : ℕ} [Fact ℓ.Prime]

def frac : ℚ_[ℓ] →+ UnitAddCircle := (Arithmetic.exists_frac ℓ).choose

theorem frac_eq_zero {x : ℚ_[ℓ]} (h : ‖x‖ ≤ 1) : frac x = 0 := (Arithmetic.exists_frac ℓ).choose_spec.1 x h
theorem frac_inv_pow (n : ℕ) : frac (ℓ ^ n : ℚ_[ℓ])⁻¹ = ((ℓ ^ n)⁻¹ : ℝ) := (Arithmetic.exists_frac ℓ).choose_spec.2 n

namespace System

def translate (g : GalQ) : (GalQ → ℚ_[ℓ]) →ₗ[ℤ_[ℓ]] GalQ → ℚ_[ℓ] := .funLeft _ _ (· * g)

@[simp] theorem translate_apply (g σ : GalQ) (f : GalQ → ℚ_[ℓ]) : translate g f σ = f (σ * g) := rfl

variable (S : System ℓ r) (N : ℕ)

def f (i : ℕ) (σ : GalQ) : ℚ_[ℓ] := (S.ρ σ).trace ^ i

def M : Submodule ℤ_[ℓ] (GalQ → ℚ_[ℓ]) := .span _ {x | ∃ i ≤ N, ∃ g, translate g (S.f i) = x}

def Coef := (GalQ → ℚ_[ℓ]) ⧸ S.M N
deriving AddCommGroup, Module ℤ_[ℓ]

def V (j : ℕ) : AddSubgroup (S.Coef N) := (nsmulAddMonoidHom (ℓ ^ j)).ker

variable {S N}

theorem translate_mem (g : GalQ) : S.M N ≤ (S.M N).comap (translate g) :=
  Submodule.span_le.2 fun _ ⟨i, l, h, e⟩ => e ▸ Submodule.subset_span ⟨i, l, g * h, rfl⟩

theorem norm_le_one {x} (h : x ∈ S.M N) (σ : GalQ) : ‖x σ‖ ≤ 1 := by
  induction h using Submodule.span_induction with
  | mem x h => obtain ⟨i, -, g, rfl⟩ := h; exact (norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) (S.norm_padic_trace _))
  | zero => simp
  | add x y _ _ h k => exact (Padic.nonarchimedean ..).trans (max_le h k)
  | smul a x _ h => exact (norm_mul a.1 _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) a.2).trans h)

instance : DistribMulAction GalQ (S.Coef N) where
  smul g := (S.M N).mapQ _ (translate g) (translate_mem g)
  one_smul := Quotient.ind fun _ => rfl
  mul_smul _ _ := Quotient.ind fun _ => rfl
  smul_zero _ := rfl
  smul_add _ := Quotient.ind₂ fun _ _ => rfl

end System

def value {S : System ℓ r} {N : ℕ} (σ : GalQ) : S.Coef N →+ UnitAddCircle :=
  QuotientAddGroup.lift (S.M N).toAddSubgroup (frac.comp (Pi.evalAddMonoidHom _ σ)) fun _ h => frac_eq_zero (System.norm_le_one h σ)

end GaussianFoundations.Motives
