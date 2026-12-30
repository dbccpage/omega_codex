import Gln.GaussianModel.RankTwo.Statement

noncomputable section
namespace RankTwoForms.Statement
open NumberField IsDedekindDomain
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def tensorFactor (f : Fin n → Eigenform F) (m : Fin n → ℕ) (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) : ℂ :=
  ∏ j : ∀ i, Fin (m i + 1), (1 - (∏ i, (f i).α v ^ (j i : ℕ) * (f i).β v ^ (m i - j i)) * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹

def Tensors (f : Fin n → Eigenform F) : Prop := ∀ m, ∃ (L : ℂ → ℂ) (poles : Multiset ℝ), DifferentiableOn ℂ L {s | 0 < s.re} ∧
  (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v : HeightOneSpectrum (𝓞 F) // ∀ i, ¬v.asIdeal ∣ (f i).level} => tensorFactor f m v.1 s)
    (L s / (poles.map fun τ : ℝ => s - (1 + τ * Complex.I)).prod)) ∧
      ∀ s : ℂ, 0 < s.re → L s = 0 → s.re = 1 / 2

def TensorClaim : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (f : Fin n → Eigenform F), Tensors f

end RankTwoForms.Statement
