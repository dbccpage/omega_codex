import Gln.GaussianModel.Foundations.Places.Length
import Gln.GaussianModel.Foundations.Places.Values
import Gln.GaussianModel.Foundations.Slopes.Main
import Gln.GaussianModel.Foundations.MovingDivisors.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Constants.BaseConstants
import Gln.GaussianModel.MaassForms.RichFields.Basic

noncomputable section
namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Places MeasureTheory Filter Topology

variable {Ω : Lin} [World Ω] {ι κ : Type} [Finite ι] [Finite κ]

def degree (A : Ω.Sub Unit) : ℝ := ht A / (1 - rk A)

def cost {L : Lin} [Ranked L] (A : L.Sub Unit) (Λ : ℝ) (K : L.Sub Unit) : ℝ := 1 - rk K + Λ * exc K A

def hull (A : Ω.Sub Unit) (Λ : ℝ) : ℝ := ⨅ K : {K : Ω.Sub Unit // Neutral K}, cost A Λ K

structure HasMultiplicity (ε : ℝ) (A : Ω.Sub Unit) (m : ℝ) : Prop where
  le_hull : (1 - ε) * m * (1 - rk A) ≤ hull A m
  hull_le : hull A (2 * m) ≤ (1 + ε) * m * (1 - rk A)

structure IsComplete (w ε : ℝ) (N A : Ω.Sub Unit) : Prop where
  neutral : Neutral N
  ne_bot : N ≠ ⊥
  bdl : Bdl A
  ne_top : A ≠ ⊤
  rk_le {X : Ω.Sub Unit} : Neutral X → X ≤ N → rk X / rk N ≤ exc X A / (1 - rk A) + ε
  h0_le : h0 A ⊤ (-w) ≤ ε * w * (1 - rk A)

section
variable {k₀ R : Lin} [Tensor k₀] [Complete k₀] [Tensor R]

structure IsRealisation (c : SitedFieldEmbedding k₀ R) (ρ : SitedFieldEmbedding R Ω) : Prop where
  bdl {ι : Type} [Finite ι] (A : R.Sub ι) : Bdl (ρ A)
  neutral {ι : Type} [Finite ι] (X : k₀.Sub ι) : Neutral (ρ (c X))
  old {ι : Type} [Finite ι] (A : R.Sub ι) : Nullstellensatz.Constants.old (ρ.comp c).range (ρ A)
  minimiser (A : R.Sub Unit) {Λ : ℝ} : 0 ≤ Λ → ∃ K, cost A Λ (c K) = hull (ρ A) Λ

variable (R) in
structure Frobenius where
  pow : ℤ → SitedFieldEmbedding R R
  pow_zero {ι : Type} [Finite ι] (A : R.Sub ι) : pow 0 A = A
  pow_add {ι : Type} [Finite ι] (m n) (A : R.Sub ι) : pow (m + n) A = pow m (pow n A)
  q : ℝ
  one_lt : 1 < q
end

variable [Sheaves Ω] [Places Ω]

def van (J : Ω.Place → ℝ) (K A : Ω.Sub ι) : ℝ := lenMod J (sheaf K ⊔ sheaf A) - lenMod J (sheaf A)

structure IsIdeal (J : Ω.Place → ℝ) : Prop where
  integrable : Integrable J
  nonneg : 0 ≤ᵐ[volume] J

structure IsKernel (w ε : ℝ) (N A : Ω.Sub Unit) (J : Ω.Place → ℝ) (K : Ω.Sub Unit) : Prop where
  neutral : Neutral K
  le : K ≤ N
  le_rk : 1 - (∫ v, J v) / w - ε ≤ rk K / rk N
  van_le : van J K A ≤ ε * w * (1 - rk A)

def Steady (A : ℕ → Ω.Sub Unit) : Prop := ∀ ε > 0, ∃ μ > 0, ∃ J : ℕ → Ω.Place → ℝ, (∀ x, IsIdeal (J x) ∧ ∫ v, J x v = μ) ∧
  (Pairwise fun x y => ∀ᵐ v, J x v = 0 ∨ J y v = 0) ∧
    ∀ n, ∀ᶠ x in atTop, ∃ b, Neutral b ∧ rk b = rk (A n) ∧ (∀ S, On S (A n) → On S b) ∧ van (J x) b (A n) ≤ ε * μ

variable {k₀ R : Lin} [Tensor k₀] [Complete k₀] [Tensor R]

structure IsTame (c : SitedFieldEmbedding k₀ R) (φ : Frobenius R) (ρ : SitedFieldEmbedding R Ω) : Prop where
  realisation (n : ℤ) : IsRealisation c (ρ.comp (φ.pow n))
  ht_le {ι : Type} [Finite ι] (A : R.Sub ι) : ∃ C, ∀ n : ℤ, ht (ρ (φ.pow n A)) ≤ C * φ.q ^ n
  steady (A : R.Sub Unit) : Steady fun n => ρ (φ.pow n A)

def IsRational (ρ : SitedFieldEmbedding R Ω) (J : Ω.Place → ℝ) : Prop :=
  ∃ I : ℕ → Ω.Sheaf Unit, (∀ n, images ((⊤ : Class R).image ρ.toHom) (I n)) ∧ TendsTo I J

class Counting : Prop where
  base {Ω k₀ R : Lin} [World Ω] [Sheaves Ω] [Places Ω] [Tensor k₀] [Complete k₀] [IsRich k₀] [Tensor R] {c : SitedFieldEmbedding k₀ R} {φ : Frobenius R}
    {ρ : SitedFieldEmbedding R Ω} (Y : Finset (R.Sub Unit)) {M ε : ℝ} : IsTame c φ ρ → ⊤ ∉ Y → 0 < M → 0 < ε →
      ∃ᶠ i : ℕ in atTop, ∃ X ≠ ⊤, degree (ρ X) ≤ ε * φ.q ^ i ∧ ∃ u > 0, ∀ (α : Type) [Fintype α] (B : α → R.Sub Unit),
        (∀ a, ∃ g, ∃ A ∈ Y, B a = perm g A) → (∀ a, Indep X (B a)) → (Pairwise fun a b => Indep (B a) (B b)) →
        Fintype.card α ≤ M * φ.q ^ i → φ.q ^ i ≤ M * ∑ a, degree (ρ (B a)) →
          HasMultiplicity ε (ρ (X ⊔ Finset.univ.sup B)) (u * ∑ a, degree (ρ (B a)))
  scale {Ω Ω' k₀ R : Lin} [World Ω] [Sheaves Ω] [Places Ω] [World Ω'] [Sheaves Ω'] [Places Ω'] [Tensor k₀] [Complete k₀] [IsRich k₀] [Tensor R]
    {c : SitedFieldEmbedding k₀ R} {φ : Frobenius R} {ρ : SitedFieldEmbedding R Ω} {ρ' : SitedFieldEmbedding R Ω'} : IsTame c φ ρ → IsTame c φ ρ' →
      ∃ l > 0, ∀ (ι : Type) [Finite ι] (A : R.Sub ι), ht (ρ' A) = l * ht (ρ A)

class LargeSystems : Prop where
  out {Ω k₀ R : Lin} [World Ω] [Sheaves Ω] [Places Ω] [Tensor k₀] [Complete k₀] [IsRich k₀] [Tensor R] {c : SitedFieldEmbedding k₀ R} {φ : Frobenius R}
    {ρ : SitedFieldEmbedding R Ω} {α : Type} [Finite α] {J : α → Ω.Place → ℝ} {w ε : ℝ} : IsTame c φ ρ → (∃ A : R.Sub Unit, ¬Neutral (ρ A)) →
    (∀ a, IsRational ρ (J a)) → 0 < w → 0 < ε →
      ∃ (i : ℕ) (N : k₀.Sub Unit) (A : R.Sub Unit), IsComplete (φ.q ^ i * w) ε (ρ (c N)) (ρ A) ∧
        ∀ a, ∃ K, IsKernel (φ.q ^ i * w) ε (ρ (c N)) (ρ A) (fun v => φ.q ^ i * J a v) (ρ (c K))

end Maass.Descent
