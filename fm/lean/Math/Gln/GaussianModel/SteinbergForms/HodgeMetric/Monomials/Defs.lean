import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.Defs
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.FractionValuations
import Gln.GaussianModel.SteinbergForms.HodgeMetric.TateLimit.Limit

namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms ValuedField Filter Topology Filling Frac
open SteinbergRankThree (Bop)
open Filling.Divisor (poles deg)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]

noncomputable section

namespace Frac

def meanGaussValuationCount (t : ℝ) (x : Frac Y 𝒰) : ℝ := count (fun _ => Y.gauss) (fun _ => t) x

def Above (p : ℝ) (x : Frac Y 𝒰) : Prop := ∀ t < p, meanGaussValuationCount t x ≤ 0

def Tiny (x : Frac Y 𝒰) : Prop := ∀ p, Above p x

structure HasVal (p : ℝ) (x : Frac Y 𝒰) : Prop where
  unit : IsUnit x
  above : Above p x
  above_inv : Above (-p) x⁻¹

abbrev IsGauss (x : Frac Y 𝒰) : Prop := HasVal 0 x

end Frac

def monomial : (Fin 2 → Fin n → ℝ) →ₗ[ℝ] Filling.Divisor n :=
  ∑ k, ∑ i, Finsupp.lsingle (Wall.coord k i) ∘ₗ .proj i ∘ₗ .proj (φ := fun _ => Fin n → ℝ) k

def HasMonomials (Q : Subring (Frac Y 𝒰)) {J : Type} (D : Filling.Divisor n) (m : J → Filling.Divisor n) : Prop :=
  ∃ q, IsUnit q ∧ ∀ j, ∃ t ∈ Q, q * t ∈ S Y 𝒰 D ∧ ∃ z ∈ S Y 𝒰 (D - m j), IsGauss z ∧ Tiny (q * t - z)

def IsNarrow [NeZero n] (Q : Subring (Frac Y 𝒰)) (f : Frac Y 𝒰) : Prop := ∀ δ > 0, ∃ z ∈ Q, meanGaussValuationCount (-δ) (f⁻¹ * z) ≤ δ ∧ 1 - δ ≤ meanGaussValuationCount δ (f⁻¹ * z) ∧
  ∃ c ∈ S Y 𝒰 (poles n (both δ)), 1 - δ ≤ ‖c‖ ∧ z * c ∈ S Y 𝒰 (poles n (both δ))

namespace Mapped
variable [n.AtLeastTwo] {Γ P : Type} [Group Γ] {G : DimGroup} [MulAction G P] {V : Variety K G P} {T : Y.Toric Γ} {v : V.Var} (φ : Mapped T v)

variable (𝒰) in
def rational : Subring (Frac Y 𝒰) := (φ.dominant.hom 𝒰).range

structure IsRationals (Q : Subring (Frac Y 𝒰)) : Prop where
  le : φ.rational 𝒰 ≤ Q
  inv : ∀ x ∈ Q, IsUnit x → x⁻¹ ∈ Q
  smul (g : Laurent.Sym) : ∀ x ∈ Q, g • x ∈ Q
  diag {x : ℕ → Frac Y 𝒰} : (∀ k, x k ∈ Q) → ∀ᶠ κ in slow (𝒰 : Filter ℕ), diag κ x ∈ Q

end Mapped
end
end SteinbergForms.Cover
