import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Statements

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations Filter Topology
open scoped Pointwise

variable [Datum] {K : Lin} [Tensor K]

structure IsLevelPreservingDegreeLeDouble (h : Gt) : Prop where
  level : ∀ v ∈ Addr.lattice 1, v * h.1.1 ∈ Addr.lattice 1
  degree : 2⁻¹ ≤ modulus h.1

namespace Coords
variable (𝒞 : Coords K) (P : Val K) (good : Val K → CMPoint → Prop)

def drift (a : 𝒞.A) (y : CMPoint) (v : Addr) : ℝ := limUnder atTop fun R => 𝒞.meanGap P R a y y 0 v

def collapsed (y : CMPoint) : Set Addr := {v | v ∈ Addr.finite ∧ ∀ a (g : Gt), g • y = y → 𝒞.drift P a y (v * g.1.1) = 0}

structure IsWeil (y : CMPoint) (e : Addr) (s : ℕ → ℝ) (h : ℕ → Addrˣ) (γ : ℕ → Gt) : Prop extends 𝒞.IsFrobenius P y s h where
  large : Tendsto s atTop atTop
  fixed (n) : γ n • y = y
  real (n) : realMat (γ n).1.1 = realMat (h n).1
  limit : Tendsto (fun n => (γ n).1.1) atTop (𝓝 (1 - e))

structure NoTinyMaps : Prop where
  plain : ∃ δ > 0, ∃ r > 0, ∀ᶠ R in atTop, ∀ P y, good P y → ∀ (a b : Gt) (m : Addr), a • y = y → IsLevelPreservingDegreeLeDouble a → IsLevelPreservingDegreeLeDouble b →
    (∀ u, 𝒞.meanGap P R 𝒞.ruler y (b⁻¹ • y) (re u * m) (re u * b.1.1) ≤ δ) → size (m - a.1.1) < r → realMat m = realMat a.1.1
  tiled : ∃ r > 0, ∀ P y, good P y → ∀ F : Finset Addr, (∀ v ∈ F, v ∈ Addr.finite ∧ Tendsto (fun R => 𝒞.meanGap P R 𝒞.ruler y y 0 v) atTop (𝓝 0)) →
    ∀ s h, 𝒞.IsFrobenius P y s h → Tendsto s atTop atTop → ∀ᶠ n in atTop, ∀ a b : Gt, a • y = y → b • y = y → IsLevelPreservingDegreeLeDouble a →
      Real.exp (s n) ≤ modulus b.1 → (∀ v ∈ Addr.lattice 1, ∃ f ∈ F, v * b.1.1 - f ∈ Addr.lattice 1) →
        size (b.1.1 * h n - a.1.1) < r → realMat (b.1.1 * h n) = realMat a.1.1

def Collapse : Prop := ∀ P y, good P y → ∀ e s h γ, 𝒞.IsWeil P y e s h γ → e ∈ Addr.lattice 1 → e * e = e → ∀ v ∈ 𝒞.collapsed P y, v * (1 - e) = 0

def FewPeriods : Prop := ∃ δ > 0, ∃ m : ℕ, m ≠ 0 ∧ ∀ P y, good P y → ∀ T ≤ Addr.finite,
  (∀ v ∈ T, 𝒞.drift P 𝒞.ruler y v ≤ δ ∧ ∀ i : ℤ, addr (algebraMap E D (beta ^ i).1) * v ∈ T) → ∀ v ∈ T, ∃ w ∈ 𝒞.collapsed P y, m • v - w ∈ Addr.lattice 1

end Coords
end SteinbergRankThree.Separation
