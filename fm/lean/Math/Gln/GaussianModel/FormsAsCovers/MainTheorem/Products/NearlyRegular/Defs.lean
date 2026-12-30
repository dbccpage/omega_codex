import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GradedSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.SheafBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Defs

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory QuaternionForms Grand.Limit RamanujanBound Finset
open Summit.Model (dim blockRank)
open Summit.Model.Over (mul IsPlain IsRegular Kernels)
open Transport (Same IsAmple Test Bounded fixed mapRank)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' Y'' : X.Over} {H : (convex P).Convex}

def fault {k : ℕ} (z : Fin k → Subring.center (Y.all.Alg H)) (e : Deg H) (M : Y.Mod H) (a : Deg H) : ℝ := letI b (T : Finset (Fin k)) := a + #T • e
  ∑ T, dim M (b T) - 2 * blockRank M b b fun U T => (Koszul.coef z U T).1

def IsNear (M : Y.Mod H) (h : Deg H) (Γ : Set (Deg H)) (δ : ℝ) : Prop :=
  ∀ (𝔸 : Axes (Y.all.deg H) d) [Same (Y.all.axes H) 𝔸], 𝔸.h = h → ∀ a ∈ Γ, fault 𝔸.cen h M a ≤ δ

def ray (h c : Deg H) (N : ℕ) : Set (Deg H) := {a | ∃ n : ℤ, |n| ≤ N ∧ c + n • h = a}

variable (X) in
structure Window (N : ℕ) (K : ℝ) (k h c : Deg H) : Prop where
  big : X.IsBig H
  ample : IsAmple (X.self.all.rich H) k
  one_le : 1 ≤ K
  step : IsConvex (K • h - k).1
  first : IsConvex (c - N • h).1
  centre : IsConvex (K • k - c).1

variable (X) in
structure IsTest (t : Test H) (k : Deg H) (A B κ : ℝ) : Prop where
  nonneg : 0 ≤ A ∧ 0 ≤ B
  bounded ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄ ⦃m : ℝ⦄ : Transport.IsFine ∅ k E → (∀ x ∈ Set.Ioc (0 : ℝ) 1, Transport.gauge k x E ≤ m * x ^ κ) →
    |Transport.value t E| ≤ A * Transport.size k E + B * m

structure IsSheaf (M : Y.Mod H) : Prop where
  plain : IsPlain M
  regular : IsRegular M
  thick : ∀ ε > 0, ∃ θ > (0 : ℝ), Kernels M ((convex P).polar H) (θ • (convex P).polar H) ε

structure IsSlim (M : Y.Mod H) (k : Deg H) (κ ω : ℝ) : Prop extends IsSheaf M where
  mem : κ ∈ Set.Ioc 0 1
  kernels : ∀ x ∈ Set.Ioc (0 : ℝ) 1, Kernels M k (x • k) (ω * x ^ κ)
  size : dim M k ≤ ω

def shift (s : Deg H) : (Deg H → ℝ) →ₗ[ℝ] Deg H → ℝ := .funLeft ℝ ℝ (· + s)

@[simp] theorem shift_apply (s : Deg H) (p a) : shift s p a = p (a + s) := rfl

structure IsPair {M : Y.Mod H} (A Z : GradedSubmodules M) (h : Deg H) (Γ : Set (Deg H)) (δ : ℝ) : Prop where
  le : A ≤ Z
  left : IsNear (GradedSubmodules.mod A) h Γ δ
  right : IsNear (GradedSubmodules.mod Z) h Γ δ

structure Matches {M M' : Y.Mod H} {s : Deg H} (f : M ⟶ M'.twist s) (A Z : GradedSubmodules M) (A' Z' : GradedSubmodules M') (Γ : Set (Deg H)) (δ : ℝ) : Prop where
  left (a) : (A.1 a).map (f.app a).hom ≤ A'.1 (a + s)
  right (a) : (Z.1 a).map (f.app a).hom ≤ Z'.1 (a + s)
  ker : ∀ a ∈ Γ, (Rk (Z.1 a ⊓ (A'.1 (a + s)).comap (f.app a).hom) (A.1 a)).toReal ≤ δ
  coker : ∀ a ∈ Γ, (Rk (Z'.1 (a + s)) (A'.1 (a + s) ⊔ (Z.1 a).map (f.app a).hom)).toReal ≤ δ

structure Copy (w : ℝ) (M : Y.Mod H) (M' : Y'.Mod H) where
  lim (a b) : (M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj b) →+ M'.obj a →ₗ[Y'.Cᵐᵒᵖ] M'.obj b
  comp {a b c : Deg H} : IsConvex a.1 → IsConvex b.1 → ∀ u v, lim a c (v ∘ₗ u) = lim b c v ∘ₗ lim a b u
  rank {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} (u : ∀ j i, M.obj (a i) ⟶ M.obj (b j)) :
    (∀ i, IsConvex (a i).1) → (∀ j, IsConvex (b j).1) →
    mapRank (V := (M'.obj <| a ·)) (W := (M'.obj <| b ·)) (fun j i => ModuleCat.ofHom (lim _ _ (u j i).hom)) = w * mapRank u
  hom {s} : Shifted M s → Shifted M' s
  app {s} (u : Shifted M s) {a : Deg H} : IsConvex a.1 → IsConvex (a + s).1 → (hom u).app a (a + s) = lim _ _ (u.app a (a + s))

namespace Copy

variable {w : ℝ} {M : Y.Mod H} {M' : Y'.Mod H} (f : Copy w M M')

def Keeps (n₀ : ℕ) : Prop := ∀ ⦃a b : Deg H⦄ ⦃φ : X.E n₀⦄, IsConvex a.1 → IsConvex b.1 → (∀ p, X.val n₀ p φ ≤ (b - a).1 p) →
  f.lim a b (mul M a b (fixed _ ((X.chart n₀).x φ))).hom = (mul M' a b (fixed _ ((X.chart n₀).x φ))).hom ∘ₗ f.lim a a .id

def space (a : Deg H) (V : Submodule Y.Cᵐᵒᵖ (M.obj a)) : Submodule Y'.Cᵐᵒᵖ (M'.obj a) := ⨆ (u) (_ : LinearMap.range u ≤ V), (f.lim a a u).range

def Tracks (Z : GradedSubmodules M) (Z' : GradedSubmodules M') (Γ : Set (Deg H)) (δ : ℝ) : Prop :=
  ∀ a ∈ Γ, (Rk (Z'.1 a) (f.space a (Z.1 a))).toReal ≤ δ ∧ (Rk (f.space a (Z.1 a)) (Z'.1 a)).toReal ≤ δ

end Copy

end FormsAsCovers.Summit.Products.Rough
