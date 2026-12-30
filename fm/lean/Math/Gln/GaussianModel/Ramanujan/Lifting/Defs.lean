import Gln.GaussianModel.Ramanujan.Lifting.FlatModel
import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.Defs
import Gln.GaussianModel.Ramanujan.Cycles.Tor.Defs
import Gln.GaussianModel.Ramanujan.Sheaf.Class
import Mathlib.RingTheory.LaurentSeries

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Variety
open scoped PowerSeries LaurentSeries

variable {k : Type} [Field k] {P : Variety k} {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ]

def weighted {M : Type} [AddCommGroup M] [Module ℝ M] (S : Set P.Point) (w : P.Mod → ℝ) (m : P.Point → M) : P.Mod → M :=
  Classical.epsilon fun l => Variety.IsAdditive S l ∧ ∀ y ∈ S, ∀ V : P.Mod, V.Over y → l V = w V • m y

def sorted (π : P.Covering Γ) (w : P.Mod → ℝ) (z x : P.Point) : (P.cut z.ideal).Mod → Γ →₀ ℝ :=
  letI i := P.cutMap z.ideal
  weighted (i.pt ⁻¹' .Ici x) (fun W => w (i.push W)) fun y => .single (π.move z (i.pt y) * (π.move x (i.pt y))⁻¹) 1

def cross (π : P.Covering Γ) (w : P.Mod → ℝ) (z x : P.Point) (V : P.Mod) : Γ →₀ ℝ := Variety.altSum (sorted π w z x) ((P.cutMap z.ideal).tor V)

def overlap (A : 𝒞) : (Γ →₀ ℝ) →ₗ[ℝ] 𝒞 → ℝ := Finsupp.linearCombination ℝ fun γ A' => 𝒞.mass (A' ⊓ γ • A)

def meet (p : ℕ) [Fact p.Prime] [CharP k p] (π : P.Covering Γ) (z x : P.Point) (V : P.Mod) (A : 𝒞) : 𝒞 → ℝ :=
  overlap A (cross π (·.rootEuler p 0) z x V)

def IsSmall (φ : (𝒞 → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ ν b, (∀ A A', Disjoint A A' → ν (A ⊔ A') = ν A + ν A') → (∀ A, |ν A| ≤ b) → |φ ν| ≤ b

variable (𝒞) in
structure IsStandard [P.Projective] (π : P.Covering Γ) (std : P.Mod → ℝ) : Prop where
  additive : Variety.IsAdditive π.Z std
  out : ∃ (K : Type) (_ : Field K) (D : LenCat K) (E : P.Sheaf D) (c : E.Colouring π 𝒞), ∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → c.cls x V ⊤ = std V

structure IsLift (B : P.Params) (a : B.τ → k⟦X⟧) (h : P.G) (c : ℕ) (size : P.G → ℝ) {D : LenCat k⸨X⸩} (E : P.Sheaf D) : Prop where
  scalar (b b' : P.G) (x : k) : E.act b b' (algebraMap k P.A x) = algebraMap k⟦X⟧ k⸨X⸩ (.C x) • E.act b b' 1
  eqn (b b' : P.G) (v : B.τ) : E.act b b' (B.eqn v) = algebraMap k⟦X⟧ k⸨X⸩ (a v) • E.act b b' (B.lead (B.block v))
  saturated : P.SaturatedOn .univ E.el
  isRegular : E.IsRegular
  regular : E.el.Regular h (c • h)
  deep : E.el.Deep (P.dim - Fintype.card B.τ) h (-(c • h))
  len_le (g : P.G) : len (E.obj g) ≤ size g

end RamanujanBound.Lift
