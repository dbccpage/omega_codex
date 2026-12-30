import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SubquotientRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.SiuInequality
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.EvenSites
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.KoszulHomologyLength

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Inner
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology QuaternionForms Hodge
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d}

section
variable {Y : X.Over} {H : (convex P).Convex} {F V : Type} [Ring F] [AddCommGroup V] [Module Fᵐᵒᵖ V] {φ : Y.all.Alg H →+* Module.End Fᵐᵒᵖ V}

def Keeps (ρ : Y.Ring →+* Module.End Fᵐᵒᵖ V) (A : Sub (Y.all.deg H) φ) : Prop :=
  ∀ ⦃D D' : Deg H⦄ ⦃s⦄, IsConvex D.1 → IsConvex D'.1 → Y.IsBroad (D'.1 - D.1) s → A.row D ≤ (A.row D').comap (ρ s)

abbrev kind (Z : Set (Form (Y.all.deg H))) : Ranks.Kind (Y.all.deg H) := ⟨injective Y H, Z, ∅⟩

end

variable (X) in
structure Cover where
  {Y : X.Over}
  {H : (convex P).Convex}
  {F : Type}
  [field : GaussianFoundations.Laurent.OpField F]
  [algebra : Algebra ℚ F]
  {V : Type}
  [group : AddCommGroup V]
  [module : Module Fᵐᵒᵖ V]
  {φ : Y.all.Alg H →+* Module.End Fᵐᵒᵖ V}
  (Γ Rel : Sub (Y.all.deg H) φ)
  (p q e : Deg H)
  ρ : Y.Ring →+* Module.End Fᵐᵒᵖ V
  eq (x) : φ x = ρ (Y.all.value x)
  keeps : Keeps ρ Γ
  keeps' : Keeps ρ Rel
  finite : Γ.IsFinite
  le : Rel ≤ Γ
  ample : IsAmple (Y.all.rich H) p
  nonneg : 0 ≤ q.1
  e_nef : e ∈ (Y.all.rich H).nef
  e_le : q - e ∈ (Y.all.rich H).nef
  q_le : p - q ∈ (Y.all.rich H).nef

attribute [instance] Cover.field Cover.algebra Cover.group Cover.module

def growth (d K : ℕ) : ℝ := cost d (K + 4) * (Frame.slope d + d)

namespace Cover
variable (C : Cover X)

abbrev A := C.Y.all.rich C.H

abbrev Cx := (C.Y.all.axes C.H).Mod C.Fᵐᵒᵖ

abbrev stage (Z : Set (Form (C.Y.all.deg C.H))) {h : Deg C.H} (am : IsAmple C.A h) : Ranks.Stage d := ⟨⟨C.A, ⟨C.Fᵐᵒᵖ⟩⟩, Frame.moves C.Y C.H, h, am, kind Z⟩

structure InNefDegreeRange (w k : ℝ) (D : Deg C.H) : Prop where
  low : D - w • C.q ∈ C.A.nef
  high : k • C.p - D ∈ C.A.nef

def image (D : Deg C.H) (x : ℝ) : ℝ := (Rk (C.Γ.row D) (C.Rel.row (D + x • C.e))).toReal

structure Fits (K : ℕ) (η : ℝ) : Prop where
  le ⦃D⦄ : C.InNefDegreeRange 0 (K + 4) D → C.image D 0 ≤ cost d (K + 4) + η
  step ⦃D D'⦄ ⦃ξ : ℝ⦄ : C.InNefDegreeRange 0 (K + 4) D → C.InNefDegreeRange 0 (K + 4) D' → 0 < ξ → ξ ≤ 1 → Dom C.A (ξ • C.p) (D' - D) → |C.image D' 0 - C.image D 0| ≤ growth d K * ξ + η
  later ⦃A D D'⦄ : A ≤ C.Γ → C.InNefDegreeRange 0 (K + 4) D → C.InNefDegreeRange 0 (K + 4) D' → IsAmple C.A (D' - D) → letI f D := (Rk (A.row D) (C.Rel.row D)).toReal
    f D ≤ (d + 1) * f D' + η ∧ ∀ ⦃ξ : ℝ⦄, 0 < ξ → ξ ≤ 1 → Dom C.A (ξ • C.p) (D' - D) → f D ≤ f D' + growth d K * ξ + η
  flaw ⦃D⦄ : C.InNefDegreeRange 0 K D → Ranks.koszulHomologyLength₃ C.ample.axes (C.Γ.sp C.Rel) D ≤ η

def IsFlat (K : ℕ) (x y δ : ℝ) : Prop := ∀ ⦃D⦄, C.InNefDegreeRange 0 K D → ∀ u ∈ Set.Icc x y, ∀ v ∈ Set.Icc x y, C.image D u ≤ C.image D v + δ

end Cover

variable (𝒰 : Ultrafilter ι) (C : ι → Cover X)

def Slight (u : ι → P → ℝ) : Prop := ∀ θ > (0 : ℝ), ∀ᶠ i in 𝒰, X.Effective (θ • (C i).q.1 - (u i)⁺)

structure IsCover (K : ℕ) (η : ℝ) : Prop where
  pos : 0 < η
  fits : ∀ᶠ i in 𝒰, (C i).Fits K η
  edge : Slight 𝒰 C fun i => -(C i).e.1
  steady : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ i in 𝒰, ∀ D, (C i).InNefDegreeRange 0 (K + 3) D → Rk ((C i).Γ.row (D + θ • (C i).q)) ((C i).Γ.row D) ≤ .ofReal η

structure Within (B : ∀ i, Deg (C i).H) (x y : ℝ) (D : ∀ i, Deg (C i).H) : Prop where
  convex : ∀ᶠ i in 𝒰, IsConvex (D i).1
  low : Slight 𝒰 C fun i => (B i).1 + x • (C i).e.1 - (D i).1
  high : Slight 𝒰 C fun i => (D i).1 - ((B i).1 + y • (C i).e.1)

structure IsNearby (x : ℝ) (h : ∀ i, Deg (C i).H) : Prop where
  fixed : ∃ k : ℝ, ∀ᶠ i in 𝒰, Dom (C i).A (k • (C i).p) (h i)
  within : ∃ B, (∀ᶠ i in 𝒰, (C i).InNefDegreeRange 1 2 (B i)) ∧ Within 𝒰 C B (-x) x h

variable (Z : ∀ i, Set (Form ((C i).Y.all.deg (C i).H)))

abbrev Member (i : ι) (E : (C i).Cx) : Prop := (kind (Z i)).Has (C i).p E

structure IsTest (h : ∀ i, Deg (C i).H) (t : ∀ i, (C i).Cx → ℝ) : Prop where
  add : ∀ᶠ i in 𝒰, (kind (Z i)).IsAdditive (C i).p (t i)
  norm : HasNorm 𝒰 h (Member C Z) t 1

structure IsTestCompatible (K : ℕ) (Δ : ℝ) (t : ∀ i, (C i).Cx → ℝ) : Prop extends IsTest 𝒰 C Z (fun i => (C i).p) t where
  nonneg : 0 ≤ Δ
  kills : ∀ᶠ i in 𝒰, ∀ y ∈ Z i, Dom (C i).A ((K : ℝ)⁻¹ • (C i).p) y.g ∧ ∀ D, (C i).Γ.row D ≤ ((C i).Rel.row (D + y.g)).comap ((C i).φ y.x)
  grows : ∀ k > (0 : ℝ), ∃ m > (0 : ℝ), ∀ᶠ i in 𝒰, ∀ ⦃D⦄, (C i).InNefDegreeRange 0 k D → letI f D := (Rk ((C i).Γ.row D) ⊥).toReal
    f D ≤ m ∧ ∀ θ ∈ Set.Icc 0 k, ∀ ⦃g⦄, (C i).InNefDegreeRange 0 θ g → f (D + g) ≤ f D + m * θ
  ignores : ∀ θ > (0 : ℝ), ∃ W, IsConvex W ∧ 0 ≤ W ∧ HasNorm 𝒰 (fun i => (C i).p) (KilledByDivisor (Member C Z) W) t Δ ∧
    ∃ k : ℝ, ∀ᶠ i in 𝒰, IsConvex (k • (C i).p.1 - W) ∧ X.Effective (θ • (C i).q.1 - |W - (C i).e.1|)

end FormsAsCovers.Summit.Robustness.Inner
