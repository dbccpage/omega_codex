import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Defs

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology GenericFibreTheory.Rational
open Grand.Limit (Divisors)
open Language.Thick (coh)

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex}

variable (Y H) in
def injective : Set (Y.all.Alg H) := {x | ∃ (g : Deg H) (s : Y.Ring), s ∈ Y.all.sec g ∧ IsUnit s ∧ Y.all.of g s = x}

abbrev thinAt (h : Deg H) (θ : ℝ) (E : Y.Cx H) : ℝ := thin (injective Y H) h (θ • h) E

abbrev along (h Z : Deg H) (E : Y.Cx H) : ℝ := loss h Z (Y.all.of Z 1) E

def IsThick (E : Y.Cx H) : Prop := Tendsto (thinAt ((convex P).polar H) · E) (𝓝[>] 0) (𝓝 0)

structure IsOver (D : Set (P → ℝ)) (Δ : Set (Deg H)) (N : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)) : Prop where
  field : ∃ (M : Y.Mod H) (u : M.map (toQuot _) ⟶ N.map (isFinite _).ι), ∀ a ∈ Δ, Epi (u.app a) ∧ Model.Over.IsOver M a
  kills : ∀ Z ∈ D, ∀ a ∈ Δ, ∀ b ∈ Δ, a.1 + Z = b.1 → rank (N.act a b (Y.all.of (b - a) 1)) = 0

variable (Y) in
def AreSmall (D : Set (P → ℝ)) (h : Deg H) : Prop := ∀ Z ∈ D, 0 ≤ Z ∧ ∃ g : Deg H, g.1 = Z ∧ Dom (Y.all.rich H) h g

structure IsFine (D : Set (P → ℝ)) (h : Deg H) (E : Y.Cx H) : Prop where
  regular : Regular (Y.all.rich H) h E
  thick : IsThick E
  lies : IsOver D {g | Dom (Y.all.rich H) h g} (coh 0 E)

def Splits (D : Set (P → ℝ)) (h : Deg H) (K C : ℝ) (E : Y.Cx H) : Prop := ∃ (n : ℕ) (Y' : Fin n → X.Over) (F : ∀ i, (Y' i).Cx H) (c : Fin n → ℝ),
  (∀ i, IsFine D (K • h) (F i)) ∧ (∀ g, E.obj.chi g = ∑ i, c i * (F i).obj.chi g) ∧ ∑ i, |c i| * size h (F i) ≤ C * size h E ∧
    (∀ θ ∈ Set.Ioc 0 1, ∑ i, |c i| * thinAt h (θ / 2) (F i) ≤ C * (thinAt h θ E + θ * size h E)) ∧
    ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ Z : Deg H, 0 ≤ Z.1 → Dom (Y.all.rich H) (θ • h) Z → ∑ i, |c i| * along h Z (F i) ≤ C * (along h Z E + θ * size h E)

structure Rounds (h : Deg H) (K C : ℝ) (σ : Stability (Y.Cx H)) : Prop extends IsFrame (Y.all.rich H) h C σ where
  cone {D N A B E} : AreSmall Y D (C⁻¹ • h) → IsFine D h N → IsPart σ N A → IsPart σ N B → IsExt A B E → IsThick E → Splits D h K C E
  part {D N A} {Z : Deg H} : AreSmall Y (insert Z.1 D) (C⁻¹ • h) → IsFine D h N → IsPart σ N A → Shear.sec (Y.all.cen Z 1) Z A = 0 → IsThick A →
    Splits (insert Z.1 D) h K C A
  kills {D} {N : Y.Cx H} {Z : Deg H} : AreSmall Y D (C⁻¹ • h) → IsFine D h N → Z.1 ∈ D → Shear.sec (Y.all.cen Z 1) Z N = 0

end FormsAsCovers.Summit.Transport
