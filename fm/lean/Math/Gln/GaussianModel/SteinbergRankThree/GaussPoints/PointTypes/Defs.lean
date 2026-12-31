import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Defs

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k}

variable (B) in
abbrev Test := F.Sub Unit × B.κ.Sub Unit

def Pt.type (z : B.Pt) (t : B.Test) : ℝ := exc (z.j t.2) (z.x t.1)

def Rat.type (y : B.Rat) (t : B.Test) : ℝ := exc t.2 (y.x t.1)

@[simp] theorem Rat.type_toPt (y : B.Rat) : y.toPt.type = y.type := rfl

abbrev Pt.gap (z : B.Pt) (y : B.Rat) (A : F.Sub Unit) : ℝ := z.type (A, y.x A)

def Arc.centre (w : B.Arc) : B.Pt where
  κ := w.κ.Res
  j := (Galois.Point.comp red w.j.toPoint).toSitedFieldEmbedding fun _ _ X Y => by
    change _ ≤ rk (red (w.j X) ⊔ red (w.j Y)); rw [← w.trivial, red.rk_eq, w.j.rk_eq]
  x := Galois.Point.comp red w.x
  const m := congrArg (fun X => red X) (w.const m)

variable (k) in
structure _root_.SteinbergRankThree.Gauss.Translations (H : Type) [Group H] [TopologicalSpace H] extends Action H F where
  const {ι : Type} [Finite ι] {X : F.Sub ι} (g) : k X → toAction g X = X

variable {H : Type} [Group H] [TopologicalSpace H] (ρ : Translations k H)

abbrev Pt.move (z : B.Pt) (g : H) : B.Pt :=
  { z with x := z.x.comp (ρ.toAction g).toPoint, const m := (congrArg (fun X => z.x X) (ρ.const g m)).trans (z.const m) }

def Rat.move (y : B.Rat) (g : H) : B.Rat :=
  ⟨y.x.comp (ρ.toAction g).toPoint, fun m => (congrArg (fun X => y.x X) (ρ.const g m)).trans (y.const m)⟩

variable (l : Filter B.Rat) (A : F.Sub Unit) (δ : ℝ)

def Steady : Prop := ∀ t, ∀ ε > 0, ∀ᶠ y in l, ∀ z z' : B.Pt, z.gap y A ≤ δ → z.type ≤ z'.type → z'.type t ≤ z.type t + ε

def Single (O : Set H) : Prop := ∀ (s : Finset (F.Sub Unit)), ∀ ε > 0, ∀ᶠ y in l, ∀ z : B.Pt, z.gap y A ≤ δ →
  ∃ u ∈ O, ∀ C ∈ s, z.gap (y.move ρ u) C ≤ ε

def IsGauss (U : Set H) (ζ : B.Pt) : Prop := ∀ z : B.Pt, z.type = ζ.type → ∀ (w : z.fibre.Pt) (w' : B.Pt), w.gap z.rat A ≤ δ →
  (z.down w).type ≤ w'.type → ∃ u ∈ U, w'.type = (ζ.move ρ u).type

end SteinbergRankThree.Gauss.Fibre
