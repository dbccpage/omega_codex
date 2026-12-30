import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.Defs

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] [Complete F] (V : Hodge.Variety F)

open Classical in
structure Multiplicity where
  mult {B : Fibre V.const} : Letters F → (B.Arc → ℝ≥0∞) → ℝ
  eq {B : Fibre V.const} : mult = B.mult
  zero {B : Fibre V.const} {a} : a.Finite V → mult (B := B) a 0 = 0
  le_volume {B : Fibre V.const} {a h} : a.Finite V → B.Order a h → mult a h ≤ a.cls V ⬝ a.cls V
  smul {B : Fibre V.const} {a h} (t : ℝ≥0) : a.Finite V → B.Order a h → mult (t • a) (t • h) = t ^ 2 * mult a h
  mults {B : Fibre V.const} : Letters F → Finset (B.Arc → ℝ≥0∞) → ℝ
  single {B : Fibre V.const} {a h} : a.Finite V → B.Order a h → mults a {h} = mult a h
  anti {B : Fibre V.const} {a s t} : a.Finite V → (∀ h ∈ t, B.Order a h) → s ⊆ t → mults a t ≤ mults a s
  super {B : Fibre V.const} {a s t} : a.Finite V → (∀ h ∈ s, B.Order a h) → (∀ h ∈ t, B.Order a h) →
    mults a s + mults a t ≤ mults a (s ∩ t) + mults a (s ∪ t)
  absorb {B : Fibre V.const} {a s f h} : a.Finite V → (∀ h ∈ s, B.Order a h) → B.Order a h → f ∈ s → f ≤ h → mults a s ≤ mults a (insert h s)
  cover {B : Fibre V.const} {a b c d s φ f g h} : a.Finite V → (∀ h ∈ s, B.Order a h) → B.Order b φ → B.Order c f → B.Order c h → B.Order d g →
    b + c + d ≤ a → (∀ w, g w ≠ 0 → h w ≤ f w) → φ + h ∈ s → φ + g ∈ s → mults a s ≤ mults a (insert (φ + f) s)
  specialise {B : Fibre V.const} {a b g h} {Γ : Cell F} {z z' : B.Pt} : a.Finite V → B.Order a h → B.Order b g → Γ.Valid V.toPolarised →
    b + Γ.letters ≤ a → z.LeOn Γ.params z' →
      mult a (fun w => h w.down ⊓ (g w.down + Γ.order z'.rat w)) ≤ mult a fun w => h w.down ⊓ (g w.down + Γ.order z.rat w)
  extend {B : Fibre V.const} {a h} (z : B.Pt) : a.Finite V → B.Order a h → mult a (fun w : z.fibre.Arc => h w.down) = mult a h

variable {V} in
def Multiplicity.Fills (M : Multiplicity V) (Γ : Cell F) (m : ℝ) : Prop :=
  ∀ (B : Fibre V.const) (y : B.Rat) (a : Letters F), a.Finite V → Γ.letters ≤ a → m ≤ M.mult a (Γ.order y)

end SteinbergRankThree.Gauss
