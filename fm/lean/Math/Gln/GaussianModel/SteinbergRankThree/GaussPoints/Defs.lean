import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Classes
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Defs
import Gln.GaussianModel.MaassForms.RichFields.Point

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {k : SubField F}

class KeepsPackings {κ : Lin} [Sited κ] (c : Maass.PPoint k κ) : Prop where
  out (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : F.Sub (ι ⊕ Unit), IsPacking Φ ∧ k Φ ∧ IsPacking (c Φ)

theorem exists_packing_red (L : Lin) [Tensor L] [ValuedField L] (ι : Type) [Finite ι] [Nonempty ι] :
    ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ IsPacking (red Φ) := by
  obtain ⟨Φ, p, c⟩ := (const_isRich (K := L)).packings ι
  obtain ⟨Ψ, e⟩ := Data.const.exists_incl c
  let r := ((red (K := L)).toPPoint Data.const).toPartialFieldEmb fun _ _ X Y x y => by
    change _ ≤ rk (red X ⊔ red Y); rw [← red_sup_const x y, red.rk_eq]
  have : IsPacking (r.toSitedFieldEmbedding Ψ) := (SubField.isPacking_of_emb Data.const.incl (e ▸ p)).hom r.toSitedFieldEmbedding.toHom
  exact ⟨Φ, p, by rwa [PartialFieldEmb.toFEmb_apply, e] at this⟩

variable (k) in
structure Fibre where
  κ : Lin
  [tensor : Tensor κ]
  [complete : Complete κ]
  [rich : IsRich κ]
  c : PPoint k κ
  [packings : KeepsPackings c]

attribute [instance] Fibre.tensor Fibre.complete Fibre.rich

namespace Fibre
variable (B : Fibre k)

structure Pt where
  κ : Lin
  [tensor : Tensor κ]
  [complete : Complete κ]
  [rich : IsRich κ]
  j : SitedFieldEmbedding B.κ κ
  x : Galois.Point F κ
  const {ι : Type} [Finite ι] {X : F.Sub ι} : k X → x X = j (B.c X)

attribute [instance] Pt.tensor Pt.complete Pt.rich

structure Rat where
  x : Galois.Point F B.κ
  const {ι : Type} [Finite ι] {X : F.Sub ι} : k X → x X = B.c X

structure Arc extends B.Pt where
  [valued : ValuedField κ]
  trivial {ι : Type} [Finite ι] (X Y : B.κ.Sub ι) : red (j (X ⊔ Y)) = red (j X) ⊔ red (j Y)

attribute [instance] Arc.valued

variable {B}

def Rat.toPt (y : B.Rat) : B.Pt := { κ := B.κ, j := .id _, x := y.x, const := y.const }

instance (z : B.Pt) : KeepsPackings (z.x.toPPoint k) :=
  ⟨fun ι _ _ => (B.packings.out ι).imp fun _ ⟨p, m, q⟩ => ⟨p, m, show IsPacking (z.x _) from z.const m ▸ q.hom z.j.toHom⟩⟩

abbrev Pt.fibre (z : B.Pt) : Fibre k := { κ := z.κ, c := z.x.toPPoint k }

abbrev Pt.rat (z : B.Pt) : z.fibre.Rat := ⟨z.x, fun _ => rfl⟩

abbrev Pt.down (z : B.Pt) (w : z.fibre.Pt) : B.Pt :=
  { κ := w.κ, j := w.j.comp z.j, x := w.x, const {_ _ X} m := by rw [w.const m]; change w.j (z.x X) = _; rw [z.const m]; rfl }

abbrev Arc.down {z : B.Pt} (w : z.fibre.Arc) : B.Arc :=
  @Arc.mk _ _ _ B (z.down w.toPt) w.valued fun X Y => by
    change red (w.j (z.j (X ⊔ Y))) = _; rw [z.j.map_sup]; exact w.trivial ..

def Pt.LeOn (s : Set (F.Sub Unit)) (z z' : B.Pt) : Prop :=
  ∀ (ι : Type) [Finite ι] (C : ι → F.Sub Unit) (g : ι → Equiv.Perm Site) (X), (∀ i, C i ∈ s) →
    exc (pi fun i => perm (g i) (z.x (C i))) (z.j X) ≤ exc (pi fun i => perm (g i) (z'.x (C i))) (z'.j X)

def Arc.ord (w : B.Arc) (r : ℝ) (A : F.Sub Unit) (Y : B.κ.Sub Unit) : ℝ≥0∞ :=
  ⨆ θ > (0 : ℝ), ENNReal.ofReal (θ * (r - excMod θ (w.j Y) (w.x A)))

end Fibre

variable (F) in
abbrev Letters := Sys F →₀ ℝ≥0

inductive Fibre.Order (B : Fibre k) : Letters F → (B.Arc → ℝ≥0∞) → Prop
  | zero : Order B 0 0
  | sub {N A Y r} : k N → Y ≤ B.c N → r ≤ exc N A → Order B (.single (sys N A) (exc N A).toNNReal) (·.ord r (N ⊓ A) Y)
  | add {a b g h} : Order B a g → Order B b h → Order B (a + b) (g + h)
  | smul {a h} (t : ℝ≥0) : Order B a h → Order B (t • a) (t • h)
  | inf {a g h} : Order B a g → Order B a h → Order B a (g ⊓ h)
  | mono {a b h} : Order B a h → a ≤ b → Order B b h
  | split {a X Y t h} : X.Over k ⊤ → Y.Over k ⊤ → Order B (a + .single (X * Y) t) h → Order B (a + .single X t + .single Y t) h

theorem Fibre.Order.ord {B : Fibre k} {N A Y r} (n : k N) (l : A ≤ N) (y : Y ≤ B.c N) (h : r ≤ exc N A) :
    B.Order (.single (sys N A) (exc N A).toNNReal) (·.ord r A Y) := by simpa only [inf_of_le_right l] using sub n y h

variable (F) in
inductive Cell
  | piece (N A C : F.Sub Unit) (r : ℝ)
  | add (Γ Δ : Cell)
  | inf (Γ Δ : Cell)
  | smul (t : ℝ≥0) (Γ : Cell)

namespace Cell

def letters : Cell F → Letters F
  | piece N A _ _ => .single (sys N A) (exc N A).toNNReal
  | add Γ Δ | inf Γ Δ => Γ.letters + Δ.letters
  | smul t Γ => t • Γ.letters

def params : Cell F → Set (F.Sub Unit)
  | piece _ _ C _ => {C}
  | add Γ Δ | inf Γ Δ => Γ.params ∪ Δ.params
  | smul _ Γ => Γ.params

def Valid (V : Polarised F) : Cell F → Prop
  | piece N A C r => V.const N ∧ A ≤ N ∧ C ≤ N ∧ r ≤ exc N A ∧ V.Finite (sys N A)
  | add Γ Δ | inf Γ Δ => Γ.Valid V ∧ Δ.Valid V
  | smul _ Γ => Γ.Valid V

def order {B : Fibre k} (y : B.Rat) : Cell F → B.Arc → ℝ≥0∞
  | piece _ A C r => (·.ord r A (y.x C))
  | add Γ Δ => Γ.order y + Δ.order y
  | inf Γ Δ => Γ.order y ⊓ Δ.order y
  | smul t Γ => t • Γ.order y

end Cell

variable [Complete F] (V : Hodge.Variety F)

def Letters.Finite (a : Letters F) : Prop := ∀ X ∈ a.support, V.Finite X

def Letters.cls : Letters F →ₗ[ℝ≥0] V.Cl := Finsupp.linearCombination ℝ≥0 V.cls

end SteinbergRankThree.Gauss
