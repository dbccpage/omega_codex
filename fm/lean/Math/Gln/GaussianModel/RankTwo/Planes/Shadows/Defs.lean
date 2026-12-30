import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main
import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.RankTwo.Planes.BoundedLines.ReductionFamily

noncomputable section
namespace RankTwoForms.Planes.Shadow
open GaussianFoundations Lin.Sub
open scoped BigOperators
variable {L : Lin} [World L] {T : Type} [Fintype T] {J : Set Site}

def marked {K : Lin} (κ : Type) [Finite κ] (X : T → K.Sub Unit) : K.Sub (T × κ) := pi fun t => (X t).pow κ

def Vary {α : Type*} [Preorder α] (h : ℝ) (f g : α → ℝ) : Prop :=
  ∃ u v : α → ℝ, Antitone u ∧ Antitone v ∧ ∀ x, u x ∈ Set.Icc 0 h ∧ v x ∈ Set.Icc 0 h ∧ f x + u x = g x + v x

variable (T J) in
abbrev Marks (V : L.Div) := {X : T → (Red V).Sub Unit // ∀ t, RedOn V Jᶜ (X t)}

variable (L T J) in
structure Code where
  κ : Type
  [finite : Finite κ]
  unit : ℝ
  sub : L.Sub (T × κ)
  low (V : L.Div) : (Red V).Sub (T × κ)
  unit_pos : 0 < unit
  on : On J sub
  bdl : Bdl sub
  rk_cell (t) : rk (sub.map (.pull (t, ·))) ≤ unit / Fintype.card T
  low_le (V) : low V ≤ red V sub

namespace Code
variable (c c' : Code L T J) (V : L.Div)

instance : Finite c.κ := c.finite

def sols (X : T → L.Sub Unit) : ℝ := rk (c.sub ⊓ marked c.κ X) / c.unit

def test (X : T → (Red V).Sub Unit) : ℝ := exc (c.low V) (marked c.κ X) / c.unit

def loss : ℝ := (rk c.sub - rk (c.low V)) / c.unit

def Close (h : ℝ) : Prop := Vary h (fun X : Marks T J V => c.test V X) (c'.test V ·)

def Liouville (e : L.Div → ℝ) (C : ℝ) : Prop := ∀ {I : Type} (S : Finset I) (V : I → L.Div), (∀ j ∈ S, PosDiv (V j)) →
  (S : Set I).Pairwise (fun j k => V j ⊓ V k = 0) →
    ∑ j ∈ S, ddeg (V j) * e (V j) ≤ C * (ht c.sub / c.unit + ∑ j ∈ S, ddeg (V j) * c.loss (V j))

end Code

variable (J) in
structure Reader (S : Set Site) (Y : T → L.Sub Unit) (A : ℝ) where
  val : Code L T J → L.Sub Unit
  cell : Code L T J → T → L.Sub Unit
  count : Code L T J → ℝ
  (defect fine : Code L T J → L.Div → ℝ)
  C : ℝ
  sites : Set Site
  countable : sites.Countable
  on (c) : On sites (val c)
  rk_val (c) : rk (val c) = 1 / 2
  bdl (c) : Bdl (val c)
  ht_le (c) : ht (val c) ≤ A * (ht c.sub / c.unit)
  abs_count (c) : |count c| ≤ C
  fine_nonneg (c) {V} : PosDiv V → 0 ≤ fine c V
  fine_le (c) {V} : PosDiv V → fine c V ≤ defect c V
  defect_le (c) {V} : PosDiv V → defect c V ≤ C
  liouville_fine (c : Code L T J) : c.Liouville (fine c) A
  liouville (c : Code L T J) : c.Liouville (defect c) C
  count_close {c c' V h} : PosDiv V → Code.Close c c' V h → |count c + defect c V - (count c' + defect c' V)| ≤ C * h
  dist_close {c c' V h} : PosDiv V → Code.Close c c' V h → distAt V (val c) (val c') ^ 2 ≤ A * h + fine c V + fine c' V
  dist_cell (c c') : 𝔼 t, dist (cell c t) (cell c' t) ≤ 2 * dist (val c) (val c')
  rk_cell (c : Code L T J) : 𝔼 t, rk (cell c t) ≤ c.sols Y
  exists_slack (c : Code L T J) {I : Type} {Λ : I → Lin} [∀ j, Ranked (Λ j)] {F : Finset I} {Δ : I → ℝ} {φ : ∀ j, Spec L (Λ j)} :
    Liouville F Δ φ → ∃ e : I → ℝ, (∀ j, 0 ≤ e j) ∧ ∑ j ∈ F, Δ j * e j ≤ A * (ht c.sub / c.unit) ∧
      ∀ j ∈ F, ∀ E : T → L.Sub Unit, (∀ t, On S (E t)) → E ≤ Y →
        rk (φ j c.sub ⊓ φ j (marked c.κ E)) / c.unit ≤ 𝔼 t, rk (φ j (cell c t) ⊓ φ j (E t)) + e j

class CodeReaderExists : Prop where
  out : ∃ A ≥ 1, ∀ {L : Lin} [World L] {T : Type} [Fintype T] [Nonempty T] {J S : Set Site} (Y : T → L.Sub Unit), J.Countable → S.Countable →
    Disjoint S J → (∀ t, On S (Y t) ∧ Bdl (Y t) ∧ ht (Y t) = 0) → Nonempty (Reader J S Y A)

end RankTwoForms.Planes.Shadow
