import Gln.GaussianModel.SteinbergForms.Crossing.Gauge.Main
import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.Defs

noncomputable section
namespace SteinbergForms.Filling.Fibre
open GaussianFoundations Maass RankTwoForms Lifting Filter Topology Asymptotics
open SteinbergRankThree (Bop)

section
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K) (Z : Y.Pt → Bool) (q : ℕ) [NeZero q] (D E : Divisor n) (b : Y.Pt → Bop K)

structure ImageMeasurementData where
  S : Set Site
  countable : S.Countable
  acts : Y.Acts D E b
  on (y) : (b y).On S
  G : Gauge Y Z S
  F : Far G.parts q
  long : F.IsLong

namespace ImageMeasurementData
variable {Y Z q D E b} (m : Y.ImageMeasurementData Z q D E b)

abbrev arrow : Y.Arrow m.S := ⟨D, E, b, m.acts.mem, m.acts.off, m.on⟩
abbrev piece := m.G.image m.arrow
def number : ℝ := m.piece.number m.F / Y.unit
def defect (W : ℕ) : ℝ := m.piece.defect W / Y.unit

end ImageMeasurementData

open Classical in
def number : ℝ := if h : Nonempty (Y.ImageMeasurementData Z q D E b) then h.some.number else 0

open Classical in
def defect (W : ℕ) : ℝ := if h : Nonempty (Y.ImageMeasurementData Z q D E b) then h.some.defect W else 0

end

theorem ImageMeasurementData.exists_near (n q : ℕ) [NeZero n] [NeZero q] : ∃ C : ℕ, ∀ [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {Y : Fibre n K} {Z D E b}
    (m : Y.ImageMeasurementData Z q D E b), (∀ W, m.defect W = Y.defect Z q D E b W) ∧ |m.number - Y.number Z q D E b| ≤ C * m.defect C := by
  refine (Gauge.exists_near n (Scheme.Cut.bound n q)).imp fun C near _ K _ _ _ Y Z D E b m => ?_
  have h : Nonempty _ := ⟨m⟩
  simp only [Fibre.number, Fibre.defect, h, ↓reduceDIte]
  generalize h.some = k
  have le := Set.subset_inter m.G.le k.G.le
  obtain ⟨a, c⟩ := near (G := m.G.narrow le Set.inter_subset_left) (G' := k.G.narrow le Set.inter_subset_right)
    ⟨D, E, b, m.acts.mem, m.acts.off, fun y => On.inter (m.on y) (k.on y)⟩ (m.countable.mono Set.inter_subset_left) m.long k.long
  refine ⟨fun W => congrArg (· / _) (a W), ?_⟩
  rw [number, number, defect, ← sub_div, abs_div, abs_of_pos Y.unit_pos, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right c Y.unit_pos.le

variable [SteinbergRankThree.Datum] {n q : ℕ} [NeZero n] [NeZero q]

theorem ImageMeasurementData.defect_eq {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {Y : Fibre n K} {Z D E b} (m : Y.ImageMeasurementData Z q D E b) (W) : m.defect W = Y.defect Z q D E b W :=
  ((exists_near n q).choose_spec m).1 W

variable {Λ : Type} {l : Filter Λ} {K : Λ → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] [∀ j, HasRationals (K j)] {Y : ∀ j, Fibre n (K j)} {Z : ∀ j, (Y j).Pt → Bool}
  {D E : Λ → Divisor n} {b : ∀ j, (Y j).Pt → Bop (K j)} (m : ∀ j, (Y j).ImageMeasurementData (Z j) q (D j) (E j) (b j))

omit [NeZero n] [∀ j, HasRationals (K j)] in
theorem isLittleO_unit {f : Λ → ℝ} : f =o[l] (fun j => (Y j).unit) ↔ Tendsto (fun j => f j / (Y j).unit) l (𝓝 0) :=
  isLittleO_iff_tendsto fun j z => ((Y j).unit_pos.ne' z).elim

theorem ImageMeasurementData.regular_iff : Piece.Regular l (fun j => (Y j).unit) (fun j => (m j).piece) ↔ ∀ W, Tendsto (fun j => (Y j).defect (Z j) q (D j) (E j) (b j) W) l (𝓝 0) := by
  simp only [Piece.Regular, isLittleO_unit, ← fun j => (m j).defect_eq, defect]

theorem ImageMeasurementData.tendsto_number (h : ∀ W, Tendsto (fun j => (Y j).defect (Z j) q (D j) (E j) (b j) W) l (𝓝 0)) :
    Tendsto (fun j => (m j).number - (Y j).number (Z j) q (D j) (E j) (b j)) l (𝓝 0) :=
  let ⟨C, k⟩ := exists_near n q; squeeze_zero_norm (fun j => (k (m j)).2) (by simpa [defect_eq] using (h C).const_mul (C : ℝ))

end SteinbergForms.Filling.Fibre
