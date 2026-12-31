import Gln.Reciprocity.FontaineMazur.Cover.Sheet.OneSheet
import Gln.Reciprocity.FontaineMazur.Cover.Marks
import Gln.Reciprocity.FontaineMazur.Cover.Defect.Defs

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {E W T : Bundle Λ}

def SpansMod {ι : Type*} (δ : Λ) (s : Finset ι) (U : ι → E.Sub) (η : ℝ) : Prop :=
  ∀ Y : E.Lat, -δ +ᵥ E.o ≤ Y → (∀ i ∈ s, (U i).red δ ≤ Y) → relVal E.o Y ≤ η

structure NearlyRational (X : Scales ℕ) [X.IsFar] (P : PrimeDepths Λ) (ε : ℝ) (Y : (X.farBundle W).Sub)
    (fibre : ℝ → W.Sub) : Prop where
  finDeg : ∀ u, (fibre u).FinDeg
  val_sub : ∀ u, |val (fibre u) - val Y| ≤ ε
  lengthMod_le : ∃ θ > 0, ∀ u c, BaseCurve.IsDivisor c → (∀ v, c v ≤ θ) → (∀ v, c v ≠ 0 → |v - u| ≤ θ) →
    lengthMod (X.farDepth P.line (base c)) (X.old (fibre u)) Y ≤ ε * Weil.deg c

structure Window where
  start : ℝ
  width : ℝ
  order : ℝ
  width_pos : 0 < width
  order_pos : 0 < order

namespace Window

variable (w : Window) (q : ℕ)

@[simps] def move (u : ℝ) : Window := { w with start := w.start + u }

def cap : ℝ → ℝ := w.order • Weil.block w.start (w.start + w.width)

def point (m : ℕ) : ℝ := w.start + m * (w.width / q)

def block (m : ℕ) : ℝ → ℝ := Weil.block (w.point q m) (w.point q (m + 1))

def notch (m : ℕ) (s : ℝ) : ℝ → ℝ := w.cap - (w.order - s) • w.block q m

structure Holds (D : Pt K → ℝ) : Prop extends IsBump D where
  le : ∀ x, D x ≤ w.order
  mem : ∀ x, D x ≠ 0 → x.u ∈ Ioo w.start (w.start + w.width)

def marked (S : (Pt OneSheet → ℝ) → E.Sub) (t : Tensor E W T) (sheets : Finset K) (M : ℝ → K → W.Sub)
    (D : Pt K → ℝ) : T.Sub :=
  t.left (S (base w.cap)) ⊔ (Finset.range q ×ˢ sheets).sup fun i =>
    t.left (S (base (w.notch q i.1 (D ⟨w.point q i.1, i.2⟩)))) ⊓ t.right (M (w.point q i.1) i.2)

end Window

structure IsTower (V : Places P law) (d : ℕ → ℝ) (S : ℕ → (Pt OneSheet → ℝ) → E.Sub)
    (Z : ℕ → (Pt K → ℝ) → E.Sub) : Prop where
  isWeakCurve : ∀ n, IsWeakCurve P.line (d n) (S n)
  one_le : ∀ n, 1 ≤ d n
  tendsto : Tendsto d atTop atTop
  map_sup : ∀ {D D'}, IsBump D → IsBump D' → ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ u in atTop,
    d n * dist (Z n (left (.central u) (D ⊔ D'))) (Z n (left (.central u) D) ⊓ Z n (left (.central u) D')) ≤ ε
  val_eq : ∀ {D}, IsBump D → ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ u in atTop,
    |d n * (1 - val (Z n (left (.central u) D))) - deg D| ≤ ε
  map_base : ∀ {c}, IsBump (base c : Pt K → ℝ) → ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ u in atTop,
    d n * dist (Z n (left (.central u) (base c))) (S n (base (translate u c))) ≤ ε
  fermat : ∀ {p : ℕ} {j : ℤ} {δ : ℝ} {g : K} {L D D'}, law.Good p → j ≠ 0 → 0 < δ → IsBump L → IsBump D → IsBump D' →
    Dominates (Pt.frob p g ^ j) δ D D' → ∀ ε > 0, ∃ ρ > 0, ∀ A, MeasurableSet A → A ⊆ Metric.ball g ρ →
    ∀ᶠ n in atTop, ∀ᶠ u in atTop, d n * lengthMod ((δ * exp u) • V.above p A)
      (Z n (left (.central u) (L + D))) (Z n (left (.central u) (L + D'))) ≤ ε * size ((δ * exp u) • V.above p A)
  height : ∀ {χ}, IsBump χ → ∀ ε > 0, ∃ C > 0, ∀ t > (0 : ℝ), ∀ e ≥ C * t, ∀ᶠ n in atTop,
    ∀ Q, Weil.IsTest Q → 0 ≤ Q → Weil.deg Q = d n - e → ∀ᶠ u in atTop, ∃ U ≤ S n (base Q),
      d n * dist U (Z n (left (.central u) (t • χ)) ⊓ S n (base Q)) ≤ ε * t ∧ U.DegGE (-(C * e * t * exp u / d n))

end FontaineMazurTheory.Cover.Sheet
