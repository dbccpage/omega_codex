import Gln.Reciprocity.FontaineMazur.Cover.Point
import Gln.Reciprocity.FontaineMazur.Ground.Depth

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ Λ' : DepthSpace}

def frobeniusSum (μ : ℕ → Measure K) (D : Pt K → ℝ) (X : Pt K) : ℝ :=
  ∑' p : ℕ, log p / p * ∫ g, D ((Pt.frob p g)⁻¹ * X) ∂μ p

variable (K) in
structure FrobeniusLaw where
  bad : Finset ℕ
  measure : ℕ → Measure K
  measure_univ : ∀ p, measure p univ = if p.Prime ∧ p ∉ bad then 1 else 0
  equidistributed : ∃ X : ℕ → ℝ, Tendsto X atTop atTop ∧ ∀ D : Pt K → ℝ, Continuous D → HasCompactSupport D →
    Tendsto (fun n => frobeniusSum measure D (.central (X n))) atTop (𝓝 (deg D))

namespace FrobeniusLaw

variable (law : FrobeniusLaw K) {p : ℕ}

abbrev Good (p : ℕ) : Prop := p.Prime ∧ p ∉ law.bad

instance (p : ℕ) : IsFiniteMeasure (law.measure p) := ⟨by rw [law.measure_univ]; split_ifs <;> simp⟩

theorem isProbabilityMeasure (h : law.Good p) : IsProbabilityMeasure (law.measure p) :=
  ⟨(law.measure_univ p).trans (if_pos h)⟩

theorem measure_eq_zero (h : ¬law.Good p) : law.measure p = 0 :=
  Measure.measure_univ_eq_zero.1 ((law.measure_univ p).trans (if_neg h))

def weighted (p : ℕ) : Measure K := (log p).toNNReal • law.measure p

instance (p : ℕ) : IsFiniteMeasure (law.weighted p) := by unfold weighted; infer_instance

theorem integral_weighted (f : K → ℝ) : ∫ g, f g ∂law.weighted p = log p * ∫ g, f g ∂law.measure p := by
  simp [weighted, NNReal.smul_def, log_natCast_nonneg]

end FrobeniusLaw

structure Places (P : PrimeDepths Λ) (law : FrobeniusLaw K) where
  chart : ∀ p, Chart Λ (law.weighted p)
  chart_one : ∀ {p}, law.Good p → chart p 1 = P p

namespace Places

variable {P : PrimeDepths Λ} {law : FrobeniusLaw K} (V : Places P law)

def above (p : ℕ) (A : Set K) : Λ := V.chart p (A.indicator 1)

def map (φ : DepthHom Λ Λ') : Places (P.map φ) law :=
  ⟨fun p => (V.chart p).map φ, fun h => congrArg φ (V.chart_one h)⟩

@[simp] theorem map_chart (φ : DepthHom Λ Λ') (p : ℕ) (f : K → ℝ) : (V.map φ).chart p f = φ (V.chart p f) := rfl

@[simp] theorem map_above (φ : DepthHom Λ Λ') (p : ℕ) (A : Set K) : (V.map φ).above p A = φ (V.above p A) := rfl

theorem size_above (p : ℕ) {A : Set K} (hA : MeasurableSet A) :
    size (V.above p A) = log p * (law.measure p).real A := by
  rw [above, (V.chart p).size_eq (f := A.indicator 1) ((integrable_const 1).indicator hA), law.integral_weighted]
  simp [hA]

end Places

end FontaineMazurTheory.Cover
