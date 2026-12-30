import Gln.GaussianModel.RankTwo.Points.RandomPoints.TypicalPrimes
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.PrimePowers
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.VaryingPlaces

noncomputable section
namespace RankTwoForms.Points.Legs
open GaussianFoundations Maass Planes Filter Topology MeasureTheory Set
open Maass.Reduction.ValuationRanks.Valuations (Numbers ord)
open scoped ENNReal NNReal

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {I : Type} {𝒰 : Ultrafilter I} {P Q : I → Type*}
  [∀ i, MeasurableSpace (P i)] [∀ i, MeasurableSpace (Q i)] {μ : ∀ i, Measure (P i)} {D : PrimeDivisors L RayPrime} {q : Far W → Prop} {ℓ : ℝ}

abbrev farOf (𝒰 : Ultrafilter I) (x : I → PrimePlace L) (h : Tendsto (fun i => ((x i).1 : ℕ)) 𝒰 atTop)
    (V : ValuedLimit 𝒰 (fun _ => L) fun i => testAt (power W (x i).1 1) (x i).2) : Far W := ⟨I, 𝒰, fun i => (x i).1, fun i => (x i).2, h, V⟩

theorem tendsto_typical_of_preimage {ν : ∀ i, Measure (Q i)} {e : ∀ i, P i → Q i} {C : ℝ≥0∞} (c : C ≠ ∞)
    (l : ∀ᶠ i in 𝒰, ∀ S, μ i (e i ⁻¹' S) ≤ C * ν i S) : Tendsto (fun ω i => e i (ω i)) (typical 𝒰 μ) (typical 𝒰 ν) := fun _ h ε p => by
  obtain ⟨B, b, h⟩ := h (ε / C) (ENNReal.div_pos p.ne' c)
  refine ⟨fun i => e i ⁻¹' B i, ?_, fun _ => h _⟩
  filter_upwards [b, l] with i b l
  grw [l, b, ENNReal.mul_div_le]

variable (D 𝒰 μ) in
def InWindow (e : ∀ i, P i → PrimePlace L) : Prop :=
  ∃ (ℓ : ℝ) (t : I → ℝ) (C : ℝ≥0∞), C ≠ ∞ ∧ Tendsto t 𝒰 atTop ∧ ∀ᶠ i in 𝒰, ∀ S, μ i (e i ⁻¹' S) ≤ C * window D ℓ (t i) S

variable {e : ∀ i, P i → PrimePlace L} {t : I → ℝ}

theorem inWindow_window (h : Tendsto t 𝒰 atTop) : InWindow 𝒰 (fun i => window D ℓ (t i)) D fun _ => id := ⟨ℓ, t, 1, by simp, h, by simp⟩

theorem legs_preimage_le {ν : Measure LogLeg} [SFinite ν] [ν.IsAddRightInvariant] (μ : Measure (PrimePlace L)) [SFinite μ] {T : Set LogLeg} (t : MeasurableSet T) (S) :
    (ν.prod μ).restrict {y | y.1 - y.2.1.leg.log ∈ T} (Prod.snd ⁻¹' S) ≤ ν T * μ S := by
  have m := measurableSet_toMeasurable μ S
  have k : MeasurableSet {y : LogLeg × PrimePlace L | y.1 - y.2.1.leg.log ∈ T} :=
    t.preimage (measurable_fst.sub ((Measurable.of_discrete (f := fun p : RayPrime => p.leg.log)).comp measurable_snd.fst))
  refine (measure_mono (preimage_mono (subset_toMeasurable μ S))).trans_eq ?_
  rw [Measure.restrict_apply' k, Measure.prod_apply_symm ((measurable_snd m).inter k), ← measure_toMeasurable S, ← lintegral_indicator_const m]
  refine lintegral_congr fun x => ?_
  by_cases s : x ∈ toMeasurable μ S
  · rw [indicator_of_mem s, ← measure_preimage_add_right ν (-x.1.leg.log) T]
    congr 1; ext y; simp only [mem_preimage, mem_inter_iff, s, true_and, ← sub_eq_add_neg]; rfl
  simp [preimage, s]

theorem exists_bad (h : ∀ᶠ F in typicalFar W, q F) (same : ∀ p, D.div p = W.primes.div p) {δ : ℝ≥0∞} (e : 0 < δ) :
    ∃ bad, (∀ᶠ t in atTop, window D 1 t bad ≤ δ) ∧ ∀ F : Far W, (∀ᶠ i in F.𝒰, (F.p i, F.v i) ∉ bad) → q F := by
  obtain rfl : D = W.primes := by cases D; congr; exact funext same
  refine (h (δ / .ofReal (classDeg * Real.log 4 * Real.exp 1)) (by simp [e.ne'])).imp fun B => .imp_left fun b => ?_
  filter_upwards [b, eventually_ge_atTop firstWindow] with t b p
  have := classDeg_pos
  grw [primeLaw_eq p, Measure.smul_apply, smul_eq_mul, Motives.PrimeWeights.window_univ, sum_primesIn_le,
    ENNReal.inv_mul_le_iff (by positivity) (by finiteness), ENNReal.mul_div_le] at b
  exact b

namespace InWindow
variable (h : InWindow 𝒰 μ D e)
include h

theorem comp {ν : ∀ i, Measure (Q i)} {g : ∀ i, Q i → P i} {M : ℝ≥0∞} (l : ∀ᶠ i in 𝒰, ∀ S, ν i (g i ⁻¹' S) ≤ M * μ i S) (m : M ≠ ∞ := by finiteness) :
    InWindow 𝒰 ν D fun i => e i ∘ g i := by
  obtain ⟨ℓ, t, C, c, T, h⟩ := h
  refine ⟨ℓ, t, M * C, by finiteness, T, ?_⟩
  filter_upwards [h, l] with i h l S
  grw [preimage_comp, l, h, mul_assoc]

variable (same : ∀ p, D.div p = W.primes.div p)
include same

theorem forall_far (k : ∀ᶠ F in typicalFar W, q F) : ∀ᶠ ω in typical 𝒰 μ, (∀ᶠ i in 𝒰, 0 < ord (power W (e i (ω i)).1 1) (e i (ω i)).2) ∧
    ∃ h, ∀ V, q (farOf 𝒰 (fun i => e i (ω i)) h V) := by
  obtain rfl : D = W.primes := by cases D; congr; exact funext same
  obtain ⟨ℓ, t, C, c, T, h⟩ := h
  suffices ∀ᶠ x in typical 𝒰 fun i => window W.primes ℓ (t i), (∀ᶠ i in 𝒰, 0 < ord (power W (x i).1 1) (x i).2) ∧
    ∃ h, ∀ V, q (farOf 𝒰 x h V) from ((tendsto_typical_of_preimage c h).eventually this :)
  filter_upwards [typical_window k T ℓ,
    typical_of_ae (p := fun i (x : PrimePlace L) => x.1 ∈ primesIn ℓ (t i)) (μ := fun i => window W.primes ℓ (t i))
      (.of_forall fun i => by simp +contextual [ae_iff, window_apply, -mem_primesIn]),
    typical_of_ae (p := fun _ (x : PrimePlace L) => 0 < ord (W.primes.div x.1) x.2) (μ := fun i => window W.primes ℓ (t i))
      (.of_forall fun i => by rw [window_eq_primePlaces]; exact ae_primePlaces_ord_pos _)] with x k mem pos
  exact ⟨pos.mono fun _ => (ord_power_pos W _ one_pos).2, (tendsto_natCast_atTop_iff (R := ℝ)).1
    (tendsto_atTop_mono' _ (mem.mono fun _ m => (mem_primesIn.1 m).1.trans (Real.log_le_self (by positivity))) T), k _⟩

variable [HasCopies L]

theorem exists_far (k : ∀ᶠ F in typicalFar W, q F) : ∀ᶠ ω in typical 𝒰 μ, ∃ h V, q (farOf 𝒰 (fun i => e i (ω i)) h V) :=
  (h.forall_far same k).mono fun ω ⟨pos, h, k⟩ =>
    have : Unbounded (𝒰 : Filter I) := ⟨_, h⟩
    ⟨h, by simpa only [mul_one] using (ValuedLimits.of_places 𝒰 _ (fun i => Numbers.power W (e i (ω i)).1 one_pos) _
      (θ := fun _ => 1) (pos.mono fun _ p => ⟨p, one_pos⟩)).choose, k _⟩

theorem exists_mem (k : ∀ᶠ F in typicalFar W, q F) {S : ∀ i, Set (P i)} {c : ℝ≥0∞} (p : 0 < c) (l : ∀ᶠ i in 𝒰, c < μ i (S i)) [∀ i, Nonempty (P i)] :
    ∃ ω : ∀ i, P i, (∀ᶠ i in 𝒰, ω i ∈ S i) ∧ ∃ h V, q (farOf 𝒰 (fun i => e i (ω i)) h V) := by
  obtain ⟨B, b, h⟩ := h.exists_far same k c p
  obtain ⟨ω, m⟩ := (skolem (P := fun i z => z ∈ S i ∧ z ∉ B i)).1 (b.mp (l.mono fun i l b => not_subset.1 fun s => (b.trans_lt l).not_ge (measure_mono s)))
  exact ⟨ω, m.mono fun _ => And.left, h ω (m.mono fun _ => And.right)⟩

end InWindow
end RankTwoForms.Points.Legs
