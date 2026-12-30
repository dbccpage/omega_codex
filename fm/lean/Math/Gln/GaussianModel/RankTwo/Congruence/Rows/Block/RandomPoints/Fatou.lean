import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.LineIntegrals
import Gln.GaussianModel.RankTwo.Points.RandomPoints.RegularDirections

noncomputable section
namespace RankTwoForms.Congruence.Rows.Passage
open GaussianFoundations Maass Lattices Planes Points Filter Topology MeasureTheory
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {ε : ℝ}

theorem fatou {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {e : ℕ → X → ℝ} {c : ℝ} (z : 0 ≤ ε) (i : ∀ n, Integrable (e n) μ)
    (o : ∀ n x, 0 ≤ e n x) (h : ∀ᶠ n in atTop, ∫ x, e n x ∂μ ≤ c) : ε * μ.real (⋃ k, {x | ∀ n ≥ k, ε ≤ e n x}) ≤ c := by
  refine le_of_tendsto (((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (μ := μ)
    (s := fun k => {x | ∀ n ≥ k, ε ≤ e n x}) fun _ _ l _ m n k => m n (l.trans k))).const_mul ε) (h.mono fun n l => ?_)
  exact (mul_le_mul_of_nonneg_left (measureReal_mono (s₁ := {x | ∀ k ≥ n, ε ≤ e k x}) fun _ m => m n le_rfl) z).trans
    ((mul_meas_ge_le_integral_of_nonneg (.of_forall (o n)) (i n) ε).trans l)

variable (W) in
structure Slight (e : RayPrime → L.Place → G → ℝ) : Prop where
  measurable (p) : Measurable fun z : L.Place × G => e p z.1 z.2
  bdd (p) : Bdd fun z : L.Place × G => e p z.1 z.2
  nonneg (p v g) : 0 ≤ e p v g
  small : ∀ ε > 0, ∃ c, (∀ᶠ P in atTop, dyadicLaw P c ≤ ε) ∧
    ∀ᶠ p in cofinite, ∀ᶠ R in atTop, ∫ z, e p z.1 z.2 ∂(places W p).prod (marked R) ≤ c p

namespace Slight
variable {e e' : RayPrime → L.Place → G → ℝ}

theorem integrable (h : Slight W e) (p R) : Integrable (fun z => e p z.1 z.2) ((places W p).prod (marked R)) :=
  (h.bdd p).integrable (h.measurable p).aestronglyMeasurable

theorem zero : Slight W 0 := ⟨fun _ => measurable_const, fun _ => .const 0, by simp, fun _ e => ⟨fun _ => 0, by simp [e.le]⟩⟩

theorem add (h : Slight W e) (k : Slight W e') : Slight W (e + e') := by
  refine ⟨fun p => (h.measurable p).add (k.measurable p), fun p => (h.bdd p).add (k.bdd p), fun _ _ _ => add_nonneg (h.nonneg ..) (k.nonneg ..), fun ε o => ?_⟩
  obtain ⟨⟨c, a, b⟩, d, a', b'⟩ := And.intro (h.small _ (half_pos o)) (k.small _ (half_pos o))
  refine ⟨fun p => c p + d p, by filter_upwards [a, a'] with P a a'; rw [Weight.map_add]; linarith, ?_⟩
  filter_upwards [b, b'] with p b b'
  filter_upwards [b, b'] with R b b' using (integral_add (h.integrable ..) (k.integrable ..)).trans_le (add_le_add b b')

theorem typical (h : Slight W e) (o : 0 < ε) :
    ∀ᶠ F in typicalFar W, ∀ᶠ i in F.𝒰, ∃ 𝒰 : Ultrafilter ℝ, (𝒰 : Filter ℝ) ≤ atTop ∧ mean 𝒰 (e (F.p i) (F.v i)) ≤ ε := by
  let B p := ⋃ k : ℕ, {v | ∀ n ≥ k, ε ≤ ∫ g, e p v g ∂marked n}
  have m p : MeasurableSet (B p) := .iUnion fun k => measurableSet_setOfPred.2 <| .forall fun n => .imp measurable_const <|
    measurableSet_setOfPred.1 (measurableSet_le measurable_const (h.measurable p).stronglyMeasurable.integral_prod_right'.measurable)
  filter_upwards [typicalFar_tendsto (W := W) (f := fun _ p => (B p).indicator fun _ => ε)
    ⟨fun _ => Set.indicator_nonneg fun _ _ => o.le, ⟨|ε|, fun _ => norm_indicator_le_norm_self (fun _ => ε) _⟩, fun p => measurable_const.indicator (m p)⟩ fun δ d => by
      obtain ⟨c, a, b⟩ := h.small δ d
      filter_upwards [a, eventually_dyadic b] with P a b
      rw [dyadicMean_eq]
      refine (dyadicLaw_le_add (g := c) le_rfl fun p k => ?_).trans (by simpa)
      rw [integral_indicator_const _ (m p), smul_eq_mul, mul_comm, add_zero]
      exact fatou o.le (fun n => (h.integrable p n).integral_prod_left) (fun _ _ => integral_nonneg (h.nonneg _ _)) (tendsto_natCast_atTop_atTop.eventually
        ((b p k).mono fun R l => (integral_prod _ (h.integrable p R)).ge.trans l))] with F t
  filter_upwards [t.eventually_lt_const o] with i l
  have : F.v i ∉ B (F.p i) := fun k => by simp [k] at l
  obtain ⟨𝒰, u⟩ := exists_ultrafilter_iff.2 <| frequently_iff_neBot.1 <| (tendsto_natCast_atTop_atTop (R := ℝ)).frequently
    (p := fun R => ∫ g, e (F.p i) (F.v i) g ∂marked R < ε) (by simpa [B, frequently_atTop] using this)
  rw [le_inf_iff, le_principal_iff] at u
  exact ⟨𝒰, u.1, le_of_tendsto (tendsto_mean u.1 _ ((h.measurable _).comp measurable_prodMk_left) ((h.bdd _).comp (F.v i, ·))) (Eventually.mono u.2 fun _ => le_of_lt)⟩

end Slight
end RankTwoForms.Congruence.Rows.Passage
