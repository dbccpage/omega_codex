import Gln.GaussianModel.SteinbergRankThree.Line.BalancedPatterns.GaussianModel
import Gln.GaussianModel.SteinbergRankThree.Line.BalancedPatterns.ProgressionReadings
import Gln.GaussianModel.SteinbergRankThree.Line.BalancedPatterns.Defs

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives.Readings.Values Filter Topology Finset MeasureTheory
open Maass.Legs (Pattern)
open Maass.Legs.Patterns hiding Model eventually_factor
open scoped Classical
variable {L L' : Lin} [World L] [World L']

namespace Patterns
variable {d : ℕ}

theorem steady_unitCube : ∀ᵐ u, ∀ᶠ v in 𝓝 u, v ∈ unitCube d ↔ u ∈ unitCube d := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((convex_pi fun _ _ => convex_Ico (0 : ℝ) 1 : Convex ℝ (unitCube d)).addHaar_frontier volume)] with u h
  rcases (Set.ext_iff.1 compl_frontier_eq_union_interior u).1 h with h | h <;> filter_upwards [mem_interior_iff_mem_nhds.1 h] with v k
  exacts [iff_of_true k (interior_subset h), iff_of_false k (interior_subset h)]

variable [NeZero d] {n m j : ℕ} {H : Type} {ρ c η ε δ : ℝ} (M : Model L (Sample n m) (ZMod (2 ^ n)) H j ρ c η ε δ) (r : ρ ∈ Set.Ioo 0 1)

variable (d) in
def Model.pattern : Pattern L (Fin d → ℝ) where
  toFun u := if u ∈ unitCube d then M.Y (reading n m (u 0)) else ⊤
  finite := ((Set.finite_range M.Y).insert ⊤).subset (Set.range_subset_iff.2 fun u => by split <;> simp)
  neutral u := by split; exacts [M.neutral (uniform_digitReading n m _), Class.top _]
  bounded := (Metric.isBounded_Icc 0 1).subset fun _ h => unitCube_subset (by_contra fun k => h (ite_eq_right k))
  steady := by
    filter_upwards [steady_unitCube, ae_irrational (E := Fin d → ℝ) (.proj 0) 1 (by simp)] with u h i
    filter_upwards [h, (continuous_apply 0).continuousAt.eventually (eventually_digitReading_eq_of_irrational n m (u := u 0) i)] with v h k
    simp only [h, k]
  pos := (frequently_ae_mem_iff.2 (volume_unitCube (d := d) ▸ one_ne_zero)).mono fun u h k => by
    have := M.rk_eq (uniform_digitReading n m (u 0))
    simp only [h, ↓reduceIte] at k; simp [k, r.2.ne'] at this

variable (d n m j δ) in
def related : Set (Fin j → Fin d → ℝ) := {u | ¬∃ g, Uniform g ∧ pr (fun x => (fun i => reading n m (u i 0) x) ≠ g x) ≤ δ}

theorem measurableSet_related : MeasurableSet (related d n m j δ) :=
  (by fun_prop : Measurable fun (u : Fin j → Fin d → ℝ) i => reading n m (u i 0))
    (.of_discrete (s := {q : Fin j → Sample n m → ZMod (2 ^ n) | ¬∃ g, Uniform g ∧ pr (fun x => (fun i => q i x) ≠ g x) ≤ δ}))

variable (d n j) in
theorem tendsto_related (p : 0 < δ) : Tendsto (fun m => (Measure.pi fun _ => volume.restrict (unitCube d)).real (related d n m j δ)) atTop (𝓝 0) := by
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop (μ := .pi fun _ : Fin j => volume.restrict (unitCube d)) .empty
    (fun m => measurableSet_related (n := n) (m := m) (δ := δ)) <| by
    rw [← Measure.restrict_pi_pi]
    have (k : Fin j → ℤ) : ∀ᵐ u : Fin j → Fin d → ℝ, k ≠ 0 → Irrational (∑ i, k i * u i 0) := eventually_imp_distrib_left.2 fun z => by
      obtain ⟨i, z⟩ := Function.ne_iff.1 z
      have : (volume : Measure (Fin j → Fin d → ℝ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
      simpa using ae_irrational (∑ i, (k i : ℝ) • .proj 0 ∘ₗ LinearMap.proj (R := ℝ) (φ := fun _ => Fin d → ℝ) i) (Pi.single i 1)
        (by simpa [Pi.single_apply, ite_apply] using z)
    exact ae_restrict_of_ae ((ae_all_iff.2 this).mono fun u h => (eventually_indep n h p).mono fun m h => iff_of_false (not_not.2 h) id)
  rw [measure_empty] at h; exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

theorem Model.balanced (pj : 0 < j) (h : (Measure.pi fun _ => volume.restrict (unitCube d)).real (related d n m j δ) ≤ ε) : Balanced (M.pattern d r) (3 * ε) ρ := by
  refine ⟨fun _ h => ite_eq_right h, fun u h => by simp [pattern, h, M.rk_eq (uniform_digitReading n m _)], fun e X mem => ?_⟩
  let f q := rk (X ⊓ e (M.Y q))
  have le q : f q ≤ 1 := by simpa using rk_mono (le_top (a := X ⊓ e (M.Y q)))
  have p := measureReal_nonneg.trans h
  have := r.1
  have i : Integrable (fun u => f (reading n m (u 0))) (volume.restrict (unitCube d)) :=
    .of_bound ((measurable_of_countable f).comp (by fun_prop)).aestronglyMeasurable 1 (.of_forall fun _ => (abs_of_nonneg (rk_nonneg _)).trans_le (le _))
  have i' (k : Fin j) := integrable_comp_eval (μ := fun _ => volume.restrict (unitCube d)) (i := k) i
  have b := (integrable_const (μ := .pi fun _ => volume.restrict (unitCube d)) (j : ℝ)).indicator (@measurableSet_related d _ n m j δ)
  have main := integral_mono_ae (integrable_finsetSum univ fun k _ => i' k) ((integrable_const (j * (rk X * ρ + 2 * ε))).add b) <| by
    filter_upwards [ae_all_iff.2 fun k => (Measure.tendsto_eval_ae_ae (i := k)).eventually (ae_restrict_mem measurableSet_unitCube)] with u cube
    by_cases r : u ∈ related d n m j δ
    · exact (sum_le_sum fun _ _ => le _).trans (by simp [r]; have := rk_nonneg X; positivity)
    obtain ⟨g, v, near⟩ := not_not.1 r
    have := M.indep e X (M := fun i => M.Y (reading n m (u i 0))) v fun i => by simpa [pattern, cube i] using mem (u i)
    grw [sum_sub_distrib, sum_le_sum fun i _ => (excess_le_dist₂ ..).trans (M.rare (uniform_digitReading n m (u i 0))
      (q' := (g · i)) ((uniform_eval i).comp v) ((prob_mono₈ fun x => mt (congrFun · i)).trans near))] at this
    simp [r] at this ⊢; linarith
  rw [integral_finsetSum _ fun k _ => i' k, integral_add' (integrable_const _) b, integral_indicator_const _ measurableSet_related] at main
  simp [fun k : Fin j => integral_comp_eval (μ := fun _ => volume.restrict (unitCube d)) (i := k) i.1] at main
  rw [setIntegral_congr_fun measurableSet_unitCube (g := fun u => f (reading n m (u 0))) fun u h => by simp [pattern, h, f]]
  exact le_of_mul_le_mul_left (by grw [main, h]; linarith) (Nat.cast_pos.2 pj)

end Patterns

open Patterns in
theorem hasPatterns [Motives.HasReadings L] : HasPatterns L := fun d pd r ρ hρ η pη => by
  have := NeZero.of_pos pd
  obtain ⟨c, pc, h⟩ := exists_model L r.succ_pos hρ (half_pos pη)
  refine ⟨c, pc, fun κ pκ R => ?_⟩
  obtain ⟨ε, p, l⟩ := exists_between (show 0 < min (η / 2 * c) (κ / 3) by positivity)
  obtain ⟨l, l'⟩ := lt_min_iff.1 l
  obtain ⟨j, pj, δ, q, h⟩ := h ε p
  obtain ⟨n, h, factor⟩ := (h.and (eventually_factor r R q)).exists
  obtain ⟨m, few, big⟩ := (((tendsto_related d n j q).eventually_le_const p).and (eventually_ge_atTop ((r + 2) * n))).exists
  have : Power 2 (Sample n m) := ⟨_, card_sample n m⟩
  obtain ⟨M⟩ := h (Sample n m) (ZMod (2 ^ n)) (Fin (2 ^ ((r + 2) * n))) (by simp) (by simp)
  have b := M.balanced hρ pj few
  refine ⟨M.pattern d hρ, ⟨b.1, b.2, fun e Y m => (b.3 e Y m).trans (by linarith)⟩, fun a b => ?_⟩
  obtain ⟨Q, u, h⟩ := factor m big (a 0) (b · 0)
  obtain ⟨Z, z, rank, gain⟩ := M.factor u
  refine ⟨Z, z, rank, fun k hk => ?_⟩
  obtain ⟨ψ, v, near⟩ := h k hk
  have := M.rare (uniform_digitReading n m _) (v.comp u) near
  grw [excess_eq_rank_sub_rank_inf₂, ← show M.Y (reading n m (a 0 + ∑ i, k i * b i 0)) ≤ M.pattern d hρ (a + ∑ i, k i • b i) by simp only [Model.pattern]; split <;> simp]
  rw [dist_comm] at this
  linarith [(excess_eq_rank_sub_rank_inf₂ ..).ge.trans (gain ψ v), (rk_inf_le Z _ _).trans (add_le_add le_rfl this)]

theorem Balanced.exists_image {d δ ρ} {P : Pattern L (Fin d → ℝ)} (b : Balanced P δ ρ) (φ : Emb L L') (n : ∀ X : L.Sub Unit, Neutral X → Neutral (φ X)) :
    ∃ Q : Pattern L' (Fin d → ℝ), Balanced Q δ ρ ∧ ∀ u, Q u = φ (P u) :=
  have top (X : L.Sub Unit) : φ X = ⊤ ↔ X = ⊤ := by rw [← dist_eq_zero, ← dist_eq_zero (x := X), ← φ.dist_eq X]; simp
  ⟨⟨fun u => φ (P u), (P.finite.image (φ ·)).subset (Set.range_comp ..).le, fun _ => n _ (P.neutral _), by simpa only [ne_eq, top] using P.bounded,
    P.steady.mono fun _ h => h.mono fun _ => congrArg _, by simpa only [ne_eq, top] using P.pos⟩,
    ⟨fun u h => (top _).2 (b.1 u h), fun u h => (φ.rk_eq _).trans (b.2 u h),
    fun {_ _ C} e => b.3 (e.comp (φ.toPartialRankEmbedding (C.preimage φ.toHom)) fun _ _ _ => id)⟩, fun _ => rfl⟩

end SteinbergRankThree.Line
