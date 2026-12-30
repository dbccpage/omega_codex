import Gln.GaussianModel.MaassForms.TwoLegs.Patterns.FiniteModel
import Gln.GaussianModel.MaassForms.TwoLegs.Patterns.DigitReading
import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.Defs

noncomputable section
namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives.Readings.Values Filter Topology Finset MeasureTheory
open scoped Classical
variable {L L' : Lin} [World L] [World L']

namespace Patterns

theorem measurableSet_square : MeasurableSet square := .univ_pi fun _ => measurableSet_Ico
theorem volume_square : volume square = 1 := by simp [square, Real.volume_pi_Ico]
theorem bounded_square : Bornology.IsBounded square := .pi fun _ => Metric.isBounded_Ico 0 1
instance : IsProbabilityMeasure (volume.restrict square) := ⟨by simp [volume_square]⟩

theorem ae_eval (i) : ∀ᵐ u : Fin 2 → ℝ, Irrational (u i) := ae_irrational (E := Fin 2 → ℝ) (.proj i) 1 (by simp)

theorem steady_square : ∀ᵐ u, ∀ᶠ v in 𝓝 u, v ∈ square ↔ u ∈ square := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((convex_pi fun _ _ => convex_Ico (0 : ℝ) 1 : Convex ℝ square).addHaar_frontier volume)] with u h
  rcases (Set.ext_iff.1 compl_frontier_eq_union_interior u).1 h with h | h <;> filter_upwards [mem_interior_iff_mem_nhds.1 h] with v k
  exacts [iff_of_true k (interior_subset h), iff_of_false k (interior_subset h)]

variable {n m j : ℕ} {H : Type} {c ε δ : ℝ} (M : Model L (Sample n m) (ZMod (2 ^ n)) H j c ε δ)

def Model.pattern : Pattern L (Fin 2 → ℝ) where
  toFun u := if u ∈ square then M.Y (reading n m (u 0)) else ⊤
  finite := ((Set.finite_range M.Y).insert ⊤).subset (Set.range_subset_iff.2 fun u => by split <;> simp)
  neutral u := by split; exacts [M.neutral _, Class.top _]
  bounded := bounded_square.subset fun _ h => by_contra fun k => h (ite_eq_right k)
  steady := by
    filter_upwards [steady_square, ae_eval 0] with u h i
    filter_upwards [h, (continuous_apply 0).continuousAt.eventually (eventually_digitReading_eq_of_irrational n m i)] with v h k
    simp only [h, k]
  pos := (frequently_ae_mem_iff.2 (volume_square ▸ one_ne_zero)).mono fun u h k => by
    have := M.rk_eq (reading n m (u 0))
    simp only [h, ↓reduceIte] at k; norm_num [k] at this

variable (n m j δ) in
def related : Set (Fin j → Fin 2 → ℝ) := {u | ¬∃ g, Uniform g ∧ pr (fun x => (fun i => reading n m (u i 0) x) ≠ g x) ≤ δ}

theorem measurableSet_related : MeasurableSet (related n m j δ) :=
  (by fun_prop : Measurable fun (u : Fin j → Fin 2 → ℝ) i => reading n m (u i 0))
    (.of_discrete (s := {q : Fin j → Sample n m → ZMod (2 ^ n) | ¬∃ g, Uniform g ∧ pr (fun x => (fun i => q i x) ≠ g x) ≤ δ}))

variable (n j) in
theorem tendsto_related (p : 0 < δ) : Tendsto (fun m => (Measure.pi fun _ => volume.restrict square).real (related n m j δ)) atTop (𝓝 0) := by
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop (μ := .pi fun _ : Fin j => volume.restrict square) .empty
    (fun m => measurableSet_related (n := n) (m := m) (δ := δ)) <| by
    rw [← Measure.restrict_pi_pi]
    have (k : Fin j → ℤ) : ∀ᵐ u : Fin j → Fin 2 → ℝ, k ≠ 0 → Irrational (∑ i, k i * u i 0) := eventually_imp_distrib_left.2 fun z => by
      obtain ⟨i, z⟩ := Function.ne_iff.1 z
      have : (volume : Measure (Fin j → Fin 2 → ℝ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
      simpa using ae_irrational (∑ i, (k i : ℝ) • .proj 0 ∘ₗ LinearMap.proj (R := ℝ) (φ := fun _ => Fin 2 → ℝ) i) (Pi.single i 1)
        (by simpa [Pi.single_apply, ite_apply] using z)
    exact ae_restrict_of_ae ((ae_all_iff.2 this).mono fun u h => (eventually_indep n h p).mono fun m h => iff_of_false (not_not.2 h) id)
  rw [measure_empty] at h; exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

theorem Model.balanced (pj : 0 < j) (h : (Measure.pi fun _ => volume.restrict square).real (related n m j δ) ≤ ε) : M.pattern.Balanced (3 * ε) := by
  refine ⟨fun _ h => ite_eq_right h, fun u h => by simp [pattern, h, M.rk_eq], fun e X => ?_⟩
  let f q := rk (X ⊓ e (M.Y q))
  have le q : f q ≤ 1 := by simpa using rk_mono (le_top (a := X ⊓ e (M.Y q)))
  have p := measureReal_nonneg.trans h
  have i : Integrable (fun u => f (reading n m (u 0))) (volume.restrict square) :=
    .of_bound ((measurable_of_countable f).comp (by fun_prop)).aestronglyMeasurable 1 (.of_forall fun _ => (abs_of_nonneg (rk_nonneg _)).trans_le (le _))
  have i' (k : Fin j) := integrable_comp_eval (μ := fun _ => volume.restrict square) (i := k) i
  have b := (integrable_const (μ := .pi fun _ => volume.restrict square) (j : ℝ)).indicator (@measurableSet_related n m j δ)
  have main := integral_mono (integrable_finsetSum univ fun k _ => i' k) ((integrable_const (j * (rk X / 2 + 2 * ε))).add b) fun u => by
    by_cases r : u ∈ related n m j δ
    · exact (sum_le_sum fun _ _ => le _).trans (by simp [r]; have := rk_nonneg X; positivity)
    obtain ⟨g, v, near⟩ := not_not.1 r
    refine (sum_le_sum fun i _ => (rk_inf_le _ _ _).trans (add_le_add le_rfl ((e.dist_eq ..).trans_le (M.rare (uniform_digitReading n m _)
      ((uniform_eval i).comp v) ((prob_mono₈ fun x => mt (congrFun · i)).trans near))))).trans ?_
    grw [sum_add_distrib, M.indep e.toEmb X v]; simp [r]; linarith
  rw [integral_finsetSum _ fun k _ => i' k, integral_add' (integrable_const _) b, integral_indicator_const _ measurableSet_related] at main
  simp [fun k : Fin j => integral_comp_eval (μ := fun _ => volume.restrict square) (i := k) i.1] at main
  rw [setIntegral_congr_fun measurableSet_square (g := fun u => f (reading n m (u 0))) fun u h => by simp [pattern, h, f]]
  exact le_of_mul_le_mul_left (by grw [main, h]; linarith) (Nat.cast_pos.2 pj)

theorem HasModels.hasPatterns (h : HasModels L) : HasPatterns L := by
  obtain ⟨c, pc, h⟩ := h
  refine ⟨c / 2, half_pos pc, fun d pd R => ?_⟩
  obtain ⟨ε, p, l⟩ := exists_between (show 0 < min (c / 2) (d / 3) by positivity)
  obtain ⟨l, l'⟩ := lt_min_iff.1 l
  obtain ⟨j, pj, δ, q, h⟩ := h ε ⟨p, by linarith⟩
  obtain ⟨n, h, factor⟩ := (h.and (eventually_factor R q)).exists
  obtain ⟨m, few, big⟩ := (((tendsto_related n j q).eventually_le_const p).and (eventually_ge_atTop (3 * n))).exists
  have : Power 2 (Sample n m) := ⟨_, card_sample n m⟩
  obtain ⟨M⟩ := h (Sample n m) (ZMod (2 ^ n)) (Fin (2 ^ (4 * n))) (by simp) (by simp)
  have b := M.balanced pj few
  refine ⟨M.pattern, ⟨b.1, b.2, fun e Y => (b.3 e Y).trans (by linarith)⟩, fun a b c => ?_⟩
  obtain ⟨Q, u, h⟩ := factor m big (a 0) (b 0) (c 0)
  obtain ⟨Z, z, gain⟩ := M.factor u
  refine ⟨Z, z, fun i k hi hk => ?_⟩
  obtain ⟨ψ, v, near⟩ := h i k hi hk
  have := M.rare (uniform_digitReading n m _) (v.comp u) near
  grw [← show M.Y (reading n m (a 0 + i * b 0 + k * c 0)) ≤ M.pattern (a + i • b + k • c) by simp only [Model.pattern]; split <;> simp]
  rw [dist_comm] at this
  linarith [gain ψ v, (rk_inf_le Z _ _).trans (add_le_add le_rfl this)]

end Patterns

theorem HasPatterns.map (h : HasPatterns L) (φ : SitedFieldEmbedding L L') (n : ∀ X : L.Sub Unit, Neutral X → Neutral (φ X)) : HasPatterns L' := by
  obtain ⟨c, p, h⟩ := h
  refine ⟨c, p, fun δ p R => ?_⟩
  obtain ⟨P, b, h⟩ := h δ p R
  have top (X : L.Sub Unit) : φ X = ⊤ ↔ X = ⊤ := by rw [← dist_eq_zero, ← dist_eq_zero (x := X), ← φ.dist_eq X]; simp
  refine ⟨⟨fun u => φ (P u), (P.finite.image (φ ·)).subset (Set.range_comp ..).le, fun _ => n _ (P.neutral _), by simpa only [ne_eq, top] using P.bounded,
    P.steady.mono fun _ h => h.mono fun _ => congrArg _, by simpa only [ne_eq, top] using P.pos⟩,
    ⟨fun u h => (top _).2 (b.1 u h), fun u h => (φ.rk_eq _).trans (b.2 u h), fun e => b.3 (e.comp φ)⟩, fun u v w => ?_⟩
  obtain ⟨Y, y, h⟩ := h u v w
  exact ⟨φ Y, n Y y, by simpa only [← φ.map_inf, φ.rk_eq]⟩

theorem hasPatterns_of_chargedBits (B : Statement.BitPermutationGraphs L) (φ : Emb L L') (n : ∀ X : L.Sub Unit, Neutral X → Neutral (φ X)) : HasPatterns L' :=
  ((Patterns.hasModels_of_chargedBits B).map φ n).hasPatterns

theorem hasPatterns_of_hasReadings [Motives.HasReadings L] (φ : Emb L L') (n : ∀ X : L.Sub Unit, Neutral X → Neutral (φ X)) : HasPatterns L' :=
  (Patterns.hasModels_of_hasReadings.map φ n).hasPatterns

end Maass.Legs
