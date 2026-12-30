import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.L2Space
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TowerOfCovers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.CellLength

noncomputable section

namespace FormsAsCovers.Summit.Prime.Banded
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub MeasureTheory Filter Topology
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact)

local notation "late" => hyperfilter ℕ

theorem tendsto_of_abs_le {f : ℕ → ℝ} {D} (h : ∀ n, |f n| ≤ D) : Tendsto f late (𝓝 (limUnder late f)) :=
  tendsto_nhds_limUnder <| ((isCompact_Icc (a := -D) (b := D)).ultrafilter_le_nhds' ((late).map f) (mem_map.2 (univ_mem' (abs_le.1 <| h ·)))).imp fun _ => And.right

theorem exists_weak {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ] {f : ℕ → Z → ℝ} {D} (meas : ∀ n, Measurable (f n)) (le : ∀ n σ, |f n σ| ≤ D) :
    ∃ g : Z → ℝ, Measurable g ∧ (∀ σ, |g σ| ≤ D) ∧ ∀ K, Convex ℝ K → (∀ h ∈ K, ∀ σ, |(h : Z → ℝ) σ| ≤ D) → (∀ᶠ n in late, f n ∈ K) →
      ∀ ε > 0, ∃ h ∈ K, integral μ (fun σ => |g σ - h σ|) ≤ ε := by
  have mem n : MemLp (f n) 2 μ := .of_bound (meas n).aestronglyMeasurable D (.of_forall (le n))
  have bound (v : Lp ℝ 2 μ) n : |inner ℝ (mem n).toLp v| ≤ |D| * ‖v‖ := (abs_real_inner_le_norm ..).trans <| mul_le_mul_of_nonneg_right (by
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (f := (mem n).toLp) (abs_nonneg D) ((mem n).coeFn_toLp.mono fun σ e => e ▸ (le n σ).trans (le_abs_self D))) (norm_nonneg v)
  have lim v := tendsto_of_abs_le (bound v)
  obtain ⟨u, e⟩ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).surjective <|
    (linearMapOfTendsto _ (fun n => innerₗ _ (mem n).toLp) (tendsto_pi_nhds.2 lim)).mkContinuous _ fun v => le_of_tendsto' (lim v).abs (bound v)
  refine ⟨fun σ => max (-D) (min D (u σ)), measurable_const.max (measurable_const.min (Lp.stronglyMeasurable u).measurable), fun σ => by have := le 0 σ; clear * - this; grind,
    fun K conv small most ε pos => ?_⟩
  have : u ∈ closure {v : Lp ℝ 2 μ | ∃ h ∈ K, v =ᵐ[μ] h} := by
    by_contra out
    obtain ⟨φ, r, lo, hi⟩ := geometric_hahn_banach_closed_point (Convex.closure (s := {v : Lp ℝ 2 μ | ∃ h ∈ K, v =ᵐ[μ] h}) fun v ⟨_, m, p⟩ w ⟨_, n, q⟩ a b x y z => ⟨_, conv m n x y z,
      (Lp.coeFn_add ..).trans (((Lp.coeFn_smul a v).trans (p.const_smul a)).add ((Lp.coeFn_smul b w).trans (q.const_smul b)))⟩) isClosed_closure out
    obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ _).surjective φ
    exact hi.not_ge <| ((real_inner_comm u v).trans congr($e v)).trans_le <| le_of_tendsto (lim v) <| most.mono fun n m =>
      (real_inner_comm ..).trans_le (lo _ (subset_closure ⟨_, m, (mem n).coeFn_toLp⟩)).le
  obtain ⟨v, ⟨h, m, q⟩, near⟩ := Metric.mem_closure_iff.1 this ε pos
  have int := (Lp.memLp (u - v)).integrable one_le_two
  refine ⟨h, m, (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) int.norm ?_).trans (le_trans ?_ near.le)⟩
  · filter_upwards [q, Lp.coeFn_sub u v] with σ a b
    rw [b, Pi.sub_apply, a, Real.norm_eq_abs]; have := small h m σ; clear * - this; grind
  rw [integral_norm_eq_lintegral_enorm int.1, ← eLpNorm_one_eq_lintegral_enorm int.1, dist_eq_norm, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] [Wild k] {Z G : Type} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Group G]
  [TopologicalSpace G] [MulAction G Z] [ContinuousSMul G Z] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {B : Banded k Z G} {rows shared : Set Site}
  {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {f : ℕ → Z → ℝ} {D : ℝ}

local notation "𝔅" => B.ground count apart

theorem integral_twist {I : Type} [Countable I] {𝒰 : Ultrafilter I} (c : Ground.Cell 𝔅 𝒰) {γ : I → G} {g} (t : Tendsto γ 𝒰 (𝓝 g)) (f : Z → ℝ) (m) :
    integral (B.length ((c.twist γ).slow m)) f = integral (B.length (c.slow m)) (f <| g⁻¹ • ·) := by
  obtain ⟨⟨r, low⟩, s, h⟩ := And.intro (exists_below c) c.below
  refine .trans (congrArg (integral · f) (congrArg _ (funext fun x => congrArg norm (eq_of_norm_sub_le_zero ?_)))) ((low m).integral_twist g f)
  refine (congrArg norm (map_sub (c.ρ m) ..)).ge.trans ((h m _).1.trans (mul_eq_zero_of_right _ (tendsto_nhds_unique (Ground.tendsto_depth m _) ?_)).le)
  exact squeeze_zero (fun _ => (Ground.depth_mem ..).1) (fun _ => (Ground.depth_mem ..).2) (tendsto_iff_norm_sub_tendsto_zero.1 (((B.continuous_act x).tendsto g).comp t))

theorem exists_limit (meas : ∀ n, Measurable (f n)) (le : ∀ n σ, |f n σ| ≤ D) : ∃ ψ, IsAverage (B := 𝔅) ψ ∧
    ∀ {I : Type} [Countable I] {𝒰 : Ultrafilter I} (c : Ground.Cell 𝔅 𝒰), Tendsto (fun n => B.mean (f n) c.slow) late (𝓝 (ψ c.slow)) := by
  obtain ⟨g, a, b, weak⟩ := exists_weak B.μ meas le
  refine ⟨_, isAverage a b, fun c => ?_⟩
  have lim := tendsto_of_abs_le fun n => le_of_tendsto' (B.tendsto_mean (le n) c.slow).abs fun _ => B.abs_integral_le (le n) _
  generalize limUnder late (fun n => B.mean (f n) c.slow) = x at lim
  obtain ⟨r, lip⟩ := exists_mean_le c
  refine (show B.mean g c.slow = x from eq_of_forall_dist_le fun δ d => ?_) ▸ lim
  obtain ⟨ε, pos, less⟩ := exists_pos_mul_lt d (r + 1)
  obtain ⟨h, ⟨a', b', near⟩, small⟩ := weak {h | Measurable h ∧ (∀ σ, |h σ| ≤ D) ∧ B.mean h c.slow ∈ Metric.ball x ε} (fun u ⟨m, l, p⟩ v ⟨m', l', q⟩ s t s0 t0 one => by
    have k σ : |(s • u + t • v) σ| ≤ D := abs_le.2 (convex_Icc (-D) D (abs_le.1 (l σ)) (abs_le.1 (l' σ)) s0 t0 one)
    refine ⟨by fun_prop, k, ?_⟩
    rw [tendsto_nhds_unique (B.tendsto_mean k c.slow) <| (((B.tendsto_mean l c.slow).const_mul s).add ((B.tendsto_mean l' c.slow).const_mul t)).congr fun _ => by
      rw [← integral_const_mul, ← integral_const_mul]
      exact (integral_add (.const_mul (.of_bound m.aestronglyMeasurable D (.of_forall l)) s) (.const_mul (.of_bound m'.aestronglyMeasurable D (.of_forall l')) t)).symm]
    exact convex_ball x ε p q s0 t0 one) (fun _ m => m.2.1) ((lim.eventually_mem (Metric.ball_mem_nhds x pos)).mono fun n => (⟨meas n, le n, ·⟩)) ε pos
  have p := lip a a' b b'; have q := lip a' a b' b
  simp only [abs_sub_comm (h _)] at q
  grw [small] at p q
  linarith [dist_triangle (B.mean g c.slow) (B.mean h c.slow) x, Metric.mem_ball.1 near, Real.dist_eq .. ▸ abs_sub_le_iff.2 ⟨p, q⟩]

end

theorem pieces_theorem_one_band (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (K : ℝ) (ι : Type) [Fintype ι] {C α η : ℝ} (ap : 0 < α) (a1 : α ≤ 1) (one : 1 ≤ C) (pos : 0 < η) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] [Wild k] {Z G J : Type} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
      [Group G] [TopologicalSpace G] [MulAction G Z] [ContinuousSMul G Z] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TopologicalSpace.PseudoMetrizableSpace G]
      [Countable J] {𝒮 : Ultrafilter J} {B : Banded k Z G} {rows shared count apart} {A : (B.ground (rows := rows) (shared := shared) count apart).Tame 𝒮} [A.IsNormal]
      {V : ℕ → Tuple A} (F : ∀ n, Frame (V n)) {t : ∀ n, (V n).Test C} {β r : ℕ → _} {κ : ℕ → _ → ℝ} {f : ℕ → Z → ℝ} {D}, A.IsFull K → AreDeterminedTests A t ι η (α / 192) → (∀ n, Emb k₀ (F n).L) →
      Tendsto r atTop atTop → (∀ c : (B.ground count apart).Cell 𝒮, Tendsto (κ · c.slow) atTop (𝓝 0)) →
      (∀ n, (F n).IsLevel (t n) (r n) ε (β n) fun N => B.mean (f n) N - κ n N) → Antitone (fun n => (V n).group) → Exhaust F t (α / 4) → (∀ n, Measurable (f n)) → (∀ n σ, |f n σ| ≤ D) →
      ∃ n, integral B.μ (f n) < 7 * α := by
  filter_upwards [tower k₀ K ι ap a1 one pos] with ε H
  intro Ω _ _ _ k _ _ Z G J _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 B rows shared count apart A _ V F t β r κ f D full robust hard grows fades level nested exhaust meas le
  obtain ⟨ψ, mean, lim⟩ := exists_limit (B := B) (count := count) (apart := apart) (fun n => (meas n).sub_const (5 * α)) fun n σ => (abs_sub ..).trans (add_le_add (le n σ) le_rfl)
  replace lim (c : Ground.Cell _ 𝒮) := (lim c).add_const (5 * α)
  simp only [B.mean_sub_const (meas _) (le _), sub_add_cancel] at lim
  obtain ⟨c, -, e⟩ := B.exists_standard count apart 𝒮
  refine ((lim c).eventually_lt_const (u := 7 * α) (by linarith [H F full robust hard grows level nested exhaust mean (fun c => by simpa using (lim c).sub ((fades c).mono_left Nat.hyperfilter_le_atTop)) c])).exists.imp fun n => lt_of_eq_of_lt ?_
  simpa [fun m => (e m).2] using B.tendsto_mean (le n) c.slow

end FormsAsCovers.Summit.Prime.Banded
