import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.BandGroundField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Main
noncomputable section
namespace FormsAsCovers.Summit.Prime.Banded
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Residues Lin.Sub MeasureTheory Filter Topology Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact)
open scoped NNReal
variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Products Ω] [Tensor L] [Complete L] [Products L] {k : SubField Ω} [Exact k] {Z G : Type} [MetricSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [Group G] [TopologicalSpace G] [MulAction G Z] (B : Banded k Z G) {f h : Z → ℝ} {D ε : ℝ}
open FormsAsCovers.Labels
open Ground.Cell (limit)
local notation "late" => hyperfilter ℕ

def mean (f : Z → ℝ) (N : ℕ → B.ring → ℝ) : ℝ := limUnder late fun m => integral (B.length (N m)) f

theorem abs_integral_le (le : ∀ σ, |f σ| ≤ D) (N) : |integral (B.length N) f| ≤ D := by simpa using norm_integral_le_of_norm_le_const (μ := B.length N) (f := f) (.of_forall le)

theorem tendsto_mean (le : ∀ σ, |f σ| ≤ D) (N : ℕ → _) : Tendsto (fun m => integral (B.length (N m)) f) late (𝓝 (B.mean f N)) :=
  tendsto_nhds_limUnder ((isCompact_Icc.ultrafilter_le_nhds' ((late).map fun m => integral (B.length (N m)) f)
    (Eventually.of_forall (f := (late).toFilter) fun m => abs_le.1 (B.abs_integral_le le (N m)))).imp fun _ => And.right)

theorem mean_sub_const (meas : Measurable f) (le : ∀ σ, |f σ| ≤ D) (a N) : B.mean (f · - a) N = B.mean f N - a :=
  (((B.tendsto_mean le N).sub_const a).congr fun m => by rw [integral_sub (.of_bound meas.aestronglyMeasurable D (.of_forall le)) (integrable_const a)]; simp).limUnder_eq

variable {B} [ContinuousSMul G Z]

theorem eventually_translate (i : Integrable f B.μ) (p : 0 < ε) : ∀ᶠ g : G in 𝓝 1, integral B.μ (fun σ => |f σ - f (g • σ)|) ≤ ε := by
  have q : 0 < ε / 3 := by positivity
  obtain ⟨h, l, j⟩ := i.exists_boundedContinuous_integral_sub_le q
  filter_upwards [Metric.continuous_iff'.1 (ContinuousMap.curry ⟨fun p : G × Z => h (p.1 • p.2), by fun_prop⟩).continuous 1 _ q] with g near
  have a := (i.sub j).norm
  have b := (B.invariant g).integrable_comp_of_integrable a
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((a.add b).add (integrable_const (ε / 3))) (.of_forall fun σ => ?_)).trans ?_
  · have := (ContinuousMap.dist_apply_le_dist σ).trans near.le
    simp [Real.dist_eq] at this ⊢; grind
  rw [integral_add' (a.add b) (integrable_const _), integral_add' a b]
  simp [integral_act g fun σ => |f σ - h σ|] at l ⊢; linarith

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {I : Type} {𝒰 : Ultrafilter I}
variable [Wild k]

local notation "𝔅" => B.ground count apart

theorem exists_mean_le (c : Ground.Cell 𝔅 𝒰) : ∃ r : ℝ≥0, ∀ {f h D}, Measurable f → Measurable h → (∀ σ, |f σ| ≤ D) → (∀ σ, |h σ| ≤ D) →
    B.mean f c.slow - B.mean h c.slow ≤ r * integral B.μ fun σ => |f σ - h σ| := by
  obtain ⟨r, low⟩ := exists_below c
  refine ⟨r.toNNReal, fun {f h D} a b x y => le_of_tendsto' ((B.tendsto_mean x _).sub (B.tendsto_mean y _)) fun m => ?_⟩
  have i (ν : Measure Z) [IsFiniteMeasure ν] : Integrable f ν := .of_bound a.aestronglyMeasurable D (.of_forall x)
  have j (ν : Measure Z) [IsFiniteMeasure ν] : Integrable h ν := .of_bound b.aestronglyMeasurable D (.of_forall y)
  rw [← integral_sub (i _) (j _)]
  exact (le_of_abs_le abs_integral_le_integral_abs).trans (integral_le_mul ((low m).isLength.le_smul (low m)) (fun _ => abs_nonneg _) ((i _).sub (j _)).abs)

theorem mean_twist (c : Ground.Cell 𝔅 𝒰) {γ : I → G} {g} (t : Tendsto γ 𝒰 (𝓝 g)) (f) : B.mean f (c.twist γ).slow = B.mean (f <| g⁻¹ • ·) c.slow := by
  obtain ⟨⟨r, low⟩, s, h⟩ := And.intro (exists_below c) c.below
  refine congrArg _ (funext fun m => .trans (congrArg (integral · f) (congrArg _ (funext fun x => congrArg norm (eq_of_norm_sub_le_zero ?_)))) ((low m).integral_twist g f))
  refine (congrArg norm (map_sub (c.ρ m) ..)).ge.trans ((h m _).1.trans (mul_eq_zero_of_right _ (tendsto_nhds_unique (Ground.tendsto_depth m _) ?_)).le)
  exact squeeze_zero (fun _ => (Ground.depth_mem ..).1) (fun _ => (Ground.depth_mem ..).2) (tendsto_iff_norm_sub_tendsto_zero.1 (((B.continuous_act x).tendsto g).comp t))

theorem exists_sequence (meas : Measurable f) (le : ∀ σ, |f σ| ≤ D) (pos : 0 < D) : ∃ x : ℕ → B.ring, ∀ {I : Type} {𝒰 : Ultrafilter I} (c : Ground.Cell 𝔅 𝒰),
    Tendsto (fun m => D - 2 * D * c.slow m (x m)) late (𝓝 (B.mean f c.slow)) := by
  choose x h using fun m : ℕ => B.exists_integral (f := fun σ => (D - f σ) / (2 * D)) m (by fun_prop)
    (fun σ => have := abs_le.1 (le σ); ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩) m.one_div_pos_of_nat
  refine ⟨x, fun c => ?_⟩
  obtain ⟨r, low⟩ := exists_below c
  have := squeeze_zero_norm (E := ℝ) (fun m => h m (low m)) (mul_zero r ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r)
  convert (B.tendsto_mean le c.slow).sub ((this.mono_left Nat.hyperfilter_le_atTop).const_mul (2 * D)) using 2 with m
  · rw [integral_div, integral_sub (integrable_const D) (.of_bound meas.aestronglyMeasurable D (.of_forall le)), show c.slow m = (‖(term c m).ρ ·‖) from rfl]
    simp; field_simp; ring
  · simp

theorem isAverage (meas : Measurable f) (le : ∀ σ, |f σ| ≤ D) : IsAverage (B := 𝔅) (B.mean f) where
  bounded := ⟨D, fun _ => le_of_tendsto' (B.tendsto_mean le _).abs fun _ => B.abs_integral_le le _⟩
  convex {I} _ 𝒰 := by
    obtain ⟨D, pos, le⟩ : ∃ D > 0, ∀ σ, |f σ| ≤ D := ⟨max D 1, by positivity, (le_max_of_le_left <| le ·)⟩
    obtain ⟨x, h⟩ := exists_sequence (B := B) (count := count) (apart := apart) meas le pos
    obtain ⟨R, r, l⟩ := exists_lies x
    let a (m) : Ground.seqs 𝔅 I := ⟨fun _ => x m, (Ground.mem_seqs _).2 fun _ => (x m).2⟩
    have off {T} (d : Disjoint R T) (m) : Lies Tᶜ (a m).1 := lies_pi.2 fun _ => (lies_coe.2 (l.apply m)).mono d.subset_compl_right
    refine ⟨R, r, fun c => ?_⟩
    have keeps {X} : c.Off R X → Keeps (ultralimitOperator fun m => c.ρ m (a m)) X := fun ⟨_, _, d, _, sub, e⟩ => e ▸ keeps_ultralimitOperator fun m => sub.keeps' (off d m) m
    refine ⟨fun X Y => D * (rk Y - rk X) - 2 * D * exc (img (ultralimitOperator fun m => c.ρ m (a m)) Y) X, ⟨3 * D, fun X Y X' Y' _ _ _ _ _ _ => ?_⟩,
      fun o => by simp [excess_eq_zero₂.2 (keeps o)],
      fun _ o _ p q => by nlinarith [excess_img_add_le (keeps o) p q], fun {T X Y c'} p d => ?_⟩
    · have := excess_triangle₄ (img (ultralimitOperator fun m => c.ρ m (a m)) Y') (img (ultralimitOperator fun m => c.ρ m (a m)) Y) X'
      grw [Stable.exc_img_img_le, excess_triangle₄ (img _ Y) X X', excess_le_dist₂ Y', excess_le_dist₂ X, dist_comm Y'] at this
      have x := (rk_le_rk_add_excess X' X).trans (add_le_add le_rfl ((excess_le_dist₂ ..).trans_eq (dist_comm ..)))
      have y := (rk_le_rk_add_excess Y Y').trans (add_le_add le_rfl (excess_le_dist₂ ..))
      linear_combination 2 * D * this + D * x + D * y
    have size := (Maass.tendsto_rk_ultralimit late Y).sub (Maass.tendsto_rk_ultralimit _ X)
    rw [zero_mul, abs_nonpos_iff, sub_eq_zero, img_ultralimitOperator]
    exact tendsto_nhds_unique_of_eventuallyEq ((size.const_mul D).sub ((Maass.tendsto_exc_ultralimit ..).const_mul _)) (size.mul (h c')) <| p.rank.mono fun m e => by
      beta_reduce; rw [e _ (off d m), excess_of_ge₂ (p.le m), Ground.Cell.slow]; ring
  steady {I} _ 𝒰 c δ p := by
    obtain ⟨r, h⟩ := exists_mean_le c
    obtain ⟨ε, p, small⟩ := exists_pos_mul_lt p r
    obtain ⟨W, w, closed, sub⟩ := exists_mem_nhds_isClosed_subset (inv_mem_nhds_one G (eventually_translate (B := B) (.of_bound meas.aestronglyMeasurable D (.of_forall le)) p))
    refine ⟨W, w, fun γ mem => ?_⟩
    obtain ⟨g, m, t⟩ := closed.isCompact.ultrafilter_le_nhds' (𝒰.map γ) mem
    have := (h meas (meas.comp (continuous_const_smul g⁻¹).measurable) le fun _ => le _).trans (mul_le_mul_of_nonneg_left (sub m) r.2)
    rw [mean_twist c t, ← sub_le_iff_le_add']; exact this.trans small.le

theorem exists_alike (x : B.ring) (b : ℕ) (p : 0 < ε) : ∃ f : C(Z, ℝ), (∀ g, B.act g x = x → ∀ σ, f (g • σ) = f σ) ∧
    ∀ {I : Type} {𝒰 : Ultrafilter I} (c : Ground.Cell 𝔅 𝒰) {r}, (∀ m, B.Below r m (c.slow m)) → ∀ᶠ m in late, |graded (term c m).ρ m b x - B.mean f c.slow| ≤ r * ε := by
  refine (B.exists_density x b (half_pos p)).imp fun f => .imp_right fun h I 𝒰 c r low => ?_
  have r0 := one_pos.trans_le (low 0).one_le
  have small := (((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (b + 1 : ℝ)).const_add (ε / 2)).const_mul r).mono_left Nat.hyperfilter_le_atTop
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop b),
    (small.add ((B.tendsto_mean f.norm_coe_le_norm c.slow).sub_const (B.mean f c.slow)).abs).eventually_le_const (u := r * ε) (by simpa [r0])] with m l j
  rw [mul_one_div] at j
  exact (abs_sub_le ..).trans ((add_le_add (h (M := term c m) (low m) l) le_rfl).trans j)

end FormsAsCovers.Summit.Prime.Banded
