import Gln.GaussianModel.RankTwo.SecondReduction.Frames.Orders
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.SmallErrors
import Gln.GaussianModel.RankTwo.Lattices.HorocycleMeans

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Planes Orbits ValuedField Filter Topology Finset MeasureTheory
open Lattices hiding move
open GaussianFoundations.Motives (Qbar)

def evenly (n : ℝ) (m : ℕ) : ℕ →₀ ℝ := .onFinset (range m) (fun k => if k < m then n / m else 0) (by simp +contextual)

theorem sum_evenly (n m) (f : ℕ → ℝ) : ∑ k ∈ (evenly n m).support, evenly n m k * f k = n * ((∑ k ∈ range m, f k) / m) := by
  rw [sum_subset (s₁ := (evenly n m).support) Finsupp.support_onFinset_subset (by simp +contextual), sum_div, mul_sum]
  exact sum_congr rfl fun k h => by simp [evenly, mem_range.1 h]; ring

theorem evenly_nonneg (n m : ℕ) : 0 ≤ evenly n m := fun _ => by simp only [evenly, Finsupp.onFinset_apply, Finsupp.zero_apply]; positivity

theorem mass_evenly (n) {m} (p : 0 < m) : mass (evenly n m) = n := by simpa [mass, p.ne'] using sum_evenly n m 1

theorem tendsto_evenly {n} (p : 0 ≤ n) : Tendsto (evenly n) atTop (fine ℕ n) := tendsto_iff_eventually.2 fun _ h => by
  obtain ⟨ε, h, e : 0 < ε⟩ := ((eventually_fine.1 h).and self_mem_nhdsWithin).exists
  filter_upwards [eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat n).eventually_le_const e] with m z l
  exact h _ (fun k => by simp only [evenly, Finsupp.onFinset_apply]; split; exacts [⟨by positivity, l⟩, ⟨le_rfl, e.le⟩]) (mass_evenly n z)

theorem eventually_evenly {p : (ℕ →₀ ℝ) → Prop} (h : ∀ᶠ D in heavy ℕ, p D) : ∀ᶠ n : ℕ in atTop, ∀ᶠ m in atTop, p (evenly n m) :=
  (tendsto_natCast_atTop_atTop.eventually (eventually_fineOrdersLargeMass_iff.1 h)).mono fun n => (tendsto_evenly n.cast_nonneg).eventually

def Mostly (δ : ℝ) (f : G → ℝ) : Prop := ∃ e, Dense.Small δ e ∧ ∀ g, f g ≤ e g

theorem integral_marked {f : G → ℝ} (R) (m : Measurable f) (b : Bdd f) :
    Integrable (fun y => ∫ θ in Adele.cell 1, f (horo y θ)) (ProbabilityTheory.cond volume (markBall 0 R)) ∧
    ∫ g, f g ∂Congruence.Rows.marked R = ∫ y, (∫ θ in Adele.cell 1, f (horo y θ)) ∂ProbabilityTheory.cond volume (markBall 0 R) := by
  have i : Integrable (fun z : Plane × Adele => f (horo z.1 z.2)) ((ProbabilityTheory.cond volume (markBall 0 R)).prod (volume.restrict (Adele.cell 1))) :=
    (b.comp _).integrable (m.comp measurable_horo).aestronglyMeasurable
  exact ⟨i.integral_prod_left, by rw [Congruence.Rows.marked, boxLaw_eq, cond_cell_one, integral_map measurable_horo.aemeasurable m.aestronglyMeasurable, integral_prod _ i]⟩

theorem small_of_leaves {f : G → ℝ} {δ} (c : Continuous f) (b : Bdd f) (z : ∀ g, 0 ≤ f g) (h : ∀ g, ∫ θ in Adele.cell 1, f (g * slide θ) ≤ δ) : Dense.Small δ f :=
  ⟨c.measurable, b, z, (eventually_gt_atTop 0).mono fun R p => by
    have := isProbability_markBall (c := 0) p
    rw [(integral_marked R c.measurable b).2]
    refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => z _) (integrable_const δ) (.of_forall fun y => ?_)).trans (by simp)
    simpa [← horo_add] using h (horo y 0)⟩

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {κ : Type} [Finite κ] {𝒜 : Ordinary Q R K} (x : Row ℕ 𝒜)
  (B : G → ℕ → K.Sub Unit) (σ : G → ℝ) {a b m η : ℝ} {D : ℕ →₀ ℝ}

structure Long : Prop where
  circles : ∃ b, x.Circles (fun g (θ : Adele) => B (g * slide θ)) σ b
  near (g) : ∀ η > 0, ∀ᶠ g' in 𝓝 g, ∀ k, dist (B g' k) (B g k) ≤ η

def HasShare (Y : K.Res.Sub Unit) (s : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ᶠ m in atTop, Mostly ε fun g => |exc (Y.pow _) (x.fibre (B g) (evenly n m)) / n - s|

def HasExponent (Y : K.Mod Unit) (o : G → ℝ) (δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ m : ℕ in atTop, Mostly (δ + ε) fun g => (∑ k ∈ range m, len Y (ball (o g) ⊔ sub (B g k))) / m

namespace Long
variable {x B σ} (h : Long x B σ)
include h

theorem on (g k) : On 𝒜.sitesᶜ (B g k) := by simpa using (h.circles.choose_spec.circle g).on 0 k

theorem tendsto_rk (g) : Tendsto (fun k => rk (B g k)) cofinite (𝓝 (1 - σ g)) := by simpa using (h.circles.choose_spec.circle g).tendsto_rk 0

theorem rank_lower (g) (θ : Adele) : σ (g * slide θ) = σ g := sub_right_injective (tendsto_nhds_unique (h.tendsto_rk _) ((h.circles.choose_spec.circle g).tendsto_rk θ))

theorem continuous_of {β : Type} [PseudoMetricSpace β] {f : G → β} (C : ℝ) (l : ∀ g g' ω, (∀ k, dist (B g k) (B g' k) ≤ ω) → dist (f g) (f g') ≤ C * ω) :
    Continuous f := Metric.continuous_iff'.2 fun g _ p =>
  have ⟨ω, w, s⟩ := exists_pos_mul_lt p C
  (h.near g ω w).mono fun _ k => (l _ _ _ k).trans_lt s

theorem continuous (k) : Continuous (B · k) := h.continuous_of 1 fun _ _ _ n => by simpa using n k

theorem continuous_rank : Continuous σ := h.continuous_of 1 fun g g' _ n => by
  simpa [Real.dist_eq, abs_sub_comm] using le_of_tendsto' ((h.tendsto_rk g).sub (h.tendsto_rk g')).abs fun k => (abs_rk_sub_le ..).trans (n k)

theorem rank_mem (g) : σ g ∈ Set.Icc 0 1 := (h.circles.choose_spec.circle g).mem

variable [PolyClosed R] [Q.Linear]

theorem hasJets (g) : x.HasJets (B g) (σ g) := by simpa using (h.circles.choose_spec.circle g).hasJets 0

theorem continuous_fibre (z : 0 ≤ D) : Continuous fun g => x.fibre (B g) D := h.continuous_of (mass D) fun g g' _ n =>
  (Spec.dist_le ..).trans (dist_relations_le x (h.on g) (h.on g') z (le_card_ceil _) fun k _ => n k)

theorem torsion_le (z : 0 ≤ D) (g) : x.torsion (B g) D (σ g) ≤ mass D := x.torsion_le fun a p => le_add_of_nonneg_of_le (mul_nonneg (h.rank_mem g).1 p) <| by
  refine (𝒜.res.count_mono le_rfl (le_max_left a (mass D))).trans ((x.count_of_mass_le (h.on g) z (le_max_right ..)).trans_le ?_)
  exact sum_le_sum fun k _ => mul_le_of_le_one_right (z k) (sub_le_self _ (rk_nonneg _))

theorem continuous_torsion (z : 0 ≤ D) : Continuous fun g => x.torsion (B g) D (σ g) := by
  have k (g g' ω) (n : ∀ k, dist (B g k) (B g' k) ≤ ω) : x.torsion (B g') D (σ g') ≤ x.torsion (B g) D (σ g) + 2 * mass D * ω := x.torsion_le fun a p => by
    have r := le_of_tendsto' ((h.tendsto_rk g').sub (h.tendsto_rk g)) fun k => (abs_sub_le_iff.1 ((abs_rk_sub_le ..).trans (n k))).2
    have w := dist_nonneg.trans (n 0)
    have c (a) (p : 0 ≤ a) := (x.count_le_add (h.on g) z (h.on g') (fun k _ => (excess_le_dist₂ ..).trans (n k)) a).trans (add_le_add_left (x.count_le (h.rank_mem g).1 p) _)
    obtain l | l := le_total a (mass D)
    · nlinarith [c a p]
    rw [x.count_of_mass_le (h.on g') z l, ← x.count_of_mass_le (h.on g') z le_rfl]
    nlinarith [c _ (mass_nonneg z), mass_nonneg z, (h.rank_mem g').1]
  exact h.continuous_of (2 * mass D) fun g g' ω n => abs_sub_le_iff.2 ⟨by linarith [k g' g ω fun k => (dist_comm ..).trans_le (n k)], by linarith [k g g' ω n]⟩

theorem continuous_jets (hm : 0 ≤ m) (fit : m ≤ Nat.card κ) : Continuous fun g => x.jets κ (B g) m :=
  h.continuous_of _ fun g g' _ => (h.hasJets g).dist_le hm fit (h.hasJets g')

theorem shares {Y s} (y : HasShare x B Y s) (e : 0 < η) : ∀ᶠ n : ℕ in atTop, Mostly η fun g => |exc (Y.pow (Fin n)) (x.jets (Fin n) (B g) n) / n - s| := by
  obtain ⟨b, c⟩ := h.circles
  filter_upwards [y _ (half_pos e), eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (17 * (b + 2))).eventually_le_const (half_pos e)] with n y p big
  obtain ⟨ε, ⟨u, v⟩, q : 0 < ε⟩ := (((c.uniform (n + n + n)).and (c.bound_error (n + n + n))).and self_mem_nhdsWithin).exists
  obtain ⟨m, ⟨f, small, y⟩, t, r⟩ := (y.and ((tendsto_evenly n.cast_nonneg).eventually (fine_thin (div_pos q three_pos)))).exists
  obtain ⟨D, y, t, r⟩ : ∃ D, (∀ g, |exc (Y.pow _) (x.fibre (B g) D) / n - s| ≤ f g) ∧ Thin (ε / 3) D ∧ mass D = n := ⟨_, y, t, r⟩
  have t' : Thin ε (D + D + D) := ((t.add t).add t).mono (add_thirds ε).le
  have n0 : 0 < mass D := by simpa [r]
  have fit := le_card_ceil (mass D)
  have j := h.continuous_jets n0.le fit
  have d := h.continuous_fibre t.nonneg
  have main := small_of_leaves (f := fun g => |exc (Y.pow _) (x.fibre (B g) D) - exc (Y.pow _) (x.jets (Fin ⌈mass D⌉₊) (B g) (mass D))|) (δ := 17 * (b + 2))
    (by fun_prop) (by fun_prop) (fun _ => abs_nonneg _) fun g => by
      have k := c.circle g
      have w := ((k.continuous_window t'.nonneg (mass D) (mass D)).dist (k.continuous_jets n0.le fit)).const_mul 2
      have i := k.continuous_error t'.nonneg
      have := k.continuous_fibre t.nonneg; have := k.continuous_jets n0.le fit
      have u := u _ t' (by simp [r]) n0.le fit n0 le_rfl le_rfl (by simp [n0.le]) g 0
      have v := v _ t' (by simp [r]) g 0
      simp only [zero_add] at u v
      grw [integral_mono (Continuous.onCell (by fun_prop)) (i.fun_add w).onCell fun θ => abs_excess_fibre_sub_le (k.hasJets θ) (k.on θ) t.nonneg k.mem.1 (Y.pow _),
        integral_add i.onCell w.onCell, integral_const_mul, u, v, div_self n0.ne']
      linarith
  refine ⟨_, (small.add (main.const_mul (c := (n : ℝ)⁻¹) (by positivity))).mono (by rw [inv_mul_eq_div]; linarith), fun g => ?_⟩
  have : exc (Y.pow _) (x.jets (Fin ⌈mass D⌉₊) (B g) (mass D)) = exc (Y.pow _) (x.jets (Fin n) (B g) n) := by rw [r, Nat.ceil_natCast]
  dsimp only
  grw [← y g, this, inv_mul_eq_div, ← n.abs_cast (R := ℝ), ← abs_div, n.abs_cast, sub_div]
  exact (abs_sub_le ..).trans_eq (by rw [add_comm, abs_sub_comm (_ / _) (_ / _)])

theorem orders (t : Scaled x) {β : Type} [Fintype β] {Y : β → K.Mod Unit} {o : β → G → ℝ} {s δ : β → ℝ} (le : ∀ j, Y j ≤ ball 0) (off : ∀ j, Lies 𝒜.sitesᶜ (Y j))
    (share : ∀ j, HasShare x B (fib (Y j)) (s j)) (exp : ∀ j, HasExponent B (Y j) (o j) (δ j)) (N : ℕ) (e : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ k in atTop, ∃ f, Dense.Small (∑ j, δ j + η) f ∧ ∀ g, ∀ m ∈ Set.Icc (0 : ℝ) N, (∀ j, o j g ∈ Set.Icc 0 m) → ∀ (κ : Type) [Finite κ], m ≤ Nat.card κ →
      exc ((univ.sup fun j => fib (Y j)).pow κ) (x.jets κ (B g) m) ≤ x.torsion (B g) (evenly n k) (σ g) + ∑ j, s j * (m - o j g) + f g := by
  obtain ⟨b, c⟩ := h.circles
  obtain ⟨ε, e, sum⟩ : ∃ ε > 0, η = ε * (Fintype.card β * (N + 1) + 3) := ⟨η / (Fintype.card β * (N + 1) + 3), by positivity, by field_simp⟩
  filter_upwards [eventually_evenly ((t.eventually_excess_jets_le c N e).and eventually_nonneg_largeMassFilter), eventually_all.2 fun j => share j ε e, eventually_gt_atTop 0] with n main share p
  filter_upwards [main, eventually_all.2 share, eventually_all.2 fun j => exp j ε e, eventually_gt_atTop 0] with k ⟨⟨a, int, main⟩, z⟩ share exp q
  choose u su hu using share
  choose v sv hv using exp
  have w : Continuous fun g => x.window (Fin N) (B g) (evenly n k) a N := by have := h.continuous_fibre z; unfold Row.window Acts.window; fun_prop
  have v' := h.continuous
  have r := h.continuous_rank
  have r' := Bdd.of_mem h.rank_mem
  have d := small_of_leaves (δ := ε + ε) ((show Continuous fun g => totalRankDeviation (B g) (evenly n k) (σ g) by unfold totalRankDeviation; fun_prop).fun_add
    (w.dist (h.continuous_jets N.cast_nonneg (by simp)))) (by simp only [totalRankDeviation, Real.dist_eq]; fun_prop) (fun _ => add_nonneg (totalRankDeviation_nonneg z) dist_nonneg)
    (by simpa only [h.rank_lower] using int)
  refine ⟨_, (((Dense.Small.sum univ fun j _ => (sv j).add ((su j).const_mul N.cast_nonneg)).add (.const e.le)).add d).mono
    (by simp [sum_add_distrib]; linarith), fun g m hm i κ _ fit => ?_⟩
  have main := main g 0 Y (o · g) le off m hm (fun j => (i j).2) κ fit
  simp only [slide_zero, mul_one, sum_evenly, sum_div univ] at main
  have : ∑ j, (n * ((∑ l ∈ range k, len (Y j) (ball (o j g) ⊔ sub (B g l))) / k) + (m - o j g) * exc ((fib (Y j)).pow _) (x.fibre (B g) (evenly n k))) /
      mass (evenly n k) ≤ ∑ j, (s j * (m - o j g) + (v j g + N * u j g)) := sum_le_sum fun j _ => by
    have a := le_of_abs_le (hu j g)
    generalize exc _ (x.fibre ..) = r at a
    rw [mass_evenly _ q, add_div, mul_div_cancel_left₀ _ (by positivity), mul_div_assoc]
    nlinarith [hv j g, (i j).1, (i j).2, hm.2, (su j).nonneg g]
  rw [sum_add_distrib] at this
  linarith

end Long
end RankTwoForms.Integers.Frames
