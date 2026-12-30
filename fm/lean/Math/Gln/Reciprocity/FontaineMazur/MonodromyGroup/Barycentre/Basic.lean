import Gln.Reciprocity.FontaineMazur.MonodromyGroup.FiltrationGraph
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.BarycentreSum
import Gln.Reciprocity.FontaineMazur.Primes.Main

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice RealFiltration
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Monodromy.Bary

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {θ x a L ε e h : ℝ} {p : ℕ} {f g : ℕ → ℝ}
  {S S' : ℕ → G.Sub} {T : G.Sub}

def primes (x a L : ℝ) : Finset ℕ := Primes.between (exp (x - (a + L))) (exp (x - a))

theorem mem_primes : p ∈ primes x a L ↔ p.Prime ∧ x - log p ∈ Icc a (a + L) := by
  rw [primes, Primes.mem_between_exp, mem_Icc]
  exact and_congr_right' (by constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith)

theorem le_of_mem_primes {N : ℝ} (hp : p ∈ primes x a L) (far : a + (L + N) ≤ x) : N ≤ p := by
  linarith [(mem_primes.1 hp).2.2, log_le_self (Nat.cast_nonneg p)]

def avg (x a L : ℝ) (f : ℕ → ℝ) : ℝ := (∑ p ∈ primes x a L, log p / p * f p) / L

def weight (x a L : ℝ) : ℝ := avg x a L fun _ => 1

theorem primeMean_eq (F : ℕ → ℝ → ℝ) : primeMean x a L F = avg x a L fun p => F p (x - log p) := rfl

theorem avg_mono (hL : 0 < L) (le : ∀ p ∈ primes x a L, f p ≤ g p) : avg x a L f ≤ avg x a L g :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (le p hp) (Primes.weight_nonneg p)) hL.le

theorem avg_add : avg x a L (fun p => f p + g p) = avg x a L f + avg x a L g := by
  simp only [avg, mul_add, Finset.sum_add_distrib, add_div]

theorem avg_mul (c : ℝ) : avg x a L (fun p => c * f p) = c * avg x a L f := by
  simp only [avg, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]

theorem avg_const (c : ℝ) : avg x a L (fun _ => c) = c * weight x a L := by rw [weight, ← avg_mul, mul_one]

theorem avg_nonneg (hL : 0 < L) (le : ∀ p, 0 ≤ f p) : 0 ≤ avg x a L f := by
  simpa [avg_const] using avg_mono (x := x) (a := a) hL fun p _ => le p

theorem avg_le (hL : 0 < L) (le : ∀ p ∈ primes x a L, f p ≤ e) : avg x a L f ≤ e * weight x a L :=
  (avg_mono hL le).trans (avg_const e).le

theorem avg_le_add (hL : 0 < L) (le : ∀ p ∈ primes x a L, f p ≤ g p + e) :
    avg x a L f ≤ avg x a L g + e * weight x a L := by
  rw [← avg_const, ← avg_add]; exact avg_mono hL le

theorem weight_eq : weight x a L = weight (x - a) 0 L := by simp [weight, avg, primes, sub_sub]

theorem tendsto_weight (hL : 0 < L) (a : ℝ) : Tendsto (weight · a L) atTop (𝓝 1) := by
  have lim := ((Primes.hasDensity_one.tendsto_sum_exp_mul hL.le).comp
    (tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-(a + L)) tendsto_id))).div_const L
  rw [one_mul, div_self hL.ne'] at lim
  refine lim.congr fun x => ?_
  simp only [Function.comp, id, ← exp_add, ← sub_eq_add_neg, show L + (x - (a + L)) = x - a by ring, weight, avg, primes]

theorem eventually_weight (hL : 0 < L) (a : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in atTop, |weight x a L - 1| ≤ ε ∧ weight x a L ≤ 2 :=
  ((tendsto_weight hL a).eventually (Metric.closedBall_mem_nhds 1 hε)).and
    ((tendsto_weight hL a).eventually_le_const one_lt_two)

theorem apart (P : PrimeDepths Λ) (hθ : 0 < θ) (x : ℝ) (s : Finset ℕ) :
    Depth.Apart s fun p : ℕ => (θ * exp (x - log p)) • P p :=
  (P.apart s).smul fun _ _ => by positivity

variable (P) in
def bary (θ x a L : ℝ) (S : ℕ → G.Sub) : RealFiltration G.Sub :=
  (θ * L * exp x)⁻¹.toNNReal •
    barycentre (primes x a L) (fun p : ℕ => (θ * exp (x - log p)) • P p) fun p => .indicator (S p)

theorem indicator_le_one (T : G.Sub) : RealFiltration.indicator T ≤ .const 1 := (Pairing.isBounded_indicator T).2

theorem smul_le_smul_left {y : RealFiltration G.Sub} (nonneg : 0 ≤ y) {c d : ℝ≥0} (pos : 0 < c) (le : c ≤ d) :
    c • y ≤ d • y := RealFiltration.le_def.2 fun t => by
  rw [step_smul pos.ne', step_smul (pos.trans_le le).ne']
  rcases le_total t 0 with ht | ht
  · rw [const_le_iff.1 (const_zero.trans_le nonneg) (t / d) (div_nonpos_of_nonpos_of_nonneg ht d.2)]; exact le_top
  · exact y.antitone_step (div_le_div_of_nonneg_left ht pos le)

theorem relVal_left_graph_eq {y : RealFiltration G.Sub} (ge : 0 ≤ y) (le : y ≤ .const 1) (T : G.Sub) :
    relVal (G.tensor.left T) (graph y) = val T - ⟪RealFiltration.indicator T, y⟫ := by
  have anti : Antitone fun t => val (T ⊓ y.step t) := fun _ _ h => val_mono (inf_le_inf_left _ (y.antitone_step h))
  rw [relVal_left_graph, inner_indicator_eq_lovasz_val_inf,
    Pairing.lovasz_eq_intervalIntegral (lipschitzWith_val_inf T) zero_le_one (const_zero.trans_le ge) le]
  simp only [relVal]
  rw [intervalIntegral.integral_sub intervalIntegrable_const anti.intervalIntegrable]
  simp [CompleteMetricLattice.val_bot]

theorem bary_mono (hθ : 0 < θ) (le : ∀ p, S p ≤ S' p) : bary P θ x a L S ≤ bary P θ x a L S' :=
  smul_le_smul_of_le _ (barycentre_mono (apart P hθ ..) fun p _ => RealFiltration.indicator_mono (le p))

theorem bary_nonneg (hθ : 0 < θ) : 0 ≤ bary P θ x a L S := by
  refine le_trans ?_ (bary_mono (S := fun _ => ⊥) hθ fun _ => bot_le)
  simp only [bary, indicator_bot, barycentre_zero (apart P hθ ..), RealFiltration.smul_zero, le_refl]

theorem sum_size_mul (hL : 0 < L) (f : ℕ → ℝ) :
    ∑ p ∈ primes x a L, size ((θ * exp (x - log p)) • P p) * f p = θ * L * exp x * avg x a L f := by
  rw [avg, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [size_depth (mem_primes.1 hp).1, exp_sub, exp_log (Nat.cast_pos.2 (mem_primes.1 hp).1.pos)]
  field_simp

variable (hθ : 0 < θ) (hL : 0 < L)
include hθ hL

theorem coe_unit : ((θ * L * exp x)⁻¹.toNNReal : ℝ) = (θ * L * exp x)⁻¹ := Real.coe_toNNReal _ (by positivity)

theorem unit_mul_sum (f : ℕ → ℝ) :
    (θ * L * exp x)⁻¹.toNNReal * ∑ p ∈ primes x a L, size ((θ * exp (x - log p)) • P p) * f p = avg x a L f := by
  rw [sum_size_mul hL, coe_unit hθ hL, inv_mul_cancel_left₀ (by positivity)]

theorem bary_le_const (le : ∀ p, RealFiltration.indicator (S p) ≤ .const (f p)) :
    bary P θ x a L S ≤ .const (avg x a L f) := by
  rw [← unit_mul_sum (P := P) hθ hL, ← RealFiltration.smul_const]
  exact smul_le_smul_of_le _ (barycentre_le_const (apart P hθ ..) fun p _ => le p)

theorem mean_bary : (bary P θ x a L S).mean = avg x a L fun p => val (S p) := by
  simp only [bary, mean_smul, mean_barycentre (apart P hθ ..), mean_indicator, unit_mul_sum hθ hL]

theorem dist_bary_le (near : ∀ p, dist (S p) (S' p) ≤ ε ^ 2) (hε : 0 ≤ ε) :
    dist (bary P θ x a L S) (bary P θ x a L S') ≤ ε * weight x a L := by
  rw [bary, bary, EuclideanCone.dist_smul_smul]
  refine (mul_le_mul_of_nonneg_left (dist_barycentre_le (apart P hθ ..) _ _) (NNReal.coe_nonneg _)).trans ?_
  rw [unit_mul_sum hθ hL]
  exact avg_le hL fun p _ => by rw [dist_indicator_indicator]; exact sqrt_le_iff.2 ⟨hε, near p⟩

theorem htLE_primeRange_barycentre (two : weight x a L ≤ 2) : HtLE (bary P θ x a L S) (θ * L * exp x) := by
  refine ((htLE_barycentre (apart P hθ ..) _).smul _).mono ?_
  have le : avg x a L (fun p => ‖RealFiltration.indicator (S p)‖) ≤ 1 * weight x a L := avg_le hL fun p _ => by
    have := (Pairing.isBounded_indicator (S p)).norm_le zero_le_one
    rwa [CompleteMetricLattice.mass, val_top_ground, sqrt_one, mul_one] at this
  have ge : 0 ≤ avg x a L fun p => ‖RealFiltration.indicator (S p)‖ := avg_nonneg hL fun _ => EuclideanCone.norm_nonneg _
  rw [sum_size_mul hL, coe_unit hθ hL]
  calc _ ≤ (θ * L * exp x)⁻¹ * ((θ * L * exp x * 2) ^ 2 / 4) := by gcongr; linarith
    _ = _ := by field_simp; norm_num

theorem le_inner_bary (hT : T.DegGE (-(h * exp x))) :
    avg x a L (fun p => val T - relAt P p (θ * exp (x - log p)) T (S p)) - h / (θ * L) ≤
      ⟪RealFiltration.indicator T, bary P θ x a L S⟫ := by
  have test := (isBarycentre_barycentre (apart P hθ x (primes x a L)) fun p => .indicator (S p)).le_inner
    (htLE_indicator.2 hT)
  have eq : ∀ p ∈ primes x a L, pairing ((θ * exp (x - log p)) • P p) (.indicator T) (.indicator (S p)) =
      size ((θ * exp (x - log p)) • P p) * (val T - relAt P p (θ * exp (x - log p)) T (S p)) := fun p hp => by
    rw [pairing_indicator_indicator (depth_nonneg P p (by positivity)), contact, lengthMod_eq_mul_relAt,
      size_depth (mem_primes.1 hp).1, relVal]
    ring
  rw [Finset.sum_congr rfl eq, sum_size_mul hL] at test
  rw [bary, RealFiltration.inner_comm, RealFiltration.inner_smul_left, RealFiltration.inner_comm, coe_unit hθ hL,
    le_inv_mul_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by field_simp)) test

theorem relVal_graph_smul_le (hT : T.DegGE (-(h * exp x))) (Q : Set ℕ) {c w : ℝ≥0} (pos : 0 < w) (hc : w⁻¹ ≤ c)
    (hw : avg x a L (Q.indicator 1) ≤ w) :
    w * relVal (G.tensor.left T) (graph (c • bary P θ x a L S)) ≤ val T * (w - avg x a L (Q.indicator 1)) +
      avg x a L (Q.indicator fun p => relAt P p (θ * exp (x - log p)) T (S p)) + h / (θ * L) := by
  classical
  let S' (p : ℕ) := if p ∈ Q then S p else ⊥
  have below : w⁻¹ • bary P θ x a L S' ≤ c • bary P θ x a L S :=
    (smul_le_smul_left (bary_nonneg hθ) (inv_pos.2 pos) hc).trans
      (smul_le_smul_of_le _ (bary_mono hθ fun p => by by_cases hp : p ∈ Q <;> simp [S', hp]))
  have bound : bary P θ x a L S' ≤ .const w := (bary_le_const hθ hL fun p => by
    by_cases hp : p ∈ Q <;> simp [S', hp, indicator_le_one, indicator_bot, const_zero]).trans (Pairing.const_mono hw)
  have le := relVal_mono (le_refl (G.tensor.left T)) (graph_mono below)
  rw [relVal_left_graph_eq (y := w⁻¹ • _) ((RealFiltration.smul_zero _).ge.trans (smul_le_smul_of_le _ (bary_nonneg hθ)))
    ((smul_le_smul_of_le _ bound).trans (by rw [RealFiltration.smul_const]; simp [pos.ne'])),
    RealFiltration.inner_comm, RealFiltration.inner_smul_left, RealFiltration.inner_comm] at le
  replace le := mul_le_mul_of_nonneg_left le w.coe_nonneg
  rw [mul_sub, NNReal.coe_inv, mul_inv_cancel_left₀ (by positivity)] at le
  have sum : val T * avg x a L (Q.indicator 1) ≤ avg x a L (fun p => val T - relAt P p (θ * exp (x - log p)) T (S' p)) +
      avg x a L (Q.indicator fun p => relAt P p (θ * exp (x - log p)) T (S p)) := by
    rw [← avg_mul, ← avg_add]
    refine avg_mono hL fun p _ => ?_
    by_cases hp : p ∈ Q
    · simp [S', hp]
    · simpa [S', hp, relVal, CompleteMetricLattice.val_bot] using
        relAt_le_relVal (P := P) (p := p) (t := θ * exp (x - log p)) (S := T) (T := ⊥)
  linarith [le_inner_bary (P := P) (a := a) (S := S') hθ hL hT]

theorem relVal_graph_le (hT : T.DegGE (-(h * exp x))) : relVal (G.tensor.left T) (graph (bary P θ x a L S)) ≤
    avg x a L (fun p => relAt P p (θ * exp (x - log p)) T (S p)) + h / (θ * L) + |weight x a L - 1| := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ≥0, (w : ℝ) = max 1 (weight x a L) := ⟨⟨_, by positivity⟩, rfl⟩
  have one : (1 : ℝ) ≤ w := hw ▸ le_max_left ..
  have eq : avg x a L ((univ : Set ℕ).indicator 1) = weight x a L := by rw [indicator_univ]; rfl
  have le := relVal_graph_smul_le (P := P) (a := a) (S := S) hθ hL hT univ (c := 1) (w := w) (one_pos.trans_le one)
    (inv_le_one_of_one_le₀ one) (by rw [eq, hw]; exact le_max_right ..)
  rw [eq, RealFiltration.one_smul, indicator_univ] at le
  have gap : w - weight x a L ∈ Icc 0 |weight x a L - 1| := by rw [hw, mem_Icc]; grind
  nlinarith [relVal_nonneg (G.tensor.left T) (graph (bary P θ x a L S)), gap.1, gap.2,
    (val_mono (le_top (a := T))).trans val_top_ground.le]

theorem val_graph_le : val (graph (bary P θ x a L S)) ≤ avg x a L fun p => val (S p) :=
  (val_graph_le_mean (bary_nonneg hθ)).trans (mean_bary hθ hL).le

theorem of_congruent {A : G.Sub} (w : |weight x a L - 1| ≤ e ∧ weight x a L ≤ 2)
    (near : ∀ p ∈ primes x a L, distAt P p (θ * exp (x - log p)) (S p) A ≤ e) :
    val (graph (bary P θ x a L S)) ≤ val A + 3 * e ∧ ∀ (T : G.Sub) (h : ℝ), T.DegGE (-(h * exp x)) →
      relVal (G.tensor.left T) (graph (bary P θ x a L S)) ≤ relVal T A + h / (θ * L) + 4 * e := by
  have he := (abs_nonneg _).trans w.1
  have key {f : ℕ → ℝ} {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) (le : ∀ p ∈ primes x a L, f p ≤ b + e) :
      avg x a L f ≤ b + 3 * e := by nlinarith [avg_le hL le, (abs_le.1 w.1).2, w.2]
  refine ⟨(val_graph_le hθ hL).trans (key (CompleteMetricLattice.val_nonneg _) ((val_mono le_top).trans val_top_ground.le)
    fun p hp => ?_), fun T h hT => (relVal_graph_le hθ hL hT).trans ?_⟩
  · linarith [(abs_le.1 ((abs_val_sub_le_distAt (mem_primes.1 hp).1 (by positivity)).trans (near p hp))).2]
  · linarith [w.1, key (relVal_nonneg T A) (relVal_le_one_ground ..) fun p hp =>
      (relAt_triangle T A (S p)).trans (add_le_add relAt_le_relVal (relAt_le_distAt'.trans (near p hp)))]

end FontaineMazurTheory.Monodromy.Bary
