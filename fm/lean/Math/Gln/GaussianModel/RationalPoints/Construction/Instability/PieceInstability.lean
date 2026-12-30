import Gln.GaussianModel.RationalPoints.Construction.Instability.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.SlopeInstability
open MeasureTheory Set Filter Topology
open GaussianFoundations.Flag hiding Chain
open scoped NNReal ENNReal

theorem integrates_interval {f : ℝ → ℝ} (c : Continuous f) (l : ℝ) :
    Integrates (fun u => (if u ≤ l then f u else 0) - if u ≤ 0 then f u else 0) (∫ u in 0..l, f u) := by
  have H {a b : ℝ} (h : a ≤ b) : Integrates (fun u => (if u ≤ b then f u else 0) - if u ≤ a then f u else 0) (∫ u in a..b, f u) :=
    Integrates.congr (f := (Ioc a b).indicator f) ⟨c.integrableOn_Ioc.integrable_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc⟩
      (fun u => by simp only [indicator_apply, mem_Ioc]; grind) (intervalIntegral.integral_of_le h).symm
  obtain h | h := le_total 0 l
  exacts [H h, ((H h).mul (-1)).congr (fun _ => by ring) (by rw [intervalIntegral.integral_symm]; ring)]

theorem integrates_affine (l p r : ℝ) :
    Integrates (fun u => (if u ≤ l then p - u * r else 0) - if u ≤ 0 then p - u * r else 0) (l * p - l ^ 2 * r / 2) :=
  (integrates_interval (f := fun u => p - u * r) (by fun_prop) l).congr (fun _ => rfl) <| by
    rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) ..)]; simp; ring

theorem _root_.GaussianFoundations.Flag.Integrates.ofReal_le {f : ℝ → ℝ} {v} (h : Integrates f v) : .ofReal v ≤ ∫⁻ u, .ofReal (f u) := by
  refine (ENNReal.ofReal_le_ofReal (h.eq ▸ integral_mono h.1 h.1.pos_part fun _ => le_max_left ..)).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal h.1.pos_part (.of_forall fun _ => le_max_right ..)]; simp

theorem _root_.GaussianFoundations.Flag.Integrates.lintegral {f : ℝ → ℝ} {v} (h : Integrates f v) (p : ∀ u, 0 ≤ f u) : ∫⁻ u, .ofReal (f u) = .ofReal v := by
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 (.of_forall p), h.eq]

variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (C : α → Prop) (d : α → ℝ)

def tilt (u : ℝ) (x : α) : ℝ := d x - u * rk x

def gain (a b : α) (v : ℝ) : ℝ≥0∞ := ⨆ (x) (_ : C x ∧ a ≤ x ∧ x ≤ b), .ofReal (d x - v)

def tail (a b : α) (u : ℝ) : ℝ≥0∞ := gain C (tilt d u) a b (tilt d u (if u ≤ 0 then b else a))

def pieceInstability (a b : α) : ℝ≥0∞ := 2 * ∫⁻ u, gain C (tilt d u) a b (max (tilt d u a) (tilt d u b))

variable {C d} {d' : α → ℝ} {a b c x : α} {u v w : ℝ}

section
omit [BoundedOrder α] [RankLattice α]

theorem le_gain (h : C x) (l : a ≤ x) (l' : x ≤ b) (e : w ≤ d x - v) : .ofReal w ≤ gain C d a b v :=
  le_iSup₂_of_le x ⟨h, l, l'⟩ (ENNReal.ofReal_le_ofReal e)

theorem gain_le {K} (h : ∀ x, C x → a ≤ x → x ≤ b → .ofReal (d x - v) ≤ K) : gain C d a b v ≤ K := iSup₂_le fun x m => h x m.1 m.2.1 m.2.2

theorem ofReal_le_add {p q r : ℝ} {A B : ℝ≥0∞} (h : .ofReal p ≤ A) (k : .ofReal q ≤ B) (l : r ≤ p + q) : .ofReal r ≤ A + B :=
  (ENNReal.ofReal_le_ofReal l).trans (ENNReal.ofReal_add_le.trans (add_le_add h k))

theorem gain_eq_add (h : C x) (l : a ≤ x) (l' : x ≤ b) (e : v ≤ d x) : gain C d a b v = gain C d a b (d x) + .ofReal (d x - v) := by
  refine le_antisymm (gain_le fun y p q r => ofReal_le_add (le_gain p q r le_rfl) le_rfl (by linarith)) ?_
  rw [gain, ENNReal.biSup_add' ⟨x, h, l, l'⟩]
  refine iSup₂_le fun y m => ?_
  obtain k | k := le_total (d y) (d x)
  · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_add]; exact le_gain h l l' le_rfl
  · rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; exact le_gain m.1 m.2.1 m.2.2 (by linarith)

end

theorem above_eq_gain : above C d a b u = gain C (tilt d u) a b (tilt d u a) := by unfold above gain tilt; congr! 4; ring
theorem below_eq_gain : below C d a b u = gain C (tilt d u) a b (tilt d u b) := by unfold below gain tilt; congr! 4; ring

theorem tail_eq : tail C d a b u = if u ≤ 0 then below C d a b u else above C d a b u := by
  rw [tail, above_eq_gain, below_eq_gain]; split_ifs <;> rfl

theorem antitone_above : Antitone (above C d a b) := fun _ _ l => iSup₂_mono fun _ m => by
  have := sub_nonneg.2 (rk_mono m.2.1); gcongr

theorem monotone_below : Monotone (below C d a b) := fun _ _ l => iSup₂_mono fun _ m => by
  have := sub_nonneg.2 (rk_mono m.2.2); gcongr

@[fun_prop] theorem measurable_tail : Measurable (tail C d a b) := by
  rw [show tail C d a b = _ from funext fun _ => tail_eq]; exact .ite measurableSet_Iic monotone_below.measurable antitone_above.measurable

theorem pieceMeanSquareSlope_eq : pieceMeanSquareSlope C d a b = 2 * ∫⁻ u, tail C d a b u := by
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi, pieceMeanSquareSlope]
  congr 2
  exacts [setLIntegral_congr_fun measurableSet_Ioi fun u m => by rw [tail_eq, ite_eq_right (not_le.2 m)],
    setLIntegral_congr_fun measurableSet_Iic fun u (m : u ≤ 0) => by rw [tail_eq, ite_eq_left m]]

@[simp] theorem tail_self : tail C d a a u = 0 := nonpos_iff_eq_zero.1 (gain_le fun x _ l k => by simp [le_antisymm k l])
@[simp] theorem pieceMeanSquareSlope_self : pieceMeanSquareSlope C d a a = 0 := by simp [pieceMeanSquareSlope_eq]

@[simp] theorem tilt_tilt : tilt (tilt d v) u = tilt d (u + v) := by ext; simp only [tilt]; ring
@[simp] theorem tilt_zero : tilt d 0 = d := by ext; simp [tilt]

@[simp] theorem pieceInstability_tilt : pieceInstability C (tilt d v) a b = pieceInstability C d a b := by
  simp only [pieceInstability, tilt_tilt]
  rw [lintegral_add_right_eq_self fun u => gain C (tilt d u) a b (max (tilt d u a) (tilt d u b))]

theorem rank_mul_slope (d : α → ℝ) (l : a ≤ b) : (rk b - rk a) * ((d b - d a) / (rk b - rk a)) = d b - d a := by
  obtain rfl | l := l.eq_or_lt
  exacts [by simp, mul_div_cancel₀ _ (sub_pos.2 (rk_strictMono l)).ne']

theorem pieceMeanSquareSlope_eq_add (ha : C a) (hb : C b) (l : a ≤ b) {g : ℝ} (e : (rk b - rk a) * g = d b - d a) :
    pieceMeanSquareSlope C d a b = pieceInstability C d a b + .ofReal ((rk b - rk a) * g ^ 2) := by
  have r := sub_nonneg.2 (rk_mono l)
  have t u : tilt d u b = tilt d u a + (rk b - rk a) * (g - u) := by simp only [tilt]; linarith
  have le u : tilt d u (if u ≤ 0 then b else a) ≤ max (tilt d u a) (tilt d u b) := by split_ifs <;> simp
  have I : Integrates (fun u => max (tilt d u a) (tilt d u b) - tilt d u (if u ≤ 0 then b else a)) ((rk b - rk a) * g ^ 2 / 2) :=
    (integrates_affine g ((rk b - rk a) * g) (rk b - rk a)).congr (fun u => by
      by_cases k : u ≤ g
      · rw [max_eq_right (by rw [t]; nlinarith)]; split_ifs <;> linarith [t u]
      · rw [max_eq_left (by rw [t]; nlinarith)]; split_ifs <;> linarith [t u]) (by ring)
  have T u : tail C d a b u = gain C (tilt d u) a b (max (tilt d u a) (tilt d u b)) +
      .ofReal (max (tilt d u a) (tilt d u b) - tilt d u (if u ≤ 0 then b else a)) := by
    have := le u
    obtain k | k := max_choice (tilt d u a) (tilt d u b) <;> rw [k] at this ⊢
    exacts [gain_eq_add ha le_rfl l this, gain_eq_add hb l le_rfl this]
  simp only [pieceMeanSquareSlope_eq, T]
  rw [lintegral_add_right' _ I.1.aemeasurable.ennreal_ofReal, I.lintegral fun u => sub_nonneg.2 (le u), mul_add, pieceInstability]
  congr 1
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]; congr 1; ring

theorem pieceInstability_eq (ha : C a) (hb : C b) (l : a ≤ b) {g : ℝ} (e : (rk b - rk a) * g = d b - d a) :
    pieceInstability C d a b = pieceMeanSquareSlope C (tilt d g) a b := by
  rw [pieceMeanSquareSlope_eq_add ha hb l (g := 0) (by simp only [tilt]; linarith)]; simp

@[simp] theorem pieceMeanSquareSlope_zero : pieceMeanSquareSlope C (fun _ => 0) a b = 0 := by
  have this u : tail C (fun _ => 0) a b u = 0 := nonpos_iff_eq_zero.1 <| gain_le fun x _ l k => (ENNReal.ofReal_of_nonpos <| by
    simp only [tilt]; split_ifs <;> nlinarith [rk_mono l, rk_mono k]).le
  simp [pieceMeanSquareSlope_eq, this]

theorem pieceMeanSquareSlope_mul {t : ℝ} (p : 0 ≤ t) : pieceMeanSquareSlope C (fun x => t * d x) a b = .ofReal (t ^ 2) * pieceMeanSquareSlope C d a b := by
  obtain rfl | q := p.eq_or_lt
  · simp
  have e u : tail C (fun x => t * d x) a b u = .ofReal t * tail C d a b (t⁻¹ * u) := by
    have : t⁻¹ * u ≤ 0 ↔ u ≤ 0 := by rw [inv_mul_le_iff₀ q, mul_zero]
    simp only [tail, gain, ENNReal.mul_iSup, ← ENNReal.ofReal_mul p, this, tilt]
    congr! 4; field_simp
  simp only [pieceMeanSquareSlope_eq, e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_map measurable_tail (measurable_const_mul t⁻¹),
    Real.map_volume_mul_left (inv_ne_zero q.ne'), lintegral_smul_measure, inv_inv, abs_of_pos q, ENNReal.ofReal_pow p, smul_eq_mul]
  ring

theorem pieceMeanSquareSlope_convex {s t : ℝ} (p : 0 ≤ s) (q : 0 ≤ t) (e : s + t = 1) :
    pieceMeanSquareSlope C (fun x => s * d x + t * d' x) a b ≤ .ofReal s * pieceMeanSquareSlope C d a b + .ofReal t * pieceMeanSquareSlope C d' a b := by
  simp only [pieceMeanSquareSlope_eq, mul_left_comm _ (2 : ℝ≥0∞), ← mul_add]
  rw [← lintegral_const_mul (.ofReal s) measurable_tail, ← lintegral_const_mul (.ofReal t) measurable_tail, ← lintegral_add_left (by fun_prop)]
  gcongr with u
  refine gain_le fun x h l k => ofReal_le_add ((ENNReal.ofReal_mul p).trans_le (mul_le_mul_right (le_gain h l k le_rfl) _))
    ((ENNReal.ofReal_mul q).trans_le (mul_le_mul_right (le_gain h l k le_rfl) _)) ?_
  obtain rfl := eq_sub_of_add_eq e
  simp only [tilt]; linarith

theorem pieceMeanSquareSlope_le_liminf {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] {f : ι → α → ℝ} (h : ∀ x, Tendsto (f · x) l (𝓝 (d x))) :
    pieceMeanSquareSlope C d a b ≤ liminf (fun i => pieceMeanSquareSlope C (f i) a b) l := by
  simp only [pieceMeanSquareSlope_eq, ← lintegral_const_mul _ measurable_tail]
  refine le_trans (lintegral_mono fun u => ?_) (lintegral_liminf_le fun _ => by fun_prop)
  rw [tail, gain]; simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun x m => (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (((h x).sub_const _).sub ((h _).sub_const _))) (.inr (by simp))).liminf_eq.ge.trans ?_
  exact liminf_le_liminf (.of_forall fun i => mul_le_mul_right (le_gain (d := tilt (f i) u) m.1 m.2.1 m.2.2 le_rfl) _)

namespace IsDegree
variable (h : IsDegree C d)
include h

protected theorem tilt (u : ℝ) : IsDegree C (tilt d u) where
  isLat := h.isLat
  bot := by simp [tilt, h.bot, rk_bot]
  super {a b} p q := by simp only [tilt]; linear_combination h.super p q + u * rk_sup_add_inf a b
  bdd := let ⟨K, k⟩ := h.bdd; ⟨K + |u| * rk (⊤ : α), fun a p => by
    simp only [tilt]; nlinarith [k a p, neg_abs_le u, abs_nonneg u, rk_nonneg a, rk_le_top a]⟩

theorem tail_le_add (hb : C b) (l : a ≤ b) (l' : b ≤ c) (u : ℝ) : tail C d a c u ≤ tail C d a b u + tail C d b c u :=
  gain_le fun x p k k' => ofReal_le_add (le_gain (h.isLat.inf p hb) (le_inf k l) inf_le_right le_rfl)
    (le_gain (h.isLat.sup p hb) le_sup_right (sup_le k' l') le_rfl) (by have := (h.tilt u).super p hb; split_ifs <;> linarith)

theorem pieceMeanSquareSlope_le_add (hb : C b) (l : a ≤ b) (l' : b ≤ c) : pieceMeanSquareSlope C d a c ≤ pieceMeanSquareSlope C d a b + pieceMeanSquareSlope C d b c := by
  simp only [pieceMeanSquareSlope_eq, ← mul_add, ← lintegral_add_left measurable_tail]
  gcongr with u; exact h.tail_le_add hb l l' u

end IsDegree

theorem exists_cut {l : ℕ → ℝ} (anti : Antitone l) (N : ℕ) (u : ℝ) : ∃ k ≤ N, ∀ i < N, u ≤ l i ↔ i < k := by
  induction N with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ N ih =>
    obtain ⟨k, p, q⟩ := ih
    by_cases h : u ≤ l N
    exacts [⟨N + 1, le_rfl, fun i m => iff_of_true (h.trans (anti (by omega))) m⟩, ⟨k, by omega, by grind⟩]

theorem sum_cut {l : ℕ → ℝ} {N k : ℕ} (le : k ≤ N) (h : ∀ i < N, u ≤ l i ↔ i < k) (f : ℕ → ℝ) :
    ∑ i ∈ .range N, (if u ≤ l i then f (i + 1) - f i else 0) = f k - f 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_range_sub]; congr 1; ext; grind

variable (d) in
def score (t : ℕ → α) (l : ℕ → ℝ) (N : ℕ) : ℝ := ∑ i ∈ .range N, (2 * l i * (d (t (i + 1)) - d (t i)) - l i ^ 2 * (rk (t (i + 1)) - rk (t i)))

theorem integrates_tilt_sub_tilt (t : ℕ → α) {l : ℕ → ℝ} {N : ℕ} {k : ℝ → ℕ} (le : ∀ u, k u ≤ N) (h : ∀ u, ∀ i < N, u ≤ l i ↔ i < k u) :
    Integrates (fun u => tilt d u (t (k u)) - tilt d u (if u ≤ 0 then t N else t 0)) (score d t l N / 2) := by
  refine (Integrates.sum (.range N) fun i => integrates_affine (l i) (d (t (i + 1)) - d (t i)) (rk (t (i + 1)) - rk (t i))).congr (fun u => ?_) ?_
  · have e i : d (t (i + 1)) - d (t i) - u * (rk (t (i + 1)) - rk (t i)) = tilt d u (t (i + 1)) - tilt d u (t i) := by simp only [tilt]; ring
    simp only [e]
    rw [Finset.sum_sub_distrib, sum_cut (le u) (h u) fun i => tilt d u (t i)]
    split_ifs
    exacts [by rw [Finset.sum_range_sub fun i => tilt d u (t i)]; ring, by simp]
  · rw [score, Finset.sum_div]; congr! 1; ring

theorem le_pieceMeanSquareSlope {f : ℝ → ℝ} (h : Integrates f (v / 2)) (k : ∀ u, .ofReal (f u) ≤ tail C d a b u) : .ofReal v ≤ pieceMeanSquareSlope C d a b := by
  rw [pieceMeanSquareSlope_eq, two_mul]
  have := h.ofReal_le.trans (lintegral_mono k)
  exact ofReal_le_add this this (by linarith)

theorem ofReal_score_le_pieceMeanSquareSlope {t : ℕ → α} {l : ℕ → ℝ} (mono : Monotone t) (mem : ∀ i, C (t i)) (anti : Antitone l) (N : ℕ) :
    .ofReal (score d t l N) ≤ pieceMeanSquareSlope C d (t 0) (t N) := by
  choose k le h using exists_cut anti N
  exact le_pieceMeanSquareSlope (integrates_tilt_sub_tilt t le h) fun u => le_gain (mem _) (mono (Nat.zero_le _)) (mono (le u)) le_rfl

end GaussianFoundations.Points.Construction.SlopeInstability
