import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.RiemannRoch

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U : Type} (ι : Type) [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [Finite ι] {a δ μ : ℝ} {P : Piece c U} {g : Form U}

namespace Piece

def error (P : Piece c U) (a : ℝ) (x v : U) : ℝ := (a + 2) * P.defect v + P.square v + P.square x

theorem top_h0_nonneg (P : Piece c U) (x s) : 0 ≤ P.h0 x (P.bot : L.Sub ι) P.top s := P.fin_bot.h0_nonneg P.fin_top P.bot_le_top ..
theorem top_h1_nonneg (P : Piece c U) (x s) : 0 ≤ P.h1 x (P.bot : L.Sub ι) P.top s := P.fin_bot.h1_nonneg P.fin_top P.bot_le_top ..

theorem IsChern.ht_top (e : P.IsChern P.form) (x) : P.ht x (P.top : L.Sub ι) = 0 := by
  rw [P.fin_hi.ht_pow]
  have := e x
  have u : (P.bot : L.Sub Unit) = P.lo := by ext; simp [Unique.forall_iff]
  simp only [Piece.ht, Piece.rk, size, u] at this ⊢
  exact mul_eq_zero_of_right _ (by linarith)

namespace Moderate
variable (m : P.Moderate) (x v : U)
include m

theorem sum_pow_le (p : 0 ≤ μ) (N) : ∑ i ∈ range N,
    μ * (P.h0 x (P.bot : L.Sub ι) P.top (-((i + 1) * μ)) + P.h1 x (P.bot : L.Sub ι) P.top ((i + 1) * μ)) ≤ Nat.card ι * P.square x := by
  grw [← m.sum_le x p N, mul_sum]
  exact sum_le_sum fun i _ => by rw [P.fin_lo.h0_pow P.fin_hi P.lo_le_hi, P.fin_lo.h1_pow P.fin_hi P.lo_le_hi]; linarith

theorem sum_h0_le {s : ℕ → ℝ} (l : ∀ i, s i ≤ -(i + 1)) (N) : ∑ i ∈ range N, P.h0 x (P.bot : L.Sub ι) P.top (s i) ≤ Nat.card ι * P.square x :=
  le_trans (sum_le_sum fun i _ => by
    rw [one_mul, mul_one]; exact le_add_of_le_of_nonneg (P.fin_bot.h0_mono P.fin_top P.bot_le_top x (l i)) (P.top_h1_nonneg ..)) (m.sum_pow_le ι x zero_le_one N)

theorem sum_h1_le {s : ℕ → ℝ} (l : ∀ i : ℕ, i + 1 ≤ s i) (N) : ∑ i ∈ range N, P.h1 x (P.bot : L.Sub ι) P.top (s i) ≤ Nat.card ι * P.square x :=
  le_trans (sum_le_sum fun i _ => by
    rw [one_mul, mul_one]; exact le_add_of_nonneg_of_le (P.top_h0_nonneg ..) (P.fin_bot.h1_anti P.fin_top P.bot_le_top x (l i))) (m.sum_pow_le ι x zero_le_one N)

variable [FiniteDimensional ℝ U]

theorem quot_symm_le (e : P.IsChern P.form) (t) (l : 0 ≤ μ) (N : ℕ) (p : 0 < δ) :
    let T (x s) := P.h0 x (P.bot : L.Sub ι) P.top (-s) + P.h1 x (P.bot : L.Sub ι) P.top s
    ∀ᶠ b in P.poles, P.quot ι x v t b (N * μ) - P.quot ι x v t b (-(N * μ)) + (N + 1) * μ * T x (N * μ) ≤
      μ * T x 0 + ∑ i ∈ range N, μ * T v ((i + 1) * μ) + ∑ i ∈ range N, μ * T x ((i + 1) * μ) + δ := by
  have h (x s) : P.h1 x (P.bot : L.Sub ι) P.top s = P.h0 x (P.bot : L.Sub ι) P.top s - s * P.rk (P.top : L.Sub ι) := by
    have := (P.has_bot (ι := ι)).h0_sub_h1 P.has_top x s
    rw [e.ht_top ι, P.ht_bot, P.rk_bot] at this; linarith
  intro T
  induction N generalizing δ with
  | zero => simp [p.le]
  | succ N k =>
    have q : 0 < δ / 3 := by positivity
    filter_upwards [k q, m.quot_sub_le ι x v t ((N + 1) * μ) ((N + 1) * μ) l q, m.quot_sub_le ι x v t (-(N * μ)) (-((N + 1) * μ)) l q] with b k u d
    rw [show (N + 1) * μ - μ = N * μ by ring] at u
    rw [show -(N * μ) - μ = -((N + 1) * μ) by ring] at d
    simp only [sum_range_succ, Nat.cast_succ, T, h] at k ⊢
    linear_combination k + u + d

theorem le_disc (e : P.IsChern P.form) : -(4 * Nat.card ι * (P.square x + P.square v)) ≤ P.disc ι x v P.form := by
  refine le_of_forall_pos_le_add fun δ p => ?_
  have q : 0 < δ / 4 := by positivity
  obtain ⟨N, n, small⟩ := ((eventually_ne_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (Nat.card ι * P.defect x)).eventually_le_const q)).exists
  have l : 0 ≤ (N : ℝ)⁻¹ := by positivity
  set t := -P.form.kappa x v
  have low := m.le_quot ι x v t e (a := 1) (s := 1) (fun N => sum_add_distrib.trans_le
    (add_le_add (m.sum_h1_le ι v (fun _ => le_rfl) N) (m.sum_h1_le ι x (fun _ => by linarith) N))) q
  have high := m.quot_le ι x v t (a := -1) (s := 1) (fun N => sum_add_distrib.trans_le
    (add_le_add (m.sum_h0_le ι v (fun _ => le_rfl) N) (m.sum_h0_le ι x (fun _ => by linarith) N))) q
  obtain ⟨b, low, high, k⟩ := (low.and (high.and (m.quot_symm_le ι x v e t l N q))).exists
  have one := m.sum_pow_le ι x zero_le_one 1
  simp only [mul_inv_cancel₀ (Nat.cast_ne_zero.2 n : (N : ℝ) ≠ 0), add_mul (N : ℝ), neg_zero, ← P.defect_pow] at k
  simp only [euler, t, e.ht_top ι, sub_self, neg_add_cancel, norm_zero] at low
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_add, one_mul] at one
  rw [div_eq_mul_inv] at small
  have s (x) := mul_nonneg (Nat.card ι).cast_nonneg (P.square_nonneg x)
  linarith [m.sum_pow_le ι x l N, m.sum_pow_le ι v l N, s x, s v, mul_nonneg l (add_nonneg (P.top_h0_nonneg ι x (-1)) (P.top_h1_nonneg ι x 1))]

end Moderate
end Piece

variable [FiniteDimensional ℝ U]

theorem Spot.centredSectionsH0_le (σ : Spot c U) (m : σ.P.Moderate) (e : σ.w = σ.width a) (l : 0 ≤ a) (v t) : σ.centredSectionsH0 ι v t 0 ≤ Nat.card ι * σ.P.error a σ.x v := by
  have h := σ.centredSectionsH0_le_of_sum_le ι v t m e (s := fun i => (i - ⌈a⌉₊ : ℕ)) (B := Nat.card ι * σ.P.error a σ.x v) (fun i j h => Nat.cast_le.2 (by omega)) ?_
  · simpa using h
  filter_upwards [eventually_gt_atTop ⌈a⌉₊] with N n
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_lt n
  rw [add_assoc, sum_range_add, sum_congr rfl (g := fun _ => σ.P.h0 v (σ.P.bot : L.Sub ι) σ.P.top 0) fun i n => by
    simp [Nat.sub_eq_zero_of_le (mem_range.1 n).le, Nat.sub_eq_zero_of_le (mem_range.1 n)]]
  simp only [add_assoc ⌈a⌉₊, add_tsub_cancel_left, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [sum_range_succ']
  have h₁ := m.sum_h0_le ι v (s := fun i => -((i + 1 : ℕ) : ℝ)) (by simp) N
  have h₂ := m.sum_h0_le ι σ.x (s := fun i => a - (⌈a⌉₊ + i + 1)) (fun _ => by linarith [Nat.le_ceil a]) (N + 1)
  have h₃ := mul_le_mul (by linarith [Nat.ceil_lt_add_one l] : (⌈a⌉₊ + 1 : ℝ) ≤ a + 2)
    ((le_add_of_nonneg_right (σ.P.top_h1_nonneg ι v 0)).trans (σ.P.defect_pow v).ge) (σ.P.top_h0_nonneg ι v 0) (by positivity)
  simp only [Piece.error, Nat.cast_zero, neg_zero]
  linarith

theorem Piece.Moderate.centredSectionsH1_le (m : P.Moderate) (e : P.IsChern g) (l : 0 ≤ a) (x v t) (p : 0 < δ) : ∃ r, ∀ σ : Spot c U, σ.P = P → σ.x = x →
    r ≤ σ.pole.order → σ.w = σ.width a → σ.centredSectionsH1 ι v t 0 ≤ 2 * Nat.card ι * P.error a x v - P.euler ι x v t g + δ := by
  have low := m.le_quot ι x v t e (a := a) (s := 0) (B := Nat.card ι * P.square v + P.h1 v (P.bot : L.Sub ι) P.top 0 + Nat.card ι * P.square x)
    (fun N => sum_add_distrib.trans_le (add_le_add ?_ (m.sum_h1_le ι x (fun _ => by linarith) N))) (half_pos p)
  · obtain ⟨r, k⟩ := eventually_atTop.1 (eventually_comap.1 (eventually_inf_principal.1 (low.and (m.quot_le_sec ι x v t a (half_pos p)))))
    refine ⟨r, ?_⟩
    rintro σ rfl rfl o w
    obtain ⟨k₁, k₂⟩ := k _ o σ.pole rfl ⟨_, σ.subset, σ.on_lo, σ.on_hi, σ.pole_off⟩
    have h := σ.centredSectionsH0_le ι m w l v t
    have d := σ.P.defect_pow (ι := ι) v
    unfold Piece.error at h ⊢
    linarith [k₂ σ rfl rfl rfl w, mul_le_mul_of_nonneg_left (σ.P.ht_top_le (ι := ι) v) l, σ.P.top_h0_nonneg ι v 0, σ.P.top_h1_nonneg ι v 0]
  · refine (sum_le_sum_of_subset_of_nonneg (range_mono N.le_succ) fun _ _ _ => P.top_h1_nonneg ..).trans ?_
    rw [sum_range_succ']
    exact add_le_add (m.sum_h1_le ι v (by simp) N) (by simp)

end GaussianFoundations.Points.Construction.Flat
