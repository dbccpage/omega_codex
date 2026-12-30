import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields

noncomputable section

namespace SteinbergForms.Deform.Shell

open SteinbergRankThree.Half Filter Topology IsUltrametricDist
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal

theorem periodic_all {n : ℕ} (p : 0 < n) {P : ℤ → Prop} (h : ∀ k, P (k + n) ↔ P k) (a : ∀ j : Fin n, P j) (k) : P k := by
  obtain ⟨j, ⟨l, u⟩, e⟩ := Function.Periodic.exists_mem_Ico₀ (f := P) (c := n) (fun k => propext (h k)) (by omega) k
  lift j to ℕ using l; exact e ▸ a ⟨j, by omega⟩

theorem le_of_steps {g : ℤ → ℝ} {a b : ℤ} (l : a ≤ b) (h : ∀ i, a ≤ i → i < b → g i ≤ g (i + 1)) : g a ≤ g b := by
  induction b, l using Int.leInduction with
  | base => rfl
  | succ b l k => exact (k fun i x y => h i x (by omega)).trans (h b l (by omega))

theorem lt_of_steps {g : ℤ → ℝ} {a b : ℤ} (l : a < b) (h : ∀ i, a ≤ i → g i < g (i + 1)) : g a < g b :=
  (h a le_rfl).trans_le (le_of_steps l fun i x _ => (h i (by omega)).le)

theorem gt_of_steps {g : ℤ → ℝ} {a b : ℤ} (l : a < b) (h : ∀ i < b, g (i + 1) < g i) : g b < g a :=
  (neg_le_neg_iff.1 (le_of_steps (g := fun i => -g i) l fun i _ x => neg_le_neg (h i x).le)).trans_lt (h a l)

variable [SteinbergRankThree.Datum] {x y : Cl} {u v : ℝ} {B : ℝ≥0}

theorem two_le : (2 : ℝ) ≤ ℓ := mod_cast (Fact.out : Nat.Prime ℓ).two_le

theorem one_lt : (1 : ℝ) < ℓ := one_lt_two.trans_le two_le

theorem pos : (0 : ℝ) < ℓ := one_pos.trans one_lt

theorem add_lt (a : ‖x‖₊ < B) (b : ‖y‖₊ < B) : ‖x + y‖₊ < B := (nnnorm_add_le_max ..).trans_lt (max_lt a b)

theorem add_le (a : ‖x‖₊ ≤ B) (b : ‖y‖₊ ≤ B) : ‖x + y‖₊ ≤ B := (nnnorm_add_le_max ..).trans (max_le a b)

theorem sub_lt (a : ‖x‖₊ < B) (b : ‖y‖₊ < B) : ‖x - y‖₊ < B := sub_eq_add_neg x y ▸ add_lt a (by simpa)

theorem sub_le (a : ‖x‖₊ ≤ B) (b : ‖y‖₊ ≤ B) : ‖x - y‖₊ ≤ B := sub_eq_add_neg x y ▸ add_le a (by simpa)

theorem lt_congr (h : ‖x - y‖₊ < B) : ‖x‖₊ < B ↔ ‖y‖₊ < B := ⟨fun a => by simpa using sub_lt a h, fun a => by simpa using add_lt h a⟩

theorem le_congr (h : ‖x - y‖₊ ≤ B) : ‖x‖₊ ≤ B ↔ ‖y‖₊ ≤ B := ⟨fun a => by simpa using sub_le a h, fun a => by simpa using add_le h a⟩

theorem eq_of_sub_lt (h : ‖x - y‖₊ < B) (e : ‖y‖₊ = B) : ‖x‖₊ = B := ((le_congr h.le).2 e.le).eq_of_not_lt (mt (lt_congr h).1 e.not_lt)

theorem sum_lt {α : Type*} {s : Finset α} {f : α → Cl} (p : 0 < B) (h : ∀ i ∈ s, ‖f i‖₊ < B) : ‖∑ i ∈ s, f i‖₊ < B :=
  Finset.sum_induction f (‖·‖₊ < B) (fun _ _ => add_lt) (by simpa) h

@[irreducible] def lev (v : ℝ) : ℝ≥0 := (ℓ : ℝ≥0) ^ (-v)

@[simp] theorem lev_pos : 0 < lev v := by rw [lev]; exact NNReal.rpow_pos ell_pos

@[simp] theorem lev_ne_zero : lev v ≠ 0 := lev_pos.ne'

@[simp] theorem lev_le : lev u ≤ lev v ↔ v ≤ u := by simp [lev, ← NNReal.coe_le_coe, Real.rpow_le_rpow_left_iff one_lt]

@[simp] theorem lev_lt : lev u < lev v ↔ v < u := lt_iff_lt_of_le_iff_le lev_le

@[simp] theorem lev_inj : lev u = lev v ↔ u = v := by simp [le_antisymm_iff, and_comm]

@[simp] theorem lev_zero : lev 0 = 1 := by simp [lev]

theorem lev_lt_one : lev v < 1 ↔ 0 < v := lev_zero ▸ lev_lt

theorem lev_le_one : lev v ≤ 1 ↔ 0 ≤ v := lev_zero ▸ lev_le

theorem lev_add (u v) : lev (u + v) = lev u * lev v := by simp only [lev, neg_add, NNReal.rpow_add ell_pos.ne']

theorem lev_neg (v) : lev (-v) = (lev v)⁻¹ := by simp only [lev, NNReal.rpow_neg]

theorem lev_sub (u v) : lev (u - v) = lev u / lev v := by rw [sub_eq_add_neg, lev_add, lev_neg, div_eq_mul_inv]

theorem lev_rpow (u v) : lev v ^ u = lev (u * v) := by simp only [lev, ← NNReal.rpow_mul]; ring_nf

theorem lev_pow (k : ℕ) (v) : lev v ^ k = lev (k * v) := by simpa using lev_rpow k v

theorem lev_one : lev 1 = (ℓ : ℝ≥0)⁻¹ := by simp [lev, NNReal.rpow_neg]

theorem nnnorm_ell_zpow (k : ℤ) : ‖(ℓ : Cl) ^ k‖₊ = lev k := by simp [lev, NNReal.rpow_neg]

theorem nnnorm_ell_pow (k : ℕ) : ‖(ℓ : Cl) ^ k‖₊ = lev k := mod_cast nnnorm_ell_zpow k

theorem exists_lev (h : B ≠ 0) : ∃ v, B = lev v :=
  ⟨-Real.logb ℓ B, NNReal.eq (by simp [lev, Real.rpow_logb pos one_lt.ne' (NNReal.coe_pos.2 (pos_of_ne_zero h))])⟩

theorem lev_mul_le : lev u * B ≤ lev v ↔ B ≤ lev (v - u) := by rw [lev_sub, le_div_iff₀' lev_pos]

theorem lev_mul_lt : lev u * B < lev v ↔ B < lev (v - u) := by rw [lev_sub, lt_div_iff₀' lev_pos]

theorem tendsto_lev : Tendsto lev atTop (𝓝 0) := tendsto_order.2 ⟨by simp, fun B h => by
  obtain ⟨v, rfl⟩ := exists_lev h.ne'; simpa only [lev_lt] using eventually_gt_atTop v⟩

theorem exists_tight {n : ℕ} (p : 0 < n) {a : ℤ → ℝ≥0} {lo hi : ℤ → ℝ} (t : ℝ) (pa : ∀ k, a (k + n) = lev t * a k) (pl : ∀ k, lo (k + n) = lo k + t)
    (ph : ∀ k, hi (k + n) = hi k + t) (l : ∀ k, a k < lev (lo k)) (h : ¬∀ k, a k ≤ lev (hi k)) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, (∀ k, a k ≤ lev ((1 - θ) * lo k + θ * hi k)) ∧ ∃ k, a k = lev ((1 - θ) * lo k + θ * hi k) := by
  have e (j : {j : Fin n // lev (hi j) < a j}) : ∃ θ ∈ Set.Ioo (0 : ℝ) 1, a j = lev ((1 - θ) * lo j + θ * hi j) := by
    obtain ⟨v, e⟩ := exists_lev j.2.ne_bot
    have x := lev_lt.1 (e ▸ l j); have y := lev_lt.1 (e ▸ j.2)
    have z := sub_pos.2 (x.trans y)
    exact ⟨(v - lo j) / (hi j - lo j), ⟨div_pos (sub_pos.2 x) z, (div_lt_one z).2 (by linarith)⟩, by rw [e, lev_inj]; field_simp; ring⟩
  choose θ m e using e
  have : Nonempty {j : Fin n // lev (hi j) < a j} := by
    contrapose! h; exact periodic_all p (by simp [pa, ph, lev_mul_le]) fun j => not_lt.1 fun x => h.elim ⟨j, x⟩
  obtain ⟨i, k⟩ := Finite.exists_min θ
  refine ⟨θ i, m i, periodic_all p (fun k => by rw [pa, pl, ph, lev_mul_le]; ring_nf) fun j => ?_, _, e i⟩
  obtain ⟨x, y⟩ := m i
  by_cases! c : lev (hi j) < a j
  · rw [e ⟨j, c⟩, lev_le]; have := lev_lt.1 (c.trans (l j)); have := k ⟨j, c⟩; dsimp only; nlinarith
  · obtain z | z := le_total (lo j) (hi j)
    exacts [c.trans (lev_le.2 (by nlinarith)), (l j).le.trans (lev_le.2 (by nlinarith))]

def IsRoots (w : ℤ → Cl) : Prop := ∀ k, w (k + 1) = w k ^ ℓ

theorem exists_roots (x : Cl) (a : ℤ) : ∃ w, IsRoots w ∧ w a = x := by
  choose r h using fun x : Cl => IsAlgClosed.exists_pow_nat_eq x (Fact.out : Nat.Prime ℓ).pos
  refine ⟨fun k => r^[(a - k).toNat] x ^ ℓ ^ (k - a).toNat, fun k => ?_, by simp⟩
  obtain l | l := le_or_gt a k <;> dsimp only
  · rw [show (k + 1 - a).toNat = (k - a).toNat + 1 by omega, show (a - (k + 1)).toNat = (a - k).toNat by omega, pow_succ, pow_mul]
  · rw [show (a - k).toNat = (a - (k + 1)).toNat + 1 by omega, show (k + 1 - a).toNat = (k - a).toNat by omega, Function.iterate_succ_apply', pow_right_comm, h]

namespace IsRoots

variable {w : ℤ → Cl} (h : IsRoots w)
include h

theorem add (k : ℤ) (j : ℕ) : w (k + j) = w k ^ ℓ ^ j := by
  induction j with
  | zero => simp
  | succ j e => rw [Nat.cast_succ, ← add_assoc, h, e, pow_succ, pow_mul]

theorem nnnorm (k : ℤ) : ‖w k‖₊ = ‖w 0‖₊ ^ (ℓ : ℝ) ^ k := by
  obtain ⟨j, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [← zero_add (j : ℤ), h.add]; simp [← NNReal.rpow_natCast]
  · rw [← neg_add_cancel (j : ℤ), h.add, nnnorm_pow, ← NNReal.rpow_natCast, ← NNReal.rpow_mul]; simp [pos.ne']

theorem le_iff (k : ℤ) : ‖w k‖₊ ≤ lev (ℓ ^ k * v) ↔ ‖w 0‖₊ ≤ lev v := by rw [h.nnnorm, ← lev_rpow, NNReal.rpow_le_rpow_iff (zpow_pos pos k)]

theorem lt_iff (k : ℤ) : ‖w k‖₊ < lev (ℓ ^ k * v) ↔ ‖w 0‖₊ < lev v := by rw [h.nnnorm, ← lev_rpow, NNReal.rpow_lt_rpow_iff (zpow_pos pos k)]

theorem eq_iff (k : ℤ) : ‖w k‖₊ = lev (ℓ ^ k * v) ↔ ‖w 0‖₊ = lev v := by simp only [eq_iff_le_not_lt, h.le_iff, h.lt_iff]

end IsRoots

structure Rising (n : ℕ) (d : ℝ) (b : ℤ → ℝ) : Prop where
  mono : Monotone b
  period (k : ℤ) : b (k + n) = b k + d
  pos : 0 < d

def polygon (b : ℤ → ℝ) (k : ℤ) : ℝ := ∑' i : ℕ, (b (k + i + 1) - b (k + i)) / ℓ ^ (k + i)

def mean (b : ℤ → ℝ) (k : ℤ) : ℝ := b k + ℓ ^ k * polygon b k

theorem mean_add (b : ℤ → ℝ) (c k) : mean (b · + c) k = mean b k + c := by simp [mean, polygon, add_right_comm]

namespace Rising

variable {n : ℕ} {d : ℝ} {b c : ℤ → ℝ} (h : Rising n d b)
include h

omit [SteinbergRankThree.Datum] in
theorem n_pos : 0 < n := Nat.pos_of_ne_zero fun e => h.pos.ne' (by simpa [e] using h.period 0)

omit [SteinbergRankThree.Datum] in
theorem step (k) : b (k + 1) - b k ∈ Set.Icc 0 d :=
  ⟨sub_nonneg.2 (h.mono (by omega)), by linarith [h.period k, h.mono (show k + 1 ≤ k + n by have := h.n_pos; omega)]⟩

omit [SteinbergRankThree.Datum] in
theorem add (c : ℝ) : Rising n d (b · + c) := ⟨h.mono.add_const c, fun k => by rw [h.period]; ring, h.pos⟩

theorem polygon_eq (k) : polygon b k = (b (k + 1) - b k) / ℓ ^ k + polygon b (k + 1) := by
  have p := Shell.pos
  rw [polygon, Summable.tsum_eq_zero_add]
  · simp [polygon, add_assoc, add_comm (1 : ℤ)]
  refine .of_nonneg_of_le (fun i => div_nonneg (h.step _).1 (by positivity)) (fun i => ?_)
    ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ one_lt)).mul_left (d / ℓ ^ k))
  grw [(h.step _).2]; simp [zpow_add₀ p.ne', field]

theorem polygon_nonneg (k) : 0 ≤ polygon b k := tsum_nonneg fun _ => div_nonneg (h.step _).1 (by positivity)

theorem le_mean (k) : b k ≤ mean b k := le_add_of_nonneg_right (mul_nonneg (by positivity) (h.polygon_nonneg k))

theorem mean_succ (k) : mean b (k + 1) - b (k + 1) = ℓ * (mean b k - b (k + 1)) := by
  have p := Shell.pos
  rw [mean, mean, h.polygon_eq k, zpow_add_one₀ p.ne']; field_simp; ring

theorem mean_period (k) : mean b (k + n) = mean b k + d := by
  have p := Shell.pos
  simp only [mean, polygon, ← tsum_mul_left, add_right_comm _ (n : ℤ), h.period, zpow_add₀ p.ne']
  rw [add_right_comm]; congr 3; ext i; field_simp; ring

theorem mean_le {r : ℤ → ℝ} (p : ∀ k, r (k + n) = r k + d) (a : ∀ k, r (k + 1) - b (k + 1) ≤ ℓ * (r k - b (k + 1))) (k) : mean b k ≤ r k := by
  have : Nonempty (Fin n) := ⟨⟨0, h.n_pos⟩⟩
  obtain ⟨j, m⟩ := Finite.exists_min fun j : Fin n => r j - mean b j
  have m := periodic_all h.n_pos (P := fun k => r j - mean b j ≤ r k - mean b k) (by simp [p, h.mean_period]) m
  have : 0 ≤ r j - mean b j := by nlinarith [m (j + 1), a j, h.mean_succ j, two_le]
  linarith [m k]

theorem mean_mono (k : Rising n d c) (l : ∀ k, b k ≤ c k + u) (i) : mean b i ≤ mean c i + u :=
  h.mean_le (r := (mean c · + u)) (fun i => by rw [k.mean_period]; ring) (fun i => by nlinarith [k.mean_succ i, l (i + 1), two_le]) i

theorem mean_le_add (a : ∀ k, b (k + 1) ≤ b k + 1) (k) : mean b k ≤ b k + 2 :=
  h.mean_le (r := (b · + 2)) (h.add 2).period (fun k => by nlinarith [a k, two_le]) k

theorem add_le_mean (k) : b k + d / ℓ ^ n ≤ mean b k := by
  have (j : ℕ) : mean b (k + j) - b k ≤ (mean b k - b k) * ℓ ^ j := by
    induction j with
    | zero => simp
    | succ j e => rw [Nat.cast_succ, ← add_assoc, pow_succ]; nlinarith [h.mean_succ (k + j), two_le, h.mono (show k ≤ k + j + 1 by omega)]
  rw [← le_sub_iff_add_le', div_le_iff₀ (pow_pos Shell.pos n)]; linarith [this n, h.mean_period k, h.le_mean k]

theorem lt_mean (k) : b k < mean b k := (lt_add_of_pos_right _ (div_pos h.pos (pow_pos Shell.pos n))).trans_le (h.add_le_mean k)

theorem polygon_pos (k) : 0 < polygon b k := pos_of_mul_pos_right (pos_of_lt_add_right (h.lt_mean k)) (zpow_pos Shell.pos k).le

theorem mean_gap (k) : mean b k + d / ℓ ^ n / 2 ≤ mean b (k + 1) := by
  have : 0 ≤ mean b k - b (k + 1) := by nlinarith [h.mean_succ k, h.le_mean (k + 1), two_le]
  nlinarith [h.mean_succ k, h.add_le_mean (k + 1), two_le]

theorem convex {t s : ℝ} (p : 0 ≤ t) (x : s ≤ 1 - t) (y : s ≤ ℓ * t - 1) (k i) :
    b k + ℓ ^ k * (t * polygon b k) + s * |b i - b k| ≤ b i + ℓ ^ k * (t * polygon b i) := by
  have e (j) : ℓ ^ k * (t * polygon b j) = ℓ ^ k * (t * polygon b (j + 1)) + (b (j + 1) - b j) * (t * ℓ ^ (k - j)) := by
    rw [h.polygon_eq j, zpow_sub₀ Shell.pos.ne']; ring
  obtain l | l := le_total k i
  · have := le_of_steps (g := fun j => (1 - s) * b j + ℓ ^ k * (t * polygon b j)) l fun j a _ => by
      have := mul_le_of_le_one_right p (zpow_le_one_of_nonpos₀ one_lt.le (sub_nonpos.2 a))
      rw [e j]; nlinarith [(h.step j).1]
    rw [abs_of_nonneg (sub_nonneg.2 (h.mono l))]; linarith
  · have := le_of_steps (g := fun j => -(1 + s) * b j - ℓ ^ k * (t * polygon b j)) l fun j _ a => by
      have := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_lt.le (show 1 ≤ k - j by omega)) p
      rw [zpow_one] at this; rw [e j]; nlinarith [(h.step j).1]
    rw [abs_of_nonpos (sub_nonpos.2 (h.mono l))]; linarith

theorem mean_le_term (k i) : mean b k ≤ b i + ℓ ^ k * polygon b i := by
  simpa [mean] using h.convex (s := 0) zero_le_one (by simp) (by linarith [two_le]) k i

theorem polygon_congr {k i} (e : b i = b k) : polygon b i = polygon b k := by
  have x := h.mean_le_term k i; have y := h.mean_le_term i k
  simp only [mean, e, add_le_add_iff_left, mul_le_mul_iff_right₀ (zpow_pos Shell.pos _)] at x y; exact y.antisymm x

theorem term_lt {t : ℝ} (x : t < 1) (y : 1 < ℓ * t) {k i} (e : b i ≠ b k) : b k + ℓ ^ k * (t * polygon b k) < b i + ℓ ^ k * (t * polygon b i) :=
  (lt_add_of_pos_right _ (mul_pos (lt_min (sub_pos.2 x) (sub_pos.2 y)) (abs_sub_pos.2 e))).trans_le
    (h.convex (by nlinarith [two_le]) (min_le_left _ _) (min_le_right _ _) k i)

omit [SteinbergRankThree.Datum] in
theorem exists_class (k) : ∃ (a : ℤ) (r : ℕ), ∀ i, b i = b k ↔ a ≤ i ∧ i < a + r := by
  have l {i j} (e : b i = b j) : i < j + n := h.mono.reflect_lt (by linarith [h.period j, h.pos])
  obtain ⟨a, x, u⟩ := Int.exists_least_of_bdd (P := (b · = b k)) ⟨k - n, fun i e => by have := l e.symm; omega⟩ ⟨k, rfl⟩
  obtain ⟨c, y, v⟩ := Int.exists_greatest_of_bdd (P := (b · = b k)) ⟨k + n, fun i e => (l e).le⟩ ⟨k, rfl⟩
  exact ⟨a, (c + 1 - a).toNat, fun i => ⟨fun e => by have := u i e; have := v i e; omega, fun e => le_antisymm (y ▸ h.mono (by omega)) (x ▸ h.mono e.1)⟩⟩

end Rising

end SteinbergForms.Deform.Shell
