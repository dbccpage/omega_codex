import Gln.GaussianModel.SteinbergForms.Deformation.Shells.GapBetweenShells

noncomputable section

namespace SteinbergForms.Deform.Shell

open SteinbergRankThree.Half Filter Topology IsUltrametricDist
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal

variable [SteinbergRankThree.Datum] {n d : ℕ} {top b : ℤ → ℝ} {μ ζ τ : ℤ → Cl} {w : ℤ → ℤ → Cl} {k : ℤ} {t : ℝ}

def dwork : Cl := (IsAlgClosed.exists_pow_nat_eq (-ℓ : Cl) (Nat.sub_pos_of_lt (Fact.out : Nat.Prime ℓ).one_lt)).choose

theorem dwork_pow : dwork ^ (ℓ - 1) = -ℓ := Exists.choose_spec (p := fun z : Cl => z ^ (ℓ - 1) = -ℓ) _

theorem nnnorm_dwork : ‖dwork‖₊ = lev (ℓ - 1)⁻¹ := by
  rw [← pow_left_inj₀ zero_le zero_le (Nat.sub_pos_of_lt (Fact.out : Nat.Prime ℓ).one_lt).ne', ← nnnorm_pow, dwork_pow, lev_pow,
    Nat.cast_pred (NeZero.pos _), mul_inv_cancel₀ (sub_pos.2 one_lt).ne', lev_one, nnnorm_neg, nnnorm_ell]

theorem dwork_ne_zero : dwork ≠ 0 := nnnorm_ne_zero_iff.1 (by simp [nnnorm_dwork])

theorem inv_pred_le : (ℓ - 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [two_le])

def weight (τ : ℤ → Cl) (k : ℤ) : Cl := τ k / (ℓ ^ (k + 1) * dwork)

theorem nnnorm_weight (R : IsRoots τ) (e : ‖τ 0‖₊ = lev t) (k) : ‖weight τ k‖₊ = lev (ℓ ^ k * t - (k + 1 + (ℓ - 1 : ℝ)⁻¹)) := by
  rw [weight, nnnorm_div, nnnorm_mul, nnnorm_ell_zpow, nnnorm_dwork, (R.eq_iff k).2 e, ← lev_add, lev_sub]; simp

namespace Expansion

theorem lead_mul (E : Expansion n d top μ w) {u : Cl} {B} (S : Finset ℤ) (e : ‖u‖₊ = lev t) (l : lev (top k + t) < B)
    (x : ∀ ν ∈ S, ‖u * (ℓ ^ ν * w ν k)‖₊ ≤ B) (y : ∀ ν ∉ S, ‖u * (ℓ ^ ν * w ν k)‖₊ < B) : ‖u * μ k - ∑ ν ∈ S, u * (ℓ ^ ν * w ν k)‖₊ < B := by
  obtain ⟨v, rfl⟩ := exists_lev l.ne_bot
  simp only [← Finset.mul_sum, ← mul_sub, nnnorm_mul u, e, lev_mul_le, lev_mul_lt, lev_lt] at *
  exact E.lead S (by linarith) x y

theorem eventually_lt (E : Expansion (d + 1) d top μ w) (p : 0 < d) (v) : ∀ᶠ k in atBot, ‖w (k + 1) k‖₊ < lev v := by
  have := NeZero.of_pos p
  obtain ⟨i, m⟩ := Finite.exists_max fun j : Fin d => ‖w j (j + j / d)‖₊
  obtain ⟨N, h⟩ := NNReal.exists_pow_lt_of_lt_one (lev_pos (v := v)) (E.lt_one i (i + i / d))
  have m := periodic_all p (P := fun ν => ‖w ν (ν + ν / d)‖₊ ≤ _) (fun ν => by
    rw [← E.period ν, Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self (by omega)]; push_cast; rw [add_add_add_comm]) m
  filter_upwards [eventually_lt_atBot (-N * d - 1 : ℤ)] with k l
  have : (k + 1) / d < -N := Int.ediv_lt_of_lt_mul (by omega) (by omega)
  obtain ⟨j, e⟩ := Int.le.dest (show k + 1 + (k + 1) / d ≤ k by omega)
  rw [← congrArg (w (k + 1)) e, (E.roots _).add, nnnorm_pow]
  exact ((pow_le_pow_of_le_one zero_le (E.lt_one ..).le (le_trans (by omega) (Nat.lt_pow_self (Fact.out : Nat.Prime ℓ).one_lt).le)).trans
    (pow_le_pow_left' (m _) N)).trans_lt h

theorem witt (E : Expansion (d + 1) d top μ w) (p : 0 < d) (R : IsRoots τ) (e : ‖τ 0‖₊ = lev t) (q : 0 < t) (l : ∀ k : ℤ, k + 2 < top k + ℓ ^ k * t)
    (le : ∀ k, ‖weight τ k * μ k‖₊ ≤ 1) {a : ℤ} {r : ℕ} (out : ∀ k, k ≤ a - r ∨ a < k → ‖weight τ k * μ k‖₊ < 1) :
    ‖∑ j : Fin r, (weight τ (a - j) * μ (a - j)) ^ ℓ ^ j.1‖₊ < 1 := by
  let A (k : ℤ) := weight τ k * (ℓ ^ (k + 1) * w (k + 1) k)
  have o := sub_pos.2 one_lt
  have N (ν k : ℤ) : ‖weight τ k * (ℓ ^ ν * w ν k)‖₊ = lev (ν + ℓ ^ k * t - (k + 1 + (ℓ - 1 : ℝ)⁻¹)) * ‖w ν k‖₊ := by
    rw [nnnorm_mul, nnnorm_mul, nnnorm_weight R e, nnnorm_ell_zpow, ← mul_assoc, ← lev_add]; ring_nf
  have q' (k : ℤ) := mul_pos (zpow_pos pos k) q
  have pred (k : ℤ) : weight τ k * (ℓ ^ k * w k k) = -A (k - 1) ^ ℓ := by
    obtain ⟨k, rfl⟩ := add_right_surjective 1 k
    have x : (ℓ : Cl) ≠ 0 := NeZero.ne _
    have y := dwork_ne_zero
    have : A k = τ k * w (k + 1) k / dwork := by simp only [A, weight]; field_simp
    simp only [add_sub_cancel_right, this, weight, div_pow, mul_pow, R k, E.roots _ k, zpow_add_one₀ x (k + 1)]
    rw [← pow_sub_one_mul (NeZero.ne ℓ) dwork, dwork_pow]; field_simp
  have key (k) (h : ∀ i < k, ‖A i‖₊ ≤ 1) : ‖weight τ k * μ k - (A k - A (k - 1) ^ ℓ)‖₊ < 1 ⊔ ‖A k‖₊ := by
    have := E.lead_mul (k := k) (B := 1 ⊔ ‖A k‖₊) {k + 1, k} (nnnorm_weight R e k) (lt_sup_of_lt_left (lev_lt_one.2 (by linarith [l k, inv_pred_le]))) ?_ fun ν m => ?_
    · rwa [Finset.sum_pair (by omega), pred k, ← sub_eq_add_neg] at this
    · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, pred k, nnnorm_neg, nnnorm_pow]
      exact ⟨le_sup_right, le_sup_of_le_left (pow_le_one' (h _ (by omega)) _)⟩
    refine lt_sup_of_lt_left ?_
    rw [N, ← lev_zero, lev_mul_lt]
    obtain x | x : k + 2 ≤ ν ∨ ν < k := by simp at m; omega
    · exact (E.lt_one ..).trans_le (by rify at x; rw [← lev_zero, lev_le]; linarith [q' k, inv_pred_le])
    obtain ⟨j, rfl⟩ := Int.le.dest (show ν - 1 ≤ k by omega)
    have y := h (ν - 1) (by omega)
    rw [N, ← lev_zero, lev_mul_le, sub_add_cancel] at y
    rw [(E.roots _).add, nnnorm_pow]; refine (pow_le_pow_left' y _).trans_lt ?_
    have : (j : ℝ) < (ℓ ^ j - 1) / (ℓ - 1) := by
      rw [← geom_sum_eq one_lt.ne']
      simpa using Finset.sum_lt_sum (s := .range j) (fun i _ => one_le_pow₀ (n := i) one_lt.le) ⟨1, by simp; omega, by simpa only [pow_one] using one_lt⟩
    rw [lev_pow, lev_lt, zpow_add₀ pos.ne', zpow_natCast]; rw [div_eq_mul_inv] at this; push_cast; linarith
  have bot : ∀ᶠ k in atBot, ‖A k‖₊ < 1 := (E.eventually_lt p 1).mono fun k h => by
    rw [N, ← lev_zero, lev_mul_lt]; exact h.trans (lev_lt.2 (by push_cast; linarith [q' k, inv_pred_le]))
  have all (k) : ‖A k‖₊ ≤ 1 := by
    obtain ⟨i, h⟩ := eventually_atBot.1 bot
    induction k using Int.strongRec (m := i) with
    | lt k x => exact (h k x.le).le
    | ge k _ h =>
      refine not_lt.1 fun c => ?_
      have x := (lt_congr (sup_eq_right.2 c.le ▸ key k h)).1 ((le k).trans_lt c)
      exact lt_irrefl _ ((lt_congr x).2 (lt_of_le_of_lt (by rw [nnnorm_pow]; exact pow_le_one' (h _ (by omega)) _) c))
  refine telescope (c := fun k => weight τ k * μ k) all (fun k => sup_eq_left.2 (all k) ▸ key k fun i _ => all i) bot ?_ out
  obtain ⟨i, h⟩ := pow_unbounded_of_one_lt (1 / t) one_lt
  filter_upwards [eventually_ge_atTop (i : ℤ)] with k x
  have := (div_lt_iff₀ q).1 (h.trans_le (zpow_le_zpow_right₀ one_lt.le x))
  rw [N]; exact mul_lt_of_le_one_of_lt (lev_le_one.2 (by push_cast; linarith [inv_pred_le])) (E.lt_one ..)

end Expansion

theorem Sorted.dual_jump (h : Sorted (d + 1) b ζ) (p : 0 < d) (per : ∀ k : ℤ, μ (k + (d + 1 : ℕ)) = ℓ ^ d * μ k)
    (E : ∀ j : Fin (d + 1), ∃ w, Expansion (d + 1) d (fun k => k + 3 - b k + b j) (ζ j * μ ·) w)
    (lo : ∀ k : ℤ, ‖μ k‖₊ < lev (k + 1 + (ℓ - 1 : ℝ)⁻¹ - mean b (k + 1))) : ∀ k : ℤ, ‖μ k‖₊ ≤ lev (k + 1 + (ℓ - 1 : ℝ)⁻¹ - mean b k) := by
  by_contra c
  have o := Shell.pos
  obtain ⟨θ, ⟨x, y⟩, le, i, eq⟩ := exists_tight h.n_pos d (fun k => by rw [per, nnnorm_mul, nnnorm_ell_pow])
    (fun k => by rw [add_right_comm k, h.mean_period]; push_cast; ring) (fun k => by rw [h.mean_period]; push_cast; ring) lo c
  obtain ⟨t, t₁, t₂, s⟩ : ∃ t < (1 : ℝ), 1 < ℓ * t ∧ ∀ k v,
      (1 - θ) * (v - mean b (k + 1)) + θ * (v - mean b k) = v - (b (k + 1) + ℓ ^ (k + 1) * (t * polygon b (k + 1))) := by
    refine ⟨1 - θ + θ / ℓ, by linarith [div_lt_self x one_lt], by field_simp; nlinarith [two_le], fun k v => ?_⟩
    have := h.mean_succ k
    rw [mean] at this ⊢; field_simp; linear_combination θ * this
  simp only [s] at le eq
  have t₀ : 0 < t := by nlinarith
  obtain ⟨a, r, I⟩ := h.exists_class (i + 1)
  have hi := (I _).1 rfl
  have mem (j : Fin r) : b (a + j) = b (i + 1) := (I _).2 (by omega)
  have ba : b a = b (i + 1) := (I _).2 (by omega)
  obtain ⟨τ, R, e⟩ := exists_roots (ℓ ^ (i + 1) * dwork / (ζ a * μ i)) i
  replace e : ‖τ 0‖₊ = lev (ℓ * (t * polygon b (i + 1))) := by
    rw [← R.eq_iff i, e, nnnorm_div, nnnorm_mul, nnnorm_mul, nnnorm_ell_zpow, nnnorm_dwork, eq, h.nnnorm, ← lev_add, ← lev_add, ← lev_sub, ba,
      zpow_add_one₀ o.ne', lev_inj]; push_cast; ring
  let g (k : ℤ) := b (i + 1) + ℓ ^ k * (t * polygon b (i + 1)) - (b k + ℓ ^ k * (t * polygon b k))
  have g₁ (k) (n : b k ≠ b (i + 1)) : 0 < g k := sub_pos.2 (h.term_lt t₁ t₂ n.symm)
  have g₀ (k) : 0 ≤ g k := sub_nonneg.2 (by simpa using h.convex (s := 0) t₀.le (by linarith) (by linarith) k (i + 1))
  have N (k : ℤ) : ‖weight τ k‖₊ * (lev (b (i + 1)) * lev (k + 1 + (ℓ - 1 : ℝ)⁻¹ - (b (k + 1) + ℓ ^ (k + 1) * (t * polygon b (k + 1))))) = lev (g (k + 1)) := by
    simp only [nnnorm_weight R e, ← lev_add, g, zpow_add_one₀ o.ne', lev_inj]; ring
  have B {j} (m : b j = b (i + 1)) (k) : ‖weight τ k * (ζ j * μ k)‖₊ ≤ lev (g (k + 1)) := by
    rw [nnnorm_mul, nnnorm_mul, h.nnnorm, m, ← N]; gcongr; exact le k
  obtain ⟨u, hu⟩ : ∃ u : Fin r, a + r - 2 - u = i := ⟨⟨(a + r - 2 - i).toNat, by omega⟩, by simp; omega⟩
  refine ((h.indep a r (ba ▸ mem)).left (c := fun j => weight τ (a + r - 2 - j) * (ζ a * μ (a + r - 2 - j)))
    (fun j => (B ba _).trans (lev_le_one.2 (g₀ _))) (fun j => ?_) u).ne ?_
  swap; · simp only [hu, nnnorm_mul, h.nnnorm, ba, eq, N]; simp [g]
  obtain ⟨w, E⟩ : ∃ w, Expansion (d + 1) d (fun k => k + 3 - b k + b (a + j)) (ζ (a + j) * μ ·) w := by
    obtain ⟨j, t, e⟩ := exists_index h.n_pos (a + j)
    rw [← e, h.shift, h.add_mul]
    exact ⟨_, ((E j).choose_spec.scale t).congr (fun k => by linarith) (by simp [mul_assoc])⟩
  have z : ζ a ≠ 0 := nnnorm_ne_zero_iff.1 (by simp [h.nnnorm])
  refine lt_of_eq_of_lt ?_ (E.witt p R e (mul_pos o (mul_pos t₀ (h.polygon_pos _))) (fun k => ?_) (fun k => (B (mem j) k).trans (lev_le_one.2 (g₀ _)))
    (a := a + r - 2) (r := r) fun k m => (B (mem j) k).trans_lt (lev_lt_one.2 (g₁ _ (by rw [Ne, I]; omega))))
  · congr! 3; field_simp
  · have x := g₀ (k + 1)
    have y := mul_pos (zpow_pos o (k + 1)) (mul_pos t₀ (h.polygon_pos (k + 1)))
    simp only [g, zpow_add_one₀ o.ne'] at x y
    linarith [mem j, h.mono (show k ≤ k + 1 by omega)]

end SteinbergForms.Deform.Shell
