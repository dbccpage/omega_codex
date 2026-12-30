import Mathlib

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.PfaffianBoxChart
open Finset Matrix
variable {g : ℕ}

def ld (Y : Fin g → Fin g → ℝ) (i j : Fin g) : ℝ :=
  Y i j - ∑ k ∈ (Iio i).attach, ld Y k i * ld Y k j / ld Y k k
termination_by i
decreasing_by all_goals exact (mem_Iio.1 k.2 : k.1 < i)

theorem ld_eq_sub_sum (Y : Fin g → Fin g → ℝ) (i j : Fin g) :
    ld Y i j = Y i j - ∑ k ∈ Iio i, ld Y k i * ld Y k j / ld Y k k := by
  rw [ld, sum_attach (Iio i) fun k => ld Y k i * ld Y k j / ld Y k k]

structure Uni (ν : Fin g → Fin g → ℝ) : Prop where
  one : ∀ i, ν i i = 1
  zero : ∀ i j, j < i → ν i j = 0
  le : ∀ i j, |ν i j| ≤ 1

def jy (ν : Fin g → Fin g → ℝ) (d : Fin g → ℝ) (i j : Fin g) : ℝ := ∑ k, d k * ν k i * ν k j

variable {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ}

theorem jacobiMatrix_symm (i j : Fin g) : jy ν d i j = jy ν d j i := sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem jacobiMatrix_eq_add_sum_Iio (h : Uni ν) (i j : Fin g) : jy ν d i j = d i * ν i j + ∑ k ∈ Iio i, d k * ν k i * ν k j := by
  rw [jy, ← sum_subset (subset_univ (insert i (Iio i))) fun k _ hk => ?_, sum_insert (by simp), h.one, mul_one]
  rw [h.zero k i (by simpa [Iio_insert] using hk), mul_zero, zero_mul]

theorem quot_near {a b c d x y η : ℝ} (ha : |a - d * x| ≤ η) (hb : |b - d * y| ≤ η) (hc : |c - d * 1| ≤ η)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hd : 0 < d) (hη : η ≤ d / 2) : |a * b / c - d * x * y| ≤ 7 * η := by
  have η0 := (abs_nonneg _).trans ha
  have c0 : d / 2 ≤ c := by linarith [(abs_le.1 hc).1]
  have c1 : 0 < c := by linarith
  have m : ∀ u v, |u| ≤ 1 → |v| ≤ η → |d * u * v| ≤ d * η := fun u v hu hv => by
    rw [abs_mul, abs_mul, abs_of_pos hd]
    exact mul_le_mul (mul_le_of_le_one_right hd.le hu) hv (abs_nonneg _) hd.le
  have m1 := abs_le.1 (m _ _ hx hb)
  have m2 := abs_le.1 (m _ _ hy ha)
  have m3 := abs_le.1 (m (x * y) _ ((abs_mul x y).trans_le ((mul_le_of_le_one_left (abs_nonneg _) hx).trans hy)) hc)
  have m4 := abs_le.1 ((abs_mul _ _).trans_le (mul_le_mul ha (hb.trans hη) (abs_nonneg _) η0))
  have m5 := mul_le_mul_of_nonneg_left c0 η0
  rw [div_sub' c1.ne', abs_div, abs_of_pos c1, div_le_iff₀ c1, abs_le]
  constructor <;> nlinarith [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2]

theorem sum_le_g (s : Finset (Fin g)) {f : Fin g → ℝ} {η : ℝ} (η0 : 0 ≤ η) (h : ∀ k ∈ s, |f k| ≤ η) :
    |∑ k ∈ s, f k| ≤ g * η := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (s.card_le_univ.trans_eq (Fintype.card_fin g))) η0

theorem pert (h : Uni ν) {δ ε : ℝ} (hd : ∀ i, δ ≤ d i) (h0 : 0 < δ) (hε : 0 ≤ ε)
    (hY : ∀ i j, i ≤ j → |Y i j - jy ν d i j| ≤ ε) (hs : (7 * g + 1 : ℝ) ^ g * ε ≤ δ / 2) (i j : Fin g) (hij : i ≤ j) :
    |ld Y i j - d i * ν i j| ≤ (7 * g + 1 : ℝ) ^ g * ε := by
  have a1 : (1 : ℝ) ≤ 7 * g + 1 := by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
  have up : ∀ a b : ℕ, a ≤ b → (7 * g + 1 : ℝ) ^ a * ε ≤ (7 * g + 1 : ℝ) ^ b * ε := fun a b hab =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a1 hab) hε
  refine le_trans ?_ (up (i + 1) g i.2)
  induction i using WellFoundedLT.induction generalizing j with
  | ind i ih =>
  have k1 := up 0 i (Nat.zero_le _)
  have k2 := sum_le_g (Iio i) (η := 7 * ((7 * g + 1 : ℝ) ^ (i : ℕ) * ε))
    (f := fun k => ld Y k i * ld Y k j / ld Y k k - d k * ν k i * ν k j) (by positivity) fun k hk =>
      have hk := mem_Iio.1 hk
      have u := up (k + 1) i hk
      quot_near ((ih k hk i hk.le).trans u) ((ih k hk j (hk.le.trans hij)).trans u)
        (by simpa only [h.one] using (ih k hk k le_rfl).trans u) (h.le _ _) (h.le _ _) (h0.trans_le (hd k))
        (((up i g i.2.le).trans hs).trans (by linarith [hd k]))
  have k3 := abs_le.1 (hY i j hij)
  rw [sum_sub_distrib, abs_le] at k2
  rw [jacobiMatrix_eq_add_sum_Iio h] at k3
  rw [ld_eq_sub_sum, pow_succ, abs_le]
  rw [pow_zero] at k1
  constructor <;> nlinarith [k2.1, k2.2, k3.1, k3.2]

theorem ld_eq_of_eq_jacobiMatrix (h : Uni ν) (hd : ∀ i, 0 < d i) (hY : ∀ i j, i ≤ j → Y i j = jy ν d i j) (i j : Fin g) (hij : i ≤ j) :
    ld Y i j = d i * ν i j := by
  obtain ⟨k, -, hk⟩ := exists_min_image univ d ⟨i, mem_univ i⟩
  have := pert (Y := Y) h (fun i => hk i (mem_univ i)) (hd k) le_rfl (fun i j hij => by simp [hY i j hij])
    (by linarith [hd k]) i j hij
  rwa [mul_zero, abs_nonpos_iff, sub_eq_zero] at this

theorem form (m : Fin g → ℝ) : m ⬝ᵥ of (jy ν d) *ᵥ m = ∑ k, d k * (∑ j, ν k j * m j) ^ 2 := by
  simp only [dotProduct, mulVec, of_apply, jy, sq, mul_sum, sum_mul]
  rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
  refine (sum_congr rfl fun _ _ => sum_comm).trans (sum_comm.trans ?_)
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem back (h : Uni ν) {m : Fin g → ℝ} {U : ℝ} (U0 : 0 ≤ U) {a : Fin g} (hu : ∀ k, a ≤ k → |∑ j, ν k j * m j| ≤ U) :
    |m a| ≤ (g + 1 : ℝ) ^ g * U := by
  have a1 : (1 : ℝ) ≤ g + 1 := by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
  have up : ∀ a b : ℕ, a ≤ b → (g + 1 : ℝ) ^ a * U ≤ (g + 1 : ℝ) ^ b * U := fun a b hab =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a1 hab) U0
  refine le_trans ?_ (up (g - (a + 1) + 1) g (by omega))
  induction a using WellFoundedGT.induction with
  | ind a ih =>
  have k1 := up 0 (g - (a + 1)) (Nat.zero_le _)
  have k2 := sum_le_g (univ.erase a) (η := (g + 1 : ℝ) ^ (g - (a + 1)) * U) (f := fun j => ν a j * m j)
    (by positivity) fun j hj => by
      rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with l | l
      · rw [h.zero a j l, zero_mul, abs_zero]; positivity
      · have l' : (a : ℕ) < j := l
        exact (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (h.le _ _)).trans
          ((ih j l fun k hk => hu k (l.le.trans hk)).trans (up _ _ (by omega))))
  have k3 := hu a le_rfl
  rw [← add_sum_erase _ _ (mem_univ a), h.one, one_mul, abs_le] at k3
  rw [abs_le] at k2
  rw [pow_zero] at k1
  rw [pow_succ, abs_le]
  constructor <;> nlinarith [k2.1, k2.2, k3.1, k3.2]

structure DiagonalGrowth (c : ℝ) (d : Fin g → ℝ) : Prop where
  pos : ∀ i, 0 < d i
  one : ∀ i, 1 ≤ c * d i
  le : ∀ k i, k ≤ i → d k ≤ c * d i

theorem le_jy_diag (h : Uni ν) (hd : ∀ i, 0 < d i) (i : Fin g) : d i ≤ jy ν d i i := by
  rw [jacobiMatrix_eq_add_sum_Iio h, h.one, mul_one]
  exact le_add_of_nonneg_right (sum_nonneg fun k _ => by rw [mul_assoc]; exact mul_nonneg (hd k).le (mul_self_nonneg _))

theorem abs_jacobiMatrix_le (h : Uni ν) {c : ℝ} (hd : DiagonalGrowth c d) (i j : Fin g) : |jy ν d i j| ≤ g * (c * d i) :=
  sum_le_g univ (zero_le_one.trans (hd.one i)) fun k _ => by
    rcases le_or_gt k i with l | l
    · rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (hd.pos k)]
      exact (mul_le_of_le_one_right (hd.pos k).le ((mul_le_of_le_one_left (abs_nonneg _) (h.le _ _)).trans (h.le _ _))).trans (hd.le k i l)
    · rw [h.zero k i l, mul_zero, zero_mul, abs_zero]; exact zero_le_one.trans (hd.one i)

theorem diag_le (h : Uni ν) {c : ℝ} (c0 : 0 ≤ c) (hd : DiagonalGrowth c d) (m : Fin g → ℝ) (i : Fin g) :
    d i * m i ^ 2 ≤ ((g + 1 : ℝ) ^ g) ^ 2 * c * (m ⬝ᵥ of (jy ν d) *ᵥ m) := by
  rw [form]
  have p : ∀ k ∈ univ, 0 ≤ d k * (∑ j, ν k j * m j) ^ 2 := fun k _ => mul_nonneg (hd.pos k).le (sq_nonneg _)
  have q := sum_nonneg p
  have s := fun k => single_le_sum p (mem_univ k)
  generalize ∑ k, d k * (∑ j, ν k j * m j) ^ 2 = Q at q s ⊢
  have d0 := hd.pos i
  have k := back h (Real.sqrt_nonneg (c * Q / d i)) (a := i) (m := m) fun k hk => Real.abs_le_sqrt (by
    rw [le_div_iff₀ d0]
    nlinarith [mul_le_mul_of_nonneg_left (s k) c0, mul_le_mul_of_nonneg_left (hd.le i k hk) (sq_nonneg (∑ j, ν k j * m j))])
  have k2 := pow_le_pow_left₀ (abs_nonneg _) k 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀ d0] at k2
  linarith

theorem near (h : Uni ν) {c N : ℝ} (c1 : 1 ≤ c) (hd : DiagonalGrowth c d) (hN : 4 * ((g + 1 : ℝ) ^ (g + 1) * c) ^ 2 ≤ N)
    (hY : ∀ i j, |Y i j - jy ν d i j| ≤ 1 / N ^ 3) : (∀ i, d i ≤ 2 * Y i i) ∧ (∀ i, 1 < N * Y i i) ∧
      (∀ i j, |Y i j| < N * Y i i) ∧ ∀ m : Fin g → ℝ, m ≠ 0 → ∑ i, Y i i * m i ^ 2 < N * (m ⬝ᵥ of Y *ᵥ m) := by
  have g0 : (0 : ℝ) ≤ g := g.cast_nonneg
  have A1 : (1 : ℝ) ≤ (g + 1) ^ g := one_le_pow₀ (by linarith)
  rw [pow_succ _ g, mul_assoc _ _ c] at hN
  have dl := diag_le h (zero_le_one.trans c1) hd
  generalize (g + 1 : ℝ) ^ g = A at A1 hN dl
  have B1 : 1 ≤ (g + 1) * c := by nlinarith
  have N1 : 4 * ((g + 1) * c) ≤ N := by nlinarith [one_le_mul_of_one_le_of_one_le A1 B1, le_mul_of_one_le_left (zero_le_one.trans B1) A1]
  have N0 : 0 < N := by linarith
  have r1 : N ^ 3 * (1 / N ^ 3) = 1 := mul_one_div_cancel (by positivity)
  have r0 : 0 < 1 / N ^ 3 := by positivity
  generalize 1 / N ^ 3 = ρ at hY r1 r0
  have r3 : N ^ 2 * ρ ≤ 1 := by nlinarith [mul_pos (pow_pos N0 2) r0]
  have r2 : N * ρ ≤ 1 := by nlinarith [mul_pos N0 r0]
  have cN : 4 * c ≤ N := by nlinarith
  have d4 : ∀ i, 4 ≤ N * d i := fun i => by nlinarith [hd.one i, hd.pos i]
  have dρ : ∀ i, 4 * ρ ≤ d i := fun i => le_of_mul_le_mul_left (by nlinarith [d4 i]) N0
  have y1 : ∀ i, d i ≤ 2 * Y i i := fun i => by linarith [le_jy_diag h hd.pos i, (abs_le.1 (hY i i)).1, dρ i]
  have y2 : ∀ i j, |Y i j| ≤ (g + 1) * c * d i := fun i j => by
    have := abs_sub_abs_le_abs_sub (Y i j) (jy ν d i j)
    nlinarith [hY i j, abs_jacobiMatrix_le h hd i j, dρ i, hd.pos i, le_mul_of_one_le_left (hd.pos i).le c1]
  refine ⟨y1, fun i => by nlinarith [d4 i, y1 i], fun i j => by nlinarith [y2 i j, y1 i, d4 i, hd.pos i], fun m hm => ?_⟩
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hm
  generalize hQ : m ⬝ᵥ of (jy ν d) *ᵥ m = Q
  have dl := fun i => hQ ▸ dl m i
  have Q0 : 0 < A ^ 2 * c * Q := (mul_pos (hd.pos a) (sq_pos_of_ne_zero ha)).trans_le (dl a)
  have Q1 : 0 < Q := (mul_pos_iff_of_pos_left (by positivity)).1 Q0
  generalize hR : A ^ 2 * c * Q = R at dl Q0
  have s1 := (le_abs_self _).trans (sum_le_g univ (f := fun i => Y i i * m i ^ 2) (η := (g + 1) * c * R) (by positivity)
    fun i _ => by
      rw [abs_mul, abs_sq]
      exact (mul_le_mul_of_nonneg_right (y2 i i) (sq_nonneg _)).trans
        ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (dl i) (zero_le_one.trans B1))))
  have m1 : ∀ i, m i ^ 2 ≤ c * R := fun i => by
    nlinarith [mul_le_mul_of_nonneg_right (hd.one i) (sq_nonneg (m i)), mul_le_mul_of_nonneg_left (dl i) (zero_le_one.trans c1)]
  have s2 : |m ⬝ᵥ of Y *ᵥ m - Q| ≤ g * (g * (ρ * (c * R))) := by
    rw [← hQ]
    simp only [dotProduct, mulVec, of_apply, mul_sum, ← sum_sub_distrib]
    refine sum_le_g _ (by positivity) fun i _ => sum_le_g _ (by positivity) fun j _ => ?_
    rw [show m i * (Y i j * m j) - m i * (jy ν d i j * m j) = (Y i j - jy ν d i j) * (m i * m j) by ring, abs_mul]
    refine mul_le_mul (hY i j) (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) r0.le <;>
      nlinarith [m1 i, m1 j, sq_nonneg (m i + m j), sq_nonneg (m i - m j)]
  have s3 : 4 * ((g + 1) ^ 2 * (c * R)) ≤ N * Q := by
    rw [← hR]; nlinarith [mul_le_mul_of_nonneg_right hN Q1.le]
  have s4 := mul_le_mul_of_nonneg_left (abs_le.1 s2).1 N0.le
  have cR : 0 < c * R := by positivity
  rw [mul_assoc] at s1
  generalize c * R = T at s1 s3 s4 cR
  have s5 := mul_le_mul_of_nonneg_right r2 (show 0 ≤ (g : ℝ) * g * T by positivity)
  nlinarith [mul_nonneg g0 cR.le, mul_nonneg g0 (mul_nonneg g0 cR.le)]

theorem nums (g : ℕ) : 4 * ((g + 1) ^ (g + 1) * 4 ^ g) ^ 2 ≤ 2 ^ (g + 4) ^ 2 ∧ (7 * g + 1) ^ g ≤ 2 ^ (g + 4) ^ 2 := by
  have h1 : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
  have h2 : (g + 1) ^ 2 ≤ 2 ^ (g + 2) := by
    induction g with
    | zero => norm_num
    | succ g ih =>
      have := ih Nat.lt_two_pow_self
      have h3 : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
      rw [pow_add 2 g 2] at this
      rw [show g + 1 + 2 = g + 3 from rfl, pow_add 2 g]
      nlinarith
  constructor
  · calc 4 * ((g + 1) ^ (g + 1) * 4 ^ g) ^ 2 = 2 ^ 2 * (((g + 1) ^ 2) ^ (g + 1) * 2 ^ (4 * g)) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm g 2, pow_mul 4, pow_mul 2, mul_comm (g + 1) 2]; norm_num
      _ ≤ 2 ^ 2 * ((2 ^ (g + 2)) ^ (g + 1) * 2 ^ (4 * g)) := by gcongr
      _ ≤ _ := by rw [← pow_mul, ← pow_add, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by nlinarith)
  · calc (7 * g + 1) ^ g ≤ (2 ^ (g + 3)) ^ g := Nat.pow_le_pow_left (by rw [pow_add]; omega) g
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by nlinarith)

end SiegelEffective.PfaffianBoxChart
