import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MeanValue.SeparatedPoints
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Mean
open Polynomial Finset Half Real

variable {ι : Type} [Fintype ι]

theorem exists_weights (v : ι → ℝ) (L : ℕ) : ∃ m : ι → ℕ, ∀ i, m i ≤ (L * Fintype.card ι + 1) ^ Fintype.card ι ∧ L * ∑ j with v i < v j, m j < m i := by
  set T := L * Fintype.card ι + 1
  refine ⟨fun i => T ^ #{j | v i < v j}, fun i => ⟨Nat.pow_le_pow_right (by omega) (card_le_univ _), ?_⟩⟩
  have : (∑ j with v i < v j, T ^ #{k | v j < v k}) * T ≤ Fintype.card ι * T ^ #{j | v i < v j} := by
    rw [sum_mul]
    refine (sum_le_card_nsmul _ _ _ fun j m => ?_).trans (Nat.mul_le_mul_right _ (card_le_univ _))
    exact Nat.pow_le_pow_right (n := T) (i := _ + 1) (by omega) (card_lt_card ⟨by intro; grind, fun s => by simpa using s m⟩)
  refine Nat.lt_of_mul_lt_mul_right (a := T) (lt_of_le_of_lt (b := L * Fintype.card ι * T ^ #{j | v i < v j}) (by grw [mul_assoc, this, mul_assoc]) ?_)
  rw [mul_comm _ T]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

variable [Datum]

theorem prod_le_half {x : ι → Cl} {m : ι → ℕ} {L : ℕ} {i} (h : ‖1 + x i‖ ≤ 1 / 2) (le : ∀ j, ‖x j‖ ≤ 2 ^ L)
    (w : L * ∑ j with 1 < ‖x j‖, m j < m i) : ∏ j, ‖1 + x j‖ ^ m j ≤ 1 / 2 := by
  classical
  calc _ ≤ ∏ j, (if j = i then (1 / 2 : ℝ) ^ m j else 1) * if 1 < ‖x j‖ then (2 ^ L) ^ m j else 1 := by
        gcongr with j
        have o : (1 : ℝ) ≤ 2 ^ L := by bound
        split_ifs with a b c
        · grw [a, h, ← o]; simp
        · grw [a, h]; simp
        · grw [add_le (by simpa) (le j)]; simp
        · grw [add_le norm_one.le (not_lt.1 c)]; simp
    _ = (1 / 2) ^ m i * 2 ^ (L * ∑ j with 1 < ‖x j‖, m j) := by
        rw [prod_mul_distrib, Fintype.prod_ite_eq', ← prod_filter, prod_pow_eq_pow_sum, pow_mul]
    _ ≤ _ := by grw [pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt w), pow_succ', mul_assoc, ← mul_pow]; simp

def wall (l : Cl) : Cl[X] := X + C l * (1 - X)

theorem norm_le_wall {R : ℝ} {l : ι → Cl} {m : ι → ℕ} {L S : ℕ} {c t : Cl} {i} (o : 1 ≤ R) (hl : ∀ i, ‖l i‖ ≤ R ∧ 1 ≤ R * ‖l i‖)
    (hL : R * R ≤ 2 ^ L) (hm : L * ∑ j with ‖l i‖ < ‖l j‖, m j < m i) (hc : ‖c‖ < 2 ^ S / R)
    (e : ‖t‖ ^ (S * ∑ j, m j + 1) = ‖(C c * (1 - X) * (∏ j, wall (l j) ^ m j) ^ S).eval t‖) : ‖t‖ ≤ 2 * ‖(wall (l i)).eval t‖ := by
  obtain rfl | z := eq_or_ne t 0
  · simp
  have p := norm_pos_iff.2 z
  obtain ⟨v, hv⟩ : t ∣ 1 - t := z.isUnit.dvd
  have w (j) : (wall (l j)).eval t = t * (1 + l j * v) := by simp [wall, hv]; ring
  by_contra! k
  replace k : ‖1 + l i * v‖ ≤ 1 / 2 := by rw [w, norm_mul] at k; nlinarith only [k, p]
  have u : ‖l i‖ * ‖v‖ = 1 := by
    simpa using norm_eq_of_lt (a := l i * v) (b := -1) (by rw [sub_neg_eq_add, add_comm, norm_neg, norm_one]; linarith)
  have v₀ : 0 < ‖v‖ := norm_pos_iff.2 fun z => by simp [z] at u
  have v₁ : ‖v‖ ≤ R := by simpa [mul_assoc, u] using mul_le_mul_of_nonneg_right (hl i).2 v₀.le
  have := prod_le_half (x := (l · * v)) (m := m) (L := L) k (fun j => by grw [norm_mul, (hl j).1, v₁, hL])
    (by simpa only [← u, norm_mul, mul_lt_mul_iff_left₀ v₀] using hm)
  refine e.not_gt (lt_of_eq_of_lt ?_ (mul_lt_of_lt_one_right (b := ‖c‖ * (‖v‖ * (∏ j, ‖1 + l j * v‖ ^ m j) ^ S)) (pow_pos p _) ?_))
  · simp [eval_prod, w, hv, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]; ring
  · grw [this, v₁]
    rwa [div_pow, one_pow, mul_one_div, ← lt_div_iff₀ (by positivity), one_div_div]

variable (ι) in
theorem exists_lemniscatePointCount {R : ℝ} (o : 1 ≤ R) : ∃ C > (0 : ℝ), ∀ l : ι → Cl, (∀ i, ‖l i‖ ≤ R ∧ 1 ≤ R * ‖l i‖) → (∃ i, l i = 1) → ∀ s ≥ 1,
    ∃ D Q, IsLemniscate D Q ∧ D ≤ C * s ∧ (∀ i, wall (l i) ∣ Q) ∧ (∀ t, ‖t‖ ^ D = ‖Q.eval t‖ → ∀ i, 1 ≤ R * (2 * ‖(wall (l i)).eval t‖)) ∧
      ∀ u : Cl, ‖u‖ = 1 → ∃ t, t ^ D = u * Q.eval t ∧ ‖1 - t‖ ≤ exp (-s) := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (R * R) one_lt_two
  set T := ∑ _i : ι, (L * Fintype.card ι + 1) ^ Fintype.card ι
  refine ⟨(L + 4) * T + 1, by positivity, ?_⟩
  rintro l hl ⟨i₀, one⟩ s s₁
  choose m m₁ m₂ using exists_weights (‖l ·‖) L
  set S := L + 2 * ⌈s⌉₊ with hS
  have S₀ : S ≠ 0 := by positivity
  have : exp s < 2 ^ S / R := by
    rw [lt_div_iff₀ (by positivity), hS, pow_add, pow_mul, mul_comm]
    refine mul_lt_mul (by nlinarith) ?_ (exp_pos _) (by positivity)
    calc exp s ≤ exp 1 ^ ⌈s⌉₊ := by simp [Nat.le_ceil]
      _ ≤ _ := by gcongr; linarith [exp_one_lt_d9]
  obtain ⟨c, c₁, c₂⟩ : ∃ c : Cl, exp s < ‖c‖ ∧ ‖c‖ < 2 ^ S / R :=
    exists_nnnorm_between (a := ⟨_, (exp_pos s).le⟩) (b := ⟨2 ^ S / R, by positivity⟩) this
  set P := ∏ j, wall (l j) ^ m j
  set Q := C c * (1 - X) * P ^ S
  set D := S * ∑ j, m j + 1
  have l₀ (i) : l i ≠ 0 := fun z => by have := (hl i).2; norm_num [z] at this
  have key {t} (e : ‖t‖ ^ D = ‖Q.eval t‖) (i) := norm_le_wall o hl hL.le (m₂ i) c₂ e
  refine ⟨D, Q, ⟨?_, ?_, fun e => by simpa [wall, one] using key e i₀⟩, ?_, fun i => ?_, fun t e i => ?_, fun u u₁ => ?_⟩
  · have d (j) : (wall (l j)).natDegree ≤ 1 := by unfold wall; compute_degree
    have : P.natDegree < ∑ j, m j := (natDegree_prod_le ..).trans_lt (sum_lt_sum (fun j _ => by grw [natDegree_pow, d, mul_one])
      ⟨i₀, mem_univ _, by simpa [wall, one] using (m₂ i₀).pos⟩)
    calc _ ≤ 1 + S * P.natDegree := natDegree_mul_le_of_le (by compute_degree) natDegree_pow_le
      _ < _ := by rw [add_comm]; unfold D; gcongr
  · have : c ≠ 0 := norm_pos_iff.1 ((exp_pos s).trans c₁)
    simp [Q, P, eval_prod, wall, prod_eq_zero_iff, l₀, this]
  · have a : ((∑ j, m j : ℕ) : ℝ) ≤ T := mod_cast sum_le_sum fun j _ => m₁ j
    have b : (S : ℝ) ≤ (L + 4) * s := by push_cast [S]; nlinarith [Nat.ceil_lt_add_one (a := s) (by positivity), L.cast_nonneg (α := ℝ)]
    grw [Nat.cast_succ, Nat.cast_mul, a, b]; linarith
  · exact (((dvd_pow_self _ (m₂ i).ne_bot).trans (dvd_prod_of_mem (fun j => wall (l j) ^ m j) (mem_univ i))).pow S₀).mul_left _
  · have k := key e i
    have p := norm_nonneg ((wall (l i)).eval t)
    have : ‖l i‖ * ‖1 - t‖ ≤ 2 * ‖(wall (l i)).eval t‖ := le_trans (by simp [wall]) (sub_le (a := (wall (l i)).eval t) (by linarith) k)
    refine le_trans (by simp) (add_le (a := t) (b := 1 - t) (by nlinarith) ?_)
    grw [← this, ← mul_assoc, ← (hl i).2, one_mul]
  · by_contra! h
    have J := Flat.jet (a := 1) (g := X ^ D - C u * Q) (n := 2) (fun t e => h t (by simpa [sub_eq_zero] using e)) (exp_pos _) 1 one_lt_two
    have P₁ : P.eval 1 = 1 := by simp [P, eval_prod, wall]
    have : ‖D + u * c‖ = ‖u * c‖ := norm_eq_of_lt (by
      simpa [u₁] using ((IsUltrametricDist.norm_natCast_le_one Cl D).trans (one_le_exp (by positivity))).trans_lt c₁)
    rw [taylor_coeff_one] at J
    simp [Q, P₁, derivative_X_pow, this, u₁, exp_neg, mul_inv_le_iff₀ (exp_pos s)] at J
    linarith

end SteinbergRankThree.Coordinates.Many.Mean
