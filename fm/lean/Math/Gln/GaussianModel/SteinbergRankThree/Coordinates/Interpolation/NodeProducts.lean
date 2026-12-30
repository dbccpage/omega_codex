import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Potential

noncomputable section

namespace SteinbergRankThree.Coordinates
open Real Finset intervalIntegral

namespace Share

theorem count_periodic {P : ℕ → Prop} [DecidablePred P] {q : ℕ} (p : 0 < q) (h : ∀ k, P (q + k) ↔ P k) (k : ℕ) :
    |Nat.count P k - (k / q * Nat.count P q : ℝ)| ≤ Nat.count P q := by
  induction k using Nat.strong_induction_on with | _ k a
  obtain l | l := le_total k q
  · exact abs_sub_le_of_nonneg_of_le (by positivity) (mod_cast Nat.count_monotone P l) (by positivity)
      (mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (mod_cast l) (by positivity)))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
    convert a k (by omega) using 2
    simp only [Nat.count_add, h]; push_cast; field_simp; ring

theorem integrable {f : ℝ → ℝ} (h : Monotone f) {a b : ℝ} (p : 0 < a) (q : 0 < b) : IntervalIntegrable (fun r => f r / r) MeasureTheory.volume a b :=
  h.intervalIntegrable.mul_continuousOn (continuousOn_id.inv₀ fun _ m => ((lt_min p q).trans_le m.1).ne')

theorem monotone_ite (d : ℝ) : Monotone fun r => if d ≤ r then (1 : ℝ) else 0 := fun a b l => by grind

theorem integral_ite (d : ℝ) {a b : ℝ} (p : 0 < a) (q : 0 < b) : ∫ r in a..b, (if d ≤ r then 1 else 0) / r = log (max b d) - log (max a d) := by
  refine integral_eq_sub_of_hasDeriv_right (f := fun r => log (max r d))
    (.log (by fun_prop) fun r m => (lt_max_of_lt_left ((lt_min p q).trans_le m.1)).ne') (fun r m => ?_) (integrable (monotone_ite d) p q)
  split_ifs with l
  · rw [one_div]
    exact (hasDerivAt_log ((lt_min p q).trans m.1).ne').hasDerivWithinAt.congr (fun x k => by rw [max_eq_left (l.trans (le_of_lt k))]) (by simp [l])
  · rw [zero_div]
    exact ((hasDerivAt_const r (log d)).congr_of_eventuallyEq ((eventually_le_nhds (not_le.1 l)).mono fun x k => by simp [k])).hasDerivWithinAt

end Share

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {z : Fin 3 → F} {B ρ r : ℝ} {m : ℕ} {x : Row}

@[irreducible] def slack (B : ℝ) : ℕ := ⌈100 * (ℓ * B) ^ 10⌉₊

namespace Share

def vol (z : Fin 3 → F) (m : ℕ) (r : ℝ) : ℝ := rowVol {x | x ∈ levelSubgroup₈ m ∧ ‖dot z x‖ ≤ r}

def gap (B : ℝ) (m k : ℕ) : ℝ := ℓ ^ m / (B * ℓ * (k + 1))

variable (h : HasBoundedDistortion z B)
include h

theorem vol_mono : Monotone (vol z m) := fun _ b l => RowVol.mono (fun _ k => ⟨k.1, k.2.trans l⟩) fun _ k => h.disc_subset b k.2

theorem vol_le : vol z m r ≤ discVol z r := by rw [discVol]; exact RowVol.mono (fun _ k => k.2) (h.disc_subset r)

theorem vol_eq (l : B * r ≤ ℓ ^ m) : vol z m r = discVol z r := by
  rw [discVol, vol]; congr 1; ext x
  exact and_iff_right_of_imp fun k => (mem_closedBall_zero_iff.1 (h.disc_subset r k)).trans l

theorem norm_le (c : x ∈ levelSubgroup₈ m) : ‖dot z x‖ ≤ B * ℓ ^ m := (h x).1.trans (mul_le_mul_of_nonneg_left c h.pos.le)

theorem vol_large (l : B * ℓ ^ m ≤ r) : vol z m r = ℓ ^ (3 * m) := by
  rw [← RowVol.rowVol_rowBall, vol]; congr 1; ext x
  exact and_iff_left_of_imp fun k => (norm_le h k).trans l

theorem abs_count_nodes_sub_le (c : x ∈ levelSubgroup₈ m) (p : 0 < r) (k : ℕ) :
    |Nat.count (fun t => ‖dot z (x - node m t)‖ ≤ r) k - k / ℓ ^ (3 * m) * vol z m r| ≤ (B ^ 2 * ℓ) ^ 3 := by
  classical
  have q := RowVol.pos
  have b := h.pos
  have e : ∃ s : ℕ, B * (ℓ ^ m / ℓ ^ s) ≤ r := (pow_unbounded_of_one_lt (B * ℓ ^ m / r) RowVol.one_lt).imp fun s l => by
    rw [← mul_div_assoc, div_le_comm₀ (by positivity) p]; exact l.le
  obtain ⟨s, l, n⟩ : ∃ s : ℕ, B * (ℓ ^ m / ℓ ^ s) ≤ r ∧ ∀ t < s, ¬B * (ℓ ^ m / ℓ ^ t) ≤ r := ⟨_, Nat.find_spec e, fun _ => Nat.find_min e⟩
  set P := fun t => ‖dot z (x - node m t)‖ ≤ r
  let S := (· - x) ⁻¹' {y | y ∈ levelSubgroup₈ m ∧ ‖dot z y‖ ≤ r}
  have i (t) : node m t ∈ S ↔ P t := by simp [S, P, sub_mem (node_mem m t) c, norm_sub_rev]
  have o (u) (a : u ∈ S) (y) (d : ‖y - u‖ ≤ (ℓ : ℝ) ^ m / ℓ ^ s) : y ∈ S := by
    refine ⟨RowVol.mem_rowBall_of_norm_sub_le (s := s) a.1 (by simpa), ?_⟩
    beta_reduce
    rw [← sub_add_sub_cancel y u, map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (by grw [(h _).1, d, l]) a.2)
  have v : vol z m r = Nat.count P (ℓ ^ (3 * s)) * (ℓ ^ m / ℓ ^ s) ^ 3 := by
    rw [vol, ← RowVol.translate x, RowVol.eq_count (S := S) (fun y a => by simpa using add_mem a.1 c) o]; simp only [i]
  have f := count_periodic (P := P) (q := ℓ ^ (3 * s)) (Nat.pos_of_neZero _) (fun t => by
    simp only [← i]; constructor <;> exact fun a => o _ a _ (norm_node_sub_le.2 (by simp [Nat.ModEq]))) k
  refine le_trans (le_of_eq ?_) (f.trans ?_)
  · rw [v]; congr 2; push_cast; simp only [pow_mul']; field_simp
  obtain _ | s := s
  · exact le_trans (b := 1) (mod_cast Nat.count_le _) (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.one_le) RowVol.one_lt.le))
  · refine le_of_mul_le_mul_right (v.symm.trans_le ?_) (by positivity)
    grw [vol_le h, h.discVol_le p.le, (not_le.1 (n s s.lt_succ_self)).le]
    exact le_of_eq (by rw [pow_succ _ s]; field_simp)

theorem gap_pos (m k) : 0 < gap B m k := by have := h.pos; have := RowVol.pos; unfold gap; positivity

theorem gap_le {i t k : ℕ} (a : i ≤ k) (c : t ∈ (range (k + 1)).erase i) : gap B m k ≤ ‖dot z (node m i - node m t)‖ := by
  have q := RowVol.pos
  have b := h.pos
  rw [mem_erase, mem_range] at c
  have l : k + 1 < ℓ ^ (3 * (Nat.log ℓ (k + 1) + 1)) :=
    (Nat.lt_pow_succ_log_self (Fact.out : ℓ.Prime).one_lt _).trans_le (Nat.pow_le_pow_right (Nat.pos_of_neZero _) (by omega))
  have n := not_le.1 fun e => c.1 ((norm_node_sub_le (m := m).1 e).eq_of_lt_of_lt (lt_trans (by omega) l) (c.2.trans l)).symm
  have u : (ℓ : ℝ) ^ Nat.log ℓ (k + 1) ≤ k + 1 := mod_cast Nat.pow_log_le_self ℓ k.succ_ne_zero
  rw [gap, mul_assoc, mul_comm B, ← div_div, div_le_iff₀' b]
  refine le_trans ?_ (n.le.trans (h _).2)
  rw [pow_succ']; gcongr

theorem error_le (k : ℕ) : ((B ^ 2 * ℓ) ^ 3 + 1) * log (B ^ 2 * ℓ * (k + 1)) ≤ (slack B * log (k + 2) - 1) / 2 := by
  have q := RowVol.one_lt.le
  have b := h.one_le
  have s : 100 * (B ^ 2 * ℓ) ^ 4 ≤ slack B := by
    grw [slack, ← Nat.le_ceil, mul_comm (ℓ : ℝ), mul_pow, mul_pow, ← pow_mul]; gcongr <;> norm_num
  have o : 1 ≤ B ^ 2 * ℓ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ b) q
  generalize B ^ 2 * ℓ = Q at *
  have l : 1 / 2 ≤ log (k + 2) := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (by simp))
  have a : log (Q * (k + 1)) ≤ 3 * Q * log (k + 2) := by
    rw [log_mul (by positivity) (by positivity)]
    nlinarith [log_le_self (x := Q) (by positivity), log_le_log (x := k + 1) (y := k + 2) (by positivity) (by simp)]
  have c : Q ^ 3 + 1 ≤ 2 * Q ^ 3 := by linarith [one_le_pow₀ (n := 3) o]
  grw [a, c, ← s]
  nlinarith [one_le_pow₀ (n := 4) o]

theorem sum_log (c : x ∈ levelSubgroup₈ m) {i k : ℕ} (a : i ≤ k) (l : gap B m k ≤ ρ) :
    |∑ t ∈ (range (k + 1)).erase i, log (max ρ ‖dot z (x - node m t)‖) - k * log (B * ℓ ^ m) +
      k / ℓ ^ (3 * m) * ∫ r in ρ..B * ℓ ^ m, vol z m r / r| ≤ (slack B * log (k + 2) - 1) / 2 := by
  have q := RowVol.pos
  have b := h.pos
  have g := gap_pos h m k
  have p := g.trans_le l
  have P : 0 < B * ℓ ^ m := by positivity
  have a := mem_range_succ_iff.2 a
  have d (t) := norm_le h (sub_mem c (node_mem m t))
  let n (r : ℝ) : ℝ := ∑ t ∈ (range (k + 1)).erase i, if ‖dot z (x - node m t)‖ ≤ r then 1 else 0
  refine le_trans (b := |∫ r in ρ..B * ℓ ^ m, (k / ℓ ^ (3 * m) * vol z m r - n r) / r|) (le_of_eq ?_) (le_trans ?_ (error_le h k))
  · simp only [sub_div, mul_div_assoc]
    rw [integral_sub ((integrable (vol_mono h) p P).const_mul _) (integrable (f := n) (fun _ _ l => sum_le_sum fun _ _ => monotone_ite _ l) p P),
      integral_const_mul]
    simp only [n, sum_div]
    rw [integral_finsetSum fun _ _ => integrable (monotone_ite _) p P]
    simp only [integral_ite _ p P, max_eq_left (d _), sum_sub_distrib, sum_const, card_erase_of_mem a, card_range, Nat.succ_sub_one, nsmul_eq_mul]
    congr 1; ring
  obtain u | u := le_total (B * ℓ ^ m) ρ
  · rw [integral_congr (g := fun _ => 0) fun r v => ?_, integral_zero, abs_zero]
    · refine mul_nonneg (by positivity) (log_nonneg ?_)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.one_le) RowVol.one_lt.le) (by simp)
    · have v := (le_min u le_rfl).trans v.1
      simp only [n, (d _).trans v, vol_large h v]; simp [card_erase_of_mem a, q.ne']
  refine (norm_integral_le_of_norm_le (E := ℝ) (g := fun r => ((B ^ 2 * ℓ) ^ 3 + 1) / r) u (.of_forall fun r v => ?_) (integrable monotone_const p P)).trans ?_
  · have v := p.trans v.1
    rw [norm_div, norm_of_nonneg v.le, norm_eq_abs]
    gcongr
    have f := abs_le.1 (abs_count_nodes_sub_le h c v k)
    rw [Nat.count_eq_card_filter_range, ← sum_boole] at f
    simp only [n, sum_erase_eq_sub a, sum_range_succ, abs_le]
    split_ifs <;> constructor <;> linarith
  · simp only [div_eq_mul_inv]
    rw [integral_const_mul, integral_inv_of_pos p P]
    gcongr _ * log ?_
    grw [← l, gap]; exact le_of_eq (by field_simp)

theorem ratio (c : x ∈ levelSubgroup₈ m) {i k : ℕ} (a : i ≤ k) (l : gap B m k ≤ ρ) : ∃ e, |e| ≤ slack B * log (k + 2) - 1 ∧
    ∏ t ∈ (range (k + 1)).erase i, max ρ ‖dot z (x - node m t)‖ =
      exp (e + k / ℓ ^ (3 * m) * ∫ r in gap B m k..ρ, vol z m r / r) * ∏ t ∈ range k, ‖dot z (node m k - node m t)‖ := by
  have g := gap_pos h m k
  have p := g.trans_le l
  have u := abs_le.1 (sum_log h c a l)
  have v := abs_le.1 (sum_log h (node_mem m k) (le_refl k) le_rfl)
  rw [← integral_add_adjacent_intervals (integrable (vol_mono h) g p) (integrable (vol_mono h) p (mul_pos h.pos (pow_pos RowVol.pos m)))] at v
  have e : ∏ t ∈ range k, ‖dot z (node m k - node m t)‖ = ∏ t ∈ (range (k + 1)).erase k, max (gap B m k) ‖dot z (node m k - node m t)‖ :=
    prod_congr (by simp [range_add_one]) fun t c => (max_eq_right (gap_le h le_rfl c)).symm
  have f {r : ℝ} (p : 0 < r) (s : Finset ℕ) (d : ℕ → ℝ) : ∏ t ∈ s, max r (d t) = exp (∑ t ∈ s, log (max r (d t))) := by
    simp only [exp_sum, exp_log (lt_max_of_lt_left p)]
  simp only [e, f p, f g, ← exp_add, exp_eq_exp, ← sub_eq_iff_eq_add, exists_eq_right', abs_le]
  constructor <;> linarith

end Share

open Share

def binomNorm (z : Fin 3 → F) (m k : ℕ) (x : Row) (ρ : ℝ) : ℝ :=
  ∏ i ∈ Finset.range k, max ρ ‖dot z (x - node m i)‖ / ‖dot z (node m k - node m i)‖

theorem HasBoundedDistortion.binomNorm_le (h : HasBoundedDistortion z B) (c : x ∈ levelSubgroup₈ m) (p : 0 ≤ ρ) (k : ℕ) :
    binomNorm z m k x ρ ≤ (k + 2) ^ slack B * Real.exp (k / ℓ ^ (3 * m) * potential z ρ) := by
  have g := gap_pos h m k
  obtain ⟨e, l, E⟩ := ratio h c (le_refl k) (le_max_right ρ _)
  rw [range_add_one, erase_insert (by simp)] at E
  rw [binomNorm, prod_div_distrib]
  refine div_le_of_le_mul₀ (by positivity) (by positivity) (le_trans (by gcongr; exact le_max_left ..) (E.trans_le ?_))
  rw [exp_add]
  gcongr ?_ * exp (_ * ?_) * _
  · rw [← le_log_iff_exp_le (by positivity), log_pow]; linarith [le_abs_self e]
  obtain u | u := le_total ρ (gap B m k)
  · simp [u, potential_nonneg]
  · rw [max_eq_left u]
    refine (integral_mono_on u (Share.integrable (vol_mono h) g (g.trans_le u)) (h.integrable ..)
      fun r v => div_le_div_of_nonneg_right (vol_le h) (g.le.trans v.1)).trans ?_
    simp [← h.potential_sub, potential_nonneg]

theorem HasBoundedDistortion.le_prod_erase (h : HasBoundedDistortion z B) (p : 0 ≤ ρ) (l : B * ρ ≤ ℓ ^ m) {i k : ℕ} (a : i ≤ k) :
    Real.exp (k / ℓ ^ (3 * m) * potential z ρ) * ∏ t ∈ Finset.range k, ‖dot z (node m k - node m t)‖ ≤
      (k + 2) ^ slack B * ∏ t ∈ (Finset.range (k + 1)).erase i, max ρ ‖dot z (node m i - node m t)‖ := by
  have g := gap_pos h m k
  have b := h.pos
  have q := RowVol.pos
  obtain ⟨e, s, E⟩ := ratio h (node_mem m i) a (le_max_right ρ _)
  rw [prod_congr rfl fun t c => by rw [max_assoc, max_eq_right (gap_le h a c)]] at E
  rw [E, ← mul_assoc, ← exp_log (x := (k + 2) ^ slack B) (by positivity), ← exp_add, log_pow]
  gcongr exp ?_ * _
  have u : k / ℓ ^ (3 * m) * potential z (gap B m k) ≤ 1 := by
    grw [h.potential_le g.le]
    calc _ = k / (ℓ * (k + 1) : ℝ) ^ 3 := by rw [gap, pow_mul']; field_simp
      _ ≤ _ := div_le_one_of_le₀ (mod_cast k.le_succ.trans ((Nat.le_mul_of_pos_left _ (Nat.pos_of_neZero ℓ)).trans
        (Nat.le_self_pow three_ne_zero _))) (by positivity)
  have v : potential z ρ - potential z (gap B m k) ≤ ∫ r in gap B m k..max ρ (gap B m k), vol z m r / r := by
    obtain u | u := le_total ρ (gap B m k)
    · simp [u, h.potential_mono u]
    · rw [max_eq_left u, h.potential_sub]
      exact (integral_congr fun r v => by rw [vol_eq h (by grw [v.2, max_eq_right u, l])]).le
  grw [← v]
  linarith [neg_abs_le e]

end SteinbergRankThree.Coordinates
