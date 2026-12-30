import Gln.GaussianModel.Ramanujan.Labels.Digits.CellsAndDigits
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section

namespace RamanujanBound.Labels.Digits
open Finset

theorem floor_of_mul {M q : ℕ} {r : ℝ} (pos : 0 < q) (e : M = q * r) (x : ℝ) : ⌊r * x⌋ = ⌊M * x⌋ / q := by
  rw [← Int.floor_div_natCast, e]; congr 1; field_simp

theorem nonempty_real {b : ℕ} (two : 2 ≤ b) : Nonempty (Base ℝ b) := by
  have pos : 0 < b := by omega
  have : NeZero b := ⟨pos.ne'⟩
  have p (j : ℕ) : (0 : ℝ) < b ^ j := by positivity
  have up (j : ℕ) (x : ℝ) : ⌊b ^ j * x⌋ = ⌊b ^ (j + 1) * x⌋ / b := by
    simpa using floor_of_mul (M := b ^ (j + 1)) (r := b ^ j) pos (by push_cast; ring) x
  refine ⟨{
    two_le := two
    cut j x := ⌊b ^ j * x⌋ / b ^ j
    dig j x := ⌊b ^ (j + 1) * x⌋
    unit j := 1 / b ^ (j + 1)
    scale M := (M : ℝ)⁻¹
    cut_succ j x := ?_, norm_sub j x := ?_, of_succ {j x y} h := ?_, digitAdd j x k := ?_, count j z ρ one := ?_, measurable j z := ?_
    norm_scale {M x} h := ?_, free {M q n} e := ?_, edge {M q j} t hq e := ?_, ultra {u _ _ _} _ := ?_ }⟩
  · rw [← Int.cast_natCast (ZMod.val _), ZMod.val_intCast, up j, Int.emod_def]; push_cast; field_simp; ring
  · rw [show x - ⌊b ^ j * x⌋ / b ^ j = Int.fract (b ^ j * x) / b ^ j by rw [Int.fract, sub_div, mul_div_cancel_left₀ _ (p j).ne'],
      Real.norm_of_nonneg (div_nonneg (Int.fract_nonneg _) (p j).le)]
    gcongr; exact (Int.fract_lt_one _).le
  · rw [div_left_inj' (p _).ne', Int.cast_inj] at h
    rw [up j, up j, h]; simp
  · rw [mul_add, mul_one_div, mul_div_cancel₀ _ (p _).ne']; simp
  · refine ⟨(Icc ⌊b ^ j * z - ρ⌋ ⌊b ^ j * z + ρ⌋).image fun k : ℤ => (k : ℝ) / b ^ j, ?_, fun x h => mem_image_of_mem _ ?_⟩
    · have : ⌊b ^ j * z - ρ⌋ ≤ ⌊b ^ j * z + ρ⌋ := Int.floor_mono (by linarith)
      grw [card_image_le]
      rw [← Int.cast_natCast, Int.card_Icc_of_le _ _ (by omega)]; push_cast
      linarith [Int.floor_le (b ^ j * z + ρ), Int.lt_floor_add_one (b ^ j * z - ρ)]
    · rw [Real.norm_eq_abs, abs_sub_le_iff, le_div_iff₀' (p j), le_div_iff₀' (p j)] at h
      exact mem_Icc.2 ⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩
  · exact measurableSet_eq_fun (m := Real.measurableSpace) (by fun_prop) measurable_const
  · rw [norm_mul, norm_inv, Real.norm_natCast]; exact inv_mul_le_one_of_le₀ (by rw [Real.norm_eq_abs]; exact_mod_cast h) M.cast_nonneg
  · have hq (x : Fin M) : 0 < q := Nat.pos_of_mul_pos_right (e ▸ x.pos)
    refine ⟨fun x => ⟨x.1 % q, Nat.mod_lt _ (hq x)⟩, fun t x y h k => ?_⟩
    have hM := x.pos
    have := hq x
    obtain ⟨m, hm⟩ := Nat.ModEq.dvd (n := q) (congrArg Fin.val h)
    have s : (b : ℝ) ^ n * ((M : ℝ)⁻¹ * y.1 + t) = b ^ n * ((M : ℝ)⁻¹ * x.1 + t) + m := by
      rw [show (y.1 : ℝ) = q * m + x.1 by exact_mod_cast sub_eq_iff_eq_add.1 hm, show (M : ℝ) = q * b ^ n by exact_mod_cast e]; field_simp; ring
    simp only [s, Int.floor_add_intCast, pow_zero, one_mul, div_one, Int.cast_add, add_div] at k
    have : m = b ^ n * (⌊(M : ℝ)⁻¹ * y.1 + t⌋ - ⌊(M : ℝ)⁻¹ * x.1 + t⌋) := by
      apply Int.cast_injective (α := ℝ); push_cast; rw [mul_comm, ← div_eq_iff (p n).ne']; linarith
    exact Fin.ext ((Nat.modEq_of_dvd (by rw [hm, this, ← mul_assoc]; exact (dvd_of_eq (by exact_mod_cast e)).mul_right _)).eq_of_lt_of_lt x.2 y.2)
  · refine ⟨⌊M * t⌋, fun d x z h l => ?_⟩
    have hM : (0 : ℝ) < M := by rw [e]; positivity
    have f := floor_of_mul (M := M) (r := b ^ j) hq (by exact_mod_cast e)
    rw [le_div_iff₀' hM, ← Real.norm_natCast M, ← norm_mul, Real.norm_natCast, mul_sub, mul_add, mul_inv_cancel_left₀ hM.ne', Real.norm_eq_abs,
      abs_le] at l
    rw [f, f, mul_add, mul_inv_cancel_left₀ hM.ne', Int.floor_natCast_add, div_of_not_near hq h]
    have a : ⌊M * z⌋ ≤ ⌊x + M * t + d⌋ := Int.floor_mono (by linarith)
    have b : ⌊x + M * t⌋ ≤ ⌊M * z + d⌋ := Int.floor_mono (by linarith)
    simp only [Int.floor_natCast_add, Int.floor_add_natCast] at a b
    exact abs_le.2 (by omega)
  · have := IsUltrametricDist.norm_add_le_max (1 : ℝ) 1
    norm_num at this

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_appr {x : ℚ_[p]} (h : ‖x‖ ≤ 1) (i : ℕ) : ∃ m < p ^ i, ‖x - (m : ℕ)‖ ≤ 1 / p ^ i := by
  let y : ℤ_[p] := ⟨x, h⟩
  exact ⟨y.appr i, y.appr_lt i, by simpa [PadicInt.norm_def] using (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (y.appr_spec i)⟩

theorem nonempty_adic {k : ℕ} (hk : k ≠ 0) : Nonempty (Base ℚ_[p] (p ^ k)) := by
  classical
  have two : 2 ≤ p ^ k := Nat.one_lt_pow hk hp.1.one_lt
  have int (j : ℕ) (m : ℤ) : ‖(m : ℚ_[p])‖ ≤ 1 / (p ^ k : ℕ) ^ j ↔ (((p ^ k) ^ j : ℕ) : ℤ) ∣ m := by
    have := Padic.norm_int_le_pow_iff_dvd (p := p) m (k * j)
    rw [zpow_neg, zpow_natCast] at this; simpa [pow_mul] using this
  have tri {x y z : ℚ_[p]} {ε : ℝ} (h : ‖x‖ ≤ ε) (h' : ‖y‖ ≤ ε) (e : z = x - y) : ‖z‖ ≤ ε := by
    rw [e, sub_eq_add_neg]; exact (Padic.nonarchimedean ..).trans (by simp [h, h'])
  obtain ⟨r, near, same⟩ : ∃ r : ℚ_[p] → ℚ_[p], (∀ x, ‖x - r x‖ ≤ 1) ∧ ∀ x y, ‖x - y‖ ≤ 1 → r x = r y :=
    ⟨fun x => Classical.epsilon (‖x - ·‖ ≤ 1), fun x => Classical.epsilon_spec (p := (‖x - ·‖ ≤ 1)) ⟨x, by simp⟩, fun x y h =>
      congrArg Classical.epsilon (funext fun z => propext ⟨fun l => tri l h (by ring), fun l => tri l (norm_sub_rev x y ▸ h) (by ring)⟩)⟩
  choose num lt spec using fun (j : ℕ) x => exists_appr (near x) (k * j)
  have nb : ‖((p ^ k : ℕ) : ℚ_[p])‖ = ((p ^ k : ℕ) : ℝ)⁻¹ := by simp
  simp only [pow_mul, ← Nat.cast_pow p k] at lt spec
  generalize p ^ k = b at *
  have pos : 0 < b := by omega
  have one : (1 : ℝ) ≤ b := by exact_mod_cast pos
  have small (j : ℕ) : (1 : ℝ) / b ^ j ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one) (by positivity)
  have less (j : ℕ) : (1 : ℝ) / b ^ (j + 1) ≤ 1 / b ^ j := one_div_pow_le_one_div_pow_of_le one j.le_succ
  have key {j x} (m : ℕ) (h : ‖x - r x - m‖ ≤ 1 / b ^ j) : num j x = m % b ^ j :=
    (Nat.mod_eq_of_lt (lt j x)).symm.trans (Nat.modEq_of_dvd ((int j _).1 (tri (spec j x) h (by push_cast; ring))))
  have ultra {j x y} : r x + num j x = r y + num j y ↔ ‖x - y‖ ≤ 1 / b ^ j := by
    refine ⟨fun h => tri (spec j x) (spec j y) (by linear_combination h), fun h => ?_⟩
    have e := same x y (h.trans (small j))
    rw [key (x := y) (num j x) (tri (spec j x) h (by rw [e]; ring)), e, Nat.mod_eq_of_lt (lt j x)]
  refine ⟨{
    two_le := two
    cut j x := r x + num j x
    dig j x := (num (j + 1) x / b ^ j : ℕ)
    unit j := b ^ j
    scale _ := 1
    cut_succ j x := ?_, norm_sub j x := sub_sub x _ _ ▸ spec j x, of_succ {j x y} h := ?_, digitAdd j x m := ?_, count j z ρ l := ?_
    measurable j z := ?_, norm_scale _ := by simpa using Padic.norm_int_le_one _
    free {M q n} e := ?_, edge {M q j} t hq e := ?_, ultra := ultra.2 }⟩
  · rw [ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow_succ b j ▸ lt (j + 1) x)), key _ ((spec (j + 1) x).trans (less j)), add_assoc]
    congr 1; exact_mod_cast (Nat.mod_add_div' _ _).symm
  · refine ⟨ultra.2 ((ultra.1 h).trans (less j)), ?_⟩
    rw [same x y ((ultra.1 h).trans (small _)), add_right_inj, Nat.cast_inj] at h
    rw [h]
  · have e : r (x + m * b ^ j) = r x := same _ _ (by simpa using Padic.norm_int_le_one (p := p) (m * b ^ j))
    rw [key (num (j + 1) x + m * b ^ j) (by convert spec (j + 1) x using 2; push_cast; rw [e]; ring), pow_succ, Nat.mod_mul_right_div_self,
      Nat.add_mul_div_right _ _ (by positivity)]
    simp
  · have p₁ : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
    obtain ⟨i, lo, hi⟩ := exists_nat_pow_near l p₁
    refine ⟨(range (p ^ i)).image fun m : ℕ => r (z + m * b ^ j / p ^ i) + num j (z + m * b ^ j / p ^ i), ?_, fun x h => ?_⟩
    · grw [card_image_le]; simp; linarith
    have e : ‖(x - z) * p ^ i / b ^ j‖ = ‖x - z‖ * b ^ j / p ^ i := by simp [nb]; ring
    obtain ⟨m, hm, h⟩ := exists_appr (p := p) (x := (x - z) * p ^ i / b ^ j) ((Padic.norm_le_pow_iff_norm_lt_pow_add_one _ 0).2 (by
      rw [e, zero_add, zpow_one, div_lt_iff₀' (by positivity)]; exact ((le_div_iff₀ (by positivity)).1 h).trans_lt hi)) i
    refine mem_image.2 ⟨m, mem_range.2 hm, (ultra.2 ?_).symm⟩
    have : (p : ℚ_[p]) ≠ 0 := by simp [hp.1.ne_zero]
    have : (b : ℚ_[p]) ≠ 0 := by simp [pos.ne']
    rw [show x - (z + m * b ^ j / p ^ i) = ((x - z) * p ^ i / b ^ j - m) * (b ^ j / p ^ i) by field_simp; ring, norm_mul]
    grw [h]; apply le_of_eq; simp [nb]; field_simp
  · borelize ℚ_[p]
    obtain e | ⟨y, rfl⟩ := Set.eq_empty_or_nonempty {x | r x + num j x = z}
    · simp [e]
    · simp only [ultra]; exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  · refine ⟨fun x => ⟨x.1 / b ^ n, Nat.div_lt_of_lt_mul (by simp [mul_comm, ← e])⟩, fun t x y h k => ?_⟩
    have z (x) : num 0 x = 0 := by simpa using lt 0 x
    have s : r (y.1 + t) = r (x.1 + t) := same _ _ (by simpa using Padic.norm_int_le_one (p := p) (y.1 - x.1))
    have := ultra.1 (congrArg₂ (· + ·) s (show (num n (y.1 + t) : ℚ_[p]) = num n (x.1 + t) by simpa [z] using k.symm))
    exact Fin.ext (Nat.ext_div_modEq (congrArg Fin.val h) (Nat.modEq_of_dvd ((int n _).1 (by simpa using this))))
  · refine ⟨0, fun d x z h l => ultra.2 (l.trans ?_)⟩
    have : d ≤ q := by have := lt_of_not_near hq h; omega
    grw [this, e]; apply le_of_eq; push_cast; field_simp

end RamanujanBound.Labels.Digits
