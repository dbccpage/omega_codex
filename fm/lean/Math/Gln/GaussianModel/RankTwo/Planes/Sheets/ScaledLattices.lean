import Gln.GaussianModel.RankTwo.Planes.Sheets.Ideals
import Gln.GaussianModel.RankTwo.Planes.ColouredLattices.ScaledLattice
import Gln.GaussianModel.RankTwo.Planes.Equivalences

noncomputable section
namespace RankTwoForms.Planes.Sheets
open Lattices Real Filter
variable {P : Problem} {i : ℤ} {l : ℝ}

def start (e c : Cls) : ℕ := ∑ i, ((e i).natAbs + (c i).natAbs)
abbrev first (P : Problem) : ℤ := start P.sheet (P.s * P.w).cls
abbrev problemExponentAt (P : Problem) (i : ℤ) := expo (wide P.sheet) (wide (P.s * P.w).cls + i)

theorem expo_wide_nonneg {e c : Cls} (z : 0 ≤ i) (h : ∀ m, (e m).natAbs + (c m).natAbs ≤ i) (j) : 0 ≤ expo (wide e) (wide c + i) j := by
  rintro (_ | m) <;> [skip; have := h m] <;> fin_cases j <;> simp [expo] <;> omega

theorem problemExponentAt_nonneg (h : first P ≤ i) (j) : 0 ≤ problemExponentAt P i j := expo_wide_nonneg ((Int.natCast_nonneg _).trans h) (fun m =>
  le_trans (Int.ofNat_le.2 (Finset.single_le_sum (f := fun m => (P.sheet m).natAbs + ((P.s * P.w).cls m).natAbs) (by simp) (Finset.mem_univ m))) h) j

theorem absNorm_natIdeal {a} (p : 0 ≤ a) : (natIdeal a).absNorm = exp (∑ i, a i * log (datum.aux i).asIdeal.absNorm) := by
  rw [natIdeal, map_prod, Nat.cast_prod, exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le (p i)
  rw [e, Int.cast_natCast, exp_nat_mul, exp_log (mod_cast (datum.aux_prime i).pos)]; simp

theorem log_mu : Leg.mu.log.1 = ∑ i, log (datum.aux i).asIdeal.absNorm := exp_injective <| by
  have a := absNorm_natIdeal zero_le_one
  have b := Leg.mu.archNorm_val
  simp only [natIdeal, Pi.one_apply, Int.toNat_one, pow_one, ← datum.span_mu, Int.cast_one, one_mul] at a
  rw [Leg.val_mu, toAdele_fst, archNorm_int] at b
  rw [← a]; simpa [intNorm, auxMu] using b.symm

@[simps B s w α] def board (P : Problem) (i : ℤ) : Board where
  __ := P
  area := P.s * P.w * .mu ^ max i (first P)
  ideal j := natIdeal (problemExponentAt P (max i (first P)) j)
  aux := (Finite.exists_le fun z : _ × _ => (problemExponentAt P (max i (first P)) z.1 z.2).toNat).imp fun n h j =>
    (mem_natIdeal (problemExponentAt_nonneg le_sup_right j)).2 (weaken (mu_mem n) fun m => Int.toNat_le.1 (h (j, m)))
  volume := by
    have h := problemExponentAt_nonneg (le_max_right i (first P))
    generalize max i _ = i at h
    have e m : (problemExponentAt P i 0 m + problemExponentAt P i 1 m : ℝ) = wide (P.s * P.w).cls m + i := by norm_cast; simp only [problemExponentAt, expo, Matrix.cons_val, Pi.add_apply, Pi.intCast_apply, Int.cast_id]; omega
    have z : (Leg.mu ^ i).log = i • Leg.mu.log := rfl
    rw [Fin.prod_univ_two, Nat.cast_mul, absNorm_natIdeal (h 0), absNorm_natIdeal (h 1), ← exp_add, ← Finset.sum_add_distrib]
    simp only [← add_mul, e]; simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← log_mu]
    simp [auxNorm, Leg.cls, z, Leg.toReal, ← exp_add, Leg.cls_mu]; ring

theorem board_area (h : first P ≤ i) : (board P i).area = P.s * P.w * .mu ^ i := by simp only [board, max_eq_left h]
theorem board_ideal (h : first P ≤ i) (j) : (board P i).ideal j = natIdeal (problemExponentAt P i j) := by simp only [board, max_eq_left h]
theorem mem_board (h : first P ≤ i) {a} : a ∈ (board P i).pts ↔ ∀ j, (a j : Fld) ∈ ideal (problemExponentAt P i j) := by
  simp only [Board.mem_pts, board_ideal h, mem_natIdeal (problemExponentAt_nonneg h _)]

theorem exists_balance : ∃ T : ℕ, ∀ r : Leg, ∃ k, ‖.unit k * .unit k * r / .real r‖ ≤ T := by
  obtain ⟨T, h⟩ := Finite.exists_le datum.ord
  refine ⟨2 * T + 2, fun r => ⟨(fun i => -⌊r.log.2.1 i / 2⌋, fun i => -(r.cls i / (2 * datum.ord i))), ?_⟩⟩
  simp only [Leg.norm_eq, norm_prod_le_iff, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  refine ⟨by simp [Leg.unit]; positivity, fun i => ?_, fun i => ?_⟩
  · simp [Leg.unit, abs_le]; constructor <;> linarith [Int.floor_le (r.log.2.1 i / 2), Int.lt_floor_add_one (r.log.2.1 i / 2), T.cast_nonneg (α := ℝ)]
  have p : (0 : ℤ) < 2 * datum.ord i := by simpa using datum.ord_pos i
  have := Int.emod_nonneg (r.cls i) p.ne'; have := Int.emod_lt_of_pos (r.cls i) p; have := Int.emod_def (r.cls i) (2 * datum.ord i); have := h i
  rw [Int.norm_eq_abs]; norm_cast; simp [Leg.unit, abs_le]; constructor <;> linarith

theorem exists_skew (R : ℕ) : ∃ C ≥ 1, ∀ (P : Problem) l, (∀ m, |P.sheet m| ≤ R) → P.Bound l → ∀ i, (board P i).Bound (C * l) := by
  obtain ⟨T, h⟩ := exists_balance
  obtain ⟨C, c⟩ := (isCompact_closedBall (1 : Leg) (T + (R + T + 1 : ℕ) * ‖Leg.mu‖)).exists_bound_of_continuousOn (f := (·.root.1)) (by fun_prop)
  refine ⟨max C 1, le_sup_right, fun P l e b i => ?_⟩
  obtain ⟨k, h⟩ := h (P.s * P.w)
  obtain ⟨t, m, lo, hi, E⟩ : ∃ (t : ℤ) (m : ℕ), R + T ≤ m ∧ m ≤ R + T + 1 ∧ max i (first P) = m - (t + t) :=
    ⟨(R + T + 1 - max i (first P)) / 2, R + T + ((R + T - max i (first P)) % 2).toNat, by omega⟩
  obtain ⟨x, v, mem⟩ := has_unit_mul k t
  refine ⟨x, max C 1, fun z => (Leg.isUnit_val _).ne_zero (v.symm.trans (by simp [show x = 0 by simpa using z])), le_sup_right, fun j a n => ?_, ?_,
    by rw [mul_div_cancel_left₀ _ (by positivity)]; exact b.imp fun _ => .imp fun _ => .imp_left fun d => { d with }⟩
  · have p := expo_wide_nonneg (e := P.sheet) (c := (.unit k * .unit k * (P.s * P.w) / .real (P.s * P.w : Leg) : Leg).cls) (i := m) (by simp) (fun i => by
      have := (norm_le_pi_norm _ i).trans ((norm_snd_le _).trans ((norm_snd_le _).trans ((Leg.norm_eq _).ge.trans h)))
      rw [Int.norm_eq_abs] at this; norm_cast at this; have := e i; grind) j
    refine (mem_zero.1 (weaken (mem_mul mem ((mem_natIdeal (problemExponentAt_nonneg le_sup_right j)).1 n)) fun i => ?_)).imp fun _ => Eq.symm
    replace p := p i
    rw [E]; fin_cases j <;> simp [problemExponentAt, expo, Leg.cls] at p ⊢ <;> omega
  have : auxAdele x * (board P i).area.root = (.unit k * .unit k * (P.s * P.w) / .real (P.s * P.w : Leg) * .mu ^ m : Leg).root * (Leg.real (P.s * P.w : Leg)).root := by
    rw [v, ← Leg.root_mul_self, ← Leg.root_mul, ← Leg.root_mul, ← Leg.root_mul]; congr 1
    simp only [board, E]; apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_div, ofMul_zpow, ofMul_pow]; module
  refine (congrArg (‖·.1‖) this).trans_le (norm_mul_le_of_le (le_max_of_le_left (c _ (mem_closedBall_one_iff.2 ?_))) (ArchOf.norm_le_iff.2 fun v => ?_))
  · grw [norm_mul_le', h, norm_pow_le_mul_norm, hi]
  · rw [Leg.root_real, Complex.norm_of_nonneg (by positivity), Leg.coe_mul]; rfl

def skewConst : ℝ := (exists_skew (∑ i, datum.ord i)).choose
theorem one_le_skewConst : 1 ≤ skewConst := (exists_skew _).choose_spec.1

def Tame (P : Problem) (l : ℝ) : Prop := 0 < l ∧ ∀ i, (board P i).Bound (skewConst * l)

theorem Tame.pos (h : Tame P l) : 0 < l := h.1

theorem _root_.RankTwoForms.Planes.Problem.Bound.tame (h : P.Bound l) (z : IsBoundedSheet P.sheet := by exact isBoundedSheet_zero) : Tame P l :=
  ⟨h.pos, (exists_skew _).choose_spec.2 P l (fun m => (z m).trans (Int.ofNat_le.2 (Finset.single_le_sum (by simp) (by simp)))) h⟩

theorem exists_tame (P) : ∃ l, Tame P l := by
  obtain ⟨⟨R, e⟩, l, b⟩ := And.intro (Finite.exists_le fun m => (P.sheet m).natAbs) P.exists_bound
  obtain ⟨C, _, h⟩ := exists_skew R
  have := one_le_skewConst; have := b.pos
  exact ⟨C * l / skewConst, by positivity, by rw [mul_div_cancel₀ _ (by positivity)]; exact h P l (by grind) b⟩

end RankTwoForms.Planes.Sheets
