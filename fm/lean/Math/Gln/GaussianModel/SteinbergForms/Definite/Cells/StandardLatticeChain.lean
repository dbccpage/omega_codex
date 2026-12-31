import Gln.GaussianModel.SteinbergForms.Unitary.Building.ChambersOnWall
import Mathlib.NumberTheory.Padics.ProperSpace

noncomputable section

namespace SteinbergForms.Definite.Cells

open Unitary.Building Finset
open SteinbergForms.Hs (stab)
open scoped MatrixGroups Matrix

variable [Base]

abbrev Vec := Fin n → ℚ_[ℓ]
abbrev Lat := Submodule ℤ_[ℓ] Vec

variable {a : Vec} {x : SL(n, ℚ_[ℓ])} {A N : Lat} {j k k' : ℤ}

theorem n_pos : (0 : ℤ) < n := by positivity
theorem one_lt : (1 : ℝ) < ℓ := mod_cast (Fact.out : Nat.Prime ℓ).one_lt
theorem ell_ne : (ℓ : ℚ_[ℓ]) ≠ 0 := mod_cast NeZero.ne ℓ

theorem vecMul_ne (z : a ≠ 0) (x : SL(n, ℚ_[ℓ])) : a ᵥ* x.1 ≠ 0 := fun e => z (Matrix.eq_zero_of_vecMul_eq_zero (by simp) e)

def move (x : SL(n, ℚ_[ℓ])) : Lat ≃o Lat := (Submodule.orderIsoMapComap (x.transpose.toLin'.restrictScalars ℤ_[ℓ])).symm

def shift (j : ℤ) : Lat ≃o Lat :=
  (Submodule.orderIsoMapComap ((LinearEquiv.smulOfNeZero ℚ_[ℓ] Vec _ (zpow_ne_zero j ell_ne)).restrictScalars ℤ_[ℓ])).symm

theorem mem_move : a ∈ move x A ↔ a ᵥ* x.1 ∈ A := by rw [← Matrix.mulVec_transpose]; rfl
theorem mem_shift : a ∈ shift j A ↔ (ℓ : ℚ_[ℓ]) ^ j • a ∈ A := Iff.rfl

@[simp] theorem move_one (A : Lat) : move 1 A = A := by ext; simp [mem_move]
@[simp] theorem move_move (x y) (A : Lat) : move x (move y A) = move (x * y) A := by ext; simp [mem_move]
@[simp] theorem shift_zero (A : Lat) : shift 0 A = A := by ext; simp [mem_shift]
@[simp] theorem shift_shift (j k) (A : Lat) : shift j (shift k A) = shift (k + j) A := by ext; simp only [mem_shift, zpow_add₀ ell_ne, mul_smul]
theorem shift_move (j x) (A : Lat) : shift j (move x A) = move x (shift j A) := by ext; simp [mem_move, mem_shift, Matrix.smul_vecMul]

theorem smul_mem {c : ℚ_[ℓ]} (le : ‖c‖ ≤ 1) (h : a ∈ A) : c • a ∈ A := A.smul_mem (⟨c, le⟩ : ℤ_[ℓ]) h

theorem le_shift (h : 0 ≤ j) (A : Lat) : A ≤ shift j A := fun _ p =>
  mem_shift.2 (smul_mem (by rw [Padic.norm_p_zpow]; exact zpow_le_one_of_nonpos₀ one_lt.le (by omega)) p)

theorem shift_le (h : j ≤ 0) (A : Lat) : shift j A ≤ A := by simpa using le_shift (neg_nonneg.2 h) (shift j A)

def res (k : ℤ) : Fin n := ⟨(k % n).toNat, by have := Int.emod_lt_of_pos k n_pos; have := n_pos; omega⟩

theorem val_res (k) : ((res k).1 : ℤ) = k % n := Int.toNat_of_nonneg (Int.emod_nonneg _ n_pos.ne')

theorem res_eq : res k = res k' ↔ ∃ j, k' = k + n * j := by
  rw [Fin.ext_iff, ← Int.natCast_inj, val_res, val_res]; exact Int.modEq_iff_add_fac

theorem res_add (k j : ℤ) : res (k + n * j) = res k := (res_eq.2 ⟨j, rfl⟩).symm

@[simp] theorem res_val (l : Fin n) : res l.1 = l :=
  Fin.ext (Int.natCast_inj.1 ((val_res _).trans (Int.emod_eq_of_lt (by positivity) (mod_cast l.2))))

theorem exists_window (c k : ℤ) : ∃ j, c ≤ k + n * j ∧ k + n * j < c + n :=
  ⟨-((k - c) / n), by linarith [Int.mul_ediv_self_le (x := k - c) n_pos.ne'], by linarith [Int.lt_mul_ediv_self_add (x := k - c) n_pos]⟩

def radius (k : ℤ) (i : ℕ) : ℤ := (k - 1 - i) / n

def std (k : ℤ) : Lat where
  carrier := {a | ∀ i, ‖a i‖ ≤ (ℓ : ℝ) ^ radius k i}
  zero_mem' i := by rw [Pi.zero_apply, norm_zero]; positivity
  add_mem' p q i := (IsUltrametricDist.norm_add_le_max ..).trans (max_le (p i) (q i))
  smul_mem' c a p i := (norm_mul c.1 (a i)).trans_le ((mul_le_of_le_one_left (norm_nonneg _) c.2).trans (p i))

theorem mem_std_iff : a ∈ std k ↔ ∀ i : Fin n, a i ≠ 0 → i.1 - n * (a i).valuation < k := forall_congr' fun i => by
  by_cases z : a i = 0
  · simp only [z, norm_zero]; exact iff_of_true (by positivity) (by simp)
  rw [Padic.norm_eq_zpow_neg_valuation z, zpow_le_zpow_iff_right₀ one_lt, radius, Int.le_ediv_iff_mul_le n_pos]
  exact ⟨fun h _ => by linarith, fun h => by linarith [h z]⟩

def height (a : Vec) : ℤ := (type a).1 + n * -(a (type a)).valuation

theorem res_height (a : Vec) : res (height a) = type a := by rw [height, res_add, res_val]

theorem mem_std (z : a ≠ 0) : a ∈ std k ↔ height a < k := by
  rw [mem_std_iff, height]
  refine ⟨fun h => by linarith [h _ (lead_ne_zero z)], fun h i p => ?_⟩
  have e := ord_le p i; have := n_pos; have : (i.1 : ℤ) < n := mod_cast i.2
  simp only [ord, depth, lt_irrefl, ite_false] at e
  split at e
  · nlinarith
  · have : (i.1 : ℤ) ≤ (type a).1 := by omega
    nlinarith

theorem std_mono : Monotone std := fun _ _ h _ p => mem_std_iff.2 fun i z => (mem_std_iff.1 p i z).trans_le h

theorem mem_std_ord (z : a ≠ 0) (l : Fin n) : a ∈ std (l.1 + n * j) ↔ -j < ord l a := by
  have := n_pos; have : ((type a).1 : ℤ) < n := mod_cast (type a).2
  have : (l.1 : ℤ) < n := mod_cast l.2
  rw [mem_std z, height, ord, depth]
  split
  · have : ((type a).1 : ℤ) < l.1 := by omega
    constructor <;> intro h <;> by_contra! <;> nlinarith
  · have : (l.1 : ℤ) ≤ (type a).1 := by omega
    constructor <;> intro h <;> by_contra! <;> nlinarith

theorem shift_std (j k : ℤ) : shift j (std k) = std (k + n * j) := SetLike.ext fun a => mem_shift.trans <| forall_congr' fun i => by
  have e : radius (k + n * j) i = j + radius k i := by rw [radius, radius, add_comm j, ← Int.add_mul_ediv_left _ _ n_pos.ne']; congr 1; ring
  have p := one_pos.trans one_lt
  rw [e, zpow_add₀ p.ne', Pi.smul_apply, smul_eq_mul, norm_mul, Padic.norm_p_zpow, zpow_neg, inv_mul_le_iff₀ (zpow_pos p _)]

theorem move_std : move x (std k) = std k ↔ x ∈ stab (res k) := by
  obtain ⟨j, e⟩ := res_eq.1 (res_val (res k))
  generalize res k = l at *
  subst e
  refine ⟨fun h => mem_stab_of fun i i' z => le_trans ?_ (ord_le z l), fun h => SetLike.ext fun a => ?_⟩
  · have e := congr(Pi.single i 1 ∈ shift (1 - depth l i - j) $h)
    rw [shift_move, shift_std, mem_move, ← row_eq, add_assoc, ← mul_add, mem_std_ord (row_ne_zero x i), mem_std_ord (by simp)] at e
    have := e.mpr (by simp [ord]); omega
  obtain rfl | z := eq_or_ne a 0
  · simp
  rw [mem_move, mem_std_ord z, mem_std_ord (vecMul_ne z x), ord_vecMul h]

theorem sum_radius (h : k ≤ k') : ∑ i : Fin n, radius k' i = ∑ i : Fin n, radius k i + (k' - k) := by
  induction k', h using Int.leInduction with
  | base => simp
  | succ j _ e =>
    have s := sum_range_sub' (radius (j + 1)) n
    have p (i) : radius (j + 1) (i + 1) = radius j i := by unfold radius; congr 1; omega
    have q : radius (j + 1) 0 = radius (j + 1) n + 1 := by rw [radius, radius, ← Int.add_mul_ediv_left _ _ n_pos.ne']; congr 1; omega
    rw [q, sum_congr rfl fun i _ => by rw [p i], sum_sub_distrib, sum_range, sum_range] at s
    omega

theorem le_of_le_move (h : std k ≤ move x (std k')) : k ≤ k' := by
  have p := one_pos.trans one_lt
  have b (i j : Fin n) : ‖x.1 i j‖ ≤ (ℓ : ℝ) ^ (radius k' j - radius k i) := by
    have := mem_move.1 (h (x := Pi.single i ((ℓ : ℚ_[ℓ]) ^ (-radius k i))) fun s => by
      obtain rfl | z := eq_or_ne s i
      · rw [Pi.single_eq_same, Padic.norm_p_zpow, neg_neg]
      · rw [Pi.single_eq_of_ne z, norm_zero]; positivity) j
    rw [Matrix.single_vecMul, Pi.smul_apply, smul_eq_mul, norm_mul, Padic.norm_p_zpow, neg_neg] at this
    rwa [zpow_sub₀ p.ne', le_div_iff₀' (zpow_pos p _)]
  by_contra! lt
  have : ‖x.1.det‖ ≤ (ℓ : ℝ) ^ (k' - k) := by
    rw [Matrix.det_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun s _ => ?_
    have e : k' - k = ∑ i : Fin n, (radius k' i - radius k (s i)) := by
      rw [sum_sub_distrib, Equiv.sum_comp s (radius k ·.1), sum_radius lt.le]; ring
    rw [norm_units_zsmul, norm_prod, e, ← Real.rpow_intCast, Int.cast_sum, Real.rpow_sum_of_pos p]
    gcongr with i
    rw [Real.rpow_intCast]; exact b ..
  rw [x.2, norm_one, one_le_zpow_iff_right₀ one_lt] at this; omega

theorem exists_lower (z : a ≠ 0) : ∃ x : SL(n, ℚ_[ℓ]), height (a ᵥ* x.1) + 1 = height a ∧ ∀ l ≠ type a, x ∈ stab l := by
  obtain ⟨k, e⟩ : ∃ k, type a = k + 1 := ⟨_, (sub_add_cancel ..).symm⟩
  obtain ⟨t, h, -⟩ := Sees.existsUnique (.inr e) z
  refine ⟨wallChamber k t, ?_, e ▸ wallChamber_mem t⟩
  have o := ord_vecMul (wallChamber_mem t k (ne_next k)) a
  simp only [height, ord, h, e, n] at o ⊢
  generalize ((a ᵥ* (wallChamber k t).1) k).valuation = v, (a (k + 1)).valuation = w at *
  have := depth_eq k k; have := depth_eq k (k + 1); have := two_le_m
  obtain p | p := next_val k
  · obtain rfl : v = w := by omega
    rw [p.1]; push_cast; ring
  · obtain rfl : v = w + 1 := by omega
    rw [p.1, p.2]; push_cast; ring

theorem exists_height (z : a ≠ 0) (e : height a = j) (h : k ≤ j) :
    ∃ x : SL(n, ℚ_[ℓ]), height (a ᵥ* x.1) = k ∧ ∀ i ≤ k, j < i + n → x ∈ stab (res i) := by
  induction j, h using Int.leInduction generalizing a with
  | base => exact ⟨1, by simpa, by simp⟩
  | succ j le ind =>
    obtain ⟨x, p, q⟩ := exists_lower z
    obtain ⟨y, r, s⟩ := ind (vecMul_ne z x) (by omega)
    refine ⟨x * y, by simpa using r, fun i u v => mul_mem (q _ fun c => ?_) (s i u (by omega))⟩
    obtain ⟨t, c⟩ := res_eq.1 (c.trans (res_height a).symm)
    have := Int.le_of_dvd (b := n * t) (by omega) (dvd_mul_right _ _); omega

theorem std_succ_le (z : a ≠ 0) (h : a ∈ N) (le : std (height a) ≤ N) : std (height a + 1) ≤ N := fun b p => by
  have s : ‖b (type a) / a (type a)‖ ≤ 1 := by
    by_cases e : b (type a) = 0
    · simp [e]
    have q := mem_std_iff.1 p _ e; have := n_pos
    rw [norm_div, div_le_one (norm_pos_iff.2 (lead_ne_zero z)), ← not_lt, norm_lt_iff (lead_ne_zero z) e]
    unfold height at q; intro; nlinarith
  have q := sub_mem p (smul_mem s ((mem_std z).2 (lt_add_one _)))
  rw [← N.sub_mem_iff_left (smul_mem s h)]
  have e : (b - (b (type a) / a (type a)) • a) (type a) = 0 := by simp [lead_ne_zero z]
  generalize b - _ = d at q e
  obtain rfl | w := eq_or_ne d 0
  · simp
  refine le ((mem_std w).2 (lt_of_le_of_ne (Int.le_of_lt_add_one ((mem_std w).1 q)) fun c => lead_ne_zero w ?_))
  rwa [← res_height, c, res_height]

theorem exists_step {c} (le : c ≤ k) (lt : std k < N) (top : N ≤ std (c + n)) :
    ∃ x, move x (std (k + 1)) ≤ N ∧ ∀ i, c ≤ i → i ≤ k → move x (std i) = std i := by
  obtain ⟨a, p, q⟩ := SetLike.exists_of_lt lt
  have z : a ≠ 0 := fun e => q (by simp [e])
  have t := (mem_std z).1 (top p)
  obtain ⟨x, rfl, s⟩ := exists_height z rfl (not_lt.1 ((mem_std z).not.1 q))
  have f (i) (u : c ≤ i) (v) := move_std.2 (s i v (by omega))
  obtain ⟨N, rfl⟩ := (move x).surjective N
  exact ⟨x, (move x).monotone (std_succ_le (vecMul_ne z x) (mem_move.1 p) ((move x).le_iff_le.1 ((f _ le le_rfl).trans_le lt.le))), f⟩

theorem coe_std (k) : (std k : Set Vec) = Set.univ.pi fun i : Fin n => Metric.closedBall 0 ((ℓ : ℝ) ^ radius k i) :=
  Set.ext fun _ => by simp only [Set.mem_univ_pi, mem_closedBall_zero_iff]; rfl

theorem isCompact_std (k) : IsCompact (std k : Set Vec) := coe_std k ▸ isCompact_univ_pi fun _ => isCompact_closedBall ..

theorem isOpen_std (k) : IsOpen (std k : Set Vec) :=
  coe_std k ▸ isOpen_set_pi Set.finite_univ fun _ _ => IsUltrametricDist.isOpen_closedBall _ (zpow_pos (one_pos.trans one_lt) _).ne'

theorem exists_subset_std {s : Set Vec} (h : IsCompact s) : ∃ k, s ⊆ std k := by
  refine h.elim_directed_cover _ isOpen_std (fun a _ => Set.mem_iUnion.2 ⟨height a + 1, ?_⟩) (Monotone.directed_le fun _ _ h => std_mono h)
  obtain rfl | z := eq_or_ne a 0
  exacts [zero_mem _, (mem_std z).2 (lt_add_one _)]

end SteinbergForms.Definite.Cells
