import Gln.GaussianModel.SteinbergForms.Deformation.Shells.GapBetweenShells
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Defs
import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.Chamber

noncomputable section

namespace SteinbergForms.Deform.Shell

open SteinbergRankThree.Half Filter IsUltrametricDist Matrix SteinbergForms.Lam
open scoped NNReal Matrix.Norms.Elementwise

variable [Datum]

def idx (k : ℤ) : Fin n := (Int.divModEquiv n k).2

theorem coe_idx (k : ℤ) : ((idx k : ℕ) : ℤ) = k % n := by
  have h := (Int.divModEquiv n).symm_apply_apply k
  have e := Int.ediv_mul_add_emod k n
  exact add_left_cancel (Eq.trans h e.symm)

@[simp] theorem idx_add_mul (k t : ℤ) : idx (k + n * t) = idx k := Fin.ext (Int.ofNat_inj.1 (by rw [coe_idx, coe_idx, Int.add_mul_emod_self_left]))

@[simp] theorem idx_coe (j : Fin n) : idx j = j := Fin.ext (Int.ofNat_inj.1 (by rw [coe_idx, Int.emod_eq_of_lt] <;> omega))

theorem idx_add (j k : ℤ) : idx (j + k) = idx j + idx k :=
  Fin.ext (Int.ofNat_inj.1 (by rw [Fin.val_add, Int.natCast_mod, Nat.cast_add (idx j).1, coe_idx, coe_idx, coe_idx, Int.add_emod]))

theorem coe_div (j : Fin n) : (j : ℤ) / n = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)

def stair : Option (Fin 2) → ℤ → ℤ
  | none, k => k
  | some 0, k => k - k / n
  | some 1, k => k / n

def dim : Option (Fin 2) → ℕ
  | none => n
  | some 0 => m
  | some 1 => 1

theorem isStair (o) : Stair n (dim o) (stair o) := by
  have := two_le_m; have := n_eq
  have p (k : ℤ) : (k + n) / n = k / n + 1 := by rw [Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self (by omega)]
  have s (k : ℤ) : k / n ≤ (k + 1) / n ∧ (k + 1) / n ≤ k / n + 1 := p k ▸ ⟨Int.ediv_le_ediv (by omega) (by omega), Int.ediv_le_ediv (by omega) (by omega)⟩
  match o with
  | none | some 0 | some 1 =>
    exact ⟨fun k => by have := s k; simp only [stair, or_true] <;> omega, fun k => by simp only [stair, dim, p] <;> omega, by simp only [dim]; omega⟩

def seq (o : Option (Fin 2)) (y : Fin n → Cl) (k : ℤ) : Cl := ℓ ^ stair o k * y (idx k)

theorem nnnorm_seq (o y k) : ‖seq o y k‖₊ = lev (stair o k) * ‖y (idx k)‖₊ := by rw [seq, nnnorm_mul, nnnorm_ell_zpow]

theorem seq_add_mul (o y) (k t : ℤ) : seq o y (k + n * t) = ℓ ^ (dim o * t) * seq o y k := by
  rw [seq, (isStair o).add_mul, idx_add_mul, zpow_add₀ (NeZero.ne _), seq]; ring

theorem stair_one (j : Fin n) (t : ℤ) : stair (some 1) (j + n * t) = t := by rw [(isStair _).add_mul, stair, coe_div]; simp [dim]

theorem stair_zero (j : Fin n) (t : ℤ) : stair (some 0) (j + n * t) = j + n * t - t := congrArg (j + n * t - ·) (stair_one j t)

theorem nnnorm_mul_le {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {A : Matrix α β Cl} {B : Matrix β γ Cl} {r s} (a : ‖A‖₊ ≤ r) (b : ‖B‖₊ ≤ s) :
    ‖A * B‖₊ ≤ r * s := nnnorm_le_iff.2 fun _ _ => nnnorm_sum_le_of_forall_le fun _ _ =>
  (nnnorm_mul ..).trans_le (mul_le_mul' (nnnorm_le_iff.1 a ..) (nnnorm_le_iff.1 b ..))

def twist (i : Fin 2) : GL (Fin n) ℚ_[ℓ] →* Mat Cl := (algebraMap ℚ_[ℓ] Cl).mapMatrix.toMonoidHom.comp ((flipMat i).comp (Units.coeHom _))

theorem twist_zero (g j k) : twist 0 g j k = algebraMap _ _ (g⁻¹.1 k j) := by simp [twist]

theorem twist_one (g j k) : twist 1 g j k = algebraMap _ _ (g.1 j k) := by simp [twist]

variable {z z' : Hs m} {D : ℝ≥0} {g g' h : GL (Fin n) ℚ_[ℓ]} {b b' : ℤ → ℝ} {u : ℝ} {R : ℕ}

structure Adapted (z : Hs m) (D : ℝ≥0) (g : GL (Fin n) ℚ_[ℓ]) (b : ℤ → ℝ) : Prop extends Rising n 1 b where
  det : ‖g.1.det‖₊ = D
  row (j : Fin n) : ‖z.form (g.1 j)‖₊ = lev (b j)
  orth (a : Fin n → ℚ_[ℓ]) (j : Fin n) : lev (b j) * ‖a j‖₊ ≤ ‖z.form (a ᵥ* g.1)‖₊

namespace Adapted

theorem of_smul (A : Adapted (h • z) D g b) : ∃ f, Adapted z (D * ‖h.1.det‖₊) (g * h) (b · + f) := by
  obtain ⟨f, e⟩ := exists_lev (z.factor_pos h).ne'
  have k (a) : ‖z.form (a ᵥ* h.1)‖₊ = ‖(h • z).form a‖₊ * lev f := by rw [Hs.nnnorm_form_smul, e, div_mul_cancel₀ _ lev_ne_zero]
  refine ⟨f, A.add f, by simp [A.det], fun j => (k (g.1 j)).trans (by rw [A.row, lev_add]), fun a j => ?_⟩
  rw [Units.val_mul, ← vecMul_vecMul, k, lev_add, mul_right_comm]; gcongr; exact A.orth a j

theorem _root_.SteinbergForms.Deform.Shell.exists_adapted (z : Hs m) (h : GL (Fin n) ℚ_[ℓ]) : ∃ g b, Adapted z ‖h.1.det‖₊ g b := by
  suffices ∀ z : Hs m, ∃ g b, Adapted z 1 g b by obtain ⟨g, b, A⟩ := this (h • z); obtain ⟨f, A⟩ := A.of_smul; exact ⟨_, _, one_mul ‖h.1.det‖₊ ▸ A⟩
  suffices ∀ z ∈ chamber (m := m), ∃ g b, Adapted z 1 g b from fun z => by
    obtain ⟨γ, c⟩ := exists_smul_mem_chamber z
    obtain ⟨g, b, A⟩ := this _ c
    obtain ⟨f, A⟩ := of_smul (h := γ.toGL) A
    exact ⟨_, _, { A with det := A.det.trans (by simp) }⟩
  intro z c
  choose v e using fun j : Fin n => exists_lev (z.vec_pos j.rev).ne'
  have B (j : Fin n) (t : ℤ) : stair (some 1) (j + n * t) + v (idx (j + n * t)) = t + v j := by rw [stair_one, idx_add_mul, idx_coe]
  have B₀ (j : Fin n) : stair (some 1) j + v (idx j) = v j := by simpa using B j 0
  have d : ‖((1 : Mat ℚ_[ℓ]).submatrix Fin.revPerm id).det‖₊ = 1 := by
    rw [det_permute]; obtain e | e := Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) <;> simp [e]
  refine ⟨.mkOfDetNeZero _ (nnnorm_ne_zero_iff.1 (ne_zero_of_eq_one d)), fun k => stair (some 1) k + v (idx k),
    ⟨fun k l x => ?_, fun k => ?_, one_pos⟩, d, fun j => ?_, fun a j => ?_⟩
  · obtain ⟨j, s, rfl⟩ := exists_index (n := n) m.succ_pos k
    obtain ⟨k, t, rfl⟩ := exists_index (n := n) m.succ_pos l
    have y := (isStair (some 1)).mono x
    rw [stair_one, stair_one] at y; simp only [B]
    obtain rfl | y := y.eq_or_lt
    · gcongr; rw [← lev_le, ← e, ← e]; exact Hs.vec_mono c (Fin.rev_le_rev.2 (by omega))
    · have : v j - 1 ≤ v k := by rw [← lev_le, ← lev_mul_le, ← e, ← e, lev_one, inv_mul_le_iff₀ ell_pos]; exact Hs.vec_le_ell_mul c ..
      linarith [show (s : ℝ) + 1 ≤ t from mod_cast y]
  · rw [(isStair _).period, ← mul_one (n : ℤ), idx_add_mul]; simp [dim, add_right_comm]
  · rw [B₀, ← e]; exact congrArg _ (z.form_one _)
  · rw [B₀, ← e, mul_comm]; convert c.1 _ j.rev using 3; simp [vecMul, dotProduct, Matrix.one_apply]

variable (A : Adapted z D g b)
include A

theorem add_mul (k t : ℤ) : b (k + n * t) = t + b k := by
  induction t with
  | zero => simp
  | succ t e => rw [mul_add_one, ← add_assoc, A.period, e]; push_cast; ring
  | pred t e => have := A.period (k + n * (-t - 1)); rw [add_assoc, ← mul_add_one, sub_add_cancel, e] at this; rw [Int.cast_sub, Int.cast_one]; linarith

theorem mem (j : Fin n) : b 0 ≤ b j ∧ b j ≤ b 0 + 1 := ⟨A.mono (by omega), A.period 0 ▸ A.mono (by omega)⟩

theorem sorted : Sorted n b (seq (some 1) fun j => z.form (g.1 j)) := by
  have N (k) : ‖seq (some 1) (fun j => z.form (g.1 j)) k‖₊ = lev (b k) := by
    obtain ⟨j, t, rfl⟩ := exists_index A.n_pos k
    rw [nnnorm_seq, stair_one, idx_add_mul, idx_coe, A.row, A.add_mul, lev_add]
  refine ⟨A.toRising, fun i t => by rw [seq_add_mul]; simp [dim], N, fun a r e => ⟨by simp [N, e], fun c l j => ?_⟩⟩
  have inj (k : Fin r) (x : idx (a + j) = idx (a + k)) : k = j := by
    obtain ⟨p, s, y⟩ := exists_index A.n_pos (a + j)
    obtain ⟨q, t, w⟩ := exists_index A.n_pos (a + k)
    obtain rfl : p = q := by simpa only [← y, ← w, idx_add_mul, idx_coe] using x
    obtain rfl : s = t := by simpa only [← y, ← w, A.add_mul, add_left_inj, Int.cast_inj] using (e j).trans (e k).symm
    omega
  simp only [← mul_div_assoc, ← Finset.sum_div, nnnorm_div, N, div_lt_one lev_pos] at l
  have k := (A.orth (∑ k : Fin r, (c k * ℓ ^ stair (some 1) (a + k) : ℚ_[ℓ]) • Pi.single (idx (a + k)) 1) (idx (a + j))).trans_lt (c := lev (b a)) <| by
    simp only [sum_vecMul, smul_vecMul, single_one_vecMul, map_sum, map_smul]
    simpa [seq, Algebra.smul_def, mul_assoc, Matrix.row] using l
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun k _ x => by simp [mt (inj k) x], ← e j, ← N (a + j), nnnorm_seq, A.row,
    Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, nnnorm_mul, ← nnnorm_algebraMap' Cl (_ ^ _), map_zpow₀, map_natCast, nnnorm_ell_zpow,
    mul_left_comm, mul_comm (lev _), mul_lt_iff_lt_one_left (mul_pos lev_pos lev_pos)] at k
  exact Padic.norm_intCast_lt_one_iff.1 k

theorem entry_le (A' : Adapted z' D g' b') (s : spread z' z ≤ lev (-u)) (j k : Fin n) : ‖(g' * g⁻¹).1 j k‖₊ ≤ lev (b' j - u - b k) := by
  rw [← lev_mul_le]; refine (A.orth _ k).trans ?_
  rw [← mul_apply_eq_vecMul, ← Units.val_mul, inv_mul_cancel_right, sub_eq_neg_add, lev_add, ← A'.row]
  exact (Hs.form_le_spread z z' _).trans (by rw [spread_comm]; gcongr)

theorem le_add (A' : Adapted z' D g' b') (s : spread z' z ≤ lev (-u)) : ∀ k, b' k ≤ b k + u := by
  refine periodic_all A.n_pos (fun k => by rw [A.period, A'.period, add_right_comm, add_le_add_iff_right]) fun k => not_lt.1 fun c => ?_
  have := Hs.det_mul_le (M := (g' * g⁻¹).1) (w := fun l => if l ≤ k then ℓ else 1) (r := fun j => if j < k then ℓ else 1) fun j l => by
    have x : b' k - (if j < k then 1 else 0) ≤ b' j := by
      split_ifs; exacts [by linarith [A'.mem j, A'.mem k], by linarith [A'.mono (show (k : ℤ) ≤ j by omega)]]
    have y : b l ≤ b k + if l ≤ k then 0 else 1 := by
      split_ifs; exacts [by linarith [A.mono (show (l : ℤ) ≤ k by omega)], by linarith [A.mem l, A.mem k]]
    have N (t : ℤ) : ‖(ℓ : ℚ_[ℓ]) ^ t‖₊ = lev t := by rw [← nnnorm_algebraMap' Cl, map_zpow₀, map_natCast, nnnorm_ell_zpow]
    have := Hs.mul_ell_le (b := ℓ ^ ((if l ≤ k then 0 else -1) - if j < k then 1 else 0 : ℤ)) ((A.entry_le A' s j l).trans_lt
      (by rw [N, lev_lt]; split_ifs at x y ⊢ <;> push_cast <;> linarith))
    have e : (ℓ : ℝ≥0) = lev (-1) := by rw [lev_neg, lev_one, inv_inv]
    rw [N, e, mul_comm, lev_mul_le] at this
    rw [e, ← lev_zero, mul_comm]; split_ifs at this ⊢ <;> exact lev_mul_le.2 (this.trans (lev_le.2 (by norm_num)))
  have d : ‖(g' * g⁻¹).1.det‖₊ = 1 := by simpa [A'.det, ← A.det] using mul_inv_cancel₀ (Hs.det_pos g).ne'
  rw [d, one_mul] at this
  refine this.not_gt (Finset.prod_lt_prod₀ (fun i _ => by split_ifs; exacts [ell_pos, one_pos]) (fun i _ => ?_) ⟨k, by simp, by simpa using one_lt_ell⟩)
  split_ifs; exacts [le_rfl, by omega, one_lt_ell.le, le_rfl]

theorem bounds (r : z ∈ region (Hs m) R) (d : D ≤ ℓ ^ R ∧ D⁻¹ ≤ ℓ ^ R) :
    b 0 ≤ 2 * R ∧ ∀ i, ‖twist i g‖₊ ≤ lev (-(3 * R + 1)) ∧ ‖twist i g⁻¹‖₊ ≤ lev (-(3 * R + 1)) := by
  have e : (ℓ : ℝ≥0) ^ R = lev (-R) := by rw [lev_neg, ← nnnorm_ell_pow]; simp
  have H := e ▸ mem_region_iff_height.1 r
  have x (j k) : ‖g.1 j k‖₊ ≤ lev (-R + b 0) := by
    grw [nnnorm_le_pi_nnnorm (g.1 j), z.le_height_mul_form, H, A.row, lev_add, lev_le.2 (A.mem j).1]
  have y (j k) : ‖g⁻¹.1 j k‖₊ ≤ lev (-R - (b 0 + 1)) := by
    grw [← lev_mul_le, lev_le.2 (A.mem k).2, A.orth, ← mul_apply_eq_vecMul, Units.inv_mul, z.form_one, z.vec_le_height, H]
  have k {g : GL (Fin n) ℚ_[ℓ]} {v} (h : ∀ j k, ‖g.1 j k‖₊ ≤ lev v) (d : ‖g.1.det‖₊⁻¹ ≤ ℓ ^ R) : v ≤ R := by
    have : ‖g.1.det‖₊ ≤ lev v ^ n := by simpa using Hs.det_mul_le (M := g.1) (w := 1) (r := fun _ => lev v) (by simpa)
    rw [e, lev_neg, inv_le_inv₀ (Hs.det_pos g) lev_pos] at d
    have := lev_le.1 (lev_pow .. ▸ d.trans this)
    push_cast at this; nlinarith [m.cast_nonneg (α := ℝ), R.cast_nonneg (α := ℝ)]
  have p := k x (A.det ▸ d.2); have q := k y (by simpa [A.det] using d.1)
  replace x (j k) := (x j k).trans (c := lev (-(3 * R + 1))) (lev_le.2 (by linarith))
  replace y (j k) := (y j k).trans (c := lev (-(3 * R + 1))) (lev_le.2 (by linarith))
  exact ⟨by linarith, by simp only [Fin.forall_fin_two, nnnorm_le_iff, twist_zero, twist_one, inv_inv, nnnorm_algebraMap', x, y, implies_true, and_self]⟩

end Adapted

end SteinbergForms.Deform.Shell
