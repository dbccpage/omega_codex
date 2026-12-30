import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Graph.GaussPositions

noncomputable section
namespace SteinbergForms.Canonical.Graph
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf Leaf.Roots Finset Filter Topology
open Cover.Points (Placed level)
open scoped NNReal MatrixGroups Pointwise
variable [SteinbergRankThree.Datum] {n j l r : ℕ} [n.AtLeastTwo] {z : Pt n}

def slope (l : ℕ) (i : Fin n) : ℤ := (if i = 0 then n * l else 0) - l

variable (n) in
def turn (l : ℕ) : SL(n, ℚ_[ℓ]) := ⟨.diagonal fun i => ℓ ^ slope l i, by
  simp [slope, zpow_sub₀, apply_ite ((ℓ : ℚ_[ℓ]) ^ · : ℤ → _), mul_comm (n : ℤ), zpow_mul]⟩

theorem turn_inv : (turn n l)⁻¹.1 = .diagonal fun i => (ℓ : ℚ_[ℓ]) ^ (-slope l i) :=
  left_inv_eq_right_inv (congrArg Subtype.val (inv_mul_cancel (turn n l))) (by simp [turn, zpow_ne_zero])

variable (n) in
abbrev fold (j : ℕ) : Matrix (Fin n) (Fin n) ℚ_[ℓ] := .diagonal (Cover.Points.step j)

def turned (l : ℕ) (z : Pt n) : Pt n := (turn n l)⁻¹ • z.translate (turn n l).1

theorem base_turned : (turned l z).base = z.base := by rw [turned, Shtuka.base_sl_smul, Shtuka.base_translate, (turn n l).2, one_smul]

theorem gap_turned (i k) : gap (fold n j • turned l z) i k = (ℓ : ℚ_[ℓ]) ^ (slope l k - slope l i) • gap (fold n j • z) i k := by
  rw [turned, show (turn n l)⁻¹ • z.translate _ = (turn n l)⁻¹.1 • z.translate _ from rfl, turn_inv]
  simp only [gap, entry_smul, Shtuka.entry_translate, turn, Matrix.diagonal_apply, Matrix.one_apply, ite_smul, zero_smul, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  rw [← mul_smul ((ℓ : ℚ_[ℓ]) ^ _), ← zpow_add₀ (by simp), neg_add_eq_sub, smul_comm]; split <;> simp [*]

theorem height_turned (i k) : (gap (fold n j • turned l z) i k).height = pw (slope l k - slope l i : ℤ) * (gap (fold n j • z) i k).height := by
  rw [gap_turned, height_smul, nnnorm_zpow, nnnorm_ell, pw, NNReal.rpow_intCast]

theorem height_entry {i k C} (h : (gap z i k).height ≤ C) (o : 1 ≤ C) : (z.entry i k).height ≤ C := sub_add_cancel (z.entry i k) _ ▸ height_add_le h
  ((height_smul _).trans_le (o.trans' (mul_le_one' (by rw [Matrix.one_apply]; split <;> simp) (height_unity.trans_le (base_mem.2.trans (by simp))))))

variable (n j) in
theorem exists_loss : ∃ c : ℕ, ∀ s : ℕ, ∃ C : Set SL(n, ℚ_[ℓ]), IsCompact C ∧ ∀ᶠ r in atTop, ∀ {l} {z z' : Pt n} {u u' : SL(n, ℚ_[ℓ])}, n * l ≤ r + s →
    Close r (fold n j • z) → Close r (fold n j • z') → Placed {j} (u • turned l z) → Placed {j} (u' • turned l z') →
      u * u'⁻¹ ∈ C ∧ (u * u'⁻¹ ∈ level n {j} → pw c * (gap (fold n j • z) 0 1 - gap (fold n j • z') 0 1).height ≤ pw (n * l)) := by
  have d : (fold n j).det ≠ 0 := det_ne det_step
  obtain ⟨H, pH, top⟩ := exists_height_le Cl Cover.Points.radius_lt
  replace top {z : Pt n} (h : Placed {j} z) (i k) := top _ ((z.norm_entry_le i k).trans (h.entry_le (by simp)))
  have pb := div_pos base_pos (nnnorm_pos.2 d)
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt pb (H ^ #({0}ᶜ : Finset (Fin n)) / gauss 1 elementT ^ (n - 1))
  obtain ⟨c, hc⟩ := ((tendsto_power_zero.const_mul H).eventually_le_const (u := δ) (by simpa)).exists
  refine ⟨c, fun s => ?_⟩
  obtain ⟨R, lt, norm⟩ := exists_norm_le Cl (pw (-s))
  obtain ⟨R', lt, unfold⟩ := Cover.Points.exists_entry_le (fold n j)⁻¹ lt
  obtain ⟨b, pb', low⟩ := exists_le_norm ℂ_[ℓ] pb
  obtain ⟨D, cD, proper⟩ := Cover.Points.exists_proper (n := n) (max_lt lt Cover.Points.radius_lt) pb'
  obtain ⟨B, bound⟩ := cD.bddAbove_image (f := fun u => ‖Matrix.of.symm (u.1 * (fold n j)⁻¹)‖₊)
    (Continuous.nnnorm (E := Fin n → Fin n → ℚ_[ℓ]) (show Continuous fun u : SL(n, ℚ_[ℓ]) => u.1 * (fold n j)⁻¹ by fun_prop)).continuousOn
  refine ⟨D * D⁻¹, cD.mul cD.inv, ?_⟩
  filter_upwards [eventually_size n, (tendsto_power_zero.const_mul B).eventually_le_const (u := H ⊓ δ) (by simp [pH, pδ])] with r size tiny l z z' u u' le cl cl' p p'
  have wide {z : Pt n} (h : Close r (fold n j • z)) : base / ‖(fold n j).det‖₊ ≤ (turned l z).base.height := by
    rw [← height_eq (size _ h), Shtuka.base_smul, base_turned, height_smul]; exact NNReal.div_le_of_le_mul' le_rfl
  have G {z : Pt n} (h : Close r (fold n j • z)) (i k) : (gap (fold n j • turned l z) i k).height ≤ pw (if i = 0 ∧ k ≠ 0 then -s else r) := by
    grw [height_turned, (h i k).height, ← pw_add, negPower_le_negPower]; rify at le
    by_cases a : i = 0 <;> by_cases b : k = 0 <;> simp [slope, a, b] <;> first | positivity | linarith
  have mem {z : Pt n} {u : SL(n, ℚ_[ℓ])} (h : Close r (fold n j • z)) (p : Placed {j} (u • turned l z)) : u ∈ D := proper _ _ (low _ (wide h)) (le_sup_of_le_left (by
    simpa only [← mul_smul, Matrix.nonsing_inv_mul _ d.isUnit, one_smul] using unfold (fold n j • turned l z) ((pi_norm_le_iff_of_nonempty _).2 fun i =>
      (pi_norm_le_iff_of_nonempty _).2 fun k => norm _ (height_entry ((G h i k).trans (negPower_anti (v := -s) (by split; exacts [le_rfl, (neg_nonpos.2 s.cast_nonneg).trans r.cast_nonneg])))
        (negPower_zero.ge.trans (negPower_anti (by simp)))))))
    (le_sup_of_le_right (p.entry_le (by simp)))
  refine ⟨Set.mul_mem_mul (mem cl p) (Set.inv_mem_inv.2 (mem cl' p')), fun same => le_of_not_gt fun big => ?_⟩
  replace p' : Placed {j} (u • turned l z') := by simpa [mul_smul] using p'.smul same
  have act (y : Pt n) (i k) : (u • y).entry i k = ∑ m, (u.1 * (fold n j)⁻¹) i m • (fold n j • y).entry m k := by
    rw [← entry_smul, ← mul_smul, Matrix.nonsing_inv_mul_cancel_right _ _ d.isUnit]; rfl
  have rest (i) {x : Fin n → Roots Cl} (h : ∀ m ≠ 0, (x m).height ≤ pw r) : (∑ m ∈ {0}ᶜ, (u.1 * (fold n j)⁻¹) i m • x m).height ≤ H ⊓ δ := height_sum_le fun m e =>
    (height_smul _).trans_le (tiny.trans' (mul_le_mul' (pi_nnnorm_le_iff.1 (pi_nnnorm_le_iff.1 (bound ⟨u, mem cl p, rfl⟩) i) m) (h m (by simpa using e))))
  have col (i) : ((u • turned l z).entry i 0).height ≤ δ := by
    have := height_sub_le (height_sub_le (top p i 1) (top p' i 1)) ((rest i (x := fun m => gap (fold n j • turned l z) m 1 - gap (fold n j • turned l z') m 1)
      fun m e => height_sub_le (by simpa [e] using G cl m 1) (by simpa [e] using G cl' m 1)).trans inf_le_left)
    rw [show _ - _ - _ = (u.1 * (fold n j)⁻¹) i 0 • (gap (fold n j • turned l z) 0 1 - gap (fold n j • turned l z') 0 1) by
      rw [act, act, Fintype.sum_eq_add_sum_compl 0, Fintype.sum_eq_add_sum_compl 0]; simp only [gap, sub_sub_sub_cancel_right]; simp only [smul_sub, sum_sub_distrib]; abel,
      gap_turned, gap_turned, ← smul_sub, height_smul, height_smul, nnnorm_zpow, nnnorm_ell, ← NNReal.rpow_intCast, ← pw] at this
    rw [act, Fintype.sum_eq_add_sum_compl 0]
    refine height_add_le ((height_smul _).trans_le (mul_le_of_le_of_le_one ?_ (height_entry ((G cl 0 0).trans (by simp)) le_rfl)))
      ((rest i fun m e => by simpa [gap, e] using G cl m 0).trans inf_le_right)
    grw [← hc, ← this, mul_assoc, mul_assoc, mul_comm _ (pw c), ← big, ← pw_add]; simp [slope, Nat.AtLeastTwo.ne_one, show ∀ a b : ℝ, -a - (b - a) + b = 0 by intros; ring]
  refine small.not_ge ((wide cl).trans ?_)
  rw [← Shtuka.base_sl_smul u, ← Shtuka.base_transpose]
  refine (Shtuka.height_base_le (C := fun i => if i = 0 then δ else H) fun i k => by split_ifs with e; exacts [e ▸ col k, top p k i]).trans_eq ?_
  rw [Fintype.prod_eq_mul_prod_compl 0, prod_ite_of_false (by simp), prod_const, ite_eq_left rfl]; ring

end SteinbergForms.Canonical.Graph
