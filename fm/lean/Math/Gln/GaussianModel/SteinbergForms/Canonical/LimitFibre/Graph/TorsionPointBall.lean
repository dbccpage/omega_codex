import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Graph.LogarithmNearTorsion

noncomputable section
namespace SteinbergForms.Canonical.Graph
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf Leaf.Roots Finset Filter Topology
open scoped NNReal MatrixGroups Pointwise
variable [SteinbergRankThree.Datum] {n r : ℕ} {x y : Roots Cl} {c : ℚ_[ℓ]}

def Tight (r : ℕ) (x : Roots Cl) : Prop := ‖x ((ℓ : ℚ_[ℓ])⁻¹ ^ r) - 1‖₊ ≤ pw 2

theorem power_natCast₂ (r : ℕ) : pw r = (ℓ : ℝ≥0)⁻¹ ^ r := NNReal.rpow_natCast ..
theorem nnnorm_ell : ‖(ℓ : ℚ_[ℓ])‖₊ = (ℓ : ℝ≥0)⁻¹ := NNReal.eq (by simp)
theorem tendsto_power_zero : Tendsto (fun r : ℕ => pw r) atTop (𝓝 0) := by
  simpa only [power_natCast₂] using NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (negPower_one ▸ powNeg_lt_one_iff.2 one_pos)

namespace Tight
theorem zero : Tight r 0 := by simp [Tight]

theorem add (h : Tight r x) (k : Tight r y) : Tight r (x + y) := by
  rw [Tight, Roots.add_apply, show ∀ a b : Cl, a * b - 1 = a * (b - 1) + (a - 1) by intros; ring]
  exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (by rwa [nnnorm_mul, show ‖x _‖₊ = 1 from NNReal.eq (x.norm_apply _), one_mul]) h)

theorem smul (h : Tight r x) (l : ‖c‖₊ ≤ 1) : Tight r (c • x) := le_trans (x.norm_mono (a := c * _) (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) l)) h

theorem log_eq (h : Tight r x) : ‖log x‖₊ = pw r * ‖x ((ℓ : ℚ_[ℓ])⁻¹ ^ r) - 1‖₊ := by
  have := Roots.norm_log (x := (ℓ : ℚ_[ℓ])⁻¹ ^ r • x) (by rw [Roots.smul_apply, mul_one]; exact NNReal.coe_lt_coe.2 (h.trans_lt ((powNeg_lt_powNeg_iff.2 one_lt_two).trans_eq negPower_one)))
  rw [Roots.smul_apply, mul_one] at this
  exact NNReal.eq (by rw [NNReal.coe_mul, coe_nnnorm, coe_nnnorm, ← this]; simp [power_natCast₂, norm_smul])

theorem height (h : Tight r x) : x.height ≤ pw r := by
  have a : ‖((ℓ : ℚ_[ℓ])⁻¹ ^ r • x) 1 - 1‖ ≤ (ℓ : ℝ)⁻¹ := by rw [Roots.smul_apply, mul_one]; exact NNReal.coe_le_coe.2 (h.trans ((negPower_anti one_le_two).trans negPower_one.le))
  have two : (2 : ℝ) ≤ ℓ := mod_cast ell_prime.two_le
  have b : (ℓ : ℝ≥0)⁻¹ ≤ ‖(ℓ : ℚ_[ℓ])⁻¹ • (unity : Roots Cl)‖₊ := by
    rw [nnnorm_eq (by simp), ← negPower_one, size_smul]; simpa using inv_le_one_of_one_le₀ (by linarith)
  have := height_le_iff.2 ((le_sup_left.trans ((max_norm _).ge.trans (max_le a le_rfl))).trans (NNReal.coe_le_coe.2 b))
  grw [height_smul, height_smul, height_unity, base_mem.2] at this
  rw [power_natCast₂, inv_pow, NNReal.le_inv_iff_mul_le (by simp), mul_comm]; simpa [nnnorm_ell, negPower_one] using this

theorem of_height (h : x.height ≤ pw (r + 3 : ℕ)) : Tight r x := by
  have a : ‖(ℓ : ℚ_[ℓ])⁻¹ ^ (r + 1) • x‖ ≤ ‖(unity : Roots Cl)‖ := height_le_iff.1 (by
    grw [height_smul, h, height_unity, ← base_mem.1, show pw 2 = _ from power_natCast₂ 2, power_natCast₂]; simp [nnnorm_ell, pow_add _ (r + 1) 2, mul_comm])
  have b : ‖(unity : Roots Cl)‖₊ ≤ (ℓ : ℝ≥0)⁻¹ := by rw [nnnorm_eq (by simp), size_unity, ← height_of_size size_unity, ← negPower_one]; exact base_mem.2
  have c := le_sup_left.trans ((max_norm _).trans_le (max_le (a.trans b) le_rfl))
  have := (norm_apply_mul_le _ c 1).trans (mul_le_mul_of_nonneg_left c (by positivity))
  rw [Tight, ← NNReal.coe_le_coe, show pw 2 = _ from power_natCast₂ 2]; simpa [pow_succ, mul_right_comm] using this

theorem unity_iff : Tight r (c • unity) ↔ ‖c‖₊ ≤ pw r := by
  have : (c • (unity : Roots Cl)) ((ℓ : ℚ_[ℓ])⁻¹ ^ r) = 1 ↔ ‖c‖₊ ≤ pw r := by
    rw [power_natCast₂, inv_pow (ℓ : ℝ≥0), NNReal.le_inv_iff_mul_le (by simp), ← NNReal.coe_le_coe]; simp [unity_eq_one]
  rw [← this]; exact ⟨fun h => by simpa [sub_eq_zero] using h.log_eq.symm, fun h => by rw [Tight, h]; simp⟩
end Tight

def Close (r : ℕ) (z : Pt n) : Prop := ∀ i j, Tight r (gap z i j)

variable {z : Pt n} {a : Matrix (Fin n) (Fin n) ℚ_[ℓ]}

theorem Close.entry_le (h : Close r z) (big : 2 ≤ r) (i j) : ‖z.entry i j‖₊ ≤ ‖(unity : Roots Cl)‖₊ := height_le_iff.1 <|
  sub_add_cancel (z.entry i j) _ ▸ height_add_le ((h i j).height.trans ((negPower_anti (mod_cast big)).trans (base_mem.1.trans height_unity.ge)))
    ((height_smul _).trans_le (mul_le_of_le_one_left' (by rw [Matrix.one_apply]; split <;> simp)))

theorem Close.smul_iff (h : Close r z) (big : 3 ≤ r) : Close r (a • z) ↔ ∀ i j, ‖(a - 1) i j‖₊ ≤ pw r := by
  have one (i j) : ‖a i j‖₊ ≤ max ‖(a - 1) i j‖₊ 1 := by
    simpa using (IsUltrametricDist.nnnorm_add_le_max ((a - 1) i j) ((1 : Matrix _ _ _) i j)).trans (max_le_max le_rfl (show _ ≤ 1 by rw [Matrix.one_apply]; split <;> simp))
  have key (l : ∀ i j, ‖a i j‖₊ ≤ 1) : Close r (a • z) ↔ ∀ i j, ‖(a - 1) i j‖₊ ≤ pw r := forall₂_congr fun i j => by
    have s : Tight r (∑ k, a i k • gap z k j) := sum_induction _ _ (fun _ _ => .add) .zero fun k _ => (h k j).smul (l i k)
    rw [gap_smul a 1, mul_one, ← Tight.unity_iff]; exact ⟨fun k => by simpa [gap] using (s.smul (c := -1) (by simp)).add k, s.add⟩
  refine ⟨fun k => (key fun i l => ?_).1 k, fun k => (key fun i j => (one i j).trans (max_le ((k i j).trans (by simp)) le_rfl)).2 k⟩
  have : Nonempty (Fin n) := ⟨l⟩
  obtain ⟨j, top⟩ := Finite.exists_max (‖a i ·‖₊)
  refine (top l).trans (le_of_not_gt fun lt => ?_)
  have := height_sub_le ((k i j).height.trans (le_mul_of_one_le_left' lt.le)) (height_sum_le (s := univ) (x := fun k => a i k • gap z k j) fun k _ =>
    (height_smul _).trans_le (mul_le_mul' (top k) (h k j).height))
  rw [gap_smul a 1, mul_one] at this; simp only [gap, add_sub_cancel_left, height_smul, height_unity] at this
  grw [← (le_max_iff.1 (one i j)).resolve_right lt.not_ge, ← base_mem.1] at this
  exact (show 2 < r from big).not_ge (by simpa using le_of_mul_le_mul_left this (pos_of_gt lt))

theorem eventually_level (d : a.det ≠ 0) {N : Set SL(n, ℚ_[ℓ])} (nhd : N ∈ 𝓝 1) : ∀ᶠ r in atTop, ∃ U : OpenSubgroup SL(n, ℚ_[ℓ]), ↑U ⊆ N ∧
    ∀ {z : Pt n} {k : SL(n, ℚ_[ℓ])}, Close r (a • z) → (Close r (a • k • z) ↔ k ∈ U) := by
  obtain ⟨a, rfl⟩ := (Matrix.isUnit_iff_isUnit_det a).2 d.isUnit
  let f (k : SL(n, ℚ_[ℓ])) : Fin n → Fin n → ℚ_[ℓ] := Matrix.of.symm (a.1 * k.1 * a⁻¹.1 - 1)
  have ind : IsInducing f := .of_comp (g := fun m => a⁻¹.1 * (Matrix.of m + 1) * a.1) (show Continuous fun k : SL(n, ℚ_[ℓ]) => a.1 * k.1 * a⁻¹.1 - 1 by fun_prop)
    (show Continuous fun m : Matrix _ _ _ => a⁻¹.1 * (m + 1) * a.1 by fun_prop)
    (by convert IsInducing.subtypeVal (t := {m : Matrix (Fin n) (Fin n) ℚ_[ℓ] | m.det = 1}) using 0; rw [show _ ∘ f = Subtype.val from funext fun _ => by simp [f, mul_assoc]]; rfl)
  obtain ⟨ε, p, h⟩ := (ind.basis_nhds Metric.nhds_basis_closedBall).mem_iff.1 nhd
  have m (k) (t : ℝ≥0) : f k ∈ Metric.closedBall (f 1) t ↔ ∀ i j, ‖f k i j‖₊ ≤ t := by
    rw [show f 1 = 0 by simp [f], mem_closedBall_zero_iff]; exact pi_nnnorm_le_iff.trans (forall_congr' fun _ => pi_nnnorm_le_iff)
  filter_upwards [eventually_ge_atTop 3, (NNReal.tendsto_coe.2 tendsto_power_zero).eventually_le_const p] with r big small
  have key {z : Pt n} {k : SL(n, ℚ_[ℓ])} (c : Close r (a.1 • z)) : Close r (a.1 • k • z) ↔ f k ∈ Metric.closedBall (f 1) (pw r) := by
    refine .trans ?_ ((c.smul_iff (a := a.1 * k.1 * a⁻¹.1) big).trans (m k _).symm)
    rw [show k • z = k.1 • z from rfl, ← mul_smul, ← mul_smul, Units.inv_mul_cancel_right]
  have stab {z : Pt n} {k : SL(n, ℚ_[ℓ])} (c : Close r (a.1 • z)) : Close r (a.1 • k • z) ↔ k ∈ MulAction.stabilizer SL(n, ℚ_[ℓ]) {z : Pt n | Close r (a.1 • z)} := by
    rw [MulAction.mem_stabilizer_set]
    refine ⟨fun e w => ⟨fun h => ?_, fun h => (key (z := w) h).2 ((key c).1 e)⟩, fun h => (h z).2 c⟩
    have := (key (z := k • w) (k := k⁻¹) h).2 ((key e).1 (by rwa [inv_smul_smul]))
    rwa [inv_smul_smul] at this
  have c : Close r (a.1 • a⁻¹.1 • (Shtuka.torsion Cl 1 : Pt n)) := fun i j => by rw [← mul_smul, Units.mul_inv, one_smul]; rw [show gap (Shtuka.torsion Cl 1) i j = 0 from sub_self _]; exact .zero
  exact ⟨⟨_, Subgroup.isOpen_of_mem_nhds _ (mem_of_superset (ind.continuous.tendsto 1 (Metric.closedBall_mem_nhds _ (negPower_pos r))) fun k h => (stab c).1 ((key c).2 h))⟩,
    fun k m => h (Metric.closedBall_subset_closedBall small ((key c).1 ((stab c).2 m))), stab⟩

variable [NeZero n]

variable (n) in
theorem eventually_size : ∀ᶠ r in atTop, ∀ z : Pt n, Close r z → z.base.size = 1 := by
  obtain ⟨D, -, H⟩ := Shtuka.height_base_sub_le Cl n one_pos
  refine ((tendsto_power_zero.const_mul D).eventually_lt_const (by simpa using base_pos)).mono fun r l z h => size_of_near (lt_of_le_of_lt ?_ l)
  have b (i j) : ((Shtuka.torsion Cl (1 : Matrix (Fin n) _ _)).entry i j).height ≤ 1 :=
    (height_smul _).trans_le (mul_le_one' (by rw [Matrix.one_apply]; split <;> simp) (height_unity.trans_le (base_mem.2.trans (by simp))))
  simpa using H z _ (fun i j => sub_add_cancel (z.entry i j) _ ▸ height_add_le ((h i j).height.trans (by simp)) (b i j)) b _ (h · · |>.height)

def term (q : ℕ) (j : Fin n) (z : Pt n) : ℝ≥0 := z.first (Pi.single j 1) ^ q * z.second (Pi.single j 1)

theorem coords_le (o : log z.base ≠ 0) (j) : z.first (Pi.single j 1) ≤ 1 ∧ z.second (Pi.single j 1) ≤ 1 :=
  ⟨(Shtuka.first_le _).trans (by simp [Pi.nnnorm_single]), (Shtuka.second_le o _).trans (by simp [Pi.nnnorm_single])⟩

theorem diagonal {ρ} (one : z.base.size = 1) (near : ∀ i j, (gap z i j).height ≤ ρ) (hi : ‖log z.base‖₊ ≤ ρ) (lo : ρ / base * ρ < ‖log z.base‖₊) (j) :
    max ‖z.log j j‖₊ (ρ / base * ρ) = max (‖z.log‖₊ * term 1 j z) (ρ / base * ρ) := by
  have o := nnnorm_pos.1 (pos_of_gt lo)
  have h := (estimate one near hi lo).2
  obtain ⟨Q, d⟩ := Shtuka.exists_isDual o
  obtain ⟨k, u⟩ := d.unit
  obtain ⟨i, -, e⟩ := exists_mem_eq_sup univ univ_nonempty (‖z.log ·‖₊)
  have a := h j k; rw [second_eq d k, u, mul_one] at a
  have s := mul_le_of_le_one_right' (a := ρ / base * ρ) (coords_le o j).1
  rw [norm_log, term, pow_one, ← mul_assoc, mul_right_comm]
  refine le_antisymm (max_le ?_ le_sup_right) (max_le ?_ le_sup_right)
  exacts [by grw [a, max_mul, s, nnnorm_le_pi_nnnorm z.log k], by grw [Pi.nnnorm_def z.log, e, h i j, max_mul, s, (coords_le o i).2, mul_one]]

end SteinbergForms.Canonical.Graph
