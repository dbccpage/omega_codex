import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.Algebra.Group.Matrix

namespace SteinbergRankThree.Howe

open Filter Topology
open Matrix hiding transvection
open Matrix.SpecialLinearGroup (transvection transvection_coe diag2n)
open scoped MatrixGroups

variable {K α : Type*} [NontriviallyNormedField K] {i j : Fin 3}

theorem tendsto_transvection (h : i ≠ j) : Tendsto (transvection h) (𝓝 (0 : K)) (𝓝 1) := by
  refine Continuous.tendsto' (Continuous.subtype_mk (continuous_const.add (continuous_matrix fun a b => ?_)) _) _ _ (SpecialLinearGroup.transvection_coeff_zero h)
  exact continuous_id.if_const _ continuous_const

theorem seminorm_mul_mul {H : Type*} [Group H] (ν : GroupSeminorm H) {u v} (a : ν u = 0) (b : ν v = 0) (g) : ν (u * g * v) = ν g := by
  have k {u v} (a : ν u = 0) (b : ν v = 0) (g) : ν (u * g * v) ≤ ν g := by linarith [map_mul_le_add ν (u * g) v, map_mul_le_add ν u g]
  exact (k a b g).antisymm (by simpa [mul_assoc] using k (u := u⁻¹) (v := v⁻¹) (by simpa) (by simpa) (u * g * v))

section
variable {ν : GroupSeminorm SL(3, K)} (cont : Tendsto ν (𝓝 1) (𝓝 0))
include cont

theorem seminorm_diag (h : i ≠ j) (z : ∀ t, ν (transvection h t) = 0) {c : K} (hc : c ≠ 0) : ν (diag2n h c hc) = 0 := by
  have t := cont.comp (tendsto_transvection h.symm)
  have s : Tendsto (fun e : K => -(c * e)) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine le_antisymm (ge_of_tendsto (x := 𝓝[≠] (0 : K)) ((add_zero (0 : ℝ) ▸ t.add (t.comp s)).mono_left nhdsWithin_le_nhds) ?_) (apply_nonneg ..)
  filter_upwards [self_mem_nhdsWithin] with e (he : e ≠ 0)
  have : diag2n h c hc = transvection h ((c - 1) / e) * transvection h.symm e * transvection h ((c⁻¹ - 1) / e) * transvection h.symm (-(c * e)) := by
    refine Subtype.ext ?_
    simp only [SpecialLinearGroup.coe_mul, transvection_coe, mul_add, add_mul, mul_one, one_mul, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ h, single_mul_single_of_ne _ _ _ _ h.symm, zero_mul, diag2n]
    ext a b
    simp only [Matrix.add_apply, single_apply, one_apply, diagonal_apply, Matrix.zero_apply]
    grind
  rw [this]
  exact (map_mul_le_add ..).trans_eq (by rw [seminorm_mul_mul ν (z _) (z _)]; rfl)

theorem seminorm_root (h : i ≠ j) {g : SL(3, K)} {d} (e : g.1 = diagonal d) (z : ν g = 0) (n : ‖d i‖ ≠ ‖d j‖) (t) : ν (transvection h t) = 0 := by
  have k t : ν (transvection h (d i * t)) = ν (transvection h (d j * t)) := by
    rw [← seminorm_mul_mul ν z (v := g⁻¹) (by simpa) (transvection h (d j * t))]
    refine congrArg ν (eq_mul_inv_of_mul_eq (Subtype.ext ?_))
    ext a b
    simp only [SpecialLinearGroup.coe_mul, transvection_coe, e, mul_diagonal, diagonal_mul, Matrix.add_apply, single_apply, one_apply]
    grind
  generalize d i = a, d j = b at n k
  wlog lt : ‖a‖ < ‖b‖ generalizing a b
  · exact this b a n.symm (fun t => (k t).symm) ((not_lt.1 lt).lt_of_ne n.symm)
  have p := (norm_nonneg a).trans_lt lt
  have s : Tendsto (fun n : ℕ => (a / b) ^ n * t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := a / b) (by rwa [norm_div, div_lt_one p])).mul_const t
  refine tendsto_const_nhds_iff.1 ((cont.comp ((tendsto_transvection h).comp s)).congr fun n => ?_)
  have := norm_pos_iff.1 p
  induction n with
  | zero => simp
  | succ n ih =>
    have := k ((a / b) ^ n * t / b)
    rw [mul_div_cancel₀ _ ‹_›] at this
    refine .trans ?_ (this.trans ih)
    exact congrArg (fun t => ν (transvection h t)) (by ring)

theorem seminorm_eq_zero (z : ∀ t, ν (transvection zero_ne_one t) = 0) (g) : ν g = 0 := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  have r (i j : Fin 3) (h : i ≠ j) := seminorm_root cont h rfl (seminorm_diag cont zero_ne_one z (norm_pos_iff.1 (one_pos.trans hc))) <| by
    have := inv_lt_one_of_one_lt₀ hc
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith
  exact SpecialLinearGroup.diagonal_transvection_induction' (ν · = 0) g (fun i j h _ => seminorm_diag cont h (r i j h)) r
    fun u v a b => by simpa using seminorm_mul_mul ν a b 1

end

theorem exists_conj {x y : Fin 3 → K} (hx : x ≠ 0) (hy : y ≠ 0) (h : y ⬝ᵥ x = 0) :
    ∃ k : SL(3, K), ∀ t, (k * transvection zero_ne_one t * k⁻¹).1 = 1 + t • vecMulVec x y := by
  have d {x : Fin 3 → K} (h : x ≠ 0) : ∃ z, x ⬝ᵥ z = 1 := by
    obtain ⟨i, hi : x i ≠ 0⟩ := Function.ne_iff.1 h
    exact ⟨Pi.single i (x i)⁻¹, by simp [hi]⟩
  obtain ⟨z, hz⟩ := d hx
  obtain ⟨w, hw⟩ := d hy
  obtain ⟨k, hk⟩ : ∃ k : SL(3, K), k.1 = (of ![x, w, z ⨯₃ y])ᵀ := by
    refine ⟨⟨(of ![x, w, z ⨯₃ y])ᵀ, (det_transpose _).trans ?_⟩, rfl⟩
    refine (triple_product_eq_det ..).symm.trans ?_
    rw [← triple_product_permutation, cross_dot_cross, h, hw, dotProduct_comm, hz]; simp
  refine ⟨k, fun t => ?_⟩
  have : k.1 * single 0 1 t = t • vecMulVec x y * k.1 := by
    rw [smul_mul, vecMulVec_mul, hk, vecMul_transpose]
    ext a b
    fin_cases b <;> simp [vecMulVec_apply, dotProduct_comm _ y, h, hw, mul_comm]
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, transvection_coe, mul_one_add, this, ← one_add_mul, mul_assoc, ← SpecialLinearGroup.coe_mul]
  simp

variable [ProperSpace K]

theorem exists_direction (l : Ultrafilter α) {x : α → Fin 3 → K} (h : ∀ a, x a ≠ 0) :
    ∃ c : α → K, (∀ a, ‖c a‖ = ‖x a‖⁻¹) ∧ ∃ y ≠ 0, Tendsto (fun a => c a • x a) l (𝓝 y) := by
  have (a : α) : ∃ c : K, ‖c‖ = ‖x a‖⁻¹ := by
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖x a i‖
    exact ⟨(x a i)⁻¹, by rw [norm_inv, (norm_le_pi_norm (x a) i).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi)]⟩
  choose c hc using this
  obtain ⟨y, m, t⟩ := (isCompact_sphere (0 : Fin 3 → K) 1).ultrafilter_le_nhds' (l.map fun a => c a • x a)
    (Ultrafilter.mem_map.2 (univ_mem' fun a => by simp [norm_smul, hc, h]))
  exact ⟨c, hc, y, by rintro rfl; simp at m, t⟩

theorem exists_expanding {l : Ultrafilter α} {g : α → SL(3, K)} (h : Tendsto g l (cocompact _)) :
    ∃ i j, i ≠ j ∧ Tendsto (fun a => ‖fun m => (g a).1 m i‖ * ‖(g a)⁻¹.1 j‖) l atTop := by
  by_contra! n
  have b i : ∃ R, ∀ᶠ a in l, ∀ m, ‖(g a).1 m i‖ ≤ R := by
    have k j (h : i ≠ j) : ∃ R, ∀ᶠ a in l, ∀ m m', ‖(g a).1 m i * (g a)⁻¹.1 j m'‖ ≤ R := by
      obtain ⟨R, e⟩ := not_forall.1 (mt tendsto_atTop.2 (n i j h))
      exact ⟨R, (Ultrafilter.eventually_not.2 e).mono fun a e m m' =>
        (norm_mul_le_of_le (norm_le_pi_norm (fun m => (g a).1 m i) m) (norm_le_pi_norm _ m')).trans (not_le.1 e).le⟩
    obtain ⟨R, hR⟩ := k (i + 1) (by simp)
    obtain ⟨S, hS⟩ := k (i + 2) (by simp)
    refine ⟨max 1 (R * S + R * S), ?_⟩
    filter_upwards [hR, hS] with a r s m
    have e (x : SL(3, K)) : x⁻¹.1 m i = x.1 (i + 1) (m + 1) * x.1 (i + 2) (m + 2) - x.1 (i + 1) (m + 2) * x.1 (i + 2) (m + 1) := by
      rw [SpecialLinearGroup.coe_inv, adjugate_fin_three]
      fin_cases i <;> fin_cases m <;> simp <;> ring
    specialize e (g a)⁻¹
    rw [inv_inv] at e
    refine le_max_iff.2 ((le_total _ _).imp_right fun o => (le_self_pow₀ o three_ne_zero).trans ?_)
    refine le_trans (le_of_eq ?_) (norm_sub_le_of_le (norm_mul_le_of_le (r m (m + 1)) (s m (m + 2))) (norm_mul_le_of_le (r m (m + 2)) (s m (m + 1))))
    rw [← norm_pow]
    exact congrArg _ (by linear_combination (g a).1 m i ^ 2 * e)
  choose R b using b
  have c : IsCompact {x : Matrix (Fin 3) (Fin 3) K | ∀ m i, x m i ∈ Metric.closedBall 0 (R i)} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall ..
  obtain ⟨a, p, q⟩ := ((eventually_all.2 b).and (h (SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage c).compl_mem_cocompact)).exists
  exact q fun m i => by simpa using p i m

theorem exists_root {l : Ultrafilter α} {g : α → SL(3, K)} (h : Tendsto g l (cocompact _)) : ∃ k : SL(3, K), ∀ t,
    ∃ v : α → SL(3, K), Tendsto v l (𝓝 1) ∧ Tendsto (fun a => g a * v a * (g a)⁻¹) l (𝓝 (k * transvection zero_ne_one t * k⁻¹)) := by
  obtain ⟨i, j, n, big⟩ := exists_expanding h
  have o a i j : (g a)⁻¹.1 j ⬝ᵥ (fun m => (g a).1 m i) = (1 : Matrix _ _ K) j i := congrArg (fun x : SL(3, K) => x.1 j i) (inv_mul_cancel (g a))
  obtain ⟨c, hc, x, hx, tx⟩ := exists_direction l (x := fun a m => (g a).1 m i) fun a e => by simpa [e] using o a i i
  obtain ⟨d, hd, y, hy, ty⟩ := exists_direction l (x := fun a => (g a)⁻¹.1 j) fun a e => by have := o a j j; rw [e] at this; simp at this
  have p := tx.prodMk_nhds ty
  obtain ⟨k, hk⟩ := exists_conj hx hy <| tendsto_nhds_unique (((continuous_snd.dotProduct continuous_fst).tendsto _).comp p) <|
    tendsto_const_nhds.congr fun a => by simp only [Function.comp, smul_dotProduct, dotProduct_smul, o]; simp [n.symm]
  have s : Tendsto (fun a => c a * d a) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (big.inv_tendsto_atTop.congr fun a => by rw [norm_mul, hc, hd, ← mul_inv]; rfl)
  refine ⟨k, fun t => ⟨fun a => transvection n (t * (c a * d a)), (tendsto_transvection n).comp (by simpa using s.const_mul t), ?_⟩⟩
  refine SpecialLinearGroup.isClosedEmbedding_val.tendsto_nhds_iff.2 (show Tendsto (fun a => (g a * _ * (g a)⁻¹).1) _ _ from ?_)
  rw [hk]
  have : Continuous fun p : (Fin 3 → K) × (Fin 3 → K) => 1 + t • vecMulVec p.1 p.2 := by fun_prop
  refine ((this.tendsto _).comp p).congr fun a => ?_
  simp only [Function.comp, SpecialLinearGroup.coe_mul, transvection_coe, mul_one_add, add_mul]
  congr 1
  · exact (congrArg Subtype.val (mul_inv_cancel (g a))).symm
  · ext u v
    simp [mul_apply, single_apply, vecMulVec_apply, ite_and]; ring

end SteinbergRankThree.Howe
