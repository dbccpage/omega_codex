import Gln.GaussianModel.SteinbergRankThree.Separation.Rigidity.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Center
import Mathlib.Tactic.Module

namespace SteinbergRankThree.Separation.Rigid
open Filter Topology Matrix
open scoped MatrixGroups

abbrev Vec := Fin 3 → ℝ

def Bounded (K : ℝ) (g : SL(3, ℝ)) : Prop := ∀ w : Vec, ‖g • w‖ ≤ K * ‖w‖

def Close (δ : ℝ) (F : Vec → Vec) : Prop := ∀ w, ‖F w - w‖ ≤ δ * ‖w‖

variable {K L δ : ℝ} {g : SL(3, ℝ)} {F : Vec → Vec}

theorem smul_eq (g : SL(3, ℝ)) (w : Vec) : g • w = g.1 *ᵥ w := rfl

theorem Bounded.mono (h : Bounded K g) (k : K ≤ L) : Bounded L g := fun w => (h w).trans (by gcongr)

theorem Close.mono (h : Close K F) (k : K ≤ L) : Close L F := fun w => (h w).trans (by gcongr)

theorem Close.le (h : Close δ F) (w) : ‖F w‖ ≤ (1 + δ) * ‖w‖ := by linarith [h w, norm_sub_norm_le (F w) w]

theorem Close.ge (h : Close δ F) (w) : (1 - δ) * ‖w‖ ≤ ‖F w‖ := by linarith [h w, norm_sub_norm_le w (F w), norm_sub_rev w (F w)]

theorem Close.ne_zero (h : Close δ F) (k : δ < 1) {w} (hw : w ≠ 0) : F w ≠ 0 :=
  norm_pos_iff.1 ((mul_pos (sub_pos.2 k) (norm_pos_iff.2 hw)).trans_le (h.ge w))

theorem norm_dot_le {l : Vec} (h : ∀ j, ‖l j‖ ≤ K) (w : Vec) : ‖l ⬝ᵥ w‖ ≤ 3 * K * ‖w‖ := by
  refine (norm_sum_le_of_le _ fun j _ => norm_mul_le_of_le (h j) (norm_le_pi_norm w j)).trans ?_
  simp [mul_assoc]

theorem isCompact_bounded (K : ℝ) : IsCompact {g | Bounded K g} := by
  have c : IsCompact (X := Matrix (Fin 3) (Fin 3) ℝ) _ :=
    isCompact_univ_pi fun _ : Fin 3 => isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := -K) (b := K)
  refine (SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage c).of_isClosed_subset ?_ fun g h i _ j _ => abs_le.1 ?_
  · simp only [Bounded, Set.ofPred_forall, smul_eq]
    exact isClosed_iInter fun w => isClosed_le (continuous_subtype_val.matrix_mulVec continuous_const).norm continuous_const
  · have := (norm_le_pi_norm _ i).trans (h (Pi.single j 1))
    change ‖(g.1 *ᵥ _) i‖ ≤ _ at this
    simpa [Pi.norm_single] using this

theorem eventually_close (h : 0 < δ) : ∀ᶠ g : SL(3, ℝ) in 𝓝 1, Close δ (g • ·) := by
  have (i j : Fin 3) : ∀ᶠ g : SL(3, ℝ) in 𝓝 1, ‖(g.1 - 1) i j‖ < δ / 3 :=
    (((continuous_subtype_val.sub continuous_const).matrix_elem i j).norm.tendsto (1 : SL(3, ℝ))).eventually_lt_const (by
      change ‖(1 - 1 : Matrix _ _ ℝ) i j‖ < _
      simpa using h)
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (this i)] with g k w
  rw [show g • w - w = (g.1 - 1) *ᵥ w by simp [smul_eq, sub_mulVec], pi_norm_le_iff_of_nonneg (by positivity)]
  exact fun i => (norm_dot_le (fun j => (k i j).le) w).trans_eq (by ring)

open SpecialLinearGroup in
theorem mem_of_bounded (S : Submonoid SL(3, ℝ)) (h : ∀ g, Bounded 2 g → g ∈ S) (g) : g ∈ S := by
  have t (i j) (k : i ≠ j) (a : ℝ) : SpecialLinearGroup.transvection k a ∈ S := by
    obtain ⟨n, hn⟩ := exists_nat_gt ‖a‖
    have p := (norm_nonneg a).trans_lt hn
    obtain ⟨b, hb, rfl⟩ : ∃ b, ‖b‖ ≤ 1 ∧ a = n * b := ⟨a / n, by simpa [div_le_one p] using hn.le, by field_simp⟩
    clear hn p
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_one_mul, transvection_add]
      refine S.mul_mem ih (h _ fun w => ?_)
      rw [smul_eq, transvection_coe, add_mulVec, one_mulVec, single_mulVec]
      exact (norm_add_le_of_le le_rfl ((Pi.norm_single _).trans_le (norm_mul_le_of_le hb (norm_le_pi_norm w j)))).trans_eq (by ring)
  refine diagonal_transvection_induction' (· ∈ S) g (fun i j k c hc => ?_) t fun _ _ => S.mul_mem
  convert S.mul_mem (t j i k.symm (-c⁻¹)) (S.mul_mem (t i j k (c - 1)) (S.mul_mem (t j i k.symm 1) (t i j k (c⁻¹ - 1)))) using 1
  ext p q
  simp [diag2n_coe, transvection_coe, mul_add, add_mul, k, k.symm]
  simp only [diagonal_apply, one_apply, single_apply]
  grind

theorem eq_one_of_lines (h : ∀ v : Vec, g • v ∈ ℝ ∙ v) : g = 1 := by
  obtain ⟨a, e⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (f := g.1.toLin') fun v k => by
    obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 (h v)
    simpa using LinearIndependent.pair_iff.1 k t (-1) (by simp [e, smul_eq])
  have e : g.1 = a • 1 := by simpa using congr(LinearMap.toMatrix' $e)
  have : a = 1 := (Odd.strictMono_pow (R := ℝ) (n := 3) ⟨1, rfl⟩).injective (by simpa [e] using g.2)
  exact Subtype.ext (by simp [e, this])

theorem exists_stretch {s : ℝ} (hs : s ≠ 0) {l v : Vec} (h : l ⬝ᵥ v = 1) :
    ∃ g : SL(3, ℝ), ∀ w, g • w = s • w + ((s ^ 2)⁻¹ - s) • (l ⬝ᵥ w) • v := by
  refine ⟨⟨s • 1 + ((s ^ 2)⁻¹ - s) • vecMulVec v l, ?_⟩, fun w => ?_⟩
  · simp [dotProduct, Fin.sum_univ_three] at h
    simp [det_fin_three, vecMulVec_apply]
    linear_combination s ^ 2 * ((s ^ 2)⁻¹ - s) * h + mul_inv_cancel₀ (pow_ne_zero 2 hs)
  · change (s • 1 + _) *ᵥ w = _
    simp [add_mulVec, smul_mulVec, vecMulVec_mulVec]

theorem exists_halving {l : Vec} (h : l ≠ 0) : ∃ b, Bounded 11 b ∧ ∀ w, l ⬝ᵥ w = 0 → b • w = (2⁻¹ : ℝ) • w := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖l i‖
  have n : l i ≠ 0 := fun e => h (funext fun j => by simpa [e] using hi j)
  obtain ⟨b, e⟩ := exists_stretch (s := 2⁻¹) (by simp) (l := (l i)⁻¹ • l) (v := Pi.single i 1) (by simp [n])
  refine ⟨b, fun w => ?_, fun w k => by simp [e, k]⟩
  have := norm_dot_le (l := (l i)⁻¹ • l) (K := 1) (fun j => by simpa using inv_mul_le_one_of_le₀ (hi j) (norm_nonneg _)) w
  rw [e]
  refine (norm_add_le _ _).trans ?_
  generalize _ ⬝ᵥ w = t at this
  norm_num [norm_smul, Pi.norm_single] at this ⊢
  linarith

end SteinbergRankThree.Separation.Rigid
