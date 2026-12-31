import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Divisibility.Main
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.TestVectors.VectorBounds
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.TestVectors.PositiveWeight
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Existence

noncomputable section
namespace Automorphic.Rankin
open NumberField Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open Filter hiding map map_mul map_inv map_one map_add map_smul map_zero map_sub map_neg
open MeasureTheory hiding integral
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open Vectors (Fn W IsVector rightBy)
open Tate (psi different tr)
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

theorem exists_cut (f : Eigenform F) {S : Finset (Place F)} (l : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) :
    ∃ (C : ℕ → ℝ) (K : ℕ) (D : ℝ) (b : Idele F) (P : List (Idele F × ℂ)), (∀ p ∈ P, inorm p.1 < 1) ∧ Large S b ∧ ∀ {S' m}, S ⊆ S' → Large S' m →
      ∃ H, Decays H C ∧ Smooth H (b * m ^ 2) C ∧ Clears f S S' P H ∧ ∀ {χ s₀}, Slow m χ s₀ → ∃ T : ℂ → ℂ, Differentiable ℂ T ∧
        1 ≤ D * inorm m ^ K * ‖T s₀‖ ∧ ∀ s : ℂ, s.re = 4 → double S' χ s * zeta H χ s 1 = T s * product f S' χ s := by
  obtain ⟨e, one, loc⟩ : ∃ e : Idele F, inorm e = 1 ∧ ∀ v, ev v (different F).1 * ev v e.1 = 1 :=
    ⟨(different F)⁻¹ * realIdele F (pos (different F : Class F)), by
      rw [map_mul, inorm_realIdele, ← inorm_eq_exp, ← map_mul, inv_mul_cancel, map_one], fun v => by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel_left]; rfl⟩
  obtain ⟨R, φ, h, -, y, n⟩ := Vectors.exists_space f
  obtain ⟨φ, h, n⟩ := exists_vector_at (h.mono S.empty_subset) l n (e := e) fun v _ => by simp [loc]
  obtain ⟨r, pr, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 <| (Metric.closedBall_mem_nhds (1 : mixedSpace F) one_pos |> eventually_mem_set.2).and
    (((mixedEmbedding.continuous_norm F).continuousAt.log (by simp)).abs.eventually_le_const (u := 1) (by simp))
  obtain ⟨μ, β, cont, int, dual, pos, supp, flat⟩ := exists_dual_bump (U := (arch e⁻¹.1 * ·) ⁻¹' Metric.closedBall 0 r)
    ((continuous_const_mul _).tendsto' _ _ (mul_zero _) (Metric.closedBall_mem_nhds _ pr))
  obtain ⟨C, b, B, cut⟩ := exists_cut_vector h l cont int e
  obtain ⟨P, small, clears⟩ := exists_clears R l
  let w (z) := ‖W φ (diagonalGL (e * z) 1)‖ ^ 2
  have pw : 0 < w 1 := by simp only [w, mul_one]; positivity
  have cw : Continuous w := ((W φ).continuous.comp (continuous_diagonalGL (continuous_const_mul e) continuous_const)).norm.pow 2
  obtain ⟨D, pD, vol⟩ := exists_le_volume (units_nhds.and ((cw.tendsto 1).eventually_const_le (half_lt_self pw)))
    (inter_mem (isOpen_integral.mem_nhds (zero_mem (integral F))) (((continuous_arch.const_mul (arch e.1)).tendsto' 0 0 (by simp)).eventually flat))
  refine ⟨C, 1, D * (2 / (w 1 / 2)), b, P, small, B, fun {S' m} sub L => ?_⟩
  obtain ⟨φ', h', dec, smooth, val⟩ := cut sub L
  refine ⟨_, dec, smooth, clears sub h' (h.mono sub) dec, fun {χ s₀} slow => ?_⟩
  let ρ (z : Idele F) := if (∀ v ∉ S', ‖ev v z.1‖ = 1) ∧ m.1 * (z.1 - 1) ∈ integral F then β (arch e.1 * arch (m.1 * (z.1 - 1))) * w z else 0
  have key (s z) : (shell S').indicator (torus φ' φ χ s 1) (e * z) = χ e * (ρ z * power χ (s - 1) z) := by
    have a : e * z ∈ shell S' ↔ ∀ v ∉ S', ‖ev v z.1‖ = 1 := by simp only [shell, Set.mem_ofPred_eq, ← mul_assoc, Units.val_mul, map_mul, loc, one_mul]
    have b (x) : (different F).1 * (e.1 * x) ∈ integral F ↔ x ∈ integral F := by simp only [mem_integral, ← mul_assoc, map_mul, loc, one_mul]
    simp only [Set.indicator_apply, a, torus, mul_one, val, dual, show m.1 * ((e * z).1 - e.1) = e.1 * (m.1 * (z.1 - 1)) by rw [Units.val_mul]; ring, b, ρ, ite_and]
    split_ifs
    · rw [QuotientGroup.mk_mul, map_mul (power _ _), power_mk χ _ e, one, mul_assoc (β _ : ℂ), Complex.mul_conj', map_mul arch]; simp [w]; ring
    all_goals simp
  have p (z) : 0 ≤ ρ z := ite_nonneg (mul_nonneg (pos _) (sq_nonneg _)) le_rfl
  have on (z) (n : ρ z ≠ 0) : |GaussianFoundations.Ideles.pos (z : Class F)| ≤ 1 ∧ ‖power χ (s₀ - 1) z - 1‖ ≤ 1 / 8 := by
    obtain ⟨⟨a, i⟩, n⟩ := ite_ne_right_iff.1 n
    have u (v) : ‖ev v z.1‖ = 1 := by
      by_cases s : v ∈ S'
      swap; exact a v s
      have q := (one_le_ev L.inv v).lt_of_ne' fun e => (L.unit v).1 e s
      have := i v
      rw [map_mul, norm_mul, map_sub, map_one] at this
      have : ‖ev v z.1 - 1‖ < ‖(1 : v.adicCompletion F)‖ := by rw [norm_one]; nlinarith
      simpa only [sub_add_cancel, norm_one] using (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne).trans (max_eq_right this.le)
    have c := mem_closedBall_zero_iff.1 (supp _ (left_ne_zero_of_mul n))
    simp only [← map_mul arch, Units.inv_mul_cancel_left] at c
    have d := norm_mul_le_of_le L.inv.1 c
    rw [← map_mul, Units.inv_mul_cancel_left, one_mul, map_sub, map_one] at d
    refine ⟨by simpa [pos_mk, inorm_eq, u] using (near (mem_closedBall_iff_norm.2 d)).2, slow.near z u ⟨?_, i⟩⟩
    exact add_mem_closedBall_iff_norm.1 (near (add_mem_closedBall_iff_norm.2 c)).1
  have i : Integrable ρ := integrable_weight (χ := χ) (s := 4 - 1) (fun z n => (on z n).1) (by
    simpa only [key, inv_mul_cancel_left₀ (Circle.coe_ne_zero _)] using
      (((integrable_torus h'.1 χ φ (s := 4) (by norm_num) 1).indicator (measurableSet_shell S')).comp_mul_left e).const_mul (χ e : ℂ)⁻¹) p
  refine ⟨fun s => χ e * ∫ z, ρ z * power χ (s - 1) z,
    ((differentiable_weight (fun z n => (on z n).1) i).comp (differentiable_id.sub_const 1)).const_mul _, ?_, fun s q => ?_⟩
  · refine (vol m L.inv {z | w 1 / 2 ≤ ρ z} (fun z a b => ?_) (i.measure_ge_lt_top (half_pos pw)).ne).trans ?_
    · exact a.2.trans_eq ((ite_eq_left ⟨fun v _ => a.1 v, b.1⟩).trans (by rw [show β _ = 1 from b.2, one_mul])).symm
    have := inorm_pos m
    grw [(le_div_iff₀' (half_pos pw)).2 ((mul_meas_ge_le_integral_of_nonneg (.of_forall p) i _).trans (integral_weight_le i p fun z n => (on z n).2))]
    rw [norm_mul, Circle.norm_coe]; apply le_of_eq; ring
  rw [double_mul_zeta h'.1 (h.mono sub).1 χ (fun v n => l v (mt (@sub v) n)) (by simp) (by linarith), ← integral_indicator (measurableSet_shell S'),
    ← integral_mul_left_eq_self _ e]
  simp only [key, integral_const_mul]

end Automorphic.Rankin
