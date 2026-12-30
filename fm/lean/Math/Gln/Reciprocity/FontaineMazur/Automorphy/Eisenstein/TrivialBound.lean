import Gln.Reciprocity.FontaineMazur.Automorphy.Eisenstein.Unfolding
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open Filter Finset FontaineMazurTheory.Automorphy.Hecke
open Real (log exp)
open scoped ContDiff Classical

namespace FontaineMazurTheory.Automorphy.Eisenstein

variable {K : Type} [Field K] [NumberField K] {n k l N : ℕ} {ι : Type} [Fintype ι]

private theorem norm_prod_le {f : Place K → ι → PowerSeries ℂ} (h : ∀ v i d, ‖PowerSeries.coeff d (f v i)‖ ≤ RamanujanSelberg.q v ^ d)
    (e : Place K →₀ ℕ) : ‖e.prod fun v d => PowerSeries.coeff d (∏ i, f v i)‖ ≤ exp (logNorm e) ^ (2 * Fintype.card ι) := by
  have one (v) (s : Finset ι) (d) : ‖PowerSeries.coeff d (∏ i ∈ s, f v i)‖ ≤ (RamanujanSelberg.q v ^ d) ^ (2 * #s) := by
    have := (one_lt_q v).le
    induction s using Finset.cons_induction generalizing d with
    | empty => rw [prod_empty, PowerSeries.coeff_one]; split_ifs <;> simp
    | cons i s hi ih =>
      rw [prod_cons, PowerSeries.coeff_mul]
      refine (norm_sum_le_of_le (n := fun _ => RamanujanSelberg.q v ^ d * (RamanujanSelberg.q v ^ d) ^ (2 * #s)) _ fun p hp => ?_).trans ?_
      · have := mem_antidiagonal.1 hp
        exact norm_mul_le_of_le ((h ..).trans (by gcongr; omega)) ((ih _).trans (by gcongr; omega))
      · grw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_add_one, succ_le_q_pow (v := v), card_cons]
        exact le_of_eq (by ring)
  rw [logNorm, Finsupp.sum, Real.exp_sum, ← prod_pow, Finsupp.prod, norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => by rw [Real.exp_nat_mul, Real.exp_log (q_pos v)]; exact one ..

private theorem norm_coefficient_le {b : Place K → ι → ℂ} (h : ∀ v i, ‖b v i‖ ≤ RamanujanSelberg.q v) (e) :
    ‖coefficient b e‖ ≤ exp (logNorm e) ^ (2 * Fintype.card ι) :=
  norm_prod_le (fun v i d => by grw [PowerSeries.coeff_mk, norm_pow, h]) e

private theorem norm_invCoefficient_le {b : Place K → ι → ℂ} (h : ∀ v i, ‖b v i‖ ≤ RamanujanSelberg.q v) (e) :
    ‖invCoefficient b e‖ ≤ exp (logNorm e) ^ (2 * Fintype.card ι) :=
  norm_prod_le (fun v i d => by obtain _ | _ | d := d <;> simp [h, PowerSeries.coeff_C, pow_nonneg (q_pos v).le]) e

variable (K) in
private theorem exists_norm_spread_le (c : ℕ) : ∃ C : ℕ, ∀ X ≥ 0, ∀ b : (Place K →₀ ℕ) → ℂ, (∀ e, ‖b e‖ ≤ exp (logNorm e) ^ c) →
    ∀ d A M, (∀ s, ‖A s‖ ≤ M) → ∀ s, ‖spread X b d A s‖ ≤ exp (C * (X + 1)) * M := by
  obtain ⟨C, card⟩ := exists_card_below_le K
  refine ⟨C + c, fun X hX b hb d A M le s => (norm_sum_le_of_le (n := fun _ => exp (X + 1) ^ c * M) _ fun e he =>
    norm_mul_le_of_le ((hb e).trans (by gcongr; linarith [mem_below.1 he])) (le _)).trans ?_⟩
  have := (norm_nonneg _).trans (le 0)
  grw [sum_const, nsmul_eq_mul, card X hX, ← Real.exp_nat_mul, Nat.cast_add, add_mul, Real.exp_add, mul_assoc]

def IsModerate (N : ℕ) (β : Place K → Fin n → ℂ) : Prop :=
  ∀ v, ¬Divides v N → ∀ i, ‖β v i‖ ^ 2 < RamanujanSelberg.q v ∧ ‖(β v i)⁻¹‖ ^ 2 < RamanujanSelberg.q v

variable {a : Place K → Fin n → ℂ} {β : Place K → Fin k → ℂ} {τ : Place K → Fin l → ℂ} {X : ℝ}

variable (k l) in
theorem exists_norm_total_le (ha : IsUnitary a) : ∃ C : ℕ, ∀ N (β : Place K → Fin k → ℂ) (τ : Place K → Fin l → ℂ),
    IsModerate N β → IsModerate N τ → ∀ X ≥ 0, ∀ A M, (∀ s, ‖A s‖ ≤ M) → ‖total N a β τ X A 0‖ ≤ exp (C * (X + 1)) * M := by
  obtain ⟨C₁, h₁⟩ := exists_norm_spread_le K (2 * Fintype.card (Fin l × Fin k))
  obtain ⟨C₂, h₂⟩ := exists_norm_spread_le K (2 * Fintype.card (Fin n × Fin k))
  obtain ⟨C₃, h₃⟩ := exists_norm_spread_le K (2 * Fintype.card (Fin n × Fin l))
  refine ⟨C₁ + C₂ + C₃, fun N β τ hβ hτ X hX A M le => ?_⟩
  have pair {p r} {b : Place K → Fin p → ℂ} {c : Place K → Fin r → ℂ} (hb : IsModerate N b) (hc : IsModerate N c) (v i) :
      ‖tensor (off N b) c v i‖ ≤ RamanujanSelberg.q v := by
    rw [tensor, off, norm_mul]; split_ifs with hv
    exacts [by simp [(q_pos v).le], by nlinarith [(hb v hv i.1).1, (hc v hv i.2).1, sq_nonneg (‖b v i.1‖ - ‖c v i.2‖)]]
  have ma : IsModerate N a := fun v _ i => by simp [ha v i, one_lt_q]
  refine (h₁ X hX (inverse N β τ) (fun e => ?_) _ _ _ (h₂ X hX _ (norm_coefficient_le (pair ma hβ)) _ _ _
    (h₃ X hX _ (norm_coefficient_le (pair ma hτ)) _ A M le)) 0).trans_eq (by simp only [Nat.cast_add, add_mul, Real.exp_add, mul_assoc])
  refine (norm_mul_le_of_le ?_ (norm_invCoefficient_le (pair hτ (c := β⁻¹) fun v hv i => by simpa using (hβ v hv i).symm) e)).trans_eq (one_mul _)
  simp [Complex.norm_exp, logNorm_nonneg]

theorem total_div (A : ℝ × ℝ → ℂ) (z s) : total N a β τ X (fun s => A s / z) s = total N a β τ X A s / z := by
  simp only [total, spread, sum_div, mul_div_assoc]

theorem total_sub (A : ℝ × ℝ → ℂ) (t) :
    total N a β τ X (fun s => A (t + s) - A s) 0 = total N a β τ X A t - total N a β τ X A 0 := by
  simp only [total, spread, ← sum_sub_distrib, ← mul_sub, zero_add, add_assoc]

theorem doubleSum_eq {α : ℝ → ℝ} {R x t : ℝ} (hα : ∀ u, α u ≠ 0 → -R ≤ u) (hx : x + R ≤ X) (ht : t + R ≤ X) :
    doubleSum α (tensor (off N a) β) (tensor (off N a) τ) (tensor (off N τ) β⁻¹) x t =
      total N a β τ X (fun s => α (x - (s.1 + s.2)) * α (t - s.2)) 0 := by
  have cut {x} (hx : x + R ≤ X) (e : Place K →₀ ℕ) (c : (Place K →₀ ℕ) → ℂ) :
      ∑ᶠ f, α (x - logNorm e - logNorm f) * c f = ∑ f ∈ below K X, α (x - logNorm e - logNorm f) * c f :=
    finsum_eq_sum_of_support_subset _ fun f ne => mem_below.2 (by
      linarith [hα _ (Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul ne)), logNorm_nonneg e])
  simp only [doubleSum, smoothSum, cut hx, cut ht]
  rw [finsum_eq_sum_of_support_subset (s := below K X) _ fun e ne => mem_below.2 (by
    obtain ⟨f, -, ne⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ne)
    linarith [hα _ (Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul ne)), logNorm_nonneg f])]
  simp only [total, spread, mul_sum, sum_mul]
  refine sum_comm.trans (sum_congr rfl fun f _ => sum_comm.trans (sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_))
  simp only [inverse, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, zero_add]
  ring_nf

theorem norm_total_le {ε δ Q R : ℝ} {p : ℝ × ℝ} (hε : 0 ≤ ε) (hQ : 0 ≤ Q) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1)
    (trivial : ∀ A M, (∀ s, ‖A s‖ ≤ M) → ‖total N a β τ X A 0‖ ≤ Q * M)
    (key : ∀ A M, Continuous A → (∀ s, A s ≠ 0 → ‖s - p‖ ≤ R) → (∀ s, ‖A s‖ ≤ M) →
      (∀ s, ‖s‖ ≤ δ → ‖total N a β τ X A s - 1‖ ≤ 1 / 20) → 1 ≤ ε * M)
    (j : ℕ) {A : ℝ × ℝ → ℂ} {M : ℝ} (smooth : ContDiff ℝ ∞ A) (supp : ∀ s, A s ≠ 0 → ‖s - p‖ + j ≤ R)
    (le : ∀ i ≤ j, ∀ s, ‖iteratedFDeriv ℝ i A s‖ ≤ M) : ‖total N a β τ X A 0‖ ≤ 20 ^ j * M * (ε + Q * δ ^ j) := by
  induction j generalizing A M
  all_goals
    have sup (s) : ‖A s‖ ≤ M := by simpa using le 0 (Nat.zero_le _) s
    have hM := (norm_nonneg _).trans (sup 0)
  case zero => nlinarith [trivial A M sup]
  case succ j ih =>
  by_contra! big
  have pos := big.trans_le' (c := 0) (by positivity)
  push_cast at supp
  have h := key (fun s => A s / total N a β τ X A 0) (M / ‖total N a β τ X A 0‖) (smooth.continuous.div_const _)
    (fun s ne => by linarith [supp s (div_ne_zero_iff.1 ne).1, j.cast_nonneg (α := ℝ)]) (fun s => by grw [norm_div, sup]) fun t ht => by
      rw [total_div, div_sub_one (norm_pos_iff.1 pos), ← total_sub, norm_div, div_le_iff₀ pos]
      have smooth' : ContDiff ℝ ∞ fun s => A (t + s) := by fun_prop
      refine (ih (M := M * δ) (smooth'.sub smooth) (fun s ne => ?_) fun i hi s => ?_).trans ?_
      · by_cases h : A s = 0
        · have := norm_sub_le (t + s - p) t
          rw [show t + s - p - t = s - p by abel] at this
          linarith [supp (t + s) (by simpa [h] using ne)]
        · linarith [supp s h]
      · rw [fun_iteratedFDeriv_sub_apply (contDiff_infty.1 smooth' i).contDiffAt (contDiff_infty.1 smooth i).contDiffAt,
          iteratedFDeriv_comp_add_left]
        refine (convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (C := M)
          (fun x _ => (contDiff_infty.1 smooth (i + 1)).differentiable_iteratedFDeriv (mod_cast i.lt_succ_self) x)
          (fun x _ => norm_fderiv_iteratedFDeriv.trans_le (le _ (by omega) x)) (Set.mem_univ _) (Set.mem_univ _)).trans ?_
        grw [add_sub_cancel_right, ht]
      · rw [pow_succ, pow_succ] at big
        linarith [mul_le_of_le_one_right (show 0 ≤ 20 ^ j * M * ε by positivity) δ1]
  rw [← mul_div_assoc, one_le_div pos, mul_comm] at h
  exact big.not_ge (h.trans (mul_le_mul (le_mul_of_one_le_left hM (one_le_pow₀ (by norm_num)))
    (le_add_of_nonneg_right (by positivity)) hε (by positivity)))

end FontaineMazurTheory.Automorphy.Eisenstein
