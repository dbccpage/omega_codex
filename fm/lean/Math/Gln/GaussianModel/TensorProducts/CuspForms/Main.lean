import Gln.GaussianModel.TensorProducts.CuspForms.Basic
import Gln.GaussianModel.TensorProducts.CuspForms.UniformErrors

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianTensorProducts.IsVector
open Grand Grand.𝔸 Grand.Limit
open GaussianTensorProducts.Cusp (whittakerFunction₂ bump theta seed mask primeTo)
open scoped ContDiff

variable {n N q : ℕ} {α : GaussianFoundations.Ideles.Place ℚ → Fin n → ℂ} {F : GL (Fin n) 𝔸 → ℂ} {χ : ℝ → ℂ} [NeZero n]
  (v : IsVector N α F) (smooth : ContDiff ℝ ∞ χ) (short : ∀ t, χ t ≠ 0 → |t| ≤ 1 / 4)

include smooth short in
theorem _root_.GaussianTensorProducts.Cusp.bounded_profile {ι : Type} {R : ι → ℝ} (t : ι → ℝ) : Bounded R fun i => χ (t i) :=
  ((HasCompactSupport.intro isCompact_Icc fun t => not_imp_comm.1 fun z => abs_le.1 (short t z)).exists_bound_of_continuous smooth.continuous).elim
    fun C le => .of_le_const C fun _ => le _

include v smooth short

theorem expands_zero (prime : q.Prime) (out : ¬q ∣ N) :
    Expands (fun R : ℝ => R) (fun _ => primeTo prime) 0 (fun _ => .univ) fun R h => big R ^ n * cuspWeight F χ R 0 h := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  let β : ContDiffBump (EuclideanSpace.single 0 1 : Euc (Fin (n + 1))) := ⟨1 / 2, 1, by simp, by norm_num⟩
  obtain ⟨Ψ, o⟩ := GaussianTensorProducts.Cusp.exists_schwartz (β.contDiff_normed (μ := MeasureTheory.volume)) β.hasCompactSupport_normed
  have near (x) (z : Ψ x ≠ 0) := (Set.ext_iff.1 (β.support_normed_eq (μ := MeasureTheory.volume)) x).1 (by simpa [o] using z)
  have two (x) (z : Ψ x ≠ 0) : ‖x‖ ≤ 2 := (norm_lt_of_mem_ball (near x z)).le.trans (by norm_num [β])
  have zero : Ψ 0 = 0 := by_contra fun z => by simpa [β] using near 0 z
  have one : ∫ x, Ψ x = 1 := by simp only [o, integral_complex_ofReal, β.integral_normed, Complex.ofReal_one]
  obtain ⟨X, s, c, t, κ, del, fix⟩ := v.delete (mt (GaussianTensorProducts.Cusp.Smooth.mem_place prime).1 out)
  obtain ⟨H, bh, ser⟩ := v.isWhit.series (χ := fun σ => χ σ * σ.exp) (R := fun R : ℝ => R) (a := fun _ => 0) two (GaussianTensorProducts.Cusp.saturated_primeTo prime) out
    (smooth.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp)) (fun _ z => short _ (left_ne_zero_of_mul z)) (GaussianTensorProducts.Cusp.isMask_mask prime κ)
    (.const _) ((Bounded.const 2).mul Bounded.self.big)
  replace ser := ser id 0 big big_pos (by simp) (.inv_of_le two_pos two_le_big)
  refine ⟨_, ⟨ser.twist, ⟨_, .const (N : ℝ), fun i => ⟨N, out, le_rfl, ser.level i⟩⟩, ser.smooth, ser.short, H, ser.tail.imp fun _ => .intro bh⟩, by simp, ?_⟩
  have err (a) : Negligible Prod.fst fun x : ℝ × _ =>
      χ (position x.2) * (position x.2).exp * c a * ((theta Ψ (big x.1) (t a * x.2) - absDet (t a * x.2)) * F (t a * x.2)) := by
    refine .by_cases (fun x => χ (position x.2) = 0) (Negligible.zero.congr fun x => by simp [x.2]) ?_
    refine (((GaussianTensorProducts.Cusp.bounded_profile smooth short _).mul (Bounded.ofReal (.of_le_const (Real.exp (1 / 4)) fun x => ?_))).mul (.const _)).mul_negligible
      (GaussianTensorProducts.Cusp.negligible_theta v one (r := |position (t a)| + 1 / 4) fun x => ?_)
    · simpa using le_of_abs_le (short _ x.2)
    grw [← short _ x.2, ← abs_add_le]
    simp only [position, map_mul, Real.log_mul (absDet_pos _).ne' (absDet_pos _).ne', neg_add, le_rfl]
  have all := (Bounded.self.big.ofReal.pow (n + 1)).mul_negligible (((GaussianTensorProducts.Cusp.bounded_profile smooth short (position ·.2)).mul_negligible
    ((v.negligible_floor Prod.fst).of_le fun x : ℝ × _ => norm_trunc_sub F x.1 x.2)).sub (Negligible.sum (s := s) fun a _ => err a))
  refine (all.exists_uniform (R := fun R : ℝ => R) Prod.fst).imp fun δ k => ⟨k.1, fun R h => le_of_eq_of_le (congrArg _ ?_) (k.2.2 (R, h))⟩
  have sum := v.isWhit.summable_bump (u := 0) two (big_pos R)
  have nz : (big R : ℂ) ≠ 0 := mod_cast (big_pos R).ne'
  have nz' : (absDet h : ℂ) ≠ 0 := mod_cast (absDet_pos h).ne'
  have e := v.poincare_eq (by simp [bump, zero]) sum
  rw [GaussianTensorProducts.Cusp.poincare_seed]
  simp only [poincare, ← del, ← mul_assoc (t _), Pi.zero_apply] at e ⊢
  rw [Summable.tsum_finsetSum fun a _ => (sum _).mul_left _, ← fix h]
  simp only [tsum_mul_left, e, cuspWeight, sub_zero, mul_sub, sub_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [show (position h).exp = (absDet h)⁻¹ by rw [position, Real.exp_neg, Real.exp_log (absDet_pos h)], theta, map_mul absDet]
  generalize (∑' l, _ : ℂ) = x
  push_cast; field_simp; ring

theorem expands (prime : q.Prime) (out : ¬q ∣ N) : ∃ C : ℕ, ∀ {ι : Type} {R a : ι → ℝ} {S : ι → Set ℕ}, Bounded R (fun i => Real.exp |a i|) →
    (∀ i (d : ℕ), ¬q ∣ d → d ≤ big (R i) ^ C → d ∈ S i) → Expands R S a (fun _ => .univ) fun i => cuspWeight F χ (R i) (a i) := by
  refine (v.expands_zero smooth short prime out).exists_le.imp fun C ex ι R a S b mem => ?_
  obtain ⟨τ, freq⟩ := v.exists_frequency
  obtain ⟨_, ex⟩ := ((ex (fun R => {d | ¬q ∣ d ∧ d ≤ big R ^ C}) fun _ _ => .intro).comp R).exists_le
  refine (congrArg _ (funext₂ fun i h => ?_)).mp ((ex S fun i d m _ => mem i d m.1 m.2).dilate b
    (c := fun i => (big (R i) ^ n * Complex.exp (τ * a i * .I))⁻¹) (.of_le_const 1 fun i => ?_))
  · have nz : (big (R i) : ℂ) ≠ 0 := mod_cast (big_pos _).ne'
    simp only [cuspWeight, trunc, GaussianTensorProducts.Cusp.Smooth.position_dilation, cutoff_congr (v.norm_dilation ..), freq, sub_zero]
    field_simp
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (by simpa [Complex.norm_exp, abs_of_pos (big_pos _)] using one_le_pow₀ (one_le_big (R i)))

theorem cuspidal {ι : Type} {R a : ι → ℝ} (b : Bounded R fun i => Real.exp |a i|) : Cuspidal R N a fun i => cuspWeight F χ (R i) (a i) := fun K bk => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  let β : ContDiffBump (0 : Euc (Fin (n + 1))) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨Ψ, o⟩ := GaussianTensorProducts.Cusp.exists_schwartz β.contDiff β.hasCompactSupport
  have two (x) (z : Ψ x ≠ 0) : ‖x‖ ≤ 2 := (mem_ball_zero_iff.1 (β.support_eq.subset (by simpa [o] using z))).le
  obtain ⟨H, bh, ser⟩ := v.isWhit.series two GaussianTensorProducts.Cusp.saturated_all (by simpa using v.level_ne) smooth short GaussianTensorProducts.Cusp.isMask_one b (bk.add bk)
  rw [show (nonZeroDivisors ℕ : Set ℕ) = {0}ᶜ by ext; simp] at ser
  refine ⟨H, bh, fun κ e u r l inv => ?_⟩
  have p (k) := (l k).1
  have le (k) : ‖u k‖ + 2 * r k ≤ K (e k) + K (e k) := by linarith [l k]
  refine ⟨_, ser e u r p le inv, fun k h j z c => ?_, ?_⟩
  · obtain rfl : j = .last n := Fin.ext (by simpa using c)
    exact GaussianTensorProducts.Cusp.mem_of_bump two (p k) (right_ne_zero_of_mul (left_ne_zero_of_mul z))
  have eq (k h) : poincare (seed (whittakerFunction₂ F) χ Ψ (fun _ => 1) (a (e k)) (u k) (r k)) h =
      χ (position h - a (e k)) * ((∑' l, bump Ψ (u k) (r k) (Matrix.vecMul (rat l) h⁻¹.1)) * F h) := by
    rw [GaussianTensorProducts.Cusp.poincare_seed, ← v.poincare_eq (by_contra fun z => ?_) (v.isWhit.summable_bump two (p k))]
    · simp only [one_mul]
    have : ‖u k‖ ≤ 2 * r k := by simpa using (GaussianTensorProducts.Cusp.mem_of_bump two (p k) z).1
    linarith [l k]
  let J := {x : κ × GL (Fin (n + 1)) 𝔸 // χ (position x.2 - a (e x.1)) ≠ 0 ∧ trunc F (R (e x.1)) x.2 = 0}
  obtain ⟨δ, neg, pos, high⟩ := ((GaussianTensorProducts.Cusp.bounded_profile smooth short fun x : J => position x.1.2 - a (e x.1.1)).mul_negligible
    (GaussianTensorProducts.Cusp.negligible_high (R := fun x : J => R (e x.1.1)) (h := (·.1.2)) (u := (u ·.1.1)) two v (p ·.1.1)
      (((bk.add bk).comp _).of_nonneg (fun x => by have := p x.1.1; positivity) (le ·.1.1))
      (((b.comp _).mul (.const (Real.exp (1 / 4)))).of_nonneg (fun _ => (Real.exp_pos _).le) fun x => by
        rw [← Real.exp_add, Real.exp_le_exp]; linarith [short _ x.2.1, abs_sub_abs_le_abs_sub (position x.1.2) (a (e x.1.1))]) (·.2.2))).exists_uniform
    (R := fun k => R (e k)) fun x : J => x.1.1
  obtain ⟨ε, neg', -, low⟩ := ((GaussianTensorProducts.Cusp.bounded_profile smooth short fun x : κ × _ => position x.2 - a (e x.1)).mul_negligible
    ((v.negligible_floor _).of_le fun x : κ × _ => norm_trunc_sub F (R (e x.1)) x.2)).exists_uniform (R := fun k => R (e k)) Prod.fst
  refine ⟨_, neg.max neg', fun k h alone => ?_⟩
  simp only [eq, cuspWeight] at alone ⊢
  by_cases x : χ (position h - a (e k)) = 0
  · simp [x, (pos k).le]
  by_cases y : trunc F (R (e k)) h = 0
  · rw [y, mul_zero, zero_sub, norm_neg]; exact le_max_of_le_left (high ⟨(k, h), x, y⟩)
  obtain ⟨l, m, one⟩ := alone (mul_ne_zero x y)
  rw [tsum_eq_single l fun l' => not_imp_comm.1 fun z => one l' (GaussianTensorProducts.Cusp.mem_of_bump two (p k) z), bump, ite_eq_left m.2, o,
    β.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (p k).le]; exact inv_mul_le_one_of_le₀ m.1 (p k).le),
    Complex.ofReal_one, one_mul, ← mul_sub]
  exact le_max_of_le_right (low (k, h))

end GaussianTensorProducts.IsVector
