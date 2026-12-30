import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Dilation
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Staircase

noncomputable section
namespace RankTwoForms.Integers.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology ValuedField Orbits Finset Function
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q Q' : Width τ} {R : (τ → Qbar) → Prop} [RingClosed R] {L : Lin} {κ : Type} [Finite κ]
  {𝒜 : Acts Q R L} {ℬ : Acts Q' R L} {𝒥 : Acts (Q.mul Q') R L}

variable (Q ℬ) in
def period (n l : ℕ) := proj ℬ fun i v => v / Q i % n = l

variable (𝒥) in
structure IsPeriods [Ranked L] (c : ℕ → ℕ → L.Map Unit Unit) : Prop where
  orthogonal (n) : OrthogonalIdempotents (c n)
  rk_eq {m n : ℕ} : 0 < n → m ≤ n → rk (∑ l ∈ range m, c n l).range = m / n
  step (κ : Type) [Finite κ] {n l j} : l + j < n →
    each κ (c n (l + j)) * (shear κ 𝒥 * carry κ 𝒥 j * each κ (c n l)) = shear κ 𝒥 * carry κ 𝒥 j * each κ (c n l)

theorem IsJoint.isPeriods [Ranked L] (h : IsJoint 𝒜 ℬ 𝒥) : IsPeriods 𝒥 (period Q ℬ) where
  orthogonal n := OrthogonalIdempotents.iff_mul_eq.2 fun j k => by
    rw [period, period, proj_mul]
    by_cases e : j = k; · simp [e]
    simp +contextual [proj, ite_and, e]
  rk_eq {m n} p l := by
    rw [← rk_proj (ℬ := ℬ) (t := m / n) (mul_zero (n : ℝ) ▸ Q'.ratio_mul n h.ratio) (fun i => Nat.mul_pos p (Q.pos i))
      (fun i => Nat.mul_le_mul_right (Q i) l) (by simp [mul_div_mul_right, (Q.pos _).ne'])]
    simp only [period, proj, weight_sum _ fun _ => isWeight_ite (R := R) _]
    simp [← Nat.div_lt_iff_lt_mul (Q.pos _), Nat.mod_mul_left_div_self]
  step κ _ n l j lt := by
    simp only [period, h.each_weight (isWeight_ite _), carry, mul_assoc (shear ..), diag_mul (isDiag_ite (R := R) _) (isDiag_ite _), ite_zero_mul_ite_zero, mul_one]
    rw [← mul_assoc, diag_mul_shear (isDiag_ite _), mul_assoc, diag_mul (isDiag_ite _) (isDiag_ite _)]
    congr 2; ext i u v
    rw [ite_zero_mul_ite_zero, mul_one]; refine if_congr (and_iff_right_of_imp ?_) rfl rfl
    rintro ⟨rfl, rfl⟩
    rw [← Nat.mod_eq_of_lt lt, Nat.mod_add_mod, add_comm (v / _), ← Nat.add_mul_div_left _ _ (Q.pos i), add_assoc, Nat.mod_add_div]

theorem range_each (f : L.Map Unit Unit) : (each κ f).range = f.range.pow κ := by
  ext y; simp only [Lin.Map.mem_image, Lin.Sub.mem_top, true_and, Lin.Sub.mem_pow, Classical.skolem]
  exact ⟨fun ⟨x, e⟩ => ⟨fun k _ => x k, fun k => e ▸ rfl⟩, fun ⟨x, h⟩ => ⟨(x · ()), funext fun k => congrFun (h k) ()⟩⟩

variable {K : Lin} [Tensor K] [ValuedField K] {𝒥 : Acts (Q.mul Q') R K} {c : ℕ → ℕ → K.Map Unit Unit} {y : K.Map Unit Unit} {S : Set Site}

def untwist (c : ℕ → ℕ → K.Map Unit Unit) (y : K.Map Unit Unit) (n : ℕ) := ∑ l ∈ range (n + 1), c (n + 1) l * y ^ l

namespace IsPeriods
variable (h : IsPeriods 𝒥 c) (m : ∀ n l, Commute y (c n l))
include h m

omit [RingClosed R] in
theorem act_untwist (i : ∀ n l, c n l ∈ integral K Unit) (u : y.act (ball 0) = ball 0) (n) : (untwist c y n).act (ball 0) = ball 0 := by
  have k {y} (h : y ∈ integral K Unit) : untwist c y n ∈ integral K Unit := sum_mem fun _ _ => mul_mem (i ..) (pow_mem h _)
  have b := bijective_of_act u.ge
  refine le_antisymm (k u.le) (le_trans ?_ (act_mono _ (k (y := y.inv b) ((act_mono _ u.ge).trans (by simp [← act_comp])))))
  rw [← act_mul, untwist, untwist, sum_mul_sum_orthogonal (h.orthogonal _) fun _ _ => (m ..).pow_left _]
  simp only [pow_mul_pow_eq_one _ (show y * y.inv b = 1 from y.comp_inv b), mul_one]
  rw [eq_one_of_rk (h.orthogonal _).isIdempotentElem_sum (by rw [h.rk_eq n.succ_pos le_rfl, div_self (by positivity)]; simp), act_one]

theorem tendsto (r : Q'.Ratio Q 0) (s : Commute (each κ y) (shear κ 𝒥)) (t : ∀ j, Commute (each κ y) (carry κ 𝒥 j)) (b : Bijective y)
    (u : ∀ n, Bijective (untwist c y n)) (o : ∀ n, (On S).HasMap (untwist c y n)) {Z : K.Sub κ} (z : On Sᶜ Z) :
    Tendsto (fun n => (each κ (untwist c y n)).image ((shear κ 𝒥).preimage Z)) atTop (𝓝 ((dilation κ 𝒥 y).preimage Z)) := by
  refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => dist_nonneg) ((eventually_ge_atTop (Nat.card κ)).mono fun n p => ?_)
    (mul_zero (2 * Nat.card κ ^ 2 : ℝ) ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _)
  have k {l} (lt : l < n + 1) : each κ (untwist c y n) * each κ (c (n + 1) l) = each κ y ^ l * each κ (c (n + 1) l) := by
    rw [← map_pow, ← map_mul, ← map_mul]; congr 1
    simp [untwist, sum_mul, ← ((m ..).pow_left _).eq, mul_assoc, (h.orthogonal _).mul_eq, Nat.le_of_lt_succ lt]
  have e : (dilation κ 𝒥 y * each κ (untwist c y n) - each κ (untwist c y n) * shear κ 𝒥) * each κ (∑ l ∈ range (n + 1 - Nat.card κ), c (n + 1) l) = 0 := by
    rw [map_sum, mul_sum]; refine sum_eq_zero fun l w => ?_
    rw [mem_range] at w
    rw [sub_mul, sub_eq_zero, mul_assoc, k (by omega), mul_assoc (each κ _), ← mul_one (shear ..), ← sum_carry (𝒥 := 𝒥) r]
    simp only [dilation, mul_sum, sum_mul]; refine sum_congr rfl fun j v => ?_
    have lt : l + j < n + 1 := by rw [mem_range] at v; omega
    rw [← h.step κ lt, ← mul_assoc (each κ _), k lt, mul_assoc (_ ^ _), h.step κ lt, (((s.mul_right (t j)).mul_right ((m ..).map _)).pow_left _).eq]
    simp only [mul_assoc]; rw [← (((m ..).map (each κ)).pow_left (l + j)).eq, add_comm l, pow_add, mul_assoc]
  have le : (conj (u n)) ((shear κ 𝒥).preimage Z ⊓ (each κ (∑ l ∈ range (n + 1 - Nat.card κ), c (n + 1) l)).range) ≤ (dilation κ 𝒥 y).preimage Z := by
    refine Lin.Map.image_le_iff.2 fun x ⟨a, w⟩ => ?_
    obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 w
    replace e := congrArg (· x) e
    simp only [Lin.Map.mul_apply, Lin.Map.sub_apply, Lin.Map.zero_apply, sub_eq_zero] at e
    simpa only [Lin.Map.mem_preimage, e] using each_mem (o n) z (Lin.Map.mem_preimage.1 a)
  have := (excess_mono₃ le_rfl le).trans (((conj (u n)).excess_hom_eq (_ ⊓ ⊤) _).trans_le (excess_inf_inf ((shear κ 𝒥).preimage Z) ..))
  rw [excess_self₃, excess_of_ge₂ le_top, range_each, rk_pow, h.rk_eq n.succ_pos (Nat.sub_le ..), inf_top_eq, rk_top, Nat.cast_sub (by omega)] at this
  grw [← conj_apply (u n), dist_eq_two_mul_excess, this, Emb.rk_eq, rk_preimage_eq (bijective_shear r), rk_preimage_eq (bijective_dilation r t b)]
  apply le_of_eq; push_cast; field_simp; ring

end IsPeriods
end RankTwoForms.Integers.Gauss
