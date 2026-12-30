import Gln.Motives.WeilConjectures.Dwork.Complex
import Gln.Motives.WeilConjectures.Dwork.Robba
import Gln.Motives.WeilConjectures.Basic

open Filter Finset Function Module MvPolynomial Real Topology
open scoped NNReal

noncomputable section
namespace Weil

variable {K σ τ : Type} [NontriviallyNormedField K] {f g b : Series K σ} {m n n' : ℕ}
  {r : ℝ × ℝ} {ϖ : Kˣ} {P Q : MvPolynomial σ K} {e : τ ↪ σ}

variable (m n) in
@[simps! -isSimp]
def kernel : Series K σ →ₗ[K] End K (Series K σ) := by
  apply LinearMap.mk₂ K fun f b a ↦ exists_lsum.choose fun c ↦ b c * f (m • a - n • c)
  all_goals simp [← Pi.add_def, ← Pi.smul_def, mul_add, add_mul, -smul_eq_mul]

theorem kernel_eq {a s} (h : HasSum (fun c ↦ b c * f (m • a - n • c)) s) : kernel m n f b a = s :=
  exists_lsum.choose_spec _ _ h

variable [Fintype σ]

theorem kernel_single (a c) : kernel m n f (Pi.single c 1) a = f (m • a - n • c) :=
  kernel_eq ((hasSum_ite_eq c _).congr_fun (by grind))

theorem kernel_one [NeZero n] : kernel n n (Pi.single 0 1) b = b :=
  funext fun a ↦ kernel_eq <| (hasSum_ite_eq a _).congr_fun <| by
    simp +contextual [Pi.single_apply, sub_eq_zero, NeZero.ne, eq_comm, -nsmul_eq_mul]

def constantTerm : LinearMap.BilinForm K (Series K σ) :=
  ((kernel 1 1).compr₂ (.proj 0)).flip

theorem constantTerm_single (a) :
    constantTerm (Pi.single (-a) 1) b = b a ∧ constantTerm b (Pi.single (-a) 1) = b a :=
  ⟨by simp [constantTerm, kernel_single], kernel_eq ((hasSum_ite_eq a _).congr_fun (by grind))⟩

variable (ϖ P) in
theorem eq_zero_of_nabla [CharZero K] (h : ∀ a, b a ≠ 0 → ∃ v, 0 < a v ∧ nabla ϖ P v b a = 0) :
    b = 0 := by
  ext a
  induction a using Nat.strongRecMeasure fun a : σ → ℤ ↦ (size a).2 with | _ a ih
  by_contra (ne : b a ≠ 0)
  obtain ⟨v, pos, zero⟩ := h a ne
  have lower (u : σ →₀ ℕ) : u v * b (a - Nat.cast ∘ u) = 0 :=
    mul_eq_zero_of_ne_zero_imp_eq_zero fun hu ↦ ih _ <|
      sum_lt_sum (by simp) ⟨v, mem_univ v, by grind [Nat.cast_ne_zero, Pi.sub_apply]⟩
  simp [nabla_apply, lower, pos.ne', ne] at zero

theorem summable_weight (pole : r.1 < 0) (degree : 0 < r.2) :
    Summable fun a : σ → ℤ ↦ weight size r a := by
  have geometric : Summable fun k : ℤ ↦ exp (r.1 * (-k).toNat - r.2 * k.toNat) := by
    apply Summable.of_nat_of_neg <;>
      simpa [mul_comm _ (_ : ℕ).cast, neg_mul_eq_mul_neg, -mul_neg, summable_exp_nat_mul_iff]
  simpa [weight, size, mul_sum, ← sum_sub_distrib, exp_sum] using
    summable_prod fun _ : σ ↦ geometric

theorem weight_le (hn : 1 ≤ n) (pole : 0 < r.1) (degree : 0 < r.2) {a c u : σ → ℤ}
    (eq : m • a - n • c = u) :
    weight size r c ≤ weight size ((m / n : ℝ) • r) a * exp ((r.1 + r.2) * (size u).2) := by
  have sizes := size_le (eq.trans (one_nsmul u).symm)
  grw [hn] at sizes
  rify at sizes
  simp [← exp_add, field]
  nlinarith

structure IsOverconvergent (f : Series K σ) : Prop where
  mem : f ∈ robba K size
  nonneg a : f a ≠ 0 → 0 ≤ a

namespace IsOverconvergent
variable (hf : IsOverconvergent f) (hg : IsOverconvergent g)
include hf

theorem norm : IsOverconvergent (‖f ·‖) :=
  ⟨by simpa [kothe] using hf.mem, by simpa using hf.nonneg⟩

theorem eventually_summable : ∀ᶠ δ in 𝓝 0, Summable fun a ↦ ‖f a‖ * exp (δ * (size a).2) := by
  obtain ⟨⟨ε, ρ⟩, ⟨pos, -⟩, bound⟩ := (radii_order.and hf.mem).exists
  obtain ⟨C, hC⟩ := exists_le_weight bound
  filter_upwards [gt_mem_nhds pos] with δ lt
  refine ((summable_weight (r := (-1, ρ - δ)) neg_one_lt_zero
    (sub_pos.2 lt)).mul_left C.1).of_norm_bounded fun a ↦ ?_
  by_cases zero : f a = 0
  · simp [zero, mul_nonneg, exp_nonneg]
  have no_pole : (size a).1 = 0 := by simpa [size] using! hf.nonneg _ zero
  grw [norm_mul, norm_norm, hC]
  simp [weight, no_pole, sub_mul, exp_sub, exp_neg, field]

theorem filtered [NeZero m] [NeZero n] {c : K} : Filtered 0 (twist c (kernel m n f)) := by
  refine ⟨fun x I a zero ↦
    mul_eq_zero_of_right _ <| kernel_eq <| hasSum_zero.congr_fun fun d ↦ ?_⟩
  refine mul_eq_zero.2 <| or_iff_not_imp_right.2 fun ne ↦ zero I d (by simp) fun v ↦ ?_
  have le : n * d v ≤ m * a v := sub_nonneg.1 (hf.nonneg _ ne v)
  unfold level
  split_ifs <;> nlinarith [NeZero.pos m, NeZero.pos n]

variable [CompleteSpace K] [NeZero n] [NeZero n']

variable (m n) in
theorem norm_le : ∀ᶠ r in 𝓝[>] 0 ×ˢ 𝓝[>] 0, ∃ C : ℝ≥0, ∀ b (D : ℝ≥0),
    (∀ a, ‖b a‖ ≤ D * weight size r a) → ∀ a,
      ‖kernel m n f b a‖ ≤ C * D * weight size ((m / n : ℝ) • r) a ∧
        HasSum (fun c ↦ b c * f (m • a - n • c)) (kernel m n f b a) := by
  rw [← nhdsWithin_prod_eq, eventually_nhdsWithin_iff]
  filter_upwards [(continuous_add.tendsto' 0 0 (by simp)).eventually hf.eventually_summable]
    with r summable ⟨pole, degree⟩
  set w := fun a ↦ ‖f a‖ * exp ((r.1 + r.2) * (size a).2)
  refine ⟨‖tsum w‖₊, fun b D hb a ↦ ?_⟩
  let u (c : σ → ℤ) := m • a - n • c
  have inj : Injective u := sub_right_injective.comp (nsmul_right_injective (NeZero.ne n))
  have term (c) : ‖b c * f (u c)‖ ≤ D * weight size ((m / n : ℝ) • r) a * w (u c) := by
    grw [norm_mul, hb, weight_le NeZero.one_le pole degree (rfl : u c = _)]
    simp [w, field]
  have weights : Summable (w ∘ u) := summable.comp_injective inj
  have converges : Summable fun c ↦ b c * f (u c) := (weights.mul_left _).of_norm_bounded term
  grw [kernel_eq converges.hasSum, tsum_of_norm_bounded (weights.hasSum.mul_left _) term,
    tsum_comp_le_tsum_of_inj summable (fun _ ↦ by positivity) inj, le_norm_self (tsum w)]
  exact ⟨by simp [field], converges.hasSum⟩

variable (hb : b ∈ robba K size)
include hb

theorem hasSum (a : σ → ℤ) : HasSum (fun c ↦ b c * f (m • a - n • c)) (kernel m n f b a) := by
  obtain ⟨r, ⟨C, schur⟩, bounded⟩ := (Eventually.and (curry_le_prod (hf.norm_le m n)) hb).exists
  obtain ⟨D, hD⟩ := exists_le_weight bounded
  exact (schur b D hD a).2

theorem mem_robba [NeZero m] : kernel m n f b ∈ robba K size := by
  have pos : (0 : ℝ) < n / m := by simp [NeZero.pos]
  filter_upwards [(radii_room _ pos _ pos).eventually (.and hb (curry_le_prod (hf.norm_le m n)))]
    with r ⟨bounded, C, schur⟩
  obtain ⟨D, hD⟩ := exists_le_weight bounded
  have back : (m / n : ℝ) • (n / m : ℝ) • r = r := by simp [smul_smul, NeZero.ne]
  exact .of_const_mul_right <| .of_norm_le fun a ↦ back ▸ (schur b D hD a).1

theorem kernel_shift (u a) :
    kernel m n f (LinearMap.funLeft K K (· - u) b) a = kernel 1 n f b (m • a - n • u) :=
  kernel_eq <| (Equiv.addLeft u).hasSum_iff.1 <|
    (hf.hasSum hb _).congr_fun (by simp [sub_sub, mul_add])

theorem restrict_kernel (free : b.support ⊆ Set.range (extend e · 0)) (a) :
    kernel m n f b (extend e a 0) = kernel m n (restrict K e f) (restrict K e b) a := by
  have sum : HasSum (fun c ↦ b c * f (m • extend e a 0 - n • c)) _ := hf.hasSum hb _
  rw [← (extend_injective e.injective 0).hasSum_iff (by grind [mem_support])] at sum
  refine (kernel_eq (sum.congr_fun fun c ↦ ?_)).symm
  simp [← extend_smul, ← extend_sub, -nsmul_eq_mul]

theorem kernel_comm : kernel 1 1 b f = kernel 1 1 f b :=
  funext fun a ↦ kernel_eq <| (Equiv.subLeft a).hasSum_iff.1 <|
    (hf.hasSum hb a).congr_fun (by simp [mul_comm])

variable (m n ϖ P Q) in
theorem nabla_kernel (v) : (m : K) • nabla ϖ P v (kernel m n f b) =
    kernel m n (nabla ϖ (P.expand m - Q.expand n) v f) b +
      (n : K) • kernel m n f (nabla ϖ Q v b) := by
  rw [P.as_sum, Q.as_sum]
  ext a
  simp only [nabla, map_sum, map_sub, mul_sub, mul_sum, expand_monomial, X_mul_pderiv_monomial]
  simp [hf.kernel_shift hb, -nsmul_eq_mul]
  simp only [kernel_apply_apply, ← smul_eq_mul, ← map_smul, ← map_add, ← map_sub, ← map_sum,
    ← map_nsmul]
  congr with c
  simp [Pi.sub_def, mul_sum, mul_sub, sub_right_comm, mul_left_comm, mul_assoc]
  ring

theorem constantTerm_nabla (v) :
    constantTerm b (nabla ϖ (-P) v f) = -constantTerm (nabla ϖ P v b) f := by
  simpa [constantTerm, nabla_apply, eq_neg_iff_add_eq_zero] using
    congrFun (hf.nabla_kernel 1 1 ϖ 0 P hb v).symm 0

include hg

theorem kernel_kernel :
    kernel m n f (kernel 1 n' g b) = kernel m (n * n') (kernel 1 n f g) b := by
  ext a
  have hb' : (‖b ·‖) ∈ robba ℝ size := by simpa [kothe] using hb
  obtain ⟨s, hs⟩ : Summable fun (e, c) ↦ b c * g (1 • e - n' • c) * f (m • a - n • e) := by
    refine .of_norm ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun e ↦ ?_, ?_⟩)
    ·
      simpa only [norm_mul] using (hg.norm.hasSum hb' e).summable.mul_right _
    ·
      simpa only [norm_mul, tsum_mul_right, (hg.norm.hasSum hb' _).tsum_eq] using
        (hf.norm.hasSum (hg.norm.mem_robba hb') a).summable
  trans s
  ·
    exact kernel_eq (hs.prod_fiberwise fun e ↦ (hg.hasSum hb e).mul_right _)
  refine .symm <| kernel_eq <| ((Equiv.prodComm ..).hasSum_iff.2 hs).prod_fiberwise fun c ↦
    (Equiv.addRight (n' • c)).hasSum_iff.1 <|
      ((hf.hasSum hg.mem _).mul_left _).congr_fun fun e ↦ ?_
  have exponent : (n * n') • c + n • e = n • (e + n' • c) := by module
  simp [sub_sub, exponent, mul_assoc, -nsmul_eq_mul]

theorem constantTerm_kernel :
    constantTerm (kernel 1 n f b) g = constantTerm b (kernel n 1 f g) := by
  simp [constantTerm, kernel_apply_apply, hg.kernel_kernel hf hb, hf.kernel_comm hg.mem]

end IsOverconvergent

variable (ϖ P) in
structure IsExp (f : Series K σ) : Prop extends IsOverconvergent f where
  one : f 0 = 1
  horizontal v : nabla ϖ P v f = 0

theorem isExp_one (h : ∀ v, P.pderiv v = 0 := by simp) : IsExp ϖ P (Pi.single 0 1) where
  mem := single_mem_kothe
  nonneg := by grind
  one := by simp
  horizontal := by simp +contextual [nabla, h, Pi.single_apply, _root_.funext_iff]

protected theorem IsExp.kernel [CompleteSpace K] (n) [NeZero n] (hf : IsExp ϖ P f)
    (hg : IsExp ϖ Q g) : IsExp ϖ (P + Q.expand n) (kernel 1 n f g) := by
  have low (a) (h : ¬0 < a) : kernel 1 n f g a = f a := by
    rw [kernel_eq (hasSum_single 0 fun c hc ↦ by_contra fun ne ↦ h ?_)]
    · simp [hg.one]
    grw [nsmul_pos ((hg.nonneg _ (left_ne_zero_of_mul ne)).lt_of_ne' hc) (NeZero.ne n)]
    simpa using hf.nonneg _ (right_ne_zero_of_mul ne)
  refine ⟨⟨hf.mem_robba hg.mem, by grind [hf.nonneg]⟩, by simp [low, hf.one], fun v ↦ ?_⟩
  simpa [hf.horizontal, hg.horizontal] using hf.nabla_kernel 1 n ϖ (P + Q.expand n) Q hg.mem v

variable (ϖ P) in
def exponential : Series K σ := Classical.epsilon (IsExp ϖ P)

variable [CharZero K]

theorem IsExp.exponential_eq (hf : IsExp ϖ P f) : exponential ϖ P = f := by
  have hg : IsExp ϖ P (exponential ϖ P) := Classical.epsilon_spec ⟨f, hf⟩
  refine sub_eq_zero.1 (eq_zero_of_nabla ϖ P fun a ne ↦ ?_)
  have pos : 0 < a := by
    grind [lt_iff_le_and_ne, hf.nonneg a, hg.nonneg a, hf.one, hg.one, Pi.sub_apply]
  simpa [hf.horizontal, hg.horizontal] using (Pi.lt_def.1 pos).2

theorem IsExp.restrict [Fintype τ] (hf : IsExp ϖ P f) :
    restrict K e f = exponential ϖ (P.killCompl e.injective) := .symm <| exponential_eq
  { mem := (kothe_move radii_order radii_room).along hf.mem (extend e · 0)
    nonneg a ne v := by simpa [e.injective] using hf.nonneg _ ne (e v)
    one := by simpa [extend_zero] using hf.one
    horizontal v := by
      rw [← restrict_nabla fun a ne v _ ↦ hf.nonneg a ne v, hf.horizontal, map_zero] }

end Weil
