import Gln.GaussianModel.RationalPoints.Construction.Configurations.IntersectionNumbers
import Gln.GaussianModel.RationalPoints.Construction.Configurations.Margins
import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.RealForms

noncomputable section
namespace GaussianFoundations.Points.Construction.WeightedConfiguration
open Finset Zeros.Spectrum Filter Topology DeterminantCycleExpansion
open Zeros (Spectrum)
open Rules (mass comass)
open scoped RealInnerProductSpace
variable {Z : Flow} {S : Spectrum Z} {I : Type*} [DecidableEq I] {s t : Finset I} {i j : I} {m : Matching I}

theorem Matching.closed_pair (m : Matching I) (i) : m.Closed {i, m.p i} := by simp [Closed, m.invol]

@[elab_as_elim] theorem Matching.Closed.induction {P : ∀ s, m.Closed s → Prop} (empty : P ∅ nofun)
    (union : ∀ i s k k', Disjoint {i, m.p i} s → P s k → P ({i, m.p i} ∪ s) k') {s} (k : m.Closed s) : P s k := by
  induction s using Finset.strongInduction with | H s ih => ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, a⟩
  · exact empty
  have l : {i, m.p i} ⊆ s := by simp [insert_subset_iff, a, k i a]
  have e := union_sdiff_of_subset l
  have k' : m.Closed (s \ {i, m.p i}) := fun j => by have := m.invol; have := k j; grind
  simpa only [e] using union i _ k' (e.symm ▸ k) disjoint_sdiff (ih _ (sdiff_ssubset l (by simp)) k')

omit [DecidableEq I] in
theorem Matching.size_nonneg (m : Matching I) (x : I → S.N) (i) : 0 ≤ m.size x i := div_nonneg (by positivity) (m.pos i).le

theorem det_pair (n : i ≠ j) (M) : det (trace S) {i, j} M = (trace S).t (M i i) * (trace S).t (M j j) - (trace S).t (M j i * M i j) := by
  have one (M) : det (trace S) {j} M = (trace S).t (M j j) := by simpa using det_insert (trace S) (notMem_empty j) M
  simp [det_insert _ (notMem_singleton.2 n), der, one]

theorem cof_pair (n : i ≠ j) (M) : cof (trace S) {i, j} M i i = (trace S).t (M j j) • 1 ∧ cof (trace S) {i, j} M j i = -M j i := by
  have : det (trace S) {j} M = (trace S).t (M j j) := by simpa using det_insert (trace S) (notMem_empty j) M
  simp [cof_self _ (notMem_singleton.2 n), cof_last _ (notMem_singleton.2 n), this]

theorem chi_pair (g : WeightedConfiguration S I) (n : i ≠ j) (x v) :
    g.chi {i, j} x v = ‖x i‖ ^ 2 * ‖v j‖ ^ 2 + ‖x j‖ ^ 2 * ‖v i‖ ^ 2 - 2 * ⟪v i * star (v j), x i * star (x j)⟫ := by
  rw [chi_apply, der₂, sum_pair n, erase_insert (by simpa), erase_insert_of_ne n, two_mul]
  nth_rw 2 [← N.inner_star]
  simp [det_pair n, n, n.symm, outer, trace_apply, N.norm_sq, N.inner_eq, N.τ_comm (star _), N.τ_comm (x j * star (x i))]; ring

namespace Bond
variable (b : Bond S) {π : S.Zero} {e : S.N}

theorem exists_bond [S.Growth] (h : star e = e) : ∃ b : Bond S, ∃ t > (0 : ℝ), b.cls = t • e := by
  obtain ⟨ψ, d, adj, q⟩ : ∃ ψ, S.Divisor ψ ∧ Z.adj ψ = ψ ∧ S.classOf ψ = (2 : ℝ) • e := by
    obtain ⟨ψ, d, q, -⟩ := exists_divisor_low e 0 one_pos
    exact ⟨_, d.add d.adj, by simp [Rules.adj_add, add_comm], by simp [classOf_add d.1 d.adj.1, WeightedConfiguration.classOf_adj, q, h, two_smul]⟩
  obtain ⟨a, m⟩ := exists_margin (S := S) d.test one_pos
  have small : ∀ᶠ t : ℝ in 𝓝 0, t * mass ψ + t * max 1 a < 1 / 2 ∧ 3 / 4 < (1 - t * mass ψ) ^ 2 - ‖t • S.classOf ψ‖ ^ 2 :=
    .and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp)) (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by norm_num))
  obtain ⟨t, p, l, l'⟩ := small.exists_gt
  exact ⟨⟨t • ψ, d.smul p.le, by simp [Rules.adj_smul, adj], ⟨_, (m.mono (le_max_left 1 a) (le_max_right 1 a)).smul p.le, by simpa using l⟩,
    by simpa [classOf_smul d.1] using l'⟩, t * 2, by positivity, by simp [cls, classOf_smul d.1, q, smul_smul]⟩

theorem lt_rank : 3 / 4 < b.rank := b.large
theorem rank_pos : 0 < b.rank := lt_trans (by norm_num) b.large
theorem a_le : b.a ≤ 1 := sub_le_self _ b.divisor.profile.mass_nonneg
theorem a_pos : 0 < b.a := b.small.elim fun _ h => sub_pos.2 (by linarith [h.1.nonneg.1, h.2])
theorem rank_le : b.rank ≤ 1 := (sub_le_self _ (sq_nonneg _)).trans (pow_le_one₀ b.a_pos.le b.a_le)
theorem norm_cls_le : ‖b.cls‖ ≤ 1 / 2 := by have := b.lt_rank; rw [rank] at this; nlinarith [b.a_le, b.a_pos]
@[simp] theorem star_cls : star b.cls = b.cls := by rw [cls, ← WeightedConfiguration.classOf_adj, b.adj]
@[simp] theorem bondConfiguration_w : (b.gas m).w = m.w := rfl

theorem spare (m : Matching I) (s) : (b.gas m).Spare s fun i => m.w i / 2 := by
  obtain ⟨a, h, l⟩ := b.small
  refine ⟨fun i _ j _ => by dsimp [gas]; split <;> simp [b.divisor], fun i j => if j = m.p i ∧ i ≠ j then a else 0, fun i _ j _ => ?_, fun i _ => ?_⟩
  · have := m.invol
    dsimp only [gas]; split_ifs <;> first | exact h | exact Principal.zero.margin | grind
  · have := m.pos i; have := m.one i
    simp only [gas, apply_ite mass, Rules.mass_zero, ite_add_ite, add_zero, ite_and, sum_ite_eq']
    grind

theorem room (m : Matching I) (s) : (b.gas m).Room s := (b.spare m s).mono fun i _ => (half_pos (m.pos i)).le

theorem apart (k : m.Closed s) (d : Disjoint s t) : (b.gas m).Apart s t :=
  ⟨d, fun i a j n => by simp [gas, (disjoint_iff_ne.1 d _ (k i a) j n).symm]⟩

section
variable (n : m.p i ≠ i)
include n

theorem mat_pair : ∀ k ∈ ({i, m.p i} : Finset I), ∀ l ∈ ({i, m.p i} : Finset I), (b.gas m).mat {i, m.p i} k l = if k = l then b.a • 1 else ↑b.cls := by
  simp [mat, gas, sum_pair n.symm, n, n.symm, m.invol, m.one, a, cls]

theorem rank_pair : (b.gas m).rank {i, m.p i} = b.rank := by
  simp [WeightedConfiguration.rank, det_pair n.symm, b.mat_pair n, n, n.symm, trace_apply, rank, N.norm_sq, sq b.a]

theorem mixed_pair (x v) : (b.gas m).mixed {i, m.p i} x v =
    star (x i) * b.cls * v (m.p i) + star (x (m.p i)) * b.cls * v i - b.a • (star (x i) * v i + star (x (m.p i)) * v (m.p i)) := by
  have := cof_pair (S := S) n; rw [Finset.pair_comm] at this
  simp [mixed, sum_pair n.symm, cof_pair n.symm, this, b.mat_pair n, n, n.symm, trace_apply, smul_mul_assoc]; abel

theorem degree_pair (x) : (b.gas m).degree {i, m.p i} x = 2 * ⟪x i, b.cls * x (m.p i)⟫ - b.a * (‖x i‖ ^ 2 + ‖x (m.p i)‖ ^ 2) := by
  simp only [degree_eq, b.mixed_pair n, map_sub, map_add, map_smul, mul_assoc, ← N.inner_eq, real_inner_self_eq_norm_sq, two_mul, smul_eq_mul]
  rw [real_inner_comm (b.cls * x i), N.inner_mul_left, star_cls]

theorem abs_error_pair (x v) : |(b.gas m).error {i, m.p i} x v| ≤ 40 * (m.size x i * m.size v i) := by
  have pa := b.a_pos; have pr := b.rank_pos
  have two : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 (by norm_num)
  have size (x : I → S.N) : m.size x i = ‖x i‖ ^ 2 + ‖x (m.p i)‖ ^ 2 := by simp [Matching.size, m.one i n]
  have d (x) : |(b.gas m).degree {i, m.p i} x| ≤ 2 * m.size x i := by
    grw [b.degree_pair n, abs_sub, abs_mul, abs_real_inner_le_norm, N.norm_mul_le, abs_two, abs_of_nonneg (by positivity), b.a_le, b.norm_cls_le, two, size]
    nlinarith [sq_nonneg (‖x i‖ - ‖x (m.p i)‖)]
  have k : ‖(b.gas m).mixed {i, m.p i} x v‖ ^ 2 ≤ 8 * (m.size x i * m.size v i) := by
    grw [b.mixed_pair n, norm_sub_le, norm_smul, Real.norm_of_nonneg pa.le, b.a_le, norm_add_le, norm_add_le]
    iterate 6 grw [N.norm_mul_le]
    grw [b.norm_cls_le, two, two, add_sq_le, size, size]
    simp only [norm_star]
    nlinarith [sq_nonneg (‖x i‖ * ‖v i‖ - ‖x (m.p i)‖ * ‖v (m.p i)‖), sq_nonneg (‖x i‖ * ‖v (m.p i)‖ - ‖x (m.p i)‖ * ‖v i‖),
      show 0 ≤ ‖x i‖ * ‖v i‖ * ‖x (m.p i)‖ * ‖v (m.p i)‖ by positivity]
  have c : |(b.gas m).chi {i, m.p i} x v| ≤ 3 * (m.size x i * m.size v i) := by
    grw [chi_pair _ n.symm, abs_sub, abs_mul, abs_real_inner_le_norm, N.norm_mul_le, N.norm_mul_le, abs_two, abs_of_nonneg (by positivity), two, size, size]
    simp only [norm_star]
    nlinarith [sq_nonneg (‖x i‖ * ‖v i‖ - ‖x (m.p i)‖ * ‖v (m.p i)‖), sq_nonneg (‖x i‖ * ‖v (m.p i)‖ - ‖x (m.p i)‖ * ‖v i‖),
      show 0 ≤ ‖x i‖ * ‖v i‖ * ‖x (m.p i)‖ * ‖v (m.p i)‖ by positivity]
  have px := m.size_nonneg x i; have pv := m.size_nonneg v i
  grw [error, abs_sub, abs_sub]
  simp only [chern_apply, kappa, b.rank_pair n, norm_smul, norm_inv, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_inv, abs_norm, abs_of_pos pr, mul_pow]
  grw [c, k, d, d, ← b.lt_rank, ← b.lt_rank]
  linarith [mul_nonneg px pv]

end

theorem rank_bondConfiguration (k : m.Closed s) : (b.gas m).rank s = ∏ i ∈ s, if m.p i = i then m.w i else √b.rank := by
  induction k using Matching.Closed.induction with
  | empty => simp
  | union i s k _ d ih =>
    rw [(b.apart (m.closed_pair i) d).rank_eq, ih, prod_union d]; congr 1
    rcases eq_or_ne (m.p i) i with n | n
    · simp [n]
    · simp [b.rank_pair n, prod_pair n.symm, m.invol, n, n.symm, b.rank_pos.le]

theorem rank_bondConfiguration_pos (k : m.Closed s) : 0 < (b.gas m).rank s := b.rank_bondConfiguration k ▸ prod_pos fun i _ => by split <;> simp [m.pos, b.rank_pos]

theorem chern_bondConfiguration (k : m.Closed s) (x) : (b.gas m).chern s x =
    ∑ i ∈ s, if m.p i = i then -‖x i‖ ^ 2 / m.w i else (⟪x i, b.cls * x (m.p i)⟫ - b.a * ‖x i‖ ^ 2) / b.rank := by
  induction k using Matching.Closed.induction with
  | empty => simp
  | union i s k _ d ih =>
    rw [(b.apart (m.closed_pair i) d).chern_eq (b.rank_bondConfiguration_pos (m.closed_pair i)).ne' (b.rank_bondConfiguration_pos k).ne', Form.add_apply, ih, sum_union d, chern_apply]; congr 1
    rcases eq_or_ne (m.p i) i with n | n
    · simp [n]
    · simp [b.rank_pair n, b.degree_pair n, sum_pair n.symm, m.invol, n, n.symm, real_inner_comm (b.cls * x i), N.inner_mul_left]; ring

theorem error_bondConfiguration (k : m.Closed s) (x v) : (b.gas m).error s x v = ∑ i ∈ s, (b.gas m).error {i, m.p i} x v / #{i, m.p i} := by
  induction k using Matching.Closed.induction with
  | empty => simp
  | union i s k _ d ih =>
    rw [(b.apart (m.closed_pair i) d).error_eq (b.rank_bondConfiguration_pos (m.closed_pair i)).ne' (b.rank_bondConfiguration_pos k).ne', ih, sum_union d]; congr 1
    rcases eq_or_ne (m.p i) i with n | n
    · simp [n]
    · simp [sum_pair n.symm, m.invol, pair_comm (m.p i), card_pair n.symm]

theorem abs_error_le (k : m.Closed s) (x v) : |(b.gas m).error s x v| ≤ 20 * ∑ i ∈ s, m.size x i * m.size v i := by
  grw [b.error_bondConfiguration k, abs_sum_le_sum_abs, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases eq_or_ne (m.p i) i with n | n
  · have p := m.pos i
    simp [n, error, chern_apply, kappa, norm_smul, Matching.size]
    grw [abs_sub, abs_sq, N.norm_mul_le]
    simp [abs_div, abs_of_pos p, mul_pow]
    field_simp; linarith [show 0 ≤ ‖x i‖ ^ 2 * ‖v i‖ ^ 2 by positivity]
  · simp [card_pair n.symm, abs_div]; linarith [b.abs_error_pair n x v]

theorem chern_real [Fintype I] (h : N.Minimal π e) {t : ℝ} (q : b.cls = t • e) (k : m.Closed s) :
    Form.comap (.lists e) ((b.gas m).chern s) = Form.ofMatrix e (.of fun i j => ‖e‖ ^ 2 *
      if i ∉ s then 0 else if m.p i = i then (if j = i then -(m.w i)⁻¹ else 0) else ((if j = m.p i then t else 0) - if j = i then b.a else 0) / b.rank) := by
  have unit : ∀ x : e.ideal, e * x = x := by rintro ⟨_, y, rfl⟩; simp [← mul_assoc, h.mul_self]
  ext x
  simp only [Form.comap_apply, b.chern_bondConfiguration k, Form.ofMatrix_apply, Matrix.of_apply, mul_div_cancel_left₀ _ (norm_sq_pos h).ne', ← Fintype.sum_ite_mem s]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : i ∈ s <;> by_cases n : m.p i = i <;>
    simp [a, n, q, smul_mul_assoc, unit, real_inner_smul_right, div_mul_eq_mul_div, ← sum_div, sub_mul, inv_mul_eq_div, neg_div]

end Bond
end GaussianFoundations.Points.Construction.WeightedConfiguration
