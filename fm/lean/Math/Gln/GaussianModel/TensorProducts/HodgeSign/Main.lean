import Gln.GaussianModel.TensorProducts.HodgeSign.Defs
import Gln.GaussianModel.TensorProducts.HodgeSign.Equation

noncomputable section
namespace GaussianTensorProducts.Sign
open Grand Grand.Limit Finset Filter Topology Pointwise
open Grand.Sign (HasPowers IsSteady cost)
open FormsAsCovers.Graph.Measure (seq Model)
open Chow (of)

variable {E P : Type} [AddCommGroup E] [Divisors P] {k d N : ℕ} {Y : Numbers E (2 * k + 1 + 1)} {Ω : Val E → ℝ} {M : Model P Y d Ω} {H D u v : P → ℝ}
  {T T' : ℕ → Val E → ℝ} {ξ : Cls P}

theorem exists_summands (h : IsConvex H) (m : ξ ∈ dominated H N) : ∃ (n : ℕ) (β : Fin n → ℂ) (L : Fin n → Fin N → P → ℝ), (∀ b i, IsConvex (L b i)) ∧
    IsConvex (H - ∑ b, ∑ i, L b i) ∧ ξ = ∑ b, β b • ∏ i, cl (L b i) := by
  replace m : ξ ∈ Submodule.span ℂ (cl '' {L | IsConvex L ∧ IsConvex fun p => H p - L p}) ^ N := by
    refine pow_le_pow_left' (Submodule.span_le.2 (Set.image_subset_iff.2 fun u (d : Dominates H u) => ?_)) N m
    have a := d.1.div_const zero_le_two
    have b := d.2.div_const zero_le_two
    rw [Set.mem_preimage, cl_congr (v := fun p => (H p + u p) / 2 - (H p - u p) / 2) fun p => by ring, cl_sub]
    exact sub_mem (Submodule.subset_span ⟨_, ⟨a, b.congr fun p => by ring⟩, rfl⟩) (Submodule.subset_span ⟨_, ⟨b, a.congr fun p => by ring⟩, rfl⟩)
  rw [Submodule.span_pow] at m
  obtain ⟨n, β, x, rfl⟩ := Submodule.mem_span_set'.1 m
  choose v mem e using fun b => Set.mem_pow_iff_prod.1 (x b).2
  choose L l e' using fun b i => (Set.mem_image ..).1 (mem b i)
  obtain ⟨t, pos, eq⟩ : ∃ t > (0 : ℝ), t * (n * N + 1) = 1 := ⟨_, inv_pos.2 (by positivity), inv_mul_cancel₀ (by positivity)⟩
  refine ⟨n, fun b => β b / t ^ N, fun b i p => t * L b i p, fun b i => (l b i).1.const_mul pos.le, ?_, ?_⟩
  · refine ((h.add (.sum (s := univ) fun b _ => .sum (s := univ) fun i _ => (l b i).2)).const_mul pos.le).congr fun p => ?_
    simp only [sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul, Pi.sub_apply, Finset.sum_apply, ← mul_sum]
    linear_combination H p * eq
  · simp only [cl_mul, prod_smul, e', e, prod_const, card_fin, smul_smul, div_mul_cancel₀ _ (pow_ne_zero N (Complex.ofReal_ne_zero.2 pos.ne'))]

variable (M) in
def Approx (u : P → ℝ) (T : ℕ → Val E → ℝ) : Prop := M.Bounded T ∧ M.Near u T

theorem Approx.add (a : Approx M u T) (b : Approx M v T') : Approx M (u + v) (T + T') := ⟨a.1.add b.1, a.2.add b.2⟩
theorem Approx.sup (a : Approx M u T) (b : Approx M v T') : Approx M (u ⊔ v) (T ⊔ T') := ⟨a.1.sup b.1, a.2.sup b.2⟩
theorem Approx.congr (a : Approx M u T) (e : ∀ p, u p = v p) : Approx M v T := funext e ▸ a

theorem Approx.sum {ι : Type} (s : Finset ι) {u : ι → _} {T : ι → _} (h : ∀ i, Approx M (u i) (T i)) : Approx M (∑ i ∈ s, u i) (∑ i ∈ s, T i) := by
  induction s using cons_induction with
  | empty => exact ⟨M.bounded_const .zero, M.near_const .zero⟩
  | cons i s _ ih => simpa only [sum_cons] using (h i).add ih

variable (M) in
theorem exists_approx (h : IsConvex u) : ∃ T, Approx M u T := M.exists_polytopes h

theorem isPolytope_sum_sub {ι : Type} [Fintype ι] {L : ι → Val E → ℝ} (p : ∀ i, IsPolytope (L i)) (i) : IsPolytope (∑ j, L j - L i) := by
  classical exact sum_erase_eq_sub (f := L) (mem_univ i) ▸ .sum fun j _ => p j

variable (M) in
theorem exists_fits {Q : Fin (k + 1) → P → ℝ} (h : Admissible H D Q) : ∃ (G T : _) (L : Fin (k + 1) → _), Approx M ((2 * k + 3) • H) G ∧ M.Near D T ∧
    (∀ i, Approx M (Q i) (L i)) ∧ ∀ n, Fits (G n) (T n) (L · n) := by
  choose q R r le eq using h.summand
  choose L l using fun i => exists_approx M (q i)
  choose L' l' using fun i => exists_approx M (r i)
  obtain ⟨A, a⟩ := exists_approx M ((h.2.convex.const_mul k.cast_nonneg).add h.2.2)
  obtain ⟨B, b⟩ := exists_approx M h.2.1
  have top := (a.sup (.sum univ fun i => (l i).add (l' i))).congr (v := fun p => (k + 1) * H p) fun p => by
    simp only [Pi.sup_apply, Finset.sum_apply, Pi.add_apply]
    have : 0 ≤ D p := h.1 p
    obtain z | n := eq_or_ne (D p) 0
    · have := sum_le_sum (s := univ) fun i _ => le i p
      simp only [sum_const, card_fin, nsmul_eq_mul, Nat.cast_succ] at this
      rw [max_eq_left] <;> linarith
    · simp only [eq _ p n, sum_const, card_fin, nsmul_eq_mul, Nat.cast_succ]
      exact max_eq_right (by linarith)
  refine ⟨_, A ⊔ ∑ i, (L i + L' i) + -A, L, ((top.add a).add b).congr fun p => by simp; ring, ?_, l, fun n => ⟨fun G => by simp, ⟨?_, ?_⟩, fun i => ?_⟩⟩
  · convert top.2.add a.2.neg using 1; ext; simp; ring
  · convert ((top.add top).add b).1.1 n using 1; simp only [Pi.add_apply, Pi.neg_apply]; ring
  · convert ((a.add a).add b).1.1 n using 1; simp only [Pi.add_apply, Pi.neg_apply]; ring
  refine ⟨(l i).1.1 n, _, ((isPolytope_sum_sub (fun i => ((l i).add (l' i)).1.1 n) i).add ((l' i).1.1 n)).add ((a.add b).1.1 n), fun G => ?_, fun G => ?_⟩ <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.sup_apply, Finset.sum_apply] <;> generalize ∑ i, (L i n G + L' i n G) = s <;> clear * - <;> grind

variable (M) in
def IsLimit (deg : Cls P →ₗ[ℂ] ℂ) : Prop := ∀ {j} {u : Fin j → P → ℝ} {T : Fin j → ℕ → Val E → ℝ}, (∀ i, M.Near (u i) (T i)) →
  Tendsto (fun n => (Y.num (∏ i, of (T i n)) : ℂ)) (hyperfilter ℕ) (𝓝 (deg (∏ i, cl (u i))))

theorem exists_limit {deg} (h : IsLimit M deg) {ι : Type} [Fintype ι] (u : ι → P → ℝ) (T : ι → _) (n : ∀ i, M.Near (u i) (T i)) :
    ∃ γ : ℝ, deg (∏ i, cl (u i)) = γ ∧ Tendsto (fun n => Y.num (∏ i, of (T i n))) (hyperfilter ℕ) (𝓝 γ) := by
  simp only [← (Fintype.equivFin ι).symm.prod_comp]
  have t := h fun i => n ((Fintype.equivFin ι).symm i)
  have r := (Complex.continuous_re.tendsto _).comp t
  exact ⟨_, tendsto_nhds_unique t r.ofReal, r⟩

variable [Module ℝ E] [Module ℚ E]

theorem sign_le (powers : HasPowers Y) (steady : IsSteady Y) {deg} (comp : IsLimit M deg)
    {A : Type} [Fintype A] {α : A → ℂ} {D : A → P → ℝ} {Q : A → Fin (k + 1) → P → ℝ} (h : IsConvex H) (mem : ξ ∈ dominated H (k + 1))
    {t : A → ℝ} (pt : ∀ a, 0 < t a) (total : ∑ a, t a ≤ 1) (ad : ∀ a, Admissible (t a • H) (D a) (Q a))
    (eq : cl H * ξ = ∑ a, α a • (cl (D a) * ∏ i, cl (Q a i))) {m : ℝ} (em : m = (∑ a, t a) * (2 * k + 3) + 1) :
    letI S a := (deg (cl (D a) * (∏ i, cl (Q a i)) * cl H ^ k)).re
    (∀ a, 0 ≤ S a) ∧ -(cost (k + 1) * (k + 1) * m ^ (k + 2) * ∑ a, ‖α a‖ ^ 2 * S a / t a) ≤ (-1) ^ (k + 1) * (deg (ξ * star ξ)).re := by
  have pm : 0 < m := by have := sum_nonneg (s := univ) fun a _ => (pt a).le; rw [em]; positivity
  obtain ⟨n, β, v, cv, rest, rfl⟩ := exists_summands h mem
  choose L l using fun b i => exists_approx M (cv b i)
  obtain ⟨R, rest⟩ := exists_approx M rest
  choose G T Q' g near q fits using fun a => exists_fits M (ad a)
  obtain ⟨K, top, big, fits⟩ : ∃ K, Approx M ((m : ℝ) • H) K ∧ (∀ b i n, IsPolytope (K n - L b i n)) ∧ ∀ a n, Fits (K n) (T a n) (Q' a · n) := by
    have x := Approx.sum univ fun b : _ × _ => l b.1 b.2
    have y := Approx.sum univ g
    refine ⟨_, ((x.add y).add rest).congr fun p => by simp [em, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]; ring, fun b i n => ?_, fun a n => (fits a n).mono ?_⟩
    · convert (isPolytope_sum_sub (fun b : _ × _ => (l b.1 b.2).1.1 n) (b, i)).add ((y.add rest).1.1 n) using 1
      simp only [Pi.add_apply, Finset.sum_apply]; ring
    · convert (isPolytope_sum_sub (fun a => (g a).1.1 n) a).add ((x.add rest).1.1 n) using 1
      simp only [Pi.add_apply, Finset.sum_apply]; ring
  choose δ eδ tδ using fun a => exists_limit comp (ι := (Unit ⊕ Fin (k + 1)) ⊕ Fin k) (Sum.elim (Sum.elim (fun _ => D a) (Q a)) fun _ => (m : ℝ) • H)
    (Sum.elim (Sum.elim (fun _ => T a) (Q' a)) fun _ => K) (Sum.forall.2 ⟨Sum.forall.2 ⟨fun _ => near a, fun i => (q a i).2⟩, fun _ => top.2⟩)
  choose γ eγ tγ using fun b c => exists_limit comp (Sum.elim (v b) (v c)) (Sum.elim (L b) (L c)) (Sum.forall.2 ⟨fun i => (l b i).2, fun i => (l c i).2⟩)
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_const, card_fin, univ_unique, card_singleton, pow_one] at eδ tδ eγ tγ
  have pos (a) : 0 ≤ δ a := ge_of_tendsto' (tδ a) fun n => degree_nonneg Y (top.1.1 n) (fits a n).1 (fun i => (q a i).1.1 n) k
  have clK : cl ((m : ℝ) • H) = ((m : ℝ) : ℂ) • cl H := cl_mul ..
  have part (r : ℂ →ₗ[ℝ] ℝ) : -(cost (k + 1) * (k + 1)) * (∑ a, (m * r (α a)) ^ 2 * δ a / t a) ≤ (-1) ^ (k + 1) * ∑ b, ∑ c, r (β b) * r (β c) * γ b c := by
    refine le_trans (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.2 (by unfold cost; positivity))) (sign_limit powers steady (α := fun a => m * r (α a))
      (β := fun b => r (β b)) top.1 (fun b i => (l b i).1) big near (fun a i => (q a i).1) fits (mem_of_forall_dual fun f kills => ?_) tδ ?_)
    · have z (a) : 0 ≤ (m * r (α a)) ^ 2 * δ a / t a := div_nonneg (mul_nonneg (sq_nonneg _) (pos a)) (pt a).le
      exact (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun a _ => (pt a).le) (fun a _ => z a) fun a _ => by
        rw [mul_pow, sq_abs, Real.sq_sqrt (pos a), mul_div_cancel₀ _ (pt a).ne']).trans (mul_le_of_le_one_left (sum_nonneg fun a _ => z a) total)
    · obtain ⟨F, val⟩ := exists_functional top.1 f kills
      have e : cl ((m : ℝ) • H) * ∑ b, β b • ∏ i, cl (v b i) = ((m : ℝ) : ℂ) • ∑ a, α a • (cl (D a) * ∏ i, cl (Q a i)) := by rw [clK, smul_mul_assoc, eq]
      have out (z : ℂ) (t : ℝ) : r (z * t) = r z * t := by rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
      replace e := congrArg (fun x => r (F x)) e
      simp only [mul_sum, smul_sum, mul_smul_comm, map_sum, F.map_smul, val top.2 fun i => (l _ i).2, val (near _) fun i => (q _ i).2, smul_eq_mul,
        mul_comm ((m : ℝ) : ℂ), out] at e
      simp only [mul_sum, mul_smul_comm, map_sub, map_sum, map_smul, smul_eq_mul, e, sub_eq_zero]
      exact sum_congr rfl fun a _ => by ring
    · simpa only [sq, sum_mul_sum, smul_mul_smul, map_sum, map_smul, smul_eq_mul] using
        tendsto_finsetSum univ fun b _ => tendsto_finsetSum univ fun c _ => (tγ b c).const_mul (r (β b) * r (β c))
  replace eδ (a) : δ a = m ^ k * (deg (cl (D a) * (∏ i, cl (Q a i)) * cl H ^ k)).re := by
    rw [← Complex.ofReal_re (δ a), ← eδ, clK, smul_pow, mul_smul_comm, map_smul, ← Complex.ofReal_pow, smul_eq_mul, Complex.re_ofReal_mul]
  refine ⟨fun a => nonneg_of_mul_nonneg_right (eδ a ▸ pos a) (by positivity), ?_⟩
  convert add_le_add (part Complex.reLm) (part Complex.imLm) using 1
  · simp only [mul_sum, ← sum_add_distrib, ← sum_neg_distrib, eδ, Complex.sq_norm, Complex.normSq_apply, Complex.reLm_coe, Complex.imLm_coe]
    exact sum_congr rfl fun a _ => by ring
  · simp only [star_sum, star_smul, star_prod, star_cl, sum_mul_sum, smul_mul_smul, map_sum, map_smul, eγ, ← mul_add, ← sum_add_distrib, Complex.re_sum]
    simp [add_mul]

end Sign

open Grand Grand.Limit Grand.Sign Filter Topology

variable {E P : Type} [AddCommGroup E] [Module ℝ E] [Module ℚ E] [Divisors P] {N d : ℕ} {Y : Numbers E (2 * N)} {Q : Val E → ℝ} {M : FormsAsCovers.Graph.Measure.Model P Y d Q}

theorem exists_signed_of_tendsto (pos : 0 < N) (powers : HasPowers Y) (steady : IsSteady Y) {deg : Cls P →ₗ[ℂ] ℂ}
    (h : ∀ {j} {u : Fin j → P → ℝ} {T : Fin j → ℕ → Val E → ℝ}, (∀ i, M.Near (u i) (T i)) →
      Tendsto (fun n => (Y.num (∏ i, Chow.of (T i n)) : ℂ)) (hyperfilter ℕ) (𝓝 (deg (∏ i, cl (u i))))) : ∃ c, Signed N c deg := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 pos
  obtain ⟨c, l⟩ := pow_unbounded_of_one_lt (cost (k + 1) * (k + 1) * (1 * (2 * k + 3) + 1) ^ (k + 2)) (one_lt_two (α := ℝ))
  refine ⟨c + (k + 3), fun H ξ A _ α D Q w two total cv m ad e => ?_⟩
  have pw (a) : 0 < w a := two_pos.trans_le (two a)
  have pt (a) := inv_pos.2 (pw a)
  have scale (a) : cl (fun p => (w a)⁻¹ * D a p) * ∏ i, cl (fun p => (w a)⁻¹ * Q a i p) = (((w a)⁻¹ ^ (k + 2) : ℝ) : ℂ) • (cl (D a) * ∏ i, cl (Q a i)) := by
    simp only [cl_mul, Finset.prod_smul, Finset.prod_const, Finset.card_fin, smul_mul_smul, ← pow_succ', Complex.ofReal_pow]
  obtain ⟨z, le⟩ := GaussianTensorProducts.Sign.sign_le (k := k) powers steady h (α := fun a => α a * (w a ^ (k + 2) : ℝ)) (D := fun a p => (w a)⁻¹ * D a p)
    (Q := fun a i p => (w a)⁻¹ * Q a i p) cv m pt total (fun a => ⟨fun p => mul_nonneg (pt a).le ((ad a).1 p), (ad a).2.const_mul (pt a).le, fun i =>
      let ⟨q, _, r, x, y⟩ := (ad a).3 i; ⟨q.const_mul (pt a).le, _, r.const_mul (pt a).le, fun p => (mul_add ..).ge.trans (mul_le_mul_of_nonneg_left (x p) (pt a).le),
        fun p n => (mul_add ..).symm.trans (congrArg _ (y p (right_ne_zero_of_mul n)))⟩⟩)
    (e.trans (Finset.sum_congr rfl fun a _ => by rw [scale, smul_smul, mul_assoc, ← Complex.ofReal_mul, ← mul_pow, mul_inv_cancel₀ (pw a).ne']; simp)) rfl
  rw [Finset.mul_sum] at le
  refine (neg_le_neg (Finset.sum_le_sum fun a _ => ?_)).trans le
  have : 0 ≤ cost (k + 1) := by unfold cost; positivity
  have := Finset.sum_nonneg (s := .univ) fun a _ => (pt a).le
  have o := pw a
  replace z := z a
  replace l := l.le.trans (pow_le_pow_left₀ zero_le_two (two a) c)
  grw [total, l]
  simp only [scale, smul_mul_assoc, map_smul, smul_eq_mul, Complex.re_ofReal_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos o _).le, inv_pow, Nat.add_sub_cancel]
  exact le_of_eq (by field_simp; ring)

attribute [local instance] FormsAsCovers.Graph.Measure.Model.Limits.ring FormsAsCovers.Graph.Measure.Model.Limits.algebra in
theorem exists_signed (Λ : M.Limits) (pos : 0 < N) (powers : HasPowers Y) (steady : IsSteady Y) {deg : Cls P →ₗ[ℂ] ℂ}
    (h : ∀ {j} {u : Fin j → P → ℝ}, (∀ i, IsDivisor (u i)) → deg (∏ i, cl (u i)) = Λ.deg (∏ i, Λ.cl (u i))) : ∃ c, Signed N c deg :=
  exists_signed_of_tendsto (M := M) pos powers steady fun n => h (fun i => (n i).1) ▸ (Λ.tendsto n).ofReal

end GaussianTensorProducts
