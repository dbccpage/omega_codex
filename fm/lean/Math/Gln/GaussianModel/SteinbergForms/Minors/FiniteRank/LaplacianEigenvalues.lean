import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.BlaschkeProducts
import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.SmallEigenvalues
import Mathlib.Analysis.Normed.Module.WeakDual

noncomputable section
namespace SteinbergForms.Minors
open Finset Polynomial Filter Topology
open scoped InnerProductSpace

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S K : ℕ → E →L[ℂ] E} {T : ℕ → H →L[ℂ] H} {η D ε : ℝ} {C : ℕ} {x : E}

def laplacian (K : ℕ → E →L[ℂ] E) (η : ℝ) (J : ℕ) : E →L[ℂ] E := 1 + ∑ j ∈ range (J + 1), ((2 * (η * 2 ^ j) : ℝ) : ℂ) • K j

theorem norm_scales_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {v : ℕ → V} (p : 0 < η) (h : ∀ j, ‖v j‖ ≤ D * 4⁻¹ ^ j) (J) :
    ‖∑ j ∈ range J, ((2 * (η * 2 ^ j) : ℝ) : ℂ) • v j‖ ≤ 4 * D * η := by
  have : 0 ≤ D := by simpa using (norm_nonneg _).trans (h 0)
  refine (norm_sum_le_of_le (n := fun j => 2 * η * D * (1 / 2) ^ j) _ fun j _ => ?_).trans (by grw [← mul_sum, sum_geometric_two_le]; linarith)
  grw [norm_smul, Complex.norm_of_nonneg (by positivity), h, show (1 / 2 : ℝ) = 2 * 4⁻¹ by norm_num, mul_pow]; exact le_of_eq (by ring)

theorem inner_laplacian (o : ‖x‖ = 1) (J) : ⟪x, laplacian K η J x⟫_ℂ = 1 + ∑ j ∈ range (J + 1), (2 * (η * 2 ^ j) : ℝ) * ⟪x, K j x⟫_ℂ := by
  simp [laplacian, inner_add_right, inner_sum, inner_smul_right, o]

theorem exists_tail (C : ℕ) : ∃ a ≠ 0, ∀ η > (0 : ℝ), ∀ ε > 0, ∃ i, ∀ J, ∀ S : Finset ℝ, (∀ s ∈ S, η * 2 ^ i < s ∧ s < η * 2 ^ J) →
    (∀ j ≤ J, #{s ∈ S | s < η * 2 ^ j} ≤ C ^ (j + 1)) → ∑ s ∈ S, (s ^ a)⁻¹ ≤ ε := by
  obtain ⟨a, n, big⟩ : ∃ a ≠ 0, (C : ℝ) < 2 ^ a := ⟨C + 1, by simp, mod_cast C.lt_succ_self.trans Nat.lt_two_pow_self⟩
  refine ⟨a, n, fun η p ε q => ?_⟩
  obtain ⟨F, small⟩ := summable_iff_vanishing_norm.1
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one (by positivity)).2 big)).mul_left (C ^ 2 / η ^ a)) ε q
  refine F.exists_nat_subset_range.imp fun i sub J S mem few => ?_
  calc _ ≤ ∑ s ∈ S, ∑ j ∈ Ico i J, if s < η * 2 ^ (j + 1) then ((η * 2 ^ j) ^ a)⁻¹ else 0 := sum_le_sum fun s m => by
        obtain ⟨u, v⟩ := mem s m
        obtain ⟨j, l, k⟩ := exists_nat_pow_near ((one_le_pow₀ one_le_two).trans ((lt_div_iff₀' p).2 u).le) one_lt_two
        rw [le_div_iff₀' p] at l; rw [div_lt_iff₀' p] at k
        refine le_trans ?_ (single_le_sum (a := j) (fun _ _ => by positivity) ?_)
        · simp only [k, ite_true]; gcongr
        · simpa [p, pow_lt_pow_iff_right₀] using And.intro (u.trans k) (l.trans_lt v)
    _ ≤ ∑ j ∈ Ico i J, C ^ 2 / η ^ a * (C / 2 ^ a : ℝ) ^ j := sum_comm.trans_le <| sum_le_sum fun j m => by
        grw [← sum_filter, sum_const, nsmul_eq_mul, few (j + 1) (mem_Ico.1 m).2, div_pow, mul_pow, pow_right_comm]; exact le_of_eq (by push_cast; ring)
    _ ≤ _ := (le_abs_self _).trans (small _ (.mono_right sub (by simp +contextual [disjoint_left]))).le

variable [CompleteSpace E] [CompleteSpace H] (pos : ∀ j, (S j).IsPositive) (near : ∀ j, ‖K j - S j‖ ≤ 4⁻¹ ^ j) (smooth : ∀ j, ‖K j x‖ ≤ D * 4⁻¹ ^ j)
  (energy : ∀ j, (T j).IsPositive) (few : ∀ j, FewSmallRayleighVectors (T j) 2⁻¹ (C ^ (j + 1)))

include pos near smooth in
theorem exists_solution {a} (n : a ≠ 0) (p : 0 < ε) : ∃ η > 0, ∀ J (Z : Finset ℝ), (∀ s ∈ Z, 0 < s) → ∑ s ∈ Z, s ≤ η → ∃ y, ‖y - x‖ ≤ ε ∧
    aeval (laplacian K η J ^ a) ((∏ s ∈ Z, (1 + s • X)) * X ^ 2 : ℝ[X]) y = aeval (laplacian K η J ^ a) (∏ s ∈ Z, (1 - s • X) : ℝ[X]) x := by
  obtain ⟨δ, d, B, res⟩ := exists_resolvent (E := E) n
  have k (c : ℝ) {ε} (p : 0 < ε) : ∀ᶠ η in 𝓝 0, c * η ≤ ε := ((continuous_const_mul c).tendsto 0).eventually_le_const (by simpa)
  obtain ⟨η, q, u, v⟩ := ((k (4 * 1) d).and (k (2 * B * B * ‖x‖ + 4 ^ (a + a) * (4 * D)) p)).exists_gt
  refine ⟨η, q, fun J Z z sum => ?_⟩
  obtain ⟨⟨U, e, inv⟩, res⟩ := res (laplacian K η J) fun x o => ⟨1 + ∑ j ∈ range (J + 1), 2 * (η * 2 ^ j) * (⟪x, S j x⟫_ℂ).re,
    le_add_of_nonneg_right (sum_nonneg fun j _ => mul_nonneg (by positivity) ((pos j).re_inner_nonneg_right x)), by
      have r (j) : ((⟪x, S j x⟫_ℂ).re : ℂ) = _ := (pos j).1.coe_re_inner_self_apply x
      grw [← u, ← norm_scales_le (v := K - S) q (by simpa only [one_mul]) (J + 1), ← ContinuousLinearMap.unit_le_opNorm _ x o.le]
      have l (y) : ‖⟪x, y⟫_ℂ‖ ≤ ‖y‖ := by simpa [o] using norm_inner_le_norm (𝕜 := ℂ) x y
      refine le_trans (le_of_eq (congrArg _ ?_)) (l _)
      simp [inner_laplacian o, r, inner_sum, inner_smul_right, inner_sub_right, mul_sub]⟩
  obtain ⟨G, eq, le⟩ := exists_blaschke (U ^ a) (by simpa only [Units.val_pow_eq_pow_val, e] using res) Z z
  refine ⟨G x, ?_, by rw [← e]; exact congr($eq x)⟩
  have one : ‖U.1 x - x‖ ≤ 4 * D * η := le_trans (by simp [e, laplacian]) (norm_scales_le q smooth (J + 1))
  have pow (k : ℕ) : ‖(U⁻¹.1 ^ k) x - x‖ ≤ 4 ^ k * (4 * D * η) := by
    have := (norm_nonneg _).trans one
    induction k with
    | zero => simpa
    | succ k h =>
      grw [show (U⁻¹.1 ^ (k + 1)) x - x = U⁻¹.1 ((U⁻¹.1 ^ k) x - x - (U.1 x - x)) by
        rw [sub_sub_sub_cancel_right, map_sub, pow_succ']; exact congr(_ - $U.inv_mul x).symm, ContinuousLinearMap.le_opNorm, norm_sub_le, h, one, inv]
      rw [pow_succ]; nlinarith [one_le_pow₀ (a := (4 : ℝ)) (n := k) (by simp)]
  have : 0 ≤ 2 * B * B := by nlinarith [sq_nonneg B]
  grw [norm_sub_le_norm_sub_add_norm_sub _ ((U⁻¹.1 ^ (a + a)) x), pow, ← sub_apply, ContinuousLinearMap.le_opNorm, pow_add, show ‖G - U⁻¹.1 ^ a * U⁻¹.1 ^ a‖ ≤ _ from le, sum]
  linarith

include pos near smooth energy few

theorem exists_nearly (p : 0 < ε) : ∃ (η : ℝ) (n : ℕ), ∀ J, ∃ y, ‖y - x‖ ≤ ε ∧ ∀ Φ : Fin (n + 1) → E →L[ℂ] H, (∀ i j z, Φ i (K j z) = T j (Φ i z)) →
    ∃ c : _ → ℂ, c ≠ 0 ∧ ‖∑ i, c i • Φ i y‖ ≤ (η * 2 ^ J)⁻¹ * ‖∑ i, c i • Φ i x‖ := by
  obtain ⟨a, n, tail⟩ := exists_tail C
  obtain ⟨η, q, solve⟩ := exists_solution pos near smooth n p
  obtain ⟨i, tail⟩ := tail η q η q
  refine ⟨η * 2 ^ i, C ^ (i + 1), fun J => ?_⟩
  rw [mul_assoc, ← pow_add]
  have le := i.le_add_right J
  generalize i + J = J at le ⊢
  have slow (j) (l : j ≤ J) : FewSmallRayleighVectors (laplacian T η J) (η * 2 ^ j) (C ^ (j + 1)) := fun {_ _ v} o h => few j o fun b => by
    have := single_le_sum (f := fun j => 2 * (η * 2 ^ j) * (⟪v b, T j (v b)⟫_ℂ).re)
      (fun j _ => mul_nonneg (by positivity) ((energy j).re_inner_nonneg_right _)) (mem_range_succ_iff.2 l)
    have h := h b
    simp only [inner_laplacian (o.1 b), Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul, Complex.one_re] at h
    nlinarith [show 0 < η * 2 ^ j by positivity]
  have one : 1 ≤ laplacian T η J := le_add_of_nonneg_right (sum_nonneg fun j _ =>
    ContinuousLinearMap.nonneg_iff_isPositive.2 ((energy j).smul_of_nonneg (Complex.zero_le_real.2 (by positivity))))
  have comm {Φ : E →L[ℂ] H} (h : ∀ j z, Φ (K j z) = T j (Φ z)) (P : ℝ[X]) (z) : Φ (aeval (laplacian K η J) P z) = aeval (laplacian T η J) P (Φ z) := by
    have k (z) : Φ (laplacian K η J z) = laplacian T η J (Φ z) := by simp [laplacian, h]
    induction P using Polynomial.induction_on generalizing z with
    | monomial n c h => simp only [pow_succ, ← mul_assoc, map_mul _ _ X, aeval_X, mul_apply_eq_comp, h, k]
    | _ => simp [*]
  generalize laplacian T η J = A at slow one comm
  have self : IsSelfAdjoint A := .of_nonneg (zero_le_one.trans one)
  replace one := (CFC.one_le_iff (R := ℝ) A).1 one
  obtain ⟨F, spec⟩ := FewSmallRayleighVectors.exists_finset self (slow J le_rfl)
  have big (s) (m : s ∈ F) := one_pos.trans_le (one s (spec.le m).1)
  let Z := {s ∈ F | η * 2 ^ i < s}.image fun s => (s ^ a)⁻¹
  have z : ∀ s ∈ Z, 0 < s := forall_mem_image.2 fun s m => by have := big s (mem_filter.1 m).1; positivity
  refine (solve J Z z ((sum_image_le_of_nonneg fun s m => (z s m).le).trans (tail J _ (fun s m => ⟨(mem_filter.1 m).2, (spec.le (mem_filter.1 m).1).2⟩)
    fun j l => FewSmallRayleighVectors.card_le self (slow j l) fun s m => ⟨(spec.le (mem_filter.1 (mem_filter.1 m).1).1).1, (mem_filter.1 m).2⟩))).imp
    fun y => .imp_right fun e Φ h => ?_
  let P : ℝ[X] := (∏ s ∈ Z, (1 - s • X) : ℝ[X]).comp (X ^ a)
  let Q : ℝ[X] := ((∏ s ∈ Z, (1 + s • X)) * X ^ 2 : ℝ[X]).comp (X ^ a)
  have bound (t) (m : t ∈ spectrum ℝ A) : 0 < Q.eval t ∧ |P.eval t| * t ≤ Q.eval t := by
    have := one t m
    have k (s) (m : s ∈ Z) : 0 < s * t ^ a := mul_pos (z s m) (by positivity)
    have p : 0 < ∏ s ∈ Z, (1 + s * t ^ a) := prod_pos fun s m => add_pos one_pos (k s m)
    simp only [P, Q, eval_comp, eval_mul, eval_prod, eval_pow, eval_X, eval_add, eval_sub, eval_one, eval_smul, smul_eq_mul, abs_prod, ← pow_mul]
    refine ⟨by positivity, ?_⟩
    gcongr with s m; exacts [by rw [abs_le]; constructor <;> linarith [k s m], le_self_pow₀ this (by omega)]
  have cont : ContinuousOn (fun t => (Q.eval t)⁻¹) (spectrum ℝ A) := Q.continuousOn.inv₀ fun t m => (bound t m).1.ne'
  replace e (i) : Φ i y = cfc (fun t => (Q.eval t)⁻¹ * P.eval t) A (Φ i x) := by
    have k : aeval A P (Φ i x) = aeval A Q (Φ i y) := by simp only [← comm (h i)]; simp only [P, Q, aeval_comp, aeval_X_pow, e]
    rw [cfc_mul _ _ A cont, cfc_polynomial P A, mul_apply_eq_comp, k, ← cfc_polynomial Q A, ← mul_apply_eq_comp, ← cfc_mul _ _ A cont,
      cfc_congr (g := 1) fun t m => inv_mul_cancel₀ (bound t m).1.ne', cfc_one ℝ A]; rfl
  simp only [e, ← map_smul (cfc _ A), ← map_sum]
  refine FewSmallRayleighVectors.exists_small self (slow i le) (cont.mul P.continuousOn) (θ := (η * 2 ^ J)⁻¹) (by positivity) (fun t m l => ?_) _
  obtain k | k := lt_or_ge t (η * 2 ^ J)
  · have m := spec.ge ⟨m, k⟩
    have : P.eval t = 0 := by
      simp only [P, eval_comp, eval_prod]; exact prod_eq_zero (mem_image_of_mem _ (mem_filter.2 ⟨m, l⟩)) (by simp [(big t m).ne'])
    simp [this, q.le]
  · obtain ⟨u, v⟩ := bound t m
    grw [Pi.mul_apply, abs_mul, abs_inv, abs_of_pos u, k, inv_mul_le_iff₀ u]; exact (le_mul_inv_iff₀ (one_pos.trans_le (one t m))).2 v

theorem exists_finite_rank (p : 0 < ε) : ∃ y n, ‖y - x‖ ≤ ε ∧
    ∀ Φ : Fin n → E →L[ℂ] H, (∀ i j z, Φ i (K j z) = T j (Φ i z)) → ¬ LinearIndependent ℂ (Φ · y) := by
  obtain ⟨η, n, h⟩ := exists_nearly pos near smooth energy few p
  choose y le h using h
  obtain ⟨L, mem, lim⟩ := (WeakDual.isCompact_closedBall (InnerProductSpace.toDual ℂ E x) ε).ultrafilter_le_nhds'
    ((hyperfilter ℕ).map fun J => (InnerProductSpace.toDual ℂ E (y J)).toWeakDual) (mem_map.2 (univ_mem' fun J => by simpa [dist_eq_norm (y J)] using le J))
  obtain ⟨z, rfl⟩ := (StrongDual.toWeakDual.surjective.comp (InnerProductSpace.toDual ℂ E).surjective) L
  refine ⟨z, n + 1, by simpa [dist_eq_norm z] using mem, fun Φ comm ind => ?_⟩
  choose c one small using fun J => show ∃ c : _ → ℂ, ‖c‖ = 1 ∧ ‖∑ i, c i • Φ i (y J)‖ ≤ (η * 2 ^ J)⁻¹ * ‖∑ i, c i • Φ i x‖ by
    obtain ⟨c, n, l⟩ := h J Φ comm
    exact ⟨_, norm_smul_inv_norm (𝕜 := ℂ) n, by simp only [Pi.smul_apply, smul_assoc, ← smul_sum, norm_smul]; grw [l, mul_left_comm]⟩
  obtain ⟨d, o, (t : Tendsto c _ _)⟩ := (isCompact_sphere (0 : Fin (n + 1) → ℂ) 1).ultrafilter_le_nhds' ((hyperfilter ℕ).map c) (mem_map.2 (univ_mem' (by simpa)))
  have zero := squeeze_zero_norm small (by
    simpa [mul_comm] using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) two_inv_lt_one).const_mul η⁻¹).mono_left Nat.hyperfilter_le_atTop).mul
      (tendsto_finsetSum univ fun i _ => (t.apply_nhds i).smul_const (Φ i x)).norm)
  refine absurd (mem_sphere_zero_iff_norm.1 o) (ne_of_eq_of_ne (norm_eq_zero.2 (funext (Fintype.linearIndependent_iff.1 ind d (ext_inner_right ℂ fun w =>
    tendsto_nhds_unique ?_ (zero.inner (tendsto_const_nhds (x := w))))))) zero_ne_one)
  simp only [sum_inner, inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right]
  exact tendsto_finsetSum _ fun i _ => (t.apply_nhds i).star.mul (((WeakDual.eval_continuous ((Φ i).adjoint w)).tendsto _).comp lim)

end SteinbergForms.Minors
