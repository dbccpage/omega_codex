import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Existence

namespace Maass.Cycles
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties
open scoped Nat
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  [DecidableEq ι] {X V : ∀ n, Sys (Ω n)} {a b : ι → ℝ} {i : ι} {t : ℝ}

theorem yomdin_dim (x : 𝓕.Even X b) (v : 𝓕.Box V a) (i) : b i * ∏ j ∈ {i}ᶜ, a j ≤ 𝓕.dimOver .univ (V * X) := by
  have o := (v.even.mul x).bounded
  obtain ⟨Λ, e, h, l⟩ := ((o.hullOver_eq .univ).and ((o.late .univ).and (eventually_ge_atTop 0))).exists
  refine ge_of_tendsto (e ▸ tendsto_hullOver _ o.over l) ?_
  filter_upwards [h, eventually_absorbed_sys_mul _ v.even.over] with T h u
  have p := T.isPad_mul v u
  refine le_of_forall_sub_le fun ε e => ?_
  obtain ⟨Λ', l', y⟩ := yomdin_one (i := i) p.box.even.rational x p.unit_pos (Finset.prod_pos fun j _ => p.pos j) p.full (p.pos i) (by rw [p.box.even.deg_eq]) e
  rw [Fintype.prod_eq_mul_prod_compl i, mul_assoc, mul_div_cancel_left₀ _ (p.pos i).ne', mul_assoc] at y
  grw [← h _ (le_max_left Λ Λ'), Pad.unit_univ, ← hullIn_mono (T.over.mul o.over) T.κ_pos l'.le (le_max_right Λ Λ'), ← y, mul_comm]
  gcongr with j
  exacts [x.deg_eq ▸ deg_nonneg .., fun _ _ => v.even.deg_eq ▸ deg_nonneg .., le_add_of_nonneg_left (T.width_pos j).le]

variable [Nonempty ι]

theorem vol_cls_le (x : 𝓕.Rational X) : 𝓕.vol (𝓕.cls X) ≤ ∏ i, 𝓕.deg X i := by
  obtain ⟨k, d, e⟩ := ((dim_slow x).and x.slow).exists
  rw [← volume_eq_vol (.cls X), ← d]
  exact (Incl.refl e.over).dimOver_le e.over e

theorem le_vol_cls (x : 𝓕.Rational X) (p : 0 ≤ t) (i) : 𝓕.deg X i * ∏ _ ∈ {i}ᶜ, t ≤ 𝓕.vol (𝓕.cls X + t • ∑ j ∈ {i}ᶜ, 𝓕.ruling j) := by
  have n : Nef (𝓕.cls X + t • ∑ j ∈ {i}ᶜ, 𝓕.ruling j) := .add (.cls X) (.smul p (.sum (by simp)))
  rw [← volume_eq_vol n]
  refine ge_of_tendsto (tendsto_volume n 𝓕.nef_rulings) (eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => ?_)
  obtain ⟨V, v⟩ := 𝓕.exists_box (a := fun j => (if j ∈ ({i}ᶜ : Finset ι) then t else 0) + ε) fun _ => by positivity
  obtain ⟨k, d, y, w⟩ := ((dim_slow (v.even.rational.mul x)).and (x.slow.and v.slow)).exists
  simp only [Pi.mul_apply, mul_pow] at d
  refine le_trans ?_ ((yomdin_dim y w i).trans (d.trans (congrArg _ ?_)).le)
  · exact mul_le_mul_of_nonneg_left (by gcongr with j m; simp [m, e.le]) (deg_nonneg ..)
  · simp only [cls_mul v.even.rational x, v.cls_eq, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Fintype.sum_ite_mem, rulings, Finset.smul_sum]
    abel

theorem inter_cls_sq (x : 𝓕.Rational X) (z : ∀ j ≠ i, 𝓕.deg X j = 0) (c) : 𝓕.inter ((𝓕.cls X : 𝓕.Chow) ^ 2 * c) = 0 := by
  induction c using pow_induction with
  | add _ _ a b => simp [mul_add, a, b]
  | smul _ _ a => simp [a]
  | pow η w m =>
    obtain h | h := ne_or_eq (m + 2) (Fintype.card ι)
    · simpa [sq, mul_assoc] using inter_other (𝓕.cls X ::ₘ 𝓕.cls X ::ₘ .replicate m η) (by simpa)
    refine le_antisymm (not_lt.1 fun p => ?_) (((Moving.of (.cls X)).pow 2).mul ((Moving.of w).pow m)).inter_nonneg
    obtain ⟨Y, y, rfl⟩ := w.exists_cls
    obtain ⟨q, e, p⟩ : ∃ q, 𝓕.inter ((𝓕.cls X : 𝓕.Chow) ^ 2 * 𝓕.cls Y ^ m) / (2 * m !) = q ∧ 0 < q := ⟨_, rfl, by positivity⟩
    obtain ⟨a, b, l⟩ : ∃ a b, ∀ n : ℕ, n ^ 2 * q ≤ n * a + b := by
      refine ⟨𝓕.deg X i * ∏ j ∈ {i}ᶜ, 𝓕.deg Y j, 𝓕.deg Y i * ∏ j ∈ {i}ᶜ, 𝓕.deg Y j, fun n => le_trans ?_ ((vol_cls_le ((x.pow n).mul y)).trans_eq ?_)⟩
      · rw [cls_mul (x.pow n) y, Varieties.vol_add, ← h]
        refine le_trans ?_ (Finset.single_le_sum (a := 2) (fun _ _ => div_nonneg
          (((Moving.of (.cls _)).pow _).mul ((Moving.of (.cls _)).pow _)).inter_nonneg (by positivity)) (by simp))
        simp [cls_pow x, smul_pow, ← e, mul_div_assoc]
      · simp only [deg_mul (x.pow n) y, deg_pow x]
        rw [Fintype.prod_eq_mul_prod_compl i, Finset.prod_congr rfl (g := 𝓕.deg Y) (by simp +contextual [z]), add_mul, mul_assoc]
    obtain ⟨n, o⟩ := exists_lt_nsmul p (a + |b|)
    have := l (n + 1)
    rw [nsmul_eq_mul] at o
    push_cast at this
    nlinarith [le_abs_self b, abs_nonneg b, n.cast_nonneg (α := ℝ)]

omit [Nonempty ι] in
theorem exists_ruling (𝓕 : Varieties Ω ι) (i) : ∃ V, 𝓕.Rational V ∧ 𝓕.deg V = Pi.single i 1 ∧ 𝓕.cls V = 𝓕.ruling i :=
  (𝓕.exists_box (Pi.single_nonneg.2 zero_le_one : (0 : ι → ℝ) ≤ Pi.single i 1)).imp fun _ v => ⟨v.even.rational, v.even.deg_eq, by simp [v.cls_eq, Pi.single_apply]⟩

theorem ruling_sq (𝓕 : Varieties Ω ι) (i) : numerical 𝓕.inter (𝓕.ruling i) ^ 2 = 0 := by
  obtain ⟨V, v, d, e⟩ := exists_ruling 𝓕 i
  rw [← map_pow, ← e]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (inter_cls_sq (i := i) v (by simp +contextual [d]))

theorem degree_eq_deg (x : 𝓕.Rational X) (i) : 𝓕.degree i (𝓕.cls X) = 𝓕.deg X i := by
  set W := ∑ j ∈ {i}ᶜ, 𝓕.ruling j
  have d : Fintype.card ι = ({i}ᶜ : Finset ι).card + 1 := (Finset.card_compl_add_card {i}).symm
  have ⟨a, b⟩ := sum_pow_card {i}ᶜ (ruling_sq 𝓕)
  replace a : numerical 𝓕.inter (W ^ ({i}ᶜ : Finset ι).card) = numerical _ (({i}ᶜ : Finset ι).card ! • ∏ j ∈ {i}ᶜ, (𝓕.ruling j : 𝓕.Chow)) := by simpa [W] using a
  replace b : numerical 𝓕.inter (W ^ Fintype.card ι) = numerical _ 0 := by simpa [W, d] using b
  rw [numerical_eq] at a b
  have u : Tendsto (fun t : ℝ => 𝓕.vol (𝓕.cls X + t⁻¹ • W) * ∏ _ ∈ {i}ᶜ, t) (𝓝[>] 0) (𝓝 (𝓕.degree i (𝓕.cls X))) := by
    have u := (hasDerivAt_line 𝓕.inter W (𝓕.cls X) 1 (Fintype.card ι) 0).tendsto_slope_zero_right.div_const ((Fintype.card ι)! : ℝ)
    simp only [zero_smul, add_zero, b] at u
    refine (u.congr' (eventually_nhdsWithin_of_forall fun t (p : 0 < t) => ?_)).trans_eq (congrArg _ ?_)
    · rw [show (W + (0 + t) • 𝓕.cls X : 𝓕.Chow) = t • (𝓕.cls X + t⁻¹ • W) by simp [p.ne', add_comm], smul_pow]
      simp [Varieties.vol, d]; field_simp; ring
    · rw [d, Nat.add_sub_cancel, a, smul_mul_assoc, map_nsmul, degree_apply, mul_one, mul_comm (𝓕.cls X : 𝓕.Chow), Nat.factorial_succ]
      simp; field_simp
  refine le_antisymm (le_of_tendsto_of_tendsto (g := fun t => 𝓕.deg X i * ∏ j ∈ {i}ᶜ, (𝓕.deg X j * t + 1)) u
    ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds) ?_) (ge_of_tendsto u ?_) <;>
    filter_upwards [self_mem_nhdsWithin] with t (p : 0 < t)
  · obtain ⟨V, v⟩ := 𝓕.exists_box (a := fun j => if j ∈ ({i}ᶜ : Finset ι) then t⁻¹ else 0) fun _ => by positivity
    have l := vol_cls_le (x.mul v.even.rational)
    simp only [cls_mul x v.even.rational, v.cls_eq, ite_smul, zero_smul, Fintype.sum_ite_mem, ← Finset.smul_sum, deg_mul x v.even.rational, v.even.deg_eq] at l
    grw [l, Fintype.prod_eq_mul_prod_compl i, mul_assoc, ← Finset.prod_mul_distrib]
    exact (congrArg₂ _ (by simp) (Finset.prod_congr rfl fun j m => by simp [m, add_mul, p.ne'])).le
  · grw [← le_vol_cls x (inv_pos.2 p).le]; simp [p.ne']

end
end Maass.Cycles

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Cycles

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  [Nonempty ι] {X : ∀ n, Sys (Ω n)} {ξ : 𝓕.Cl}

theorem inter_ruling_sq (i) (c : 𝓕.Chow) : 𝓕.inter ((𝓕.ruling i : 𝓕.Chow) ^ 2 * c) = 0 := by
  classical
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow ..).trans (ruling_sq 𝓕 i)) c

theorem degree_cls (x : 𝓕.Rational X) (i) : 𝓕.degree i (𝓕.cls X) = 𝓕.deg X i := by classical exact degree_eq_deg x i

theorem degree_ruling [DecidableEq ι] (i j) : 𝓕.degree i (𝓕.ruling j) = if i = j then 1 else 0 := by
  obtain ⟨V, v, d, e⟩ := exists_ruling 𝓕 j
  rw [← e, degree_cls v, d, Pi.single_apply]

theorem inter_prod_ruling (𝓕 : Varieties Ω ι) : 𝓕.inter (∏ i, (𝓕.ruling i : 𝓕.Chow)) = 1 := by
  classical
  simp [Fintype.prod_eq_mul_prod_compl (Classical.arbitrary ι), ← degree_apply, degree_ruling]

theorem Nef.vol_le (h : Nef ξ) : 𝓕.vol ξ ≤ ∏ i, 𝓕.degree i ξ := by
  classical
  obtain ⟨X, x, rfl⟩ := h.exists_cls
  simpa only [degree_cls x] using vol_cls_le x

end Maass.Varieties
