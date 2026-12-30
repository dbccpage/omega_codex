import Gln.GaussianModel.RankTwo.Planes.Shadows.HeightAndReductions

noncomputable section
namespace RankTwoForms.Planes.Shadow
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Galois Lin.Sub Finset MeasureTheory
open scoped BigOperators
variable {L K : Lin} [World L] [Ranked K] {S R : Set Site} {φ : Spec L K}

section
variable (h : IsLiouvilleReduction φ) {u : Label L ℝ} (w : u.IsUniform) (n : u.In Neutral) (o : u.In (On R)) {x y : GaussianFoundations.Flag (L.Sub Unit)} (a : ∀ t, On Rᶜ (x t))
include h w n o a

theorem IsLiouvilleReduction.dist_stack_le (b : ∀ t, On Rᶜ (y t)) : dist (φ (u.integral x)) (φ (u.integral y)) ≤ dist (hat φ x) (hat φ y) := by
  refine (h.dist_integral_le n o (Label.hasIntegral_flag (o.off <| a ·)) (Label.hasIntegral_flag (o.off <| b ·)) a b).trans ?_
  have i := integrates_dist (hat φ x) (hat φ y)
  rw [w]; exact (setIntegral_le_integral i.integrable (.of_forall fun _ => dist_nonneg)).trans_eq i.eq

theorem IsLiouvilleReduction.meanOn_le_stack (s : x.LawSupportedIn (Set.Icc 0 1)) {E} (e : On Rᶜ E) : (hat φ x).meanOn (φ E) ≤ rk (φ (u.integral x) ⊓ φ E) := by
  have i := Label.hasIntegral_flag (o.off <| a ·)
  have d := h.dist_integral_le n o i (Label.hasIntegral_on o e) a fun _ => e
  have m : ∫ t, rk (φ (x t) ⊓ φ E) ∂u.law = (hat φ x).meanOn (φ E) := w.integral_eq_of_vanishes (fun t p => by simp [not_le.2 p])
    (fun t l => by simp [l, top_unique ((lawSupportedIn_Icc_iff.1 s).1 ▸ x.antitone l)]) fun t l => by simp [(lawSupportedIn_Icc_iff.1 s).2 t l]
  have r (X) : dist (φ X) (φ E) = rk X - 2 * rk (φ X ⊓ φ E) + rk E := by rw [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂]; simp only [Spec.rk_eq]; ring
  have j := integrable_rk (μ := u.law) i.measurable
  have k : Integrable (fun t => 2 * rk (φ (x t) ⊓ φ E)) u.law :=
    ((j.mono' ((Continuous.comp_stronglyMeasurable (g := fun X => rk (φ X ⊓ φ E)) (by fun_prop) i.measurable).aestronglyMeasurable)
      (.of_forall fun t => by rw [Real.norm_of_nonneg (rk_nonneg _), ← φ.rk_eq]; exact rk_mono inf_le_left))).const_mul 2
  simp only [r] at d
  rw [integral_add (by exact j.sub k) (integrable_const _), integral_sub j k, integral_const_mul, m, ← i.rk_eq] at d
  simp only [integral_const, probReal_univ, one_smul] at d; linarith

end

variable (L) in
theorem exists_half (T : Type) [Fintype T] [Nonempty T] (c : S.Countable) : ∃ (v : (T → L.Sub Unit) → L.Sub Unit) (R : Set Site), R.Countable ∧
    ∀ X, (∀ t, On S (X t)) → On R (v X) ∧ rk (v X) = 1 / 2 ∧ ((∀ t, Bdl (X t)) → Bdl (v X) ∧ ht (v X) ≤ 𝔼 t, ht (X t)) ∧ ∀ Y, (∀ t, On S (Y t)) →
      𝔼 t, dist (X t) (Y t) ≤ 2 * dist (v X) (v Y) ∧ ∀ V, PosDiv V → distAt V (v X) (v Y) ≤ 𝔼 t, dist (red V (X t)) (red V (Y t)) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨u, U, w, n, c', -, o⟩ := Maass.exists_neutral_label (L := L) (volume.restrict (Set.Ioc (0 : ℝ) 1)) c
  obtain ⟨Q, q, n', o'⟩ := Maass.exists_neutral_partition (L := L) (p := fun _ : T × Bool => (Fintype.card T * 2 : ℝ)⁻¹) (fun _ => by positivity)
    (by simp; field_simp) (c.union c')
  obtain ⟨R, r, oR⟩ := Q.exists_on
  let f (X : L.Sub Unit) := u (Set.Ioi (rk X))
  have rf (X) : rk (f X) = 1 - rk X := by
    simp [f, u.rk_eq, w, Set.inter_comm (Set.Ioi _), Set.Ioc_inter_Ioi, rk_le_one X]
  have df (X Y) : dist (f X) (f Y) = |rk X - rk Y| := by
    wlog l : rk Y ≤ rk X generalizing X Y
    · rw [dist_comm, abs_sub_comm, this _ _ (le_of_not_ge l)]
    rw [GaussianFoundations.dist_of_le (show f X ≤ f Y from u.mono measurableSet_Ioi (Set.Ioi_subset_Ioi l)), rf, rf, abs_of_nonneg (sub_nonneg.2 l)]; ring
  let g (X : T → L.Sub Unit) (p : T × Bool) := cond p.2 (X p.1) (f (X p.1))
  have on {X} (x : ∀ t, On S (X t)) : ∀ p, On (S ∪ U) (g X p) | (t, true) => On.inl (x t) | (_, false) => On.inr (o _)
  have off {X} (x p) := o'.off_compl (@on X x p)
  have s (h : T × Bool → ℝ) : ∑ p, rk (Q p) * h p = 𝔼 t, (h (t, true) + h (t, false)) / 2 := by
    simp only [q, ← mul_sum, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.expect_eq_sum_div_card, ← sum_div]; ring
  refine ⟨fun X => Q.mix (g X), S ∪ U ∪ R, (c.union c').union r, fun X x => ⟨(oR.subset Set.subset_union_right).mix (On.inl <| on x ·), ?_,
    fun b => ?_, fun Y y => ⟨?_, fun V p => ?_⟩⟩⟩
  · rw [Q.rk_mix (off x), s]; simp [g, rf]
  · have b' : ∀ p, Bdl (g X p) | (t, true) => b t | (_, false) => (n _).1
    refine ⟨n'.bdl_mixture b', ?_⟩
    rw [n'.ht_mix b' (off x), s]; exact expect_le_expect fun t _ => by simpa [g, f, (n _).2] using ht_nonneg (b t)
  · rw [Q.dist_mix (off x) (off y), s, mul_expect]; exact expect_le_expect fun t _ => by simp [g, mul_div_cancel₀]
  · rw [distAt_eq p]
    refine ((obeysLiouville_red p).dist_mix_le n' o' (by simpa only [compl_compl] using on x) (by simpa only [compl_compl] using on y)).trans ?_
    rw [s]; refine expect_le_expect fun t _ => ?_
    have a := abs_rk_sub_le (red V (X t)) (red V (Y t))
    simp only [Spec.rk_eq, ← df] at a; simp only [g, cond]; linarith [(red V).dist_le (f (X t)) (f (Y t))]

end RankTwoForms.Planes.Shadow
