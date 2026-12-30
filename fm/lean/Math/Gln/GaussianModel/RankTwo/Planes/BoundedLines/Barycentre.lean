import Gln.GaussianModel.RankTwo.Planes.Shadows.VectorSpaceShadow

noncomputable section
namespace RankTwoForms.Planes.Bounded
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Nullstellensatz GaussianFoundations.Galois Lin.Sub Finset MeasureTheory Planes.Shadow
open scoped BigOperators
variable {L : Lin} [World L] {B : Type} {F : Finset B} {Δ : B → ℝ} {S U : Set Site}

variable (F Δ) in
structure HasTotalErrorLe (e : B → ℝ) (C : ℝ) : Prop where
  nonneg (j) : 0 ≤ e j
  sum_le : ∑ j ∈ F, Δ j * e j ≤ C

namespace HasTotalErrorLe
variable {e e' : B → ℝ} {C C' : ℝ}

theorem mono (h : HasTotalErrorLe F Δ e C) (l : C ≤ C') : HasTotalErrorLe F Δ e C' := ⟨h.1, h.2.trans l⟩

theorem add (h : HasTotalErrorLe F Δ e C) (k : HasTotalErrorLe F Δ e' C') : HasTotalErrorLe F Δ (fun j => e j + e' j) (C + C') :=
  ⟨fun j => add_nonneg (h.1 j) (k.1 j), by simpa only [mul_add, sum_add_distrib] using add_le_add h.2 k.2⟩

theorem expect {Z : Type*} [Fintype Z] {e : Z → B → ℝ} {C : Z → ℝ} (h : ∀ z, HasTotalErrorLe F Δ (e z) (C z)) : HasTotalErrorLe F Δ (fun j => 𝔼 z, e z j) (𝔼 z, C z) :=
  ⟨fun j => expect_nonneg fun z _ => (h z).1 j, by simpa only [mul_expect, ← expect_sum_comm] using expect_le_expect fun z _ => (h z).2⟩

theorem exists_le (h : HasTotalErrorLe F Δ e C) (p : ∀ j ∈ F, 0 ≤ Δ j) {a : ℝ} (l : C < (∑ j ∈ F, Δ j) * a) : ∃ j ∈ F, Δ j ≠ 0 ∧ e j ≤ a := by
  obtain ⟨j, m, l⟩ := exists_lt_of_sum_lt (h.2.trans_lt (sum_mul F Δ a ▸ l))
  exact ⟨j, m, fun z => by simp [z] at l, (lt_of_mul_lt_mul_left l (p j m)).le⟩

end HasTotalErrorLe

theorem exists_reference {Λ : B → Lin} [∀ j, Ranked (Λ j)] {φ : ∀ j, Spec L (Λ j)} (h : Liouville F Δ φ) (s : S.Countable) (c : U.Countable)
    (d : Disjoint S U) {Z : Type} [Fintype Z] [Nonempty Z] (C : Z → L.Sub Unit) (o : ∀ z, On (S ∪ U) (C z)) (b : ∀ z, Bdl (C z)) :
    ∃ (X : L.Sub Unit) (e : B → ℝ), (On Uᶜ X ∧ Bdl X) ∧ HasTotalErrorLe F Δ e (𝔼 z, ht (C z)) ∧
      (∀ j E, On S E → ∀ κ ≥ 0, 2 * κ * (𝔼 z, rk (φ j (C z) ⊓ φ j E) - e j) ≤ 𝔼 z, rk (C z ⊓ X) + κ ^ 2 * rk E) ∧
      ∀ j E, On S E → ∀ C', On (S ∪ U) C' → rk (C' ⊓ X) ≤ rk (φ j C' ⊓ φ j E) + 𝔼 z, exc (φ j (C z)) (φ j E) + e j := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨u, R, w : u.IsUniform, n, c', d', o'⟩ := Maass.exists_neutral_label (L := L) (volume.restrict (Set.Ioc (0 : ℝ) 1)) (s.union c)
  have p : (0 : ℝ) < Fintype.card Z := by positivity
  have bd : Bdl (Lin.Sub.pi C) := by in_class
  have sc {K : Lin} [Ranked K] (C : Z → K.Sub Unit) (E) : score (Fintype.card Z) (.pi C) E = 𝔼 z, rk (C z ⊓ E) := by
    rw [score, Fintype.expect_eq_sum_div_card, ← rk_pi]; congr 2; ext; simp [forall_and, Unique.forall_iff]
  obtain ⟨e, e0, sum, slack⟩ := exists_slack h p s bd
  have sh := isShadow_shade p S (Lin.Sub.pi C)
  have bx := (ht_stack_shade w n o' s c' (d'.mono_left Set.subset_union_left) p bd).1
  generalize shade S _ (Lin.Sub.pi C) = y at sh slack bx
  have sy := lawSupportedIn_of_le_rk sh (isLat_class _) (supermodular_penalizedRank p _) fun X _ => by
    rw [sc]; exact expect_le univ_nonempty fun _ _ => rk_mono inf_le_right
  have off {X : L.Sub Unit} (x : On (S ∪ U) X) : u.Off X := o'.off (On.mono x d'.subset_compl_right)
  have i := Label.hasIntegral_flag (u := u) (y := y) fun t => off (On.inl (sh.mem t))
  have meet {X} (x : On (S ∪ U) X) : rk (X ⊓ u.integral y) = y.meanOn X := by rw [inf_comm, w.rk_inf_eq_meanOn i sy (off x)]
  have slack j {E} (x : On S E) := slack j _ (gen_of_on x)
  simp only [Lax.map_pi, sc] at slack
  refine ⟨u.integral y, e, ⟨i.mem (On.closed _) (o'.subset (d'.mono_left Set.subset_union_right).subset_compl_left)
    fun t => On.mono (sh.mem t) d.subset_compl_right, bx⟩, ⟨e0, by rwa [ht_pi b, ← Fintype.expect_eq_sum_div_card] at sum⟩,
    fun j E x κ k => ?_, fun j E x C' x' => ?_⟩
  · have own : 𝔼 z, y.meanOn (C z) = ‖y‖ ^ 2 := by
      rw [← pair_self]
      refine sh.integral_eq (((Integrates.sum univ fun z => integrates_pair (ind (C z)) y).mul (Fintype.card Z)⁻¹).congr (fun t => ?_) ?_) sh.eq
      · split <;> simp [sc, Fintype.expect_eq_sum_div_card] <;> ring
      · simp only [pair_comm _ y, pair_ind, Fintype.expect_eq_sum_div_card]; ring
    have cs := (le_abs_self _).trans (abs_pair_le (hat (φ j) y) (ind (φ j E)))
    rw [pair_ind, (Map.isSpec_ofSpec _).norm, norm_ind, Spec.rk_eq] at cs
    simp only [meet (o _), own]
    rw [← Real.sq_sqrt (rk_nonneg E)]
    nlinarith [slack j x, sq_nonneg (‖y‖ - κ * √(rk E))]
  · have m := supermodular_meanOn (sy.map (.ofSpec (φ j)))
    have a := (Map.isSpec_ofSpec (φ j)).pair_le y (ind C')
    have lo := m.le (bot_le (a := φ j C' ⊓ φ j E))
    have hi := m.ge (le_top (a := φ j C' ⊔ φ j E))
    simp only [map_ind, pair_ind, Map.ofSpec_apply, meanOn_top, meanOn_bot, rk_bot, (Map.isSpec_ofSpec _).mean, sh.mean, sc, inf_top_eq] at a lo hi
    simp only [meet x', excess_eq_rank_sub_rank_inf₂, expect_sub_distrib, Spec.rk_eq]
    linarith [m.add_le (φ j C') (φ j E), slack j x]

end RankTwoForms.Planes.Bounded
