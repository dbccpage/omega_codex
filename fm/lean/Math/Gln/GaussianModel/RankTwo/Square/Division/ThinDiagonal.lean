import Gln.GaussianModel.Foundations.CurveSquare.Regular

namespace RankTwoForms.Multiply
open GaussianFoundations GaussianFoundations.Rules Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Rules.Square L Z} {F G : Factor C} {B N X Y : L.Sub Unit} {α χ ψ φ a b : Z → ℝ} {c : ℝ}

theorem rk_Γ_bounds (o : G.Off X) (b : Bdl X) : G.width * rk X - ht X ≤ G.width * rk (G.Γ X) ∧ G.width * rk (G.Γ X) ≤ G.width * rk X := by
  rw [G.rk_Γ X]
  exact ⟨by simpa [neg_add_eq_sub] using le_h0 (isSubbundlePair_bot b) b bot_le le_rfl G.width, h0_bot_le b G.width_pos.le⟩

theorem width_mul_exc_sections_sup_le (o : G.Off X) (o' : G.Off Y) (b : Bdl X) (b' : Bdl Y) : G.width * exc (G.Γ (X ⊔ Y)) (G.Γ X ⊔ G.Γ Y) ≤ ht X + ht Y := by
  rw [excess_of_ge₂ (sup_le (G.Γ_mono le_sup_left) (G.Γ_mono le_sup_right)), eq_sub_of_add_eq (rk_sup_add_inf (G.Γ X) _), ← G.Γ_inf]
  linarith [(rk_Γ_bounds o b).1, (rk_Γ_bounds o' b').1, (rk_Γ_bounds (G := G) (X := X ⊔ Y) (by member) (by member)).2,
    (rk_Γ_bounds (G := G) (X := X ⊓ Y) (by member) (by member)).2, congrArg (G.width * ·) (rk_sup_add_inf X Y)]

theorem excess_box_le {S : Set Site} (r : C.Reg B) (k : Bdl B) (o : On S B) (n : C.Alg N) (on : On S N) (x : C.Alg X) (ox : On S X) (p : IsProfile φ)
    (q : IsProfile b) (d : Disjoint S G.sites)
    (h : ∀ ε > 0, ∀ w, ∃ W : Factor C, w ≤ W.width ∧ Disjoint S W.sites ∧ W.width * exc (W.Γ B ⊓ N) (X ⊔ W.K φ) ≤ c + ε) :
    G.width * exc (G.Γ B ⊓ N ⊓ G.K b) (X ⊔ G.K (b + φ)) ≤ c := by
  have val (W : Factor C) (d : Disjoint S W.sites) {b} (q : IsProfile b) : ∀ᶠ y in C.generic, exc (W.Γ B ⊓ N ⊓ W.K b) (X ⊔ W.K (b + φ)) =
      exc (W.Γ (B ⊓ C.val y N) ⊓ W.van (C.graph y b)) (C.val y X ⊔ W.van (C.graph y (b + φ))) ∧ W.van (C.graph y 0) = ⊤ := by
    filter_upwards [W.val_K, C.eventually_dom (C.const_alg (W.const_Γ B)), C.val_const (W.const_Γ B), C.eventually_dom n, C.eventually_dom x,
      C.on_val n on] with y f _ e _ _ o
    have := (f _ q).1; have := (f _ (q.add p)).1
    refine ⟨?_, by rw [← (f _ .zero).2, W.K_zero, PHom.map_top]⟩
    rw [← (C.val y).exc_apply_apply (by in_class) (by in_class), W.Γ_inf, W.Γ_const (C.const_val ‹C.dom y N›) (On.compl o d.symm)]
    simp (disch := in_class) only [PHom.map_inf, PHom.map_sup, e, (f _ q).2, (f _ (q.add p)).2]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  choose W wide dis le using fun n : ℕ => h ε hε (n + mass φ)
  obtain ⟨y, i, j, dn, dx, on, ox⟩ := ((val G d q).and <| (eventually_countable_forall.2 fun n => val (W n) (dis n) .zero).and <|
    (C.eventually_dom n).and <| (C.eventually_dom x).and <| (C.on_val n on).and (C.on_val x ox)).exists
  have cn := C.const_val dn
  have r' : C.Reg (B ⊓ C.val y N) := by member
  have k' : Bdl (B ⊓ C.val y N) := by member
  have o' : On S (B ⊓ C.val y N) := by member
  rw [i.1, C.graph_add y q p]
  refine (G.excess_le_length r' k' (On.compl o' d.symm) (C.const_val dx) (On.compl ox d.symm) _ _).trans (sub_nonpos.1 ?_)
  refine ge_of_tendsto' ((tendsto_h1 (isSubbundlePair_bot k')).comp tendsto_natCast_atTop_atTop) fun n => ?_
  have e := (j n).1
  simp only [(j n).2, Factor.K_zero, inf_top_eq, zero_add] at e
  have := (W n).length_le_excess r' k' (On.compl o' (dis n).symm) (C.const_val dx) (On.compl ox (dis n).symm) (C.graph y φ)
  rw [← e, C.degree_graph y p] at this
  exact le_trans (by linarith [le n]) (h1_anti (isSubbundlePair_bot k') (le_sub_iff_add_le.2 (wide n)))

variable [C.Wide] (fα : C.Fin α) (fχ : C.Fin χ) (fψ : C.Fin ψ)
  (lead : ∀ {F H : Factor C}, Disjoint F.sites H.sites → H.Γ (F.K ψ) ≤ F.K α ⊔ H.K (Z.adj χ))
include fα fχ fψ lead

theorem rk_triangle_le (d : Disjoint F.sites G.sites) (l : mass χ ≤ G.width) :
    G.width * rk (F.K ψ ⊔ G.K χ ⊔ G.Γ (F.K α)) ≤ G.width - mass χ * (1 - rk (F.K α)) + h1 ⊥ (F.K α) G.width := by
  have bψ := F.bundle_kernel_of_finite fψ; have bχ := G.bundle_kernel_of_finite fχ; have bα := F.bundle_kernel_of_finite fα
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨H, wide, dis⟩ := C.exists_factor (F.countable.union G.countable)
    (G.width * (ht (F.K ψ) + ht (G.K χ) + ht (F.K ψ ⊔ G.K χ) + ht (F.K ψ ⊔ G.K χ ⊔ G.Γ (F.K α))) / ε)
  obtain ⟨dF, dG⟩ := Set.disjoint_union_left.1 dis
  have bA := H.bundle_kernel_of_finite fχ.adj
  have le : H.Γ (F.K ψ) ⊔ H.Γ (G.K χ) ⊔ H.Γ (G.Γ (F.K α)) ≤ G.Γ (F.K α ⊔ H.K (Z.adj χ)) := by
    refine sup_le (sup_le ?_ ?_) ?_
    · rw [← G.Γ_eq (H.Γ _)]; exact G.Γ_mono (lead dF)
    · rw [Factor.symm dG fχ.1]; exact G.Γ_mono le_sup_right
    · rw [H.Γ_eq (G.Γ _)]; exact G.Γ_mono le_sup_left
  clear lead
  have up : G.width * rk (G.Γ (F.K α ⊔ H.K (Z.adj χ))) ≤ G.width - mass χ * (1 - rk (F.K α)) + h1 ⊥ (F.K α) G.width := by
    obtain ⟨s, -, -, h⟩ := layer (S := F.sites) (isSubbundlePair_top bα) (isSubbundlePair_bot bA)
    have h := h (comass (Z.adj χ)) (mass χ - G.width)
    rw [H.h0_K_comass fχ.1.adj, h0_top bα (by linarith)] at h
    have e := h0_sub_h1 ⊥ (F.K α) G.width
    simp at h s e
    rw [G.rk_Γ _]
    linarith [h0_subadd (isSubbundlePair_bot bα) s G.width]
  have low : H.width * rk (F.K ψ ⊔ G.K χ ⊔ G.Γ (F.K α)) ≤ H.width * rk (G.Γ (F.K α ⊔ H.K (Z.adj χ))) +
      (ht (F.K ψ) + ht (G.K χ) + ht (F.K ψ ⊔ G.K χ) + ht (F.K ψ ⊔ G.K χ ⊔ G.Γ (F.K α))) := by
    have e₁ := width_mul_exc_sections_sup_le (G := H) (by member) (by member) bψ bχ
    have e₂ := width_mul_exc_sections_sup_le (G := H) (X := F.K ψ ⊔ G.K χ) (Y := G.Γ (F.K α)) (by member) (by member) (by member) (by member)
    have e₃ := (rk_Γ_bounds (G := H) (X := F.K ψ ⊔ G.K χ ⊔ G.Γ (F.K α)) (by member) (by member)).1
    have e₄ := (rk_le_rk_add_excess (H.Γ (F.K ψ ⊔ G.K χ ⊔ G.Γ (F.K α))) _).trans (add_le_add (rk_mono le)
      ((excess_triangle₄ _ _ _).trans (add_le_add le_rfl (excess_sup_right_le (H.Γ (F.K ψ ⊔ G.K χ)) _ _))))
    rw [G.ht_Γ] at e₂
    linarith [mul_le_mul_of_nonneg_left e₄ H.width_pos.le]
  rw [div_le_iff₀ hε] at wide
  refine le_of_mul_le_mul_left ?_ H.width_pos
  linarith [mul_le_mul_of_nonneg_left low G.width_pos.le, mul_le_mul_of_nonneg_left up H.width_pos.le]

theorem excess_diagonal_le (d : Disjoint F.sites G.sites) (p : IsProfile a) (q : IsProfile b) :
    F.width * G.width * exc (G.Γ (F.K α) ⊓ G.K b ⊓ F.K a) (G.K (b + χ) ⊔ F.K (a + ψ)) ≤ mass χ * (mass ψ - mass α) := by
  have tri := @rk_triangle_le _ _ _ C
  replace tri {F G : Factor C} := @tri F G _ _ _ _ fα fχ fψ lead
  clear lead
  have half {F : Factor C} (d : Disjoint F.sites G.sites) :
      G.width * exc (G.Γ (F.K α) ⊓ ⊤ ⊓ G.K b) (F.K ψ ⊔ G.K (b + χ)) ≤ mass χ * (rk (F.K α) - rk (F.K ψ)) := by
    refine excess_box_le (F.reg_K _) (F.bundle_kernel_of_finite fα) (F.on_K _) (Class.top _) (Class.top _) (F.alg_K _) (F.on_K _) fχ.profile q d fun ε hε w => ?_
    obtain ⟨u, h⟩ := eventually_atTop.1 (((tendsto_h1 (isSubbundlePair_bot (F.bundle_kernel_of_finite fα))).eventually_le_const hε).and
      ((eventually_ge_atTop w).and (eventually_ge_atTop (mass χ))))
    obtain ⟨W, wide, dis⟩ := C.exists_factor F.countable u
    obtain ⟨h, l, m⟩ := h _ wide
    refine ⟨W, l, dis, ?_⟩
    have e := W.rk_K fχ.profile
    rw [max_eq_left (by linarith)] at e
    rw [inf_top_eq, exc, sup_comm, (On.indep (F.on_K ψ) (W.on_K χ) dis).rk_sup]
    linear_combination tri dis m + h - (1 - rk (F.K ψ)) * e
  rw [mul_right_comm, ← le_div_iff₀ G.width_pos, Factor.symm d fα.1]
  refine excess_box_le (G.reg_K _) (G.bundle_kernel_of_finite fα.adj) (G.on_K _) (G.alg_K _) (G.on_K _) (G.alg_K _) (G.on_K _) fψ.profile p d.symm fun ε hε w => ?_
  obtain ⟨W, wide, dis⟩ := C.exists_factor G.countable (w ⊔ (mass α ⊔ mass ψ))
  simp only [sup_le_iff] at wide
  refine ⟨W, wide.1, dis, le_add_of_le_of_nonneg ?_ hε.le⟩
  have e := W.rk_K fψ.profile; have e' := W.rk_K fα.profile
  rw [max_eq_left (by linarith)] at e e'
  have := mul_le_mul_of_nonneg_left (half dis.symm) W.width_pos.le
  rw [inf_top_eq, sup_comm, Factor.symm dis.symm fα.1] at this
  rw [le_div_iff₀ G.width_pos]
  linear_combination this + mass χ * (e' - e)

end RankTwoForms.Multiply
