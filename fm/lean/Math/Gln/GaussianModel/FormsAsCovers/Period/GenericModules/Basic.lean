import Gln.GaussianModel.FormsAsCovers.Period.GenericModules.ThinLayers

noncomputable section
namespace FormsAsCovers.Period.Pieces
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub MeasureTheory Filter Topology
open GaussianFoundations.Rules (Thin mass)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {Z : Flow} {A : Type} {B : Box Ω Z A} {P'' P' P N' N W : Ω.Sub Unit}
  {φ χ f : Z → ℝ} {E E' : Set Z} {s : Finset A} {σ : Z} {δ ε : ℝ}

theorem img_eq_inf {S : Set Site} (c : S.Countable) {u : Op Ω} (l : Lies S u) (o : On Sᶜ P) : img u P = P ⊓ u.range := by
  refine eq_of_le_of_rk_le (le_inf (keeps_of_lies o (by rwa [compl_compl])) img_le_range) ?_
  rw [(On.indep_compl (X := u.range) (Class.map _ (Op.lies_iff.1 l)) o).symm.rk_inf]
  obtain ⟨p, -, rfl, k⟩ := exists_idem_off c o
  simp [img_range, Apart.rank_mul ⟨S, l, k⟩, mul_comm]

theorem exc_img_eq_norm_mul {S : Set Site} (c : S.Countable) {u : Op Ω} (l : Lies S u) (o : On Sᶜ P) (o' : On Sᶜ P') : exc (img u P) P' = ‖u‖ * exc P P' := by
  have i {X : Ω.Sub Unit} (o : On Sᶜ X) := (On.indep_compl (X := u.range) (Class.map _ (Op.lies_iff.1 l)) o).symm.rk_inf
  rw [img_eq_inf c l o, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, i o, i (Class.inf _ o o'), Op.rk_range]; ring

theorem excess_image_le₃ {L : Lin} [Ranked L] (x : Op L) (Q Q') : exc (img x Q) (img x Q') ≤ exc Q Q' := by
  grw [img, img, excess_map_le₃, excess_inf_inf, excess_comap_le₄]; simp

theorem img_sub_le (x y : Op Ω) : img (x - y) P ≤ img x P ⊔ img y P := by
  rw [sub_eq_add_neg, ← neg_one_mul]; exact img_add_le.trans (sup_le_sup_left (img_mul.trans_le Keeps.one.neg) _)

namespace Box
variable (B) in
theorem bounded : BddAbove (Set.range B.ψ) := B.continuous.bddAbove_range_of_hasCompactSupport B.profile.3

variable (B) in
theorem spare_countable : B.spare.Countable := B.countable.mono Set.subset_union_right

theorem IsSub.bot : B.IsSub ⊥ := ⟨Class.bot _, fun _ => .bot⟩
theorem IsSub.top : B.IsSub ⊤ := ⟨Class.top _, fun _ => .top⟩
theorem IsSub.inf (h : B.IsSub P) (k : B.IsSub N) : B.IsSub (P ⊓ N) := ⟨Class.inf _ h.1 k.1, fun a => (h.2 a).inf (k.2 a)⟩
theorem IsSub.sup (h : B.IsSub P) (k : B.IsSub N) : B.IsSub (P ⊔ N) := ⟨Class.sup _ h.1 k.1, fun a => (h.2 a).sup (k.2 a)⟩

theorem IsSub.of_space (h : B.IsSpace W) : B.IsSub W :=
  ⟨On.mono h (by simp), fun a => keeps_of_lies h (by rw [compl_compl]; exact B.lies_slow a)⟩

theorem isSub_K (p : IsProfile φ) (l : φ ≤ B.ψ) : B.IsSub (B.K φ) := ⟨On.compl (B.on_K φ) B.disjoint.symm, B.keeps p l⟩

theorem IsSub.keeps_sub (h : B.IsSub P) (σ a) : Keeps (B.slow a - B.fast σ a) P :=
  (stabiliser P).sub_mem (h.2 a) (keeps_of_lies h.1 (by rw [compl_compl]; exact B.lies_fast σ a))

theorem K_anti (p : IsProfile φ) (q : IsProfile χ) (l : φ ≤ χ) : B.K χ ≤ B.K φ := by rw [← sup_eq_right.2 l, B.K_sup p q]; exact inf_le_left

@[simp] theorem K_whole : B.K B.ψ = ⊥ := by simpa [B.pos.ne'] using B.rk_K B.profile le_rfl

@[simp] theorem K_zero : B.K 0 = ⊤ := eq_of_le_of_rk_le le_top <| by
  have := B.rk_K Rules.IsOpenProfile.zero.profile B.profile.1
  exact le_of_mul_le_mul_left (by simp [this]) B.pos

theorem len_layer (h : Layer B.ψ δ σ φ χ) : B.len (B.K χ) (B.K φ) = mass (χ - φ) := by
  rw [len, mul_sub, B.rk_K h.left h.le', B.rk_K h.right h.le, Rules.mass_sub h.right h.left]; ring

theorem IsMod.len_nonneg (h : B.IsMod P' P) : 0 ≤ B.len P' P := mul_nonneg B.pos.le (sub_nonneg.2 (rk_mono h.le))

theorem len_le (h : Layer B.ψ δ σ φ χ) (l : P ≤ B.K φ) : B.len (B.K χ) P ≤ mass (χ - φ) := by
  have := B.pos
  rw [← len_layer h, len, len]; gcongr

variable (B) in
def cut (P' P : Ω.Sub Unit) (φ : Z → ℝ) : Ω.Sub Unit := P' ⊔ P ⊓ B.K φ

theorem IsMod.cut (h : B.IsMod P' P) (p : IsProfile φ) (q : IsProfile χ) (l : φ ≤ χ) (k : χ ≤ B.ψ) : B.IsMod (B.cut P' P χ) (B.cut P' P φ) :=
  ⟨h.1.sup (h.2.inf (isSub_K q k)), h.1.sup (h.2.inf (isSub_K p (l.trans k))), sup_le_sup_left (inf_le_inf_left _ (K_anti p q l)) _⟩

theorem IsMod.layer (h : B.IsMod P' P) (l : Layer B.ψ δ σ φ χ) : B.IsMod (B.cut P' P χ) (B.cut P' P φ) := h.cut l.left l.right l.left_le l.le

variable (B) in
def stray (s : Finset A) (σ : Z) (P' P : Ω.Sub Unit) : ℝ := ∑ a ∈ s, exc (img (B.slow a - B.fast σ a) P) P'

theorem stray_nonneg : 0 ≤ B.stray s σ P' P := Finset.sum_nonneg fun _ _ => exc_nonneg ..

theorem stray_mono (l : P ≤ N) : B.stray s σ P' P ≤ B.stray s σ P' N := by unfold stray; gcongr

theorem stray_add_le (l : P'' ≤ P') (h : B.IsMod P' P) : B.stray s σ P'' P' + B.stray s σ P' P ≤ B.stray s σ P'' P := by
  rw [stray, stray, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have := excess_mono₃ (le_refl (img (B.slow a - B.fast σ a) P)) (sup_le (h.1.keeps_sub σ a) l)
  simp only [exc, ← sup_assoc, sup_eq_left.2 (img_mono h.le)] at this ⊢; linarith

theorem IsMod.stray_cut (h : B.IsMod P' P) : B.stray s σ (B.cut P' P χ) (B.cut P' P φ) ≤ B.stray s σ (B.K χ) (B.K φ) := by
  refine Finset.sum_le_sum fun a _ => ?_
  have : img (B.slow a - B.fast σ a) (B.cut P' P φ) ≤ P' ⊔ P ⊓ img (B.slow a - B.fast σ a) (B.K φ) :=
    img_sup.trans_le (sup_le_sup (h.1.keeps_sub σ a) (le_inf ((img_mono inf_le_left).trans (h.2.keeps_sub σ a)) (img_mono inf_le_right)))
  grw [this, Box.cut, excess_sup_sup, excess_inf_inf]; simp

variable (B s) in
theorem stray_le (pos : 0 < ε) : ∃ δ > 0, ∀ ⦃σ φ χ⦄, Layer B.ψ δ σ φ χ → B.stray s σ (B.K χ) (B.K φ) ≤ ε * mass (χ - φ) := by
  induction s using Finset.cons_induction generalizing ε with
  | empty => exact ⟨1, one_pos, fun _ _ _ h => mul_nonneg pos.le (Rules.mass_nonneg h.thin.1)⟩
  | cons a s _ k =>
    obtain ⟨δ, p, k⟩ := k (half_pos pos)
    obtain ⟨δ', p', k'⟩ := B.values a _ (half_pos pos)
    refine ⟨_, lt_min p p', fun σ φ χ h => ?_⟩
    have := add_le_add (k' (h.mono (by simp))) (k (h.mono (by simp)))
    simp only [stray, Finset.sum_cons] at this ⊢; linarith

variable (B) in
def gap (s : Finset A) (σ z : Z) : ℝ := ∑ a ∈ s, ‖B.fast z a - B.fast σ a‖

theorem IsMod.gap_le (h : B.IsMod P' P) (s σ z) : B.gap s σ z * (rk P - rk P') ≤ B.stray s σ P' P + B.stray s z P' P := by
  rw [gap, stray, stray, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  grw [← excess_of_ge₂ h.le, ← exc_img_eq_norm_mul B.spare_countable ((lying _ _).sub_mem (B.lies_fast z a) (B.lies_fast σ a)) h.2.1 h.1.1,
    ← sub_sub_sub_cancel_left _ _ (B.slow a), img_sub_le, excess_sup_le₂]

variable (B) in
theorem exists_gap {T : Set (Z × Z)} (k : IsCompact T) (d : ∀ p ∈ T, p.1 ≠ p.2) : ∃ s, ∃ c > 0, ∀ p ∈ T, c ≤ B.gap s p.1 p.2 := by
  have c a : Continuous fun p : Z × Z => ‖B.fast p.2 a - B.fast p.1 a‖ := ((B.continuous_fast a).snd'.sub (B.continuous_fast a).fst').norm
  obtain ⟨s, h⟩ := k.elim_finite_subcover _ (fun a => isOpen_lt (continuous_const (y := 0)) (c a)) fun p m => by
    simpa [sub_eq_zero] using Function.ne_iff.1 (B.injective.ne (d p m).symm)
  exact ⟨s, k.exists_forall_le' (a := 0) (continuous_finsetSum s fun a _ => c a).continuousOn fun p m =>
    Finset.sum_pos' (fun _ _ => norm_nonneg _) (by simpa using h m)⟩

end Box
end FormsAsCovers.Period.Pieces
