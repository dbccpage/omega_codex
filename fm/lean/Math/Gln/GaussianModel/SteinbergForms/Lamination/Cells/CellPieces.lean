import Gln.GaussianModel.SteinbergForms.Lamination.Cells.CellKernels

noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function Set
open SteinbergRankThree (AdicField)
open scoped NNReal Pointwise
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ψ φ : Gd → Finset Width} {α : Type*} {W : Set LeafGroup} {A : Set Gd}
open SteinbergForms.Lam.Lists

structure Pieces (W : Set LeafGroup) (A : Set Gd) where
  n : ℕ
  δ : Fin n → D'ˣ
  Z : Fin n → Set LeafGroup
  measurable (k) : MeasurableSet (Z k)
  subset (k) : Z k ⊆ W
  disjoint : Pairwise (Disjoint on fun k => onLeaf (toTranslationGroup (δ k)) '' Z k)
  cover : ⋃ k, onLeaf (toTranslationGroup (δ k)) '' Z k = A

def Pieces.Has (p : Pieces W A) (f : Gd → α) (t : Fin p.n → α) : Prop := ∀ k, ∀ g ∈ p.Z k, f (onLeaf (toTranslationGroup (p.δ k)) g) = t k


theorem exists_onLeaf (o : IsOpen W) (n : W.Nonempty) (u : Gd) : ∃ δ, u ∈ onLeaf (toTranslationGroup δ) '' W := by
  obtain ⟨δ, g, e⟩ := exists_mul_groupInclusion_eq u⁻¹
  obtain ⟨γ, m⟩ := denseRange_toGc.exists_mem_open (o.preimage (continuous_mul_const g)) (n.preimage (mul_right_surjective g))
  exact ⟨γ * δ⁻¹, _, m, by rw [← inv_inj, ← e]; simp [onLeaf, mul_assoc]⟩

theorem exists_pieces {f : Gd → α} (h : IsStep f) (o : IsOpen W) (n : W.Nonempty) (m : MeasurableSet A) (c : IsCompact (closure A)) :
    ∃ (p : Pieces W A) (a : Fin p.n → Gd), p.Has f fun k => f (a k) := by
  have O (δ) := (isOpenEmbedding_onLeaf (toTranslationGroup δ)).isOpenMap _ o
  obtain ⟨F, s⟩ := c.elim_finite_subcover _ O fun u _ => mem_iUnion.2 (exists_onLeaf o n u)
  obtain ⟨n, Y, a, M, d, rfl, i, k⟩ := (h.prodMk (.pi fun δ : F => isStep_mem (O δ).measurableSet)).exists_partition c subset_closure m
  choose δ b e using fun k => mem_iUnion₂.1 (s (subset_closure (mem_iUnion_of_mem k (i k))))
  have e (j) : onLeaf (toTranslationGroup (δ j)) '' (W ∩ onLeaf (toTranslationGroup (δ j)) ⁻¹' Y j) = Y j := by
    rw [image_inter_preimage]; exact inter_eq_right.2 fun u m => (congrArg (·.2 ⟨_, b j⟩) (k j u m)).mpr (e j)
  exact ⟨⟨n, δ, fun j => W ∩ onLeaf (toTranslationGroup (δ j)) ⁻¹' Y j, fun j => o.measurableSet.inter (measurable_onLeaf _ (M j)), fun _ => inter_subset_left,
    by simpa only [e], by simp only [e]⟩, a, fun j g m => congrArg Prod.fst (k j _ m.2)⟩


def belowCorners (ψ : Gd → Finset Width) : Set (Gd × Width) := {p | ∃ t ∈ ψ p.1, p.2 ≤ t}

theorem isStep_of_isStair (h : IsStepFunctionCorners (G := 𝔾) ψ) : IsStep ψ := .of_finite (fun _ _ => h.finite.subset (image_subset_range ..)) h.fibre

theorem dim_range_jetsOn_ne_top (L : Cuts K Hs₂ LeafGroup) {Z} (h : MeasurableSet Z) (z T) : dim (LinearMap.range (jetsOn L Z z T)) ≠ ⊤ := by
  rw [jetsOn, dim_range _ h (Cells.isProjection_stair T z)]; exact ENNReal.ofReal_ne_top

theorem dim_range_jetsOn (L : Cuts K Hs₂ LeafGroup) {Z} (h : MeasurableSet Z) (l : Z ⊆ L.window) (u z T) :
    realModuleDim₂ (LinearMap.range (jetsOn L Z z T)) = cellUnit L * (volume.real (onLeaf u '' Z) * mass 𝔾 T) := by
  rw [jetsOn, rdim_range_of_isProjection _ h (Cells.isProjection_stair T z), inter_eq_left.2 l, volume_onLeaf u, cellUnit]; ring

namespace Pieces.Has
variable {L : Label K Hs₂ Γ LeafGroup} {p : Pieces L.window A} {T : Fin p.n → Finset Width} (h : p.Has ψ T) (l : ∀ u, (ψ u).Nonempty → u ∈ A)
include h l

theorem mem_cellKer {j s} (b : s ∈ L.sections j) (z) :
    s ∈ cellKer L.toCuts (point z) (belowCorners ψ) ↔ ∀ k, jetsOn L.toCuts (p.Z k) (unitMat (p.δ k) • z) (T k) s = 0 := by
  simp only [jetsOn_eq_zero (p.measurable _)]
  refine ⟨fun a k t c => Lam.mem_cellKer.1 a _ _ (point_smul ..).symm _ _ (p.measurable k) fun g b => ⟨t, (h k g b).ge c, le_rfl⟩, fun a => ?_⟩
  apply cellKer_anti (φ := ⋃ k : Σ k, T k, (onLeaf (toTranslationGroup (p.δ k.1)) '' p.Z k.1) ×ˢ Iic k.2.1)
  · rintro ⟨u, _⟩ ⟨t, c, d⟩
    obtain ⟨k, g, e, rfl⟩ := mem_iUnion.1 (p.cover.ge (l u ⟨t, c⟩))
    exact mem_iUnion.2 ⟨⟨k, t, (h k g e).le c⟩, mem_image_of_mem _ e, d⟩
  · rw [cellKer_iUnion fun k => ((isOpenEmbedding_onLeaf _).measurableEmbedding.measurableSet_image.2 (p.measurable _)).prod measurableSet_Iic, Submodule.mem_iInf]
    exact fun k => (mem_cellKer_prod b (point_smul ..).symm (p.measurable _) (p.subset _)).2 (a _ _ k.2.2)

theorem staircaseArea_eq (z : Hs₂) :
    cellUnit L.toCuts * staircaseArea (G := 𝔾) ψ = ∑ k, realModuleDim₂ (LinearMap.range (jetsOn L.toCuts (p.Z k) (unitMat (p.δ k) • z) (T k))) := by
  have b (k) := (isOpenEmbedding_onLeaf (toTranslationGroup (p.δ k))).measurableEmbedding.measurableSet_image.2 (p.measurable k)
  have e (k) : EqOn (fun _ => mass 𝔾 (T k)) (fun u => mass 𝔾 (ψ u)) (onLeaf (toTranslationGroup (p.δ k)) '' p.Z k) := forall_mem_image.2 fun g a => by simp [h k g a]
  change _ * ∫ u : Gd, mass 𝔾 (ψ u) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ k, onLeaf (toTranslationGroup (p.δ k)) '' p.Z k)
    fun u n => by rw [Finset.not_nonempty_iff_eq_empty.1 fun a => n (p.cover.ge (l u a)), mass_empty], integral_iUnion_fintype b p.disjoint, Finset.mul_sum]
  · congr! 1 with k
    rw [← setIntegral_congr_fun (b k) (e k), dim_range_jetsOn _ (p.measurable k) (p.subset k) (toTranslationGroup (p.δ k)), setIntegral_const, smul_eq_mul]
  · refine fun k => .congr_fun (integrableOn_const ?_) (e k) (b k)
    exact measure_ne_top_of_subset (image_mono ((p.subset k).trans subset_closure)) (L.bounded.image (continuous_onLeaf _)).measure_ne_top
end Pieces.Has

theorem dim_cellKer_le (L : Label K Hs₂ Γ LeafGroup) (a : IsStepFunctionCorners (G := 𝔾) ψ) (b : IsStepFunctionCorners (G := 𝔾) φ) (l : ∀ u, ∀ t ∈ ψ u, ∃ t' ∈ φ u, t ≤ t') (j x) :
    realModuleDim₂ (L.sections j ⊓ cellKer L.toCuts x (belowCorners ψ)) ≤
      realModuleDim₂ (L.sections j ⊓ cellKer L.toCuts x (belowCorners φ)) + cellUnit L.toCuts * (staircaseArea (G := 𝔾) φ - staircaseArea (G := 𝔾) ψ) := by
  wlog e : ∃ z, point z = x generalizing ψ φ x
  · obtain ⟨u, z, rfl⟩ := exists_smul_point x
    have e (ψ : Gd → _) : staircaseArea (G := 𝔾) (fun v => ψ (v * u⁻¹)) = staircaseArea (G := 𝔾) ψ := integral_mul_right_eq_self (fun v => mass 𝔾 (ψ v)) _
    rw [cellKer_smul, cellKer_smul, ← e φ, ← e ψ]
    exact this (a.comp (.mulRight u⁻¹)) (b.comp (.mulRight u⁻¹)) (fun _ => l _) _ ⟨z, rfl⟩
  obtain ⟨z, rfl⟩ := e
  obtain ⟨p, c, h⟩ := exists_pieces ((isStep_of_isStair a).prodMk (isStep_of_isStair b)) L.isOpen_window L.nonempty
    ((isStep_of_isStair b).measurableSet {T | T.Nonempty}) (b.bounded.elim fun _ c => c.1.closure_of_subset c.2)
  have h₁ : p.Has ψ fun k => ψ (c k) := fun k g e => congrArg Prod.fst (h k g e)
  have h₂ : p.Has φ fun k => φ (c k) := fun k g e => congrArg Prod.snd (h k g e)
  have s (u) : (ψ u).Nonempty → (φ u).Nonempty := fun ⟨t, h⟩ => (l u t h).imp fun _ => And.left
  let J (ψ : Gd → Finset Width) (k) := jetsOn L.toCuts (p.Z k) (unitMat (p.δ k) • z) (ψ (c k))
  have f (k) : dim (J φ k).range ≠ ⊤ := dim_range_jetsOn_ne_top _ (p.measurable k) _ _
  have f' (k) : dim ((J φ k).range ⊓ (J ψ k).ker) ≠ ⊤ := dim_ne_top_of_le (f k) inf_le_left
  have d (A) : dim (L.sections j ⊓ A) ≠ ⊤ := dim_ne_top_of_le (L.dim_sections_ne_top _) inf_le_left
  rw [← realModuleDim_map_add_ker (d _) (.pi (J φ)), add_comm, mul_sub, h₁.staircaseArea_eq s z, h₂.staircaseArea_eq (fun _ => id) z, ← Finset.sum_sub_distrib]
  refine add_le_add (realModuleDim_mono₂ (d _) fun s e => ⟨e.1.1, (h₂.mem_cellKer (fun _ => id) e.1.1 z).2 (congrFun e.2)⟩) ?_
  refine (realModuleDim_mono₂ (B := .pi univ fun k => (J φ k).range ⊓ (J ψ k).ker) (by simp [dim_pi, f']) ?_).trans_eq ?_
  · rintro _ ⟨v, e, rfl⟩ k -; exact ⟨⟨v, rfl⟩, (jetsOn_jetsOn (p.measurable k) (p.measurable k) le_rfl (l _) v).trans ((h₁.mem_cellKer s e.1 z).1 e.2 k)⟩
  rw [realModuleDim₂, dim_pi, ENNReal.toReal_sum fun k _ => f' k]
  refine Finset.sum_congr rfl fun k _ => eq_sub_of_add_eq' (.trans ?_ (realModuleDim_map_add_ker (f k) (J ψ k)))
  rw [← LinearMap.range_comp, show J ψ k ∘ₗ J φ k = J ψ k from LinearMap.ext (jetsOn_jetsOn (p.measurable k) (p.measurable k) le_rfl (l _))]; rfl

end SteinbergForms.Lam
