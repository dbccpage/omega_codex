import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Kernel
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.StepFunctions

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Function Set Cuts
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ψ φ : Gt → ℝ} {α : Type*} {W : Set G} {A : Set Gt}

structure Pieces (W : Set G) (A : Set Gt) where
  n : ℕ
  δ : Fin n → Dˣ
  Z : Fin n → Set G
  measurable (k) : MeasurableSet (Z k)
  subset (k) : Z k ⊆ W
  disjoint : Pairwise (Disjoint on fun k => onLeaf (toGt (δ k)) '' Z k)
  cover : ⋃ k, onLeaf (toGt (δ k)) '' Z k = A

def Pieces.Has (p : Pieces W A) (f : Gt → α) (t : Fin p.n → α) : Prop := ∀ k, ∀ g ∈ p.Z k, f (onLeaf (toGt (p.δ k)) g) = t k

theorem IsSimple.isStep (h : IsSimple ψ) : IsStep ψ := .of_finite (fun _ _ => h.finite.subset (image_subset_range ..)) fun _ => h.measurable (.singleton _)

theorem exists_onLeaf (o : IsOpen W) (n : W.Nonempty) (u : Gt) : ∃ δ, u ∈ onLeaf (toGt δ) '' W := by
  obtain ⟨δ, g, e⟩ := exists_toGt_mul u⁻¹
  obtain ⟨γ, m⟩ := Γ.denseRange_toG.exists_mem_open (o.preimage (continuous_mul_const g)) (n.preimage (mul_right_surjective g))
  exact ⟨γ * δ⁻¹, _, m, by rw [← inv_inj, ← e]; simp [onLeaf, mul_assoc]⟩

theorem IsStep.exists_pieces {f : Gt → α} (h : IsStep f) (o : IsOpen W) (n : W.Nonempty) (m : MeasurableSet A) (c : IsCompact (closure A)) :
    ∃ (p : Pieces W A) (a : Fin p.n → Gt), p.Has f fun k => f (a k) := by
  have O (δ) := (isOpenEmbedding_onLeaf (toGt δ)).isOpenMap _ o
  obtain ⟨F, s⟩ := c.elim_finite_subcover _ O fun u _ => mem_iUnion.2 (exists_onLeaf o n u)
  obtain ⟨n, Y, a, M, d, rfl, i, k⟩ := (h.prodMk (.pi fun δ : F => isStep_mem (O δ).measurableSet)).exists_partition c subset_closure m
  choose δ b e using fun k => mem_iUnion₂.1 (s (subset_closure (mem_iUnion_of_mem k (i k))))
  have e (j) : onLeaf (toGt (δ j)) '' (W ∩ onLeaf (toGt (δ j)) ⁻¹' Y j) = Y j := by
    rw [image_inter_preimage]; exact inter_eq_right.2 fun u m => (congrArg (·.2 ⟨_, b j⟩) (k j u m)).mpr (e j)
  exact ⟨⟨n, δ, fun j => W ∩ onLeaf (toGt (δ j)) ⁻¹' Y j, fun j => o.measurableSet.inter (measurable_onLeaf _ (M j)), fun _ => inter_subset_left,
    by simpa only [e], by simp only [e]⟩, a, fun j g m => congrArg Prod.fst (k j _ m.2)⟩

namespace Pieces.Has

variable {L : Label K Hs Γ G} {p : Pieces L.window A} {t : Fin p.n → ℝ} (h : p.Has ψ t) (l : support ψ ⊆ A)
include h l

theorem mem_cellKer {j s} (m : s ∈ L.sections j) (z) : s ∈ L.cellKer (point z) ψ ↔ ∀ k, L.jetsOn (p.Z k) (unitMat (p.δ k) • z) (t k) s = 0 := by
  refine ⟨fun a k => Cuts.mem_cellKer.1 a _ _ (point_smul ..).symm _ _ (p.measurable k) fun g b => (h k g b).ge, fun a => ?_⟩
  refine mem_cellKer_of_cover .univ (fun k => ?_) (fun k _ => (L.mem_cellKer_indicator m (point_smul ..).symm (p.measurable k) (p.subset k)).2 (a k)) fun u b => ?_
  · exact measurable_const.indicator ((isOpenEmbedding_onLeaf _).measurableEmbedding.measurableSet_image.2 (p.measurable k))
  · obtain ⟨k, g, c, rfl⟩ := mem_iUnion.1 (p.cover.ge (l b.ne'))
    exact ⟨k, by simp, by rw [indicator_of_mem (mem_image_of_mem _ c), h k g c]⟩

theorem integral_sq : L.cellUnit * ∫ u, ψ u ^ 2 = ∑ k, L.unit * volume.real (p.Z k ∩ L.window) * (t k ^ 2 / 2) := by
  have m (k) := (isOpenEmbedding_onLeaf (toGt (p.δ k))).measurableEmbedding.measurableSet_image.2 (p.measurable k)
  have e (k) : EqOn (fun _ => t k ^ 2) (ψ · ^ 2) (onLeaf (toGt (p.δ k)) '' p.Z k) := forall_mem_image.2 fun g a => by simp [h k g a]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ k, onLeaf (toGt (p.δ k)) '' p.Z k)
    fun u n => by simpa using fun a => n (p.cover.ge (l a)), integral_iUnion_fintype m p.disjoint, Finset.mul_sum]
  · congr! 1 with k
    rw [← setIntegral_congr_fun (m k) (e k), inter_eq_left.2 (p.subset k), volume_onLeaf (toGt (p.δ k)), setIntegral_const, cellUnit, smul_eq_mul]
    ring
  · refine fun k => .congr_fun (integrableOn_const ?_) (e k) (m k)
    exact measure_ne_top_of_subset (image_mono ((p.subset k).trans subset_closure)) (L.bounded.image (continuous_onLeaf _)).measure_ne_top

end Pieces.Has

theorem Cuts.dim_range_jetsOn_ne_top (L : Cuts K Hs G) {Z t} (m : MeasurableSet Z) (p : 0 ≤ t) (z) : dim (LinearMap.range (L.jetsOn Z z t)) ≠ ⊤ := by
  rw [jetsOn, dim_range _ m (isProjection_hs p z)]; exact ENNReal.ofReal_ne_top

theorem Cuts.realModuleDim_range_jetsOn (L : Cuts K Hs G) {Z t} (m : MeasurableSet Z) (p : 0 ≤ t) (z) :
    realModuleDim₂ (LinearMap.range (L.jetsOn Z z t)) = L.unit * volume.real (Z ∩ L.window) * (t ^ 2 / 2) := rdim_range_of_isProjection _ m (isProjection_hs p z)

theorem Label.realModuleDim_cellKer_le (L : Label K Hs Γ G) (a : IsSimple ψ) (b : IsSimple φ) (l : ψ ≤ φ) (w x) :
    realModuleDim₂ (L.sections (canonical w) ⊓ L.cellKer x ψ) ≤
      realModuleDim₂ (L.sections (canonical w) ⊓ L.cellKer x φ) + L.cellUnit * ((∫ u, φ u ^ 2) - ∫ u, ψ u ^ 2) := by
  wlog e : ∃ z, point z = x generalizing ψ φ x
  · obtain ⟨u, z, rfl⟩ := exists_smul_point x
    simpa only [cellKer_smul, integral_mul_right_eq_self (φ · ^ 2), integral_mul_right_eq_self (ψ · ^ 2)] using
      this (a.mul_right u⁻¹) (b.mul_right u⁻¹) (fun _ => l _) _ ⟨z, rfl⟩
  obtain ⟨z, rfl⟩ := e
  obtain ⟨p, c, h⟩ := (a.isStep.prodMk b.isStep).exists_pieces L.isOpen_window L.nonempty (measurableSet_support b.measurable) b.compact
  have h₁ : p.Has ψ fun k => ψ (c k) := fun k g m => congrArg Prod.fst (h k g m)
  have h₂ : p.Has φ fun k => φ (c k) := fun k g m => congrArg Prod.snd (h k g m)
  have s : support ψ ⊆ support φ := fun u => mt fun e => ((l u).trans_eq e).antisymm (a.nonneg u)
  let J (ψ : Gt → ℝ) (k) := L.jetsOn (p.Z k) (unitMat (p.δ k) • z) (ψ (c k))
  have f (k) : dim (J φ k).range ≠ ⊤ := L.dim_range_jetsOn_ne_top (p.measurable k) (b.nonneg _) _
  have f' (k) : dim ((J φ k).range ⊓ (J ψ k).ker) ≠ ⊤ := dim_ne_top_of_le (f k) inf_le_left
  have F (A) : dim (L.sections (canonical w) ⊓ A) ≠ ⊤ := dim_ne_top_of_le (L.dim_sections_ne_top _) inf_le_left
  rw [← realModuleDim_map_add_ker (F _) (.pi (J φ)), add_comm, mul_sub, h₁.integral_sq s, h₂.integral_sq le_rfl, ← Finset.sum_sub_distrib]
  refine add_le_add (realModuleDim_mono₂ (F _) fun s m => ⟨m.1.1, (h₂.mem_cellKer le_rfl m.1.1 z).2 (congrFun m.2)⟩) ?_
  refine (realModuleDim_mono₂ (B := .pi univ fun k => (J φ k).range ⊓ (J ψ k).ker) (by simp [dim_pi, f']) ?_).trans_eq ?_
  · rintro _ ⟨v, m, rfl⟩ k -; exact ⟨⟨v, rfl⟩, (jetsOn_jetsOn (p.measurable k) (p.measurable k) le_rfl (l _) v).trans ((h₁.mem_cellKer s m.1 z).1 m.2 k)⟩
  rw [realModuleDim₂, dim_pi, ENNReal.toReal_sum fun k _ => f' k]
  congr! 1 with k
  rw [← L.realModuleDim_range_jetsOn (p.measurable k) (a.nonneg _) (unitMat (p.δ k) • z), ← L.realModuleDim_range_jetsOn (p.measurable k) (b.nonneg _) (unitMat (p.δ k) • z),
    ← realModuleDim_map_add_ker (f k) (J ψ k), ← LinearMap.range_comp,
    show J ψ k ∘ₗ J φ k = J ψ k from LinearMap.ext (jetsOn_jetsOn (p.measurable k) (p.measurable k) le_rfl (l _))]
  exact (add_sub_cancel_left ..).symm

end SteinbergRankThree.Lam
