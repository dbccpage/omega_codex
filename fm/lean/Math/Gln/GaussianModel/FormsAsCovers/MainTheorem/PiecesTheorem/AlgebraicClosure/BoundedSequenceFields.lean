import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.UltraproductOperators

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass FormsAsCovers.Powers FormsAsCovers.Powers.Cover FormsAsCovers.Tuples Grand.Count Filter Topology
open Grand (Arith)
open Grand.Volume (Exact)

variable {L : Lin} [World L] [Arith L] {F F' : CoverField L} {ι I : Type} [Finite ι] [Countable I] (le : F.field ≤ F'.field)

theorem isFree_inclusion : F.IsFree (F'.leg₁.comp (SubField.inclusion le)) (F'.leg₂.comp (SubField.inclusion le)) := fun _ _ X Y =>
  (F'.isFree_legs (SubField.inclusion le X) (SubField.inclusion le Y)).congr fun t => by rw [← CoverField.inclusion_flow, ← Hom.map_inf, Emb.rk_eq]

def finer : SitedFieldEmbedding F.Sq F'.Sq := (isFree_inclusion le).lift

@[simp] theorem finer_leg (b) (A : F.lin.Sub ι) : finer le (leg F b A) = leg F' b (SubField.inclusion le A) := by cases b <;> simp [finer, leg]

theorem finer_const {A : F.Sq.Sub ι} : F.sqConsts A → F'.sqConsts (finer le A) := by
  rintro ⟨C, -, rfl⟩
  exact ⟨C, trivial, show F'.sqConst C = finer le (F.sqConst C) by rw [← leg_const (F := F) true, finer_leg]; simp⟩

theorem toClosure_finer : (toClosure F').comp (finer le) = toClosure F :=
  have e b ⦃ι : Type⦄ [Finite ι] (A : F.lin.Sub ι) : toClosure F' (finer le (leg F b A)) = toClosure F (leg F b A) := by
    rw [finer_leg, toClosure_leg, toClosure_leg]
    exact congrArg _ ((CoverField.incl _).eq_iff.1 
      (((SubField.incl_inclusion F'.le_closure _).trans (SubField.incl_inclusion le A)).trans (SubField.incl_inclusion F.le_closure A).symm))
  SitedFieldEmbedding.ext fun _ _ => CoverField.ext_legs _ _ (e true) (e false)

theorem sight_finer (b) (A : F.Sq.Sub ι) : sight F' b (finer le A) = sight F b A := by
  have e ⦃ι : Type⦄ [Finite ι] (A : F.lin.Sub ι) : F'.frozen (SubField.inclusion le A) = F.frozen A :=
    (F'.to_frozen _).unique (by simpa only [← CoverField.inclusion_flow, SubField.incl_inclusion] using F.to_frozen A)
  refine CoverField.ext_legs ((sight F' b).comp (finer le)) _ ?_ ?_ A <;> cases b <;> simp [sight, finer, e]

theorem tilt_finer {X : Sys F.Sq} {s T : ℝ} (h : F.sqSizes.Size X s) (z : 0 ≤ T) : F'.sqSizes.tilt (sysMap (finer le) X) T ≤ 2 * s := by
  have all := (forall_sqSizes F (p := fun h => h.tilt X T ≤ s)).1 fun _ m => (Finset.single_le_sum (fun h _ => h.tilt_nonneg X z) m).trans (h.le z)
  have card : (F'.sqSizes.card : ℝ) ≤ 2 := by classical exact_mod_cast (by unfold CoverField.sqSizes; convert Finset.card_le_two : F'.sqSizes.card ≤ 2)
  refine (Finset.sum_le_card_nsmul _ _ s ((forall_sqSizes F').2 fun b => le_of_eq_of_le ?_ (all b))).trans
    (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right card (((squareConstsHeight F true).tilt_nonneg X z).trans (all _)))
  obtain ⟨N, A, rfl⟩ : ∃ N A, sys N A = X := ⟨X.source, X.kernel, by simp⟩
  rw [sysMap_sys, Height.tilt_sys _ trivial trivial, Height.tilt_sys _ trivial trivial, Emb.excess_hom_eq]
  exact congrArg₂ (fun A B : (ConstantUltralimit L).Sub Unit => tiltHt T (A ⊓ B) / _) (sight_finer le b N) (sight_finer le b A)

variable (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)]

variable {𝒰} in
open scoped Grand.Volume in
theorem IsBounded.mono {Ω : I → Lin} [∀ i, Tensor (Ω i)] [∀ i, Complete (Ω i)] [∀ i, Products (Ω i)] {k : ∀ i, SubField (Ω i)} [∀ i, Exact (k i)]
    {σ : ∀ i, SitedFieldEmbedding F'.Sq (Ω i)} {w J J'} (h : IsBounded 𝒰 k (fun i => (σ i).comp (finer le)) w J) (h' : IsBounded 𝒰 k σ w J') (pos : ∀ i, 0 < w i) : J ≤ J' := by
  refine Sum.le_of_unit Exact.packings h.const_le h'.const_le fun X x => (J'.closed _).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨X, -, rfl⟩ := exists_ultralimit_eq X
  obtain ⟨C, e⟩ := h.range x _ (half_pos p)
  obtain ⟨a, e⟩ := skolem.1 e
  refine ⟨ulim 𝒰 (a · |>.range), ?_, by
    rw [dist_comm]; exact (le_of_tendsto (tendsto_dist_ultralimit 𝒰 _ X) (e.mono fun _ => And.right)).trans_lt (half_lt_self p)⟩
  simp only [Op.range, ultralimit_map₂]
  refine J'.map (h'.mem fun δ q => ?_)
  obtain ⟨D, D0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop q).eventually_ge_atTop (2 * C))).exists
  refine ⟨D, D0, e.mono fun i ⟨⟨Y, S, _, size, r, one, m⟩, _⟩ => ⟨_, _, (tilt_finer le size (mul_pos D0 (pos i)).le).trans ?_, rep_emb (finer_const le) r,
    Finset.mem_image.2 ⟨1, one, map_one _⟩, a i, ?_, by simpa using q.le⟩⟩
  · simpa only [mul_assoc, id] using mul_le_mul_of_nonneg_right big (pos i).le
  · rw [Finset.coe_image, Set.image_image]
    exact Submodule.span_mono (Set.image_congr fun s _ => Op.graph_inj.1 (by simp)).le (m 0)

namespace IsGeneric

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} (h : IsGeneric k σ)
  [IsCover F] [IsCover F'] (F)

variable {F} in
abbrev seqs {σ : SitedFieldEmbedding F.Sq Ω} (h : IsGeneric k σ) : SubField (FieldUltrapower 𝒰 Ω) := bounded 𝒰 (fun _ => 1) fun _ => h

instance {σ : SitedFieldEmbedding F.Sq Ω} (h : IsGeneric k σ) : Products (h.seqs 𝒰).lin := (Exact.hasProducts _ (isBounded 𝒰 (fun _ => h) fun _ => one_pos).const_le).lin

abbrev inner : SubField (FieldUltrapower 𝒰 Ω) := bounded 𝒰 (fun _ => 1) fun _ => h.restrict F

abbrev whole : SubField (FieldUltrapower 𝒰 Ω) := bounded 𝒰 (fun _ => 1) fun _ => h

theorem isBounded_inner : IsBounded 𝒰 (fun _ => k) (fun _ => σ.comp (toClosure F)) (fun _ => 1) (h.inner F 𝒰) := isBounded 𝒰 _ fun _ => one_pos

theorem isBounded_whole : IsBounded 𝒰 (fun _ => k) (fun _ => σ) (fun _ => 1) (h.whole 𝒰) := isBounded 𝒰 _ fun _ => one_pos

variable {F} in
include le in
theorem inner_mono : h.inner F 𝒰 ≤ h.inner F' 𝒰 :=
  IsBounded.mono le (by have := h.isBounded_inner F 𝒰; rwa [← toClosure_finer le] at this) (h.isBounded_inner F' 𝒰) fun _ => one_pos

theorem inner_le : h.inner F 𝒰 ≤ h.whole 𝒰 := IsBounded.mono (F' := .closure L) F.le_closure (h.isBounded_inner F 𝒰) (h.isBounded_whole 𝒰) fun _ => one_pos

variable (closed : IsClosure k k)
include closed

theorem closed_whole : IsClosure (h.whole 𝒰) (h.whole 𝒰) := by
  have b := h.isBounded_whole 𝒰
  obtain ⟨N, sub, cl⟩ := (closed_uprod 𝒰 (fun _ => h.sup_property_of_left) fun _ => h.closed closed).exists_closure_le b.rich b.le
  have l : N ≤ h.whole 𝒰 := fun _ _ _ n => b.closed (sub n) (.of_mem cl.1 n)
  rwa [l.antisymm cl.1.le] at cl

def algebraic : SubField (FieldUltrapower 𝒰 Ω) := ((h.closed_whole 𝒰 closed).exists_closure_le (h.isBounded_inner F 𝒰).rich (h.inner_le F 𝒰)).choose

theorem algebraic_le : h.algebraic F 𝒰 closed ≤ h.whole 𝒰 := And.left (Exists.choose_spec (p := fun N => N ≤ _ ∧ _) _)

theorem isClosure_algebraic : IsClosure (h.inner F 𝒰) (h.algebraic F 𝒰 closed) := And.right (Exists.choose_spec (p := fun N => N ≤ _ ∧ IsClosure _ N) _)

instance : Products (h.algebraic F 𝒰 closed).lin :=
  (Exact.hasProducts _ ((h.isBounded_inner F 𝒰).const_le.trans (h.isClosure_algebraic F 𝒰 closed).1.le)).lin

theorem separablyClosed_algebraic : Nullstellensatz.SeparablyClosed (h.algebraic F 𝒰 closed).lin :=
  Remote.separablyClosed (Remote.isClosure_lin (h.isClosure_algebraic F 𝒰 closed) (h.isBounded_inner F 𝒰).rich)

variable {F} in
include le in
theorem exists_group {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [T2Space U] (E : GalExt (square F' k σ) (k ⊔ σ.range) U) :
    ∃ (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : IsTopologicalGroup Γ) (_ : CompactSpace Γ) (_ : T2Space Γ)
      (D : GalExt (h.algebraic F 𝒰 closed ⊓ h.inner F' 𝒰) (h.algebraic F 𝒰 closed) Γ) (a : (I → U) → Γ), DenseRange a ∧
        ∀ {ι : Type} [Finite ι] g (X : I → Ω.Sub ι), (∀ i, (k ⊔ σ.range) (X i)) → h.algebraic F 𝒰 closed (ulim 𝒰 X) →
          D (a g) (ulim 𝒰 X) = ulim 𝒰 fun i => E (g i) (X i) := by
  have cl := h.isClosure_algebraic F 𝒰 closed
  have r := (h.isBounded_inner F 𝒰).rich
  have b := h.isBounded_inner F' 𝒰
  have low := le_inf cl.1.le (h.inner_mono le 𝒰)
  have rich := cl.1.rich_of_intermediate r low inf_le_left
  have cl' : IsClosure (h.algebraic F 𝒰 closed ⊓ h.inner F' 𝒰) (h.algebraic F 𝒰 closed) := ⟨cl.1.of_le r low inf_le_left, fun _ _ _ j _ g =>
    ((cl.self r).image j).galois_le g (rich.image j) ((SubField.gc j).monotone_l inf_le_left)⟩
  refine exists_dense 𝒰 rich (inf_le_right.trans b.le) (fun _ _ X x alg => ⟨?_, b.closed x (alg.mono rich inf_le_right)⟩) (fun _ => (h.restrict F').sup_property_of_left)
    (fun _ => E) cl' ((h.algebraic_le F 𝒰 closed).trans (h.isBounded_whole 𝒰).le)
  obtain ⟨_, _, _, j, N, g, m⟩ := alg
  exact (SubField.preimage_image j).le (cl'.2 _ j N g m)

end IsGeneric

end FormsAsCovers.Summit.Closed
