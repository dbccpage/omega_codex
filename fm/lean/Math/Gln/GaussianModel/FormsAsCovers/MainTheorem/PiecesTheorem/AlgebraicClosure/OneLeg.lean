import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.Defs
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Points
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Curve.HullInvariance
import Gln.GaussianModel.LanglandsGroup.CountableCovers.Main
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.JointHeights.FactorHeights

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois Maass Grand FormsAsCovers.Powers SteinbergRankThree.Constants Filter Topology
open GaussianFoundations.Integers (constants Cover into into_apply)
open Grand.Far (Const)
open Grand.Volume (Exact)

variable {L Ω Ω' : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {ι : Type} [Finite ι] {F : CoverField L}
  {k k' E : SubField Ω} {a : SitedFieldEmbedding F.lin Ω} {X : Ω.Sub ι}

variable (L) in
theorem exists_absolute : ∃ (Z : GaussianFoundations.Flow) (N : Cover (thetaCode L) Z), LanglandsGroupTheory.IsAbsolute N ∧ CoverField.of N = .closure L := by
  obtain ⟨Z, N, abs⟩ := LanglandsGroupTheory.Countable.exists_absolute (thetaCode L)
  refine ⟨Z, N, abs, ?_⟩
  unfold CoverField.of CoverField.closure
  congr 1
  exact (exists_act_frob N 0).1.antisymm (IsClosure.le abs (closedFlow L).isClosure.1)

instance : IsCover (.closure L) := let ⟨Z, N, _, e⟩ := exists_absolute L; ⟨Z, N, e⟩

theorem mem_of_exact₂ (k : SubField Ω) [Exact k] (X : Ω.Sub ι) : old k X :=
  (Exact.rich k).swaps_iff_le_exchangeable.1 (Tuples.Sum.swaps_of_exact k) trivial

theorem exists_sup {K : Lin} [Tensor K] [Complete K] (a : SitedFieldEmbedding K Ω) (j : PartialFieldEmb k Ω') (ξ : SitedFieldEmbedding K Ω')
    (h : ∀ ⦃ι : Type⦄ [Finite ι] (A : K.Sub ι) ⦃X⦄, k X → rk (ξ A ⊓ j X) = rk (a A ⊓ X)) : ∃ τ : PartialFieldEmb (k ⊔ a.range) Ω',
    (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, k X → τ X = j X) ∧ (∀ ⦃ι : Type⦄ [Finite ι] (A : K.Sub ι), τ (a A) = ξ A) ∧ τ.range = j.range ⊔ ξ.range := by
  obtain ⟨τ, p, q⟩ := j.exists_sup (a.transfer ξ) (by rintro _ _ _ _ ⟨A, -, rfl⟩ x; simpa using h A x)
  replace q {ι : Type} [Finite ι] (A : K.Sub ι) : τ (a A) = ξ A := by simp [q (a.range_self A)]
  have le : k ⊔ a.range ≤ into τ (j.range ⊔ ξ.range) :=
    sup_le (fun _ _ _ x => into_apply.2 ⟨SubField.sup_left x, p x ▸ SubField.sup_left (j.range_self x)⟩)
      (a.range_le.2 fun _ _ A => into_apply.2 ⟨SubField.sup_right (a.range_self A), q A ▸ SubField.sup_right (ξ.range_self A)⟩)
  exact ⟨τ, fun _ _ _ => p, fun _ _ => q, le_antisymm (τ.range_le.2 fun _ _ _ x => (le x).2) <| sup_le
    (j.range_le.2 fun _ _ _ x => ⟨_, SubField.sup_left x, p x⟩) (ξ.range_le.2 fun _ _ A => ⟨_, SubField.sup_right (a.range_self A), q A⟩)⟩

structure IsLeg (k : SubField Ω) (a : SitedFieldEmbedding F.lin Ω) : Prop where
  rich : k.Rich
  const {ι : Type} [Finite ι] (C : (Const L).Sub ι) : k (a (F.const C))
  rk_eq {ι : Type} [Finite ι] (t) (A : F.lin.Sub ι) {X} : k X → rk (a (F.flow t A) ⊓ X) = rk (a A ⊓ X)

namespace IsLeg

variable (h : IsLeg k a)
include h

theorem sup_range_le : k ⊔ a.range ≤ old k := sup_le Maass.le_baseConstantPart <| a.range_le.2 fun _ _ A =>
  (Exact.rich F.consts).compatible_with_map (a.toPartialFieldEmb ⊤) le_top (by rintro _ _ _ ⟨C, -, rfl⟩; exact h.const C) trivial (mem_of_exact₂ _ A)

theorem sup_property_of_left : (k ⊔ a.range).Rich := ⟨h.rich.packings.mono le_sup_left, (h.rich.swaps_iff_le_exchangeable.2 h.sup_range_le).mono le_sup_left le_rfl⟩

theorem exists_flow (t : ℝ) : ∃ τ : PartialFieldEmb (k ⊔ a.range) Ω, (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, k X → τ X = X) ∧
    ∀ ⦃ι : Type⦄ [Finite ι] (A : F.lin.Sub ι), τ (a A) = a (F.flow t A) :=
  (exists_sup a (.refl k) (a.comp (F.flow t)) fun _ _ A _ => h.rk_eq t A).imp fun _ h => ⟨h.1, h.2.1⟩

def flow (t : ℝ) : PartialFieldEmb (k ⊔ a.range) Ω := (h.exists_flow t).choose

theorem flow_const (t) (x : k X) : h.flow t X = X := (h.exists_flow t).choose_spec.1 x

@[simp] theorem flow_leg (t) (A : F.lin.Sub ι) : h.flow t (a A) = a (F.flow t A) := (h.exists_flow t).choose_spec.2 A

theorem flow_mem (l : k' ≤ k) (t) (x : (k' ⊔ a.range) X) : (k' ⊔ a.range) (h.flow t X) := by
  suffices le : k' ⊔ a.range ≤ into (h.flow t) (k' ⊔ a.range) from (le x).2
  refine sup_le (fun _ _ _ x => into_apply.2 ⟨SubField.sup_left (l x), ?_⟩) (a.range_le.2 fun _ _ A => into_apply.2 ⟨SubField.sup_right (a.range_self A), ?_⟩)
  · rw [h.flow_const t (l x)]; exact SubField.sup_left x
  · rw [flow_leg]; exact SubField.sup_right (a.range_self _)

theorem flow_flow (s t) (x : (k ⊔ a.range) X) : h.flow s (h.flow t X) = h.flow (s + t) X :=
  ((h.flow s).comp (h.flow t) fun _ _ _ => h.flow_mem le_rfl t).ext_sup (h.flow (s + t)) (fun _ x => by simp [h.flow_const _ x])
    (fun _ x => by obtain ⟨A, rfl⟩ := a.range_apply.1 x; simp) x

theorem flow_zero (x : (k ⊔ a.range) X) : h.flow 0 X = X :=
  (h.flow 0).ext_sup (.refl _) (fun _ => h.flow_const 0) (fun _ x => by obtain ⟨A, rfl⟩ := a.range_apply.1 x; simp) x

theorem continuous_flow (x : (k ⊔ a.range) X) : Continuous (h.flow · X) := by
  suffices le : k ⊔ a.range ≤ PartialFieldEmb.continuity h.flow from (PartialFieldEmb.continuity_apply.1 (le x)).2
  refine sup_le (fun _ _ _ x => PartialFieldEmb.continuity_apply.2 ⟨SubField.sup_left x, ?_⟩)
    (a.range_le.2 fun _ _ A => PartialFieldEmb.continuity_apply.2 ⟨SubField.sup_right (a.range_self A), ?_⟩)
  · simp only [h.flow_const _ x, continuous_const]
  · simp only [flow_leg]
    exact a.continuous.comp (F.incl.isometry.comp_continuous_iff.1 (by simpa [Function.comp_def] using (closedFlow L).continuous (F.closure_incl A)))

variable [IsCover F] {j : PartialFieldEmb k Ω'} {ξ : SitedFieldEmbedding F.lin Ω'} (c : ∀ ⦃ι : Type⦄ [Finite ι] (C : (Const L).Sub ι), ξ (F.const C) = j (a (F.const C)))
include c

theorem tendsto (A : F.lin.Sub ι) (x : k X) : Tendsto (fun t => rk (ξ (F.flow t A) ⊓ j X)) (cocompact ℝ) (𝓝 (rk (a A ⊓ X))) := by
  obtain ⟨Z, N, rfl⟩ := IsCover.out (F := F)
  obtain ⟨z, -, far, e⟩ := Closed.exists_flow N
  have inv {ι : Type} [Finite ι] (A : (CoverField.of N).lin.Sub ι) : N.field.toLin ((CoverField.of N).incl A) = A := N.field.toLin_incl A
  refine tendsto_iff_dist_tendsto_zero.2 <| (Points.tendsto_dist (N := N) (j := j.toSitedFieldEmbedding) (j' := k.incl) (ξ := ξ.compPartialFieldEmb N.field.toLin)
    (ξ' := a.compPartialFieldEmb N.field.toLin) (fun _ _ Y n => ?_) (N.field.incl_mem A) (k.toLin X) far far).congr fun t => ?_
  · obtain ⟨C, rfl⟩ := (constants L).exists_incl n
    refine ⟨k.toLin (a ((CoverField.of N).const C)), ?_⟩
    rw [PartialFieldEmb.toFEmb_apply, k.incl_toLin (h.const C), ← c, ← (CoverField.of N).incl_const]
    exact ⟨congrArg (ξ ·) (inv _), congrArg (a ·) (inv _)⟩
  · rw [PartialFieldEmb.toFEmb_apply, k.incl_toLin x, ← h.rk_eq t A x, ← inv ((CoverField.of N).flow t A), ← e]; rfl

theorem unique (A : F.lin.Sub ι) (x : k X) (inv : ∀ t, rk (ξ (F.flow t A) ⊓ j X) = rk (ξ A ⊓ j X)) : rk (ξ A ⊓ j X) = rk (a A ⊓ X) :=
  tendsto_nhds_unique tendsto_const_nhds ((h.tendsto c A x).congr inv)

end IsLeg

theorem isLeg_self (F : CoverField L) : IsLeg F.consts (.id F.lin) := ⟨Exact.rich _, F.const.range_self, by
  rintro _ _ t A _ ⟨C, -, rfl⟩
  simpa using (F.flow t).rk_eq (A ⊓ F.const C)⟩

theorem exists_point (F : CoverField L) [IsCover F] : ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (ξ : SitedFieldEmbedding F.lin (FieldUltrapower 𝒰 (Const L))),
    ∀ ⦃ι : Type⦄ [Finite ι] (C : (Const L).Sub ι), ξ (F.const C) = udiag 𝒰 _ C := by
  obtain ⟨Z, N, rfl⟩ := IsCover.out (F := F)
  obtain ⟨I, 𝒰, _, ξ, e⟩ := Points.exists_point N (constants L).toLin
  refine ⟨I, 𝒰, ‹_›, ξ.toSitedFieldEmbedding, fun _ _ C => ?_⟩
  exact (congrArg (ξ ·) ((CoverField.of N).incl_const C)).trans ((e ((constants L).incl_mem C)).trans (congrArg _ ((constants L).toLin_incl C)))

theorem exists_dist_lt_of_mem_ultrapower {I : Type} {𝒰 : Ultrafilter I} {Z} {ε : ℝ} (z : k.upow 𝒰 Z) (d : dist (udiag 𝒰 Ω X) Z < ε) : ∃ Y, k Y ∧ dist X Y < ε := by
  obtain ⟨Z, _, z, rfl⟩ := z
  rw [← ulim_const_eq_ultrapowerDiagonal] at d
  exact ((tendsto_dist_ultralimit _ _ _).eventually_lt_const d).exists.elim fun i l => ⟨_, z i, l⟩

theorem consts_of_fixed [IsCover F] {A : F.lin.Sub ι} (h : ∀ t, F.flow t A = A) : F.consts A := by
  obtain ⟨I, 𝒰, _, ξ, e⟩ := exists_point F
  let k : SubField F.lin := ⨅ t, .equalizer (F.flow t) (.id _)
  have mem {ι : Type} [Finite ι] {X : F.lin.Sub ι} : k X ↔ ∀ t, F.flow t X = X := by simp [k]
  have le : F.consts ≤ k := F.const.range_le.2 fun _ _ C => mem.2 (by simp)
  have leg : IsLeg k (.id F.lin) := ⟨⟨(Exact.rich F.consts).packings.mono le,
    ((Exact.rich F.consts).swaps_iff_le_exchangeable.2 fun _ _ X _ => mem_of_exact₂ _ X).mono le le_rfl⟩, fun C => le (F.const.range_self C),
    fun t A X x => by simpa [mem.1 x t] using (F.flow t).rk_eq (A ⊓ X)⟩
  have r := leg.unique (j := (udiag 𝒰 _).toPartialFieldEmb k) (ξ := (F.const.upow 𝒰).comp ξ) (by simp [e]) A (mem.2 h) (by simp [h])
  refine (F.consts.closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε p => exists_dist_lt_of_mem_ultrapower (k := F.consts) (X := A) (Z := F.const.upow 𝒰 (ξ A)) ?_ ?_)
  · exact (SitedFieldEmbedding.range_uprod ..).le (SitedFieldEmbedding.range_self ..)
  · rw [dist_comm, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂]
    simp only [SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.toPartialFieldEmb_apply] at r
    simpa [r]

end FormsAsCovers.Summit.Closed
