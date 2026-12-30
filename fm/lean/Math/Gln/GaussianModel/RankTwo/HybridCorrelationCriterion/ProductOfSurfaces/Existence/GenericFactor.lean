import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.FlatProducts

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Function
variable {ι : Type} [Finite ι] {n : ℕ}

theorem pow_update {k : Lin} [Tensor k] [Complete k] {S : Surf k} {y : ℕ → k.Sub ι} (h : S.V.field (ulim _ y)) (j : Fin n) (x : (Fin n → ℕ) → k.Sub ι) :
    (Fun.mean.pow n fun t => rk (x (update t j 0) ⊓ y (t j))) = Fun.mean fun m => Fun.mean.pow n fun t => rk (x (update t j 0) ⊓ y m) := by
  have swap {n} (x : (Fin n → ℕ) → k.Sub ι) : (Fun.mean fun m => Fun.mean.pow n fun t => rk (x t ⊓ y m)) = Fun.mean.pow n fun t => rk (Fun.const k (x t) ⊓ ulim _ y) := by
    have t := S.tendsto_rk (f := .id k) (σ := fun _ => .id k) (C := x) (by simpa using h) (fun m => tendsto_rk_ultralimit (Fun.tuples n) fun t => x t ⊓ y m) (tendsto_rk_ultralimit ..)
    simp only [SitedFieldEmbedding.uprod_id, SitedFieldEmbedding.id_apply] at t
    rw [tendsto_nhds_unique (Fun.tendsto_pow (Bdd.rk _)) t, ← ultrafilterLimitMean_eq (tendsto_rk_ultralimit ..)]
    simp only [rk_ultralimit_eq (Fun.tendsto_pow (Bdd.rk _))]
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    induction j using Fin.cases with
    | zero => simp [Weight.pow_succ_apply, Fin.update_cons_zero]
    | succ j =>
      simp only [swap]
      simp only [Weight.pow_succ_apply, ← Fin.cons_update, Fin.cons_succ]
      exact congrArg _ (funext fun m => (ih j fun t => x (Fin.cons m t)).trans (swap _))

namespace Multi
variable (A : Multi) {B : Multi} (j : Fin n)

def others : SubField (MultiSurfaceFunctions n A.k) := (MultiSurfaceFunctions.const n A.k).range ⊔ ⨆ i : {i // i ≠ j}, (A.S i.1).V.field.image (Fun.value A.k i.1)

variable {A j} {i : Fin n} {f : A.Hom B} {Y : (MultiSurfaceFunctions n A.k).Sub ι}

theorem others_const (X : A.k.Sub ι) : A.others j (MultiSurfaceFunctions.const n A.k X) := SubField.sup_left (SitedFieldEmbedding.range_self _ X)

theorem others_value {Y : (Fun A.k).Sub ι} (h : i ≠ j) (y : (A.S i).V.field Y) : A.others j (Fun.value A.k i Y) :=
  SubField.sup_right (SubField.mem_iSup ⟨i, h⟩ ⟨Y, y, rfl⟩)

theorem others_le {F : SubField (MultiSurfaceFunctions n A.k)} (c : ∀ ⦃ι : Type⦄ [Finite ι] (X : A.k.Sub ι), F (MultiSurfaceFunctions.const n A.k X))
    (v : ∀ i ≠ j, ∀ ⦃ι : Type⦄ [Finite ι] ⦃Y : (Fun A.k).Sub ι⦄, (A.S i).V.field Y → F (Fun.value A.k i Y)) : A.others j ≤ F :=
  sup_le ((SitedFieldEmbedding.range_le _).2 c) (iSup_le fun i => by rintro _ _ _ ⟨Y, y, rfl⟩; exact v _ i.2 y)

theorem others_le_field : A.others j ≤ A.field n := others_le (fun _ _ => field_const) fun _ _ _ _ _ => field_value

theorem isRich_of_le₂ {F : SubField (MultiSurfaceFunctions n A.k)} (lo : (MultiSurfaceFunctions.const n A.k).range ≤ F) (hi : F ≤ A.field n) : F.Rich :=
  ⟨(MultiSurfaceFunctions.const n A.k).rich_range.packings.mono lo, fun g R c f _ _ _ x ε e => (A.swaps n g R c f (hi x) ε e).imp fun _ h => ⟨lo h.1, h.2⟩⟩

instance : IsRich (A.others j).lin := ⟨.of_image (A.others j).incl (by rw [← SitedFieldEmbedding.range, SubField.range_incl]; exact isRich_of_le₂ le_sup_left others_le_field)⟩

variable (A j) in
theorem generic_value : (A.S j).Generic (MultiSurfaceFunctions.const n A.k) (A.others j) ((Fun.value A.k j).toPartialFieldEmb _) := by
  have t : Tendsto (update (β := fun _ => ℕ) · j 0) (Fun.tuples n) ((Fun.tuples n).map (update · j 0)) := tendsto_map
  let e := FieldUltraproduct.reindex (fun _ => A.k) t
  have le : A.others j ≤ e.range := others_le (fun _ _ X => ⟨_, trivial, FieldUltraproduct.reindex_ultrapowerDiagonal t X⟩) fun i h _ _ Y _ => by
    obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
    exact ⟨ulim _ fun t => y (t i), trivial, (FieldUltraproduct.reindex_ultralimit ..).trans (by simp [h])⟩
  refine ⟨le_sup_left, fun {κ _ C Y} c h => ?_⟩
  obtain ⟨C, -, rfl⟩ := le c
  obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
  obtain ⟨x, _, rfl⟩ := exists_ultralimit_eq C
  change rk (e _ ⊓ Fun.value A.k j _) = rk (Fun.const _ (e _) ⊓ _)
  simp only [e, FieldUltraproduct.reindex_ultralimit, SitedFieldEmbedding.uprod_ultralimit, Fun.value_ultralimit, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_inf]
  have r (X : (Fin n → ℕ) → A.k.Sub κ) := rk_ultralimit_eq (Fun.tendsto_pow (Bdd.rk X))
  rw [r, ← ultrafilterLimitMean_eq (tendsto_rk_ultralimit ..)]
  simpa only [r] using pow_update h j x

theorem exists_isSlice (f : A.Hom B) (g : PartialFieldEmb (A.others j) B.k) (b : ∀ {ι : Type} [Finite ι] (X : A.k.Sub ι), g (MultiSurfaceFunctions.const n A.k X) = f.emb X) :
    ∃ σ, IsSlice f j σ ∧ ∀ {ι : Type} [Finite ι] {Y : (MultiSurfaceFunctions n A.k).Sub ι}, A.others j Y → σ Y = Fun.const _ (g Y) := by
  obtain ⟨τ, -, c, v⟩ := (A.generic_value j).extend ((A.S j).generic_moving f.emb) ((Fun.const B.k).compPartialFieldEmb g)
    ((PartialFieldEmb.range_le _).2 fun _ _ X _ => SitedFieldEmbedding.range_self _ (g X)) fun X => congrArg (Fun.const B.k ·) (b X)
  refine ⟨τ.restrict (field_le (fun _ _ X => SubField.sup_left (others_const X)) fun i _ _ Y y => ?_),
    ⟨fun X => (c (others_const X)).trans (congrArg (Fun.const B.k ·) (b X)), v, fun h y => ⟨_, trivial, (c (others_value h y)).symm⟩⟩, c⟩
  obtain rfl | h := eq_or_ne i j
  exacts [SubField.sup_right ⟨Y, y, rfl⟩, SubField.sup_left (others_value h y)]

variable (A j) in
def toOthers := A.toMap ((MultiSurfaceFunctions.const n A.k).codRestrict (A.others j) fun _ _ => others_const)

variable (A j) in
@[irreducible] def slice := (exists_isSlice (A.toOthers j) (A.others j).toLin fun _ => rfl).choose

variable (A j) in
theorem isSlice : IsSlice (A.toOthers j) j (A.slice j) := by unfold slice; exact (exists_isSlice (A.toOthers j) (A.others j).toLin fun _ => rfl).choose_spec.1

theorem slice_others (y : A.others j Y) : A.slice j Y = Fun.const _ ((A.others j).toLin Y) := by
  unfold slice; exact (exists_isSlice (A.toOthers j) (A.others j).toLin fun _ => rfl).choose_spec.2 y

namespace IsSlice
variable {σ : PartialFieldEmb (A.field n) (Fun B.k)} (h : IsSlice f j σ)
include h

theorem others (y : A.others j Y) : (Fun.const B.k).range (σ Y) :=
  (others_le (F := σ.preimage (Fun.const B.k).range) (fun _ _ X => ⟨field_const X, _, trivial, (h.const X).symm⟩) (fun _ n _ _ _ y => ⟨field_value y, h.other n y⟩) y).2

theorem field (y : A.field n Y) : (B.S j).V.field (σ Y) := by
  refine (field_le (F := σ.preimage (B.S j).V.field) (fun _ _ X => ⟨field_const X, Surf.const_le _ (h.others (others_const X))⟩) (fun i _ _ Y y => ⟨field_value y, ?_⟩) y).2
  obtain rfl | n := eq_or_ne i j
  · change (B.S i).V.field (σ _)
    rw [h.same y, ← (f.change i).toChange_apply]; exact Change.field _ y
  · exact Surf.const_le _ (h.other n y)

theorem exists_factor : ∃ g : (A.map (A.toOthers j).emb).Hom B, ∀ {ι : Type} [Finite ι] {Y : (MultiSurfaceFunctions n A.k).Sub ι}, A.field n Y → σ Y = Fun.map g.emb (A.slice j Y) := by
  obtain ⟨g, e⟩ := (Fun.const B.k).exists_lift (σ.after (A.others j).incl fun _ _ X => others_le_field (SubField.incl_mem _ X)) fun _ _ X => h.others (SubField.incl_mem _ X)
  replace e {ι : Type} [Finite ι] {Y : (MultiSurfaceFunctions n A.k).Sub ι} (y : A.others j Y) : σ Y = Fun.const _ (g ((A.others j).toLin Y)) := by rw [e, PartialFieldEmb.after_apply, SubField.incl_toLin y]
  have c : g.comp (A.toOthers j).emb = f.emb := SitedFieldEmbedding.ext fun _ _ X => dist_eq_zero.1 (((Fun.const B.k).dist_eq ..).symm.trans (dist_eq_zero.2 ((e (others_const X)).symm.trans (h.const X))))
  let E := σ.equalizer ((Fun.map g).compPartialFieldEmb (A.slice j))
  have o : A.others j ≤ E := fun _ _ Y y => PartialFieldEmb.equalizer_apply.2 ⟨by simp [others_le_field y], (e y).trans <| (Fun.map_const ..).symm.trans (congrArg (Fun.map g ·) (slice_others y).symm)⟩
  refine ⟨⟨g, fun i => ((A.toOthers j).change i).cancel (f.change i) c⟩, fun y =>
    (PartialFieldEmb.equalizer_apply.1 (field_le (F := E) (fun _ _ X => o (others_const X)) (fun i _ _ Y y => ?_) y)).2⟩
  obtain rfl | n := eq_or_ne i j
  · exact PartialFieldEmb.equalizer_apply.2 ⟨by simp [field_value y], (h.same y).trans <| (Fun.map_map c Y).symm.trans (congrArg (Fun.map g ·) ((A.isSlice i).same y).symm)⟩
  · exact o (others_value n y)

end IsSlice
end Multi
end RankTwoForms.Hybrid
