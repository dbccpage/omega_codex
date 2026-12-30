import Gln.GaussianModel.Foundations.Nullstellensatz.OrdinaryFields.Generation
import Gln.GaussianModel.Foundations.Nullstellensatz.OrdinaryFields.Embeddings

noncomputable section
namespace GaussianFoundations.Nullstellensatz
namespace Ordinary
open Galois Lin.Sub Filter Topology
open Laurent (Op)
open Lines.Example (lin)

variable {F D : Type} [Field F] [Field D] {B : Type} [Finite B] [Nontrivial B] {K L : Lin} [Tensor K] [Tensor L] [Complete K] [Complete L]

theorem change_basis (φ : F →+* D) (s) : change B φ (basis s) = basis s := by
  have r (F : Type) [Field F] : rk (basis (F := F) (B := B) s) = 1 := by
    rw [← rk_exact .snd, (isPacking_basis s).injective, (isPacking_basis s).target]; simp
  obtain ⟨S, h⟩ := Lines.Example.exists_local (basis (F := F) (B := B) s)
  replace h := h.mono (S.subset_insert s)
  refine eq_of_le_of_rk_le (fun v m => ((within_update s).local.mono (T := insert s S) (by simp) v).2 fun ω => ?_) (by simp [r])
  obtain ⟨w, e⟩ := Lines.Example.slice_mem (S := insert s S) ω v
  replace m := (local_change φ h v).1 m ω
  rw [← e] at m ⊢
  exact (span_change φ h (Submodule.span_eq _).symm).trans_le (c := (Lines.Example.mod (basis s)).comap (Lines.Example.spread _))
    (Submodule.span_le.2 (Set.forall_mem_image.2 fun _ m b η => congrArg φ (m b η))) m

theorem change_scalar (φ : F →+* D) (a) : mapNumbers (change B φ) (scalar F B a) = scalar D B (φ a) := by
  obtain ⟨b, e⟩ := scalar_surjective (mapNumbers (change B φ) (scalar F B a))
  have m := mem_change φ ((Op.rel_graph (x := (scalar F B a).1) (v := 1) (w := fun _ => a • 1)).2 rfl)
  rw [← graph_mapNumbers, ← e, ← Sum.elim_comp_inl_inr (fun _ _ => φ _)] at m
  have : b * φ 1 = φ (a * 1) := congrFun (Op.rel_graph.1 m) (Classical.arbitrary _)
  simp at this; rw [← e, this]

theorem continuous_change [Algebra F D] [Algebra.IsIntegral F D] {ι : Type} [Finite ι] (Y : (lin D B).Sub ι) :
    Continuous fun g : Gal(D/F) => change B (g : D →+* D) Y := by
  obtain ⟨T, f, t⟩ := exists_coordinates (D := D) Y
  refine ((IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_).continuous
  have (a : D) : ∀ᶠ k : Gal(D/F) in 𝓝 g, k a = g a := by
    filter_upwards [((stabilizer_isOpen_of_isIntegral (K := F) a).preimage (continuous_const_mul g⁻¹)).mem_nhds (x := g) (by simp)] with k m
    exact g.symm_apply_eq.1 m
  exact (f.eventually_all.2 fun a _ => this a).mono fun k h => t k g h

theorem IsDense.exists_action [Algebra F D] [Algebra.IsIntegral F D] {e : SitedFieldEmbedding (lin D B) L} (d : IsDense e) :
    ∃ ρ : Action Gal(D/F) L, ∀ {ι : Type} [Finite ι] (g) (X : (lin D B).Sub ι), ρ g (e X) = e (change B (g⁻¹ : Gal(D/F)) X) := by
  choose ρ h using fun g : Gal(D/F) => d.extend (e.comp (change B ((g⁻¹ : Gal(D/F)) : D →+* D)))
  simp only [SitedFieldEmbedding.comp_apply] at h
  refine ⟨⟨ρ, d.ext (ρ 1) (.id L) fun X => ?_, fun g k => d.ext (ρ (g * k)) ((ρ k).comp (ρ g)) fun X => ?_, fun {ι} _ X => ?_⟩, fun g => h g⟩
  · rw [h, show ((1⁻¹ : Gal(D/F)) : D →+* D) = .id D from rfl, change_id, SitedFieldEmbedding.id_apply]
  · simp only [SitedFieldEmbedding.comp_apply, h, change_change,
      show (((g * k)⁻¹ : Gal(D/F)) : D →+* D) = ((k⁻¹ : Gal(D/F)) : D →+* D).comp (g⁻¹ : Gal(D/F)) from rfl]
  refine continuous_of_uniform_approx_of_continuous fun u m => ?_
  obtain ⟨ε, pos, k⟩ := Metric.mem_uniformity_dist.1 m
  obtain ⟨Y, l⟩ := (d ι).exists_dist_lt X pos
  refine ⟨(ρ · (e Y)), ?_, fun g => k (by simpa using l)⟩
  simpa only [h, Function.comp_def] using e.continuous.comp ((continuous_change (F := F) Y).comp continuous_inv)

theorem IsDense.exists_galois [Algebra F D] [IsGalois F D] {e : SitedFieldEmbedding (lin F B) K} {e' : SitedFieldEmbedding (lin D B) L} (d : IsDense e) (d' : IsDense e') :
    ∃ (j : SitedFieldEmbedding K L) (ρ : Action Gal(D/F) L), ρ.Faithful ∧ ρ.fixed = j.range := by
  obtain ⟨j, h⟩ := d.extend (e'.comp (change B (algebraMap F D)))
  obtain ⟨ρ, r⟩ := d'.exists_action (F := F)
  have fix (g a) (k : ρ g (e' (scalar D B a).1.graph) = e' (scalar D B a).1.graph) : g⁻¹ a = a := by
    have := (isField_numbers (L := lin D B)).nontrivial
    rw [r, e'.eq_iff, ← graph_mapNumbers, change_scalar, Op.graph_inj] at k; exact (scalar D B).injective (Subtype.ext k)
  have le : j.range ≤ ρ.fixed := j.range_le.2 fun _ _ X => ρ.fixed_apply.2 fun g => d.ext ((ρ g).comp j) j (fun Y => by
    simp only [SitedFieldEmbedding.comp_apply, h, r, change_change]; exact congrArg (fun φ => e' (change B φ Y)) (RingHom.ext g⁻¹.commutes)) X
  have b (s) : j.range (e' (basis s)) := j.range_apply.2 ⟨e (basis s), by simp [h, change_basis]⟩
  refine ⟨j, ρ, fun g k => inv_eq_one.1 (AlgEquiv.ext fun a => fix g a (k _ _)), le.antisymm' ?_⟩
  refine d'.plain_self.le (fun s => le (b s)) b fun a m => ?_
  obtain ⟨a, rfl⟩ := d'.numbers a
  obtain ⟨a, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) a).2 fun g => fix g⁻¹ a (by simpa using ρ.fixed_apply.1 m g⁻¹)
  exact j.range_apply.2 ⟨e (scalar F B a).1.graph, by simp [h, ← change_scalar]⟩

end Ordinary
open Ordinary Galois

theorem ordinaryExists : OrdinaryExists := fun F _ =>
  let ⟨K, t, c, h⟩ := exists_completion (Lines.Example.lin F Bool); ⟨K, t, c, Bool, inferInstance, inferInstance, h⟩

theorem ordinaryClosed : OrdinaryClosed := fun _ _ _ _ _ _ ⟨_, _, _, _, d⟩ => IsDense.separablyClosed d

theorem ordinaryGalois : OrdinaryGalois := by
  rintro F _ K _ _ ⟨B, _, _, e, d : IsDense e⟩
  refine ⟨d.rich, fun C => ?_⟩
  obtain ⟨L, _, _, e', d'⟩ := exists_completion (Lines.Example.lin (SeparableClosure F) B)
  obtain ⟨j, ρ, f, fix⟩ := d.exists_galois d'
  obtain ⟨τ, t⟩ := C.largest.2 L j (fix ▸ ρ.isGalois)
  have le : C.ρ.fixed ≤ τ.range := C.fixed ▸ C.j.range_le.2 fun _ _ X => t ▸ τ.range_self (j X)
  obtain ⟨H, c, h⟩ := (theorem_A C.ρ C.faithful (C.fixed ▸ d.rich.image C.j)).surjOn le
  have : CompactSpace H := isCompact_iff_compactSpace.1 c.isCompact
  have onto : τ.Surjective := d'.separablyClosed ⟨_, τ⟩ (by simpa [← h] using (C.ρ.restrict H).isGalois)
  refine ⟨⟨B, ‹_›, ‹_›, τ.comp e', fun ι _ => (Function.Surjective.denseRange (f := (τ · : L.Sub ι → _)) fun X => onto X).comp (d' ι) τ.continuous⟩, ?_⟩
  obtain ⟨E, -⟩ := ρ.exists_galExt f τ (F := C.j.range) (N := ⊤) (by rw [fix, ← t]; exact SubField.image_image ..) (top_unique fun _ _ X _ => τ.range_apply.2 (onto X))
  obtain ⟨E', -⟩ := C.ρ.exists_galExt C.faithful (.id _) (F := C.j.range) (N := ⊤) (by ext; simp [C.fixed]) (by ext; simp)
  obtain ⟨φ, c, s, q⟩ := E.exists_onto E' ((SitedFieldEmbedding.id _).toPartialFieldEmb ⊤) (by simp) le_top
  have i : Function.Injective φ := fun g h k => E'.eq fun _ _ X x => (q g x).trans (k ▸ (q h x).symm)
  exact ⟨.mk' (c.homeoOfEquivCompactToT2 (f := .ofBijective φ ⟨i, s⟩)) φ.map_mul⟩

end GaussianFoundations.Nullstellensatz
