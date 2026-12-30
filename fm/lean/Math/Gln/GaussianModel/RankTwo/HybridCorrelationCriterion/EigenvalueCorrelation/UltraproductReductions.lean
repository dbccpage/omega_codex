import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.ProductsAtSmallerDepth
import Gln.GaussianModel.RankTwo.Arithmetic.Closure.ClosedFields

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation
open GaussianFoundations GaussianFoundations.Galois Maass Descent Surf Arithmetic.ArithmeticSynthesis Filter Topology
open scoped RealInnerProductSpace

theorem averaged_restrict {K F F' Ω : Lin} [Tensor K] [Tensor F] [Tensor F'] [Tensor Ω] {e : SitedFieldEmbedding K F} {u : SitedFieldEmbedding F F'} {j : SitedFieldEmbedding F' Ω} {Y}
    (h : Algebraicity₂.Averaged (u.comp e) j Y) : Algebraicity₂.Averaged e (j.comp u) Y := by
  classical
  obtain ⟨S, s, h⟩ := h
  refine ⟨S, s, fun P l tests δ d => ?_⟩
  obtain ⟨π, p, h⟩ := h P l (tests.image fun t => (t.1, t.2.1, u t.2.2)) δ d
  refine ⟨π, p, fun m 𝒵 => ?_⟩
  obtain ⟨v, t, h⟩ := h m (𝒵.image (u ·))
  refine ⟨v, t, fun A a Z z w θ p k => ?_⟩
  have eq (y : Nullstellensatz.RankOneConstantFlag K) : Nullstellensatz.img (u.comp e).toEmb y = Nullstellensatz.img u.toEmb (Nullstellensatz.img e.toEmb y) :=
    GaussianFoundations.Flag.ext fun _ => by simp
  have := h A a (u Z) (Finset.mem_image_of_mem _ z) w θ p fun M X o r t =>
    k ⟨M.Ω, M.j.comp u⟩ X o r fun x m => t (x.1, x.2.1, u x.2.2) (Finset.mem_image.2 ⟨x, m, rfl⟩)
  simp only [eq] at this
  exact this.trans_eq (Finset.sum_congr rfl fun i _ => congrArg (w i * ·) ((GaussianFoundations.Flag.Map.isEmb_ofEmb u.toEmb).meanOn _ Z))

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}

section
variable {K E N A A' : Coeff S} {i : K.Hom E} (gal : IsGal i)
include gal

theorem exists_hom_closed (σ : K.Hom A) (closed : IsClosure (⊤ : SubField A.k) ⊤) : ∃ τ : E.Hom A, τ.comp i = σ := by
  obtain ⟨B, j, τ, e⟩ := gal.extend σ
  obtain ⟨τ, rfl⟩ := exists_lift j τ fun _ _ X => (SubField.IsGalois.top gal).mem_closed i.emb.rich_range (τ.emb.toPartialFieldEmb ⊤)
    (closed.closed_range rich_top (j.emb.toPartialFieldEmb ⊤)) j.emb.rich_range.1 (by rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨trivial, _, trivial, congr($(e).emb X).symm⟩) trivial trivial
  exact ⟨τ, hom_ext fun _ _ X => j.emb.eq_iff.1 congr($(e).emb X)⟩

theorem exists_conj {ν : K.Hom N} {n : N.Hom A} {k : E.Hom A} {n' : N.Hom A'} {k' : E.Hom A'} (c : k.comp i = n.comp ν) (c' : k'.comp i = n'.comp ν) :
    ∃ g : E.Hom E, g.comp i = i ∧ ∀ V W, ⟪(k'.comp g).prim V, n'.prim W⟫ = ⟪k.prim V, n.prim W⟫ := by
  obtain ⟨B, u, j, k, h, e, rfl, rfl⟩ := gal.compositum c
  obtain ⟨D, w, τ, q⟩ := h.extend n'
  obtain ⟨g, fix, r⟩ := gal.conjugate (σ := w.comp k') (τ := τ.comp k) (by rw [comp_assoc, e, ← comp_assoc, q, comp_assoc, comp_assoc, c'])
  refine ⟨g, fix, fun V W => ?_⟩
  have : ⟪((w.comp k').comp g).prim V, (w.comp n').prim W⟫ = ⟪(τ.comp k).prim V, (τ.comp j).prim W⟫ := by rw [r, q]
  simpa only [Coeff.Hom.prim_comp, LinearIsometry.inner_map_map] using this

end

theorem Ranks.Has.restrict {U A N B : Coeff S} {m : Ranks U.k} {x : U.Spec B} {α : A.Hom U} {ρ : A.Spec N} {i : N.Hom B} (h : m.Has x.point)
    (e : i.spec.comp ρ = x.comp α.spec) : (m.comap α.emb).Has ρ.point := fun _ _ _ _ f X => by
  rw [← i.emb.rk_eq, Hom.map_map, show i.emb (ρ.point X) = _ from congr($(e).point X)]; exact h f _

structure View {U A M N : Coeff S} (m : Ranks U.k) (α : A.Hom U) (β : M.Hom U) (ρ : A.Spec N) where
  B : Coeff S
  x : U.Spec B
  has : m.Has x.point
  near : N.Hom B
  far : M.Hom B
  near_eq : near.spec.comp ρ = x.comp α.spec
  far_eq : x.comp β.spec = far.spec

theorem View.comm {K U A M N : Coeff S} {m} {α : A.Hom U} {β : M.Hom U} {ρ : A.Spec N} (V : View m α β ρ) {b : K.Hom A} {c ν} (e : α.comp b = β.comp c)
    (h : ρ.comp b.spec = Coeff.Hom.spec ν) : V.far.comp c = V.near.comp ν := hom_ext fun _ _ X =>
  congr($(V.far_eq).point (c.emb X)).symm.trans <| congr(V.x.point ($(e).emb X)).symm.trans <| congr($(V.near_eq).point (b.emb X)).symm.trans congr(V.near.emb ($(h).point X))

variable {I : Type} {𝒱 : Ultrafilter I} {K U A M N : I → Coeff S} {m : ∀ i, Ranks (U i).k} {α : ∀ i, (A i).Hom (U i)} {β : ∀ i, (M i).Hom (U i)}
  {ρ : ∀ i, (A i).Spec (N i)} {b : ∀ i, (K i).Hom (A i)} {c : ∀ i, (K i).Hom (M i)} {B N' : Coeff S} {x : (uprod 𝒱 U).Spec B}

theorem onto_uprod (h : ∀ i, Onto (ρ i).point) : Onto (ultraproductSpec 𝒱 ρ).point := fun ι _ => Metric.denseRange_iff.2 fun X ε e => by
  obtain ⟨X, l, rfl⟩ := exists_ultralimit_eq X
  obtain ⟨T, t, o⟩ := l.exists_on
  choose Y d using fun i => Metric.denseRange_iff.1 (h i ι) (X i) _ (half_pos e)
  obtain ⟨g, fix, s⟩ := Nullstellensatz.exists_supported_copy t Y
  have := HasLim.mk s
  refine ⟨ulim 𝒱 fun i => perm (g i) (Y i), lt_of_le_of_lt ?_ (half_lt_self e)⟩
  rw [ultraproductSpec_point, Point.uprod_ultralimit]
  exact dist_ultralimit_le (.of_forall fun i => by rw [Point.map_perm, ← On.fixed (o i) (fix i), Emb.dist_eq]; exact (d i).le)

theorem ultraproduct_sub_over_range (o : ∀ i ⦃ι : Type⦄ [Finite ι] (X : (A i).k.Sub ι), old (b i).emb.range X) ⦃ι : Type⦄ [Finite ι] (X : (uprod 𝒱 A).k.Sub ι) :
    old (umap 𝒱 b).emb.range X := by
  rw [umap_emb, SitedFieldEmbedding.range_uprod]
  exact le_baseConstants_of_swaps (SubField.Swaps.uprod (F := fun _ => ⊤) fun i => (b i).emb.rich_range.swaps_iff_le_exchangeable.2 fun _ _ X _ => o i X) (by rw [SubField.uprod_top]; trivial)

theorem ultraproductSpec_comp (y : ∀ i, (U i).Spec (N i)) (x : ∀ i, (A i).Spec (U i)) : (ultraproductSpec 𝒱 y).comp (ultraproductSpec 𝒱 x) = ultraproductSpec 𝒱 fun i => (y i).comp (x i) :=
  spec_ext fun _ _ X => by obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X; simp

theorem ultraproductMap_spec (α : ∀ i, (A i).Hom (U i)) : (umap 𝒱 α).spec = ultraproductSpec 𝒱 fun i => (α i).spec := spec_ext fun _ _ X => by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X; simp

namespace View
variable (V : ∀ i, View (m i) (α i) (β i) (ρ i))

variable (has : (Ranks.limit 𝒱 m).Has x.point) (comm : ∀ i, (α i).comp (b i) = (β i).comp (c i))
  (o : ∀ i ⦃ι : Type⦄ [Finite ι] (X : (A i).k.Sub ι), old (b i).emb.range X)

theorem far_uprod : (ultraproductSpec 𝒱 fun i => (V i).x).comp (umap 𝒱 β).spec = (umap 𝒱 fun i => (V i).far).spec := by simp only [ultraproductMap_spec, ultraproductSpec_comp, far_eq]

include V has

theorem exists_far : ∃ e : (uprod 𝒱 M).Hom B, x.comp (umap 𝒱 β).spec = e.spec :=
  Below.exists_hom (y := ultraproductSpec 𝒱 fun i => (V i).x) (has.below fun i => (V i).has) (far_uprod V)

include comm o

theorem exists_near : ∃ (N' : Coeff S) (ρ' : (uprod 𝒱 A).Spec N') (i : N'.Hom B), Onto ρ'.point ∧ i.spec.comp ρ' = x.comp (umap 𝒱 α).spec ∧
    (Ranks.limit 𝒱 fun i => (m i).comap (α i).emb).Has ρ'.point ∧ ∃ y : N'.Spec _, y.comp ρ' = ultraproductSpec 𝒱 ρ := by
  obtain ⟨e, h⟩ := exists_far V has
  obtain ⟨N', ρ', i, onto, eq⟩ := exists_factor x (umap 𝒱 α) (umap 𝒱 b) (σ := e.comp (umap 𝒱 c)) (fun _ _ X => (umap 𝒱 b).emb.rich_range.compatible_with_map
    ((umap 𝒱 α).emb.toPartialFieldEmb ⊤) le_top (by rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨X, trivial, rfl⟩) trivial (ultraproduct_sub_over_range o X))
    (by rw [ultraproductMap_comp, funext comm, ← ultraproductMap_comp, e.spec_comp, ← h]; rfl)
  have k := Ranks.comap_uprod 𝒱 m (fun i => (α i).emb) ▸ has.restrict eq
  exact ⟨N', ρ', i, onto, eq, k, exists_spec onto (k.below fun i => (V i).has.restrict (V i).near_eq)⟩

theorem inner_eq {ρ' : (uprod 𝒱 A).Spec N'} {y : N'.Spec _} {η' η} (onto : Onto ρ'.point) (k : (Ranks.limit 𝒱 fun i => (m i).comap (α i).emb).Has ρ'.point)
    (e : y.comp ρ' = ultraproductSpec 𝒱 ρ) (h : Carries y η' η) : ∃ (near : N'.Hom B) (far : (uprod 𝒱 M).Hom B), near.spec.comp ρ' = x.comp (umap 𝒱 α).spec ∧
      x.comp (umap 𝒱 β).spec = far.spec ∧ ∀ X, ⟪far.prim X, near.prim η'⟫ = ⟪(umap 𝒱 fun i => (V i).far).prim X, (umap 𝒱 fun i => (V i).near).prim η⟫ := by
  obtain ⟨far, f⟩ := exists_far V has
  obtain ⟨near, n⟩ := exists_hom (y := x.comp (umap 𝒱 α).spec) onto (k.same (Ranks.comap_uprod 𝒱 m (fun i => (α i).emb) ▸ has.comap _))
  exact ⟨near, far, n, f, h.inner_eq onto (ultraproduct_sub_over_range o) (c := umap 𝒱 c) (by simp only [ultraproductMap_comp, comm]) (x := ultraproductSpec 𝒱 fun i => (V i).x)
    (has.below fun i => (V i).has) (by simp only [e, ultraproductMap_spec, ultraproductSpec_comp, near_eq]) n (far_uprod V) f⟩

end View
end RankTwoForms.Hybrid.EigenvalueCorrelation
