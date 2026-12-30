import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Twist
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Kunneth
import Gln.GaussianModel.SteinbergForms.Crossing.Averaging.CycleTerms
import Gln.GaussianModel.SteinbergForms.Variety.BaseChange

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Filling Sections
open Twigs (asMap part)

variable {G : DimGroup} {Φ Φ₀ Γ : Type} [Group Φ] [TopologicalSpace Φ] [Group Φ₀] [TopologicalSpace Φ₀] [Group Γ] {E E₀ Fn Fn₀ K : Lin} [Tensor E] [Complete E] [Tensor Fn]
  [Complete Fn] [IsRich Fn] [Tensor E₀] [Complete E₀] [Tensor Fn₀] [Complete Fn₀] [Tensor K] [ValuedField K] {𝓕 : Functions G Φ E Fn} {𝓜 : 𝓕.Framed} {𝓕₀ : Functions G Φ₀ E₀ Fn₀}
  {𝓜₀ : 𝓕₀.Framed}

theorem Sections.Late.image {j : SitedFieldEmbedding E K} (σ : 𝓕.Point j) {w l T ψ rel} (h : Late 𝓜.v.toGround w l T ψ rel) : Late (𝓜.ground σ) w l (𝓜.frame σ T) ψ (σ.emb <| rel ·) := by
  have t := h.within.mem ()
  refine ⟨⟨fun _ => (𝓜.hom σ).mem t, h.within.width⟩, fun i => (𝓜.hom σ).const (h.const i), fun {U Z hi} x u y z d inside => ?_⟩
  have space {T} (m : T ∈ 𝓜.v.frames) (τ) := 𝓜.agree τ σ (𝓜.v.const_space m)
  filter_upwards [h.split (fun i => (x i).elim id fun _ => 𝓜.v.pt) u (fun i => ⟨(y i).1, σ.emb.on_iff.1 (y i).2⟩) z d inside] with β k ε pos
  filter_upwards [k ε pos] with i ⟨M, p, within, sub, k⟩
  have m := within.mem ()
  have range (o τ) := 𝓜.agree σ τ (X := (p o).range) (𝓜.v.const.map (k o).1)
  let τ := (x ()).elim (fun _ => σ) id
  refine ⟨⟨fun i => 𝓜.frame σ (M.frame i), M.disjoint⟩, fun o => Twigs.push τ.emb (p o), ⟨fun _ => (𝓜.hom σ).mem m, within.width⟩, sub, fun o => ⟨?_, ?_, ?_⟩⟩
  · rw [Twigs.graph_push, 𝓜.agree τ σ (k o).1]; exact (𝓜.hom σ).const (k o).1
  · obtain ⟨a, b⟩ := le_inf_iff.1 (k o).2.1
    rw [Twigs.range_push, ← range]
    refine le_inf (by simpa [Tuple.space] using σ.emb.mono a) ?_
    obtain _ | _ := o; exact σ.emb.mono b
    simp only [Option.elim, Frame.D, le_inf_iff, le_iInf_iff] at b ⊢
    refine ⟨⟨σ.emb.mono b.1.1, σ.emb.mono b.1.2⟩, fun x A B g => (range _ (x.elim (fun _ => σ) id)).trans_le (((x.elim (fun _ => σ) id).emb.mono (b.2 (x.elim id fun _ => 𝓜.v.pt) A B g)).trans_eq ?_)⟩
    simp [Frame.box, 𝓜.frame_K, 𝓜.v.subset m, show T ∈ _ from 𝓜.v.subset t, space m (x.elim (fun _ => σ) id), space (T := T) t (x.elim (fun _ => σ) id)]
  refine le_of_eq_of_le ?_ (k o).2.2
  rw [← τ.emb.excess_hom_eq]
  have : (asMap (1 - ∑ o, Twigs.push τ.emb (p o))) = τ.emb.onMap (asMap (1 - ∑ o, p o)) := by
    rw [← map_sum, ← map_one (Twigs.push τ.emb), ← map_sub, asMap, Twigs.onMap_mat]; rfl
  rw [this]
  obtain _ | ⟨⟨⟩⟩ := o <;> simp [-Emb.excess_hom_eq, -inf_of_le_right, kernels, Tuple.space, part, 𝓜.frame_K, 𝓜.v.subset m, show T ∈ _ from 𝓜.v.subset t, space m τ, space (T := T) t τ, 
    𝓜.agree τ σ (h.const i)] <;> rfl

namespace Canonical.Mapping
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] [𝓜.S.Generating] [𝓜.S.Smooth] {Y : Fibre n K} {T : Y.Toric Γ} {W} (f : Canonical.Mapping 𝓜 T W)

abbrev sections : Sections.Mapping G Y := haveI : f.cover.V.Smooth := (𝓜.like f.σ).smooth; f.pulls.mapping

theorem total_eq {𝒰 size} (y : Crossing.Terms 𝓜 𝒰 size) (g i p) :
    Finset.univ.sup (f.sections.covering.parts (𝓜.frame f.σ y.frame) (y.cell.about g) (f.σ.emb (y.rel i)) · p) = f.map p (𝓕.translate g (y.fn i)) := by
  rw [y.translate_fn, Hom.map_sup, SteinbergForms.Frame.K_smul, 𝓜.agree _ f.σ (y.const i), Hom.map_inf]
  have k := 𝓜.frame_K f.σ (𝓜.v.subset y.mem) (.inr (f.φ.pt p)) (y.cell.about g)
  simp only [Sum.elim_inr, id] at k
  rw [map, ← k]
  exact eq_of_forall_ge_iff fun _ => by simp only [Finset.sup_le_iff, Finset.mem_univ, true_imp_iff, Option.forall, Unique.forall_iff, sup_le_iff]; rfl

def toOver {L} (e : 𝓜₀.Extends 𝓜 L) (j : PartialFieldEmb 𝓜₀.v.const K) (h : ∀ {ι : Type} [Finite ι] (X : E₀.Sub ι), j (𝓕₀.const X) = f.j (L.incl X)) : f.sections.Over 𝓜₀.v.toGround :=
  have eq {ι : Type} [Finite ι] {A : Fn₀.Sub ι} (c : 𝓜₀.v.const A) : 𝓜.v.const (e.emb A) ∧ j A = f.σ.emb (e.emb A) := by
    obtain ⟨X, -, rfl⟩ := 𝓜₀.const_eq.le c
    rw [e.emb_const]; exact ⟨𝓜.const_eq.ge (SitedFieldEmbedding.range_self ..), (h X).trans (f.σ.const _).symm⟩
  have s {T} (m : T ∈ 𝓜₀.v.frames) := 𝓜₀.v.subset m
  have mem {T} (m : T ∈ 𝓜₀.v.frames) : e.frame T ∈ 𝓜.v.frames := 𝓜.frames_eq.ge (e.mem (s m))
  let k := 𝓜.hom f.σ
  { emb := j, bound_eq := e.bound_eq, nhd_eq := e.nhd_eq
    frame T := 𝓜.frame f.σ (e.frame T)
    const c := (eq c).2 ▸ k.const (eq c).1
    mem m := k.mem (mem m)
    width_eq m := (e.width_eq (s m)).trans (one_mul _).symm
    sites_eq m := e.sites_eq (s m)
    frame_translate m g := (congrArg _ (e.frame_translate (s m) g)).trans (k.frame_translate (mem m) g)
    frame_move m g := (congrArg _ (e.frame_move (s m) g)).trans (k.frame_move (mem m) g)
    map_space m := (eq (𝓜₀.v.const_space m)).2.trans (congrArg (f.σ.emb ·) (e.space_eq (s m)).symm)
    map_D m m' d a b := by
      rw [(eq (𝓜₀.v.const_D m m' d a b)).2, ← e.D_eq (s m) (s m') d]
      exact k.map_D (mem m) (mem m') (by rwa [e.sites_eq (s m), e.sites_eq (s m')]) ((e.fits_iff (s m)).2 a) ((e.fits_iff (s m')).2 b) }

end Canonical.Mapping
end SteinbergForms
