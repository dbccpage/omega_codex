import Gln.GaussianModel.MaassForms.RichFields.RichSubfields
import Gln.GaussianModel.MaassForms.RichFields.Point
import Gln.GaussianModel.Foundations.Galois.GeneralPosition.Main

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Equiv GaussianFoundations.Nullstellensatz.Constants
variable {K Ω Ω' : Lin} [Tensor K] [Tensor Ω] [Tensor Ω'] {ι : Type} [Finite ι] {k F : SubField Ω} {k' : SubField Ω'} {X : Ω.Sub ι}

theorem exchangeable_of_dist_turn_perm_lt (h : ∀ g, ∀ ε > 0, ∃ Θ, k Θ ∧ dist (turn Θ X) (perm g X) < ε) : old k X := by
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨g, f⟩ := exists_on_compl c X
  refine baseConstant_of_on_of_follows c o ((follows_closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_))
  obtain ⟨Θ, m, d⟩ := h g⁻¹ ε p
  rw [← (perm g).dist_eq, Galois.map_turn, perm_perm_inv, dist_comm] at d
  exact ⟨_, follows_turn (k.perm_mem g m) f, d⟩

noncomputable def turnEmb {Θ : Ω.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) : Emb Ω Ω :=
  ⟨(Nullstellensatz.Correction.exists_turn p).choose, fun {ι} _ X => by
    have a := p.along ι
    rw [show packBase Θ = ⊤ from rk_eq_card.1 (by simp [p.rk_base])] at a
    rw [← (Nullstellensatz.Correction.exists_turn p).choose_spec, ← a.rk_unpack, turn, a.unpack_pack]; simp⟩

theorem turnEmb_apply {Θ : Ω.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) : turnEmb p X = turn Θ X :=
  ((Nullstellensatz.Correction.exists_turn p).choose_spec X).symm

theorem turnEmb_of_indep {Θ : Ω.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) (i : Indep X Θ) : turnEmb p X = X := (turnEmb_apply p).trans (p.pack_left i)

end Maass

namespace GaussianFoundations.Galois.SubField.Rich
open Maass Lin.Sub Equiv
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {ι : Type} [Finite ι] {k F : SubField Ω} {k' : SubField Ω'} {X : Ω.Sub ι} (h : k.Rich)
include h

theorem exists_swap_family {α : Type} [Finite α] {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, Ω.Sub (ι a)} (x : ∀ a, old k (X a)) (g : Perm Site)
    {R : Set Site} (c : R.Countable) (f : ∀ s ∈ R, g s = s) {ε : ℝ} (e : 0 < ε) :
    ∃ Θ, k Θ ∧ On Rᶜ Θ ∧ IsPacking Θ ∧ ∀ a, dist (turn Θ (X a)) (perm g (X a)) < ε := by
  have := Fintype.ofFinite α
  obtain ⟨Θ, m, o, p, d⟩ := swaps_baseConstants h.swaps g R c f ((old k).sigma x) ε e
  refine ⟨Θ, m, o, p, fun a => lt_of_le_of_lt ?_ d⟩
  simp only [← turnEmb_apply p, Lax.map_sigma, dist_sigma]
  apply Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ a)

theorem constantElement_iff_exists_packing : old k X ↔ ∀ g, ∀ ε > 0, ∃ Θ, k Θ ∧ IsPacking Θ ∧ dist (turn Θ X) (perm g X) < ε :=
  ⟨fun x g ε e => (swaps_baseConstants h.swaps g ∅ (by simp) (by simp) x ε e).imp fun _ t => ⟨t.1, t.2.2⟩,
    fun t => exchangeable_of_dist_turn_perm_lt fun g ε e => (t g ε e).imp fun _ t => ⟨t.1, t.2.2⟩⟩

theorem compatible_with_map (σ : PartialFieldEmb F Ω') (l : k ≤ F) (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, k X → k' (σ X)) (f : F X) (x : old k X) : old k' (σ X) :=
  exchangeable_of_dist_turn_perm_lt fun g ε e => by
    obtain ⟨Θ, t, -, d⟩ := h.constantElement_iff_exists_packing.1 x g ε e
    refine ⟨_, m t, ?_⟩
    obtain ⟨X, rfl⟩ := F.exists_incl f; obtain ⟨Θ, rfl⟩ := F.exists_incl (l t)
    simpa only [← σ.toFEmb_apply, ← Galois.map_turn, ← SitedFieldEmbedding.map_perm, Emb.dist_eq] using d

theorem value_mem_overfield {y : Maass.PPoint F Ω'} {σ : PartialFieldEmb k Ω'} (ext : y.Extends σ) (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, k X → k' (σ X))
    (f : F X) (x : old k X) : old k' (y X) := exchangeable_of_dist_turn_perm_lt fun g ε e => by
  obtain ⟨Θ, t, p, d⟩ := h.constantElement_iff_exists_packing.1 x g ε e
  have q : IsPacking (σ Θ) := by obtain ⟨Θ, rfl⟩ := k.exists_incl t; exact (isPacking_of_emb k.incl p).hom σ.toSitedFieldEmbedding.toHom
  have a : σ (packAlong ι Θ) = packAlong ι (σ Θ) := by
    obtain ⟨Θ, rfl⟩ := k.exists_incl t; rw [← Hom.map_packAlong, ← σ.toFEmb_apply, Hom.map_packAlong, σ.toFEmb_apply]
  have : turn (σ Θ) (y X) = y (turn Θ X) := eq_of_le_of_rk_le (by
    have := ext.relImage_le (k.packAlong (κ := ι) t) (F.left f)
      (by simp [(p.along ι).map_fst, show packBase Θ = ⊤ from rk_eq_card.1 (by simp [p.rk_base])])
    simpa only [a, y.map_left f, turn, pack, relImage, inf_comm] using this) (by
    rw [y.rk_eq (X := turn Θ X) (F.pack (F.packAlong (ext.le t)) (F.left f)), ← turnEmb_apply p, ← turnEmb_apply q]; simp [y.rk_eq f])
  refine ⟨_, m t, lt_of_le_of_lt ?_ d⟩
  rw [this, ← y.map_perm g f]; exact y.dist_le (F.pack (F.packAlong (ext.le t)) (F.left f)) (F.perm_mem g f)

theorem exchangeable_image_iff [Complete Ω] (σ : SitedFieldEmbedding Ω Ω') : old (k.image σ) (σ X) ↔ old k X := by
  refine ⟨fun x => exchangeable_of_dist_turn_perm_lt fun g ε e => ?_, h.compatible_with_map (σ.toPartialFieldEmb ⊤) le_top (fun _ _ X x => ⟨X, x, rfl⟩) trivial⟩
  obtain ⟨_, ⟨Θ, t, rfl⟩, -, d⟩ := (h.image σ).constantElement_iff_exists_packing.1 x g ε e
  exact ⟨Θ, t, by simpa only [← Galois.map_turn, ← SitedFieldEmbedding.map_perm, Emb.dist_eq] using d⟩

theorem range [Complete Ω] (σ : PartialFieldEmb k Ω') : σ.range.Rich := by
  have := h.isRich_lin
  convert σ.toSitedFieldEmbedding.rich_range
  ext ι _ Y; rw [σ.range_apply, SitedFieldEmbedding.range_apply]
  exact ⟨fun ⟨X, x, e⟩ => (k.exists_incl x).imp fun _ z => by simp [z, e], fun ⟨X, e⟩ => ⟨_, k.incl_mem X, e⟩⟩

end GaussianFoundations.Galois.SubField.Rich
