import Gln.GaussianModel.SteinbergForms.Descent.Transport.Mixing.Main
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.HardSeparating
import Gln.GaussianModel.MaassForms.RemoteFields.Conjugates.Basic
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Maass Filter Topology
open SteinbergRankThree.Constants (Enlargement)
open Nullstellensatz (FlatExt)

variable {L k K F F' : Lin} [World L] [Tensor k] [Tensor K] [Tensor F] [Tensor F'] {I : Type} {𝒰 : Ultrafilter I} {P : Set Site}

theorem exists_hiding [Complete F] [IsRich F] [Complete F'] {f : SitedFieldEmbedding F F'} (flat : FlatExt f) (c : P.Countable) (p : P.Infinite) :
    ∃ (J : Type) (𝒱 : Ultrafilter J) (φ : Emb F' (FieldUltrapower 𝒱 F)), (∀ {ι : Type} [Finite ι] {X : F.Sub ι}, On Pᶜ X → φ (f X) = udiag 𝒱 F X) ∧
      ∀ {ι : Type} [Finite ι] {X : F'.Sub ι}, On P X → On P (φ X) := by
  classical
  obtain ⟨n, inj⟩ := Set.countable_iff_exists_injOn.1 c
  obtain ⟨a, one, mem⟩ : ∃ a : ℕ → Site, a.Injective ∧ ∀ n, a n ∈ P := ⟨_, Subtype.val_injective.comp (p.natEmbedding _).injective, fun _ => Subtype.prop _⟩
  obtain ⟨s, h⟩ := exists_shift (L := F') (j := fun s => if s ∈ P then a (2 * n s) else s) fun s t e => by
    dsimp only at e; split_ifs at e with u v v
    exacts [inj u v (by simpa using one e), (v (e ▸ mem _)).elim, (u (e ▸ mem _)).elim, e]
  obtain ⟨J, 𝒱, _, ⟨m⟩⟩ := Maass.Remote.exists_imitation flat (Set.countable_range fun n => a (2 * n + 1))
    (Set.infinite_range_of_injective fun _ _ e => by simpa using one e)
  have on {ι : Type} [Finite ι] {X : F'.Sub ι} {S} : On S X → On ((fun s => if s ∈ P then a (2 * n s) else s) '' S) (s X) := fun ⟨T, sub, cT, fix⟩ => by
    have := cT.to_subtype
    have o : On T X := ⟨T, le_rfl, cT, fix⟩
    obtain ⟨g, e⟩ := Cardinal.extend_function_of_lt (s := T) ⟨_, h.injective.comp Subtype.val_injective⟩ (Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_mk) ⟨.refl _⟩
    rw [h.eq o fun t m => e ⟨t, m⟩]; exact On.mono (On.image o g) (Set.image_subset_iff.2 fun t m => ⟨t, sub m, (e ⟨t, m⟩).symm⟩)
  have dom {ι : Type} [Finite ι] (X : F'.Sub ι) : On (Set.range fun n => a (2 * n + 1))ᶜ (s X) := On.mono (on (on_univ X)) <| by
    rintro _ ⟨t, -, rfl⟩ ⟨n, e⟩; dsimp only at e; split_ifs at e with u
    exacts [by have := one e; omega, u (e ▸ mem _)]
  refine ⟨J, 𝒱, ⟨.mk' (fun X => m (s X)) (fun _ _ => by rw [Hom.map_inf, m.map_inf (dom _) (dom _)]) (fun g _ => by rw [Hom.map_map, m.map_map g (dom _)])
    fun g _ => by rw [Hom.map_comap, m.map_comap g (dom _)], fun X => (m.rk_eq (dom X)).trans (s.rk_eq X)⟩, fun {_ _ X} o => ?_,
    fun o => On.mono (m.on (dom _) (on o)) (Set.union_subset (Set.range_subset_iff.2 fun _ => mem _) (Set.image_subset_iff.2 fun s u => by simp [u, mem]))⟩
  show m (s (f X)) = _
  rw [h.eq (g := 1) (f.on o) fun t u => (ite_eq_right u).symm, perm_one]
  exact m.const (On.mono o (Set.compl_subset_compl.2 (Set.range_subset_iff.2 fun _ => mem _)))

variable [Integers.Large L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} [Complete k] [IsRich k] [Complete K] [Complete F]
  {𝓔 : Enlargement N k K} {ξ : I → PartialFieldEmb N.field k} {e : SitedFieldEmbedding K (FieldUltrapower 𝒰 k)} (v : IsValues 𝓔 ξ e) {f : SitedFieldEmbedding (FieldUltrapower 𝒰 k) F}
include v

omit [Integers.Large L] [IsRich k] [Complete K] in
theorem IsValues.iterate {J : Type} (𝒱 : Ultrafilter J) :
    IsValues 𝓔 (fun p : J × I => ξ p.2) ((FieldUltraproduct.flatten 𝒱 (fun _ => 𝒰) fun _ _ => k).comp ((udiag 𝒱 _).comp e)) :=
  have h {ι : Type} [Finite ι] (x : I → k.Sub ι) [HasLim x] :
      FieldUltraproduct.flatten 𝒱 (fun _ => 𝒰) (fun _ _ => k) (udiag 𝒱 _ (ulim 𝒰 x)) = ulim _ fun p : J × I => x p.2 := by
    have := HasLim.comp x (Prod.snd : J × I → I)
    rw [← ultralimit_eq_diagonal_iff.2 tendsto_const_nhds]; exact FieldUltraproduct.flatten_ultralimit fun _ => x
  ⟨fun _ => v.point _, fun X => by simp only [SitedFieldEmbedding.comp_apply]; rw [v.diag, h]; exact ultralimit_eq_diagonal_iff.2 tendsto_const_nhds, fun {_ _ A} a => by
    have := HasLim.partialFieldEmb_apply (X := fun _ => A) ξ fun _ => a
    simp only [SitedFieldEmbedding.comp_apply]; rw [v.old a, h]⟩

theorem IsValues.mixes [Laurent.Products k] (sep : HardSubspace₂.Separating (⊤ : Class k)) (flat : FlatExt f) {B} (b : N.field B) (framed : (ofCover N).Framed B) :
    Mixes 𝓔.const (f.comp e) (𝓔.old B) := fun S P o cS cP p d => by
  obtain ⟨J, 𝒱, φ, fix, on⟩ := exists_hiding flat cP p
  have o' : On S B := ⟨S, le_rfl, cS, fun g h => dist_eq_zero.1 (by rw [← 𝓔.old.dist_eq (N.field.perm_mem g b) b, 𝓔.old.map_perm g b, On.fixed o h, dist_self])⟩
  obtain ⟨m⟩ := (v.iterate 𝒱).mixing sep b framed o' cP p cS d
  have rel {ι : Type} [Finite ι] {X : K.Sub ι} {x} (o : On Pᶜ X) (r : m.track.rel (FieldUltraproduct.flatten 𝒱 _ _ (udiag 𝒱 _ (e X))) x) :
      (m.track.through Class.closed_top (((FieldUltraproduct.flatten 𝒱 _ _).toEmb.comp φ).toPartialRankEmbedding ⊤)).rel (f (e X)) x := ⟨trivial, by rwa [← fix (e.on o)] at r⟩
  exact ⟨m.W, m.l, _, m.Z, m.stage, m.large, m.err, fun X => (m.dom _).imp fun _ r => by exact ⟨trivial, r⟩, rel (On.mono o d.subset_compl_left) m.value,
    fun o => rel (𝓔.const.on o) (m.const o), fun c o => (m.priv c ((FieldUltraproduct.flatten 𝒱 _ _).on (on o))).imp fun _ r => ⟨⟨trivial, r.1⟩, r.2⟩⟩

def IsValues.transports [Laurent.Products k] (sep : HardSubspace₂.Separating (Neutral : Class L)) (flat : FlatExt f) : Transports (f.comp e) where
  k := k
  const := 𝓔.const
  plain _ p o := plain_emb (v.isPlain p o) f
  pad X ε pos := by
    obtain ⟨B, t, framed, i, Γ, a, b⟩ := exists_absorbs 𝓔 X (div_pos pos three_pos)
    have s := semistable_const_of_tiles 𝓔 t
    refine ⟨_, Γ, sub_pos.1 s.pos, i, (s.dist_le i a b).trans_eq (by ring), fun g => 𝓔.old.map_perm g t.1 ▸ ?_⟩
    exact v.mixes (SteinbergRankThree.Constants.Small.separating_emb (SteinbergRankThree.Constants.Small.separating_lin (F := constants L) sep) 𝓔.base.toSitedFieldEmbedding.toEmb) flat
      (N.field.perm_mem g t.1) (framed.copy (copious_cover N) g)

end SteinbergForms.Descent.Transport
