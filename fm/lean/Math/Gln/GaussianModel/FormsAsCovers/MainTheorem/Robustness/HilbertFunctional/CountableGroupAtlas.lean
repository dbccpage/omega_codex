import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.TranslationDirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.TranslatedComplex

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit
open Grand Grand.Limit FormsAsCovers.Graph Filter NumberField

theorem Counted.eventually_faster {P : Type} {d : ℕ} [Meets d P] {W : Counted P} {Φ : W.Atlas → Prop} (h : ∀ᶠ A in W.models, Φ A) :
    ∀ᶠ A in W.models, ∀ {φ} (mono : StrictMono φ), Φ (A.reindexAtlas mono) := by
  obtain ⟨S, sub, count, le⟩ := mem_countableGenerate_iff.1 h
  refine mem_countableGenerate_iff.2 ⟨S, sub, count, fun A k φ mono => le fun s m => ?_⟩
  specialize k s m
  obtain ⟨D, rfl⟩ := sub m
  exact ⟨fun _ ψ i => (k.units _ ψ i).imp fun n => (A.mono (mono.id_le n) ·), fun _ => k.first _, fun l => k.later (mono l)⟩

namespace Total
open GaussianFoundations (Lin World)
open FormsAsCovers.Cover.Model

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S) (A : T.counted.Atlas) {φ : ℕ → ℕ} (mono : StrictMono φ) (g : Special n)

def EventuallyMapsCharts : Prop := ∀ᶠ k in atTop, (T.symmetry g).Maps (A.piece k) ((A.reindexAtlas mono).piece k)

theorem eventually_eventuallyMapsCharts {G : Set (Special n)} (count : G.Countable) : ∀ᶠ A in T.counted.models, ∃ φ, ∃ mono : StrictMono φ, ∀ g ∈ G, T.EventuallyMapsCharts A mono g := by
  obtain ⟨g, sub⟩ := Set.countable_iff_exists_subset_range.1 count
  refine (eventually_countable_forall.2 fun j => Counted.eventually_symmetric (W := T.counted) (T.symmetry (g j))).mono fun A h => ?_
  obtain ⟨φ, mono, k⟩ := extraction_forall_of_eventually fun m => (Set.finite_Iic m).eventually_all.2 fun j _ => h j m
  exact ⟨φ, mono, fun _ m => (sub m).elim fun j e => e ▸ (eventually_ge_atTop j).mono fun m => k m j⟩

namespace EventuallyMapsCharts
variable {T A mono g} (h : T.EventuallyMapsCharts A mono g)
include h

theorem exists_hom : ∃ f : A.model.EventualHom (A.reindexAtlas mono).model (· ∘ (g⁻¹ • ·)), (∀ᶠ k in atTop, f.change k = (T.symmetry g).change) ∧ ∀ k a, (f.change k).j a = a := by
  have this (k) : ∃ (c : Change A.model.k A.model.F A.model.k A.model.F) (f : A.model.E k →+ (A.reindexAtlas mono).model.E k),
      (A.model.chart k).Maps ((A.reindexAtlas mono).model.chart k) c.hom f ∧ (∀ a, c.j a = a) ∧ ((T.symmetry g).Maps (A.piece k) ((A.reindexAtlas mono).piece k) →
        c = (T.symmetry g).change ∧ ∀ ψ, ((A.reindexAtlas mono).model.val k · (f ψ)) = (A.model.val k · ψ) ∘ (g⁻¹ • ·)) := by
    by_cases m : (T.symmetry g).Maps (A.piece k) ((A.reindexAtlas mono).piece k)
    · exact ⟨_, m.exp, m.chart, fun a => GaussianFoundations.Laurent.OpHom.injective _ (((T.symmetry g).change.const a).symm.trans <|
        (T.source.scalars.adjoins.tower a).subst (motive := fun x => (T.symmetry g).change.hom x = x) <| ((T.symmetry g).change_emb _).trans
          (congrArg _ (GaussianFoundations.Laurent.Op.graph_inj.1 ((GaussianFoundations.Laurent.graph_ofFEmb ..).trans (T.acts.const g ((Grand.Volume.const_iff T.source.k).2 ⟨a, rfl⟩)))))),
        fun _ => ⟨rfl, fun ψ => funext fun p => by simpa only [smul_inv_smul] using! T.val_symmetry g (g⁻¹ • p) ψ.1⟩⟩
    · exact ⟨_, _, (A.toSubsequenceAtlas mono).maps k, fun _ => rfl, (absurd · m)⟩
  choose c f maps const late using this
  exact ⟨⟨⟨fun _ => .inl ⟨_, fun _ => rfl⟩, T.moves.convex _⟩, c, f, maps, Nat.hyperfilter_le_atTop (Eventually.mono h fun k m => (late k m).2),
    (T.moves.bound g⁻¹).imp fun _ => .imp_right fun l p => (l p).2⟩, Eventually.mono h fun k m => (late k m).1, const⟩

def hom : A.model.EventualHom (A.reindexAtlas mono).model (· ∘ (g⁻¹ • ·)) := h.exists_hom.choose

theorem change_hom : ∀ᶠ k in atTop, h.hom.change k = (T.symmetry g).change := h.exists_hom.choose_spec.1

theorem const_hom : ∀ k a, (h.hom.change k).j a = a := h.exists_hom.choose_spec.2

def shift : Model.Shift A.model.self (A.reindexAtlas mono).model.self (g⁻¹ • ·) :=
  h.hom.shift (A.reindexAtlas mono).model.self A.model.self.change
    ⟨(h.hom.change · |>.hom), fun k a => ((h.hom.change k).const a).trans (congrArg _ (h.const_hom k a)), fun _ _ => rfl⟩

def line : Model.Shift A.model.line.self (A.reindexAtlas mono).model.line.self (Prod.map (g⁻¹ • ·) id) :=
  h.hom.line.shift (A.reindexAtlas mono).model.line.self A.model.line.self.change ⟨(h.hom.line.change · |>.hom), fun k a => ((h.hom.line.change k).const a).trans
    (congrArg _ (by simpa [Model.EventualHom.line] using! h.const_hom k a)), fun _ _ => rfl⟩

end EventuallyMapsCharts
end FormsAsCovers.Summit.Total
