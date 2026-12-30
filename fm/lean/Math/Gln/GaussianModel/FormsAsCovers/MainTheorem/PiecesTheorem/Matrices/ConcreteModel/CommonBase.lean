import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.BigPoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.FactorFlows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Models

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology Powers FormsAsCovers.Near Prime.Yoneda
open FormsAsCovers.Cover.ClassField (sqMap)
open OpHom (ofFEmb)
open scoped Grand.Volume

section
variable {L : Lin} [World L] [Arith L] {F F' : CoverField L} (le : F.field ≤ F'.field) (𝓣 : F.Two) {𝓤 : F'.Two} {d : ℕ}

include 𝓣 in
theorem tilt_sqMap (𝓤 : F'.Two) (X : Sys F.Sq) : F'.sqSizes.tilt (sysMap (sqMap le) X) 1 = F.sqSizes.tilt X 1 := by
  rw [tilt_sum 𝓣, tilt_sum 𝓤]; exact congrArg₂ _ (tilt_of_sight (Closed.sight_finer le _) X) (tilt_of_sight (Closed.sight_finer le _) X)

namespace Source.Holds
variable {W : Source d} (H : W.Holds 𝓤)

def restrict : W.Holds 𝓣 :=
  have const {ι : Type} [Finite ι] {A : F.Sq.Sub ι} : F.sqConsts A → F'.sqConsts (sqMap le A) := Closed.finer_const le
  { emb := H.emb.comp (sqMap le), exp := H.exp
    const A := (H.const A).trans ⟨by rintro ⟨_, ⟨C, -, rfl⟩, rfl⟩; exact ⟨_, F.sqConst.range_self C, congrArg (H.emb ·) (Total.sqMap_const le C)⟩, fun ⟨_, m, e⟩ => ⟨_, const m, e⟩⟩
    tiny {δ R} z := by
      rintro ⟨X, _, ⟨Q, A, q, r, o, rfl⟩, s, ov, small⟩
      convert H.tiny (R := ofFEmb (sqMap le) '' R) z ⟨sysMap (sqMap le) X, _, ⟨_, _, const_emb const q, map_mul (sysMap (sqMap le)) _ _ ▸ rep_emb const r,
        Finset.mem_image.2 ⟨1, o, map_one _⟩, rfl⟩, by simpa only [Finset.coe_image] using Set.image_mono s, Total.over_sqMap le ov, (tilt_sqMap le 𝓣 𝓤 X).trans_le small⟩ using 2
      rw [Set.image_image]; exact Set.image_congr fun _ _ => Op.graph_inj.1 (by simp)
    mono {r a} k := by
      convert H.mono (r := r) (a := fun i => Auto.hom (sqMap le).toHom (a i)) fun h m => by
        have := Total.agree_sqMap le k m
        simp only [InvertibleMatrixClass.emb_matrixClass] at this; exact this.trans (Total.agree_sqUnits le 𝓣 𝓤 r m)
      exact Op.graph_inj.1 (by simp [Auto.val_hom]) }

@[simp] theorem half_restrict : (H.restrict le 𝓣).half = H.half := rfl

end Source.Holds

theorem Prime.Yoneda.baseConstsEmbedding_restrict {P P' : Type} {d' : ℕ} [FormsAsCovers.Graph.Meets d P] [Limit.Divisors P'] {X : Model P' d'} (Y : X.Over) {W : Counted P} (H : W.Holds 𝓤) {A : W.Atlas} {pull}
    (f : A.model.Lower X pull) : baseConstsEmbedding Y (marked (H.restrict le 𝓣)) f = baseConstsEmbedding Y (marked H) f :=
  DFunLike.ext _ _ fun a => congrArg (Y.change.j <| f.change.j ·) <| (Variety.emb W.K (Op W.Ω)).injective <| (Source.Holds.emb_consts ..).trans <| .trans (Op.graph_inj.1 <| by
    have e (F : CoverField L) (x) : (Variety.emb (Op F.sqConsts.lin) (Op F.Sq) x).graph = F.sqConsts.incl x.graph := graph_ofFEmb ..
    simp [e, Total.sqMap_const, Source.Holds.restrict]) (H.emb_consts _).symm

end

namespace Main
variable {G : Given} (X : Scene G)

abbrev Scene.base := X.T.toBase X.target.square.full

abbrev Scene.holds : X.base.counted.Holds X.surface.two := X.target.square.full.holds

theorem Scene.eventually_isBase {ι : Type} [Countable ι] {F : ι → CoverField X.L} (le : ∀ j, (F j).field ≤ X.surface.F.field) {𝓣 : ∀ j, (F j).Two} {Y : ∀ j, Set (Op (F j).lin)}
    (B : ∀ j, Diagonal.Base (𝓣 j) (Y j)) : ∀ᶠ A in X.base.counted.aligned, ∀ j, letI H := marked (W := X.base.counted) (X.holds.restrict (le j) (𝓣 j))
      Prime.Yoneda.IsBase H (B j) A ∧ ∀ ρ, (∀ i, 0 < ρ i) → Prime.Yoneda.IsBase (H.flow ρ) (B j) A := by
  classical
  refine ⟨fun _ => Finset.univ.image X.holds.half,
    (eventually_countable_forall.2 fun j => (eventually_suits _ (B j) (scales_self (W := X.base.counted) (X.holds.restrict (le j) (𝓣 j)))).and <| eventually_countable_forall.2
      fun ρ => eventually_imp_distrib_left.2 fun p => eventually_suits _ (B j) (scales_flow (W := X.base.counted) (X.holds.restrict (le j) (𝓣 j)) (ρ := ρ) p)).mono fun A s h j => ?_⟩
  have m (j) := h 0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have base := Prime.Yoneda.IsBase.mk (s j).1 ⟨0, m⟩ (vol_poles (marked X.holds) m (vol_box X.target.square.full))
  exact ⟨base, fun ρ p => base.scaled (scales_flow _ p) ((s j).2 ρ p)⟩

def Choices.lower (C : Choices G) : C.total.Lower C.top (· ∘ C.place 0) :=
  (((((((C.atlases.above.over.hom 0).lower.trans C.square.toLine.lower).trans (Model.toLine _).lower).trans (Model.toLine _).lower).trans (Model.toLine _).lower).trans
    (Model.toLine _).lower).trans (Model.toLine _).lower).trans C.two.line.line.finalBaseChange.toModel.lower

theorem eventually_lower {p : ∀ C : Choices G, C.base.counted.Atlas → Prop} (h : ∀ C : Choices G, ∃ A : C.base.counted.Atlas, ∀ atlases, p { C with atlases } A) :
    ∀ᶠ C in choices G, ∃ A, p C A ∧ Nonempty (A.model.Lower C.top (C.base.pull · ∘ C.place 0)) := by
  refine eventually_choices.2 fun X => .of_forall fun k => .of_forall fun o => .of_forall fun N => .of_forall fun ε T => .of_forall fun S => .of_forall fun η => .of_forall fun κ K B => ?_
  obtain n | ⟨⟨Z⟩⟩ := isEmpty_or_nonempty (Atlases X)
  · exact .of_forall fun _ => .of_forall fun _ a s => n.elim ⟨_, _, a, s⟩
  obtain ⟨A, h⟩ := h ⟨X, k, o, N, ε, T, η, κ, S, K, B, Z⟩
  exact (X.base.eventually_hom A).mono fun _ ⟨f, _⟩ => .of_forall fun _ a s => ⟨A, h _, ⟨f.lower.trans (Choices.lower ⟨X, k, o, N, ε, T, η, κ, S, K, B, _, _, a, s⟩)⟩⟩

end FormsAsCovers.Summit.Main
