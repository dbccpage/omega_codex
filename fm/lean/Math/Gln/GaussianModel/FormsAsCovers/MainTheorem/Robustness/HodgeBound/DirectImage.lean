import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.AmpleMass
import Gln.GaussianModel.FormsAsCovers.Period.Local.InverseOfDirectImage

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language FormsAsCovers.Tests Transport Grand Grand.GradedComplexes
open FormsAsCovers.Tests.Cox (IsomorphismClass ob ob_eq_ob_iff_nonempty_iso)
open FormsAsCovers.Period.Local (image Sends)

variable {G B S G' B' S' : Type} [AddCommGroup G] [Module ℝ G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r}
  {R : Type} [Ring R] [BigLength R] {A : Rich 𝔸} (f : AxesMap 𝔸' 𝔸) (k : IsAmple A (f.deg 𝔸'.h))

def pulledAxes : Axes 𝒜 r := k.axesOf (f.ring <| 𝔸'.x ·) (fun i => f.mem _ _ (𝔸'.mem i)) f.central

instance : Same 𝔸 (pulledAxes f k) := IsAmple.same (𝔸' := pulledAxes f k) k f.noZero

abbrev pulledHom : Axes.Hom 𝔸' (pulledAxes f k) := ⟨f.deg, f.ring, f.mem, rfl, fun _ => rfl⟩

abbrev direct : 𝔸.Mod R ⥤ 𝔸'.Mod R := switch (pulledAxes f k) ⋙ image (pulledHom f k)

variable (E : 𝔸.Mod R)

theorem hl_directImage (a) : ((direct f k).obj E).obj.hl a = E.obj.hl (f.deg a) := funext fun _ => ((pulledHom f k).cohomologyLength_push₂ ..).trans (Same.homologyLength_large_obj ..)

theorem size_direct (h) : Transport.size h ((direct f k).obj E) = Transport.size (f.deg h) E := by simp only [size_eq_sum, Mods.row, hl_directImage, map_nsmul]

def directModel {K} (i : E.obj ≅ (𝔸.Q R).obj K) : ((direct f k).obj E).obj ≅ (𝔸'.Q R).obj ((((pulledHom f k).res R).mapHomologicalComplex _).obj K) :=
  ((pulledHom f k).model R).on ((Same.model (pulledAxes f k)).on i)

def directOf {M} (i : E.obj ≅ (𝔸.of R).obj M) : ((direct f k).obj E).obj ≅ (𝔸'.of R).obj (M.restrict f.deg f.ring f.mem) :=
  ((pulledHom f k).push R).mapIso ((Same.model (pulledAxes f k)).on i) ≪≫ ((pulledHom f k).pushOf R).app M

open Language.Thick (coh) in
theorem coh_direct (j) : Nonempty (coh j ((direct f k).obj E) ≅ (coh j E).restrict f.deg f.ring f.mem) := by
  obtain ⟨K, i, u, v⟩ := Same.exists_model (pulledAxes f k) E.obj
  have e₁ := Functor.mapIso _ (directModel f k E i) ≪≫ (rowsIso (fun _ => (pulledHom f k).saturated_res_iff.2 (v _)) j).symm
  have e₂ := (K.sc j).mapHomologyIso ((pulledHom f k).res R)
  have e₃ := rowsIso u j ≪≫ Functor.mapIso _ i.symm
  refine ⟨Axes.Hom.isoMk' (fun a => ObjectProperty.isoMk _ ((GrMod.eval 𝒜' _ a).mapIso e₁ ≪≫ (GenericFibreTheory.Rational.toQuot R).mapIso ((GrMod.eval 𝒜' _ a).mapIso e₂) ≪≫
    (GrMod.eval 𝒜 _ (f.deg a)).mapIso e₃)) fun a b x m => ObjectProperty.hom_ext _ ?_⟩
  have c := e₂.hom.comm a b x
  erw [GrMod.restrict_act _ _ f.mem _ m] at c ⊢
  replace c := (GenericFibreTheory.Rational.toQuot R).congr_map c
  rw [Functor.map_comp, Functor.map_comp] at c
  first
  | exact (CommSq.vert_comp ⟨e₁.hom.comm a b x⟩ (.vert_comp ⟨c⟩ ⟨e₃.hom.comm ..⟩)).w
  | exact (CommSq.horiz_comp ⟨(e₁.hom.comm a b x).symm⟩ (.horiz_comp ⟨c.symm⟩ ⟨(e₃.hom.comm ..).symm⟩)).w

theorem twist_direct [Module ℝ G'] (g) : (ob ((direct f k).obj E)).twist g = ob ((direct f k).obj ((Mods.tw (f.deg g)).obj E)) :=
  (Period.Local.twist_image g).trans (ob_eq_ob_iff_nonempty_iso.2 ⟨(Period.Local.image _).mapIso (switchTw ..)⟩)

variable {E} {y : Form 𝒜'} {z : Form 𝒜} (deg : f.deg y.g = z.g) (ring : f.ring y.x = z.x)
include deg ring

theorem kills_direct (h : Kills z (𝟙 E.obj)) : Kills y (𝟙 ((direct f k).obj E).obj) := Sends.kills (φ := pulledHom f k) ⟨deg, ring⟩ (Summit.Hecke.kills_switch h)

theorem nil_direct (h : Nil z E.obj) : Nil y ((direct f k).obj E).obj :=
  Sends.nil (φ := pulledHom f k) ⟨deg, ring⟩ (nil_iff.2 ((nil_iff.1 h).imp fun _ => Summit.Hecke.kills_switch))

end FormsAsCovers.Summit.Robustness
