import Gln.GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.Main
import Gln.GaussianModel.FormsAsCovers.ShearedStability.MapToLine

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent RamanujanBound.Axes

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ : Stability D} {up : D ⥤ D} [up.CommShift ℤ] [up.IsTriangulated] {β κ : ℝ}

theorem Curve.isGentle (L : Curve D) (h : Slight σ L.up.obj κ) (l : β ∈ Ioc 0 1) (p : κ ∈ Icc 0 (1 / 3)) (k : 4 * κ < 1 - cos (β / 4)) :
    Good.IsGentle σ L.up β :=
  have t := h.turns ⟨by linarith [l.1], by linarith [l.2, two_le_pi]⟩ p k
  ⟨l, fun _ _ b => (Curve.below_up t (by linarith [l.2]) b).mono, t.above,
    fun X => (h.mass_le X).trans (mul_le_mul_of_nonneg_right (by linarith [p.2]) (by simp))⟩

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} (R : Type) [Ring R] [BigLength R] (L : 𝔸.Line)

theorem isCentral_sec (x : Subring.center B) (g : G) : IsCentral (tw 𝔸 R g) (sec x g) where
  comm f := natural_sec x g f
  map E := ObjectProperty.hom_ext _ <| (cancel_mono ((𝔸.twistAdd R g g _ rfl).hom.app E.obj)).1 <|
    (𝔸.twist_map_toTwist R x E.obj rfl).trans (𝔸.toTwist_twist R x E.obj rfl).symm
  shift E := by
    let i := (isFin (𝔸.Large R)).ι.commShiftIso (1 : ℤ)
    refine ⟨ObjectProperty.homMk (i.hom.app ((tw 𝔸 R g).obj E) ≫ ((𝔸.twist R g).commShiftIso (1 : ℤ)).inv.app E.obj ≫ (𝔸.twist R g).map (i.inv.app E)),
      ObjectProperty.hom_ext _ ((i.hom.naturality_assoc (sec x g E) _).trans ?_)⟩
    exact (i.hom.app E ≫= ((Category.assoc ..).symm.trans (((Large.times_shift (E := E.obj) (x := x) (g := g) 1).symm =≫ _).trans
      (times_comm x g (i.inv.app E)).symm))).trans (i.hom_inv_id_app_assoc E _)

set_option backward.isDefEq.respectTransparency false in
theorem isPencil_sec : IsPencil (tw 𝔸 R L.deg) (sec L.x L.deg) (sec L.y L.deg) := by
  refine ⟨isCentral_sec .., isCentral_sec .., fun E => ?_⟩
  have t : IsTri (biprod.lift (times L.x L.deg E.obj) (times L.y L.deg E.obj)) (biprod.desc (times L.y L.deg _) (-times L.x L.deg _)) := by
    refine (𝔸.isTri_pair E.obj L.x_mem L.y_mem L.noZero (zero_add L.deg) rfl).of_iso ((𝔸.twistZero R).app E.obj) (.refl _)
      ((𝔸.twistAdd R L.deg L.deg _ rfl).app E.obj).symm (by apply biprod.hom_ext <;> simp [Descent.times, toTwist_eq]) ?_
    rw [Iso.symm_hom, Iso.comp_inv_eq]
    apply biprod.hom_ext' <;> simp [toTwist_twist]
  let F := (isFin (𝔸.Large R)).ι
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  refine (isTri_map_iff F).1 (t.of_iso (.refl _) (F.mapBiprod ((tw 𝔸 R L.deg).obj E) ((tw 𝔸 R L.deg).obj E)).symm (.refl _) ?_ ?_)
  · exact (biprod.lift_mapBiprod F _ _ (sec L.x L.deg E) (sec L.y L.deg E)).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (biprod.mapBiprod_inv_map_desc F _ _ (sec L.y L.deg ((tw 𝔸 R L.deg).obj E)) (-sec L.x L.deg _)).symm

abbrev curve : Curve (𝔸.Mod R) where
  up := tw 𝔸 R L.deg
  x := sec L.x L.deg
  y := sec L.y L.deg
  section_x := ⟨(point R L).comm, (point R L).koszul⟩
  section_y := let M : 𝔸.Line := ⟨L.deg, L.y, L.x, L.y_mem, L.x_mem, Set.pair_comm .. ▸ L.noZero⟩; ⟨(point R M).comm, (point R M).koszul⟩
  koszul E := ((isPencil_sec R L).tri E).isExt

end FormsAsCovers.Shear
