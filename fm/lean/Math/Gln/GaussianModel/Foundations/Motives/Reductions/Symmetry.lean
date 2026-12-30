import Gln.GaussianModel.Foundations.Motives.Reductions.ConstantMaps
import Gln.GaussianModel.Foundations.Motives.Reductions.Automorphisms
import Gln.GaussianModel.Foundations.Motives.Reductions.LocalVolume

noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places Local
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {ι : Type} [Finite ι] (v : L.Place) (a : ℝ) (τ : Aut L)

namespace Aut

def onLoc : Aut L →* (Loc v a).Map Unit Unit :=
  ⟨⟨fun τ => mapAt v a τ.1.1, PHom.onMap_one _⟩, fun σ τ => PHom.onMap_comp _ (neutral σ) (neutral τ)⟩

def locEmb : Emb (Loc v a) (Loc v a) := ⟨diagHom ((onLoc v a).toHomUnits τ), fun {ι} _ X =>
  have h (u) (X : (Loc v a).Sub ι) : rk (diagHom u X) ≤ rk X := by rw [diagHom_eq]; apply Lin.Map.rk_image_le
  (h _ X).antisymm (le_of_eq_of_le (by rw [← diagHom_mul, inv_mul_cancel, diagHom_one]) (h ((onLoc v a).toHomUnits τ)⁻¹ _))⟩

@[simp] theorem locEmb_unit (Z : (Loc v a).Sub Unit) : locEmb v a τ Z = τ • Z := (diagHom_eq ..).trans (by rw [diagMap_unit]; rfl)

@[simp] theorem locEmb_redAt (X : L.Sub ι) : locEmb v a τ (redAt v a X) = redAt v a (emb τ X) := by
  refine eq_of_le_of_rk_le ((diagHom_eq ..).trans_le ?_) (by simp)
  have n := neutral τ
  rw [emb_eq]; convert mapAt_redAt (v := v) (a := a) (hasMap_diagMap (ι := ι) n) X
  rw [mapAt, diagMap, diagMap, PHom.onMap_comp _ (.ofMat _) (n.right.comp (.ofMat _)), PHom.onMap_comp _ n.right (.ofMat _), PHom.onMap_right _ n,
    PHom.onMap_ofMat, PHom.onMap_ofMat]; rfl

theorem smul_imAt (F : L.Sheaf Unit) : τ • imAt v a F = imAt v a (onSheaf τ F) := by
  have h (τ : Aut L) (F : L.Sheaf Unit) : τ • imAt v a F ≤ imAt v a (onSheaf τ F) := by
    rw [onSheaf_eq]
    refine Local.image_le (imAt v a) ((Lax.mono _ inf_le_left).trans_eq ?_) ?_ (graph_inf_le _ F)
    · rw [graph_sheafMap, diagMap_unit, imAt_sheaf _ _ (Neutral.bdl (neutral τ)), graph_mapAt (neutral τ)]
    · rw [← imAt_map, map_inf_comap, Lin.Map.graph_total, top_inf_eq]
  exact (h τ F).antisymm ((loc_smul_le τ⁻¹).1 ((h ..).trans_eq (by simp)))

@[simp] theorem locVol_emb (t : ι → ℝ) (X : L.Sub ι) : locVol v t (emb τ X) = locVol v t X := by
  obtain ⟨N, p, m⟩ := exists_range t t
  simp only [locVol_eq _ (by positivity) fun i => (m i).1]
  rw [← (locEmb v _ τ).rk_eq (redAt v _ X ⊓ _), Hom.map_inf]; simp

end Aut

variable {a} {s b : ℝ} (h : IsLayer a s b)

theorem Aut.smul_liftAt (Y : (Loc v b).Sub Unit) : τ • liftAt v h Y = liftAt v h (τ • Y) := by
  obtain ⟨Z, rfl⟩ := layerAt_surjective v h Y; simp [Aut.smul_layerAt, liftAt_layerAt]

theorem perm_liftAt (g) (Y : (Loc v b).Sub ι) : perm g (liftAt v h Y) = liftAt v h (perm g Y) := by
  obtain ⟨Z, rfl⟩ := layerAt_surjective v h Y; simp [← layerAt_perm, liftAt_layerAt]

end GaussianFoundations.Motives
