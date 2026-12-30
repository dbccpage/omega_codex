import Gln.GaussianModel.Foundations.Motives.Reductions.Layer

noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

theorem Local.image_le {K K' : Lin} (φ : Lax K K') {R : K.Sub (ι ⊕ κ)} {f : K'.Map ι κ} {X : K.Sub ι} {Y : K.Sub κ} (g : φ R ≤ f.graph)
    (x : φ X ≤ (φ R).map .fst) (y : R ≤ Y.comap .snd) : f.image (φ X) ≤ φ Y := fun _ h => by
  obtain ⟨u, k, rfl⟩ := Lin.Map.mem_image.1 h
  obtain ⟨z, m, rfl⟩ := x k
  simpa [Lin.Map.mem_graph.1 (g m)] using φ.le_comap y m

theorem Local.graph_inf_le (f : L.Map ι κ) (X : L.Sub ι) : f.graph ⊓ X.comap .fst ≤ (f.image X).comap .snd := fun z m =>
  Lin.Map.mem_image.2 ⟨_, mem_comap.1 m.2, by simpa using Lin.Map.mem_graph.1 m.1⟩

variable [World L] [Sheaves L] [Places L] [Locals L] (v : L.Place) (a : ℝ) {s b : ℝ} {S : Set Site}

def mapAt (f : L.Map ι κ) : (Loc v a).Map ι κ := (redConst v a).onMap f

variable {v a} {f : L.Map ι κ}

theorem graph_mapAt (n : Neutral.HasMap f) : (mapAt v a f).graph = redAt v a f.graph := PHom.graph_onMap _ n

theorem mapAt_redAt (n : Neutral.HasMap f) (X : L.Sub ι) : (mapAt v a f).image (redAt v a X) ≤ redAt v a (f.image X) := by
  refine Local.image_le (redAt v a).toLax (graph_mapAt (v := v) n ▸ Lax.mono _ inf_le_left) ?_ (Local.graph_inf_le f X)
  rw [(keeps_redAt .fst n).inf_comap (by simp), map_inf_comap, ← graph_mapAt n]; simp

theorem mapAt_twistAt (n : Neutral.HasMap f) (t) : (mapAt v a f).image ((twistAt v a t).pow ι) ≤ (twistAt v a t).pow κ := by
  suffices ((mapAt v a f).graph ⊓ (twistAt v a t).pow _).map .fst = (twistAt v a t).pow ι from
    Local.image_le (Hom.id _).toLax (R := (mapAt v a f).graph ⊓ (twistAt v a t).pow _) inf_le_left this.ge (inf_le_right.trans (pow_le_comap ..))
  refine eq_of_le_of_rk_le (map_le_iff.2 (inf_le_right.trans (pow_le_comap ..))) ?_
  rw [rk_map_eq, graph_mapAt n, rk_redAt_inf_twistAt, Reduction.rk_graph (u := f) fun _ _ => Lin.Map.rel_graph, rk_pow, mul_comm]
  intro z m e
  have := Lin.Map.mem_graph.1 m.1
  simp_all [funext_iff, eq_comm]

theorem mapAt_layerAt (n : Neutral.HasMap f) (h : IsLayer a s b) (Z : (Loc v a).Sub ι) :
    (mapAt v b f).image (layerAt v h Z) ≤ layerAt v h ((mapAt v a f).image Z) := by
  refine Local.image_le (layerAt v h) (R := (mapAt v a f).graph ⊓ (Z ⊓ (twistAt v a s).pow ι).comap .fst)
    ((Lax.mono _ inf_le_left).trans (by simp [graph_mapAt n])) ?_ (le_trans (by gcongr; exact inf_le_left) (Local.graph_inf_le _ Z))
  rw [← layerAt_map, map_inf_comap, Lin.Map.graph_total, top_inf_eq, layerAt_inf_top]
  intro z m
  have x := (mem_comap.1 m.2).2
  have y := mapAt_twistAt n s (Local.graph_inf_le _ _ ⟨m.1, x⟩)
  exact mem_pow.2 (Sum.rec (by simpa using mem_pow.1 x) (by simpa using mem_pow.1 y))

namespace Aut
open Lin.Map
variable (τ : Aut L) (Z Z' : (Loc v a).Sub Unit)

instance : MulAction (Aut L) ((Loc v a).Sub Unit) where
  smul τ Z := (mapAt v a τ.1.1).image Z
  one_smul Z := show (mapAt v a 1).image Z = Z by rw [mapAt, PHom.onMap_one, image_one]
  mul_smul σ τ Z := show (mapAt v a (σ.1.1.comp τ.1.1)).image Z = _ by rw [mapAt, PHom.onMap_comp _ σ.2.1 τ.2.1, image_comp]; rfl

theorem smul_loc : τ • Z = (mapAt v a τ.1.1).image Z := rfl

@[simp] theorem loc_smul_le {Z Z' : (Loc v a).Sub Unit} : τ • Z ≤ τ • Z' ↔ Z ≤ Z' :=
  ⟨fun h => by simpa using show τ⁻¹ • τ • Z ≤ τ⁻¹ • τ • Z' from image_mono _ h, image_mono _⟩

variable (v a) in
def locIso : (Loc v a).Sub Unit ≃o (Loc v a).Sub Unit := ⟨MulAction.toPerm τ, loc_smul_le τ⟩

@[simp] theorem loc_smul_inf : τ • (Z ⊓ Z') = τ • Z ⊓ τ • Z' := (locIso v a τ).map_inf Z Z'
@[simp] theorem loc_smul_sup : τ • (Z ⊔ Z') = τ • Z ⊔ τ • Z' := (locIso v a τ).map_sup Z Z'
@[simp] theorem loc_smul_top : τ • (⊤ : (Loc v a).Sub Unit) = ⊤ := (locIso v a τ).map_top
@[simp] theorem loc_smul_bot : τ • (⊥ : (Loc v a).Sub Unit) = ⊥ := (locIso v a τ).map_bot

@[simp] theorem rk_loc_smul : rk (τ • Z) = rk Z :=
  have h (τ : Aut L) (Z : (Loc v a).Sub Unit) : rk (τ • Z) ≤ rk Z := rk_image_le ..
  (h τ Z).antisymm (by simpa using h τ⁻¹ (τ • Z))

@[simp] theorem dist_loc_smul : dist (τ • Z) (τ • Z') = dist Z Z' := by simp only [dist_eq_rk, ← loc_smul_inf, ← loc_smul_sup, rk_loc_smul]

theorem loc_smul_eq {α : Type*} [MulAction (Aut L) α] (φ : α → (Loc v a).Sub Unit) (h : ∀ (τ : Aut L) x, τ • φ x ≤ φ (τ • x)) (x) :
    τ • φ x = φ (τ • x) := (h τ x).antisymm ((loc_smul_le τ⁻¹).1 ((h ..).trans_eq (by simp)))

@[simp] theorem smul_redAt (X : L.Sub Unit) : τ • redAt v a X = redAt v a (τ • X) :=
  loc_smul_eq τ (fun X : L.Sub Unit => redAt v a X) (fun τ => mapAt_redAt τ.2.1) X

@[simp] theorem smul_twistAt (t) : τ • twistAt v a t = twistAt v a t :=
  have h (τ : Aut L) : τ • twistAt v a t ≤ twistAt v a t := by simpa only [pow_unit, smul_loc] using mapAt_twistAt (v := v) (a := a) τ.2.1 t
  (h τ).antisymm ((loc_smul_le τ⁻¹).1 ((h _).trans_eq (inv_smul_smul ..).symm))

theorem smul_layerAt (h : IsLayer a s b) : τ • layerAt v h Z = layerAt v h (τ • Z) :=
  loc_smul_eq τ (fun Z : (Loc v a).Sub Unit => layerAt v h Z) (fun τ => mapAt_layerAt τ.2.1 h) Z

theorem on_loc_smul {τ : Aut L} {Z : (Loc v a).Sub Unit} (o : On S (graph τ)) (z : On S Z) : On S (τ • Z) :=
  Class.HasMap.image (by rw [Class.HasMap, graph_mapAt τ.2.1]; exact on_redAt o) z

variable (v a) in
def locMap : Flag.Map ((Loc v a).Sub Unit) ((Loc v a).Sub Unit) := .ofRk (τ • ·) (locIso v a τ).monotone (loc_smul_top τ) (rk_loc_smul τ)

@[simp] theorem locMap_apply : locMap v a τ Z = τ • Z := rfl

variable (v a) in
theorem isEmb_locMap : (locMap v a τ).IsEmb := ⟨⟨rk_loc_smul τ⟩, loc_smul_inf τ⟩

theorem map_locMap (y : L.SubspaceFlag) : (y.map (redMap v a)).map (locMap v a τ) = (τ • y).map (redMap v a) := by ext1; simp

end Aut

variable (v a) in
def permAt (g : Equiv.Perm Site) : Flag.Map ((Loc v a).Sub Unit) ((Loc v a).Sub Unit) :=
  .ofRk (fun Z => perm g Z) (fun _ _ => Lax.mono _) (by simp) (by simp)

@[simp] theorem permAt_apply (g Z) : permAt v a g Z = perm g Z := rfl

variable (v a) in
theorem isEmb_permAt (g) : (permAt v a g).IsEmb := ⟨⟨by simp⟩, by simp⟩

namespace RegularPlace
variable (r : RegularPlace v) (p : 0 < a) (τ : Aut L)
include r p

theorem locDist_smul (X Y : L.Sub Unit) : Integers.locDist v a (τ • X) (τ • Y) = Integers.locDist v a X Y := by
  simp only [r.locDist_eq p, ← Aut.smul_redAt, Aut.dist_loc_smul]

theorem flagDist_smul (y z : L.SubspaceFlag) : flagDist v a (τ • y) (τ • z) = flagDist v a y z := by simp [flagDist, r.locDist_smul p]

end RegularPlace
end GaussianFoundations.Motives
