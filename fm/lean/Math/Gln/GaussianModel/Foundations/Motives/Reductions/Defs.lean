import Gln.GaussianModel.Foundations.Statement.Towers
import Gln.GaussianModel.Foundations.Motives.FlagAutomorphisms

noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places MeasureTheory
open Integers (locDist)
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ]

structure HasOrder (v : L.Place) (V : L.Div) (t : ℝ) : Prop where
  effective : 0 ≤ V
  nonneg : 0 ≤ t
  law : law (ideal V) v = .dirac (.ofReal t)

def RegularPlace (v : L.Place) : Prop := ∃ V, HasOrder v V 1

open Classical in
def locVol (v : L.Place) (t : ι → ℝ) (X : L.Sub ι) : ℝ :=
  let N := ∑ᶠ i, |t i|
  if h : RegularPlace v then extendFrom {B | Bdl B} (fun B => N * rk B - locLen (sheaf B ⊓ ideals fun i => (N - t i) • h.choose) v) X
  else (∫ s in -N..N, rk (X ⊓ box fun i => if -t i ≤ s then ⊤ else ⊥)) - N * rk X

def flagDist (v : L.Place) (a : ℝ) (y z : L.SubspaceFlag) : ℝ := ∫ t, locDist v a (y t) (z t)

structure IsLayer (a s b : ℝ) : Prop where
  nonneg : 0 ≤ s
  pos : 0 < b
  le : s + b ≤ a

structure Local.Model (v : L.Place) where
  lin : ℝ → Lin
  [sited (a) : Sited (lin a)]
  red (a) : Spec L (lin a)
  twist (a) : ℝ → (lin a).Sub Unit
  im (a) : Lax (Core.lin L) (lin a)
  layer {a s b} : IsLayer a s b → Lax (lin a) (lin b)
  antitone_twist (a) : Antitone (twist a)
  rk_twist {a t} : 0 ≤ t → t ≤ a → rk (twist a t) = 1 - t / a
  perm_red {ι : Type} [Finite ι] (a g) (X : L.Sub ι) : perm g (red a X) = red a (perm g X)
  perm_twist (a g t) : perm g (twist a t) = twist a t
  perm_im {ι : Type} [Finite ι] (a g) (F : L.Sheaf ι) : perm g (im a F) = im a (move g F)
  rk_tens {ι κ : Type} [Finite ι] [Finite κ] {a S} {Z : (lin a).Sub ι} {Y : L.Sub κ} : On S Z → On Sᶜ Y → rk (Z.tens (red a Y)) = rk Z * rk Y
  im_sheaf {ι : Type} [Finite ι] (a) {X : L.Sub ι} : Bdl X → im a (sheaf X) = red a X
  im_map {ι κ : Type} [Finite ι] [Finite κ] (a) (f : Mat ι κ) (F : L.Sheaf ι) : im a (F.map f) = (im a F).map f
  rk_im {ι : Type} [Finite ι] {a} (F : L.Sheaf ι) : RegularPlace v → 0 < a → a * rk (im a F) = lenTo F v a
  im_ideal {a V t} : RegularPlace v → 0 < a → HasOrder v V t → im a (ideal V) = twist a t
  rk_trivial {ι : Type} [Finite ι] {a} (t : ι → ℝ) (X : L.Sub ι) : ¬RegularPlace v → 0 < a →
    a * rk (red a X ⊓ box fun i => twist a (t i)) = ∫ s in (0 : ℝ)..a, rk (X ⊓ box fun i => if t i ≤ s then ⊤ else ⊥)
  rk_layer {ι : Type} [Finite ι] {a s b} (h : IsLayer a s b) (Z : (lin a).Sub ι) :
    b * rk (layer h Z) = a * (rk (Z ⊓ (twist a s).pow ι) - rk (Z ⊓ (twist a (s + b)).pow ι))
  layer_map {ι κ : Type} [Finite ι] [Finite κ] {a s b} (h : IsLayer a s b) (f : Mat ι κ) {Z : (lin a).Sub ι} :
    Z ≤ (twist a s).pow ι → layer h (Z.map f) = (layer h Z).map f
  layer_surjective {ι : Type} [Finite ι] {a s b} (h : IsLayer a s b) (Y : (lin b).Sub ι) : ∃ Z, layer h Z = Y
  layer_red {ι : Type} [Finite ι] {a s b} (h : IsLayer a s b) (X : L.Sub ι) : layer h (red a X) = red b X
  layer_twist {a s b} (h : IsLayer a s b) (t) : layer h (twist a t) = twist b (t - s)
  layer_im {ι : Type} [Finite ι] {a s b V} (h : IsLayer a s b) (F : L.Sheaf ι) : RegularPlace v → HasOrder v V s → layer h (im a (ideal V • F)) = im b F
  layer_perm {ι : Type} [Finite ι] {a s b} (h : IsLayer a s b) (g) (Z : (lin a).Sub ι) : layer h (perm g Z) = perm g (layer h Z)
  layer_layer {ι : Type} [Finite ι] {a s b t c} (h : IsLayer a s b) (k : IsLayer b t c) (l : IsLayer a (s + t) c) (Z : (lin a).Sub ι) :
    layer k (layer h Z) = layer l Z

attribute [instance] Local.Model.sited

class Locals (L : Lin) [World L] [Sheaves L] [Places L] where
  model (v : L.Place) : Local.Model v
  complete (v a) : Complete ((model v).lin a)

variable [Locals L] (v : L.Place) (a : ℝ)

def Loc : Lin := (Locals.model v).lin a

instance : Sited (Loc v a) := (Locals.model v).sited a
instance : Complete (Loc v a) := Locals.complete v a

def redAt : Spec L (Loc v a) := (Locals.model v).red a

def twistAt : ℝ → (Loc v a).Sub Unit := (Locals.model v).twist a

def imAt : Lax (Core.lin L) (Loc v a) := (Locals.model v).im a

theorem antitone_twistAt : Antitone (twistAt v a) := (Locals.model v).antitone_twist a
@[simp] theorem perm_redAt (g) (X : L.Sub ι) : perm g (redAt v a X) = redAt v a (perm g X) := (Locals.model v).perm_red a g X
@[simp] theorem perm_twistAt (g t) : perm g (twistAt v a t) = twistAt v a t := (Locals.model v).perm_twist a g t
@[simp] theorem perm_imAt (g) (F : L.Sheaf ι) : perm g (imAt v a F) = imAt v a (move g F) := (Locals.model v).perm_im a g F
@[simp] theorem imAt_sheaf {X : L.Sub ι} (h : Bdl X) : imAt v a (sheaf X) = redAt v a X := (Locals.model v).im_sheaf a h
@[simp] theorem imAt_map (f : Mat ι κ) (F : L.Sheaf ι) : imAt v a (F.map f) = (imAt v a F).map f := (Locals.model v).im_map a f F

variable {a} {s b t c : ℝ} {V : L.Div} (h : IsLayer a s b)

def layerAt : Lax (Loc v a) (Loc v b) := (Locals.model v).layer h

theorem rk_twistAt (h0 : 0 ≤ t) (h : t ≤ a) : rk (twistAt v a t) = 1 - t / a := (Locals.model v).rk_twist h0 h

theorem rk_layerAt (Z : (Loc v a).Sub ι) :
    b * rk (layerAt v h Z) = a * (rk (Z ⊓ (twistAt v a s).pow ι) - rk (Z ⊓ (twistAt v a (s + b)).pow ι)) := (Locals.model v).rk_layer h Z
theorem layerAt_map (f : Mat ι κ) {Z : (Loc v a).Sub ι} (l : Z ≤ (twistAt v a s).pow ι) : layerAt v h (Z.map f) = (layerAt v h Z).map f :=
  (Locals.model v).layer_map h f l
theorem layerAt_surjective (Y : (Loc v b).Sub ι) : ∃ Z, layerAt v h Z = Y := (Locals.model v).layer_surjective h Y
@[simp] theorem layerAt_redAt (X : L.Sub ι) : layerAt v h (redAt v a X) = redAt v b X := (Locals.model v).layer_red h X
@[simp] theorem layerAt_twistAt (t) : layerAt v h (twistAt v a t) = twistAt v b (t - s) := (Locals.model v).layer_twist h t
theorem layerAt_perm (g) (Z : (Loc v a).Sub ι) : layerAt v h (perm g Z) = perm g (layerAt v h Z) := (Locals.model v).layer_perm h g Z

theorem IsLayer.trans (h : IsLayer a s b) (k : IsLayer b t c) : IsLayer a (s + t) c :=
  ⟨add_nonneg h.nonneg k.nonneg, k.pos, by linarith [h.le, k.le]⟩

theorem layerAt_layerAt (k : IsLayer b t c) (Z : (Loc v a).Sub ι) : layerAt v k (layerAt v h Z) = layerAt v (h.trans k) Z :=
  (Locals.model v).layer_layer h k _ Z

variable {v}

theorem rk_tens_redAt {S} {Z : (Loc v a).Sub ι} {Y : L.Sub κ} (z : On S Z) (y : On Sᶜ Y) : rk (Z.tens (redAt v a Y)) = rk Z * rk Y :=
  (Locals.model v).rk_tens z y

theorem RegularPlace.rk_imAt (r : RegularPlace v) (p : 0 < a) (F : L.Sheaf ι) : a * rk (imAt v a F) = lenTo F v a := (Locals.model v).rk_im F r p
theorem RegularPlace.imAt_ideal (r : RegularPlace v) (p : 0 < a) (o : HasOrder v V t) : imAt v a (ideal V) = twistAt v a t :=
  (Locals.model v).im_ideal r p o
theorem RegularPlace.layerAt_smul (r : RegularPlace v) (h : IsLayer a s b) (o : HasOrder v V s) (F : L.Sheaf ι) :
    layerAt v h (imAt v a (ideal V • F)) = imAt v b F := (Locals.model v).layer_im h F r o

end GaussianFoundations.Motives
