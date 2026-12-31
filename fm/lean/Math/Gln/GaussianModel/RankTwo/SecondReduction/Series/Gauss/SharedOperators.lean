import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Defs
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace RankTwoForms.Integers.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Function
open Maass.Reduction.ValuationRanks.Valuations (HasValue)

variable {L L' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {f : L.Map Unit Unit}

theorem each_apply (f : L.Map Unit Unit) (x : κ → L.M) : each κ f x = fun k => f (fun _ => x k) () := rfl

@[simp] theorem each_unit (f : L.Map Unit Unit) : each Unit f = f := rfl

theorem each_eq (f : L.Map Unit Unit) : each κ f = (Lin.Map.ofMat (.pull (·, ()))).comp ((f.right κ).comp (.ofMat (.pull Prod.fst))) := by
  ext; simp [each_apply]

theorem hasMap_each {P : Class L} (h : P.HasMap f) : P.HasMap (each κ f) := each_eq (κ := κ) f ▸ .comp (.ofMat _) (h.right.comp (.ofMat _))

theorem onMap_each {P : Class L} (φ : PHom P L') (h : P.HasMap f) : φ.onMap (each κ f) = each κ (φ.onMap f) := by
  rw [each_eq, each_eq, φ.onMap_comp (.ofMat _) (h.right.comp (.ofMat _)), φ.onMap_comp h.right (.ofMat _)]; simp [h]

@[simp] theorem hom_each (φ : Hom L L') (f : L.Map Unit Unit) : φ.onMap (each κ f) = each κ (φ.onMap f) := onMap_each _ .top

theorem each_app (f : L.Map Unit Unit) (m : Mat ι κ) (x) : each κ f (m.app x) = m.app (each ι f x) :=
  (funext (m.app_natural (.mk' (fun x => f (fun _ => x) ()) fun _ _ => congrFun (map_add f ..) _) x)).symm

theorem bijective_each (h : Bijective f) : Bijective (each κ f) := Lin.Map.isUnit_iff.1 ((Lin.Map.isUnit_iff.2 h).map _)

theorem image_each_map (f : L.Map Unit Unit) (m : Mat ι κ) (X : L.Sub ι) : (each κ f).image (X.map m) = ((each ι f).image X).map m := by
  ext; simp [each_app]

theorem hasValue_each [Ranked L] [Ranked L'] {x : Spec L L'} {g} (h : HasValue x f g) : HasValue x (each κ f) (each κ g) := by
  rw [each_eq, each_eq]; exact .comp (.ofMat _) (.comp (.pi fun _ => h) (.ofMat _))

def conj [Ranked L] (h : Bijective f) : Emb L L where
  toHom := .mk' (fun X => (each _ f).image X) (fun X Y => by simp only [← Lin.Map.preimage_inv _ _ (bijective_each h), Lin.Map.preimage_inf])
    (image_each_map f) fun {ι κ} _ _ m X => SetLike.ext <| (bijective_each h).2.forall.2 fun x => by
      simp [← each_app, (bijective_each h).1.eq_iff]
  rk_eq X := Lin.Map.rk_image_eq _ X (bijective_each h).1

theorem conj_apply [Ranked L] (h : Bijective f) (X : L.Sub ι) : conj h X = (each ι f).image X := rfl

theorem rk_preimage_eq [Ranked L] {g : L.Map ι ι} (h : Bijective g) (X) : rk (g.preimage X) = rk X := by
  rw [← g.image_inv _ h, Lin.Map.rk_image_eq _ _ (LeftInverse.injective (g.apply_inv_apply h))]

section
variable [Tensor L] (h : (On S).HasMap f)
include h

theorem each_mem {X : L.Sub ι} (o : On Sᶜ X) {x} (m : x ∈ X) : each ι f x ∈ X := Planes.mem_of_rk_tens (Tensor.rk_tens h o) m

theorem commute_each {g : L.Map κ κ} (o : (On Sᶜ).HasMap g) : Commute (each κ f) g :=
  Lin.Map.ext fun x => (Lin.Map.mem_graph.1 (each_mem h o (Lin.Map.rel_graph (x := x).2 rfl))).symm

theorem preimage_each (b : Bijective f) {X : L.Sub ι} (o : On Sᶜ X) : (each ι f).preimage X = X :=
  (eq_of_le_of_rk_le (fun _ m => Lin.Map.mem_preimage.2 (each_mem h o m)) (rk_preimage_eq (bijective_each b) X).le).symm

theorem image_each (b : Bijective f) {X : L.Sub ι} (o : On Sᶜ X) : (each ι f).image X = X :=
  eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 (preimage_each h b o).ge) ((conj b).rk_eq X).ge

end

variable {K : Lin} [Tensor K] [ValuedField K] {f : K.Map Unit Unit} {θ : ℝ}

theorem act_each (f : K.Map Unit Unit) (M : K.Mod Unit) : (each κ f).act (M.pow κ) = (f.act M).pow κ := by
  ext y; simp only [mem_act, hom_each, mem_pow, Classical.skolem]
  exact ⟨fun ⟨x, m, e⟩ => ⟨fun k _ => x k, fun k => ⟨m k, e ▸ rfl⟩⟩, fun ⟨x, h⟩ => ⟨(x · ()), fun k => (h k).1, funext fun k => congrFun (h k).2 ()⟩⟩

theorem act_each_ball {s t} (h : f.act (ball s) = ball t) : (each κ f).act (ball s) = ball t := by
  simpa [h] using act_each (κ := κ) f (ball s)

theorem bijective_of_act {g : K.Map ι ι} {t} {M} (h : ball t ≤ g.act M) : Bijective g := by
  have s : Surjective g := g.surjective_iff.2 <| top_unique <| le_trans (by simpa using span.mono h) (g.image_mono (le_top (a := span M)))
  exact ⟨(g.injective_iff_surjective rfl).2 s, s⟩

theorem test_each (h : f.act (ball 0) = ball 0) (m : Mat ι κ) (X : K.Sub ι) : test θ m ((each ι f).image X) = test θ m X := by
  have b := bijective_of_act h.ge
  have e : (each κ f).act (ball θ) = ball θ := act_each_ball (by rw [act_ball, h]; simp)
  have l : lat ((each ι f).image X) = (each ι f).act (lat X) := by rw [lat, lat, act_inf (bijective_each b).1, act_sub, act_each_ball h]
  rw [test, test, ← len_act (bijective_each b).1 ((lat X).map m) _, e, l]
  simp only [Lin.Map.act, hom_each, image_each_map]

end RankTwoForms.Integers.Gauss
