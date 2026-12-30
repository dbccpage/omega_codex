import Gln.GaussianModel.Foundations.Classes.Transport
import Gln.GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace GaussianFoundations.Motives.Local
open Lin.Sub Lin.Map
variable {L L' : Lin} {ι κ : Type} [Finite ι] [Finite κ] (f : L.Map Unit Unit) (u w : (L.Map Unit Unit)ˣ) (X : L.Sub ι)

variable (ι) in
def diagMap : L.Map ι ι := (ofMat (.pull (·, ()))).comp ((f.right ι).comp (ofMat (.pull Prod.fst)))

theorem diagMap_apply (x : ι → L.M) : diagMap ι f x = fun i => f (fun _ => x i) () := by simp [diagMap]

@[simp] theorem diagMap_unit : diagMap Unit f = f := Lin.Map.ext fun _ => diagMap_apply ..
@[simp] theorem diagMap_one : diagMap ι (1 : L.Map Unit Unit) = 1 := Lin.Map.ext fun _ => by simp [diagMap_apply]
theorem diagMap_mul (g) (x : ι → L.M) : diagMap ι (f * g) x = diagMap ι f (diagMap ι g x) := by simp [diagMap_apply]
@[simp] theorem diagMap_inv_apply (x : ι → L.M) : diagMap ι u⁻¹.1 (diagMap ι u.1 x) = x := by simp [← diagMap_mul]
@[simp] theorem diagMap_apply_inv (x : ι → L.M) : diagMap ι u.1 (diagMap ι u⁻¹.1 x) = x := by simp [← diagMap_mul]

theorem diagMap_app (m : Mat ι κ) (x : ι → L.M) : diagMap κ f (m.app x) = m.app (diagMap ι f x) := by
  simp only [diagMap_apply]
  exact funext fun k => (m.app_natural (.mk' (fun a => f (fun _ => a) ()) fun a b => congrFun (map_add f (fun _ => a) fun _ => b) ()) x k).symm

theorem hasMap_diagMap {f : L.Map Unit Unit} {P : Class L} (h : P.HasMap f) : P.HasMap (diagMap ι f) :=
  .comp (.ofMat _) (h.right.comp (.ofMat _))

theorem onMap_diagMap (φ : Hom L L') : φ.onMap (diagMap ι f) = diagMap ι (φ.onMap f) := by simp [diagMap]

def diagHom : Hom L L := .mk' (fun X => (diagMap _ u⁻¹.1).preimage X) (fun _ _ => preimage_inf ..)
  (fun m X => Lin.Sub.ext fun y => by
    simp only [mem_preimage, mem_map]
    exact ⟨fun ⟨x, h, e⟩ => ⟨diagMap _ u.1 x, by simpa, by simp [← diagMap_app, e]⟩, fun ⟨x, h, e⟩ => ⟨_, h, by rw [← diagMap_app, e]⟩⟩)
  fun m X => by ext; simp [diagMap_app]

theorem mem_diagHom {u : (L.Map Unit Unit)ˣ} {X : L.Sub ι} {x} : x ∈ diagHom u X ↔ diagMap ι u⁻¹.1 x ∈ X := mem_preimage

theorem diagHom_eq : diagHom u X = (diagMap ι u.1).image X := Lin.Sub.ext fun y => by
  rw [mem_diagHom, mem_image]; exact ⟨fun h => ⟨_, h, by simp⟩, fun ⟨x, h, e⟩ => by simpa [← e]⟩

@[simp] theorem diagHom_one : diagHom 1 X = X := by simp [diagHom_eq]
theorem diagHom_mul : diagHom (u * w) X = diagHom u (diagHom w X) := by ext; simp [mem_diagHom, diagMap_mul]

theorem image_diagMap_le (h : (f.graph.map .fst).tens X ≤ (f.graph.tens X).map (Mat.fst.left ι)) : (diagMap ι f).image X ≤ X := by
  refine image_le_iff.2 fun x m => ?_
  obtain ⟨z, hz, e⟩ := mem_map.1 (@h (fun p => x p.2) (by simpa))
  rw [mem_tens] at hz
  rw [mem_preimage, diagMap_apply]
  convert hz.2 (.inr ()) using 2 with i
  rw [← congrFun (mem_graph.1 (hz.1 i)) (), ← show z (.inl (), i) = x i by simpa using congrFun e ((), i)]

end GaussianFoundations.Motives.Local
