import Gln.GaussianModel.MaassForms.AdicConstants.Defs
import Gln.GaussianModel.Foundations.Galois.Field

noncomputable section
namespace Maass.Matrices
open GaussianFoundations GaussianFoundations.Galois
variable {σ : Scale} {A : Type} [CommRing A] {Adm : ∀ {ι : σ → Type}, (∀ i, Matrix (ι i) (ι i) A) → Prop} {L L' : Lin} [Sited L] [Sited L']
  (𝓜 : Matrices σ A Adm L) (φ : SitedFieldEmbedding L L')

@[ext] theorem ext {𝓜 𝓦 : Matrices σ A Adm L} (h : 𝓜.act = 𝓦.act) : 𝓜 = 𝓦 := by cases 𝓜; congr

def map : Matrices σ A Adm L' where
  act k := φ.onMap (𝓜.act k)
  act_unit := by rw [act_unit, Hom.onMap_one]
  act_congr R _ _ a b e := by rw [𝓜.act_congr R a b e]
  act_add R _ _ a b := by rw [𝓜.act_add R a b, Hom.onMap_add]
  act_mul R _ _ a b := by rw [𝓜.act_mul R a b, Hom.onMap_mul]
  act_tens R R' d _ _ a b := by rw [𝓜.act_tens R R' d a b, Hom.onMap_mul]
  perm_act R g _ a := by rw [← Hom.map_graph, ← φ.map_perm, 𝓜.perm_act R g a, Hom.map_graph]

@[simp] theorem map_act (k) : (𝓜.map φ).act k = φ.onMap (𝓜.act k) := rfl

theorem graph_map (k) : ((𝓜.map φ).act k).graph = φ (𝓜.act k).graph := (Hom.map_graph _).symm

end Maass.Matrices
