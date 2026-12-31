import Gln.GaussianModel.SteinbergForms.Lamination.Groups
import Gln.GaussianModel.SteinbergForms.Model.Restriction.OpenSubgroupCells
import Gln.GaussianModel.SteinbergForms.Model.AbstractVariety

noncomputable section

namespace SteinbergForms
open MeasureTheory

variable [Datum]

abbrev 𝔾c : DimGroup := ⟨⟨LeafGroup⟩, m, NeZero.pos m⟩

def 𝔾c.incl : OpenHom 𝔾c 𝔾 := ⟨LeafGroup.toTranslationGroup, LeafGroup.isOpenEmbedding_groupInclusion, rfl, LeafGroup.comap_volume_groupInclusion⟩

@[simp] theorem 𝔾c.incl_apply (g : LeafGroup) : 𝔾c.incl g = LeafGroup.toTranslationGroup g := rfl

instance (f : OpenHom 𝔾c 𝔾) {P : Type} [MulAction Gd P] : MulAction LeafGroup (f.Points P) := OpenHom.instMulActionCarrierPoints f

instance {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : GaussianFoundations.Lin} [GaussianFoundations.Tensor E] [GaussianFoundations.Complete E] [GaussianFoundations.Tensor Fn] [GaussianFoundations.Complete Fn]
    {𝓕 : Functions 𝔾c Φ E Fn} (𝓜 : 𝓕.Framed) : MulAction LeafGroup 𝓜.P := 𝓜.action

@[simp] theorem LeafGroup.conj_one (g) : LeafGroup.conj 1 g = g := by obtain ⟨g, rfl⟩ := G.toGc_surjective g; simp

theorem LeafGroup.conj_mul (h k g) : LeafGroup.conj (h * k) g = LeafGroup.conj h (LeafGroup.conj k g) := by obtain ⟨g, rfl⟩ := G.toGc_surjective g; simp

theorem LeafGroup.conj_val (h : G) (g) : LeafGroup.conj h.1 g = G.toGc h * g * (G.toGc h)⁻¹ := by
  obtain ⟨g, rfl⟩ := G.toGc_surjective g; rw [← map_inv, ← map_mul, ← map_mul]; rfl

theorem LeafGroup.continuous_conj₂ : Continuous fun p : Addrˣ × LeafGroup => LeafGroup.conj p.1 p.2 :=
  (IsOpenQuotientMap.id.prodMap G.isOpenQuotientMap_toGc).continuous_comp_iff.1 (G.continuous_toGc.comp (G.continuous_conj continuous_fst continuous_snd))

@[simps scale] def 𝔾c.scaling (t : Width) (p : t.Pos) (h : Addrˣ) : Scaling 𝔾c :=
  ⟨t, ⟨⟨⟨LeafGroup.conj h⁻¹, LeafGroup.conj h, fun g => by simp [← LeafGroup.conj_mul], fun g => by simp [← LeafGroup.conj_mul]⟩, map_mul _⟩, LeafGroup.continuous_conj _, LeafGroup.continuous_conj _⟩,
    p, LeafGroup.measurePreserving_conj _⟩

@[simp] theorem 𝔾c.scaling_aut (t p h g) : (𝔾c.scaling t p h).aut g = LeafGroup.conj h⁻¹ g := rfl

end SteinbergForms
