import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.ClassicalTheorems
import Gln.GaussianModel.SteinbergRankThree.Surface.GroundField

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass Filter Topology MeasureTheory

variable [Datum]

theorem isClosed_Gt : IsClosed (Gt : Set Addrˣ) := by
  obtain ⟨V, o, e⟩ := isOpen_induced_iff.1 G.isOpenEmbedding_toGt.isOpen_range
  refine isClosed_of_closure_subset fun x (m : x ∈ Gt.topologicalClosure) => ?_
  obtain ⟨y, v, g⟩ := mem_closure_iff.1 m ((·⁻¹ * x) ⁻¹' V) (o.preimage (by fun_prop)) (by simpa using e.ge ⟨1, rfl⟩)
  have : y⁻¹ * x ∈ G := isClosed_G.closure_subset_iff.2 (fun z h => by obtain ⟨g, k⟩ := (Set.ext_iff.1 e ⟨z, h.2⟩).1 h.1; cases k; exact g.2)
    (o.inter_closure ⟨v, Gt.topologicalClosure.mul_mem (subset_closure (Gt.inv_mem g)) m⟩)
  simpa using Gt.mul_mem g (G_le_Gt this)

instance : IsTopologicalGroup Gt := inferInstance
instance : T2Space Gt := inferInstance
instance : LocallyCompactSpace Gt := isClosed_Gt.locallyCompactSpace
instance : SecondCountableTopology Gt := IsEmbedding.subtypeVal.secondCountableTopology
instance (priority := high) : MeasurableSpace Gt := borel _
instance (priority := high) : BorelSpace Gt := ⟨rfl⟩
instance : MeasureSpace Gt := ⟨Measure.haar⟩
instance : (volume : Measure Gt).IsHaarMeasure := inferInstanceAs (Measure.haar (G := Gt)).IsHaarMeasure

def Gt.conj (h : Addrˣ) : Gt ≃ₜ* Gt where
  __ := MulAut.conjNormal (H := Gt) h
  continuous_toFun := Continuous.subtype_mk (by fun_prop : Continuous fun g : Gt => h * g * h⁻¹) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop : Continuous fun g : Gt => h⁻¹ * g * h⁻¹⁻¹) _

@[simp] theorem Gt.val_conj (h : Addrˣ) (g : Gt) : (Gt.conj h g).1 = h * g * h⁻¹ := rfl

theorem Gt.measurePreserving_conj (h : Addrˣ) : MeasurePreserving (Gt.conj h) := by
  have := Measure.IsHaarMeasure.comap (mH := inferInstance) volume G.isOpenEmbedding_toGt
  obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts G) := inferInstance
  have a := mulEquivHaarChar_smul_preimage volume (X := G.toGt '' K) (Gt.conj h)
  have e : Gt.conj h ⁻¹' (G.toGt '' K) = G.toGt '' (G.conj h ⁻¹' K) := by
    rw [Set.preimage_eq_iff_eq_image (Gt.conj h).bijective, Set.image_comm (f := Gt.conj h) (g := G.toGt) (f' := G.conj h) (g' := G.toGt) fun _ => rfl,
      (G.conj h).surjective.image_preimage]
  simp only [e, ← G.isOpenEmbedding_toGt.measurableEmbedding.comap_apply] at a
  rw [show volume.comap G.toGt (G.conj h ⁻¹' K) = volume.comap G.toGt K by
    rw [Measure.isMulLeftInvariant_eq_smul (volume.comap G.toGt) volume, Measure.smul_apply, Measure.smul_apply,
      (G.measurePreserving_conj h).measure_preimage K.isCompact.nullMeasurableSet]] at a
  have o := (ENNReal.mul_eq_right (Measure.measure_pos_of_nonempty_interior _ K.interior_nonempty).ne' K.isCompact.measure_ne_top).1 a
  exact ⟨(map_continuous _).measurable, by simpa [ENNReal.coe_eq_one.1 o] using mulEquivHaarChar_smul_map volume (Gt.conj h)⟩

instance Gt.isMulRightInvariant : (volume : Measure Gt).IsMulRightInvariant := ⟨fun g => by
  convert ((measurePreserving_mul_left volume g).comp (Gt.measurePreserving_conj g.1⁻¹)).map_eq
  exact Subtype.ext (by simp [mul_assoc])⟩

abbrev 𝔾 : HaarGroup := ⟨Gt⟩

end SteinbergRankThree
