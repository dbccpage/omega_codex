import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Main
import Gln.Reciprocity.FontaineMazur.Automorphy.LocalGlobalCompatibility.Main

open FontaineMazurTheory.Automorphy.Parameters

namespace FontaineMazurTheory

theorem geometricRepresentationsHaveTheirForms [Automorphy.Borrowed] [Inputs.EllipticCurves] [Correspondence] [Modularity] :
    GeometricRepresentationsHaveTheirForms := by
  refine ⟨LocalCoefficients.recs Correspondence.supercuspidal, fun ℓ _ σ r ρ cont pos irr ramified deRham => ?_⟩
  obtain ⟨m, w, ρ', f, twist, ⟨P, ⟨π, tempered, writes⟩, isOf⟩, all⟩ :=
    geometricRepresentationsMatchEverywhere chosen cuspidal isLocalLanglands ℓ σ r ρ cont pos irr ramified deRham
  exact ⟨m, w, ρ', π, twist, fun v => (LocalCoefficients.locF_holds _ _ π.1.2 v).1, (((LocalCoefficients.locInf _ _ π.1.2).1 _).1 _).2 rfl, ⟨P, writes⟩, fun Q writes' =>
    all Q ⟨π, tempered, writes'⟩ (isOf.mono fun p k => ⟨k.1, fun Y sat j g deg => by rw [writes'.trace_eq deg, ← writes.trace_eq deg, k.2 Y sat j g deg]⟩)⟩

end FontaineMazurTheory
