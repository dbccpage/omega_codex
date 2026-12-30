import Gln.GaussianModel.QuaternionForms.Specialisation.Points.ValueFieldFactor
import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Main

namespace QuaternionForms
open GaussianFoundations GaussianFoundations.Laurent Function Set

variable {L : Type} [CField L]

theorem ConstSubfield.isOpSubfield (K : ConstSubfield L) : IsOpSubfield (K : Set L) := K.range_incl ▸ .range K.incl

theorem ConstSubfield.exists_of_isOpSubfield {S : Set L} (h : IsOpSubfield S) (l : ↑(consts L) ⊆ S) : ∃ K : ConstSubfield L, ↑K = S := by
  obtain ⟨E, _, -, j, -, rfl⟩ := h.exists_field (SpecialPoints.sameConstants L) fun c => l c.mem
  exact ⟨ofRange j l, Set.ext fun _ => mem_ofRange⟩

theorem ConstSubfield.generates_iff {I : Type} {x : I → L} (l : ↑(consts L) ⊆ range x) : Generates x ↔ adjoin (range x) = ⊤ := by
  refine ⟨fun g => top_unique fun a _ => ?_, fun t _ _ _ _ φ N m a => ?_⟩
  · exact (range_incl _).le (g.mem_range (.id L) (adjoin (range x)).incl (fun i => (range_incl _).ge (subset_adjoin ⟨i, rfl⟩)) a)
  replace m : range x ⊆ {a | N (φ a).graph} := range_subset_iff.2 m
  obtain ⟨K, e⟩ := exists_of_isOpSubfield ⟨N.preimage (φ.comp (ofOp L)).toSitedFieldEmbedding, by simp⟩ (l.trans m)
  exact e.le (adjoin_le.2 (m.trans e.ge) (t.ge mem_top))

end QuaternionForms
