import Gln.Reciprocity.FontaineMazur.Marks.FrobeniusLaw
import Gln.Reciprocity.FontaineMazur.Marks.Limit
import Gln.Reciprocity.FontaineMazur.Model.Main
import Gln.Reciprocity.FontaineMazur.Marks.QuotientMarks
import Gln.Reciprocity.FontaineMazur.Marks.ModelWindows
import Gln.Reciprocity.FontaineMazur.Marks.Separating

namespace FontaineMazurTheory

theorem Ground.ReceivesAll.hasMarks {Λ : DepthSpace} {G : Ground Λ} {V : Places Λ} (h : G.ReceivesAll V)
    {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] (σ : F →+* AlgebraicClosure ℚ) :
    G.HasMarks (V.field σ).galois.toPlaces Set.univ := by
  classical
  refine fun r hr => ⟨.ofFinite hr.le, fun ε hε n => ?_⟩
  obtain ⟨L, _, _, _, _, separating⟩ := Windows.exists_separating F (Finset.Iic n \ Primes.ramified F) (by simp)
  obtain ⟨τ, rfl⟩ := exists_comp_algebraMap_eq L σ
  obtain ⟨X, ⟨R⟩⟩ := h L τ
  obtain ⟨x, hx⟩ := Windows.exists_family R separating
  obtain ⟨N, bad⟩ := (Primes.ramified L).exists_nat_subset_range
  refine hx.exists_marks (N := N) (fun p _ => ⟨fun g _ => PlaceDepths.nonneg _ p g, fun _ _ _ _ => PlaceDepths.disjoint _ p⟩)
    (PlaceDepths.le_primeDepth _) (AlgEquiv.restrictNormalHom_surjective L)
    (fun p good le => Finset.mem_sdiff.2 ⟨Finset.mem_Iic.2 le, good.2⟩) (fun p hp g => ?_) hr.le hε
  rw [PlaceDepths.toPlaces_above_singleton, V.galois_comp]
  exact hp.elim (fun mem => Windows.notMem_ramified_of_separating fun 𝔭 eq => separating 𝔭 (eq ▸ mem))
    fun le mem => (Finset.mem_range.1 (bad mem)).not_ge le

end FontaineMazurTheory
