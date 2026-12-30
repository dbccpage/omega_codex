import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.MixedRepresentations

set_option autoImplicit false

noncomputable section

namespace MainClauses.ArithmeticGeometry.Name

namespace Flag
open SatoTateMaximalCompact SatoTateMaximalCompact.Extend

theorem blocks {n : Type} [Fintype n] [DecidableEq n] {H K : Subgroup (GL n ℂ)} (hK : IsGood H K) (a b : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (T : ∀ i, H →* Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ),
      (∀ i, IsReg (T i) ∧ Submodule.span ℂ (Set.range (T i)) = ⊤) ∧
        ∀ g : H, ∑ i, (T i g).trace = g.val.val.trace ^ a * g⁻¹.val.val.trace ^ b := by
  have Z := zariskiClosureProperties_holds
  have X := st_tens
  obtain ⟨l, σ, hl, hz, hk, ht⟩ := exists_levi hK
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.compact
  have hR : IsTopologicalRing ℂ := NonUnitalSeminormedRing.toIsTopologicalRing
  have : ContinuousAdd ℂ := hR.toIsTopologicalSemiring.toContinuousAdd
  have : ContinuousMul ℂ := hR.toIsTopologicalSemiring.toContinuousMul
  have : ContinuousMul (Matrix n n ℂ) := ⟨continuous_fst.matrix_mul continuous_snd⟩
  have : IsTopologicalGroup (GL n ℂ) := Units.instIsTopologicalGroupOfContinuousMul
  have : IsTopologicalGroup K := isTopologicalGroup_induced K.subtype
  have hc : Continuous ((tensHom X a b).comp K.subtype) :=
    continuous_pi fun i => continuous_pi fun j => (Z.continuous _ (X.mem a b i j)).comp continuous_subtype_val
  obtain ⟨ι, _, d, Q, J, hB⟩ := st_blocks K _ ((tensHom X a b).comp K.subtype) ((st_compact Z).semisimple _ hc)
  have e : Set.range ((tensHom X a b).comp K.subtype) = tens a b '' (K : Set (GL n ℂ)) := by
    ext x
    exact ⟨fun ⟨k, hk⟩ => ⟨k.1, k.2, hk⟩, fun ⟨k, hk, e⟩ => ⟨⟨k, hk⟩, e⟩⟩
  rw [e] at hB
  have comm : ∀ i (g : H), J i * Q i * ((tensHom X a b).comp l) g = ((tensHom X a b).comp l) g * (J i * Q i) := fun i g =>
    comm_of_span _ _ (hB.comm i) _ (Z.span _ (tens a b) (X.mem a b) _ (hz g))
  refine ⟨ι, inferInstance, d, fun i => blockHom _ (Q i) (J i) (hB.same i) (comm i), fun i => ⟨fun p q => ?_, ?_⟩, fun g => ?_⟩
  · exact pull Z l σ hl _ (block_mem (tens a b) (X.mem a b) (Q i) (J i) p q)
  · refine top_unique ((hB.full i).symm.le.trans (Submodule.span_mono ?_))
    rintro _ ⟨_, ⟨k, hk', rfl⟩, rfl⟩
    refine ⟨⟨k, hK.le hk'⟩, ?_⟩
    show Q i * tens a b (l ⟨k, hK.le hk'⟩) * J i = Q i * tens a b k * J i
    rw [hk ⟨k, hK.le hk'⟩ hk']
  · show ∑ i, (Q i * tens a b (l g) * J i).trace = _
    have e' : ∀ i, (Q i * tens a b (l g) * J i).trace = (J i * Q i * tens a b (l g)).trace := fun i => by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp only [e']
    rw [← Matrix.trace_sum, ← Finset.sum_mul, hB.total, Matrix.one_mul, X.trace, ← map_inv, ht, ht]

end Flag

theorem s_flag : St_flag := by
  intro n H hH a b
  have hb : IsCompact ((⊥ : Subgroup (GL (Fin n) ℂ)) : Set (GL (Fin n) ℂ)) := by
    rw [Subgroup.coe_bot]
    exact isCompact_singleton
  obtain ⟨K, -, hK⟩ := (SatoTateMaximalCompact.good (Fin n) H hH).1 ⊥ bot_le hb
  obtain ⟨ι, _, d, T, hT, hs⟩ := Flag.blocks hK a b
  refine ⟨Fintype.card ι, fun i => d ((Fintype.equivFin ι).symm i), fun i => T ((Fintype.equivFin ι).symm i), fun i => hT _, fun g => ?_⟩
  exact ((Fintype.equivFin ι).symm.sum_comp fun i => (T i g).trace).trans (hs g)

end MainClauses.ArithmeticGeometry.Name
