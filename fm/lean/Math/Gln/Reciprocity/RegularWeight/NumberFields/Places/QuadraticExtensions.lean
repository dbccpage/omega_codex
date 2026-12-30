import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.SymmetricPairing
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.QuadraticFields
section
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
namespace QuadraticExtensionGalois
open St

theorem galOver_of {X : Fld} (h : Stable ⊤ X) : CharactersWithLocalConditions.GalOver ⊥ X := by
  refine ⟨bot_le, fun g _ k hk => ?_⟩
  have := ((stable_iff _ _).1 h g⁻¹ trivial k).1 hk
  simp only [inv_inv] at this
  exact this
theorem fQuadOf (hQ : UnitaryTraceFormula.ImaginaryQuadraticSteps) : SplitImaginaryQuadraticExists := by
  intro q X hq hX
  obtain ⟨X', hX'f, hXX', hX's⟩ := exists_stable X hX
  have inst1 : NumberField (⊥ : Fld) := inferInstance
  have inst2 : NumberField.IsTotallyReal (⊥ : Fld) := inferInstance
  obtain ⟨E, nE, cE, m, δ, η, Q⟩ := hQ ⊥ {q} ∅ X' hX'f (galOver_of hX's)
  have hbot : Gal (⊥ : Fld) = ⊤ := IntermediateField.fixingSubgroup_bot
  have hidx : (Gal E).index = 2 := by
    have i0 : (Gal E).relIndex (Gal ⊥) = 2 := Q.idx
    rwa [hbot, Subgroup.relIndex_top_right] at i0
  have hE2 : Module.finrank ℚ E = 2 := by
    have := Q.deg; rwa [IntermediateField.finrank_bot, mul_one] at this
  have hδ : δ ∉ (⊥ : Fld) := by
    intro hb
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 hb
    have s := Q.sq
    rw [← hr] at s
    have m0 : 0 < m := Q.pr.1.pos
    have s' : (r ^ 2 : ℚ) = -(m : ℚ) := by
      apply (algebraMap ℚ Qb).injective
      rw [map_pow, s]; push_cast; ring
    have : (0 : ℚ) < m := by exact_mod_cast m0
    nlinarith [sq_nonneg r]
  have hle : IntermediateField.adjoin ℚ {δ} ≤ E := IntermediateField.adjoin_simple_le_iff.2 Q.mem
  have hA : IntermediateField.adjoin ℚ {δ} = E := by
    have hd := IntermediateField.finrank_dvd_of_le_right hle
    rw [hE2] at hd
    have h1 : Module.finrank ℚ (IntermediateField.adjoin ℚ {δ}) ≠ 1 := by
      intro h; rw [IntermediateField.finrank_eq_one_iff] at h; apply hδ; rw [← h]
      exact IntermediateField.mem_adjoin_simple_self ℚ δ
    have h2 : Module.finrank ℚ (IntermediateField.adjoin ℚ {δ}) = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
      · exact absurd h h1
      · exact h
    exact IntermediateField.eq_of_le_of_finrank_eq hle (h2.trans hE2.symm)
  refine ⟨E, ⟨⟨nE, cE⟩, hE2, fun P hP hqP => ?_⟩, fun a b ha hb => ?_, ?_⟩
  · rw [← hA]; exact Q.spl q (Finset.mem_singleton_self q) hq P hP hqP
  · exact (Subgroup.mul_mem_iff_of_index_two hidx).2 (iff_of_false ha hb)
  · obtain ⟨g0, hg0⟩ : ∃ g0 : AbsGaloisRat, g0 ∉ Gal E := by
      by_contra hc
      push_neg at hc
      have : Gal E = ⊤ := eq_top_iff.2 fun g _ => hc g
      rw [this, Subgroup.index_top] at hidx
      exact absurd hidx (by norm_num)
    have hg0' : g0 ∈ Gal (⊥ : Fld) := by rw [hbot]; trivial
    obtain ⟨h, hh, hx⟩ := Q.dis g0 hg0'
    refine ⟨h⁻¹ * g0, (gal_le_iff X X').2 hXX' hx, fun hm => hg0 ?_⟩
    have := (Gal E).mul_mem hh hm
    simpa using this
end QuadraticExtensionGalois
end RegularReciprocity
end
end
section
noncomputable section
namespace RegularReciprocity
theorem fCm : FCm := QuadraticExtensionGalois.fCm
theorem fGal : GaloisCorrespondenceLaws := QuadraticExtensionGalois.fGal
theorem fAb : FAb := QuadraticExtensionGalois.fAb
theorem fQuad : SplitImaginaryQuadraticExists := QuadraticExtensionGalois.fQuadOf UnitaryTraceFormula.qFT
end RegularReciprocity
end
end
