import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.BergerTheorem
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.MonodromyCorollaries
open NumberField DworkFamily.St
namespace RegularReciprocity.ReciprocityAssembly₂
open St
theorem mono : PadicMonodromyTheorem := fun p n _ H ρ h =>
  let ⟨H', a, b⟩ := berger p n H ρ h
  ⟨H', a, b.1.1, b⟩
theorem l4real {k : Kind} (h : FontaineMazurPureWeights k) : FontaineMazurTotallyRealSymmetric k := by
  intro p n _ F _ ι μ ρ hF hn hg hi ⟨w, hw⟩
  have fd : IsFiniteOverRat F := inferInstance
  have cc : ∀ c, IsComplexConjugationElement c → c ∈ Gal F := (basic.cm.2.2.2.2 F fd).2.1.1 ⟨inferInstance, hF⟩
  refine h p n F ι μ ρ (Or.inl hF) hn hg hi ⟨w, fun j j' e => ?_⟩ fun c hc => ⟨1, ?_, fun x hx => ?_⟩
  · rw [hw j]
    refine ((hodge.uniq p n k k F μ μ ρ fd (regGeom_iff.1 hg).1 (regGeom_iff.1 hg).1).2 j' j fun x hx => ι.injective ?_)
    obtain ⟨c, hc, e'⟩ := basic.cm.2.2.1 (ι.toRingHom.comp j)
    have := e' x
    rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 (cc c hc) x hx] at this
    rw [e x]; exact this.symm
  · have := ((basic.ab.2 p).2.2.2.1 1 1)
    rw [mul_one] at this
    exact mul_left_cancel₀ this.2 (by rw [← this.1, mul_one])
  · exact ((IntermediateField.mem_fixingSubgroup_iff _ _).1 (cc c hc) x hx).symm
theorem l4prime {k : Kind} (h : FontaineMazurPureWeights k) : FontaineMazurPrimeRank k := by
  intro p n _ F _ ι μ r a hp hreg hirr pu rc
  have hF : Nice F := ⟨_, a⟩
  have hn := hp.pos
  obtain ⟨K, m, d, x, σ, hK, hle, hsub, hm, hσ, hinfσ, hind⟩ := basic.cliff p n F r inferInstance hn hreg.rep hirr
  have hneq := ((basic.ind p m F K (Fin d) x σ hK hle hσ).2 n r hreg.rep hind).1
  simp only [Fintype.card_fin] at hneq
  rcases (Nat.prime_mul_iff.1 (hneq ▸ hp)) with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact (w0Skel.aut p n F ι μ r a hn).1 (CyclotomicIrreducibleReduction.cliffCore W0 basic hodge w0Red k (hPart k) hF hn hreg hirr K 1 d x σ hK hle hsub hm hσ
      hind fun ν hNK _ hregσ => w0Laws.char K hNK p ι ν σ ((hodge.kind p 1 k K ν σ hK).2 (regGeom_iff.1 hregσ).1))
  · exact h p n F ι μ r a hn hreg (CyclotomicIrreducibleReduction.irrInf_indOne basic x σ r ((basic.gal.1 F K).1.2 hle) hind hinfσ) pu rc
end RegularReciprocity.ReciprocityAssembly₂
