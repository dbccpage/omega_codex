import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions
import Gln.Reciprocity.LocalLanglands.Characters.ArtinReciprocity

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory.Brauer
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction LocalLanglandsCorrespondence
open CharactersWithLocalConditions (Fld Gal G Zb)
open AutomorphyLiftingStatement (Off)
open AutomorphicTensorProduct (CF Isob satI SphI twI cf und)
variable {k : Fld} [NumberField k]
open LocalLanglandsTheory.RankOneCase

theorem mem {c : UnitaryHeckeCharacterOver k} {A : Isob k} (r : LocalLanglandsCorrespondence.Real A c.R) (P hP) : ((sP A P hP, c.R P) : SupportCharacterPair _) ∈ LocalLanglandsCorrespondence.Fam k P hP := by
  have e : RR ({c} : Multiset (UnitaryHeckeCharacterOver k)) = c.R := by funext P; simp [RR]
  exact ⟨A, {c}, e ▸ r, by rw [e]⟩
theorem gen (C : St_chars) (K : CompatibilityPrerequisites) (R : ∀ c : UnitaryHeckeCharacterOver k, ∃ A : Isob k, LocalLanglandsCorrespondence.Real A c.R) (P hP) (E : Fld) [NumberField E] (h : k ≤ E) (θ : G → ℂ) (N : ℕ)
    (ic : IC (PolarisedDeformation.pt E P hP) 1 θ) (N0 : 0 < N) (hN : ∀ g ∈ (PolarisedDeformation.pt E P hP).W, θ g ^ N = 1) : ∃ p q, Sp (LocalLanglandsCorrespondence.Fam k P hP) p ∧ Sp (LocalLanglandsCorrespondence.Fam k P hP) q ∧
      p.2 + induceCharacter (PolarisedDeformation.pt k P hP).W (PolarisedDeformation.pt E P hP).W (WeilDeligneTheory.triv (PolarisedDeformation.pt E P hP).W) = q.2 + induceCharacter (PolarisedDeformation.pt k P hP).W (PolarisedDeformation.pt E P hP).W θ := by
  obtain ⟨ω, c, rfl⟩ := (LocalCoefficients.wlf.rc.ch1 _ θ).1 ic
  have f : IsOfFinOrder ω := fin_of_pow N0 hN
  obtain ⟨ξ, u, -, l⟩ := (C K).2.2.1 E (insert (PolarisedDeformation.pt E P hP).v (ov h (PolarisedDeformation.pt k P hP).v)) (ch1 (PolarisedDeformation.pt E P hP).v ω) fun w _ => continuous_ch1_and_isOfFinOrder c f w
  have u1 : UH (Hecke.one E) := fun _ => norm_one
  have e := (K.mLoc k ⟨E, h, Hecke.one E, u1⟩ P hP).2 ξ (unitary_hecke_mul₂ u1 u) fun w a b =>
    (l w (Finset.mem_insert_of_mem (AutomorphicTensorProduct.mem_placesOver₅.2 a))).trans (ch1_ne _ b)
  have h1 : hq (Hecke.one E) P = chQ (PolarisedDeformation.pt E P hP) 1 := (hq_eq_chQ_loc _ hP).trans (congrArg _ (loc_one _))
  have h2 : hq ξ P = chQ (PolarisedDeformation.pt E P hP) ω := (hq_eq_chQ_loc _ hP).trans (congrArg _ ((l _ (Finset.mem_insert_self _ _)).trans (ch1_self _ _)))
  have h3 : hq (Hecke.one E) P * hq ξ P = chQ (PolarisedDeformation.pt E P hP) ω :=
    (congrArg₂ (· * ·) h1 h2).trans ((mul_comm _ _).trans ((K.galA _ 1 0 _ 0).1 ic).2.2.2.2.2.2.2)
  have h4 : hq (Hecke.one E) P = WeilDeligneTheory.triv (PolarisedDeformation.pt E P hP).W := h1.trans (K.galA _ 0 0 0 0).2.2.2.2.2.1
  obtain ⟨A, r⟩ := R ⟨E, h, (Hecke.one E).mul ξ, unitary_hecke_mul₂ u1 u⟩
  obtain ⟨A', r'⟩ := R ⟨E, h, Hecke.one E, u1⟩
  refine ⟨_, _, Sp.base _ (mem r P hP), Sp.base _ (mem r' P hP), ?_⟩
  exact ((congrArg (fun f => _ + induceCharacter _ _ f) h4.symm).trans e).trans (congrArg (fun f => _ + induceCharacter _ _ f) h3)
end LocalLanglandsTheory.Brauer

theorem LocalLanglandsTheory.brauerInductionReduction_holds : LocalLanglandsTheory.BrauerInductionReduction := fun C K R k _ P hP => K.spanL _ _ _ (K.preG k P hP) fun y θ N le ic N0 hN => by
  obtain ⟨E, fd, v, Q, hQ, o⟩ := y
  obtain rfl : P = Q := le.2
  have : NumberField E := { to_finiteDimensional := fd }
  exact Brauer.gen C K (R k) P hP E le.1 θ N ic N0 hN
