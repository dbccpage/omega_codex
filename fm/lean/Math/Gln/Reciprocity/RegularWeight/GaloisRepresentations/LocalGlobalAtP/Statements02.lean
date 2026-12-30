import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Statements
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.PotentiallySemistable
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
section
open scoped NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LocalGlobal₂
def LocalGlobalSemisimpleAtP₂ : Prop := ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb) (hP : P.IsMaximal)
  (j : Qb →+* Ql l), 0 < m → Nice π.k → π.π.IsRegularAlgebraic → AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r → DworkFamily.St.Ind j P →
  ∃ R N, PadicHodge.IsWeilDeligneRepOf (DworkFamily.St.localGaloisSubgroup j π.k P) (DworkFamily.St.pullbackToLocalGalois j (gen r)) R N ∧ ∀ γ ∈ DworkFamily.St.localGaloisSubgroup j π.k P, DworkFamily.St.res j γ ∈ (π.pt P hP).W →
    ι (R γ).trace = chP (π.pt P hP) (π.normalizedTwistParameter P hP) (DworkFamily.St.res j γ)
def LocalGlobalAtPImplication : Prop := St.GaloisRepExistsAlmostEverywhere → LocalGlobalSemisimpleAtP₂ → St.LocalGlobalSemisimpleAtP
end RegularReciprocity.LocalGlobal₂
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace RegularReciprocity.SemisimpleCompatibilityAtP

def Hyp (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb) (j : Qb →+* Ql l) :
    Prop :=
  0 < m ∧ Nice π.k ∧ π.π.IsRegularAlgebraic ∧ AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r ∧ DworkFamily.St.Ind j P

def TrAt {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (P : Ideal Zb) (hP : P.IsMaximal) (j : Qb →+* Ql l)
    (R : DworkFamily.St.Γ l → Matrix (Fin m) (Fin m) (DworkFamily.St.PadicAlgClosure l)) (γ : DworkFamily.St.Γ l) : Prop :=
  ι (R γ).trace = chP (π.pt P hP) (π.normalizedTwistParameter P hP) (DworkFamily.St.res j γ)

def ExP : Prop := ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb)
  (j : Qb →+* Ql l), Hyp l m ι π r P j → ∃ R N, PadicHodge.IsWeilDeligneRepOf (DworkFamily.St.localGaloisSubgroup j π.k P) (DworkFamily.St.pullbackToLocalGalois j (gen r)) R N

def TraceAtNegativeDegree : Prop := ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb)
  (hP : P.IsMaximal) (j : Qb →+* Ql l), Hyp l m ι π r P j → ∀ R N, PadicHodge.IsWeilDeligneRepOf (DworkFamily.St.localGaloisSubgroup j π.k P) (DworkFamily.St.pullbackToLocalGalois j (gen r)) R N →
  ∀ γ ∈ DworkFamily.St.localGaloisSubgroup j π.k P, DworkFamily.St.res j γ ∈ (π.pt P hP).W → deg π.k P (DworkFamily.St.res j γ) < 0 → TrAt ι π P hP j R γ

def NegativeDegreeRecurrence : Prop := ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb)
  (hP : P.IsMaximal) (j : Qb →+* Ql l), Hyp l m ι π r P j → ∀ R N, PadicHodge.IsWeilDeligneRepOf (DworkFamily.St.localGaloisSubgroup j π.k P) (DworkFamily.St.pullbackToLocalGalois j (gen r)) R N →
  (∀ γ ∈ DworkFamily.St.localGaloisSubgroup j π.k P, DworkFamily.St.res j γ ∈ (π.pt P hP).W → deg π.k P (DworkFamily.St.res j γ) < 0 → TrAt ι π P hP j R γ) →
  ∀ γ ∈ DworkFamily.St.localGaloisSubgroup j π.k P, DworkFamily.St.res j γ ∈ (π.pt P hP).W → TrAt ι π P hP j R γ

theorem localGlobalSemisimpleAtP₂_of' (ex : ExP) (ng : TraceAtNegativeDegree) (al : NegativeDegreeRecurrence) : RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimpleAtP₂ := by
  intro l m _ ι π r P hP j hm hn hra a hj
  have h : Hyp l m ι π r P j := ⟨hm, hn, hra, a, hj⟩
  obtain ⟨R, N, hR⟩ := ex l m ι π r P j h
  exact ⟨R, N, hR, al l m ι π r P hP j h R N hR (ng l m ι π r P hP j h R N hR)⟩

end RegularReciprocity.SemisimpleCompatibilityAtP
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace RegularReciprocity.SemisimpleCompatibilityAtP

def PotentiallySemistableAtP : Prop := ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb)
  (j : Qb →+* Ql l), Hyp l m ι π r P j →
    ∃ F' : Fld, π.k ≤ F' ∧ FiniteDimensional ℚ F' ∧ RegularReciprocity.St.IsSemistableRep (DworkFamily.St.localGaloisSubgroup j F' P) (DworkFamily.St.pullbackToLocalGalois j (gen r))

theorem exP_of (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) (hW : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.WeilDeligneLaws p)
    (pf : PotentiallySemistableAtP) : ExP := by
  intro l m _ ι π r P j h
  obtain ⟨F', hle, fd, hs⟩ := pf l m ι π r P j h
  have hrep : IsRep (Gal π.k) r := h.2.2.2.1.1.1
  have hrl : IsRep (loc π.k P) r :=
    ⟨fun a ha b hb => hrep.1 a ha.2 b hb.2, hrep.2.mono fun g hg => hg.2⟩
  have hL : PadicHodge.IsRepL (PadicHodge.localGaloisComap j π.k P) (PadicHodge.localPullbackRep j r) := ((hT l).rep m P j π.k r h.2.2.2.2 π.fd).1 hrl
  have le : DworkFamily.St.localGaloisSubgroup j F' P ≤ DworkFamily.St.localGaloisSubgroup j π.k P := fun g hg =>
    ⟨hg.1, IntermediateField.fixingSubgroup_antitone hle hg.2⟩
  obtain ⟨R, J, hR⟩ := (hW l).ex m _ _ (DworkFamily.St.pullbackToLocalGalois j (gen r)) hL le hs
  exact ⟨R, _, hR⟩

end RegularReciprocity.SemisimpleCompatibilityAtP
end
end
