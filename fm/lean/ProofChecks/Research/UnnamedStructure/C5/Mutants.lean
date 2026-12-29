import Aleph.«0.0.2.5.3.Reflective»

namespace Aleph.Unpointed.Reflective.C5Mutants

def M01 : Prop := ∃ (f : sumModel.H → Unit) (g : Unit → sumModel.H), ∀ x, g (f x) = x
example (h : M01) : False := by
  obtain ⟨f, g, inv⟩ := h
  exact sumModel.ends.free (.inl ()) ((inv (.inr ())).symm.trans (inv (.inl ())))

def M02 : Prop := ¬ IsIso optionModel boolModel
example (h : M02) : False := h inductive_models_pair

def M03 : Prop := ∃ f : PropPair → Unit, ∀ p q, f p = f q → p = q
example (h : M03) : False := by
  obtain ⟨f, injective⟩ := h
  exact Eq.mpr (congrArg Subtype.val (injective propFalse propTrue rfl)) True.intro

def M04 : Prop := ∃ f : PropPair → Bool,
  (∀ p q, f p = f q) ∧ f propFalse = false ∧ f propTrue = true
example (h : M04) : False := by
  obtain ⟨f, constant, ff, ft⟩ := h
  exact Bool.noConfusion (ff.symm.trans ((constant propFalse propTrue).trans ft))

def M05 : Prop := ¬ Nonempty (VerdictOf true)
example (h : M05) : False := h ⟨accepted⟩

def M06 : Prop :=
  OmegaCodex.Computation.ReachCertificate.checkWord accepted.val =
    OmegaCodex.Computation.ReachCertificate.checkWord refused.val
example (h : M06) : False := checker_distinguishes_inputs h

end Aleph.Unpointed.Reflective.C5Mutants
