import ConversionClosure
import ForkSchemas

namespace Owe200.PublishedPrinciples.Fork

open Lean Owe200.TargetEnvironment

/-- A proof of a named statement uses the released logical declarations.
    Other safe declarations can occur anywhere in the checked stream. -/
def vocabulary : Schema → List Declaration
  | .em | .wlem => [sourceDecl% False, sourceDecl% Not, sourceDecl% Or]
  | .boolComp => [sourceDecl% Bool, sourceDecl% Exists, sourceDecl% Iff, sourceDecl% Eq]
  | .uniqueBool => [sourceDecl% Bool, sourceDecl% Exists, sourceDecl% Eq]
  | .unique => [sourceDecl% Exists, sourceDecl% Eq]

def HasStatement (ds : List Declaration) (s : Schema) : Prop :=
  ∀ d ∈ named s :: vocabulary s, d ∈ ds

def statement (s : Schema) : Expr :=
  .const ((named s).getTopLevelNames.headD .anonymous) []

/-- Interpretation in the fiber of the chosen model for this closed statement.
    Its type code is the value of the named proposition. -/
structure StatementModel (D : Type v) (s : Schema) where
  eval : Expr → Option D
  member : D → D → Prop
  code : D
  recognizes : eval (statement s) = some code
  truth : (∃ x, member x code) ↔ Forces s

/-- A conditional negative result. The open premise asks for soundness of
    every successful native leaf in the permitted environment and context. -/
theorem no_proof_at_refuted_schema {D : Type v} {s : Schema} {seed : Kernel.Environment}
    {ds : List Declaration} (source : HasStatement ds s) (m : StatementModel D s)
    (sound : HasStatement ds s → ∀ {x y A}, Judgment seed ds [] [] x y A → Valid m.eval m.member x y A)
    (refuted : s = .em ∨ s = .wlem ∨ s = .boolComp) :
    ¬ ∃ p, Conversion seed ds [] [] p p (statement s) := by
  rintro ⟨p, h⟩
  obtain ⟨x, _, _, _, typeEq, member⟩ := conversion_sound (fun h => sound source h) h
  cases Option.some.inj (m.recognizes.symm.trans typeEq)
  have forced := m.truth.mp ⟨x, member⟩
  rcases refuted with rfl | rfl | rfl
  · exact negative_cases.1 forced
  · exact negative_cases.2.1 forced
  · exact negative_cases.2.2 forced

#print axioms no_proof_at_refuted_schema

end Owe200.PublishedPrinciples.Fork
