import Init

/--
Partial scaffold only; not a compiled proof file.
This records the intended fragment:
- raw de Bruijn syntax
- typing and definitional equality judgments
- fork-diagram semantics
- soundness statements
- unprovability statements for EM/WLEM/BoolComp

The missing part is the full Lean 4.33.1 proof development.
-/

-- placeholder namespace
namespace OWE200

inductive World where
  | root | left | right

-- raw syntax skeleton
inductive Expr : Type where
  | var   : Nat → Expr
  | sort  : Expr              -- Prop / Type 0 stratification marker
  | pi    : Expr → Expr → Expr
  | lam   : Expr → Expr
  | app   : Expr → Expr → Expr
  | bool  : Expr
  | trueE : Expr
  | falseE : Expr
  | ifE   : Expr → Expr → Expr → Expr
  | falseElim : Expr → Expr → Expr
  | orE   : Expr → Expr → Expr
  | inl   : Expr → Expr
  | inr   : Expr → Expr
  | orRec : Expr → Expr → Expr → Expr → Expr
  | existsE : Expr → Expr → Expr
  | pair  : Expr → Expr → Expr
  | eqE   : Expr → Expr → Expr → Expr
  | reflE : Expr → Expr
  | quot  : Expr → Expr → Expr
  | quotMk : Expr → Expr → Expr
  | quotLift : Expr → Expr → Expr → Expr
  | quotInd  : Expr → Expr → Expr → Expr
  | propextE : Expr
  | quotSoundE : Expr

inductive WfCtx : List Expr → Prop where
  | nil : WfCtx []

inductive HasType : List Expr → Expr → Expr → Prop where
  -- skeleton only
  | var : True → HasType [] (Expr.var 0) Expr.sort

inductive DefEq : List Expr → Expr → Expr → Expr → Prop where
  -- skeleton only
  | refl : True → DefEq [] Expr.sort Expr.sort Expr.sort

-- intended semantic structure placeholders
structure ForkSem where
  carrier : World → Type

-- soundness statements (intended, not proved here)
-- theorem soundness_hasType ... := by
-- theorem soundness_defEq ... := by
-- theorem no_EM ... := by
-- theorem no_WLEM ... := by
-- theorem no_BoolComp ... := by

end OWE200
