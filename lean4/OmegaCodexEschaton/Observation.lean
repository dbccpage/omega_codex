import ZeroEquivalence

/-! Observer primitives for the Eschaton lessons. The observer supplies the
comparison, the meaning of zero and three laws. Unary descent specializes
the maintained setoid results in `OmegaCodex.ZeroEquivalence`. -/
set_option autoImplicit false

namespace OmegaCodexEschaton.Observation

universe u v w
variable {X : Type u} {R : Type v} {Y : Type w}

structure Observer (X : Type u) (R : Type v) where
  delta : X → X → R
  Zero : R → Prop
  zero_refl : ∀ x, Zero (delta x x)
  zero_symm : ∀ {x y}, Zero (delta x y) → Zero (delta y x)
  zero_trans : ∀ {x y z}, Zero (delta x y) → Zero (delta y z) → Zero (delta x z)

def ZeroRel (O : Observer X R) (x y : X) : Prop := O.Zero (O.delta x y)

def obsSetoid (O : Observer X R) : Setoid X where
  r := ZeroRel O
  iseqv := ⟨O.zero_refl, fun h => O.zero_symm h, fun h k => O.zero_trans h k⟩

def ObsQuotient (O : Observer X R) := Quotient (obsSetoid O)

def project (O : Observer X R) (x : X) : ObsQuotient O := Quotient.mk (obsSetoid O) x

def ClassConstant (O : Observer X R) (f : X → Y) : Prop :=
  ∀ x y, ZeroRel O x y → f x = f y

def descend (O : Observer X R) (f : X → Y) (h : ClassConstant O f) : ObsQuotient O → Y :=
  OmegaCodex.ZeroEquivalence.unaryFactor (obsSetoid O) f h

theorem descend_project (O : Observer X R) (f : X → Y) (h : ClassConstant O f) (x : X) :
    descend O f h (project O x) = f x := rfl

theorem descends_iff (O : Observer X R) (f : X → Y) :
    (∃ F : ObsQuotient O → Y, ∀ x, F (project O x) = f x) ↔ ClassConstant O f :=
  OmegaCodex.ZeroEquivalence.unary_descends_iff (obsSetoid O) f

theorem factor_unique (O : Observer X R) (f : X → Y) (h : ClassConstant O f)
    (F : ObsQuotient O → Y) (hF : ∀ x, F (project O x) = f x) : F = descend O f h :=
  OmegaCodex.ZeroEquivalence.unaryFactor_unique (obsSetoid O) f h F hF

def kernelObs (view : X → R) : Observer X (R × R) where
  delta x y := (view x, view y)
  Zero p := p.1 = p.2
  zero_refl _ := rfl
  zero_symm h := h.symm
  zero_trans h k := h.trans k

theorem kernel_zeroRel (view : X → R) (x y : X) :
    ZeroRel (kernelObs view) x y ↔ view x = view y := Iff.rfl

#print axioms Observer
#print axioms Observer.mk
#print axioms Observer.delta
#print axioms Observer.Zero
#print axioms Observer.zero_refl
#print axioms Observer.zero_symm
#print axioms Observer.zero_trans
#print axioms ZeroRel
#print axioms obsSetoid
#print axioms ObsQuotient
#print axioms project
#print axioms ClassConstant
#print axioms descend
#print axioms descend_project
#print axioms descends_iff
#print axioms factor_unique
#print axioms kernelObs
#print axioms kernel_zeroRel

end OmegaCodexEschaton.Observation
