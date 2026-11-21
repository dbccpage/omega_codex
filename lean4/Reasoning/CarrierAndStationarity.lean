/-! Source slices and target mappings are recorded in the companion proof table. -/
namespace Reasoning.CarrierAndStationarity

universe u v w z

structure PrimitiveDifference (α : Type u) (β : Type v) where
  δ : α → α → β
  Zero : β → Prop
  zero_refl : ∀ x : α, Zero (δ x x)
  zero_symm : ∀ x y : α, Zero (δ x y) → Zero (δ y x)
  zero_trans : ∀ x y z : α, Zero (δ x y) → Zero (δ y z) → Zero (δ x z)

def PrimitiveDifference.ZeroRel {α : Type u} {β : Type v} (P : PrimitiveDifference α β) (x y : α) : Prop :=
  P.Zero (P.δ x y)

def PrimitiveDifference.InvariantCongruent {α : Type u} {β : Type v} {γ : Type w} (P : PrimitiveDifference α β) (φ : α → γ) : Prop :=
  ∀ x y : α, P.ZeroRel x y → φ x = φ y

def b2i (b : Bool) : Int := if b then 1 else 0

def localProduct (e1 e2 : Bool) : Int := b2i e1 * b2i e2

def carrierKernelPD {Ω : Type u} {P : Type v} (π : Ω → P) :
    PrimitiveDifference Ω Prop where
  δ := fun a b => π a = π b
  Zero := fun h => h
  zero_refl := fun _ => rfl
  zero_symm := fun _ _ h => h.symm
  zero_trans := fun _ _ _ hxy hyz => hxy.trans hyz

structure Composed (Ω₁ : Type u) (Ω₂ : Type v) where
  g1 : Ω₁
  g2 : Ω₂

def jointCarrier {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) : Composed Ω₁ Ω₂ → P₁ × P₂ :=
  fun c => (π₁ c.g1, π₂ c.g2)

def jointCarrierPD {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) :
    PrimitiveDifference (Composed Ω₁ Ω₂) Prop :=
  carrierKernelPD (jointCarrier π₁ π₂)

def localProductComposed {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool) :
    Composed Ω₁ Ω₂ → Int :=
  fun c => localProduct (e₁ (π₁ c.g1)) (e₂ (π₂ c.g2))

theorem recover_I3 {A : Type u} {B : Type v} {P : Type w} {Q : Type z}
    (p : A → P) (q : B → Q) (a : P → Bool) (b : Q → Bool) :
    (jointCarrierPD p q).InvariantCongruent (localProductComposed p q a b) := by
  intro x y same
  exact congrArg (fun pair : P × Q => localProduct (a pair.1) (b pair.2)) same

def activationDerivativeExpression
    (capability capabilityDeriv defect defectDeriv : Int) : Int :=
  capabilityDeriv * (1 - defect) - capability * defectDeriv

theorem activation_derivative_formula
    (capability capabilityDeriv defect defectDeriv : Int) :
    activationDerivativeExpression
      capability capabilityDeriv defect defectDeriv =
        capabilityDeriv * (1 - defect) - capability * defectDeriv := by
  rfl

theorem activation_first_order_condition
    (capability capabilityDeriv defect defectDeriv : Int)
    (h :
      activationDerivativeExpression
        capability capabilityDeriv defect defectDeriv = 0) :
    capabilityDeriv * (1 - defect) = capability * defectDeriv := by
  unfold activationDerivativeExpression at h
  exact Int.sub_eq_zero.mp h
/-- Both archived equalities hold even if the supplied derivative entry for
the constant capability function is 7. Neither equality validates this entry. -/
theorem arbitrary_derivative_label :
    activationDerivativeExpression 1 7 0 0 = 7 ∧ (7:Int) ≠ 0 := by decide

end Reasoning.CarrierAndStationarity
