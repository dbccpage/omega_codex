import LGGR.PrimitiveDifference

namespace Reasoning.PacketQuotients

universe u v w z

def localProduct (x y : Bool) : Int := (if x then 1 else 0) * (if y then 1 else 0)

def carrierKernelPD {Ω : Type u} {P : Type v} (π : Ω → P) :
    OmegaCore.PrimitiveDifference Ω Prop where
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
    OmegaCore.PrimitiveDifference (Composed Ω₁ Ω₂) Prop :=
  carrierKernelPD (jointCarrier π₁ π₂)

def localProductComposed {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool) :
    Composed Ω₁ Ω₂ → Int :=
  fun c => localProduct (e₁ (π₁ c.g1)) (e₂ (π₂ c.g2))

-- OWE-3267

theorem local_product_invariant {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool) :
    (jointCarrierPD π₁ π₂).InvariantCongruent
      (localProductComposed π₁ π₂ e₁ e₂) := by
  intro a b hab
  have hpi : jointCarrier π₁ π₂ a = jointCarrier π₁ π₂ b := hab
  have h1 : π₁ a.g1 = π₁ b.g1 := congrArg Prod.fst hpi
  have h2 : π₂ a.g2 = π₂ b.g2 := congrArg Prod.snd hpi
  unfold localProductComposed
  rw [h1, h2]

-- OWE-3268

theorem diagnostic_pair_factors_when_Eg_invariant
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    (hEg : (jointCarrierPD π₁ π₂).InvariantCongruent Eg) :
    ∃ F : (jointCarrierPD π₁ π₂).ResidualQuotient → Int × Bool,
      ∀ c : Composed Ω₁ Ω₂,
        F ((jointCarrierPD π₁ π₂).classOf c)
          = (localProductComposed π₁ π₂ e₁ e₂ c, Eg c) := by
  have hInv :
      (jointCarrierPD π₁ π₂).InvariantCongruent
        (fun c => (localProductComposed π₁ π₂ e₁ e₂ c, Eg c)) :=
    (OmegaCore.PrimitiveDifference.invariantCongruent_pair_iff
        (jointCarrierPD π₁ π₂) (localProductComposed π₁ π₂ e₁ e₂) Eg).mpr
      ⟨local_product_invariant π₁ π₂ e₁ e₂, hEg⟩
  exact (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
    (jointCarrierPD π₁ π₂) (fun c => (localProductComposed π₁ π₂ e₁ e₂ c, Eg c))).mpr hInv

-- OWE-3269

theorem Eg_no_factor_through_packet_quotient_of_mixed
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hmix : Eg c ≠ Eg c') :
    ¬ (∃ F : (jointCarrierPD π₁ π₂).ResidualQuotient → Bool,
        ∀ x : Composed Ω₁ Ω₂,
          F ((jointCarrierPD π₁ π₂).classOf x) = Eg x) := by
  have hz : (jointCarrierPD π₁ π₂).ZeroRel c c' := hclass
  exact OmegaCore.PrimitiveDifference.invariantFactor_no_factor_of_zeroRel_ne
    (jointCarrierPD π₁ π₂) Eg hz hmix

end Reasoning.PacketQuotients
