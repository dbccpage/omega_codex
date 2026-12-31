import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.HalfTwistStatement

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Hodge
open ShtukaTheory.Abelian ShtukaTheory.Abelian.Twist Filter Topology

def Reads {ℓ : ℕ} [Fact ℓ.Prime] {m : ℕ} {K : Type} [Field K] [NumberField K] [Algebra K Qbar]
    (ι : AlgebraicClosure K ≃ₐ[K] Qbar) (t : MainClauses.AbelianCuspForms.Rep K ℓ m)
    (β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)) : Prop :=
  ∀ᶠ γ : GalQ in 𝓝 1, ∀ σ : MainClauses.AbelianCuspForms.GaloisGroup K, (∀ x, ι (σ x) = γ (ι x)) → β γ = (t σ).val

variable (ℓ : ℕ) [Fact ℓ.Prime]

def U5a : Prop :=
  NumberFieldAbelianVarietyTheorems → ∀ (K : Type) [Field K] [NumberField K] [Algebra K Qbar] (ι : AlgebraicClosure K ≃ₐ[K] Qbar)
    (κ : PadicAlgCl ℓ →+* ℂ) (j : Qbar →+* PadicAlgCl ℓ) (P : MainClauses.AbelianCuspForms.Pair K ℂ) (ψ : P.E →+* PadicAlgCl ℓ)
    (m d : ℕ) (t : MainClauses.AbelianCuspForms.Rep K ℓ m) (β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)),
    κ.comp ψ = P.E.subtype → MainClauses.AbelianCuspForms.Constituent P.A (P.lam ψ) d t → Reads ι t β →
    ∃ r : GalQ → ℕ, HasSlopes j β (fun c => r c) ∧ ∀ (c : GalQ) (φ : P.E →+* ℂ),
      (∀ (a : Qbar) (x : P.E), κ (j a) = x → φ x = κ (j (c a))) →
      (along P φ).LieDim ((κ.comp j).comp (algebraMap K Qbar)) (d * r c)

def U5b : Prop :=
  NumberFieldAbelianVarietyTheorems → ∀ (m : ℕ) [NeZero m] (κ : PadicAlgCl ℓ →+* ℂ) (β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)),
    InVariety β → Spans β →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra K Qbar) (ι : AlgebraicClosure K ≃ₐ[K] Qbar)
      (P : MainClauses.AbelianCuspForms.Pair K ℂ) (ψ : P.E →+* PadicAlgCl ℓ) (d : ℕ) (t : MainClauses.AbelianCuspForms.Rep K ℓ m),
      κ.comp ψ = P.E.subtype ∧ MainClauses.AbelianCuspForms.Constituent P.A (P.lam ψ) d t ∧ Reads ι t β

end AbelianMotives.ClassicalResults₂.Hodge
