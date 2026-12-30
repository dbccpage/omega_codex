import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Twist.Main
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.Product
import Gln.Motives.Shtukas.AbelianVarieties.Statement.Hypotheses

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Hodge
open ShtukaTheory.Abelian ShtukaTheory.Abelian.Twist Matrix Filter Topology

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {m : ℕ}

def InVariety (β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra K Qbar) (A : AbelianVariety K) (n : ℕ)
    (τ : Representation ℚ_[ℓ] Gal(Qbar/K) (Fin n → ℚ_[ℓ])) (i : Matrix (Fin n) (Fin m) (PadicAlgCl ℓ)),
    Nonempty (TateModule A τ) ∧ Function.Injective i.mulVec ∧ ∀ᶠ γ : GalQ in 𝓝 1, ∀ σ : Gal(Qbar/K), (∀ a, σ a = γ a) →
      (LinearMap.toMatrix' (τ σ)).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) * i = i * β γ

def InVarietyOver (K : IntermediateField ℚ Qbar) (β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)) : Prop :=
  ∃ (A : AbelianVariety K) (n : ℕ) (τ : Representation ℚ_[ℓ] Gal(Qbar/K) (Fin n → ℚ_[ℓ]))
    (i : Matrix (Fin n) (Fin m) (PadicAlgCl ℓ)),
    Nonempty (TateModule A τ) ∧ Function.Injective i.mulVec ∧ ∀ (σ : Gal(Qbar/K)) (γ : GalQ), (∀ a, σ a = γ a) →
      (LinearMap.toMatrix' (τ σ)).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) * i = i * β γ

theorem InVariety.congr {β β' : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)} (h : InVariety β) (e : β =ᶠ[𝓝 1] β') :
    InVariety β' := by
  obtain ⟨K, a, b, c, A, n, τ, i, t, inj, k⟩ := h
  exact ⟨K, a, b, c, A, n, τ, i, t, inj, (k.and e).mono fun γ h σ s => (h.1 σ s).trans (congrArg (i * ·) h.2)⟩

def Spans (β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)) : Prop :=
  ∀ U ∈ 𝓝 (1 : GalQ), Submodule.span (PadicAlgCl ℓ) (β '' U) = ⊤

def IsTwistIn (V : WeightOne ℓ) (β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)) (ϑ : GalQ → PadicAlgCl ℓ) : Prop :=
  ∃ (s : Matrix (Fin V.d) (Fin m) (PadicAlgCl ℓ)) (r : Matrix (Fin m) (Fin V.d) (PadicAlgCl ℓ)), ∀ᶠ σ in 𝓝 (1 : GalQ),
    Summand ((V.E.val (rep V σ)).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))) (ϑ σ • β σ) s r

def AtSplit (Q : ℕ → AbsoluteValue Qbar ℝ → GalQ → Prop) : Prop :=
  ∃ p₀, ∀ᶠ σ in 𝓝 (1 : GalQ), ∀ p v, IsPrimeOver p v → p₀ ≤ p → IsFrob v p σ → Q p v σ

def HasSlopes (j : Qbar →+* PadicAlgCl ℓ) (β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)) (r : GalQ → ℤ) : Prop :=
  ∃ N : IntermediateField ℚ Qbar, FiniteDimensional ℚ N ∧
    AtSplit fun p v σ => ∃ a ∈ N, j a = (β σ).det ∧ ∀ c : GalQ, v (c a) = (p : ℝ) ^ (-r c)

def Odd (k : GalQ → ℤ) : Prop :=
  (∀ᶠ g in 𝓝 (1 : GalQ), ∀ c, k (c * g) = k c) ∧
    ∀ (e : Qbar →+* ℂ) (ι c : GalQ), (∀ a, e (ι a) = starRingEnd ℂ (e a)) → k (c * ι) = -k c

end

variable (ℓ : ℕ) [Fact ℓ.Prime]

def Untwist : Prop :=
  ∀ (V : WeightOne ℓ) (m : ℕ) [NeZero m] (β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)) (ϑ : GalQ → PadicAlgCl ℓ),
    V.Connected → InVariety β → Spans β → IsTwistIn V β ϑ → InVariety fun σ => ϑ σ • β σ

def Flip : Prop :=
  ∀ (m : ℕ) [NeZero m] (j : Qbar →+* PadicAlgCl ℓ) (β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)) (r k : GalQ → ℤ),
    InVariety β → Spans β → HasSlopes j β r → Odd k → (∀ c, 0 ≤ r c + m * k c ∧ r c + m * k c ≤ m) →
    ∃ ψ : GalQ → PadicAlgCl ℓ, InVariety (fun σ => ψ σ • β σ) ∧ HasSlopes j (fun σ => ψ σ • β σ) fun c => r c + m * k c

def GluedVarietyUntwist : Prop :=
  ∀ (K K' Ω : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Field Ω] [Algebra K K'] [Algebra K Ω]
    [Algebra K' Ω] [IsScalarTower K K' Ω] (W : Type) [AddCommGroup W] [Module ℚ_[ℓ] W]
    (τ : Representation ℚ_[ℓ] Gal(Ω/K) W) (τ' : Representation ℚ_[ℓ] Gal(Ω/K') W),
    (∀ σ, τ' σ = τ (σ.restrictScalars K)) → IsTate τ → IsTate τ'

def U1b : Prop :=
  ∀ (K Ω Ω' : Type) [Field K] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K Ω'] (e : Ω ≃ₐ[K] Ω') (A : AbelianVariety K)
    (W : Type) [AddCommGroup W] [Module ℚ_[ℓ] W] (τ : Representation ℚ_[ℓ] Gal(Ω/K) W)
    (τ' : Representation ℚ_[ℓ] Gal(Ω'/K) W),
    (∀ σ, τ' (e.autCongr σ) = τ σ) → TateModule A τ → Nonempty (TateModule A τ')

def U1c : Prop :=
  ∀ (m : ℕ) (β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)), InVariety β →
    ∃ F : IntermediateField ℚ Qbar, FiniteDimensional ℚ F ∧
      ∀ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K → F ≤ K → InVarietyOver K β

def U3 : Prop := NumberFieldAbelianVarietyTheorems → ShtukaTheory.Abelian.Hodge ℓ → Untwist ℓ

def U4 : Prop :=
  NumberFieldAbelianVarietyTheorems → ∀ (V : WeightOne ℓ) (m : ℕ) [NeZero m] (j : Qbar →+* PadicAlgCl ℓ)
    (β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)) (ϑ : GalQ → PadicAlgCl ℓ),
    V.Connected → InVariety β → Spans β → IsTwistIn V β ϑ →
    ∃ N : IntermediateField ℚ Qbar, FiniteDimensional ℚ N ∧ AtSplit fun _ _ σ => ∃ a ∈ N, j a = ϑ σ

def U5 : Prop :=
  NumberFieldAbelianVarietyTheorems → ∀ (m : ℕ) [NeZero m] (j : Qbar →+* PadicAlgCl ℓ) (β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)),
    InVariety β → Spans β → ∃ r, HasSlopes j β r

def U6 : Prop :=
  ∀ (H : Subgroup GalQ) (I : Type) [Finite I] (η : I → H →* PadicAlgCl ℓ) (N : ℕ) (D : Set H),
    (∀ i, Continuous (η i)) → N ≠ 0 → Dense D → (∀ σ ∈ D, ∃ i, η i σ ^ N = 1) → ∃ i, ∀ᶠ σ in 𝓝 (1 : H), η i σ = 1

def U7 : Prop := NumberFieldAbelianVarietyTheorems → Flip ℓ → Untwist ℓ

def U8 : Prop :=
  NumberFieldAbelianVarietyTheorems → ∀ (m : ℕ) (β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)), InVariety β →
    ∃ (K : IntermediateField ℚ Qbar) (_ : NumberField K) (S : Finset ℕ) (n : ℕ) (T : GalQ → Matrix (Fin n) (Fin n) ℚ_[ℓ])
      (τ : Representation ℚ_[ℓ] Gal(Qbar/K) (Fin n → ℚ_[ℓ])) (i : Matrix (Fin n) (Fin m) (PadicAlgCl ℓ))
      (q : Matrix (Fin m) (Fin n) (PadicAlgCl ℓ)), IsTate τ ∧
      (∀ (σ : Gal(Qbar/K)) (γ : GalQ), (∀ a, σ a = γ a) → LinearMap.toMatrix' (τ σ) = T γ) ∧
      IsRep K.fixingSubgroup S T ∧
      ∀ σ ∈ K.fixingSubgroup, Summand ((T σ).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))) (β σ) i q

def U9 (h : Prop) : Prop := NumberFieldAbelianVarietyTheorems → h → Flip ℓ

structure Known' : Prop where
  classicalTheorems : NumberFieldAbelianVarietyTheorems
  untwist : Untwist 2
  moduli : ∃ M : Moduli 2, M.Pairing ∧ M.HasCurves

theorem Known'.of_known (u : U3 2) (K : ShtukaTheory.Abelian.AbelianVarietyHypotheses) : Known' := ⟨K.numberFieldTheorems, K.hodge.elim (u K.numberFieldTheorems), K.moduli⟩

end AbelianMotives.ClassicalResults₂.Hodge
