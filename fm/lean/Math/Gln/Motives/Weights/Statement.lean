import Gln.Motives.SquareRootCancellation.Statement
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Weights.Statement

noncomputable section
namespace Weights.Statement
open NumberField Filter Polynomial Topology TensorProduct
export Motives.Statement (AbsoluteGaloisGroupOfRationals IsFrobenius IsInertia Cancels)

section
variable {k G V U : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

def multiplicityOf (ρ : Representation k G V) (ψ : G → k) : ℕ :=
  sSup {n | ∃ A B : Fin n → Subrepresentation ρ, (∀ i, A i < B i) ∧ (∀ i j, i < j → B i ≤ A j) ∧
    ∀ i σ, ∀ v ∈ B i, ρ σ v - ψ σ • v ∈ A i}

def IsPure [CharZero k] {ρ : Representation k G V} (A B : Subrepresentation ρ) (σ : G) (r : ℝ) : Prop :=
  ∀ z : k, (∃ v ∈ B, v ∉ A ∧ ρ σ v - z • v ∈ A) →
    IsAlgebraic ℚ z ∧ ∀ c : ℂ, aeval c (minpoly ℚ z) = 0 → ‖c‖ = r

def IsConstruction [CharZero k] (P : MvPolynomial ℤ ℚ) (ρ : Representation k G V) (τ : Representation k G U) : Prop :=
  ∀ σ, LinearMap.trace k U (τ σ) = MvPolynomial.aeval (fun j : ℤ => LinearMap.trace k V (ρ (σ ^ j))) P

def SmallTrace (g : Module.End k V) (r : ℝ) : Prop := ∃ a : ℤ, LinearMap.trace k V g = a ∧ |(a : ℝ)| ≤ r

def SmallRoots [FiniteDimensional k V] (g : Module.End k V) (r : ℝ) : Prop :=
  ∃ Q : ℤ[X], g.charpoly = Q.map (Int.castRingHom k) ∧ ∀ z : ℂ, aeval z Q = 0 → ‖z‖ ≤ r
end

variable (ℓ : ℕ) [Fact ℓ.Prime]

def χ {K L : Type} [Field K] [Field L] [Algebra K L] (σ : Gal(L/K)) : ℚ_[ℓ] :=
  (cyclotomicCharacter L ℓ σ.toRingEquiv : ℤ_[ℓ])

def χPow {K L : Type} [Field K] [Field L] [Algebra K L] (n : ℤ) (σ : Gal(L/K)) : PadicAlgCl ℓ :=
  algebraMap ℚ_[ℓ] _ (χ ℓ σ) ^ n

section
variable {ℓ} {G V : Type} [Group G] [AddCommGroup V] [Module ℚ_[ℓ] V]

def overClosure (ρ : Representation ℚ_[ℓ] G V) : Representation (PadicAlgCl ℓ) G (PadicAlgCl ℓ ⊗[ℚ_[ℓ]] V) :=
  (Module.End.baseChangeHom ℚ_[ℓ] (PadicAlgCl ℓ) V : _ →* _).comp ρ

structure IsGaloisRep (ρ : Representation ℚ_[ℓ] AbsoluteGaloisGroupOfRationals V) : Prop where
  continuous : IsContinuous ρ
  unramified : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsInertia p σ → ρ σ = 1

def Good (p₀ : ℕ) (ρ : Representation ℚ_[ℓ] AbsoluteGaloisGroupOfRationals V) (p : ℕ) : Prop :=
  p.Prime ∧ p₀ ≤ p ∧ p ≠ ℓ ∧ ∀ σ, IsInertia p σ → ρ σ = 1

structure SmallValues (f : AbsoluteGaloisGroupOfRationals → ℚ_[ℓ]) (a : ℕ → ℤ) (θ : ℝ) : Prop where
  nonneg : 0 ≤ θ
  eq : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobenius p σ → f σ = a p
  bound : ∃ C : ℝ, ∀ p : ℕ, p.Prime → |(a p : ℝ)| ≤ C * (p : ℝ) ^ θ

def MostlySmall (ρ : Representation ℚ_[ℓ] AbsoluteGaloisGroupOfRationals V) (θ : ℝ) : Prop :=
  0 ≤ θ ∧ ∃ C : ℝ, DensityOne (fun p : Nat.Primes => p.val) fun p =>
    ∀ σ, IsFrobenius p.val σ → SmallTrace (ρ σ) (C * (p.val : ℝ) ^ θ)
end

def MostPrimesBoundEveryPrime (p₀ : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] AbsoluteGaloisGroupOfRationals V) (θ : ℝ), IsGaloisRep ρ → MostlySmall ρ θ →
    ∀ p σ, Good p₀ ρ p → IsFrobenius p σ → SmallRoots (ρ σ) ((p : ℝ) ^ θ)

def TheoremB : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] AbsoluteGaloisGroupOfRationals V) (a : ℕ → ℤ) (θ : ℝ),
    IsGaloisRep ρ → SmallValues (fun σ => LinearMap.trace ℚ_[ℓ] V (ρ σ)) a θ →
    Cancels a θ (multiplicityOf (overClosure ρ) (χPow ℓ ⌊θ⌋₊))

def PurityOfConstituents (p₀ : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] AbsoluteGaloisGroupOfRationals V) (θ : ℝ), IsGaloisRep ρ → MostlySmall ρ θ →
    ∀ A B : Subrepresentation (overClosure ρ), A ⋖ B →
    ∃ w : ℤ, ∀ p σ, Good p₀ ρ p → IsFrobenius p σ → IsPure A B σ ((p : ℝ) ^ (w / 2 : ℝ))

def Alike {ℓ ℓ' : ℕ} [Fact ℓ.Prime] [Fact ℓ'.Prime] {K L V V' : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [AddCommGroup V'] [Module (PadicAlgCl ℓ') V']
    (ρ : Representation (PadicAlgCl ℓ) Gal(L/K) V) (ρ' : Representation (PadicAlgCl ℓ') Gal(L/K) V') : Prop :=
  (∀ (U U' : Type) [AddCommGroup U] [Module (PadicAlgCl ℓ) U] [FiniteDimensional (PadicAlgCl ℓ) U]
    [AddCommGroup U'] [Module (PadicAlgCl ℓ') U'] [FiniteDimensional (PadicAlgCl ℓ') U']
    (τ : Representation (PadicAlgCl ℓ) Gal(L/K) U) (τ' : Representation (PadicAlgCl ℓ') Gal(L/K) U') (P n),
    IsConstruction P ρ τ → IsConstruction P ρ' τ' → multiplicityOf τ (χPow ℓ n) = multiplicityOf τ' (χPow ℓ' n)) ∧
  (ρ.IsIrreducible → ρ'.IsSemisimpleRepresentation → ρ'.IsIrreducible)

def IndependenceOfEllOverRat (ℓ' : ℕ) [Fact ℓ'.Prime] : Prop :=
  ∀ (V V' : Type) [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    [AddCommGroup V'] [Module ℚ_[ℓ'] V'] [FiniteDimensional ℚ_[ℓ'] V']
    (ρ : Representation ℚ_[ℓ] AbsoluteGaloisGroupOfRationals V) (ρ' : Representation ℚ_[ℓ'] AbsoluteGaloisGroupOfRationals V') (θ : ℝ),
    IsGaloisRep ρ → IsGaloisRep ρ' → MostlySmall ρ θ →
    (∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobenius p σ →
      ∃ Q : ℚ[X], (ρ σ).charpoly = Q.map (Rat.castHom _) ∧ (ρ' σ).charpoly = Q.map (Rat.castHom _)) →
    Alike (overClosure ρ) (overClosure ρ')

section
variable (K : Type) [Field K] [NumberField K]

variable {ℓ K} {k V : Type} [Field k] [TopologicalSpace k] [AddCommGroup V] [Module k V]

def IsLargeUnramifiedPlace (ℓ p₀ : ℕ) (ρ : Representation k (NumberFieldGaloisGroup K) V) (v : Place K) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p₀ ≤ p ∧ p ≠ ℓ ∧ ↑p ∈ v.asIdeal ∧ ¬ (p : ℤ) ∣ NumberField.discr K ∧
    ∀ v' : Place K, ↑p ∈ v'.asIdeal → ∀ σ, IsInertiaAt v' σ → ρ σ = 1

def MostlySmallOverNumberField (ρ : Representation k (NumberFieldGaloisGroup K) V) (θ : ℝ) : Prop :=
  0 ≤ θ ∧ ∃ C : ℝ, DensityOne (ResidueFieldSize (K := K)) fun v => ∀ σ, IsFrobeniusAt v σ → SmallTrace (ρ σ) (C * (ResidueFieldSize v : ℝ) ^ θ)
end

def MostPrimesBoundEveryPrimeNumberField (p₀ : ℕ) : Prop :=
  ∀ (K V : Type) [Field K] [NumberField K] [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V) (θ : ℝ), IsNumberFieldGaloisRepresentation ρ → MostlySmallOverNumberField ρ θ →
    ∀ v σ, IsLargeUnramifiedPlace ℓ p₀ ρ v → IsFrobeniusAt v σ → SmallRoots (ρ σ) ((ResidueFieldSize v : ℝ) ^ θ)

def PurityOfConstituentsNumberField (p₀ : ℕ) : Prop :=
  ∀ (K V : Type) [Field K] [NumberField K] [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V) (θ : ℝ), IsNumberFieldGaloisRepresentation ρ → MostlySmallOverNumberField ρ θ →
    ∀ A B : Subrepresentation (overClosure ρ), A ⋖ B →
    ∃ w : ℤ, ∀ v σ, IsLargeUnramifiedPlace ℓ p₀ ρ v → IsFrobeniusAt v σ → IsPure A B σ ((ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ))

section
variable {ℓ} {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] {d : ℕ}

def HasWeight (Q : Place K → M[X]) (S : Finset (Place K)) (w : ℕ) : Prop :=
  ∀ v ∉ S, ∀ e, ∀ α ∈ rootsIn e (Q v), ‖α‖ = (ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ)

def HasEuler (r : Place K → Multiset ℂ) (S : Finset (Place K)) (z L : ℂ) : Prop :=
  HasProd (fun v : {v // v ∉ S} => ((r v).map fun α => 1 - α * (ResidueFieldSize v.val : ℂ) ^ (-z)).prod⁻¹) L

def IsSatoTateGroup (j : PadicAlgCl ℓ →+* ℂ) (ρ : Representation (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (Fin d → PadicAlgCl ℓ)) :
    Subgroup (GL (Fin d) ℂ) → Prop :=
  Maximal fun H => IsCompact (H : Set (GL (Fin d) ℂ)) ∧ ∀ P : MvPolynomial (Option (Fin d × Fin d)) ℂ,
    (∀ σ, P.eval (fun x => j (x.elim (χPow ℓ 1 σ) fun i => (ρ σ).toMatrix' i.1 i.2)) = 0) →
    ∀ g ∈ H, P.eval (fun x => x.elim 1 fun i => g i.1 i.2) = 0

open MeasureTheory in
def ObeysSatoTate (P : Place K → ℂ[X]) (w : ℕ) (j : PadicAlgCl ℓ →+* ℂ)
    (ρ : Representation (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (Fin d → PadicAlgCl ℓ)) : Prop :=
  (∃ H, IsSatoTateGroup j ρ H) ∧ ∀ H, IsSatoTateGroup j ρ H →
    ∀ [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
      (f : (ℕ → ℂ) → ℂ), Continuous f →
      Tendsto (fun x : ℕ => (∑ᶠ (v : Place K) (_ : ResidueFieldSize v ≤ x),
          f ((P v).scaleRoots ((ResidueFieldSize v : ℝ) ^ (-w / 2 : ℝ) : ℝ)).coeff) / Nat.card {v : Place K // ResidueFieldSize v ≤ x})
        atTop (𝓝 (∫ g, f g.val.val.charpoly.coeff ∂μ))

def IsCompleted (r : Place K → Multiset ℂ) (Λ : ℂ → ℂ) : Prop :=
  Meromorphic Λ ∧ ∃ (S : Finset (Place K)) (g : ℂ → ℂ) (x : ℝ), Differentiable ℂ g ∧
    ∀ z : ℂ, x < z.re → HasEuler r S z (g z * Λ z)

structure IsCuspidal (d : ℕ) (w : ℝ) (r : Place K → Multiset ℂ) (Λ : ℂ → ℂ) : Prop where
  central : ∀ᶠ v in cofinite, ‖(r v).prod‖ = (ResidueFieldSize v : ℝ) ^ (d * w / 2)
  rankinSelberg : ∃ (S : Finset (Place K)) (R : ℂ → ℂ) (x : ℝ) (c : ℂ), DifferentiableOn ℂ R {z | 1 + w < z.re} ∧
    (∀ z : ℂ, x < z.re → HasEuler (fun v => (r v ×ˢ r v).map fun a => a.1 * star a.2) S z (R z)) ∧
    c ≠ 0 ∧ Tendsto (fun t : ℝ => t * R (1 + w + t)) (𝓝[>] 0) (𝓝 c)
  completed : IsCompleted r Λ
  equation : ∃ Λ' ε : ℂ → ℂ, IsCompleted (fun v => (r v).map star) Λ' ∧ Differentiable ℂ ε ∧ (∀ z, ε z ≠ 0) ∧
    Λ =ᶠ[codiscrete ℂ] fun z => ε z * Λ' (1 + w - z)
end

def LFunctionZeroFreeHalfPlane : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] (d w : ℕ) (Q : Place K → M[X])
    (ρ : Reps ℓ K M d) (S : Finset (Place K)), IsSystem Q ρ → HasWeight Q S w →
    ∃ m : ℕ, (∀ ι, m = if Even w then multiplicityOf (ρ ι) (χPow ℓ (w / 2 : ℕ)) else 0) ∧ ∀ e : M →+* ℂ,
      (∃ C : ℕ, (fun x : ℝ => (∑ᶠ (v : Place K) (_ : ResidueFieldSize v ≤ x),
          (rootsIn e (Q v)).sum * (Real.log (ResidueFieldSize v) / (ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ) : ℝ)) - m * x)
        =O[atTop] fun x : ℝ => √x * Real.log x ^ C) ∧
      ∃ F : ℂ → ℂ, (∀ z : ℂ, (1 + w) / 2 < z.re → DifferentiableAt ℂ F z ∧ F z ≠ 0) ∧
        ∀ z : ℂ, 1 + w / 2 < z.re → HasEuler (fun v => rootsIn e (Q v)) S z (F z / (z - (1 + w / 2)) ^ m)

def SatoTateTheorem : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] (d w : ℕ) (Q : Place K → M[X])
    (ρ : Reps ℓ K M d) (S : Finset (Place K)) (ι : M →+* PadicAlgCl ℓ) (j : PadicAlgCl ℓ →+* ℂ),
    IsSystem Q ρ → HasWeight Q S w → (ρ ι).IsSemisimpleRepresentation →
    ObeysSatoTate (fun v => (Q v).map (j.comp ι)) w j (ρ ι)

def IsJointSatoTateGroup {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] {r : ℕ} {d : Fin r → ℕ} (j : PadicAlgCl ℓ →+* ℂ)
    (ρ : ∀ i, Representation (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (Fin (d i) → PadicAlgCl ℓ)) :
    Subgroup (GL (Σ i, Fin (d i)) ℂ) → Prop :=
  Maximal fun H => IsCompact (H : Set (GL (Σ i, Fin (d i)) ℂ)) ∧
    ∀ P : MvPolynomial (Option ((Σ i, Fin (d i)) × Σ i, Fin (d i))) ℂ,
    (∀ σ, P.eval (fun x => j (x.elim (χPow ℓ 1 σ) fun a =>
      Matrix.blockDiagonal' (fun i => (ρ i σ).toMatrix') a.1 a.2)) = 0) →
    ∀ g ∈ H, P.eval (fun x => x.elim 1 fun a => g a.1 a.2) = 0

open MeasureTheory in
def JointSatoTateTheorem : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] (r : ℕ) (d w : Fin r → ℕ)
    (Q : Fin r → Place K → M[X]) (ρ : ∀ i, Reps ℓ K M (d i)) (S : Finset (Place K))
    (ι : M →+* PadicAlgCl ℓ) (j : PadicAlgCl ℓ →+* ℂ),
    (∀ i, IsSystem (Q i) (ρ i)) → (∀ i, HasWeight (Q i) S (w i)) → (∀ i, (ρ i ι).IsSemisimpleRepresentation) →
    (∃ H, IsJointSatoTateGroup j (ρ · ι) H) ∧ ∀ H, IsJointSatoTateGroup j (ρ · ι) H →
      ∀ [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
        (f : (Fin r → ℕ → ℂ) → ℂ), Continuous f →
        Tendsto (fun x : ℕ => (∑ᶠ (v : Place K) (_ : ResidueFieldSize v ≤ x),
            f fun i => (((Q i v).map (j.comp ι)).scaleRoots ((ResidueFieldSize v : ℝ) ^ (-w i / 2 : ℝ) : ℝ)).coeff) /
              Nat.card {v : Place K // ResidueFieldSize v ≤ x})
          atTop (𝓝 (∫ g, f (fun i => (g.val.val.blockDiag' i).charpoly.coeff) ∂μ))

def IndependenceOfEllNumberField (ℓ' : ℕ) [Fact ℓ'.Prime] : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] (d : ℕ) (Q : Place K → M[X])
    (ρ : Reps ℓ K M d) (ρ' : Reps ℓ' K M d), IsSystem Q ρ → IsSystem Q ρ' → ∀ ι ι', Alike (ρ ι) (ρ' ι')

def CuspFormTheorem : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] (d : ℕ) (w : ℝ) (Q : Place K → M[X])
    (ρ : Reps ℓ K M d) (e : M →+* ℂ) (Λ : ℂ → ℂ), 0 < d → IsSystem Q ρ →
    IsCuspidal d w (fun v => rootsIn e (Q v)) Λ →
    (∀ᶠ v in cofinite, ∀ α ∈ rootsIn e (Q v), ‖α‖ = (ResidueFieldSize v : ℝ) ^ (w / 2)) ∧
    (∀ ι, (ρ ι).IsIrreducible) ∧
    ∀ z, 0 < meromorphicOrderAt Λ z → z.re = (1 + w) / 2

section
variable {ℓ} {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V] {d : ℕ}

structure IsLikeCohomology (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V) (Q : Place K → ℤ[X]) (S : Finset (Place K))
    (w : ℕ) : Prop where
  galois : IsNumberFieldGaloisRepresentation ρ
  charpoly : ∀ᶠ v in cofinite, ∀ σ, IsFrobeniusAt v σ → (ρ σ).charpoly = (Q v).map (Int.castRingHom _)
  pure : ∀ v ∉ S, ∀ α ∈ (Q v).aroots ℂ, ‖α‖ = (ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ)

def IsSemisimplification (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V)
    (τ : Representation (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (Fin d → PadicAlgCl ℓ)) : Prop :=
  IsNumberFieldGaloisRepresentation τ ∧ τ.IsSemisimpleRepresentation ∧ ∀ σ, (τ σ).charpoly = (ρ σ).charpoly.map (algebraMap _ _)
end

def TheoremD : Prop :=
  ∀ (K V : Type) [Field K] [NumberField K] [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V) (Q : Place K → ℤ[X]) (S : Finset (Place K)) (w : ℕ),
    IsLikeCohomology ρ Q S w →
    (∃ (m : ℕ) (F : ℂ → ℂ), (∀ z : ℂ, (1 + w) / 2 < z.re → DifferentiableAt ℂ F z ∧ F z ≠ 0) ∧
      ∀ z : ℂ, 1 + w / 2 < z.re → HasEuler (fun v => (Q v).aroots ℂ) S z (F z / (z - (1 + w / 2)) ^ m)) ∧
    (∃ τ, IsSemisimplification (d := Module.finrank ℚ_[ℓ] V) ρ τ) ∧
    ∀ τ j, IsSemisimplification (d := Module.finrank ℚ_[ℓ] V) ρ τ →
      ObeysSatoTate (fun v => (Q v).map (Int.castRingHom ℂ)) w j τ

end Weights.Statement
