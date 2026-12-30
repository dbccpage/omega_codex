import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.SecondHypotheses

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian Matrix Polynomial
open ComplexMultiplication (Mx Sep Tor cls act Carries IsCM)
open CanonicalThetaHeight (HasProjectiveHeightLe cst)
open SiegelFamily (sym siegel pos HasPeriod chg Frames Pts Equations)
open scoped Real

variable {g : ℕ}

def ex (z : ℂ) : ℂ := Complex.exp (2 * π * Complex.I * z)

def SiegelHeight (τ : sym g) (a : HomologyBasisIndex g → ℚ) : ℂ := cst τ a * ex (-(∑ i, (a (.inl i) : ℂ) * a (.inr i)) / 2)

def frac (N : ℕ) (y : HomologyBasisIndex g → ℤ) (i : HomologyBasisIndex g) : ℚ := y i / N

def thetaConstantOfLevel (M : ℕ) (τ : sym g) (c : HomologyBasisIndex g → Fin M) : ℂ := SiegelHeight τ fun i => (c i : ℕ) / M

def Cong (N : ℕ) (A B : Mx g ℤ) : Prop := ∃ w, A - B = N • w

def Par {ι : Type} (x y : ι → ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ x = c • y

structure ConjugatesThetaConstants (σ : ℂ ≃+* ℂ) (τ τ' : sym g) (u : ℕ → Mx g ℤ) : Prop where
  src : τ ∈ siegel g
  tgt : τ' ∈ siegel g
  coh (N N') : 0 < N' → N ∣ N' → Cong N (u N) (u N')
  mul (N : ℕ) : 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧ Cong N ((u N)ᵀ * J (Fin g) ℤ * u N) (k • J (Fin g) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, σ (SiegelHeight τ (frac N y)) = κ * SiegelHeight τ' (frac N (u N' *ᵥ y))

def Rel (τ τ' : sym g) (γ : Mx g ℤ) : Prop := γᵀ * J (Fin g) ℤ * γ = J (Fin g) ℤ ∧
  ∃ L : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ a, L (pos τ a) = pos τ' (intMat ℝ γ *ᵥ a)

def Lev (q : ℕ → Prop) : Prop := ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M, 0 < M → M₀ ∣ M → q M

def SzAt (g M : ℕ) : Prop := ∃ A : ℕ, ∀ τ ∈ siegel g, ∀ (k : IntermediateField ℚ ℂ) [NumberField k] (y : (HomologyBasisIndex g → Fin M) → k),
  ex (1 / (8 * M ^ 2)) ∈ k → Par (thetaConstantOfLevel M τ) (fun c => y c) → Height.logHeight y ≤ Module.finrank ℚ k *
    (A * ((1 + Real.log (Module.finrank ℚ k)) ^ A + Real.log |(NumberField.discr k : ℝ)| / Module.finrank ℚ k))

def CanonicalLiftFirstCondition : Prop := ∀ g, Lev (SzAt g)

def MkAt (g M : ℕ) : Prop := ∀ σ : ℂ ≃+* ℂ, σ (ex (1 / (2 * M ^ 2))) = ex (1 / (2 * M ^ 2)) → ∀ τ ∈ siegel g,
  ∃ τ' u, ConjugatesThetaConstants σ τ τ' u ∧ Cong (2 * M ^ 2) (u (2 * M ^ 2)) 1 ∧ Par (σ ∘ thetaConstantOfLevel M τ) (thetaConstantOfLevel M τ')

def CanonicalLiftSecondCondition : Prop := ∀ g, Lev (MkAt g)

def IgusaTransformationFormula : Prop := ∀ (g M : ℕ) (τ τ' : sym g) (γ), 0 < M → 2 ∣ M → τ ∈ siegel g → τ' ∈ siegel g → Rel τ τ' γ → Cong (2 * M ^ 2) γ 1 →
  Par (thetaConstantOfLevel M τ) (thetaConstantOfLevel M τ')

def AHensel : Prop := ∀ (k : Type) [Field k] [NumberField k], Real.log |(NumberField.discr k : ℝ)| ≤ Module.finrank ℚ k *
  ∑ q ∈ (NumberField.discr k).natAbs.primeFactors, (Real.log q + Real.log (Module.finrank ℚ k))

def Inert (e : Qbar →+* ℂ) (q : ℕ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∃ (w : AbsoluteValue Qbar ℝ) (ρ : GalQ), IsPrimeOver q w ∧ IsFrob w 1 ρ ∧ ∀ a, σ (e a) = e (ρ a)

def AUnram : Prop := ∀ (k : IntermediateField ℚ ℂ) [NumberField k] (e : Qbar →+* ℂ) (q : ℕ), q.Prime →
  (∀ σ, Inert e q σ → ∀ a ∈ k, σ a = a) → ¬ (q : ℤ) ∣ NumberField.discr k

def InertiaFixesRootsOfUnity₂ : Prop := ∀ (e : Qbar →+* ℂ) (q n : ℕ) (σ : ℂ ≃+* ℂ) (ζ : ℂ), Inert e q σ → ¬ q ∣ n → ζ ^ n = 1 → σ ζ = ζ

def AOrbit : Prop := ∀ (ι : Type) [Fintype ι] (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (y : ι → ℂ) (S : Finset (ι → ℂ)),
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → σ ∘ y ∈ S) → FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range y)) ∧
    Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range y)) ≤ S.card * Module.finrank ℚ K

structure Gram (F : Mx g ℤ) (Q : ℤ[X]) (Δ : ℕ) : Prop where
  sep : Sep Q
  root : aeval F Q = 0
  degree : Q.natDegree ≤ 2 * g
  pos : 0 < Δ
  dual (t) : t ∈ Algebra.adjoin ℚ {intMat ℚ F} → (∀ i : ℕ, ∃ n : ℤ, (intMat ℚ F ^ i * t).trace = n) → ∃ w, Δ • t = intMat ℚ w
  fixed (q w) (ρ : GalQ) : IsPrimeOver q w → ¬ q ∣ Δ → IsFrob w 1 ρ → ∀ a : Qbar, aeval a Q = 0 → ρ a = a

def GramFormPowerBound : Prop := ∀ g, ∃ C : ℕ, ∀ (p : ℕ) (P : ℤ[X]) (F : Mx g ℤ), 2 ≤ p → Ordinary p P → aeval F P = 0 → ∃ Q Δ, Gram F Q Δ ∧ Δ ≤ p ^ C

def IsComplexMultiplicationPoint (p : ℕ) (j : ℝ[X]) (τ : sym g) : Prop := τ ∈ siegel g ∧ ∃ F : Mx g ℤ, Fᵀ * J (Fin g) ℤ * F = p • J (Fin g) ℤ ∧
  ∀ a, pos τ (aeval (intMat ℝ F) j *ᵥ a) = Complex.I • pos τ a

def ASmall : Prop := ∀ g, ∃ C : ℕ, ∀ (p : ℕ) (j : ℝ[X]) (τ : sym g) (F : Mx g ℤ), 2 ≤ p → τ ∈ siegel g → Fᵀ * J (Fin g) ℤ * F = p • J (Fin g) ℤ →
  (∀ a, pos τ (aeval (intMat ℝ F) j *ᵥ a) = Complex.I • pos τ a) → ∃ U : Mx g ℤ, IsUnit U ∧ ∀ i k,
    ((Uᵀ * J (Fin g) ℤ * U) i k).natAbs ≤ p ^ C ∧ ((Uᵀ * J (Fin g) ℤ * F * U) i k).natAbs ≤ p ^ C

def ACount : Prop := ∀ g N : ℕ, 0 < N → ∃ C : ℕ, ∀ (p : ℕ) (j : ℝ[X]), 2 ≤ p → ∃ S : Finset (sym g), S.card ≤ p ^ C ∧
  ∀ τ, IsComplexMultiplicationPoint p j τ → ∃ τ' ∈ S, τ' ∈ siegel g ∧ ∃ γ, Rel τ τ' γ ∧ Cong N γ 1

def fld (M : ℕ) (τ : sym g) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ
  (Set.range fun o : Option ((HomologyBasisIndex g → Fin M) × (HomologyBasisIndex g → Fin M)) => o.elim (ex (1 / (8 * M ^ 2))) fun c => thetaConstantOfLevel M τ c.1 / thetaConstantOfLevel M τ c.2)

def AHeight : Prop := ∀ g M C : ℕ, 0 < M → 4 ∣ M → SzAt g M → ∃ A : ℕ, ∀ (p n : ℕ) (e : Qbar →+* ℂ), ∀ τ ∈ siegel g, 2 ≤ p → 0 < n → n ≤ p ^ C →
  FiniteDimensional ℚ (fld M τ) → Module.finrank ℚ (fld M τ) ≤ p ^ C → (∀ q σ, ¬ q ∣ 30 * M * n → Inert e q σ → Par (σ ∘ thetaConstantOfLevel M τ) (thetaConstantOfLevel M τ)) →
  HasProjectiveHeightLe (fun a : HomologyBasisIndex g → Fin 4 => cst τ fun i => (a i : ℕ) / 4) (A * (1 + Real.log p) ^ A)

section
variable {ℓ : ℕ} [Fact ℓ.Prime] (X : Family ℓ g)

def Per (z : Fin X.m → ℂ) (T : Mx g ℤ) (τ : sym g) : Prop := IsUnit T ∧ HasPeriod (chg (X.period z) T) τ

def ConjugateThetaPointMem : Prop := ∀ (z) (σ : ℂ ≃+* ℂ) κ T τ τ' u, X.IsPointOfBase z → Carries X σ z κ → Per X z T τ → ConjugatesThetaConstants σ τ τ' u →
  ∃ T', Per X (σ ∘ z) T' τ' ∧ ∀ (N : ℕ) (t : Tor g), 0 < N → N • t = 0 → κ (act T t) = act (T' * u N) t

def Good : Prop := ∀ (p : ℕ) P j (D : DeligneModule g p P j) e x f r w, Sep P → IsCM X D e x f → IsPrimeOver r w → 7 ≤ r →
  ∃ x' f', IsCM X D e x' f' ∧ ∀ i, w (x' i) ≤ 1

def Inertia : Prop := ∀ (p : ℕ) Q j (D : DeligneModule g p Q j) (e : Qbar →+* ℂ) x f (Δ r : ℕ) w (ρ : GalQ) (σ : ℂ →+* ℂ) κ, Gram D.F Q Δ → IsCM X D e x f →
  IsPrimeOver r w → r ≠ ℓ → ¬ r ∣ Δ → (∀ i, w (x i) ≤ 1) → IsFrob w 1 ρ → (∀ a, σ (e a) = e (ρ a)) → Carries X σ (e ∘ x) κ →
  ∃ f', IsCM X D e (ρ ∘ x) f' ∧ ∀ (t) (m : ℕ), ¬ r ∣ m → m • t = 0 → κ (act f t) = act f' t

def Unramified (M : ℕ) : Prop := ∀ (p : ℕ) Q j (D : DeligneModule g p Q j) e x f (Δ : ℕ) T τ q σ, Gram D.F Q Δ → IsCM X D e x f →
  τ ∈ siegel g → Per X (e ∘ x) T τ → ¬ q ∣ 30 * M * Δ → Inert e q σ → Par (σ ∘ thetaConstantOfLevel M τ) (thetaConstantOfLevel M τ)

def SameType : Prop := ∀ (p : ℕ) Q j (D : DeligneModule g p Q j) e x f T τ τ' u (σ : ℂ ≃+* ℂ), Sep Q → IsCM X D e x f → Per X (e ∘ x) T τ →
  ConjugatesThetaConstants σ τ τ' u → (∀ a : ℂ, aeval a Q = 0 → σ a = a) → IsComplexMultiplicationPoint p j τ'

def Degree (M : ℕ) : Prop := ∃ C : ℕ, ∀ (p : ℕ) Q j (D : DeligneModule g p Q j) e x f T τ, 2 ≤ p → Sep Q → Q.natDegree ≤ 2 * g → IsCM X D e x f →
  τ ∈ siegel g → Per X (e ∘ x) T τ → FiniteDimensional ℚ (fld M τ) ∧ Module.finrank ℚ (fld M τ) ≤ p ^ C

def Small : Prop := ∃ A : ℕ, ∀ (p : ℕ) P j (D : DeligneModule g p P j) e x f T τ, 2 ≤ p → Ordinary p P → IsCM X D e x f →
  τ ∈ siegel g → Per X (e ∘ x) T τ → HasProjectiveHeightLe (fun a : HomologyBasisIndex g → Fin 4 => cst τ fun i => (a i : ℕ) / 4) (A * (1 + Real.log p) ^ A)
end

def CanonicalLiftComparisonStatement : Prop := ∀ (g : ℕ) (X : Family 2 g) (Φ : Frames X 3), Equations Φ → CanonicalThetaHeight.Act Φ → ConjugateThetaPointMem X

def FInertia : Prop := ∀ (X : ∀ g, Family 2 g) (g : ℕ), 0 < g → Basic' (X g) → Pairing' X → ComplexMultiplication.Conj (X g) → ComplexMultiplication.FrobTrace (X g) → ComplexMultiplication.FrobRed (X g) →
  ComplexMultiplication.EtaleKernel (X g) → Inertia (X g)

def FUnramified : Prop := ∀ (g M : ℕ) (X : Family 2 g), 0 < M → 2 ∣ M → MkAt g M → ComplexMultiplication.Conj X → ConjugateThetaPointMem X → Good X → Inertia X → Unramified X M

def FType : Prop := ∀ (g : ℕ) (X : Family 2 g), ComplexMultiplication.Conj X → ConjugateThetaPointMem X → SameType X

def FDegree : Prop := ∀ (g M : ℕ) (X : Family 2 g), 0 < M → 2 ∣ M → MkAt g M → SameType X → Degree X M

def HGood : Prop := ∀ (W : VersalFamily.Witness 2 3) (g : ℕ), Basic' (W.family g) → Good (W.family g)

def HSmall : Prop := ∀ (W : VersalFamily.Witness 2 3) (g : ℕ), 0 < g → Basic' (W.family g) → Small (W.family g)

def Lifts (W : VersalFamily.Witness 2 3) : Prop := ∀ p v P (e : Qbar →+* ℂ), IsPrimeOver p v → Ordinary p P →
  ∃ j : ℝ[X], P.map (Int.castRingHom ℝ) ∣ j ^ 2 + 1 ∧ ∀ g, 0 < g → (W.family g).p₀ ≤ p →
    ∀ D : DeligneModule g p P j, ∃ x f, (W.family g).IsLift D v e x f

def HFinal : Prop := ∀ W : VersalFamily.Witness 2 3, (∀ g, 0 < g → Basic' (W.family g)) → Lifts W → CanonicalLifts W

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
