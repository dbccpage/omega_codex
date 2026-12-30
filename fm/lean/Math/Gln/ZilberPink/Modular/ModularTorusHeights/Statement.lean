import Mathlib
import Gln.AbelianVarieties.IsogenyEstimate.Statement
import Gln.ZilberPink.ModularCurves.Statement
import Gln.ZilberPink.ModularCurves.Defs
import Gln.ZilberPink.ModularCurves.GeneralField.Statements
import Gln.ZilberPink.Modular.Statement
import Gln.ZilberPink.Modular.StatementModularTorus

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.MixedModularTorusHeights

open ZilberPinkModular

noncomputable section

def NonconstantCoordinates {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) : Set (Fin n ⊕ Fin k) :=
  {w | ∀ a : ZilberPinkModularCurves.Qb, (MvPolynomial.X w - MvPolynomial.C a : ModularTorusPolynomialRing n k) ∉ p}

def pX {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) : Ideal (MvPolynomial (Fin n) ZilberPinkModularCurves.Qb) :=
  p.comap (MvPolynomial.rename (R := ZilberPinkModularCurves.Qb) (Sum.inl : Fin n → Fin n ⊕ Fin k))

def supAbs {k : ℕ} (a : Fin k → ℤ) : ℕ :=
  Finset.univ.sup fun j => (a j).natAbs

def minor2 {k : ℕ} (a a' : Fin k → ℤ) (j j' : Fin k) : ℤ :=
  a j * a' j' - a j' * a' j

def CurveElimination : Prop :=
  ∀ (n k : ℕ) (p : Ideal (ModularTorusPolynomialRing n k)), IsModularTorusCurve p → ∀ v ∈ NonconstantCoordinates p, ∀ F : ModularTorusPolynomialRing n k, F ∉ p →
    ∃ (w : Polynomial ZilberPinkModularCurves.Qb) (G : Polynomial (Polynomial ZilberPinkModularCurves.Qb)), w ≠ 0 ∧
      Polynomial.aeval (MvPolynomial.X v : ModularTorusPolynomialRing n k) w -
          F * Polynomial.evalEval (MvPolynomial.X v) F
            (G.map (Polynomial.mapRingHom (algebraMap ZilberPinkModularCurves.Qb (ModularTorusPolynomialRing n k)))) ∈ p

def FZ : Prop :=
  ∀ (n k : ℕ) (p : Ideal (ModularTorusPolynomialRing n k)), IsModularTorusCurve p → ∀ F : ModularTorusPolynomialRing n k, F ∉ p →
    {P | P ∈ ModularTorusZeroSet p ∧ MvPolynomial.aeval P F = 0}.Finite ∧
      ∀ P ∈ ModularTorusZeroSet p, MvPolynomial.aeval P F = 0 → ∀ v, IsAlgebraic ℚ (P v)

def DirichletSimultaneousApproximation : Prop :=
  ∀ (k : ℕ) (θ : Fin k → ℝ) (Q : ℕ), 1 ≤ Q →
    ∃ (u : ℕ) (b : Fin k → ℤ), 1 ≤ u ∧ u ≤ Q ^ k ∧
      ∀ j : Fin k, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ)

def HeightMulLe : Prop :=
  ∀ u v : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ v → IsogenyEstimate.hgt (u * v) ≤ IsogenyEstimate.hgt u + IsogenyEstimate.hgt v

def HeightAddLe : Prop :=
  ∀ u v : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ v →
    IsogenyEstimate.hgt (u + v) - Real.log 2 ≤ IsogenyEstimate.hgt u + IsogenyEstimate.hgt v

def HeightZpowEq : Prop :=
  ∀ (u : ℂ) (m : ℤ), IsAlgebraic ℚ u → IsogenyEstimate.hgt (u ^ m) = |(m : ℝ)| * IsogenyEstimate.hgt u

def H0conj : Prop :=
  ∀ u : ℂ, IsAlgebraic ℚ u → ∀ u' : ℂ, Polynomial.aeval u' (minpoly ℚ u) = 0 →
    Real.log ‖u'‖ ≤ ((minpoly ℚ u).natDegree : ℝ) * IsogenyEstimate.hgt u

def H0root : Prop :=
  ∀ f : Polynomial ℂ, f ≠ 0 → (∀ i : ℕ, IsAlgebraic ℚ (f.coeff i)) →
    ∀ α : ℂ, f.eval α = 0 →
      IsogenyEstimate.hgt α ≤ (∑ i ∈ Finset.range (f.natDegree + 1), IsogenyEstimate.hgt (f.coeff i)) +
        Real.log (f.natDegree : ℝ)

def LagrangeInterpolationHeightBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ) (R : Polynomial ℂ) (B : ℝ), R.natDegree ≤ e →
    (∀ a : ℕ, a ≤ e → IsAlgebraic ℚ (R.eval (a : ℂ)) ∧ IsogenyEstimate.hgt (R.eval (a : ℂ)) ≤ B) →
      ∀ i : ℕ, IsAlgebraic ℚ (R.coeff i) ∧
        IsogenyEstimate.hgt (R.coeff i) ≤ C * ((e : ℝ) + 1) ^ 2 * (B + Real.log ((e : ℝ) + 2))

def H0 : Prop := HeightMulLe ∧ HeightAddLe ∧ HeightZpowEq ∧ H0conj ∧ H0root ∧ LagrangeInterpolationHeightBound

def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ (m : ℕ) (Φ : Polynomial (Polynomial ℂ)), m ≤ N ^ 4 ∧ Φ.Monic ∧
    Φ.natDegree ≤ m ∧ (∀ i : ℕ, (Φ.coeff i).natDegree ≤ m) ∧
      ∀ x y : ℂ, Polynomial.evalEval x y Φ = 0 ↔ ZilberPinkModularCurves.ModRel N x y

def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x y : ℂ), ZilberPinkModularCurves.ModRel N x y → IsAlgebraic ℚ x →
    IsogenyEstimate.hgt y ≤ C * (IsogenyEstimate.hgt x + Real.log (N : ℝ) + 1)

def H3 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (ModularTorusPolynomialRing n k)), IsModularTorusCurve p → NotInProperSpecial p →
    ∃ C : ℝ, 0 < C ∧ ∀ P ∈ OpenAlgebraicPoints p, ∀ (i i' : Fin n) (N : ℕ), ZilberPinkModularCurves.Rel N (modularCoordinates₂ P) i i' →
      ∃ v : Fin n, (v = i ∨ v = i') ∧ Sum.inl v ∈ NonconstantCoordinates p ∧
        IsogenyEstimate.hgt (P (Sum.inl v)) ≤ C * (N : ℝ) ^ 40

def H4 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (ModularTorusPolynomialRing n k)), IsModularTorusCurve p → ∀ v ∈ NonconstantCoordinates p,
    ∃ (C : ℝ) (E : Set (Fin n ⊕ Fin k → ℂ)), 0 < C ∧ E.Finite ∧
      ∀ P ∈ OpenAlgebraicPoints p, P ∉ E → ∀ w : Fin n ⊕ Fin k, IsogenyEstimate.hgt (P w) ≤ C * (IsogenyEstimate.hgt (P v) + 1)

def H5 : Prop :=
  ∀ (G : Polynomial (Polynomial ℂ)) (δ : ℕ),
    (∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) → (∀ i : ℕ, (G.coeff i).natDegree ≤ δ) →
      ∃ C : ℝ, ∀ φ y : ℂ, IsAlgebraic ℚ φ → Polynomial.evalEval φ y G = 0 →
        G.map (Polynomial.evalRingHom φ) ≠ 0 → IsogenyEstimate.hgt y ≤ (δ : ℝ) * IsogenyEstimate.hgt φ + C

def BlockH : Prop := H0 → H1 → H2 → H3 ∧ H4 ∧ H5

def L1 : Prop :=
  ∀ α : ℂ, α ≠ 0 → IsAlgebraic ℚ α → (∀ m : ℕ, 0 < m → α ^ m ≠ 1) →
    1 / (50 * ((minpoly ℚ α).natDegree : ℝ) ^ 3) ≤ IsogenyEstimate.hgt α

def L2 : Prop :=
  ∀ (ζ : ℂ) (m d : ℕ), 0 < m → ζ ^ m = 1 → (minpoly ℚ ζ).natDegree ≤ d →
    orderOf ζ ≤ 2 * d ^ 2

def L3a : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a : Fin k → ℤ) (H : ℝ) (Q : ℕ),
    (∀ j : Fin k, P (Sum.inr j) ≠ 0) → (∀ j : Fin k, IsAlgebraic ℚ (P (Sum.inr j))) →
      (∀ j : Fin k, IsogenyEstimate.hgt (P (Sum.inr j)) ≤ H) → a ≠ 0 → torusLaurentMonomial a P = 1 → 1 ≤ Q →
        ∃ b : Fin k → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ (Q : ℤ) ^ k) ∧ (∀ j, a j = 0 → b j = 0) ∧
          (∀ j, (a j).natAbs = supAbs a → b j ≠ 0) ∧
            IsogenyEstimate.hgt (torusLaurentMonomial b P) ≤ (k : ℝ) * H / (Q : ℝ)

def L3b : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a : Fin k → ℤ) (H : ℝ) (Q d : ℕ)
    (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F → Module.finrank ℚ F ≤ d →
      (∀ j : Fin k, P (Sum.inr j) ∈ F) → (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
        (∀ j : Fin k, IsogenyEstimate.hgt (P (Sum.inr j)) ≤ H) → a ≠ 0 → torusLaurentMonomial a P = 1 → 1 ≤ Q →
          50 * (k : ℝ) * H * (d : ℝ) ^ 3 < (Q : ℝ) →
            ∃ c : Fin k → ℤ, c ≠ 0 ∧ torusLaurentMonomial c P = 1 ∧
              (∀ j, |c j| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧ (∀ j, a j = 0 → c j = 0) ∧
                (∀ j, (a j).natAbs = supAbs a → c j ≠ 0)

def L4a : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a a' : Fin k → ℤ), (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
    LinearIndependent ℤ ![a, a'] → torusLaurentMonomial a P = 1 → torusLaurentMonomial a' P = 1 →
      ∃ (j j' : Fin k) (c c' : Fin k → ℤ), j ≠ j' ∧ minor2 a a' j j' ≠ 0 ∧
        (∀ l l' : Fin k, |minor2 a a' l l'| ≤ |minor2 a a' j j'|) ∧
          c j = minor2 a a' j j' ∧ c j' = 0 ∧ c' j = 0 ∧ c' j' = minor2 a a' j j' ∧
            (∀ l, |c l| ≤ |minor2 a a' j j'|) ∧ (∀ l, |c' l| ≤ |minor2 a a' j j'|) ∧
              torusLaurentMonomial c P = 1 ∧ torusLaurentMonomial c' P = 1

def L4b : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a a' : Fin k → ℤ) (H : ℝ) (Q d : ℕ)
    (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F → Module.finrank ℚ F ≤ d →
      (∀ j : Fin k, P (Sum.inr j) ∈ F) → (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
        (∀ j : Fin k, IsogenyEstimate.hgt (P (Sum.inr j)) ≤ H) → LinearIndependent ℤ ![a, a'] →
          torusLaurentMonomial a P = 1 → torusLaurentMonomial a' P = 1 → 1 ≤ Q → 50 * (k : ℝ) * H * (d : ℝ) ^ 3 < (Q : ℝ) →
            ∃ (j j' : Fin k) (c c' : Fin k → ℤ), j ≠ j' ∧ c j ≠ 0 ∧ c j' = 0 ∧ c' j = 0 ∧
              c' j' ≠ 0 ∧ (∀ l, |c l| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧
                (∀ l, |c' l| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧ torusLaurentMonomial c P = 1 ∧ torusLaurentMonomial c' P = 1

def BlockL : Prop := L1 → L2 → L3a → L4a → L3b ∧ L4b

def ContractionPrimeKrullDimOne : Prop :=
  ∀ (n k : ℕ) (p : Ideal (ModularTorusPolynomialRing n k)), IsModularTorusCurve p → (∃ i : Fin n, Sum.inl i ∈ NonconstantCoordinates p) →
    (pX p).IsPrime ∧ ringKrullDim (MvPolynomial (Fin n) ZilberPinkModularCurves.Qb ⧸ pX p) = 1

def ContractionNotSpecial : Prop :=
  ∀ (n k : ℕ) (p : Ideal (ModularTorusPolynomialRing n k)), NotInProperSpecial p → ZilberPinkModularCurves.NotSpecial (pX p)

def ProjectionMemZeroLocusContraction : Prop :=
  ∀ (n k : ℕ) (p : Ideal (ModularTorusPolynomialRing n k)), ∀ P ∈ ModularTorusZeroSet p, modularCoordinates₂ P ∈ ZilberPinkModularCurves.ComplexZeroSet (pX p)

def ProjectionHasFiniteFibres : Prop :=
  ∀ (n k : ℕ) (p : Ideal (ModularTorusPolynomialRing n k)), IsModularTorusCurve p → (∃ i : Fin n, Sum.inl i ∈ NonconstantCoordinates p) →
    ∀ x : Fin n → ℂ, {P | P ∈ ModularTorusZeroSet p ∧ modularCoordinates₂ P = x}.Finite

def ConstantCoordsGiveEmptySet : Prop :=
  ∀ (n k : ℕ) (p : Ideal (ModularTorusPolynomialRing n k)), NotInProperSpecial p → (∀ i : Fin n, Sum.inl i ∉ NonconstantCoordinates p) → ModularModularPoints p = ∅

def MainStatementOfContractionSteps : Prop :=
  ZilberPinkModularCurves.ZilberPinkModularCurves₂ → ContractionPrimeKrullDimOne → ContractionNotSpecial → ProjectionMemZeroLocusContraction → ProjectionHasFiniteFibres → ConstantCoordsGiveEmptySet → ZilberPinkModular.MM

def ContractionDimOneImplication : Prop := CurveElimination → ContractionPrimeKrullDimOne

def SmallRelationOfDirichlet : Prop := DirichletSimultaneousApproximation → L3a

def BlockL_v2 : Prop := L1 → L2 → DirichletSimultaneousApproximation → L4a → L3a ∧ L3b ∧ L4b

def MainStatementOfCurveElimination : Prop := ZilberPinkModularCurves.ZilberPinkModularCurves₂ → CurveElimination → ContractionNotSpecial → ProjectionHasFiniteFibres → ConstantCoordsGiveEmptySet → ZilberPinkModular.MM

theorem projectionMemZeroLocusContraction_holds : ProjectionMemZeroLocusContraction := by
  intro n k p P hP
  have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
  show ∀ F ∈ pX p, MvPolynomial.aeval (modularCoordinates₂ P) F = 0
  intro F hF
  have h := hP' _ (Ideal.mem_comap.mp hF)
  rw [MvPolynomial.aeval_rename] at h
  exact h

example : IsAlgClosed ZilberPinkModularCurves.Qb := inferInstance

theorem minor2_swap {k : ℕ} (a a' : Fin k → ℤ) (j j' : Fin k) :
    minor2 a a' j' j = - minor2 a a' j j' := by
  unfold minor2; ring

theorem natAbs_le_supAbs {k : ℕ} (a : Fin k → ℤ) (j : Fin k) : (a j).natAbs ≤ supAbs a :=
  Finset.le_sup (f := fun j => (a j).natAbs) (Finset.mem_univ j)

theorem pX_isPrime_of_curve {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) (hp : IsModularTorusCurve p) : (pX p).IsPrime := by
  have : p.IsPrime := hp.1
  unfold pX
  exact Ideal.comap_isPrime _ _

theorem dir_fin_zero (θ : Fin 0 → ℝ) (Q : ℕ) :
    ∃ (u : ℕ) (b : Fin 0 → ℤ), 1 ≤ u ∧ u ≤ Q ^ 0 ∧
      ∀ j : Fin 0, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ) :=
  ⟨1, fun j => j.elim0, le_rfl, by rw [pow_zero], fun j => j.elim0⟩

theorem maninMumford_v2_of (h : MainStatementOfContractionSteps) (hc : ContractionDimOneImplication) : MainStatementOfCurveElimination :=
  fun hZP hCT hNS hF hC => h hZP (hc hCT) hNS projectionMemZeroLocusContraction_holds hF hC

theorem blockL_v2_of (h : BlockL) (h3 : SmallRelationOfDirichlet) : BlockL_v2 :=
  fun h1 h2 hD h4 => ⟨h3 hD, (h h1 h2 (h3 hD) h4).1, (h h1 h2 (h3 hD) h4).2⟩

end

end ZilberPinkModular.MixedModularTorusHeights
