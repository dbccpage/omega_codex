import Gln.Results.Clauses.AutomorphicForms.NewformSatoTate.Statement

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter FontaineMazurTheory.SatoTate FontaineMazurTheory.Elliptic
open GeneralLinearForms.MainStatements₂ (PrimeSum CuspidalRep)
open GeneralLinearForms.MainStatements₂.Classical2 (Kind Normal two nm)
open GeneralLinearForms.MainStatements₂.Sato2 (IsDihedral LawIn UnitaryGroupProduct₃ Monomial)

namespace MainClauses.ArithmeticGeometry.Joint
open Law

variable {K : Type} [Field K] [NumberField K] {J : Type} [Fintype J]

structure Independent (x : J → RamanujanSelberg.Pl K → ℝ) (μ : Measure ℝ) : Prop where
  mean (f : (J → ℝ) → ℂ) : Continuous f → HasNaturalMean (fun v => f (x · v)) (∫ t, f t ∂Measure.pi fun _ => μ)
  density (a b : J → ℝ) : HasDensity {v | ∀ i, x i v ∈ Set.Icc (a i) (b i)} (∏ i, μ.real (Set.Icc (a i) (b i)))
  error (P : MvPolynomial J ℂ) : PrimeSum (fun v => P.eval fun i => (x i v : ℂ)) fun X => (∫ t : J → ℝ, P.eval (fun i => (t i : ℂ)) ∂Measure.pi fun _ => μ) * X

def IsJointSatoTateGroup₂ (α : J → RamanujanSelberg.Pl K → Multiset ℂ) (S : Set (UnitaryGroupProduct₃ fun _ : J => 2)) : Prop := (∃ Γ, LawIn (fun _ => 2) α Γ) ∧ ∀ Γ, LawIn (fun _ => 2) α Γ → Γ = S

def Twisted (a b : RamanujanSelberg.Pl K → ℂ) : Prop := ∃ η : CuspidalRep K, η.n = 1 ∧ ∀ᶠ v in cofinite, a v = (η.roots v).sum * b v

def eigenvalues (W : WeierstrassCurve K) (v : RamanujanSelberg.Pl K) : Multiset ℂ := two (2 * normalisedTrace W v) 1

def Curves : Prop := ∀ (K : Type) [Field K] [NumberField K] (J : Type) [Fintype J] (W : J → WeierstrassCurve K) [∀ i, (W i).IsElliptic],
  (∀ i (e : K →+* ℂ) α, ¬HasComplexMultiplier ((W i).map e) α) → let a i v : ℂ := traceAt (W i) v
    (∀ i j, Twisted (a i) (a j) ↔ ∀ᶠ v in cofinite, |traceAt (W i) v| = |traceAt (W j) v|) ∧
    ((Pairwise fun i j => ¬Twisted (a i) (a j)) ↔ Independent (fun i => normalisedTrace (W i)) semicircle) ∧
    ((Pairwise fun i j => ¬Twisted (a i) (a j)) → IsJointSatoTateGroup₂ (fun i => eigenvalues (W i)) {U | ∀ i, (U i).val.det = 1})

def Newforms : Prop := ∀ (J : Type) [Fintype J] (κ : J → Kind) (N : J → ℕ) (χ : ∀ i, DirichletCharacter ℂ (N i)) (f : J → _) (b : J → ℕ → ℂ) (e : J → ℕ) (η : J → ℂ),
  (∀ i, Normal (κ i) (χ i) (f i) (b i) (e i) (η i) ∧ (κ i).s ≠ 0 ∧ ¬IsDihedral (b i)) → let a i (v : RamanujanSelberg.Pl ℚ) := b i (nm v)
    (∀ i j, Twisted (a i) (a j) ↔ ∀ᶠ v in cofinite, ‖a i v‖ = ‖a j v‖) ∧
    (∀ s : J → ℂ → ℂ, (∀ i c, s i c ^ 2 = c) → ((Pairwise fun i j => ¬Twisted (a i) (a j)) ↔ Independent (fun i v => (eigenvalue (χ i) (b i) (s i) v).re) semicircle)) ∧
    ((Pairwise fun i j => ¬Twisted (a i) (a j)) → IsJointSatoTateGroup₂ (fun i v => two (a i v) (χ i (nm v))) {U | ∃ m : ℕ, ∀ i, (U i).val.det = χ i m})

def DihedralNewforms : Prop := ∀ (κ : Kind) (N : ℕ) (χ : DirichletCharacter ℂ N) f b e η, Normal κ χ f b e η → κ.s ≠ 0 → IsDihedral b →
  let α (_ : Unit) (v : RamanujanSelberg.Pl ℚ) := two (b (nm v)) (χ (nm v))
  (∃ Γ, LawIn (fun _ => 2) α Γ) ∧ ∀ Γ, LawIn (fun _ => 2) α Γ → Monomial (Γ.map (Pi.evalMonoidHom _ ())) ∧
    (χ = 1 → ∃ g : GL (Fin 2) ℂ, ∀ x : GL (Fin 2) ℂ, (∃ y ∈ Γ, (y ()).val = x.val) ↔ g * x * g⁻¹ ∈ NormaliserU1)

def Laws : Prop := Curves ∧ Newforms ∧ DihedralNewforms

end MainClauses.ArithmeticGeometry.Joint
