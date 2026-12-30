import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.IntegralFrobeniusEigenvalues
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.Statements
open scoped Matrix Classical
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.CrystallineLimits
open SemistableCompatibility
section loc
open T
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
variable (p : ℕ) [Fact p.Prime]
def SubLat : Prop := ∀ (n h k : ℕ) (H : Subgroup (Γ p)) (σ : Γ p → GL (Fin n) ℤ_[p]) (L : Submodule ℤ_[p] (Fin n → ℤ_[p])),
  IsSemistableBoundedWeights H σ h → (∀ x : Fin n → ℤ_[p], (p : ℤ_[p]) ^ k • x ∈ L) →
  (∀ g ∈ H, ∀ x ∈ L, (σ g).val *ᵥ x ∈ L ∧ (σ g)⁻¹.val *ᵥ x ∈ L) →
  ∃ (X Y : Matrix (Fin n) (Fin n) ℤ_[p]) (σ' : Γ p → GL (Fin n) ℤ_[p]), IsSemistableBoundedWeights H σ' h ∧
    (∀ g ∈ H, (σ g).val * X = X * (σ' g).val) ∧ X * Y = (p : ℤ_[p]) ^ k • (1 : Matrix _ _ _) ∧
    Y * X = (p : ℤ_[p]) ^ k • (1 : Matrix _ _ _) ∧ ∀ x, x ∈ L ↔ ∃ a, x = X *ᵥ a
def AdmissibleLatticeFiniteSum : Prop := ∀ (J : Type) [Fintype J] (n : J → ℕ) (h : ℕ) (H : Subgroup (Γ p)) (σ : ∀ j, Γ p → GL (Fin (n j)) ℤ_[p]),
  (∀ j, IsSemistableBoundedWeights H (σ j) h) → ∃ (s : ℕ) (τ : Γ p → GL (Fin s) ℤ_[p]) (I : ∀ j, Matrix (Fin s) (Fin (n j)) ℤ_[p])
    (R : ∀ j, Matrix (Fin (n j)) (Fin s) ℤ_[p]), IsSemistableBoundedWeights H τ h ∧ (∀ j g, (τ g).val * I j = I j * (σ j g).val) ∧
    (∀ j g, R j * (τ g).val = (σ j g).val * R j) ∧ (∀ j, R j * I j = 1) ∧ (∀ i j, i ≠ j → R i * I j = 0) ∧ ∑ j, I j * R j = 1
def IsQuotientOfAdmissibleLattice₂ {N : ℕ} (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin N) ℤ_[p]) (h m : ℕ) : Prop :=
  ∃ (n : ℕ) (σ : Γ p → GL (Fin n) ℤ_[p]) (G : Matrix (Fin N) (Fin n) ℤ_[p]) (U : Matrix (Fin n) (Fin N) ℤ_[p]),
    IsSemistableBoundedWeights H σ h ∧ (∀ g ∈ H, DvdMatrix ((p : ℤ_[p]) ^ m) ((ρ g).val * G - G * (σ g).val)) ∧ DvdMatrix ((p : ℤ_[p]) ^ m) (G * U - 1)
def TLz : Prop := ∀ (N h : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin N) ℤ_[p]), IsOpen (H : Set (Γ p)) →
  (∀ m, IsQuotientOfAdmissibleLattice₂ p H ρ h m) → IsSemistableBoundedWeights H ρ h
def TLq : Prop := ∀ (N h m : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin N) ℤ_[p]) (J : Type) [Fintype J] (n : J → ℕ)
  (σ : ∀ j, Γ p → GL (Fin (n j)) ℤ_[p]) (U : ∀ j, Matrix (Fin (n j)) (Fin N) ℤ_[p]) (D : Set (Γ p)), BreuilKisin.Hom H ρ →
  (∀ j, BreuilKisin.Hom H (σ j) ∧ IsSemistableBoundedWeights H (σ j) h) → D ⊆ H →
  (∀ g ∈ H, ∀ M : ℕ, ∃ x ∈ D, DvdMatrix ((p : ℤ_[p]) ^ M) ((ρ g).val - (ρ x).val) ∧
    ∀ j, DvdMatrix ((p : ℤ_[p]) ^ M) ((σ j g).val - (σ j x).val)) →
  (∀ c : Γ p →₀ (Fin N → ℤ_[p]), (∀ g ∈ c.support, g ∈ D) →
    (∀ j, (c.sum fun g x => (σ j g).val *ᵥ (U j *ᵥ x)) = 0) →
    ∀ i, (p : ℤ_[p]) ^ m ∣ (c.sum fun g x => (ρ g).val *ᵥ x) i) → IsQuotientOfAdmissibleLattice₂ p H ρ h m
def TorsionLiu : Prop := ∀ (N : ℕ) (lo hi : ℤ) (H : Subgroup (Γ p)) (ρ : LRep p N), lo ≤ hi → IsRepL H ρ → IsIntegralRepOn H ρ →
  (∀ (m s : ℕ) (x : Fin s → Fin N → Qp p), (∀ i a, ‖x i a‖ ≤ 1) →
    ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, LRep p (n j)) (u : ∀ j, Fin s → Fin (n j) → Qp p)
      (D : Set (Γ p)), D ⊆ H ∧ (H : Set (Γ p)) ⊆ closure D ∧ (∀ j, SWt H (σ j) (Set.Icc lo hi) ∧ IsIntegralRepOn H (σ j) ∧ ∀ i a, ‖u j i a‖ ≤ 1) ∧
      ∀ c : Γ p →₀ (Fin s → ℤ_[p]), (∀ g ∈ c.support, g ∈ D) →
        (∀ j, (c.sum fun g y => (σ j g).val *ᵥ ∑ i, y i • u j i) = 0) →
        ∀ a, ‖(c.sum fun g y => (ρ g).val *ᵥ ∑ i, y i • x i) a‖ ≤ ‖(p : Qp p)‖ ^ m) →
  SWt H ρ (Set.Icc lo hi)
def TorsionLiuIntegralReduction : Prop := PeriodInvariants₂ p → PeriodFormalOperations p → SemistableLimitOverPadicInt p → SqP p → SubLat p → AdmissibleLatticeFiniteSum p → TLz p
def TorsionLiuRationalReduction : Prop := PeriodInvariants₂ p → PeriodFormalOperations p → SubLat p → AdmissibleLatticeFiniteSum p → TLq p
def TorsionLiuFromParts : Prop := PeriodInvariants₂ p → PeriodFormalOperations p → SemistableIntegralPeriods p → SqP p → TLz p → TLq p → TorsionLiu p
end loc

section glob
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLifting.X
variable {p : ℕ} [Fact p.Prime]
def Small (m : ℕ) {a b : Type} (X : Matrix a b (Ql p)) : Prop := ∀ i j, ‖X i j‖ ≤ ‖(p : Ql p)‖ ^ m
def PlaceLocalWeightRangeComparison : Prop := ∀ (p : ℕ) [Fact p.Prime], T.SemistableRepLaws p → ∀ (N : ℕ) (lo hi : ℤ) (k : Fld) (P : Ideal Zb) (r : Rep N (Ol p)), LocalLiftingRing.At p k P →
  IsRep (loc k P) r → ∀ j : Qb →+* Ql p, PadicHodge.Ind j P →
    (IsSemistableWeightsInRange N lo hi k P r ↔ SWt (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j r) (Set.Icc lo hi))
def ModBox : Prop := ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (lo hi : ℤ) (k : Fld) (P : Ideal Zb) (r : Rep N (Ol p)) (d : Ol p),
  lo ≤ hi → LocalLiftingRing.At p k P → IsRep (loc k P) r → d ≠ 0 →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, Rep (n j) (Ol p)) (U : ∀ j, Matrix (Fin (n j)) (Fin N) (Ol p))
    (D : Set G), D ⊆ loc k P ∧ (loc k P : Set G) ⊆ closure D ∧
    (∀ j, IsSemistableWeightsInRange (n j) lo hi k P (σ j)) ∧ ∀ c : G →₀ (Fin N → Ol p), (∀ g ∈ c.support, g ∈ D) →
      (∀ j, (c.sum fun g x => (σ j g).val *ᵥ (U j *ᵥ x)) = 0) →
      ∀ i, (p : Ol p) ^ m ∣ d * (c.sum fun g x => (r g).val *ᵥ x) i) → IsSemistableWeightsInRange N lo hi k P r
def AlgBox : Prop := ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (lo hi : ℤ) (k : Fld) (P : Ideal Zb) (r : Rep N (Ol p)) (d : Ql p),
  lo ≤ hi → LocalLiftingRing.At p k P → IsRep (loc k P) r → d ≠ 0 →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, Rep (n j) (Ol p)) (D : Set G),
    D ⊆ loc k P ∧ (loc k P : Set G) ⊆ closure D ∧ (∀ j, IsSemistableWeightsInRange (n j) lo hi k P (σ j)) ∧
    ∀ c : G →₀ ℤ_[p], (∀ g ∈ c.support, g ∈ D) → (∀ j, (c.sum fun g a => a • (gen (σ j) g).val) = 0) →
      Small m (d • c.sum fun g a => a • (gen r g).val)) → IsSemistableWeightsInRange N lo hi k P r
def TracesToMatrices₂ : Prop := ∀ (p : ℕ) [Fact p.Prime] (N m : ℕ) (Δ : Type) [Monoid Δ] (J : Type) (n : J → ℕ)
  (R : ∀ j, Δ →* Matrix (Fin (n j)) (Fin (n j)) (Ql p)) (ρ : Δ → Matrix (Fin N) (Fin N) (Ql p)) (d : Ql p),
  ‖d‖ ≤ 1 → (∀ x, Small 0 (ρ x)) → (∀ x y, Small m (ρ (x * y) - ρ x * ρ y)) →
  (∀ X, Small 0 X → ∃ c : Δ →₀ Ql p, (∀ x, ‖c x‖ ≤ 1) ∧ Small m (d • X - c.sum fun x a => a • ρ x)) →
  (∀ c : Δ →₀ ℤ_[p], (∀ j, (c.sum fun x a => a • (R j x).trace) = 0) →
    ‖d * c.sum fun x a => a • (ρ x).trace‖ ≤ ‖(p : Ql p)‖ ^ m) →
  ∀ c : Δ →₀ ℤ_[p], (∀ j, (c.sum fun x a => a • R j x) = 0) → Small m (d ^ 2 • c.sum fun x a => a • ρ x)
def PtBox : Prop := ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (lo hi : ℤ) (k : Fld) (P : Ideal Zb) (r : Rep N (Ol p)) (d : Ql p),
  lo ≤ hi → LocalLiftingRing.At p k P → IsRep (loc k P) r → d ≠ 0 → ‖d‖ ≤ 1 →
  (∀ m : ℕ, ∃ (Δ : Type) (_ : Monoid Δ) (J : Type) (_ : Fintype J) (n : J → ℕ)
    (R : ∀ j, Δ →* Matrix (Fin (n j)) (Fin (n j)) (Ql p)) (ρ : Δ → Matrix (Fin N) (Fin N) (Ql p))
    (σ : ∀ j, Rep (n j) (Ol p)) (D : Set G), D ⊆ loc k P ∧ (loc k P : Set G) ⊆ closure D ∧
    (∀ j, IsSemistableWeightsInRange (n j) lo hi k P (σ j)) ∧
    (∀ g ∈ D, ∃ x, (∀ j, R j x = (gen (σ j) g).val) ∧ Small m (ρ x - (gen r g).val)) ∧
    (∀ x, Small 0 (ρ x)) ∧ (∀ x y, Small m (ρ (x * y) - ρ x * ρ y)) ∧
    (∀ X, Small 0 X → ∃ c : Δ →₀ Ql p, (∀ x, ‖c x‖ ≤ 1) ∧ Small m (d • X - c.sum fun x a => a • ρ x)) ∧
    ∀ c : Δ →₀ ℤ_[p], (∀ j, (c.sum fun x a => a • (R j x).trace) = 0) →
      ‖d * c.sum fun x a => a • (ρ x).trace‖ ≤ ‖(p : Ql p)‖ ^ m) → IsSemistableWeightsInRange N lo hi k P r
def TQs : Prop := ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (H : Subgroup G) (r : Rep N (Ql p)), IsHom H r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ H r →
  ∃ (s : Finset G) (C : ℝ), (∀ g ∈ s, g ∈ H) ∧ 0 < C ∧ ∀ X ∈ Submodule.span (Ql p) ((fun g => (r g).val) '' H), ∀ ε : ℝ, 0 ≤ ε →
    (∀ g ∈ s, ‖((r g).val * X).trace‖ ≤ ε) → ∀ i j, ‖X i j‖ ≤ C * ε
def CrystallineSemisimpleLimit : Prop := ∀ (l : ℕ) [Fact l.Prime] (N : ℕ) (lo hi : ℤ) (k : Fld) [NumberField k] (P : Ideal Zb) (r : Rep N (Ol l)),
  lo ≤ hi → P.IsMaximal → (l : Zb) ∈ P → IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep N (Ol l)) (D : Set G), D ⊆ Gal k ∧ (Gal k : Set G) ⊆ closure D ∧
    (∀ j, IsRep (Gal k) (ρ j) ∧ IsSemistableWeightsInRange N lo hi k P (ρ j)) ∧ ∀ Q : MvPolynomial D (Ol l),
      (∀ j, MvPolynomial.eval (fun g : D => (ρ j g).val.trace) Q = 0) →
      (l : Ol l) ^ m ∣ MvPolynomial.eval (fun g : D => (r g).val.trace) Q) → IsSemistableWeightsInRange N lo hi k P r
def ModularBoxImplication : Prop := (∀ (p : ℕ) [Fact p.Prime], TorsionLiu p) → (∀ (p : ℕ) [Fact p.Prime], T.SemistableRepLaws p) → PlaceLocalWeightRangeComparison → ModBox ∧ AlgBox
def PointBoxImplication : Prop := AlgBox → FramedDeformation.CrystallineBox.TracesToMatrices → PtBox
def CrystallineLimitImplication₂ : Prop := AlgBox → FramedDeformation.CrystallineBox.TQs → CrystallineSemisimpleLimit
end glob

end SemistableCompatibility.CrystallineLimits
