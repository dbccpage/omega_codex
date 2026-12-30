import Gln.ZilberPink.SiegelEffective.UniformBounds.Statement
import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.Defs

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.U
open SiegelZilberPink Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

def sl (i : Fin j) (a : Fin g) : Fin (j * g) := finProdFinEquiv (i, a)
def bl (τ : Fin j → Pt g) : Pt (j * g) := of fun a b =>
  if a.divNat = b.divNat then τ a.divNat a.modNat b.modNat else 0
def BaseCoefficientSet : Set ℂ := Set.range (Rat.cast : ℚ → ℂ)
abbrev Sub (M : ℕ) (W : Set (Pt g)) : Prop := Subvariety (thForms M) W
abbrev dm (M : ℕ) (W : Set (Pt g)) : ℕ := dim (thForms M) W
abbrev df (M : ℕ) (W : Set (Pt g)) : ℤ := defect (thForms M) (stab g M) W
abbrev Opt (M : ℕ) (V W : Set (Pt g)) : Prop := Optimal (thForms M) (stab g M) V W
def IsAdmissibleLevel₃ (g M : ℕ) : Prop := Lvl g M (QuarterTransversals g M) ∧ GaloisMarkingExistsAtLevel g M
def FewThetaPointsBound (K : Set ℂ) (g M δ ω : ℕ) : Prop := ∀ V : Set (Pt g), CutBy K M δ V →
  {W | Opt M V W}.Finite ∧ {W | Opt M V W}.ncard ≤ ω ∧ ∀ W, Opt M V W → DegSt Set.univ M (dm M W) ω W
def PinkSmallerDefectVanishing (M D : ℕ) (V : Set (Pt g)) : Prop := ∃ Θ : MvPolynomial (LevelCharacteristic g M) ℂ, Form Set.univ D Θ ∧
  (∃ τ ∈ V, eval (thetaNull₂ M τ) Θ ≠ 0) ∧ ∀ W, Sub M W → W ⊆ V → df M W < df M V → ∀ τ ∈ W, eval (thetaNull₂ M τ) Θ = 0
def SubfieldMonomialGrowth (K : Subfield ℂ) (S : Set ℂ) (c r : ℕ) : Prop := ∀ n : ℕ,
  Module.Finite K ↥(Submodule.span K (insert 1 S) ^ n) ∧ Module.finrank K ↥(Submodule.span K (insert 1 S) ^ n) ≤ c * (n + 1) ^ r

def FibrePowerBlockStatement : Prop := ∀ g j, (∀ τ : Fin j → Pt g, (∀ i, τ i ∈ siegel g) → bl τ ∈ siegel (j * g) ∧
    ∀ M c, thetaNull₂ M (bl τ) c = ∏ i, thetaNull₂ M (τ i) (c ∘ Sum.map (sl i) (sl i))) ∧
  (∃ φ : ∀ (R : Type) [CommRing R], (Fin j → Mat g R) →ₐ[R] Mat (j * g) R, (∀ (R : Type) [CommRing R],
      Function.Injective (φ R) ∧ ∀ A, IsSymplecticLie (φ R A) ↔ ∀ i, IsSymplecticLie (A i)) ∧ (∀ A, toR (φ ℚ A) = φ ℝ fun i => toR (A i)) ∧
    ∀ τ : Fin j → Pt g, (∀ i, τ i ∈ siegel g) → cx (bl τ) = φ ℝ fun i => cx (τ i)) ∧
  ∀ γ : Fin j → Sp g, ∃ γ' : Sp (j * g), ∀ τ : Fin j → Pt g, (∀ i, τ i ∈ siegel g) →
    act γ'.1 (bl τ) = bl fun i => act (γ i).1 (τ i)
def FibrePowerLieAlgebraProjection : Prop := ∀ g j (𝔩 : Lie g) τ₀ (p : Fin j → Pt g), Nor 𝔩 τ₀ → (∀ i, p i ∈ ws 𝔩 τ₀) →
  sd (bl p) ≤ 4 * g ^ 2 + ∑ i, Module.finrank ℂ ↥(slice 𝔩 (p i) ⊓ slice (mt (p i)) (p i))
def FibrePowerSliceStatement : Prop := ∀ g j M (V : Set (Pt g)) (p : Fin j → Pt g) (k : ℕ), IsAdmissibleLevel₃ g M → Sub M V → (∀ i, p i ∈ V) →
  (∀ 𝔩 τ, Nor 𝔩 τ → V ⊆ orb (stab g M) (ws 𝔩 τ) → k ≤ md 𝔩 τ) →
  (∀ τ : Fin j → Pt g, (∀ i, τ i ∈ V) → bl τ ∈ spA M (bl p)) → j * k ≤ sd (bl p)
def GenericTupleIndependence : Prop := ∀ g j M (W : Fin j → Set (Pt g)) (K : Subfield ℂ), IsAdmissibleLevel₃ g M → IsAdmissibleLevel₃ (j * g) M → Countable K → IsAlgClosed K →
  (∀ i, Sub M (W i)) → ∃ p : Fin j → Pt g, (∀ i, p i ∈ W i ∧ W i ⊆ F.loc (siegel g) (thetaNull₂ M) K (p i)) ∧
    (∀ τ : Fin j → Pt g, (∀ i, τ i ∈ W i) → bl τ ∈ F.loc (siegel (j * g)) (thetaNull₂ M) K (bl p)) ∧
    ∑ i, dm M (W i) ≤ dm M (F.loc (siegel (j * g)) (thetaNull₂ M) K (bl p))
def FibrePowerCutStatement : Prop := ∀ g M ω R (W : Set (Pt g)), IsAdmissibleLevel₃ g M → Big R → M ^ (2 * g) ≤ R → ω ≤ R → Sub M W →
  DegSt Set.univ M (dm M W) ω W → CutBy Set.univ M (E 1 R) W
def KEY : Prop := ∀ g j M μ δ ω R (V : Set (Pt g)), IsAdmissibleLevel₃ g M → IsAdmissibleLevel₃ (j * g) M → Big R → M ^ (2 * (j * g)) ≤ R → ω ≤ R →
  μ + 4 * g ^ 2 < j → Sub M V → FewThetaPointsBound BaseCoefficientSet (j * g) M δ ω →
  DegSt BaseCoefficientSet M (μ + j * dm M V) δ (bl '' {τ : Fin j → Pt g | ∀ i, τ i ∈ V}) → PinkSmallerDefectVanishing M (E 2 R) V
def FibrePowerKeyImplication : Prop := FibrePowerBlockStatement → FibrePowerLieAlgebraProjection → FibrePowerSliceStatement → GenericTupleIndependence → FibrePowerCutStatement → KEY
def FibrePowerGrowthStatement : Prop := ∀ (K : Subfield ℂ) (S : Set ℂ) (c r e : ℕ), (∀ T : Finset ℂ, T.card ≤ r → SubfieldMonomialGrowth K T 1 r) ∧ (SubfieldMonomialGrowth K S c r →
  (∀ S' ⊆ S, SubfieldMonomialGrowth K S' c r) ∧
  (∀ T : Finset ℂ, (∀ y ∈ T, ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ e ∧ P.eval y = 0 ∧
      ∀ k, P.coeff k ∈ Submodule.span K (insert 1 S) ^ e) → SubfieldMonomialGrowth K (S ∪ T) (c * ((e + 1) ^ (r + 1)) ^ T.card) r) ∧
  (∀ T : Finset ℂ, (∀ y ∈ T, y ^ 4 ∈ Submodule.span K (insert 1 S) ^ e * Submodule.span K (T : Set ℂ)) →
    SubfieldMonomialGrowth K (S ∪ T) (c * 4 ^ T.card * (e + 1) ^ r) r) ∧
  ∀ y : Fin (r + 1) → ℂ, (∀ i, y i ∈ Submodule.span K (insert 1 S) ^ e) → ∃ P : MvPolynomial (Fin (r + 1)) K, P ≠ 0 ∧
    P.totalDegree ≤ (r + 1) * (c * ((r + 1) * e + 1) ^ r) ∧ aeval y P = 0)
def LevelRatioIntegrality : Prop := ∀ g M M', 0 < M' → 2 ∣ M → M ∣ M' → (∀ c : LevelCharacteristic g M, ∃ c' : LevelCharacteristic g M', ∀ τ, thetaNull₂ M τ c = thetaNull₂ M' τ c') ∧
  ∀ x : LevelCharacteristic g M', ∃ (k : (SymplecticIndex g → Fin 2) → ℕ) (a : (SymplecticIndex g → Fin 2) → LevelCharacteristic g M') (b : (SymplecticIndex g → Fin 2) → LevelCharacteristic g M), ∀ τ ∈ siegel g,
    2 ^ g * thetaNull₂ M' τ x ^ 4 = ∑ m, zt M' ^ k m * (thetaNull₂ M' τ (a m) * thetaNull₂ M τ (b m) ^ 3)
def LevelChangeOfLocus : Prop := ∀ g M M' (V : Set (Pt g)), IsAdmissibleLevel₃ g M → IsAdmissibleLevel₃ g M' → M ∣ M' → Sub M V → ∃ V', Sub M' V' ∧
  orb (stab g M) V' = V ∧ dm M' V' = dm M V ∧ df M' V' = df M V
def FibrePowerLevelOfParts : Prop := LevelRatioIntegrality → LevelChangeOfLocus
def FibrePowerLowerOfParts : Prop := FibrePowerBlockStatement → FibrePowerSliceStatement
def UP_of : Prop := FibrePowerBlockStatement → FibrePowerLieAlgebraProjection
def FibrePowerGenericOfParts : Prop := FibrePowerBlockStatement → GenericTupleIndependence
def mu (g M e : ℕ) : ℕ := M ^ (2 * g) * (e + 1) ^ (M ^ (2 * g) + 2)
def GenericTupleParameters : Prop := ∀ g j M M' e R (V V' : Set (Pt g)), IsAdmissibleLevel₃ g M → IsAdmissibleLevel₃ g M' → IsAdmissibleLevel₃ (j * g) M' → M ∣ M' → Big R → j ≤ R → M' ≤ R →
  M' ^ (2 * g) ≤ R → mu g M e ≤ R → Sub M V → Sub M' V' → orb (stab g M) V' = V → DegSt Set.univ M (dm M V) e V →
  DegSt BaseCoefficientSet M' (mu g M e + j * dm M V) (E 1 R) (bl '' {τ : Fin j → Pt g | ∀ i, τ i ∈ V'})
def FibrePowerParameterOfParts : Prop := FibrePowerBlockStatement → GenericTupleIndependence → FibrePowerGrowthStatement → LevelRatioIntegrality → GenericTupleParameters
def FibrePowerRelationDescent : Prop := ∀ g M M' e R (V V' : Set (Pt g)), IsAdmissibleLevel₃ g M → IsAdmissibleLevel₃ g M' → M ∣ M' → Big R → M' ≤ R → M' ^ (2 * g) ≤ R → e ≤ R →
  Sub M V → Sub M' V' → orb (stab g M) V' = V → df M' V' = df M V → DegSt Set.univ M (dm M V) e V → PinkSmallerDefectVanishing M' R V' →
  PinkSmallerDefectVanishing M (E 1 R) V
def FibrePowerDescentOfParts : Prop := FibrePowerGrowthStatement → LevelRatioIntegrality → LevelChangeOfLocus → FibrePowerRelationDescent
def ConeIdealTreeStatement : Prop := ∀ g M b (f : ℕ → ℕ), IsAdmissibleLevel₃ g M → ThetaEquationsAt g M b → Big b → M ^ (2 * g) ≤ b → Monotone f → (∀ x, x ≤ f x) →
  (∀ e (V : Set (Pt g)), Sub M V → DegSt Set.univ M (dm M V) (e : ℕ) V → PinkSmallerDefectVanishing M (f e) V) →
  ∀ δ, FewThetaPointsBound Set.univ g M δ ((fun e => E 1 (f e))^[b + 2] (δ + b + 1))
def FrameAndPassageToGroup : Prop := (∀ g M δ, 0 < M → lev g ∣ M → IsAdmissibleLevel₃ g M ∧ ThetaEquationsAt g M (kap M) ∧ FewThetaPointsBound BaseCoefficientSet g M δ (SiegelTowerBound g M δ 1)) ∧
  ∀ g M (C : ℕ → ℕ), IsAdmissibleLevel₃ g M → (∀ δ, FewThetaPointsBound Set.univ g M δ (C δ)) → UniformOptimalSubvarietyBound g M fun δ => C δ ^ 2
def FibrePowerConclusion : Prop := KEY → LevelChangeOfLocus → GenericTupleParameters → FibrePowerRelationDescent → ConeIdealTreeStatement → FrameAndPassageToGroup → EffectiveUniformOptimalBound

end SiegelEffective.U
