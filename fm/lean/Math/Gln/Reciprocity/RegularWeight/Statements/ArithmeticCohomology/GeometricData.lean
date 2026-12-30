import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.Defs
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ localComponentGL prodGL IsLev IsTorsionFreeLevel)
open ArithmeticGroupCohomology.Top (Cos)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
section abs
variable {Γ 𝒢 Y : Type} [Group Γ] [Group 𝒢] [MulAction Γ Y]
def cosMk (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (g : 𝒢) : Cos ι K := (QuotientGroup.mk g : 𝒢 ⧸ K)
def HasGeo (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (𝒮 : InvariantDownwardFamily Γ Y) (n : ℕ) : Prop := ∃ X : HoroballGeometricDatum (Cos ι K) 𝒮 n,
  ∀ h : 𝒢, ∃ c : ℝ, 0 < c ∧ ∀ ℓ g x, X.ht ℓ (cosMk ι K (g * h)) x ≤ c * X.ht ℓ (cosMk ι K g) x
structure SPartProjection (ι : Γ →* 𝒢) (K Kp : Subgroup 𝒢) (Γ' : Subgroup Γ) (e : 𝒢 →* 𝒢) : Prop where
  idem : ∀ g, e (e g) = e g
  comm : ∀ g h, e h = 1 → e g * h = h * e g
  eK : ∀ k ∈ K, e k ∈ K
  memP : ∀ g, g ∈ Kp ↔ (e g)⁻¹ * g ∈ K
  memG : ∀ γ, γ ∈ Γ' ↔ e (ι γ) ∈ K
end abs
def GeometricDatumPullback₂ : Prop := ∀ (Γ Γ' Y Y' S S' : Type) [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [MulAction Γ S]
  [MulAction Γ' S'] (𝒮 : InvariantDownwardFamily Γ Y) (𝒮' : InvariantDownwardFamily Γ' Y') (n : ℕ) (X : HoroballGeometricDatum S 𝒮 n) (φ : Γ' →* Γ) (ψ : Y' → Y) (j : S' → S),
  Function.Injective φ → Function.Bijective ψ → (∀ γ y, ψ (γ • y) = φ γ • ψ y) → (∀ γ σ, j (γ • σ) = φ γ • j σ) →
  (∀ A, 𝒮'.mem A ↔ 𝒮.mem (ψ '' A)) → Countable S' →
  (∀ σ, ∃ F : Set (Γ × S'), F.Finite ∧ ∀ γ σ', j σ' = γ • σ → ∃ δ : Γ', (φ δ * γ, δ • σ') ∈ F) →
  ∃ (X' : HoroballGeometricDatum S' 𝒮' n) (u : X'.D ≃ X.D), ∀ ℓ σ x, X'.ht ℓ σ x = X.ht (ψ ℓ) (j σ) (u x)
def GeometricDatumSLevel : Prop := ∀ (Γ 𝒢 Y Y' : Type) [Group Γ] [Group 𝒢] [MulAction Γ Y] (ι : Γ →* 𝒢) (K Kp : Subgroup 𝒢) (Γ' : Subgroup Γ)
  [MulAction Γ' Y'] e (𝒮 : InvariantDownwardFamily Γ Y) (𝒮' : InvariantDownwardFamily Γ' Y') (n : ℕ) (ψ : Y' → Y), SPartProjection ι K Kp Γ' e → Function.Bijective ψ →
  (∀ (γ : Γ') y, ψ (γ • y) = γ.1 • ψ y) → (∀ A, 𝒮'.mem A ↔ 𝒮.mem (ψ '' A)) → HasGeo ι K 𝒮 n →
  HasGeo (ι.comp Γ'.subtype) Kp 𝒮' n
def stdRep (E ι : Type) [Field E] [Fintype ι] [DecidableEq ι] : Representation E (GL ι E) (ι → E) :=
  (Matrix.toLinAlgEquiv' (R := E) (n := ι)).toAlgHom.toMonoidHom.comp (Units.coeHom _)
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
def IsGeneralLinearLevel {E : Type} [Field E] [NumberField E] {N : ℕ} (K : Subgroup (GLa E N)) : Prop :=
  K ≤ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin N)) ∧ ∃ J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w)), IsLev J ∧ prodGL J ≤ K
def GeneralLinearGeometricData : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (K : Subgroup (GLa E N)), 0 < N → IsGeneralLinearLevel K →
  IsTorsionFreeLevel (rationalToAdelicGL₅ E N) K → HasGeo (rationalToAdelicGL₅ E N) K (InvariantSubspaceFamily.prop (stdRep E (Fin N))).spanDownwardFamily (Fintype.card (AutomorphicRepresentationsGL.CP E) * N ^ 2 - 1)
section unit
variable [Rank]
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
def unitaryStandardRep : Representation E (UUq E) (UnitaryLift.EvenUnitaryIndex Rank.r → E) := (stdRep E (UnitaryLift.EvenUnitaryIndex Rank.r)).comp (Subgroup.subtype _)
variable {E}
def standardHermitianForm (v v' : UnitaryLift.EvenUnitaryIndex Rank.r → E) : E := star v ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r E *ᵥ v')
theorem standardHermitianForm_invariant (γ : UUq E) (v w : UnitaryLift.EvenUnitaryIndex Rank.r → E) : standardHermitianForm (unitaryStandardRep E γ v) (unitaryStandardRep E γ w) = standardHermitianForm v w := by
  have h : UnitaryLift.mat γ * UnitaryLift.EvenFormMatrix Rank.r E * (UnitaryLift.mat γ)ᴴ = UnitaryLift.EvenFormMatrix Rank.r E := γ.2
  have h1 : UnitaryLift.mat γ * (UnitaryLift.EvenFormMatrix Rank.r E * (UnitaryLift.mat γ)ᴴ * UnitaryLift.EvenFormMatrix Rank.r E) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
  have h2 : (UnitaryLift.mat γ)ᴴ * UnitaryLift.EvenFormMatrix Rank.r E * UnitaryLift.mat γ = UnitaryLift.EvenFormMatrix Rank.r E := by
    have := congrArg (UnitaryLift.EvenFormMatrix Rank.r E * ·) (mul_eq_one_comm.1 h1)
    simpa only [← Matrix.mul_assoc, UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul, Matrix.mul_one] using this
  show star (UnitaryLift.mat γ *ᵥ v) ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r E *ᵥ (UnitaryLift.mat γ *ᵥ w)) = _
  rw [star_mulVec, mulVec_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, h2]
  rfl
variable (E) in
def unitaryIsotropicSubspaces {Γ : Type} [Group Γ] (φ : Γ →* UUq E) : InvariantSubspaceFamily ((unitaryStandardRep E).comp φ) :=
  InvariantSubspaceFamily.iso _ standardHermitianForm fun γ v w h => (standardHermitianForm_invariant (φ γ) v w).trans h
def IsUnitaryLevel (K : Subgroup (UUa E)) : Prop := K ≤ unitaryProductLevel₂ (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) ∧
  ∃ J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w)), IsLev J ∧ unitaryProductLevel₂ J ≤ K
end unit
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
def UnitaryGeometricData : Prop := ∀ [Rank] (E : Type) [Field E] [NumberField E] [IsCMField E] (K : Subgroup (UUa E)), UnitaryLift.Unr E → IsUnitaryLevel K →
  IsTorsionFreeLevel (rationalToAdelicUnitary₂ E) K → HasGeo (rationalToAdelicUnitary₂ E) K (unitaryIsotropicSubspaces E (MonoidHom.id _)).spanDownwardFamily (2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E))
def CongruenceTorsionFree : Prop := ∀ (E ι : Type) [Field E] [NumberField E] [Fintype ι] [DecidableEq ι] (w : Pl E) (p : ℕ) (g : GL ι (Fv E w)),
  p.Prime → (p : 𝓞 E) ∈ w.asIdeal → (∀ i j, Valued.v (g.val i j - (1 : Matrix ι ι (Fv E w)) i j) ≤ Valued.v ((p : Fv E w) ^ 2)) →
  IsOfFinOrder g → g = 1
open Classical in
def PartGL : Prop := ∀ (E : Type) [Field E] [NumberField E] (N : ℕ) (S : Finset (Pl E)), ∃ e : GLa E N →* GLa E N,
  (∀ g w, localComponentGL w (e g) = if w ∈ S then localComponentGL w g else 1) ∧ (∀ g, e (e g) = e g) ∧ (∀ g h, e h = 1 → e g * h = h * e g) ∧
  ∀ K : Subgroup (GLa E N), IsGeneralLinearLevel K → ∀ g, ∃ γ, e (rationalToAdelicGL₅ E N γ * g) ∈ K
open Classical in
def UnitarySPartExists : Prop := ∀ [Rank] (E : Type) [Field E] [NumberField E] [IsCMField E] (S : Finset (Pl E)),
  (∀ w, UnitaryLift.cP w ∈ S ↔ w ∈ S) → ∃ e : UUa E →* UUa E,
  (∀ g w, unitaryLocalComponent w (e g) = if w ∈ S then unitaryLocalComponent w g else 1) ∧ (∀ g, e (e g) = e g) ∧ (∀ g h, e h = 1 → e g * h = h * e g) ∧
  ∀ K : Subgroup (UUa E), IsUnitaryLevel K → ∀ g, ∃ γ, e (rationalToAdelicUnitary₂ E γ * g) ∈ K
end IntegralDuality
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ localComponentGL prodGL IsLev IsTorsionFreeLevel)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
def generalLinearSLevelSubgroup {E : Type} [Field E] [NumberField E] {N : ℕ} (J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))) (S : Finset (Pl E)) :
    Subgroup (GLq E N) := ⨅ w ∈ S, (J w).comap ((localComponentGL w).comp (rationalToAdelicGL₅ E N))
open Classical in
def GeneralLinearSGeometricData : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w)))
  (S : Finset (Pl E)), 0 < N → IsLev J → IsTorsionFreeLevel (rationalToAdelicGL₅ E N) (prodGL J) →
  HasGeo ((rationalToAdelicGL₅ E N).comp (generalLinearSLevelSubgroup J S).subtype) (prodGL fun w => if w ∈ S then ⊤ else J w)
    (InvariantSubspaceFamily.prop ((stdRep E (Fin N)).comp (generalLinearSLevelSubgroup J S).subtype)).spanDownwardFamily (Fintype.card (AutomorphicRepresentationsGL.CP E) * N ^ 2 - 1)
section unit
variable [Rank]
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
def unitarySArithmeticSubgroup {E : Type} [Field E] [NumberField E] [IsCMField E] (J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w)))
    (S : Finset (Pl E)) : Subgroup (UUq E) := ⨅ w ∈ S, (J w).comap ((unitaryLocalComponent w).comp (rationalToAdelicUnitary₂ E))
end unit
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open Classical in
def UnitarySGeometricData : Prop := ∀ [Rank] (E : Type) [Field E] [NumberField E] [IsCMField E] (J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w)))
  (S : Finset (Pl E)), UnitaryLift.Unr E → IsLev J → (∀ w, UnitaryLift.cP w ∈ S ↔ w ∈ S) → IsTorsionFreeLevel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) →
  HasGeo ((rationalToAdelicUnitary₂ E).comp (unitarySArithmeticSubgroup J S).subtype) (unitaryProductLevel₂ fun w => if w ∈ S then ⊤ else J w)
    (unitaryIsotropicSubspaces E (unitarySArithmeticSubgroup J S).subtype).spanDownwardFamily (2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E))
end IntegralDuality
end
end
