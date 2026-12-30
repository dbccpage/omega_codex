import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ArbitraryWeightStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Reciprocity.RegularWeight.Lattices.IntegralStructures.LatticesOverPID
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Integrality
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Points
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
section
open scoped Matrix Classical
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.CrystallineBox
section loc
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
variable (p : ℕ) [Fact p.Prime]
def SubLat : Prop := ∀ (n h k : ℕ) (H : Subgroup (Γ p)) (σ : Γ p → GL (Fin n) ℤ_[p]) (L : Submodule ℤ_[p] (Fin n → ℤ_[p])),
  IsCrystallineWithBasis H σ h → (∀ x : Fin n → ℤ_[p], (p : ℤ_[p]) ^ k • x ∈ L) →
  (∀ g ∈ H, ∀ x ∈ L, (σ g).val *ᵥ x ∈ L ∧ (σ g)⁻¹.val *ᵥ x ∈ L) →
  ∃ (X Y : Matrix (Fin n) (Fin n) ℤ_[p]) (σ' : Γ p → GL (Fin n) ℤ_[p]), IsCrystallineWithBasis H σ' h ∧
    (∀ g ∈ H, (σ g).val * X = X * (σ' g).val) ∧ X * Y = (p : ℤ_[p]) ^ k • (1 : Matrix _ _ _) ∧
    Y * X = (p : ℤ_[p]) ^ k • (1 : Matrix _ _ _) ∧ ∀ x, x ∈ L ↔ ∃ a, x = X *ᵥ a
def AdmissibleLatticeSum : Prop := ∀ (J : Type) [Fintype J] (n : J → ℕ) (h : ℕ) (H : Subgroup (Γ p)) (σ : ∀ j, Γ p → GL (Fin (n j)) ℤ_[p]),
  (∀ j, IsCrystallineWithBasis H (σ j) h) → ∃ (s : ℕ) (τ : Γ p → GL (Fin s) ℤ_[p]) (I : ∀ j, Matrix (Fin s) (Fin (n j)) ℤ_[p])
    (R : ∀ j, Matrix (Fin (n j)) (Fin s) ℤ_[p]), IsCrystallineWithBasis H τ h ∧ (∀ j g, (τ g).val * I j = I j * (σ j g).val) ∧
    (∀ j g, R j * (τ g).val = (σ j g).val * R j) ∧ (∀ j, R j * I j = 1) ∧ (∀ i j, i ≠ j → R i * I j = 0) ∧ ∑ j, I j * R j = 1
def IsQuotientOfAdmissibleLattice {N : ℕ} (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin N) ℤ_[p]) (h m : ℕ) : Prop :=
  ∃ (n : ℕ) (σ : Γ p → GL (Fin n) ℤ_[p]) (G : Matrix (Fin N) (Fin n) ℤ_[p]) (U : Matrix (Fin n) (Fin N) ℤ_[p]),
    IsCrystallineWithBasis H σ h ∧ (∀ g ∈ H, DvdMatrix ((p : ℤ_[p]) ^ m) ((ρ g).val * G - G * (σ g).val)) ∧ DvdMatrix ((p : ℤ_[p]) ^ m) (G * U - 1)
def TLz : Prop := ∀ (N h : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin N) ℤ_[p]), IsOpen (H : Set (Γ p)) →
  (∀ m, IsQuotientOfAdmissibleLattice p H ρ h m) → IsCrystallineWithBasis H ρ h
def TLq : Prop := ∀ (N h m : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin N) ℤ_[p]) (J : Type) [Fintype J] (n : J → ℕ)
  (σ : ∀ j, Γ p → GL (Fin (n j)) ℤ_[p]) (U : ∀ j, Matrix (Fin (n j)) (Fin N) ℤ_[p]) (D : Set (Γ p)), BreuilKisin.Hom H ρ →
  (∀ j, BreuilKisin.Hom H (σ j) ∧ IsCrystallineWithBasis H (σ j) h) → D ⊆ H →
  (∀ g ∈ H, ∀ M : ℕ, ∃ x ∈ D, DvdMatrix ((p : ℤ_[p]) ^ M) ((ρ g).val - (ρ x).val) ∧
    ∀ j, DvdMatrix ((p : ℤ_[p]) ^ M) ((σ j g).val - (σ j x).val)) →
  (∀ c : Γ p →₀ (Fin N → ℤ_[p]), (∀ g ∈ c.support, g ∈ D) →
    (∀ j, (c.sum fun g x => (σ j g).val *ᵥ (U j *ᵥ x)) = 0) →
    ∀ i, (p : ℤ_[p]) ^ m ∣ (c.sum fun g x => (ρ g).val *ᵥ x) i) → IsQuotientOfAdmissibleLattice p H ρ h m
def TorsionCrystallineLiu : Prop := ∀ (N : ℕ) (lo hi : ℤ) (H : Subgroup (Γ p)) (ρ : LRep p N), lo ≤ hi → IsRepL H ρ → IsIntegralRepOn H ρ →
  (∀ (m s : ℕ) (x : Fin s → Fin N → Qp p), (∀ i a, ‖x i a‖ ≤ 1) →
    ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, LRep p (n j)) (u : ∀ j, Fin s → Fin (n j) → Qp p)
      (D : Set (Γ p)), D ⊆ H ∧ (H : Set (Γ p)) ⊆ closure D ∧ (∀ j, PerfectRingCohomology.IsCrystallineWithWeights H (σ j) (Set.Icc lo hi) ∧ IsIntegralRepOn H (σ j) ∧ ∀ i a, ‖u j i a‖ ≤ 1) ∧
      ∀ c : Γ p →₀ (Fin s → ℤ_[p]), (∀ g ∈ c.support, g ∈ D) →
        (∀ j, (c.sum fun g y => (σ j g).val *ᵥ ∑ i, y i • u j i) = 0) →
        ∀ a, ‖(c.sum fun g y => (ρ g).val *ᵥ ∑ i, y i • x i) a‖ ≤ ‖(p : Qp p)‖ ^ m) →
  PerfectRingCohomology.IsCrystallineWithWeights H ρ (Set.Icc lo hi)
def IntegralTorsionLiuOfLattices : Prop := SubLat p → AdmissibleLatticeSum p → TLz p
def RationalTorsionLiuOfLattices : Prop := SubLat p → AdmissibleLatticeSum p → TLq p
def TorsionLiuOfIntegralRational : Prop := TLz p → TLq p → TorsionCrystallineLiu p
end loc

section glob
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLifting.X
variable {p : ℕ} [Fact p.Prime]
def Small (m : ℕ) {a b : Type} (X : Matrix a b (Ql p)) : Prop := ∀ i j, ‖X i j‖ ≤ ‖(p : Ql p)‖ ^ m
def PlaceBoxAndLocalBox : Prop := ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (lo hi : ℤ) (k : Fld) (P : Ideal Zb) (r : Rep N (Ol p)), LocalLiftingRing.At p k P →
  IsRep (loc k P) r → ∀ j : Qb →+* Ql p, PadicHodge.Ind j P →
    (IsCrystallineWeightsIn N lo hi k P r ↔ PerfectRingCohomology.IsCrystallineWithWeights (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j r) (Set.Icc lo hi))
def ModBox : Prop := ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (lo hi : ℤ) (k : Fld) (P : Ideal Zb) (r : Rep N (Ol p)) (d : Ol p),
  lo ≤ hi → LocalLiftingRing.At p k P → IsRep (loc k P) r → d ≠ 0 →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, Rep (n j) (Ol p)) (U : ∀ j, Matrix (Fin (n j)) (Fin N) (Ol p))
    (D : Set G), D ⊆ loc k P ∧ (loc k P : Set G) ⊆ closure D ∧
    (∀ j, IsCrystallineWeightsIn (n j) lo hi k P (σ j)) ∧ ∀ c : G →₀ (Fin N → Ol p), (∀ g ∈ c.support, g ∈ D) →
      (∀ j, (c.sum fun g x => (σ j g).val *ᵥ (U j *ᵥ x)) = 0) →
      ∀ i, (p : Ol p) ^ m ∣ d * (c.sum fun g x => (r g).val *ᵥ x) i) → IsCrystallineWeightsIn N lo hi k P r
def AlgBox : Prop := ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (lo hi : ℤ) (k : Fld) (P : Ideal Zb) (r : Rep N (Ol p)) (d : Ql p),
  lo ≤ hi → LocalLiftingRing.At p k P → IsRep (loc k P) r → d ≠ 0 →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, Rep (n j) (Ol p)) (D : Set G),
    D ⊆ loc k P ∧ (loc k P : Set G) ⊆ closure D ∧ (∀ j, IsCrystallineWeightsIn (n j) lo hi k P (σ j)) ∧
    ∀ c : G →₀ ℤ_[p], (∀ g ∈ c.support, g ∈ D) → (∀ j, (c.sum fun g a => a • (gen (σ j) g).val) = 0) →
      Small m (d • c.sum fun g a => a • (gen r g).val)) → IsCrystallineWeightsIn N lo hi k P r
def TracesToMatrices : Prop := ∀ (p : ℕ) [Fact p.Prime] (N m : ℕ) (Δ : Type) [Monoid Δ] (J : Type) (n : J → ℕ)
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
    (∀ j, IsCrystallineWeightsIn (n j) lo hi k P (σ j)) ∧
    (∀ g ∈ D, ∃ x, (∀ j, R j x = (gen (σ j) g).val) ∧ Small m (ρ x - (gen r g).val)) ∧
    (∀ x, Small 0 (ρ x)) ∧ (∀ x y, Small m (ρ (x * y) - ρ x * ρ y)) ∧
    (∀ X, Small 0 X → ∃ c : Δ →₀ Ql p, (∀ x, ‖c x‖ ≤ 1) ∧ Small m (d • X - c.sum fun x a => a • ρ x)) ∧
    ∀ c : Δ →₀ ℤ_[p], (∀ j, (c.sum fun x a => a • (R j x).trace) = 0) →
      ‖d * c.sum fun x a => a • (ρ x).trace‖ ≤ ‖(p : Ql p)‖ ^ m) → IsCrystallineWeightsIn N lo hi k P r
def TQs : Prop := ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (H : Subgroup G) (r : Rep N (Ql p)), IsHom H r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ H r →
  ∃ (s : Finset G) (C : ℝ), (∀ g ∈ s, g ∈ H) ∧ 0 < C ∧ ∀ X ∈ Submodule.span (Ql p) ((fun g => (r g).val) '' H), ∀ ε : ℝ, 0 ≤ ε →
    (∀ g ∈ s, ‖((r g).val * X).trace‖ ≤ ε) → ∀ i j, ‖X i j‖ ≤ C * ε
def CrystallineSemisimpleLimit : Prop := ∀ (l : ℕ) [Fact l.Prime] (N : ℕ) (lo hi : ℤ) (k : Fld) [NumberField k] (P : Ideal Zb) (r : Rep N (Ol l)),
  lo ≤ hi → P.IsMaximal → (l : Zb) ∈ P → IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep N (Ol l)) (D : Set G), D ⊆ Gal k ∧ (Gal k : Set G) ⊆ closure D ∧
    (∀ j, IsRep (Gal k) (ρ j) ∧ IsCrystallineWeightsIn N lo hi k P (ρ j)) ∧ ∀ Q : MvPolynomial D (Ol l),
      (∀ j, MvPolynomial.eval (fun g : D => (ρ j g).val.trace) Q = 0) →
      (l : Ol l) ^ m ∣ MvPolynomial.eval (fun g : D => (r g).val.trace) Q) → IsCrystallineWeightsIn N lo hi k P r
def ModuleBoxOfTorsionLiu : Prop := (∀ (p : ℕ) [Fact p.Prime], TorsionCrystallineLiu p) → PlaceBoxAndLocalBox → ModBox ∧ AlgBox
def PointBoxOfAlgebraBox : Prop := AlgBox → TracesToMatrices → PtBox
def SemisimpleLimitOfAlgebraBox : Prop := AlgBox → TQs → CrystallineSemisimpleLimit
end glob

section aut
open scoped NumberField
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
def CrystallineAnyWeight : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) a (r : Rep (n + 1) (Ol p)), 0 < n →
  P.IsRegularAlgebraicConjSelfDual → P.Wt a → IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) →
  (∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))) →
  ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → (P.loc w).Sph → _root_.Crystallinity.IsCrystallineInWeightRange ι a v.P r
def CrystallineDefiniteGroup : Prop := AllL fun k _ _ p _ ι => ∀ n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) Y (r : Rep (n + 1) (Ol p)) (lo hi : ℤ), 0 < n →
  IsLargeCMField k (n + 1) → (∀ w ∈ ovP k p, cP (E := k) w ≠ w) → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y →
  IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) →
  (∀ᶠ w in cofinite, ∀ (v : UnitarySimilitudeShimura.Over k w) ρ, cP w ≠ w → IsSplitLocalComponent D.q D.M Y w ρ → ρ.Sph →
    UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat ρ))) →
  (∀ τ, lo ≤ l.a τ (Fin.last n) ∧ l.a τ 0 + n ≤ hi) →
  ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → (∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph) →
    (∃ w₀ ∈ ovP k p, w₀ ≠ w ∧ w₀ ≠ cP w) → AutomorphyLifting.X.IsCrystallineWeightsIn (n + 1) lo hi k v.P r
def CrystallineDefiniteGroupOf : Prop := SpectralInputs → ConjugatePlaceComponent → Up → _root_.Crystallinity.FsE → WeakGaloisRepresentationsOfCuspForms → CrystallineAnyWeight → CrystallineSemisimpleLimit → CrystallineDefiniteGroup
end aut
end FramedDeformation.CrystallineBox
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
noncomputable section
namespace FramedDeformation.CrystallineBox.PrimePowerNonzero
open FramedDeformation.CrystallineBox.LatticeBasisArtinRees
variable (p : ℕ) [Fact p.Prime]

theorem padicInt_p_pow_ne_zero₃ (k : ℕ) : (p : ℤ_[p]) ^ k ≠ 0 :=
  pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

theorem core : SubLat p := by
  rintro n h k H σ L ⟨P, Q, hP, hPQ⟩ hk hst
  obtain ⟨X, Y, hXY, hYX, hL⟩ := lat_basis (padicInt_p_pow_ne_zero₃ p k) L hk
  have hd := det_ne (padicInt_p_pow_ne_zero₃ p k) hXY
  have key : ∀ g ∈ H, ∃ g' : GL (Fin n) ℤ_[p], (σ g).val * X = X * g'.val := fun g hg => by
    obtain ⟨M', N', e1, e2, e3⟩ := stab_gl hd hL (M := (σ g).val) (N := (σ g)⁻¹.val)
      (by simp) (by simp) (fun x hx => (hst g hg x hx).1) (fun x hx => (hst g hg x hx).2)
    exact ⟨⟨M', N', e2, e3⟩, e1⟩
  choose! f hf using key
  refine ⟨X, Y, f, ?_, hf, hXY, hYX, hL⟩
  have hY : ∀ g ∈ H, (f g).val * Y = Y * (σ g).val := fun g hg => by
    have e : (p : ℤ_[p]) ^ k • ((f g).val * Y) = (p : ℤ_[p]) ^ k • (Y * (σ g).val) := by
      calc (p : ℤ_[p]) ^ k • ((f g).val * Y) = (Y * X) * ((f g).val * Y) := by
            rw [hYX, Matrix.smul_mul, Matrix.one_mul]
        _ = Y * (X * (f g).val) * Y := by simp only [Matrix.mul_assoc]
        _ = Y * (σ g).val * (X * Y) := by rw [← hf g hg]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hXY]; simp
    exact smul_right_injective _ (padicInt_p_pow_ne_zero₃ p k) e
  obtain ⟨v, hv⟩ : IsUnit ((p : BmaxPlusWithCoefficients p ℤ_[p]) ^ k) := (isUnit_p_bmaxPlusWithCoefficients (A := ℤ_[p])).pow k
  have ha : aB (p := p) ℤ_[p] ((p : ℤ_[p]) ^ k) = (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ k := by simp
  refine ⟨Y.map (aB ℤ_[p]) * P, ((↑v⁻¹ : BmaxPlusWithCoefficients p ℤ_[p])) • (Q * X.map (aB ℤ_[p])), fun g hg => ?_, ?_⟩
  · rw [Matrix.map_mul, map_g, ← Matrix.mul_assoc, ← Matrix.map_mul, hY g hg, Matrix.map_mul,
      Matrix.mul_assoc, hP g hg]
  · rw [Matrix.mul_smul]
    have : Y.map (aB (p := p) ℤ_[p]) * P * (Q * X.map (aB ℤ_[p])) =
        tB p ℤ_[p] ^ h • ((p : BmaxPlusWithCoefficients p ℤ_[p]) ^ k • (1 : Matrix (Fin n) (Fin n) _)) := by
      calc _ = Y.map (aB ℤ_[p]) * (P * Q) * X.map (aB ℤ_[p]) := by simp only [Matrix.mul_assoc]
        _ = tB p ℤ_[p] ^ h • (Y * X).map (aB ℤ_[p]) := by
          rw [hPQ, Matrix.map_mul]; simp
        _ = _ := by
          rw [hYX]; congr 1
          ext i j
          simp [Matrix.one_apply, Matrix.map_apply]
          split_ifs <;> simp
    rw [this, smul_comm, smul_smul]
    rw [← hv, smul_smul, mul_assoc, Units.inv_mul, mul_one]
end FramedDeformation.CrystallineBox.PrimePowerNonzero
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
noncomputable section
namespace FramedDeformation.CrystallineBox.BlockRelationExistence
section blk
variable {S T : Type} [CommRing S] [CommRing T] {J : Type} [Fintype J] {n : J → ℕ} {s : ℕ}

def Rel (I : ∀ j, Matrix (Fin s) (Fin (n j)) S) (E : ∀ j, Matrix (Fin (n j)) (Fin s) S) : Prop :=
  (∀ j, E j * I j = 1) ∧ (∀ i j, i ≠ j → E i * I j = 0) ∧ ∑ j, I j * E j = 1

def blk (I : ∀ j, Matrix (Fin s) (Fin (n j)) S) (E : ∀ j, Matrix (Fin (n j)) (Fin s) S)
    (F : ∀ j, Matrix (Fin (n j)) (Fin (n j)) S) : Matrix (Fin s) (Fin s) S := ∑ j, I j * F j * E j

variable {I : ∀ j, Matrix (Fin s) (Fin (n j)) S} {E : ∀ j, Matrix (Fin (n j)) (Fin s) S}

theorem blk_I (h : Rel I E) (F) (j : J) : blk I E F * I j = I j * F j := by
  classical
  rw [blk, Matrix.sum_mul, Finset.sum_eq_single j]
  · rw [Matrix.mul_assoc, h.1, Matrix.mul_one]
  · intro i _ hi
    rw [Matrix.mul_assoc, h.2.1 i j hi, Matrix.mul_zero]
  · simp

theorem E_blk (h : Rel I E) (F) (j : J) : E j * blk I E F = F j * E j := by
  classical
  rw [blk, Matrix.mul_sum, Finset.sum_eq_single j]
  · simp only [← Matrix.mul_assoc]; rw [h.1, Matrix.one_mul]
  · intro i _ hi
    simp only [← Matrix.mul_assoc]; rw [h.2.1 j i hi.symm, Matrix.zero_mul, Matrix.zero_mul]
  · simp

theorem blk_mul (h : Rel I E) (F G) : blk I E F * blk I E G = blk I E fun j => F j * G j := by
  conv_lhs => rw [blk.eq_1 I E G, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, blk_I h, Matrix.mul_assoc (I j)]

theorem blk_one (h : Rel I E) : blk I E (fun _ => 1) = 1 := by
  simpa [blk] using h.2.2

theorem blk_smul (c : S) (F) : blk I E (fun j => c • F j) = c • blk I E F := by
  simp [blk, Finset.smul_sum]

theorem blk_map (f : S →+* T) (F) : (blk I E F).map f =
    blk (fun j => (I j).map f) (fun j => (E j).map f) fun j => (F j).map f := by
  ext a b
  simp [blk, Matrix.sum_apply, Matrix.map_apply, Matrix.mul_apply, map_sum]

theorem rel_map (h : Rel I E) (f : S →+* T) : Rel (fun j => (I j).map f) (fun j => (E j).map f) := by
  classical
  refine ⟨fun j => ?_, fun i j hij => ?_, ?_⟩
  · rw [← Matrix.map_mul, h.1, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, h.2.1 i j hij]; ext a b; simp
  · have := congrArg (fun Z => Z.map f) h.2.2
    simp only [Matrix.map_one _ (map_zero f) (map_one f)] at this
    rw [← this]
    ext a b
    simp [Matrix.sum_apply, Matrix.map_apply, Matrix.mul_apply, map_sum]

theorem exists_rel (S : Type) [CommRing S] (J : Type) [Fintype J] (n : J → ℕ) :
    ∃ (s : ℕ) (I : ∀ j, Matrix (Fin s) (Fin (n j)) S) (E : ∀ j, Matrix (Fin (n j)) (Fin s) S), Rel I E := by
  classical
  let e := Fintype.equivFin (Σ j, Fin (n j))
  let O : Matrix (Σ j, Fin (n j)) (Σ j, Fin (n j)) S := 1
  let κ : ∀ j, Fin (n j) → Σ j, Fin (n j) := fun j b => ⟨j, b⟩
  refine ⟨_, fun j => O.submatrix e.symm (κ j), fun j => O.submatrix (κ j) e.symm, ?_⟩
  have h : ∀ i j, O.submatrix (κ i) e.symm * O.submatrix e.symm (κ j) =
      O.submatrix (κ i) (κ j) := fun i j => by
    rw [Matrix.submatrix_mul_equiv]; simp [O]
  refine ⟨fun j => ?_, fun i j hij => ?_, ?_⟩
  · rw [h]; exact Matrix.submatrix_one _ fun a b e => by simpa [κ] using e
  · rw [h]; ext a b
    simp [O, κ, Matrix.one_apply, hij]
  · ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.submatrix_apply, κ]
    calc _ = (O * O) (e.symm a) (e.symm b) := by rw [Matrix.mul_apply, Fintype.sum_sigma]
      _ = _ := by simp [O, Matrix.one_apply]
end blk

variable (p : ℕ) [Fact p.Prime]

theorem core : AdmissibleLatticeSum p := by
  intro J _ n h H σ ha
  obtain ⟨s, I, E, hr⟩ := exists_rel ℤ_[p] J n
  have hrB := rel_map hr (aB (p := p) ℤ_[p])
  have hrG : ∀ g, (fun j => ((I j).map (aB (p := p) ℤ_[p])).map (gB ℤ_[p] g)) = fun j => (I j).map (aB (p := p) ℤ_[p]) :=
    fun g => funext fun j => map_g g _
  have hrG' : ∀ g, (fun j => ((E j).map (aB (p := p) ℤ_[p])).map (gB ℤ_[p] g)) = fun j => (E j).map (aB (p := p) ℤ_[p]) :=
    fun g => funext fun j => map_g g _
  choose P Q hP hPQ using ha
  let τ : Γ p → GL (Fin s) ℤ_[p] := fun g => ⟨blk I E fun j => (σ j g).val, blk I E fun j => (σ j g)⁻¹.val,
    by rw [blk_mul hr]; simpa using blk_one hr, by rw [blk_mul hr]; simpa using blk_one hr⟩
  refine ⟨s, τ, I, E, ⟨blk (fun j => (I j).map (aB ℤ_[p])) (fun j => (E j).map (aB ℤ_[p])) P,
    blk (fun j => (I j).map (aB ℤ_[p])) (fun j => (E j).map (aB ℤ_[p])) Q, fun g hg => ?_, ?_⟩, fun j g => blk_I hr _ j,
    fun j g => E_blk hr _ j, hr.1, hr.2.1, hr.2.2⟩
  · change (blk I E fun j => (σ j g).val).map (aB ℤ_[p]) * (blk (fun j => (I j).map (aB ℤ_[p])) (fun j => (E j).map (aB ℤ_[p])) P).map (gB ℤ_[p] g) = _
    rw [blk_map, blk_map, hrG, hrG', blk_mul hrB]
    exact congrArg _ (funext fun j => hP j g hg)
  · rw [blk_mul hrB]
    simp only [hPQ]
    rw [blk_smul, blk_one hrB]
end FramedDeformation.CrystallineBox.BlockRelationExistence
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
noncomputable section
namespace FramedDeformation.CrystallineBox.DivisibilityFamily
open FramedDeformation.CrystallineBox.LatticeBasisArtinRees FramedDeformation.CrystallineBox.MatrixDivisibilityLattice
section fam
variable {R : Type} [CommRing R] {G : Type} {a b : ℕ}

def fam (f : G → Matrix (Fin a) (Fin b) R) : (G →₀ (Fin b → R)) →ₗ[R] (Fin a → R) :=
  Finsupp.lsum R fun g => (f g).mulVecLin

theorem fam_apply (f : G → Matrix (Fin a) (Fin b) R) (c) : fam f c = c.sum fun g x => f g *ᵥ x := rfl

theorem fam_single (f : G → Matrix (Fin a) (Fin b) R) (g x) : fam f (Finsupp.single g x) = f g *ᵥ x := by
  simp [fam]

theorem mul_fam {d : ℕ} (A : Matrix (Fin d) (Fin a) R) (f : G → Matrix (Fin a) (Fin b) R) (c) :
    A *ᵥ fam f c = fam (fun g => A * f g) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, Matrix.mulVec_add, hx, hy]
  | single g x => rw [fam_single, fam_single, Matrix.mulVec_mulVec]

theorem sup_ind {Z : Type} [AddCommGroup Z] [Module R Z] (Θ : (G →₀ (Fin b → R)) →ₗ[R] Z)
    (Λ' : Submodule R Z) (D : Set G) (h : ∀ e ∈ D, ∀ x, Θ (Finsupp.single e x) ∈ Λ') {c}
    (hc : c ∈ Finsupp.supported (Fin b → R) R D) : Θ c ∈ Λ' := by
  have hc' := (Finsupp.mem_supported _ _).1 hc
  rw [← c.sum_single, map_finsuppSum]
  exact Submodule.sum_mem _ fun e he => h e (hc' he) _
end fam

variable {p : ℕ} [Fact p.Prime]

theorem hom_one {n : ℕ} {H : Subgroup (Γ p)} {τ : Γ p → GL (Fin n) ℤ_[p]} (h : BreuilKisin.Hom H τ) : τ 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  simpa using this

theorem hom_inv {n : ℕ} {H : Subgroup (Γ p)} {τ : Γ p → GL (Fin n) ℤ_[p]} (h : BreuilKisin.Hom H τ) {g} (hg : g ∈ H) :
    τ g⁻¹ = (τ g)⁻¹ := by
  have := h g⁻¹ (H.inv_mem hg) g hg
  rw [inv_mul_cancel, hom_one h] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem matrix_pow_dvd_of_le {a b : Type} {L M : ℕ} {X : Matrix a b ℤ_[p]} (h : DvdMatrix ((p : ℤ_[p]) ^ L) X) (e : M ≤ L) :
    DvdMatrix ((p : ℤ_[p]) ^ M) X := fun i j => (pow_dvd_pow _ e).trans (h i j)

variable (p)

theorem core : RationalTorsionLiuOfLattices p := by
  intro hSub hSum N h m H ρ J _ n σ U D hρ hσ hD hden hrel
  classical
  obtain ⟨s, τ, I, E, hadm, h1, h2, h3, h4, h5⟩ := hSum J n h H σ fun j => (hσ j).2
  have hτ : ∀ g, (τ g).val = ∑ j, I j * (σ j g).val * E j := fun g => by
    calc (τ g).val = (τ g).val * ∑ j, I j * E j := by rw [h5, Matrix.mul_one]
      _ = _ := by
        rw [Matrix.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [← Matrix.mul_assoc, h1]
  have hom : BreuilKisin.Hom H τ := fun x hx y hy => Units.ext (by
    rw [Units.val_mul, hτ (x * y)]
    calc ∑ j, I j * (σ j (x * y)).val * E j = ∑ j, (τ x).val * (τ y).val * (I j * E j) :=
          Finset.sum_congr rfl fun j _ => by
            have e : (τ x).val * (τ y).val * I j = I j * (σ j x).val * (σ j y).val := by
              rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h1]
            rw [(hσ j).1 x hx y hy, Units.val_mul, ← Matrix.mul_assoc (I j), ← e]
            simp only [Matrix.mul_assoc]
      _ = (τ x).val * (τ y).val * ∑ j, I j * E j := by rw [Matrix.mul_sum]
      _ = _ := by rw [h5, Matrix.mul_one])
  let U' : Matrix (Fin s) (Fin N) ℤ_[p] := ∑ j, I j * U j
  have hEU : ∀ j, E j * U' = U j := fun j => by
    simp only [U']
    rw [Matrix.mul_sum, Finset.sum_eq_single j]
    · rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
    · intro i _ hi
      rw [← Matrix.mul_assoc, h4 j i hi.symm, Matrix.zero_mul]
    · simp
  let F := Finsupp.supported (Fin N → ℤ_[p]) ℤ_[p] D
  let Φ := fam fun g => (τ g).val * U'
  let Ψ := fam fun g => (ρ g).val
  obtain ⟨M, hM⟩ := artin_rees_principal (F.map Φ) (p : ℤ_[p]) m
  have hAR : ∀ c ∈ F, ∀ w, Φ c = (p : ℤ_[p]) ^ M • w → ∃ c' ∈ F, Φ c = (p : ℤ_[p]) ^ m • Φ c' := by
    intro c hc w e
    obtain ⟨a', ⟨c', hc', rfl⟩, e2⟩ := hM _ (Submodule.mem_map_of_mem hc) w e
    exact ⟨c', hc', e2⟩
  have hrelF : ∀ c ∈ F, Φ c = 0 → ∃ v, Ψ c = (p : ℤ_[p]) ^ m • v := by
    intro c hc e
    have hs : ∀ g ∈ c.support, g ∈ D := fun g hg => (Finsupp.mem_supported _ _).1 hc hg
    have := hrel c hs fun j => by
      have e2 : E j *ᵥ Φ c = 0 := by rw [e, Matrix.mulVec_zero]
      simp only [Φ] at e2
      rw [mul_fam, show (fun g => E j * ((τ g).val * U')) = fun g => (σ j g).val * U j from
        funext fun g => by rw [← Matrix.mul_assoc, h2, Matrix.mul_assoc, hEU], fam_apply] at e2
      simp only [Matrix.mulVec_mulVec]
      exact e2
    choose v hv using this
    exact ⟨v, funext hv⟩
  let Λ := Lam F Φ Ψ ((p : ℤ_[p]) ^ M) ((p : ℤ_[p]) ^ m)
  have hnear : ∀ g ∈ H, ∀ x, ((τ g).val *ᵥ (U' *ᵥ x), (ρ g).val *ᵥ x) ∈ Λ := by
    intro g hg x
    obtain ⟨e, he, d1, d2⟩ := hden g hg (max M m)
    have d3 : DvdMatrix ((p : ℤ_[p]) ^ (max M m)) ((τ g).val - (τ e).val) := by
      rw [hτ, hτ, ← Finset.sum_sub_distrib]
      refine DvdMatrix.sum fun j _ => ?_
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      exact ((d2 j).mul_l _).mul_r _
    obtain ⟨Z1, z1⟩ := (matrix_pow_dvd_of_le d3 (le_max_left _ _)).ex
    obtain ⟨Z2, z2⟩ := (matrix_pow_dvd_of_le d1 (le_max_right _ _)).ex
    have hF : Finsupp.single e x ∈ F := Finsupp.single_mem_supported _ _ he
    have e1 : ((τ g).val *ᵥ (U' *ᵥ x), (ρ g).val *ᵥ x) = (Φ (Finsupp.single e x), Ψ (Finsupp.single e x)) +
        ((p : ℤ_[p]) ^ M • (Z1 *ᵥ (U' *ᵥ x)), 0) + (0, (p : ℤ_[p]) ^ m • (Z2 *ᵥ x)) := by
      have t1 : (τ g).val = (τ e).val + (p : ℤ_[p]) ^ M • Z1 := by rw [← z1]; abel
      have t2 : (ρ g).val = (ρ e).val + (p : ℤ_[p]) ^ m • Z2 := by rw [← z2]; abel
      simp only [Φ, Ψ, fam_single]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, add_zero]
        rw [t1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
      · simp only [Prod.snd_add, add_zero]
        rw [t2, Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [e1]
    exact Submodule.add_mem _ (Submodule.add_mem _ (gen_mem hF) (left_mem _)) (right_mem _)
  have hst : ∀ g ∈ H, ∀ z ∈ Λ, ((τ g).val *ᵥ z.1, (ρ g).val *ᵥ z.2) ∈ Λ := by
    intro g hg z hz
    refine lam_stable (τ g).val.mulVecLin (ρ g).val.mulVecLin (fun c hc => ?_) hz
    refine sup_ind (((τ g).val.mulVecLin.prodMap (ρ g).val.mulVecLin).comp (Φ.prod Ψ)) Λ D
      (fun e he x => ?_) hc
    have := hnear (g * e) (H.mul_mem hg (hD he)) x
    rw [hom g hg e (hD he), hρ g hg e (hD he), Units.val_mul, Units.val_mul] at this
    simpa [Φ, Ψ, fam_single, Matrix.mulVec_mulVec, Matrix.mul_assoc] using this
  have hone : ∀ x, (U' *ᵥ x, x) ∈ Λ := fun x => by
    have := hnear 1 H.one_mem x
    rwa [hom_one hom, hom_one hρ, Units.val_one, Units.val_one, Matrix.one_mulVec, Matrix.one_mulVec] at this
  let L : Submodule ℤ_[p] (Fin s → ℤ_[p]) := Λ.map (LinearMap.fst ℤ_[p] _ _)
  have memL : ∀ x, x ∈ L ↔ ∃ y, (x, y) ∈ Λ := fun x => by
    constructor
    · rintro ⟨⟨x', y⟩, hz, rfl⟩
      exact ⟨y, hz⟩
    · rintro ⟨y, hy⟩
      exact ⟨(x, y), hy, rfl⟩
  obtain ⟨X, Y, σ', adm, hc, hXY, hYX, hL⟩ := hSub s h M H τ L hadm (fun x => (memL _).2 ⟨0, left_mem x⟩)
    (fun g hg x hx => by
      obtain ⟨y, hy⟩ := (memL x).1 hx
      refine ⟨(memL _).2 ⟨(ρ g).val *ᵥ y, hst g hg _ hy⟩, (memL _).2 ⟨(ρ g⁻¹).val *ᵥ y, ?_⟩⟩
      rw [← hom_inv hom hg]
      exact hst g⁻¹ (H.inv_mem hg) _ hy)
  obtain ⟨G, hG⟩ := exists_G (Λ := Λ) (X := X) fun a => (memL _).1 ((hL _).2 ⟨a, rfl⟩)
  obtain ⟨Z, hZ⟩ := cols X (fun j i => U' i j) fun j => by
    obtain ⟨a, ha⟩ := (hL _).1 ((memL _).2 ⟨_, hone (Pi.single j 1)⟩)
    exact ⟨a, by rw [← ha]; ext i; simp⟩
  have eZ : U' = X * Z := by ext i j; rw [hZ]
  have hz : ∀ y, (0, y) ∈ Λ → ∃ v, y = (p : ℤ_[p]) ^ m • v := fun y hy => lam_zero hrelF hAR hy
  exact ⟨s, σ', G, Z, adm, fun g hg i j => dvd_intertwine_sub_of_stable hz hG (hc g hg) (hst g hg) i j,
    fun i j => dvd_mul_sub_one_of_mem_lattice hz hG hone eZ i j⟩
end FramedDeformation.CrystallineBox.DivisibilityFamily
end
end
section
namespace FramedDeformation.CrystallineBox
theorem subLat_holds (p : ℕ) [Fact p.Prime] : SubLat p := PrimePowerNonzero.core p
theorem admissibleLatticeSum_holds (p : ℕ) [Fact p.Prime] : AdmissibleLatticeSum p := BlockRelationExistence.core p
theorem rationalTorsionLiuOfLattices_holds (p : ℕ) [Fact p.Prime] : RationalTorsionLiuOfLattices p := DivisibilityFamily.core p
end FramedDeformation.CrystallineBox
end
section
open scoped Matrix Classical
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.CrystallineBox.AdmissibleRankRepresentation
variable {p : ℕ} [Fact p.Prime]

def rkB (n0 n1 : ℕ) : Bool → ℕ
  | false => n0
  | true => n1
def latticePairFamily {n0 n1 : ℕ} (σ0 : Γ p → GL (Fin n0) ℤ_[p]) (σ1 : Γ p → GL (Fin n1) ℤ_[p]) :
    ∀ b, Γ p → GL (Fin (rkB n0 n1 b)) ℤ_[p]
  | false => σ0
  | true => σ1

theorem two (hS : AdmissibleLatticeSum p) {n0 n1 h : ℕ} {H : Subgroup (Γ p)} {σ0 : Γ p → GL (Fin n0) ℤ_[p]}
    {σ1 : Γ p → GL (Fin n1) ℤ_[p]} (a0 : IsCrystallineWithBasis H σ0 h) (a1 : IsCrystallineWithBasis H σ1 h) :
    ∃ (s : ℕ) (τ : Γ p → GL (Fin s) ℤ_[p]) (I0 : Matrix (Fin s) (Fin n0) ℤ_[p])
      (I1 : Matrix (Fin s) (Fin n1) ℤ_[p]) (R0 : Matrix (Fin n0) (Fin s) ℤ_[p])
      (R1 : Matrix (Fin n1) (Fin s) ℤ_[p]), IsCrystallineWithBasis H τ h ∧
      (∀ g, R0 * (τ g).val = (σ0 g).val * R0) ∧ (∀ g, R1 * (τ g).val = (σ1 g).val * R1) ∧
      R0 * I0 = 1 ∧ R1 * I1 = 1 ∧ R0 * I1 = 0 ∧ R1 * I0 = 0 := by
  obtain ⟨s, τ, I, R, ad, _, c2, c3, c4, _⟩ := hS Bool (rkB n0 n1) h H (latticePairFamily σ0 σ1)
    (fun b => by cases b; exacts [a0, a1])
  exact ⟨s, τ, I false, I true, R false, R true, ad, c2 false, c2 true, c3 false, c3 true,
    c4 false true (by simp), c4 true false (by simp)⟩

section lat
variable {a b : Type} [Fintype a] [Fintype b]

def lat (c : ℤ_[p]) (A : Matrix a b ℤ_[p]) : Submodule ℤ_[p] (b → ℤ_[p]) where
  carrier := {z | ∀ i, c ∣ (A *ᵥ z) i}
  add_mem' := fun {x y} hx hy i => by rw [Matrix.mulVec_add]; exact dvd_add (hx i) (hy i)
  zero_mem' := fun i => by simp
  smul_mem' := fun r x hx i => by rw [Matrix.mulVec_smul]; simpa using (hx i).mul_left r

theorem dvd_mulVec_of_matrix_dvd {c : ℤ_[p]} {B : Matrix a b ℤ_[p]} (h : DvdMatrix c B) (z : b → ℤ_[p]) (i : a) :
    c ∣ (B *ᵥ z) i := Finset.dvd_sum fun k _ => (h i k).mul_right _

theorem matrix_dvd_neg {c : ℤ_[p]} {B : Matrix a b ℤ_[p]} (h : DvdMatrix c B) : DvdMatrix c (-B) := fun i j => by
  simpa using h i j

theorem matrix_pow_dvd_of_succ {k : ℕ} {B : Matrix a b ℤ_[p]} (h : DvdMatrix ((p : ℤ_[p]) ^ (k + 1)) B) :
    DvdMatrix ((p : ℤ_[p]) ^ k) B := fun i j => (pow_dvd_pow _ (Nat.le_succ k)).trans (h i j)

theorem top_mem (k : ℕ) (A : Matrix a b ℤ_[p]) (x : b → ℤ_[p]) :
    (p : ℤ_[p]) ^ k • x ∈ lat ((p : ℤ_[p]) ^ k) A := fun i => by
  rw [Matrix.mulVec_smul]; simp

theorem stab {c : ℤ_[p]} {A : Matrix a b ℤ_[p]} {P : Matrix a a ℤ_[p]} {Q : Matrix b b ℤ_[p]}
    (h : DvdMatrix c (P * A - A * Q)) {z : b → ℤ_[p]} (hz : z ∈ lat c A) : Q *ᵥ z ∈ lat c A := fun i => by
  have e : A *ᵥ (Q *ᵥ z) = P *ᵥ (A *ᵥ z) - (P * A - A * Q) *ᵥ z := by
    simp [Matrix.mulVec_mulVec, Matrix.sub_mulVec]
  rw [e, Pi.sub_apply]
  exact dvd_sub (Finset.dvd_sum fun k _ => (hz k).mul_left _) (dvd_mulVec_of_matrix_dvd h z i)

theorem matrix_dvd_inv_intertwine {n m : ℕ} {c : ℤ_[p]} {A : Matrix (Fin n) (Fin m) ℤ_[p]} (P : GL (Fin n) ℤ_[p])
    (Q : GL (Fin m) ℤ_[p]) (h : DvdMatrix c (P.val * A - A * Q.val)) :
    DvdMatrix c (P⁻¹.val * A - A * Q⁻¹.val) := by
  have a1 : P⁻¹.val * P.val = 1 := P.inv_mul
  have a2 : Q.val * Q⁻¹.val = 1 := Q.mul_inv
  have e : P⁻¹.val * A - A * Q⁻¹.val = -(P⁻¹.val * (P.val * A - A * Q.val) * Q⁻¹.val) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc _ P.val A, a1, Matrix.one_mul,
      ← Matrix.mul_assoc _ A Q.val, Matrix.mul_assoc _ Q.val, a2, Matrix.mul_one, neg_sub]
  rw [e]
  exact matrix_dvd_neg ((h.mul_l _).mul_r _)

theorem lift {X : Matrix b b ℤ_[p]} {L : Submodule ℤ_[p] (b → ℤ_[p])}
    (h : ∀ x, x ∈ L ↔ ∃ y, x = X *ᵥ y) {M : Matrix b a ℤ_[p]} (hM : ∀ j, (fun i => M i j) ∈ L) :
    ∃ Z : Matrix b a ℤ_[p], M = X * Z := by
  choose y hy using fun j => (h _).1 (hM j)
  exact ⟨Matrix.of fun i j => y j i, Matrix.ext fun i j => congrFun (hy j) i⟩

theorem col_mem {c : ℤ_[p]} {A : Matrix a b ℤ_[p]} {o : Type} [Fintype o]
    {Z : Matrix b o ℤ_[p]} (h : DvdMatrix c (A * Z)) (j : o) : (fun i => Z i j) ∈ lat c A := fun i => by
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h i j

theorem matrix_dvd_mul_of_mem_lattice_iff {c : ℤ_[p]} {A : Matrix a b ℤ_[p]} {X : Matrix b b ℤ_[p]}
    (h : ∀ x, x ∈ lat c A ↔ ∃ y, x = X *ᵥ y) : DvdMatrix c (A * X) := fun i j => by
  have : (fun k => X k j) ∈ lat c A := (h _).2 ⟨Pi.single j 1, by ext k; simp⟩
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this i
end lat

section sys
variable {N : ℕ}

structure InverseSystemLevel₂ (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin N) ℤ_[p]) (h k : ℕ) where
  rk : ℕ
  rep : Γ p → GL (Fin rk) ℤ_[p]
  Gm : Matrix (Fin N) (Fin rk) ℤ_[p]
  Um : Matrix (Fin rk) (Fin N) ℤ_[p]
  adm : IsCrystallineWithBasis H rep h
  eqv : ∀ g ∈ H, DvdMatrix ((p : ℤ_[p]) ^ k) ((ρ g).val * Gm - Gm * (rep g).val)
  uni : DvdMatrix ((p : ℤ_[p]) ^ k) (Gm * Um - 1)

variable {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin N) ℤ_[p]} {h k : ℕ}

theorem step (hL : SubLat p) (hS : AdmissibleLatticeSum p) (a : InverseSystemLevel₂ H ρ h k) (b : InverseSystemLevel₂ H ρ h (k + 1)) :
    ∃ (c : InverseSystemLevel₂ H ρ h (k + 1)) (T : Matrix (Fin a.rk) (Fin c.rk) ℤ_[p]),
      (∀ g ∈ H, T * (c.rep g).val = (a.rep g).val * T) ∧ T * c.Um = a.Um ∧
      DvdMatrix ((p : ℤ_[p]) ^ k) (c.Gm - a.Gm * T) := by
  obtain ⟨s, τ, I0, I1, R0, R1, ad, r0, r1, e0, e1, z01, z10⟩ := two hS a.adm b.adm
  let A : Matrix (Fin N) (Fin s) ℤ_[p] := a.Gm * R0 - b.Gm * R1
  have hA : ∀ g ∈ H, DvdMatrix ((p : ℤ_[p]) ^ k) ((ρ g).val * A - A * (τ g).val) := fun g hg => by
    have e : (ρ g).val * A - A * (τ g).val = ((ρ g).val * a.Gm - a.Gm * (a.rep g).val) * R0 -
        ((ρ g).val * b.Gm - b.Gm * (b.rep g).val) * R1 := by
      simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, r0 g, r1 g]
      abel
    rw [e]
    exact ((a.eqv g hg).mul_r _).sub ((matrix_pow_dvd_of_succ (b.eqv g hg)).mul_r _)
  obtain ⟨X, Y, σ', ad', c1, c2, c3, c4⟩ := hL s h k H τ (lat ((p : ℤ_[p]) ^ k) A) ad
    (top_mem k A) fun g hg x hx => ⟨stab (hA g hg) hx, stab (matrix_dvd_inv_intertwine _ _ (hA g hg)) hx⟩
  have hAX := matrix_dvd_mul_of_mem_lattice_iff c4
  let Mc : Matrix (Fin s) (Fin N) ℤ_[p] := I0 * a.Um + I1 * b.Um
  have m0 : R0 * Mc = a.Um := by
    simp only [Mc, Matrix.mul_add, ← Matrix.mul_assoc, e0, z01, Matrix.one_mul, Matrix.zero_mul,
      add_zero]
  have m1 : R1 * Mc = b.Um := by
    simp only [Mc, Matrix.mul_add, ← Matrix.mul_assoc, e1, z10, Matrix.one_mul, Matrix.zero_mul,
      zero_add]
  have hM : DvdMatrix ((p : ℤ_[p]) ^ k) (A * Mc) := by
    have e : A * Mc = (a.Gm * a.Um - 1) - (b.Gm * b.Um - 1) := by
      simp only [A, Matrix.sub_mul, Matrix.mul_assoc, m0, m1]
      abel
    rw [e]
    exact a.uni.sub (matrix_pow_dvd_of_succ b.uni)
  obtain ⟨Z, hZ⟩ := lift c4 (col_mem hM)
  refine ⟨⟨s, σ', b.Gm * R1 * X, Z, ad', fun g hg => ?_, ?_⟩, R0 * X, fun g hg => ?_, ?_, ?_⟩
  · have q : R1 * ((τ g).val * X) = (b.rep g).val * (R1 * X) := by
      rw [← Matrix.mul_assoc, r1, Matrix.mul_assoc]
    have e : (ρ g).val * (b.Gm * R1 * X) - b.Gm * R1 * X * (σ' g).val =
        ((ρ g).val * b.Gm - b.Gm * (b.rep g).val) * (R1 * X) := by
      rw [Matrix.sub_mul]
      simp only [Matrix.mul_assoc, ← c1 g hg, q]
    rw [e]
    exact (b.eqv g hg).mul_r _
  · have e : b.Gm * R1 * X * Z = b.Gm * b.Um := by
      rw [Matrix.mul_assoc, ← hZ, Matrix.mul_assoc, m1]
    show DvdMatrix _ (b.Gm * R1 * X * Z - 1)
    rw [e]
    exact b.uni
  · show R0 * X * (σ' g).val = (a.rep g).val * (R0 * X)
    rw [Matrix.mul_assoc, ← c1 g hg, ← Matrix.mul_assoc, r0, Matrix.mul_assoc]
  · show R0 * X * Z = a.Um
    rw [Matrix.mul_assoc, ← hZ, m0]
  · show DvdMatrix _ (b.Gm * R1 * X - a.Gm * (R0 * X))
    have e : b.Gm * R1 * X - a.Gm * (R0 * X) = -(A * X) := by
      simp only [A, Matrix.sub_mul, Matrix.mul_assoc, neg_sub]
    rw [e]
    exact matrix_dvd_neg hAX

theorem nonempty_lv_of_quotient_of_admissible (q : IsQuotientOfAdmissibleLattice p H ρ h k) : Nonempty (InverseSystemLevel₂ H ρ h k) := by
  obtain ⟨n, σ, G, U, ad, e, u⟩ := q
  exact ⟨⟨n, σ, G, U, ad, e, u⟩⟩

theorem adm1_of_forall_quotient_of_admissible (hL : SubLat p) (hS : AdmissibleLatticeSum p) (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K]
    (ρ : Γ p → GL (Fin N) ℤ_[p]) (h : ℕ) (q : ∀ m, IsQuotientOfAdmissibleLattice p K.fixingSubgroup ρ h m) :
    TPowMemSpanInvariants K.fixingSubgroup ρ h := by
  have ne := fun m => nonempty_lv_of_quotient_of_admissible (q m)
  have st : ∀ k (a : InverseSystemLevel₂ K.fixingSubgroup ρ h k), _ := fun k a => step hL hS a (ne (k + 1)).some
  choose nx T t1 t2 g1 using st
  let sq : ∀ k, InverseSystemLevel₂ K.fixingSubgroup ρ h k := fun k => Nat.rec (ne 0).some nx k
  obtain ⟨d, P, Q, hP, hPQ⟩ := lim0 (iv' p) (ub' p) K h (fun g => (ρ g).val) 1 (fun k => (sq k).rk)
    (fun k => (sq k).rep) (fun k => (sq k).Um) (fun k => (sq k).Gm) (fun k => T k (sq k))
    (fun k => (sq k).adm) (fun k g hg => t1 k _ g hg) (fun k => t2 k _) (fun k => g1 k _)
    (fun k => (sq k).eqv) fun k => by
      have := matrix_dvd_neg (sq k).uni
      rwa [neg_sub] at this
  exact ⟨d, P, Q, hP, by simpa [Matrix.map_one] using hPQ⟩
end sys
end FramedDeformation.CrystallineBox.AdmissibleRankRepresentation
end
end
section
open scoped Matrix Classical
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.CrystallineBox.DualQuotient
open FramedDeformation.CrystallineBox.AdmissibleRankRepresentation
variable {p : ℕ} [Fact p.Prime]

theorem dual_quo (hL : SubLat p) {N : ℕ} (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin N) ℤ_[p]) (h m : ℕ)
    (q : IsQuotientOfAdmissibleLattice p H ρ h m) : IsQuotientOfAdmissibleLattice p H (dualCyclotomicTwist h ρ) h m := by
  obtain ⟨n, σ, G, U, ad, eq, un⟩ := q
  have hc : (p : ℤ_[p]) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  obtain ⟨X, Y, σ', ad', c1, c2, c3, c4⟩ := hL n h m H σ (lat ((p : ℤ_[p]) ^ m) G) ad
    (top_mem m G) fun g hg x hx => ⟨stab (eq g hg) hx, stab (matrix_dvd_inv_intertwine _ _ (eq g hg)) hx⟩
  obtain ⟨Wm, hW⟩ := (matrix_dvd_mul_of_mem_lattice_iff c4).ex
  have hWY : Wm * Y = G := smul_cancel hc (by
    rw [← Matrix.smul_mul, ← hW, Matrix.mul_assoc, c2, Matrix.mul_smul, Matrix.mul_one])
  have hY : ∀ g ∈ H, Y * (σ g).val = (σ' g).val * Y := fun g hg => smul_cancel hc (by
    have e : Y * (σ g).val * (X * Y) = Y * X * (σ' g).val * Y := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc Y, c1 g hg, ← Matrix.mul_assoc Y]
    rw [c2, c3, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul] at e
    exact e)
  have hD : ∀ g ∈ H, DvdMatrix ((p : ℤ_[p]) ^ m) ((σ' g).val * (Y * U) - Y * U * (ρ g).val) := fun g hg => by
    have e : G * ((σ g).val * U - U * (ρ g).val) = -(((ρ g).val * G - G * (σ g).val) * U) +
        ((ρ g).val * (G * U - 1) - (G * U - 1) * (ρ g).val) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]
      abel
    have d : DvdMatrix ((p : ℤ_[p]) ^ m) (G * ((σ g).val * U - U * (ρ g).val)) := by
      rw [e]
      exact (matrix_dvd_neg ((eq g hg).mul_r _)).add ((un.mul_l _).sub (un.mul_r _))
    obtain ⟨Z, hZ⟩ := lift c4 (col_mem d)
    have e2 : (σ' g).val * (Y * U) - Y * U * (ρ g).val = (p : ℤ_[p]) ^ m • Z := by
      have e3 : (σ' g).val * (Y * U) - Y * U * (ρ g).val = Y * ((σ g).val * U - U * (ρ g).val) := by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc Y (σ g).val, hY g hg]
        simp only [Matrix.mul_assoc]
      rw [e3, hZ, ← Matrix.mul_assoc, c3, Matrix.smul_mul, Matrix.one_mul]
    rw [e2]
    exact DvdMatrix.of_smul Z
  refine ⟨n, dualCyclotomicTwist h σ', (Y * U)ᵀ, Wmᵀ, (ops p).dual ℤ_[p] n h H σ' ((fn p) ℤ_[p] isFiniteFlatAlgebra_padicInt_self).1 ad',
    fun g hg => ?_, ?_⟩
  · have tv : ∀ {k : ℕ} (r : Γ p → GL (Fin k) ℤ_[p]), (dualCyclotomicTwist h r g).val =
        algebraMap ℤ_[p] ℤ_[p] (cyclotomicCharacter (Qp p) p g.toRingEquiv ^ (-(h : ℤ))).val •
          ((r g)⁻¹.val)ᵀ := fun r => by
      rw [dualCyclotomicTwist, BreuilKisin.GaloisInvariantsOfPeriods.tw_val]
      rfl
    have d := matrix_dvd_neg (matrix_dvd_inv_intertwine (σ' g) (ρ g) (hD g hg))
    rw [tv, tv, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← Matrix.transpose_mul,
      ← Matrix.transpose_mul, ← Matrix.transpose_sub, ← neg_sub]
    exact DvdMatrix.smul (fun i j => by simpa using d j i) _
  · rw [← Matrix.transpose_mul, ← Matrix.mul_assoc, hWY]
    have e : (G * U)ᵀ - 1 = (G * U - 1)ᵀ := by simp
    rw [e]
    exact fun i j => un j i
end FramedDeformation.CrystallineBox.DualQuotient
end
end
section
open scoped Matrix Classical
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.CrystallineBox

theorem integralTorsionLiuOfLattices_holds (p : ℕ) [Fact p.Prime] : IntegralTorsionLiuOfLattices p := fun hL hS N h H ρ ho q => by
  obtain ⟨K, fd, rfl⟩ := (PadicHodge.trans p).fixed H ho
  exact BreuilKisin.sq (rg p) (fn p) ℤ_[p] N h _ ρ isFiniteFlatAlgebra_padicInt_self inferInstance ho
    (AdmissibleRankRepresentation.adm1_of_forall_quotient_of_admissible hL hS K ρ h q)
    (AdmissibleRankRepresentation.adm1_of_forall_quotient_of_admissible hL hS K _ h fun m => DualQuotient.dual_quo hL _ ρ h m (q m))
end FramedDeformation.CrystallineBox
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.CrystallineBox.NormDivisibilityMatrices
variable {p : ℕ} [Fact p.Prime]

theorem toL_val_apply₂ {n : ℕ} {E : PadicCoeffField p} (ρ : Γ p → GL (Fin n) (OE E)) (g : Γ p) (i j : Fin n) :
    (toL ρ g).val i j = (((ρ g).val i j : OE E) : Qp p) := rfl

theorem dvd_of_norm {E : PadicCoeffField p} (y : OE E) (k : ℕ) (hy : ‖(y : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ k) :
    (p : OE E) ^ k ∣ y := by
  have hp : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpk : 0 < ‖(p : Qp p)‖ ^ k := pow_pos (norm_pos_iff.2 hp) k
  refine ⟨⟨(y : Qp p) / (p : Qp p) ^ k, ⟨?_, ?_⟩⟩, Subtype.ext ?_⟩
  · exact div_mem y.2.1 (pow_mem (IntermediateField.natCast_mem E p) k)
  · rw [norm_div, norm_pow]; exact div_le_one_of_le₀ hy hpk.le
  · simp [mul_div_cancel₀ _ (pow_ne_zero k hp)]

theorem norm_algebraMap_padicInt₄ (a : ℤ_[p]) : ‖algebraMap ℤ_[p] (Qp p) a‖ = ‖a‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]; exact (PadicAlgCl.norm_extends p _).trans (by simp)

theorem norm_p_lt : ‖(p : Qp p)‖ < 1 := by
  have := norm_algebraMap_padicInt₄ (p := p) p
  rw [map_natCast] at this
  rw [this, PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem restrictScalarsMatrix_mulVec₂ {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
    (a : Matrix (Fin n) (Fin n) A) (y : Fin (n * d) → ℤ_[p]) :
    rM e a *ᵥ y = (bb n e).equivFun (a *ᵥ (bb n e).equivFun.symm y) := by
  have h := LinearMap.toMatrix_mulVec_repr (bb n e) (bb n e) ((Matrix.toLin' a).restrictScalars ℤ_[p])
    ((bb n e).equivFun.symm y)
  rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] at h
  rw [rM, h, Module.Basis.equivFun_apply]; rfl

theorem restrictScalarsMatrix_sub_pow_dvd {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
    (a b : Matrix (Fin n) (Fin n) A) (k : ℕ) (h : ∀ i j, (p : A) ^ k ∣ a i j - b i j) :
    DvdMatrix ((p : ℤ_[p]) ^ k) (rM e a - rM e b) := by
  refine dvdMatrix_toMatrix_sub (bb n e) (bb n e) ((Matrix.toLin' a).restrictScalars ℤ_[p])
    ((Matrix.toLin' b).restrictScalars ℤ_[p]) k fun v i => ?_
  simp only [LinearMap.restrictScalars_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    ← Finset.sum_sub_distrib, ← sub_mul]
  exact Finset.dvd_sum fun l _ => (h i l).mul_right _

theorem ev_near {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) {g0 : Γ p} (hg : g0 ∈ H)
    (r : ℝ) (hr : 0 < r) : ∀ᶠ x in nhds g0, x ∈ H ∧ ∀ i j, ‖(ρ g0).val i j - (ρ x).val i j‖ ≤ r := by
  have hc : ContinuousAt (fun g => (ρ g).val) g0 := hρ.2.2.continuousAt (hρ.1.mem_nhds hg)
  refine Filter.Eventually.and (hρ.1.mem_nhds hg) ?_
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  have hij : ContinuousAt (fun g => (ρ g).val i j) g0 :=
    (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hc)
  filter_upwards [hij.eventually (Metric.closedBall_mem_nhds ((ρ g0).val i j) hr)] with x hx
  rw [dist_eq_norm] at hx
  rwa [norm_sub_rev]

theorem eventually_restrictScalarsMatrix_sub_pow_dvd {E : PadicCoeffField p} {n d : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {ρ' : Γ p → GL (Fin n) (OE E)}
    (hρ : IsRepL H ρ) (he : ∀ g ∈ H, toL ρ' g = ρ g) (e : Module.Basis (Fin d) ℤ_[p] (OE E)) {g0 : Γ p}
    (hg : g0 ∈ H) (k : ℕ) :
    ∀ᶠ x in nhds g0, x ∈ H ∧ DvdMatrix ((p : ℤ_[p]) ^ k) (rM e (ρ' g0).val - rM e (ρ' x).val) := by
  have hp : 0 < ‖(p : Qp p)‖ ^ k :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) k
  filter_upwards [ev_near hρ hg _ hp] with x hx
  refine ⟨hx.1, restrictScalarsMatrix_sub_pow_dvd e _ _ k fun i j => dvd_of_norm _ k ?_⟩
  have h := hx.2 i j
  rw [← he x hx.1, ← he g0 hg, toL_val_apply₂, toL_val_apply₂] at h
  simpa using h

theorem gl_ext {n : ℕ} {E : PadicCoeffField p} {X Y : GL (Fin n) (OE E)}
    (h : Matrix.GeneralLinearGroup.map (OE E).val.toRingHom X = Matrix.GeneralLinearGroup.map (OE E).val.toRingHom Y) :
    X = Y :=
  Units.ext (Matrix.ext fun i j => Subtype.ext (congrArg (fun M : GL (Fin n) (Qp p) => M.val i j) h))

theorem hom_of {n : ℕ} {E : PadicCoeffField p} {H : Subgroup (Γ p)} {ρ : LRep p n} {ρ' : Γ p → GL (Fin n) (OE E)}
    (hρ : IsRepL H ρ) (he : ∀ g ∈ H, toL ρ' g = ρ g) : BreuilKisin.Hom H ρ' := fun a ha b hb => gl_ext (by
  have e1 : ∀ g ∈ H, Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (ρ' g) = ρ g := he
  rw [map_mul, e1 _ (H.mul_mem ha hb), e1 a ha, e1 b hb, hρ.2.1 a ha b hb])

theorem hom0 {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
    {H : Subgroup (Γ p)} {ρ' : Γ p → GL (Fin n) A} {ρ₀ : Γ p → GL (Fin (n * d)) ℤ_[p]}
    (h0 : ∀ g, (ρ₀ g).val = rM e (ρ' g).val) (h : BreuilKisin.Hom H ρ') : BreuilKisin.Hom H ρ₀ := fun a ha b hb =>
  Units.ext (by rw [Units.val_mul, h0, h0, h0, h a ha b hb, Units.val_mul, restrictScalarsMatrix_mul₂])

def basisExpansionMatrix {E : PadicCoeffField p} {d : ℕ} (N : ℕ) (e : Module.Basis (Fin d) ℤ_[p] (OE E)) : Matrix (Fin N) (Fin (N * d)) (Qp p) :=
  Matrix.of fun i c => ((bb N e c i : OE E) : Qp p)

theorem coe_sum_smul {E : PadicCoeffField p} {ι : Type} [Fintype ι] (a : ι → ℤ_[p]) (v : ι → OE E) :
    ((∑ c, a c • v c : OE E) : Qp p) = ∑ c, algebraMap ℤ_[p] (Qp p) (a c) * (v c : Qp p) := by
  simp [Algebra.smul_def]

theorem qM_mul_restrictScalarsMatrix₂ {E : PadicCoeffField p} {N d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE E)) (a : Matrix (Fin N) (Fin N) (OE E)) :
    basisExpansionMatrix N e * (rM e a).map (algebraMap ℤ_[p] (Qp p)) = a.map (fun y => (y : Qp p)) * basisExpansionMatrix N e := by
  ext i c
  have h1 := congrArg (fun v : Fin N → OE E => ((v i : OE E) : Qp p)) ((bb N e).sum_repr (a *ᵥ bb N e c))
  simp only [Finset.sum_apply, Pi.smul_apply] at h1
  rw [coe_sum_smul] at h1
  simp only [Matrix.mul_apply, Matrix.map_apply, basisExpansionMatrix, Matrix.of_apply, rM, LinearMap.toMatrix_apply,
    LinearMap.restrictScalars_apply, Matrix.toLin'_apply]
  rw [Finset.sum_congr rfl fun c' _ => mul_comm _ _, h1, Matrix.mulVec, dotProduct]
  simp

theorem qM_mul_uM_eq_one₂ {E : PadicCoeffField p} {N d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE E)) :
    basisExpansionMatrix N e * (uM e N).map (algebraMap ℤ_[p] (Qp p)) = 1 := by
  ext i j
  have h1 := congrArg (fun v : Fin N → OE E => ((v i : OE E) : Qp p))
    ((bb N e).sum_repr (((Algebra.linearMap ℤ_[p] (OE E)).compLeft (Fin N)) (Pi.basisFun ℤ_[p] (Fin N) j)))
  simp only [Finset.sum_apply, Pi.smul_apply] at h1
  rw [coe_sum_smul] at h1
  simp only [Matrix.mul_apply, Matrix.map_apply, basisExpansionMatrix, Matrix.of_apply, uM, LinearMap.toMatrix_apply]
  rw [Finset.sum_congr rfl fun c' _ => mul_comm _ _, h1]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

end FramedDeformation.CrystallineBox.NormDivisibilityMatrices
end
end
section
open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.LimitsOfData FramedDeformation.CrystallineBox.NormDivisibilityMatrices
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.CrystallineBox.AdmissiblePushforward
variable {p : ℕ} [Fact p.Prime]

theorem admissible_map_algHom {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A'] {n h : ℕ}
    {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) A} (a : IsCrystallineWithBasis H ρ h) (x : A →ₐ[ℤ_[p]] A') :
    IsCrystallineWithBasis H (psh x.toRingHom ρ) h := by
  obtain ⟨P, Q, h1, h2⟩ := a
  refine ⟨P.map (mx x).B, Q.map (mx x).B, fun g hg => ?_, ?_⟩
  · conv_rhs => rw [← h1 g hg, Matrix.map_mul]
    congr 1
    · ext i j; exact (x_aB x _).symm
    · ext i j; exact (coeffMap_galois_comm x g _).symm
  · rw [← Matrix.map_mul, h2, map_smul', map_pow, coeffMap_period_t, Matrix.map_one _ (map_zero _) (map_one _)]

theorem crystalline_weights_of_admissible {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {N d h : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p N}
    {ρ' : Γ p → GL (Fin N) (OE E)} (hρ : IsRepL H ρ) (he : ∀ g ∈ H, toL ρ' g = ρ g)
    (e : Module.Basis (Fin d) ℤ_[p] (OE E)) (ρ₀ : Γ p → GL (Fin (N * d)) ℤ_[p])
    (h0 : ∀ g, (ρ₀ g).val = rM e (ρ' g).val) (hom : BreuilKisin.Hom H ρ₀) (adm : IsCrystallineWithBasis H ρ₀ h) :
    PerfectRingCohomology.IsCrystallineWithWeights H ρ (Set.Icc 0 h) := by
  set x := Algebra.ofId ℤ_[p] (OE E)
  have hv : ∀ g, (toL (psh x.toRingHom ρ₀) g).val = (rM e (ρ' g).val).map (algebraMap ℤ_[p] (Qp p)) :=
    fun g => by ext i j; rw [toL_val_apply₂, ← h0]; rfl
  have hr : IsRepL H (toL (psh x.toRingHom ρ₀)) := by
    refine ⟨hρ.1, fun a ha b hb => ?_, ?_⟩
    · simp only [toL, psh, hom a ha b hb, map_mul]
    · intro g0 hg0
      rw [show (fun g => (toL (psh x.toRingHom ρ₀) g).val) =
        fun g => (rM e (ρ' g).val).map (algebraMap ℤ_[p] (Qp p)) from funext hv]
      refine continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun j => ?_
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (NormDivisibilityMatrices.norm_p_lt (p := p))
      filter_upwards [nhdsWithin_le_nhds (eventually_restrictScalarsMatrix_sub_pow_dvd hρ he e hg0 k)] with y hy
      obtain ⟨z, hz⟩ := hy.2 i j
      rw [dist_eq_norm, Matrix.map_apply, Matrix.map_apply, norm_sub_rev, ← map_sub, norm_algebraMap_padicInt₄,
        ← Matrix.sub_apply, hz, norm_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) z.norm_le_one) ?_
      rwa [norm_pow, ← norm_algebraMap_padicInt₄, map_natCast]
  obtain ⟨c1, c2⟩ := ((BreuilKisin.int' p) E (N * d) h H _ inferInstance hr).1 (admissible_map_algHom adm x)
  refine PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_quotient (q := basisExpansionMatrix N e) (s := (uM e N).map (algebraMap ℤ_[p] (Qp p))) (qM_mul_uM_eq_one₂ e)
    (fun g hg => ?_) ⟨c1, fun γ i hi => c2 γ i hi⟩
  rw [hv, qM_mul_restrictScalarsMatrix₂, ← he g hg]; rfl

def CoordinateMatrix₂ {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d s : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
    (w : Fin s → Fin n → A) : Matrix (Fin (n * d)) (Fin s) ℤ_[p] :=
  Matrix.of fun c i => (bb n e).repr (w i) c

theorem coordinateMatrix_mulVec₂ {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d s : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
    (w : Fin s → Fin n → A) (y : Fin s → ℤ_[p]) : CoordinateMatrix₂ e w *ᵥ y = (bb n e).equivFun (∑ i, y i • w i) := by
  ext c; simp [CoordinateMatrix₂, Matrix.mulVec, dotProduct, map_sum, mul_comm]

theorem sum_U {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d s : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
    (w : Fin s → Fin n → A) (σ' : Γ p → GL (Fin n) A) (σ₀ : Γ p → GL (Fin (n * d)) ℤ_[p])
    (h0 : ∀ g, (σ₀ g).val = rM e (σ' g).val) (c : Γ p →₀ (Fin s → ℤ_[p])) :
    (c.sum fun g y => (σ₀ g).val *ᵥ (CoordinateMatrix₂ e w *ᵥ y)) =
      (bb n e).equivFun (c.sum fun g y => (σ' g).val *ᵥ ∑ i, y i • w i) := by
  rw [map_finsuppSum]; simp only [h0, restrictScalarsMatrix_mulVec₂, coordinateMatrix_mulVec₂, LinearEquiv.symm_apply_apply]

theorem sum_R {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
    (σ' : Γ p → GL (Fin n) A) (σ₀ : Γ p → GL (Fin (n * d)) ℤ_[p])
    (h0 : ∀ g, (σ₀ g).val = rM e (σ' g).val) (c : Γ p →₀ (Fin (n * d) → ℤ_[p])) :
    (c.sum fun g y => (σ₀ g).val *ᵥ y) =
      (bb n e).equivFun (c.sum fun g y => (σ' g).val *ᵥ ∑ i, y i • bb n e i) := by
  rw [map_finsuppSum]; simp only [h0, restrictScalarsMatrix_mulVec₂, Module.Basis.equivFun_symm_apply]

theorem sum_coe {E : PadicCoeffField p} {n s : ℕ} {H : Subgroup (Γ p)} {σ : LRep p n} {σ' : Γ p → GL (Fin n) (OE E)}
    (he : ∀ g ∈ H, toL σ' g = σ g) (w : Fin s → Fin n → OE E) (u : Fin s → Fin n → Qp p)
    (hw : ∀ i a, ((w i a : OE E) : Qp p) = u i a) (c : Γ p →₀ (Fin s → ℤ_[p])) (hc : ∀ g ∈ c.support, g ∈ H) :
    (c.sum fun g y => (σ g).val *ᵥ ∑ i, y i • u i) =
      fun a => (((c.sum fun g y => (σ' g).val *ᵥ ∑ i, y i • w i) a : OE E) : Qp p) := by
  funext a
  simp only [Finsupp.sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun g hg => by rw [← he g (hc g hg)]]
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Algebra.smul_def, ← hw, toL_val_apply₂]

end FramedDeformation.CrystallineBox.AdmissiblePushforward
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData FramedDeformation.CrystallineBox.NormDivisibilityMatrices FramedDeformation.CrystallineBox.AdmissiblePushforward
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.CrystallineBox.TorsionLiuBaseCase
variable {p : ℕ} [Fact p.Prime]

def TorsionLiuHypothesis (N : ℕ) (lo hi : ℤ) (H : Subgroup (Γ p)) (ρ : LRep p N) : Prop :=
  ∀ (m s : ℕ) (x : Fin s → Fin N → Qp p), (∀ i a, ‖x i a‖ ≤ 1) →
    ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, LRep p (n j)) (u : ∀ j, Fin s → Fin (n j) → Qp p)
      (D : Set (Γ p)), D ⊆ H ∧ (H : Set (Γ p)) ⊆ closure D ∧
      (∀ j, PerfectRingCohomology.IsCrystallineWithWeights H (σ j) (Set.Icc lo hi) ∧ IsIntegralRepOn H (σ j) ∧ ∀ i a, ‖u j i a‖ ≤ 1) ∧
      ∀ c : Γ p →₀ (Fin s → ℤ_[p]), (∀ g ∈ c.support, g ∈ D) →
        (∀ j, (c.sum fun g y => (σ j g).val *ᵥ ∑ i, y i • u j i) = 0) →
        ∀ a, ‖(c.sum fun g y => (ρ g).val *ᵥ ∑ i, y i • x i) a‖ ≤ ‖(p : Qp p)‖ ^ m

theorem side {n s h : ℕ} {H : Subgroup (Γ p)} {σ : LRep p n} (u : Fin s → Fin n → Qp p)
    (hc : PerfectRingCohomology.IsCrystallineWithWeights H σ (Set.Icc 0 h)) (hi : IsIntegralRepOn H σ) (hu : ∀ i a, ‖u i a‖ ≤ 1) :
    ∃ (E : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E) (d : ℕ) (e : Module.Basis (Fin d) ℤ_[p] (OE E))
      (σ' : Γ p → GL (Fin n) (OE E)) (w : Fin s → Fin n → OE E) (σ₀ : Γ p → GL (Fin (n * d)) ℤ_[p]),
      (∀ g ∈ H, toL σ' g = σ g) ∧ (∀ i a, ((w i a : OE E) : Qp p) = u i a) ∧
      (∀ g, (σ₀ g).val = rM e (σ' g).val) ∧ BreuilKisin.Hom H σ₀ ∧ IsCrystallineWithBasis H σ₀ h := by
  have hr : IsRepL H σ := hc.1.1
  have : Finite (Set.range fun z : Fin s × Fin n => u z.1 z.2) := (Set.finite_range _).to_subtype
  have fd0 : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (Set.range fun z : Fin s × Fin n => u z.1 z.2)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  obtain ⟨E, σ', hE, fdE, he⟩ := (PadicHodge.trans p).fld n H σ hr hi _ fd0
  have := fdE
  have ff : FF p (OE E) := ⟨inferInstance, inferInstance⟩
  obtain ⟨d, ⟨e⟩⟩ := exists_basis_of_isFiniteFlatAlgebra ff
  obtain ⟨σ₀, h0, hadm, -⟩ := res e (BreuilKisin.ops p) ((BreuilKisin.fn p) _ ff).1 σ' H h
  have hw : ∀ i a, u i a ∈ OE E := fun i a =>
    ⟨hE (IntermediateField.subset_adjoin _ _ ⟨(i, a), rfl⟩), hu i a⟩
  refine ⟨E, fdE, d, e, σ', fun i a => ⟨u i a, hw i a⟩, σ₀, he, fun i a => rfl, h0,
    hom0 e h0 (hom_of hr he), hadm ?_⟩
  have hr' : IsRepL H (toL σ') := PerfectRingCohomology.PhiModuleAlgebra.rep_congr hr fun g hg => by rw [he g hg]
  have cw' : PerfectRingCohomology.IsCrystallineWithWeights H (toL σ') (Set.Icc 0 h) := PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_subrep (ι := 1) (l := 1) (Matrix.one_mul 1)
    (fun g hg => by rw [he g hg, Matrix.mul_one, Matrix.one_mul]) hc
  exact ((BreuilKisin.int' p) E n h H σ' fdE hr').2 ⟨cw'.1, fun γ i hi => cw'.2 γ i hi⟩

theorem case0 (hz : TLz p) (hq : TLq p) {N h : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p N} (hρ : IsRepL H ρ)
    (hi : IsIntegralRepOn H ρ) (hy : TorsionLiuHypothesis N 0 h H ρ) : PerfectRingCohomology.IsCrystallineWithWeights H ρ (Set.Icc 0 h) := by
  have fd0 : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (∅ : Set (Qp p))) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => absurd hx (Set.notMem_empty x)
  obtain ⟨E, ρ', -, fdE, he⟩ := (PadicHodge.trans p).fld N H ρ hρ hi _ fd0
  have := fdE
  have ff : FF p (OE E) := ⟨inferInstance, inferInstance⟩
  obtain ⟨d, ⟨e⟩⟩ := exists_basis_of_isFiniteFlatAlgebra ff
  obtain ⟨ρ₀, h0, -, -⟩ := res e (BreuilKisin.ops p) ((BreuilKisin.fn p) _ ff).1 ρ' H h
  have hom : BreuilKisin.Hom H ρ₀ := hom0 e h0 (hom_of hρ he)
  refine crystalline_weights_of_admissible hρ he e ρ₀ h0 hom (hz (N * d) h H ρ₀ hρ.1 fun m => ?_)
  obtain ⟨J, fJ, n, σ, u, D, hDH, hcl, hσ, hrel⟩ :=
    hy m (N * d) (fun i a => ((bb N e i a : OE E) : Qp p)) fun i a => (bb N e i a).2.2
  choose E' fd' d' e' σ' w σ₀ hs using fun j => side (u j) (hσ j).1 (hσ j).2.1 (hσ j).2.2
  refine hq (N * d) h m H ρ₀ J (fun j => n j * d' j) σ₀ (fun j => CoordinateMatrix₂ (e' j) (w j)) D hom
    (fun j => ⟨(hs j).2.2.2.1, (hs j).2.2.2.2⟩) hDH ?_ ?_
  · intro g hg M
    have ev := (eventually_restrictScalarsMatrix_sub_pow_dvd hρ he e hg M).and
      (Filter.eventually_all.2 fun j => eventually_restrictScalarsMatrix_sub_pow_dvd (hσ j).1.1.1 (hs j).1 (e' j) hg M)
    obtain ⟨x, hxD, h1, h2⟩ := ((mem_closure_iff_frequently.1 (hcl hg)).and_eventually ev).exists
    refine ⟨x, hxD, ?_, fun j => ?_⟩
    · rw [h0, h0]; exact h1.2
    · rw [(hs j).2.2.1, (hs j).2.2.1]; exact (h2 j).2
  · intro c hc hj i
    have hcH : ∀ g ∈ c.support, g ∈ H := fun g hg => hDH (hc g hg)
    have hsig : ∀ j, (c.sum fun g y => (σ j g).val *ᵥ ∑ i, y i • u j i) = 0 := fun j => by
      have := hj j
      rw [sum_U (e' j) (w j) (σ' j) (σ₀ j) (hs j).2.2.1 c] at this
      rw [sum_coe (hs j).1 (w j) (u j) (hs j).2.1 c hcH, (LinearEquiv.map_eq_zero_iff _).1 this]
      funext a; simp
    have hb := hrel c hc hsig
    have eq := sum_coe he (fun i => bb N e i) (fun i a => ((bb N e i a : OE E) : Qp p)) (fun i a => rfl) c hcH
    rw [eq] at hb
    choose z hz using fun a => dvd_of_norm _ m (hb a)
    rw [sum_R e ρ' ρ₀ h0 c]
    have : (c.sum fun g y => (ρ' g).val *ᵥ ∑ i, y i • bb N e i) = ((p : ℤ_[p]) ^ m) • (fun a => z a) :=
      funext fun a => by rw [Pi.smul_apply, Algebra.smul_def, map_pow, map_natCast, ← hz a]
    rw [this, map_smul, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _

end FramedDeformation.CrystallineBox.TorsionLiuBaseCase
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin FramedDeformation.CrystallineBox.NormDivisibilityMatrices FramedDeformation.CrystallineBox.TorsionLiuBaseCase
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.CrystallineBox.TorsionLiuTwist
variable {p : ℕ} [Fact p.Prime]

def twL {n : ℕ} (c : ℤ) (ρ : LRep p n) : LRep p n := fun g =>
  Matrix.GeneralLinearGroup.scalar (Fin n) (epsL g ^ c) * ρ g

theorem cyclotomicTwist_val₂ {n : ℕ} (c : ℤ) (ρ : LRep p n) (g : Γ p) :
    (twL c ρ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g).val := by
  rw [twL, Units.val_mul, Matrix.smul_eq_diagonal_mul]; rfl

theorem localCyclotomic_mul (a b : Γ p) : epsL (a * b) = epsL a * epsL b := by
  rw [epsL, epsL, epsL, ← map_mul, ← map_mul]; rfl

theorem eps_alg (g : Γ p) (c : ℤ) : ((epsL g ^ c : (Qp p)ˣ) : Qp p) =
    algebraMap ℤ_[p] (Qp p) ((cyclotomicCharacter (Qp p) p g.toRingEquiv ^ c : ℤ_[p]ˣ) : ℤ_[p]) := by
  rw [epsL, ← map_zpow]; rfl

theorem norm_eps (g : Γ p) (c : ℤ) : ‖((epsL g ^ c : (Qp p)ˣ) : Qp p)‖ = 1 := by
  rw [eps_alg, norm_algebraMap_padicInt₄]; exact PadicInt.isUnit_iff.1 (Units.isUnit _)

theorem eps_cont {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (c : ℤ) :
    ContinuousOn (fun g => ((epsL g ^ c : (Qp p)ˣ) : Qp p)) H := by
  have t := ((local_admissibility_laws p).twist 1 H 1 (twL c 1) c fun g _ => cyclotomicTwist_val₂ c 1 g).1 ((local_admissibility_laws p).triv 1 H ho).1
  have h2 := ((continuous_apply 0).comp (continuous_apply 0)).comp_continuousOn t.1.2.2
  refine h2.congr fun g _ => ?_
  show _ = (twL c 1 g).val 0 0
  rw [cyclotomicTwist_val₂]; simp

theorem rep_tw {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} (c : ℤ) (h : IsRepL H ρ) : IsRepL H (twL c ρ) := by
  refine ⟨h.1, fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, cyclotomicTwist_val₂, cyclotomicTwist_val₂, cyclotomicTwist_val₂, h.2.1 a ha b hb, localCyclotomic_mul, mul_zpow, Units.val_mul,
      Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · exact ((eps_cont h.1 c).smul h.2.2).congr fun g _ => cyclotomicTwist_val₂ c ρ g

theorem integral_cyclotomicTwist₂ {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} (c : ℤ) (h : IsIntegralRepOn H ρ) : IsIntegralRepOn H (twL c ρ) :=
  fun g hg i j => by
    rw [cyclotomicTwist_val₂, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_eps, one_mul]; exact h g hg i j

theorem crystalline_weights_cyclotomic_twist {n : ℕ} {H : Subgroup (Γ p)} {ρ τ : LRep p n} {S : Set ℤ} (c : ℤ)
    (h : ∀ g ∈ H, (τ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g).val) (cw : PerfectRingCohomology.IsCrystallineWithWeights H ρ S) :
    PerfectRingCohomology.IsCrystallineWithWeights H τ {i | i + c ∈ S} := by
  obtain ⟨h1, -, -, h4⟩ := (local_admissibility_laws p).twist n H ρ τ c h
  exact ⟨h1 cw.1, fun γ i hi => cw.2 γ (i + c) (by rwa [← h4])⟩

def tc {s : ℕ} (c : ℤ) (f : Γ p →₀ (Fin s → ℤ_[p])) : Γ p →₀ (Fin s → ℤ_[p]) :=
  Finsupp.onFinset f.support (fun g => ((cyclotomicCharacter (Qp p) p g.toRingEquiv ^ c : ℤ_[p]ˣ) : ℤ_[p]) • f g)
    fun g hg => Finsupp.mem_support_iff.2 fun h0 => hg (by rw [h0, smul_zero])

theorem sum_tw {n s : ℕ} (c : ℤ) (σ : LRep p n) (u : Fin s → Fin n → Qp p) (f : Γ p →₀ (Fin s → ℤ_[p])) :
    ((tc c f).sum fun g y => (σ g).val *ᵥ ∑ i, y i • u i) =
      f.sum fun g y => (twL c σ g).val *ᵥ ∑ i, y i • u i := by
  rw [tc, Finsupp.onFinset_sum _ (fun g => by simp)]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun g _ => ?_
  show _ = (twL c σ g).val *ᵥ ∑ i, f g i • u i
  rw [cyclotomicTwist_val₂, Matrix.smul_mulVec, eps_alg]
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.mulVec_smul, algebraMap_smul]

theorem hy_cyclotomicTwist_shift_to_zero {N : ℕ} {lo hi : ℤ} {H : Subgroup (Γ p)} {ρ : LRep p N} (hl : lo ≤ hi) (hy : TorsionLiuHypothesis N lo hi H ρ) :
    TorsionLiuHypothesis N 0 ((hi - lo).toNat) H (twL lo ρ) := by
  intro m s x hx
  obtain ⟨J, fJ, n, σ, u, D, hDH, hcl, hσ, hrel⟩ := hy m s x hx
  have hS : {i : ℤ | i + lo ∈ Set.Icc lo hi} = Set.Icc 0 ((hi - lo).toNat : ℤ) := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_Icc]; omega
  refine ⟨J, fJ, n, fun j => twL lo (σ j), u, D, hDH, hcl, fun j => ⟨hS ▸ crystalline_weights_cyclotomic_twist lo
    (fun g _ => cyclotomicTwist_val₂ lo (σ j) g) (hσ j).1, integral_cyclotomicTwist₂ lo (hσ j).2.1, (hσ j).2.2⟩, fun c hc hj a => ?_⟩
  have := hrel (tc lo c) (fun g hg => hc g (Finsupp.support_onFinset_subset hg))
    (fun j => by rw [sum_tw]; exact hj j) a
  rwa [sum_tw] at this

theorem torsionCrystallineLiu_of_integral_rational (hz : TLz p) (hq : TLq p) : TorsionCrystallineLiu p := by
  intro N lo hi H ρ hl hρ hi hy
  have c0 := case0 hz hq (rep_tw lo hρ) (integral_cyclotomicTwist₂ lo hi) (hy_cyclotomicTwist_shift_to_zero hl hy)
  have := crystalline_weights_cyclotomic_twist (-lo) (ρ := twL lo ρ) (τ := ρ) (fun g _ => by
    rw [cyclotomicTwist_val₂, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]) c0
  convert this using 1
  ext i; simp only [Set.mem_ofPred_eq, Set.mem_Icc]; omega

end FramedDeformation.CrystallineBox.TorsionLiuTwist
end
end
section
namespace FramedDeformation.CrystallineBox
theorem torsionLiuOfIntegralRational_holds (p : ℕ) [Fact p.Prime] : TorsionLiuOfIntegralRational p := fun hz hq => TorsionLiuTwist.torsionCrystallineLiu_of_integral_rational hz hq
end FramedDeformation.CrystallineBox
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PadicHodge

namespace FramedDeformation.CrystallineBox.WeightBoxEquivalence₂
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem wt_of_box {lo hi : ℤ} {k : Fld} {P : Ideal Zb} {r : Rep N (Ol p)} {j : Qb →+* Ql p}
    (hj : Ind j P) (h : AutomorphyLifting.X.IsCrystallineWeightsIn N lo hi k P r) :
    PerfectRingCohomology.IsCrystallineWithWeights (localGaloisComap j k P) (localPullbackRep j r) (Set.Icc lo hi) := by
  obtain ⟨c, M, m, hM⟩ := h
  refine ⟨c.2 j hj, fun γ i hi' => ?_⟩
  have e := m.ht hj γ i
  have : i ∈ M ((γ : Qp p →+* Qp p).comp j) := by
    rw [← Multiset.count_ne_zero, e]; exact hi'
  exact hM _ (Ind.gal hj γ) i this

theorem box_of_wt {lo hi : ℤ} {k : Fld} {P : Ideal Zb} {r : Rep N (Ol p)} {j : Qb →+* Ql p}
    (a : LocalLiftingRing.At p k P) (hj : Ind j P)
    (h : PerfectRingCohomology.IsCrystallineWithWeights (localGaloisComap j k P) (localPullbackRep j r) (Set.Icc lo hi)) : AutomorphyLifting.X.IsCrystallineWeightsIn N lo hi k P r := by
  have := a.1
  have hL := PadicHodge.local_admissibility_laws p
  have c : ∀ j', Ind j' P → Crys (localGaloisComap j' k P) (localPullbackRep j' r) := fun j' h' => (local_properties_change_embedding hL hj h' r).1 h.1
  have : ∀ j', ∃ M, Ind j' P → HasHT (localGaloisComap j' k P) (localPullbackRep j' r) 1 M := fun j' => by
    by_cases h' : Ind j' P
    · exact ((hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ (c j' h'))).2 1).imp fun _ a _ => a.2
    · exact ⟨0, fun a => (h' a).elim⟩
  choose M hM using this
  refine ⟨cris_mk a c, M, dR_of_forall_deR_hasHT a fun j' h' => ⟨hL.cris_dR _ _ _ (c j' h'), hM j' h'⟩, fun j' h' x hx => ?_⟩
  obtain ⟨γ, e⟩ := exists_gal hj.max hj h'
  have t := (hasHodgeTateWeights_pullback_conj_iff hj h' e r (M j')).2 (hM j' h') x
  exact h.2 γ x (by rw [← t]; exact Multiset.count_ne_zero.2 hx)
end FramedDeformation.CrystallineBox.WeightBoxEquivalence₂

end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PadicHodge

noncomputable section
namespace FramedDeformation.CrystallineBox.BoxOfQuotient₂
variable {p : ℕ} [Fact p.Prime] {N n s : ℕ} {k : Fld} {P : Ideal Zb} {j : Qb →+* Ql p}

theorem inducing_res (j : Qb →+* Ql p) : Topology.IsInducing (res j) :=
  (((PadicHodge.trans p).inj j).2.1.isClosedEmbedding ((PadicHodge.trans p).inj j).1).isInducing

theorem dense_pre (hj : Ind j P) {D : Set G} (hD : D ⊆ AutomorphyLiftingStatement.loc k P)
    (hc : (AutomorphyLiftingStatement.loc k P : Set G) ⊆ closure D) :
    (localGaloisComap j k P : Set (Γ p)) ⊆ closure (res j ⁻¹' D) := by
  intro g hg
  rw [(inducing_res j).closure_eq_preimage_closure_image,
    Set.image_preimage_eq_of_subset]
  · exact hc hg
  · intro x hx
    have := (hD hx).1
    rw [← (PadicHodge.trans p).range P j hj] at this
    exact this

def padicIntToIntegralClosure₂ : ℤ_[p] →+* Ol p :=
  RingHom.codRestrict (algebraMap ℤ_[p] (Ql p)) (Ol p) fun y => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    have : algebraMap ℤ_[p] (Ql p) y = algebraMap ℚ_[p] (Ql p) (y : ℚ_[p]) := rfl
    rw [this, PadicAlgCl.norm_extends]; exact y.2)

def co (n : ℕ) : (Fin n → Ol p) →+ (Fin n → Ql p) where
  toFun v a := (v a : Ql p)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem co_inj : Function.Injective (co (p := p) n) := fun _ _ h =>
  funext fun a => Subtype.ext (congrFun h a)

theorem norm_co (v : Fin n → Ol p) (a : Fin n) : ‖co n v a‖ ≤ 1 := AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (v a).2

theorem int_pull (H : Subgroup (Γ p)) (σ : Rep n (Ol p)) : IsIntegralRepOn H (localPullbackRep j σ) :=
  fun g _ a b => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 ((σ (res j g)).val a b).2

theorem co_smul (y : ℤ_[p]) (v : Fin n → Ol p) : co n (padicIntToIntegralClosure₂ y • v) = y • co n v := by
  funext a
  change algebraMap ℤ_[p] (Ql p) y * (v a : Ql p) = _
  rw [Pi.smul_apply, Algebra.smul_def]; rfl

theorem co_mulVec (A : Matrix (Fin n) (Fin N) (Ol p)) (v : Fin N → Ol p) :
    co n (A *ᵥ v) = (A.map (algebraMap (Ol p) (Ql p))) *ᵥ co N v := by
  funext a
  exact RingHom.map_mulVec (algebraMap (Ol p) (Ql p)) A v a

def cm (j : Qb →+* Ql p) (x : Fin s → Fin N → Ol p) (c : Γ p →₀ (Fin s → ℤ_[p])) :
    G →₀ (Fin N → Ol p) :=
  Finsupp.mapDomain (res j) (c.mapRange (fun y => ∑ i, padicIntToIntegralClosure₂ (y i) • x i) (by simp))

theorem cm_support (x : Fin s → Fin N → Ol p) (c : Γ p →₀ (Fin s → ℤ_[p])) {D : Set G}
    (h : ∀ g ∈ c.support, g ∈ res j ⁻¹' D) : ∀ g ∈ (cm j x c).support, g ∈ D := by
  intro g hg
  obtain ⟨g', h1, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
  exact h g' (Finsupp.support_mapRange h1)

theorem cm_sum (x : Fin s → Fin N → Ol p) (c : Γ p →₀ (Fin s → ℤ_[p])) (τ : Rep n (Ol p))
    (V : Matrix (Fin n) (Fin N) (Ol p)) :
    co n ((cm j x c).sum fun g v => (τ g).val *ᵥ (V *ᵥ v)) =
      c.sum fun g y => (localPullbackRep j τ g).val *ᵥ ∑ i, y i • co n (V *ᵥ x i) := by
  rw [cm, Finsupp.sum_mapDomain_index (by simp) (by simp [Matrix.mulVec_add]),
    Finsupp.sum_mapRange_index (by simp), Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [co_mulVec]
  refine congrArg _ ?_
  rw [Matrix.mulVec_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, co_smul]

theorem pow_le_norm {d : Ql p} (hd : d ≠ 0) : ∃ e : ℕ, ‖(p : Ql p)‖ ^ e ≤ ‖d‖ := by
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hd) (LocalLiftingRing.B.norm_p (p := p))
  exact ⟨e, he.le⟩

theorem norm_cancel {d S : Ql p} {m e : ℕ} (hd : d ≠ 0) (he : ‖(p : Ql p)‖ ^ e ≤ ‖d‖)
    (h : ‖d * S‖ ≤ ‖(p : Ql p)‖ ^ (m + e)) : ‖S‖ ≤ ‖(p : Ql p)‖ ^ m := by
  rw [norm_mul, pow_add] at h
  have h2 : ‖(p : Ql p)‖ ^ m * ‖(p : Ql p)‖ ^ e ≤ ‖(p : Ql p)‖ ^ m * ‖d‖ :=
    mul_le_mul_of_nonneg_left he (by positivity)
  have h3 : ‖d‖ * ‖S‖ ≤ ‖d‖ * ‖(p : Ql p)‖ ^ m := by linarith [mul_comm ‖d‖ (‖(p : Ql p)‖ ^ m)]
  exact le_of_mul_le_mul_left h3 (norm_pos_iff.2 hd)

theorem box_of_quot (hT : ∀ (p : ℕ) [Fact p.Prime], TorsionCrystallineLiu p) {lo hi : ℤ} {r : Rep N (Ol p)}
    (hle : lo ≤ hi) (a : LocalLiftingRing.At p k P) (hr : IsRep (AutomorphyLiftingStatement.loc k P) r) (hj : Ind j P)
    (h : ∀ (m s : ℕ) (x : Fin s → Fin N → Qp p), (∀ i a, ‖x i a‖ ≤ 1) →
      ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, LRep p (n j)) (u : ∀ j, Fin s → Fin (n j) → Qp p)
        (D : Set (Γ p)), D ⊆ localGaloisComap j k P ∧ (localGaloisComap j k P : Set (Γ p)) ⊆ closure D ∧
        (∀ i, PerfectRingCohomology.IsCrystallineWithWeights (localGaloisComap j k P) (σ i) (Set.Icc lo hi) ∧ IsIntegralRepOn (localGaloisComap j k P) (σ i) ∧ ∀ i' a, ‖u i i' a‖ ≤ 1) ∧
        ∀ c : Γ p →₀ (Fin s → ℤ_[p]), (∀ g ∈ c.support, g ∈ D) →
          (∀ i, (c.sum fun g y => (σ i g).val *ᵥ ∑ l, y l • u i l) = 0) →
          ∀ a, ‖(c.sum fun g y => (localPullbackRep j r g).val *ᵥ ∑ l, y l • x l) a‖ ≤ ‖(p : Qp p)‖ ^ m) :
    AutomorphyLifting.X.IsCrystallineWeightsIn N lo hi k P r :=
  WeightBoxEquivalence₂.box_of_wt a hj (hT p N lo hi _ _ hle (((PadicHodge.trans p).rep N P j k r hj a.1).1 hr)
    (int_pull _ r) h)
end FramedDeformation.CrystallineBox.BoxOfQuotient₂
end
end
