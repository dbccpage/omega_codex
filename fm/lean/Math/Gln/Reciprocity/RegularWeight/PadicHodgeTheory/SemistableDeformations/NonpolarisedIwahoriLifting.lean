import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.AdmissibleSublattice
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.GeometricData
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.DeformedFamily
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Freeness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Points
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.SemistableImpliesDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.PeriodRingTensorProducts
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Minors.OrthogonalIdempotentBasis
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup)
open NormFunctor
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility
def torBoxS (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) : TorsionLocalCondition l (Fin m) := fun k P E' K ρ =>
  ∃ (κ : Type) (_ : Fintype κ) (n : κ → ℕ) (σ : ∀ j, Rep (n j) (Ol l)) (D : Set G), D ⊆ AutomorphyLiftingStatement.loc k P ∧
    (AutomorphyLiftingStatement.loc k P : Set G) ⊆ closure D ∧ (∀ j, IsSemistableWeightsInRange (n j) lo hi k P (σ j)) ∧
    ∀ c : G →₀ ℤ_[l], (∀ g ∈ c.support, g ∈ D) → (∀ j, (c.sum fun g a => a • (gen (σ j) g).val) = 0) →
      ∀ ρ' : G → Matrix (Fin m) (Fin m) (OE E'), (∀ g ∈ D, (ρ' g).map (mkT E' K) = ρ g) →
        FramedDeformation.CrystallineBox.Small K (c.sum fun g a => a • (ρ' g).map ((↑) : OE E' → Ql l))
namespace T
def IwahoriSemistableGaloisRep : Prop := ∀ m A : ℕ, ∃ lo hi : ℤ, lo ≤ hi ∧ ∀ (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld) (R' : Rep m (Ol l))
  (π' : Cusp L (Fin m)), 1 < m → (∀ z : Qb, z ^ l = 1 → z ∈ L) → (∀ τ i, |wt τ i| ≤ A) → AdmissibleFieldData l m L E₀ S → IsHyperspecialOutsideLevel l J S →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → 2 * m ≤ PerfectRingCohomology.deg l L P) →
  (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w m) → π'.Wt wt → IsUnitaryConjSelfDual π' → IsAttachedHalfExponent π' ι (hf m) R' →
  Submodule.span (Ql l) ((fun g => (gen R' g).val) '' CyclotomicTowerGroup l L) = ⊤ →
  IsPrincipalCongruenceLevel l J → (∀ w, ∃ y : (π'.loc w).Y, y ≠ 0 ∧ ∀ z ∈ J w, (π'.loc w).π z y = y) →
  (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P R' (UnitaryTraceFormula.NormalizedHeckePolynomial m w (AutomorphicTensorProduct.sat (π'.loc w)))) → DegreeShiftingLocalGlobal₂ ι wt J S E₀ (torBoxS l m lo hi) R'
def LiftOf1 : Prop := DeRhamReciprocity.SharedTransferHypotheses → SemistableLocalLaws → AutomorphyLifting.T.PotentiallyIwahoriLevel → AutomorphyLifting.T.BfF → NormFunctor.C.POneC → IwahoriSemistableGaloisRep → IntegralDuality.CongruenceTorsionFree → SemistableCompatibility.CrystallineLimits.AlgBox → AutS → SemistableLinksAtP →
  UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms → DeRhamReciprocity.AutomorphyLiftingStatement₂ locSt False False
end T
end SemistableCompatibility
end
end
section

open scoped TensorProduct Matrix Classical

namespace SemistableCompatibility
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open AutomorphicRepresentationsGL (Cusp)
namespace T
def SemistableLinksAtPRefined : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L : Fld) (a : G → Ql l) (ι : Ql l ≃+* ℂ)
  (r r' : G → FramedDeformation.BlockMatrix₃ m (Ql l)) (R R' S S' : Rep m (Ol l)) (lo hi : ℤ), Fd L → 0 < m → lo ≤ hi →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P) →
  FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r → FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r' → FramedDeformation.Ext L r R → FramedDeformation.Ext L r' R' →
  (∀ g ∈ Gal L, (r g).toBlocks₂₂ = (gen S g).val ∧ (r' g).toBlocks₂₂ = (gen S' g).val) →
  IsRep (Gal L) R → IsRep (Gal L) R' → IsRep (Gal L) S → IsRep (Gal L) S' →
  (∀ g ∈ Gal L, red R g = red R' g ∧ red S g = red S' g) →
  (pol → ∃ c : ℕ, ∀ g ∈ Gal L, a g * eps l g ^ c = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → RelAtS ι P R' R ∧ IsSemistableWeightsInRange m lo hi L P R' ∧
    (¬ pol → RelAtS ι P S' S ∧ IsSemistableWeightsInRange m lo hi L P S')) →
  ∃ tp : Fld → ℕ, FramedDeformation.LocalConditionAtPrime pol L a r r' (if pol then (semistableBox l m lo hi).up else (semistableBox l m lo hi).up2) tp ∧
    ∀ L', FieldTower₃ L L' → Fd L' →
      tp L' ≤ Module.finrank ℚ (kp L') * (if pol then m * (m - 1) / 2 else m * (m - 1)) ∧
      (Module.finrank ℚ (kp L') * (if pol then m * (m - 1) / 2 else m * (m - 1)) ≤ tp L' → FramedDeformation.RegAt L' R')
def LiftOf2 : Prop := DeRhamReciprocity.SharedTransferHypotheses → SemistableLocalLaws → AutomorphyLifting.T.PotentiallyIwahoriLevel → AutomorphyLifting.T.BfF → FramedDeformation.T.PZeroC → SemistableBoxLimit → AutS → SemistableLinksAtPRefined →
  DeRhamReciprocity.AutomorphyLiftingStatement₂ locSt True False
end T
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace SemistableCompatibility
noncomputable section
namespace T
def SemistableBoxAtEmbedding : Prop := ∀ (p n : ℕ) [Fact p.Prime] (k : Fld) (P : Ideal Zb) (j : Qb →+* Ql p) (σ : Rep n (Ol p))
  (lo hi : ℤ) (J : Matrix (Fin n) (Fin n) ℤ), LocalLiftingRing.At p k P → PadicHodge.Ind j P → IsRep (loc k P) σ →
  (IsSemistableWeightsInRange n lo hi k P σ ↔ PadicHodge.SSt (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j σ) ∧ PerfectRingCohomology.Wt (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j σ) (Set.Icc lo hi)) ∧
  (LeAt J k P σ ↔ LeL J (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j σ)) ∧ (HasMonodromyTypeAt J k P σ ↔ TyL J (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j σ))
def CongruentPointSmallOnKernel : Prop := ∀ (p n : ℕ) [Fact p.Prime] (E : LocalLiftingRing.Cf p) (H : Subgroup G) (ρb : Rep n (kl p)) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E)
  (ρ : Rep n R.R) (z y : R.R →ₐ[LocalLiftingRing.OE E] Ql p) (c : ℕ), FiniteDimensional ℚ_[p] E → LocalLiftingRing.Good p H →
  LocalLiftingRing.IsUniv E H ρb R ρ → (∀ g ∈ H, ∀ s t, ‖y ((ρ g).val s t) - z ((ρ g).val s t)‖ ≤ ‖(p : Ql p)‖ ^ (c + 1)) →
  ∀ a, z a = 0 → ‖y a‖ ≤ ‖(p : Ql p)‖ ^ (c + 1)
def PtFam : Prop := ∀ (p n : ℕ) [Fact p.Prime] (E : LocalLiftingRing.Cf p) (k : Fld) (P : Ideal Zb) (ρb : Rep n (kl p))
  (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (j : Qb →+* Ql p) (Y : Type) (𝒜 : Subalgebra (Ql p) (Y → ℂ_[p]))
  (r : Y → PadicHodge.LRep p n) (H : Subgroup (PadicHodge.Γ p)), FiniteDimensional ℚ_[p] E → PerfectRingCohomology.UniversalLiftingRingData k P E ρb R ρ →
  PadicHodge.Ind j P → LocalLiftingRing.Closed 𝒜 → PadicHodge.localGaloisComap j k P ≤ H →
  (∀ g ∈ H, ∀ s t, (fun x => ((((r x g).val s t : Ql p)) : ℂ_[p])) ∈ 𝒜) →
  (∀ x, PadicHodge.IsRepL H (r x) ∧ PadicHodge.IsIntegralRepOn H (r x)) →
  (∀ x x', ∀ g ∈ H, ∀ s t, ‖((r x g).val - (r x' g).val) s t‖ ≤ ‖(p : Ql p)‖) →
  (∀ x, ∃ σ : Rep n (Ol p), σ ∈ LocalLiftingRing.Lifts (loc k P) ρb ∧ ∀ g ∈ PadicHodge.localGaloisComap j k P, PadicHodge.localPullbackRep j σ g = r x g) →
  ∃ y : Y → (R.R →ₐ[LocalLiftingRing.OE E] Ql p), (∀ x, ∃ σ : Rep n (Ol p), (∀ g ∈ PadicHodge.localGaloisComap j k P, PadicHodge.localPullbackRep j σ g = r x g) ∧
    LocalLiftingRing.IsPt (loc k P) ρ (y x : R.R →+* Ql p) σ) ∧ ∀ a, (fun x => ((y x a : Ql p) : ℂ_[p])) ∈ 𝒜
def BoxSLaw : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ), lo ≤ hi →
  (semistableBox l m lo hi).Inv ∧ (semistableBox l m lo hi).Tr ∧ (semistableBox l m lo hi).Cut ∧
  ∀ k P (σ : Rep m (Ol l)) h, IsSemistableWeightsInRange m lo hi k P σ → PadicHodge.D.dR m l k P σ h → GenAt k P σ →
    m ^ 2 ≤ PerfectRingCohomology.dm m k P h ∧ (semistableBox l m lo hi).TanAt k P σ (PerfectRingCohomology.dm m k P h - m ^ 2)
end T
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility.CoefficientMapCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem nil_smul {R : Type} [CommRing R] (c : R) {N : Matrix (Fin n) (Fin n) R} (h : IsNilpotent N) :
    IsNilpotent (c • N) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [smul_pow, hk, smul_zero]⟩

theorem map_smul' {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c : R)
    (N : Matrix (Fin n) (Fin n) R) : (c • N).map f = f c • N.map f := by
  ext i j; simp

section
variable {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']

theorem rexp_map (hE : T.NilpotentExpLaws p) (f : BmaxPlusWithCoefficients p A →+* BmaxPlusWithCoefficients p A') {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (hN : IsNilpotent N) (g : Γ p) : (rexp N g).map f = nilpotentExp (f (logKummerCocycle A g) • N.map f) := by
  unfold rexp
  rw [hE.map _ _ f n _ (fun i => (hE.facB A i).1) (nil_smul _ hN), map_smul']

theorem rexp_map_baseChange (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) (x : A →ₐ[ℤ_[p]] A') {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (hN : IsNilpotent N) (g : Γ p) : (rexp N g).map (mx x).B = rexp (N.map (mx x).B) g := by
  rw [rexp_map hE _ hN, hC.map A A' x g]; rfl

theorem rexp_mul (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (hN : IsNilpotent N) (a b : Γ p) (fa : N.map (gB A a) = N) :
    rexp N (a * b) = rexp N a * (rexp N b).map (gB A a) := by
  rw [rexp_map hE _ hN, fa]
  unfold rexp
  rw [hC.mul A a b, add_smul]
  exact hE.add _ n _ _ (fun i => (hE.facB A i).1) (nil_smul _ hN) (nil_smul _ hN)
    (((Commute.refl N).smul_left _).smul_right _)

theorem rexp_comm (hE : T.NilpotentExpLaws p) {N Y : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (hN : IsNilpotent N)
    (h : N * Y = Y * N) (g : Γ p) : rexp N g * Y = Y * rexp N g :=
  hE.expIntertwine _ n n _ _ Y (nil_smul _ hN) (nil_smul _ hN) (by rw [Matrix.smul_mul, Matrix.mul_smul, h])

theorem map_iota (hA : Coef p A) (hA' : Coef p A') (x : A →ₐ[ℤ_[p]] A') (M : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) :
    (M.map (mx x).B).map (iota p A') = (M.map (iota p A)).map (xD x) :=
  Matrix.ext fun _ _ => nat.iota_x A A' x hA hA' _

theorem map_fix (x : A →ₐ[ℤ_[p]] A') {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} {g : Γ p}
    (h : N.map (gB A g) = N) : (N.map (mx x).B).map (gB A' g) = N.map (mx x).B :=
  Matrix.ext fun i j => by
    simp only [Matrix.map_apply]
    rw [← coeffMap_galois_comm]
    exact congrArg _ (congrFun (congrFun h i) j)
end
end
end SemistableCompatibility.CoefficientMapCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility.MonodromyFrobeniusRelation
noncomputable section
open SemistableCompatibility.CoefficientMapCompatibility
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A}

theorem isKummerExpEquivariant_baseChange (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) {δ : Dat lam o} {N H ρ} (h : IsKummerExpEquivariant δ N H ρ)
    (hN : IsNilpotent N) {A' : Type} [CommRing A'] [Algebra ℤ_[p] A']
    (x : A →ₐ[ℤ_[p]] A') {o' : OE E →ₐ[ℤ_[p]] A'} {δ' : Dat lam o'} (e : Over x δ δ') :
    IsKummerExpEquivariant δ' (N.map (mx x).B) H (psh x.toRingHom ρ) := fun g hg => by
  have := congrArg (·.map (mx x).B) (h g hg)
  simp only [Matrix.map_mul] at this
  rw [e.1, ← rexp_map_baseChange hE hC x hN]
  refine Eq.trans ?_ this
  congr 1
  · ext i j; exact (BreuilKisin.DeformedFamilies.baseChange_coefficient x _).symm
  · ext i j; exact (coeffMap_galois_comm x g _).symm

theorem hom_of_isKummerExpEquivariant (hA : Coef p A) {δ : Dat lam o} {N H ρ} (h : IsKummerExpEquivariant δ N H ρ)
    (hr : ∀ a ∈ H, ∀ b ∈ H, rexp N (a * b) = rexp N a * (rexp N b).map (gB A a)) : BreuilKisin.Hom H ρ :=
  fun a ha b hb => Units.ext (δ.galois_matrix_unique₂ (coord A hA) (max A hA) (a * b) (by
    rw [h _ (mul_mem ha hb), hr a ha b hb, ← Matrix.mul_assoc, ← h a ha, Matrix.mul_assoc,
      ← Matrix.map_mul, ← h b hb, Matrix.map_mul, BreuilKisin.DeformedFamilies.matrix_map_coefficient_map_galois, Units.val_mul, Matrix.map_mul,
      Matrix.mul_assoc]
    congr 2; ext i j; exact (σB_mul a b _).symm))

theorem rel_mul {N η A0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (c : η * N = N * η)
    (h : N * A0 = (p : BmaxPlusWithCoefficients p A) • (A0 * N.map (fB A))) :
    N * ((1 + η) * A0) = (p : BmaxPlusWithCoefficients p A) • ((1 + η) * A0 * N.map (fB A)) := by
  have e : N * (1 + η) = (1 + η) * N := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, c]
  rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, h, Matrix.mul_smul, ← Matrix.mul_assoc]

theorem rel_map {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A')
    {N A0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (h : N * A0 = (p : BmaxPlusWithCoefficients p A) • (A0 * N.map (fB A))) :
    N.map (mx x).B * A0.map (mx x).B =
      (p : BmaxPlusWithCoefficients p A') • (A0.map (mx x).B * (N.map (mx x).B).map (fB A')) := by
  have e := congrArg (·.map (mx x).B) h
  simp only [Matrix.map_mul, map_smul', map_natCast] at e
  rw [e]
  congr 2
  ext i j; exact coeffMap_frobenius_comm x _
end
end SemistableCompatibility.MonodromyFrobeniusRelation
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility.SemistableFamily
noncomputable section
open SemistableCompatibility.CoefficientMapCompatibility SemistableCompatibility.MonodromyFrobeniusRelation
variable {p : ℕ} [Fact p.Prime]

theorem one_psh {A : Type} [CommRing A] [Algebra ℤ_[p] A] {E : PadicCoeffField p} {n : ℕ}
    (o : OE E →ₐ[ℤ_[p]] A) (M : GL (Fin n) (OE E)) (i j : Fin n) (h : (p : OE E) ∣ (M.val - 1) i j) :
    (p : A) ∣ ((Matrix.GeneralLinearGroup.map o.toRingHom M).val - 1) i j := by
  have := map_dvd o h
  rw [map_natCast] at this
  convert this using 1
  change (M.val.map o.toRingHom - 1) i j = o ((M.val - 1) i j)
  rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem fixedMonodromyDeformationAdmissible_of_expLaws (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) (hG : T.TwistedDatumGaloisAction p) : T.FixedMonodromyDeformationAdmissible p := by
  classical
  intro E _ n H ρ x hH A _ _ o hA
  have hO : Coef p (OE E) := (nat.fin E inferInstance).1
  have L5 := l5 coord max drs fs nat (deRham_component_decomposition (p := p))
  obtain ⟨δ, ov, -⟩ := (L5 _ E n x.lam _ x.δ hO).map A o o hA rfl
  have nil : IsNilpotent (x.N.map (mx o).B) := x.gal.mon.nil.map (RingHom.mapMatrix (mx o).B)
  have act := isKummerExpEquivariant_baseChange hE hC x.act x.gal.mon.nil o ov
  have fixN : ∀ g ∈ H, (x.N.map (mx o).B).map (gB A g) = x.N.map (mx o).B :=
    fun g hg => map_fix o (x.fixN g hg)
  obtain ⟨s1, h1⟩ := BreuilKisin.DeformedFamilies.gal_out hA (BreuilKisin.rg p A hA) δ
  obtain ⟨s2, h2⟩ := BreuilKisin.DeformedFamilies.exists_eq_one_add_smul_mul_of_near hO x.δ
  obtain ⟨m, hm⟩ := BreuilKisin.DeformedFamilies.deform hA (BreuilKisin.rg p A hA) δ (Max.max s1 s2)
  refine ⟨δ.c + 1, m, fun η₁ η₂ eq a1 a2 => ?_⟩
  obtain ⟨δ', u, w, Q', e, hu, hw, O⟩ := hm η₁ η₂ a1 a2 (fun i j => by
    obtain ⟨U, u1, u2⟩ := exists_open_and (smoothM _ _ δ.sm) ⟨H, hH, eq.e1⟩
    refine ⟨U, u1, fun g hg => ?_⟩
    have : ((1 + η₁) * δ.A0.val).map (gB A g) = (1 + η₁) * δ.A0.val := by
      rw [Matrix.map_mul, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
        (u2 g hg).1, (u2 g hg).2]
    exact congrFun (congrFun this i) j)
  have ex : ∀ g, ∃ ρ' : GL (Fin n) A, g ∈ H → ρ'.val.map (aB A) * δ'.P.map (gB A g) =
      δ'.P * rexp (x.N.map (mx o).B) g ∧
        ∀ i j, (p : A) ∣ (ρ'.val - (psh o.toRingHom ρ g).val) i j := fun g => by
    by_cases hg : g ∈ H
    · obtain ⟨ρ', h'⟩ := h1 _ (le_max_left _ _) δ' u w Q' e O g _ _ (act g hg) (by
        rw [hu, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_add,
          Matrix.add_mul, eq.e1 g hg, Matrix.mul_one, Matrix.one_mul, rexp_comm hE nil eq.c1.symm]) (by
        rw [hw, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
          Matrix.mul_add, Matrix.add_mul, eq.e2 g hg, Matrix.mul_one, Matrix.one_mul])
      exact ⟨ρ', fun _ => h'⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose ρ' hρ' using ex
  have act' : IsKummerExpEquivariant δ' (x.N.map (mx o).B) H ρ' := fun g hg => (hρ' g hg).1
  have hom' : BreuilKisin.Hom H ρ' := hom_of_isKummerExpEquivariant hA act' fun a ha b _ => rexp_mul hE hC nil a b (fixN a ha)
  have A0' : δ'.A0.val = (1 + η₁) * δ.A0.val := by rw [O.A0, Units.val_mul, hu]
  have γ' : δ'.γ.val = (1 + η₂) * δ.γ.val := by rw [O.γ, Units.val_mul, hw]
  have mon : IsMon δ' (x.N.map (mx o).B) :=
    ⟨nil, fun i j => ⟨H, hH, fun g hg => congrFun (congrFun (fixN g hg) i) j⟩, by
      rw [A0', ov.2.1]; exact rel_mul eq.c1 (rel_map o x.gal.mon.rel)⟩
  have tw0 : ∀ g ∈ x.N₀, (rexp (x.N.map (mx o).B) g).map (iota p A) * δ.γ.val.map (gD A g) =
      δ.γ.val := fun g hg => by
    have e := congrArg (·.map (xD o)) (x.gal.fixγ g hg)
    simp only [Matrix.map_mul] at e
    rw [ov.2.2, ← rexp_map_baseChange hE hC o x.gal.mon.nil, map_iota hO hA o]
    refine Eq.trans ?_ e
    congr 1
    ext i j; exact (xD_gD_comm o g _).symm
  have fγ : TwFix (x.N.map (mx o).B) x.N₀ δ'.γ.val := fun g hg => by
    have e2 := eq.e2 g (x.le hg)
    have c2 : (rexp (x.N.map (mx o).B) g).map (iota p A) * (1 + η₂.map (gD A g)) =
        (1 + η₂) * (rexp (x.N.map (mx o).B) g).map (iota p A) := by
      rw [Matrix.mul_add, Matrix.mul_one, e2, Matrix.add_mul, Matrix.one_mul]
    rw [γ', Matrix.map_mul, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
      ← Matrix.mul_assoc, c2, Matrix.mul_assoc, tw0 g hg]
  obtain ⟨H₁, ρ₁, g1⟩ := (hG A E n x.lam o δ' _ hA mon).1 ⟨x.N₀, x.gal.op, fγ⟩
  have inv' : ∀ g ∈ x.N₀, (ρ' g).val.map (aB A) * δ'.P.map (gB A g) =
      δ'.P * rexp (x.N.map (mx o).B) g := fun g hg => act' g (x.le hg)
  have gal : GalN δ' (x.N.map (mx o).B) x.N₀ ρ' :=
    { mon := mon, op := x.gal.op
      hom := fun a ha b hb => hom' a (x.le ha) b (x.le hb)
      one := fun g hg i j => by
        have := dvd_add ((hρ' g (x.le hg)).2 i j) (one_psh o (ρ g) i j (x.gal.one g hg i j))
        rwa [← Matrix.add_apply, sub_add_sub_cancel] at this
      cont := fun k => by
        obtain ⟨U, u0, hU⟩ := g1.cont k
        refine ⟨U ⊓ H₁, u0.inter g1.op, fun g hg hg' i j => ?_⟩
        rw [δ'.galois_matrix_unique₂ (coord A hA) (max A hA) g ((inv' g hg').trans (g1.inv g hg.2).symm)]
        exact hU g hg.1 hg.2 i j
      inv := inv', fixN := fun g hg => fixN g (x.le hg), fixγ := fγ, fixE := x.gal.fixE }
  refine ⟨δ', ρ', ⟨by rw [A0', ov.2.1], by rw [γ', ov.2.2]⟩, act', hom', gal,
    fun g hg i j => by simpa using (hρ' g hg).2 i j, fun y hy y1 y2 => ?_⟩
  obtain ⟨δy, oy, -⟩ := (L5 _ E n x.lam _ δ' hA).map _ y _ hO hy
  have kB : ∀ X : Matrix (Fin n) (Fin n) _, (X.map (mx o).B).map (mx y).B = X := fun X =>
    Matrix.ext fun i j => by simp only [Matrix.map_apply, mx_B_mx_B_eq_comp, hy, coeffMap_id_apply]
  have kD : ∀ X : Matrix (Fin n) (Fin n) _, (X.map (xD o)).map (xD y) = X := fun X =>
    Matrix.ext fun i j => by simp only [Matrix.map_apply, xD_xD_eq_comp, hy, xD_id_apply]
  rw [← oy.1]
  refine h2 δy (Units.ext ?_) (Units.ext ?_) fun i j => ?_
  · rw [oy.2.1, A0', ov.2.1, Matrix.map_mul, kB, Matrix.map_add _ (map_add _), y1,
      Matrix.map_one _ (map_zero _) (map_one _), add_zero, Matrix.one_mul]
  · rw [oy.2.2, γ', ov.2.2, Matrix.map_mul, kD, Matrix.map_add _ (map_add _), y2,
      Matrix.map_one _ (map_zero _) (map_one _), add_zero, Matrix.one_mul]
  · rw [oy.1, ← kB x.δ.P, ← ov.1, ← Matrix.map_sub _ (map_sub _)]
    exact map_mem_FB_of_mem_FB _ (FB_le_FB_of_le (le_max_right _ _) (O.P i j))
end
end SemistableCompatibility.SemistableFamily
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin Polynomial

namespace SemistableCompatibility.MonodromyTypeRepresentation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem isRep_of_galoisMonodromyDatum {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ}
    {o : OE E →ₐ[ℤ_[p]] OE E'} {δ : Dat lam o} {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E'))}
    {H N₀ : Subgroup (Γ p)} {ρ} (ho : IsOpen (H : Set (Γ p))) (h : BreuilKisin.Hom H ρ) (hN : GalN δ N N₀ ρ) :
    IsRepL H (toL ρ) :=
  PadicHodge.G.isRepL_of ho h fun k => by
    obtain ⟨U, a, b⟩ := hN.cont k
    exact ⟨U ⊓ N₀, a.inter hN.op, fun g hg _ => b g hg.1 hg.2⟩

theorem rep_res {H N₀ : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) (op : IsOpen (N₀ : Set (Γ p)))
    (le : N₀ ≤ H) : IsRepL N₀ ρ :=
  ⟨op, fun a ha b hb => h.2.1 a (le ha) b (le hb), h.2.2.mono le⟩

theorem wd_res {H N₀ : Subgroup (Γ p)} {ρ : LRep p n} {r N} (h : IsWeilDeligneRepOf H ρ r N) (h0 : IsRepL N₀ ρ)
    (le : N₀ ≤ H) : IsWeilDeligneRepOf N₀ ρ r N := by
  obtain ⟨-, H', W, a, b, c, d, f⟩ := h
  exact ⟨h0, H' ⊓ N₀, W, a.inter h0.1, inf_le_right, fun g hg => c g hg.1, d, fun g hg => f g (le hg)⟩

theorem monodromyType_of_subgroup (hW : T.WeilDeligneLaws p) {H N₀ : Subgroup (Γ p)} {ρ : LRep p n} (J : Matrix (Fin n) (Fin n) ℤ)
    (h : IsRepL H ρ) (op : IsOpen (N₀ : Set (Γ p))) (le : N₀ ≤ H) (s : SSt N₀ ρ) (t : TyL J N₀ ρ) :
    TyL J H ρ := by
  obtain ⟨r, hr⟩ := t
  obtain ⟨r₁, J₁, h1⟩ := hW.ex n H N₀ ρ h le s
  have h0 := rep_res h op le
  obtain ⟨Y, hY, -⟩ := hW.uq n N₀ ρ _ _ _ _ (wd_res h1 h0 le) hr
  have := hW.conj n H ρ _ _ Y⁻¹ h1
  rw [inv_inv] at this
  have e : Y.val * J₁.map (Int.castRingHom (Qp p)) * Y⁻¹.val = J.map (Int.castRingHom (Qp p)) := by
    rw [← hY, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  rw [e] at this
  exact ⟨_, this⟩

theorem monodromyType_map_baseChange {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
    (x : A →ₐ[ℤ_[p]] A') {J : Matrix (Fin n) (Fin n) ℤ} {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (h : TyN J N) : TyN J (N.map (mx x).B) := by
  obtain ⟨u, hu⟩ := h
  have e : (J.map (Int.castRingHom (BmaxPlusWithCoefficients p A))).map (mx x).B = J.map (Int.castRingHom (BmaxPlusWithCoefficients p A')) := by
    ext i j; simp
  refine ⟨Matrix.GeneralLinearGroup.map (mx x).B u, ?_⟩
  have := congrArg (·.map (mx x).B) hu
  simp only [Matrix.map_mul, e] at this
  exact this
end
end SemistableCompatibility.MonodromyTypeRepresentation
end
section

open scoped TensorProduct Matrix Nat
open PadicHodge PadicHodge.Z BreuilKisin Polynomial

namespace SemistableCompatibility.SemistableActionPoint
noncomputable section
open SemistableCompatibility.CoefficientMapCompatibility SemistableCompatibility.MonodromyTypeRepresentation
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem semistable_of_actN (hE : T.NilpotentExpLaws p) (hI : T.PeriodInvariants₂ p) (hS : T.SStMax p) {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
    {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] OE E'} (fin : FiniteDimensional ℚ_[p] E') {δ : Dat lam o}
    {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E'))} {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) (OE E')}
    (hr : IsRepL H (toL ρ)) (nil : IsNilpotent N) (fix : ∀ g ∈ H, N.map (gB _ g) = N)
    (act : IsKummerExpEquivariant δ N H ρ) : SSt H (toL ρ) := by
  have fac : ∀ i : ℕ, IsUnit ((i ! : ℕ) : SemistablePeriodRing₂ p (OE E')) := fun i => by
    simpa using (hE.facB (OE E') i).1.map (C : BmaxPlusWithCoefficients p (OE E') →+* SemistablePeriodRing₂ p (OE E'))
  have nM : IsNilpotent ((X : SemistablePeriodRing₂ p (OE E')) • N.map C) := nil_smul _ (nil.map (RingHom.mapMatrix C))
  have inv := hI.ofN (OE E') H n n ρ δ.P N nil fix act
  have e1 : nilpotentExp (-((X : SemistablePeriodRing₂ p (OE E')) • N.map C)) * nilpotentExp ((X : SemistablePeriodRing₂ p (OE E')) • N.map C) = 1 := by
    rw [← hE.add _ n _ _ fac nM.neg nM (Commute.refl _).neg_left, neg_add_cancel, hE.zero]
  refine (hS n E' H ρ fin hr).2 ⟨E', le_rfl, δ.P.map C * nilpotentExp (-((X : SemistablePeriodRing₂ p (OE E')) • N.map C)),
    nilpotentExp ((X : SemistablePeriodRing₂ p (OE E')) • N.map C) * δ.Q.map C, δ.c, 0, fin, ?_, fun g hg => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (nilpotentExp _), e1, Matrix.one_mul, ← Matrix.map_mul, δ.PQ,
      map_smul', Matrix.map_one _ (map_zero _) (map_one _), map_pow]
  · rw [pow_zero, one_smul]
    exact inv g hg

theorem fixedMonodromyFamilyPoints_of_expLaws (hE : T.NilpotentExpLaws p) (hI : T.PeriodInvariants₂ p) (hS : T.SStMax p) (hW : T.WeilDeligneLaws p) (hR : T.MonodromyDatumPoints p) :
    T.FixedMonodromyFamilyPoints p := by
  intro E E' _ le n H ρ x δ' ρ' ho fin act hom gal
  have ry := isRep_of_galoisMonodromyDatum ho hom gal
  have rx := isRep_of_galoisMonodromyDatum ho x.hom x.gal
  obtain ⟨sy, dy, wy, ty⟩ := hR n E E' le x.lam δ' _ x.N₀ ρ' fin gal
  obtain ⟨-, dx, wx, tx⟩ := hR n E E le_rfl x.lam x.δ x.N x.N₀ ρ ‹_› x.gal
  obtain ⟨dy', hy⟩ := BreuilKisin.DeRhamFieldPoint.up ry x.le dy
  obtain ⟨-, hx⟩ := BreuilKisin.DeRhamFieldPoint.up rx x.le dx
  have op0 := x.gal.op
  refine ⟨ry, semistable_of_actN hE hI hS fin ry gal.mon.nil (fun g hg => map_fix (inc le) (x.fixN g hg)) act, dy',
    fun γ M h => ?_, fun J hJ => ?_⟩
  · let σ : Sg E := (γ⁻¹ : Γ p).toAlgHom.comp E.val
    have hσ : ∀ a : E, γ (σ a) = a := fun a => γ.apply_symm_apply _
    have e := Multiset.ext.2 fun i => ((hx γ M).1 h i).trans (wx γ σ hσ i).symm
    exact (hy γ M).2 (e ▸ wy γ σ hσ)
  · obtain ⟨r, hr⟩ := hJ
    have t0 : TyL J x.N₀ (toL ρ) := ⟨r, wd_res hr (rep_res rx op0 x.le) x.le⟩
    exact monodromyType_of_subgroup hW J ry op0 x.le sy ((ty J).1 (monodromyType_map_baseChange (inc le) ((tx J).2 t0)))
end
end SemistableCompatibility.SemistableActionPoint
end
section

namespace SemistableCompatibility
variable {p : ℕ} [Fact p.Prime]

theorem fixedMonodromyDeformationAdmissible_of_laws (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) (hG : T.TwistedDatumGaloisAction p) : T.FixedMonodromyDeformationAdmissible p :=
  SemistableFamily.fixedMonodromyDeformationAdmissible_of_expLaws hE hC hG

theorem fixedMonodromyFamilyPoints_of_laws (hE : T.NilpotentExpLaws p) (hI : T.PeriodInvariants₂ p) (hS : T.SStMax p) (hW : T.WeilDeligneLaws p) (hR : T.MonodromyDatumPoints p) :
    T.FixedMonodromyFamilyPoints p :=
  SemistableActionPoint.fixedMonodromyFamilyPoints_of_expLaws hE hI hS hW hR
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin Polynomial

namespace SemistableCompatibility.FixedPeriodUnit
noncomputable section
variable {n : ℕ}

theorem cc_ev {R : Type} [CommRing R] (φ : R →+* R) {q : R[X]} (hq : constantCoeff q = 0) (f : R[X]) :
    constantCoeff (eval₂RingHom (C.comp φ) q f) = φ (constantCoeff f) := by
  have : (constantCoeff.comp (eval₂RingHom (C.comp φ) q) : R[X] →+* R) = φ.comp constantCoeff :=
    Polynomial.ringHom_ext (fun a => by simp) (by simp [hq])
  exact RingHom.congr_fun this f

theorem map_C_map_constantCoeff {R : Type} [CommRing R] {m k : ℕ} (M : Matrix (Fin m) (Fin k) R) :
    (M.map (C : R →+* R[X])).map constantCoeff = M := by
  ext i j; simp

theorem der_mulC {R : Type} [CommRing R] {m k l : ℕ} (P : Matrix (Fin m) (Fin k) R[X])
    (M : Matrix (Fin k) (Fin l) R) :
    (P * M.map C).map (fun f => derivative f) = P.map (fun f => derivative f) * M.map C := by
  ext i j; simp [Matrix.mul_apply, derivative_mul]

theorem C_mem_nonZeroDivisors_polynomial {R : Type} [CommRing R] {t : R} (h : t ∈ nonZeroDivisors R) :
    (C t : R[X]) ∈ nonZeroDivisors R[X] := by
  refine mem_nonZeroDivisors_iff_right.2 fun x hx => Polynomial.ext fun k => ?_
  have := congrArg (coeff · k) hx
  simp only [coeff_mul_C, coeff_zero] at this
  simpa using mem_nonZeroDivisors_iff_right.1 h _ this

theorem map_nil {R R' : Type} [CommRing R] [CommRing R'] {f : R →+* R'}
    (hf : ∀ b, f b = 0 → IsNilpotent b) (q : R[X]) (hq : q.map f = 0) : IsNilpotent q :=
  Polynomial.isNilpotent_iff.2 fun i => hf _ (by rw [← coeff_map, hq, coeff_zero])

theorem map_sec {R R' : Type} [CommRing R] [CommRing R'] {f : R →+* R'} {s : R' →+* R}
    (hfs : ∀ b, f (s b) = b) (q : R'[X]) : (q.map s).map f = q := by
  rw [Polynomial.map_map]
  have : f.comp s = RingHom.id R' := RingHom.ext hfs
  rw [this, Polynomial.map_id]

theorem map_smul_one_matrix {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (t : R) :
    ((t • (1 : Matrix (Fin n) (Fin n) R)).map f) = f t • (1 : Matrix (Fin n) (Fin n) R') := by
  ext i j; by_cases e : i = j <;> simp [e]

theorem minor_smul {R : Type} [CommRing R] {s : R} (hs : s ∈ nonZeroDivisors R) {k : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (r c : Fin k → Fin n) (h : ((s • M).submatrix r c).det = 0) :
    (M.submatrix r c).det = 0 := by
  have e : (s • M).submatrix r c = s • M.submatrix r c := by ext; simp
  rw [e, Matrix.det_smul] at h
  exact (mul_cancel_left_mem_nonZeroDivisors (pow_mem hs _)).1 (h.trans (mul_zero _).symm)

theorem neg_mem_nonZeroDivisors {R : Type} [CommRing R] {s : R} (hs : s ∈ nonZeroDivisors R) : -s ∈ nonZeroDivisors R :=
  mem_nonZeroDivisors_iff_right.2 fun x hx =>
    mem_nonZeroDivisors_iff_right.1 hs x (by rw [mul_neg] at hx; exact neg_eq_zero.1 hx)

theorem theta_pow {R : Type} [CommRing R] {s : R} (hs : s ∈ nonZeroDivisors R)
    {P Q N : Matrix (Fin n) (Fin n) R} (hPQ : P * Q = s • 1) (i : ℕ) :
    Q * (-(P * N) * Q) ^ i * P = ((-s) ^ i * s) • N ^ i := by
  have hQP := mul_comm_of_smul hs hPQ
  have eΘ : (-(P * N) * Q) * P = (-s) • (P * N) := by
    rw [Matrix.mul_assoc, hQP, Matrix.mul_smul, Matrix.mul_one, neg_smul, smul_neg]
  have e : ∀ i : ℕ, (-(P * N) * Q) ^ i * P = (-s) ^ i • (P * N ^ i) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Matrix.mul_assoc, eΘ, Matrix.mul_smul, ← Matrix.mul_assoc, ih, Matrix.smul_mul,
        smul_smul, Matrix.mul_assoc, ← pow_succ, ← pow_succ']
  rw [Matrix.mul_assoc, e, Matrix.mul_smul, ← Matrix.mul_assoc, hQP, Matrix.smul_mul, Matrix.one_mul,
    smul_smul]

theorem rk_of {R : Type} [CommRing R] (J : Matrix (Fin n) (Fin n) ℤ) {s : R} (hs : s ∈ nonZeroDivisors R)
    {P Q N : Matrix (Fin n) (Fin n) R} (hPQ : P * Q = s • 1) (h : RkLe J (-(P * N) * Q)) : RkLe J N :=
  fun i r c => minor_smul (mul_mem (pow_mem (neg_mem_nonZeroDivisors hs) i) hs) _ r c (by
    rw [← theta_pow hs hPQ i]
    exact MinorsOfProduct.minors_mul_right _ _ (MinorsOfProduct.minors_mul_left _ _ (h i)) r c)

theorem rk_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (hf : Function.Injective f)
    (J : Matrix (Fin n) (Fin n) ℤ) (N : Matrix (Fin n) (Fin n) R) (h : RkLe J (N.map f)) : RkLe J N :=
  fun i r c => hf (by
    have e : (N.map f) ^ i = (N ^ i).map f := (map_pow f.mapMatrix N i).symm
    have := h i r c
    rw [e, Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
    rw [this, map_zero])

theorem rk_smul {R : Type} [CommRing R] (J : Matrix (Fin n) (Fin n) ℤ) (s : R)
    {M : Matrix (Fin n) (Fin n) R} (h : RkLe J M) : RkLe J (s • M) := fun i r c => by
  have e : (s ^ i • M ^ i).submatrix r c = s ^ i • (M ^ i).submatrix r c := by ext; simp
  rw [_root_.smul_pow, e, Matrix.det_smul, h i r c, mul_zero]

theorem int_unit {T : Type} [CommRing T] (hu : ∀ m : ℕ, m ≠ 0 → IsUnit (m : T)) (m : ℤ) (hm : m ≠ 0) :
    IsUnit (m : T) := by
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.cast_natCast]; exact hu _ (Int.natAbs_ne_zero.2 hm)
  · rw [h, Int.cast_neg, Int.cast_natCast]; exact (hu _ (Int.natAbs_ne_zero.2 hm)).neg

abbrev qAlg {T : Type} [CommRing T] (hu : ∀ m : ℕ, m ≠ 0 → IsUnit (m : T)) : Algebra ℚ T :=
  (IsLocalization.lift (M := nonZeroDivisors ℤ) (S := ℚ) (g := Int.castRingHom T)
    fun m => int_unit hu m.1 (nonZeroDivisors.ne_zero m.2)).toAlgebra

section fix
variable {p : ℕ} [Fact p.Prime]
def galoisFixedSubring₂ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (H : Subgroup (Γ p)) : Subring (BmaxPlusWithCoefficients p A) where
  carrier := {b | ∀ g ∈ H, gB A g b = b}
  mul_mem' {a b} ha hb g hg := by rw [map_mul, ha g hg, hb g hg]
  one_mem' g _ := map_one _
  add_mem' {a b} ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  zero_mem' g _ := map_zero _
  neg_mem' {a} ha g hg := by rw [map_neg, ha g hg]

theorem fix_unit (A : Type) [CommRing A] [Algebra ℤ_[p] A] (H : Subgroup (Γ p)) (m : ℕ) (hm : m ≠ 0) :
    IsUnit (m : galoisFixedSubring₂ A H) := by
  obtain ⟨v, hv⟩ := BreuilKisin.ART.natB (p := p) (A := A) m hm
  have hf : ∀ g ∈ H, gB A g ((v⁻¹ : (BmaxPlusWithCoefficients p A)ˣ) : BmaxPlusWithCoefficients p A) = ((v⁻¹ : (BmaxPlusWithCoefficients p A)ˣ) : BmaxPlusWithCoefficients p A) := fun g _ => by
    have e1 : gB A g (v : BmaxPlusWithCoefficients p A) = v := by rw [hv, map_natCast]
    calc gB A g ((v⁻¹ : (BmaxPlusWithCoefficients p A)ˣ) : BmaxPlusWithCoefficients p A)
        = gB A g ((v⁻¹ : (BmaxPlusWithCoefficients p A)ˣ) : BmaxPlusWithCoefficients p A) * ((v : BmaxPlusWithCoefficients p A) * ((v⁻¹ : (BmaxPlusWithCoefficients p A)ˣ) : BmaxPlusWithCoefficients p A)) := by
          rw [Units.mul_inv, mul_one]
      _ = gB A g ((v⁻¹ : (BmaxPlusWithCoefficients p A)ˣ) : BmaxPlusWithCoefficients p A) * gB A g (v : BmaxPlusWithCoefficients p A) * ((v⁻¹ : (BmaxPlusWithCoefficients p A)ˣ) : BmaxPlusWithCoefficients p A) := by
          rw [e1, mul_assoc]
      _ = ((v⁻¹ : (BmaxPlusWithCoefficients p A)ˣ) : BmaxPlusWithCoefficients p A) := by rw [← map_mul, Units.inv_mul, map_one, one_mul]
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hf⟩, Subtype.ext ?_⟩
  change ((m : BmaxPlusWithCoefficients p A)) * ((v⁻¹ : (BmaxPlusWithCoefficients p A)ˣ) : BmaxPlusWithCoefficients p A) = 1
  rw [← hv, Units.mul_inv]
end fix

end
end SemistableCompatibility.FixedPeriodUnit
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin Polynomial BreuilKisin.ART

namespace SemistableCompatibility.PeriodMatrixLift
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A']
  [Algebra ℤ_[p] A'] {n d d' : ℕ}

theorem galoisActionPolynomial_C (g : Γ p) (b : BmaxPlusWithCoefficients p A) : galoisActionPolynomial A g (C b) = C (gB A g b) := by simp [galoisActionPolynomial]

theorem xSp_gSp₂ (hC : T.LogCocycleLaws p) (x : A →ₐ[ℤ_[p]] A') (g : Γ p) (f : SemistablePeriodRing₂ p A) :
    xSp x (galoisActionPolynomial A g f) = galoisActionPolynomial A' g (xSp x f) := by
  have : (xSp x).comp (galoisActionPolynomial A g) = (galoisActionPolynomial A' g).comp (xSp x) := Polynomial.ringHom_ext
    (fun b => by simp [galoisActionPolynomial, xSp, coeffMap_galois_comm]) (by simp [galoisActionPolynomial, xSp, hC.map])
  exact RingHom.congr_fun this f

theorem baseChange_t_polynomialPeriods (x : A →ₐ[ℤ_[p]] A') : xSp x (tSp p A) = tSp p A' := by simp [xSp, coeffMap_period_t]

theorem invariantPeriodMatrix_map_baseChange (hC : T.LogCocycleLaws p) {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) A}
    {P : Matrix (Fin n) (Fin d) (SemistablePeriodRing₂ p A)} (h : HasInvariantPeriodColumns H ρ P) (x : A →ₐ[ℤ_[p]] A') :
    HasInvariantPeriodColumns H (psh x.toRingHom ρ) (P.map (xSp x)) := fun g hg => by
  conv_rhs => rw [← h g hg, Matrix.map_mul]
  congr 1
  · refine Matrix.ext fun i j => ?_
    exact (congrArg C (x_aB x _)).symm.trans (Polynomial.map_C _).symm
  · refine Matrix.ext fun i j => ?_
    exact (xSp_gSp₂ hC x g _).symm

theorem invariant_eq_period_mul_const (hI : T.PeriodInvariants₂ p) {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K) (ff : FF p A)
    (ht : tB p A ∈ nonZeroDivisors (BmaxPlusWithCoefficients p A)) {ρ : Γ p → GL (Fin n) A} {c : ℕ}
    {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A)} (hP : HasInvariantPeriodColumns K.fixingSubgroup ρ P)
    (h : P * Q = tSp p A ^ c • 1) {X : Matrix (Fin n) (Fin d) (SemistablePeriodRing₂ p A)} (hX : HasInvariantPeriodColumns K.fixingSubgroup ρ X) :
    ∃ r : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p A), (∀ i j, r i j ∈ K0 A K) ∧ X = P * r.map C := by
  have hts : tSp p A ^ c ∈ nonZeroDivisors (SemistablePeriodRing₂ p A) := pow_mem (FixedPeriodUnit.C_mem_nonZeroDivisors_polynomial ht) c
  have : ∀ i j, ∃ b ∈ K0 A K, (Q * X) i j = C (tB p A ^ c * b) := fun i j =>
    hI.inv A K c _ ff hK fun g hg => by
    have : (Q * X).map (galoisActionPolynomial A g) = (C (W.zB p A (chi g)) ^ c : SemistablePeriodRing₂ p A) • (Q * X) := matrix_left_cancel_of_mul_eq_smul_one hts h (by
      calc P * (Q * X).map (galoisActionPolynomial A g)
          = ((ρ g).val.map (coeffToPolynomialPeriods p A) * P.map (galoisActionPolynomial A g)) * (Q.map (galoisActionPolynomial A g) * X.map (galoisActionPolynomial A g)) := by
            rw [hP g hg, Matrix.map_mul]
        _ = (ρ g).val.map (coeffToPolynomialPeriods p A) * ((P * Q).map (galoisActionPolynomial A g) * X.map (galoisActionPolynomial A g)) := by
            rw [Matrix.map_mul]; simp only [Matrix.mul_assoc]
        _ = (C (W.zB p A (chi g)) ^ c * tSp p A ^ c) • X := by
            rw [h, FixedPeriodUnit.map_smul_one_matrix, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hX g hg, map_pow,
              galoisActionPolynomial_C, W.σ_t, map_mul, mul_pow]
        _ = P * ((C (W.zB p A (chi g)) ^ c : SemistablePeriodRing₂ p A) • (Q * X)) := by
            rw [Matrix.mul_smul, ← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul, smul_smul])
    exact congrFun (congrFun this i) j
  choose r h1 h2 using this
  refine ⟨.of r, h1, ?_⟩
  have e : Q * X = tSp p A ^ c • (Matrix.of r).map C := Matrix.ext fun i j => by
    rw [h2]; simp [map_mul, map_pow]
  have := congrArg (P * ·) e
  simp only [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul] at this
  exact Matrix.ext fun i j => (mul_cancel_left_mem_nonZeroDivisors hts).1 (congrFun (congrFun this i) j)

theorem exists_invariant_lift₂ (hC : T.LogCocycleLaws p) (hI : T.PeriodInvariants₂ p) {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K) (hA' : Coef p A')
    (ffA' : FF p A') {e' : Module.Basis (Fin d') ℤ_[p] A'} (F' : T.FiniteFlatCoefficientCoordinates p A' e')
    (x : A →ₐ[ℤ_[p]] A') (o : A' →ₐ[ℤ_[p]] A) (xo : x.comp o = AlgHom.id _ _)
    {ρ : Γ p → GL (Fin n) A} {h c : ℕ} {P₁ : Matrix (Fin n) (Fin d) (SemistablePeriodRing₂ p A)}
    {Q₁ : Matrix (Fin d) (Fin n) (SemistablePeriodRing₂ p A)} (a1 : HasInvariantPeriodColumns K.fixingSubgroup ρ P₁) (a2 : P₁ * Q₁ = tSp p A ^ h • 1)
    {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A')} (hP : HasInvariantPeriodColumns K.fixingSubgroup (psh x.toRingHom ρ) P)
    (hQ : P * Q = tSp p A' ^ c • 1) :
    ∃ Z : Matrix (Fin d) (Fin n) (BmaxPlusWithCoefficients p A), (∀ g ∈ K.fixingSubgroup, Z.map (gB A g) = Z) ∧
      (P₁ * Z.map C).map (xSp x) = P := by
  have ht := (PadicHodge.max A' hA').t_nzd
  have hts : tSp p A' ^ c ∈ nonZeroDivisors (SemistablePeriodRing₂ p A') := pow_mem (FixedPeriodUnit.C_mem_nonZeroDivisors_polynomial ht) c
  obtain ⟨r, r1, r2⟩ := invariant_eq_period_mul_const hI hK ffA' ht hP hQ (invariantPeriodMatrix_map_baseChange hC a1 x)
  obtain ⟨l, l1, l2, l3⟩ := exists_invariant_linear_map_tB_pow_eq_one K hK h
  have hl : ∀ s b, l (aB ℤ_[p] s * b) = aB ℤ_[p] s * l b := fun s b => by
    have : aB ℤ_[p] s = iB ℤ_[p] (algebraMap _ (Ainf p) s) := congrArg (rB p _) ((coord _ coef_padicInt₂).alg s)
    rw [this]; exact l1 _ (algebraMap_padicInt_mem_Wk K s) b
  let Λ := (periodRingTensor F').ex l
  have lin : ∀ s ∈ K0 A' K, ∀ t, Λ (s * t) = s * Λ t := fun s ⟨c, hc⟩ t =>
    (isUnit_p_bmaxPlusWithCoefficients.pow c).mul_left_cancel (by
      rw [← mul_assoc, ← (periodRingTensor F').ex_lin hl (by
        rintro s ⟨a, w, hw, e⟩
        exact ⟨a, iB _ w, e.trans (congrArg _ (mx_B_iB _ w).symm), l1 w hw⟩) hc t, mul_assoc, ← Nat.cast_pow,
        ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul])
  have Λ1 : Λ (tB p A' ^ h) = 1 := by
    have := (periodRingTensor F').ex_pure hl 1 (tB p _ ^ h)
    rw [l3, map_one, one_mul, one_mul, map_one, map_pow] at this
    rwa [← coeffMap_period_t (Algebra.ofId ℤ_[p] A')]
  have e1 : r.map C * (Q₁.map (xSp x) * P) = tSp p A' ^ h • 1 := matrix_left_cancel_of_mul_eq_smul_one hts hQ (by
    rw [← Matrix.mul_assoc, ← r2, ← Matrix.mul_assoc, ← Matrix.map_mul, a2, FixedPeriodUnit.map_smul_one_matrix, map_pow,
      baseChange_t_polynomialPeriods, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one])
  have e2 : r * (Q₁.map (xSp x) * P).map constantCoeff = tB p A' ^ h • 1 := by
    have := congrArg (·.map constantCoeff) e1
    simp only [Matrix.map_mul, FixedPeriodUnit.map_C_map_constantCoeff, FixedPeriodUnit.map_smul_one_matrix] at this
    rw [Matrix.map_mul, this, map_pow]; simp
  set Z0 := (Q₁.map (xSp x) * P).map constantCoeff
  have e3 : r * Z0.map Λ = 1 := Matrix.ext fun i j => by
    have := congrArg Λ (congrFun (congrFun e2 i) j)
    rw [Matrix.mul_apply, map_sum] at this
    simp only [lin _ (r1 _ _)] at this
    refine this.trans ?_
    by_cases e : i = j <;> simp [e, Λ1, Matrix.one_apply]
  refine ⟨(Z0.map Λ).map (mx o).B, fun g hg => ?_, ?_⟩
  · ext i j; exact (coeffMap_galois_comm o g _).symm.trans (congrArg _ ((periodRingTensor F').ex_fix (l2 g hg) _))
  · have : (((Z0.map Λ).map (mx o).B).map C).map (xSp x) = (Z0.map Λ).map C := by
      ext i j; simp [xSp, mx_B_mx_B_eq_comp, xo, coeffMap_id_apply]
    rw [Matrix.map_mul, r2, this, Matrix.mul_assoc, ← Matrix.map_mul, e3,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
end
end SemistableCompatibility.PeriodMatrixLift
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin Polynomial BreuilKisin.ART

namespace SemistableCompatibility.JordanExponentialDecomposition
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}
  {J : Matrix (Fin n) (Fin n) ℤ}

theorem isNilpotent_map_intCast {R : Type} [CommRing R] (hJ : IsNilpotent J) : IsNilpotent (J.map (Int.castRingHom R)) :=
  hJ.map (Int.castRingHom R).mapMatrix

variable (J) in
def expSmulIntMatrix (s : BdRPlusWithCoefficients p A) : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A) := nilpotentExp (s • J.map (Int.castRingHom (BdRPlusWithCoefficients p A)))

section
variable (hE : T.NilpotentExpLaws p) (hA : Coef p A) (hJ : IsNilpotent J)
include hE hA hJ

theorem expSmulIntMatrix_add (a b : BdRPlusWithCoefficients p A) : expSmulIntMatrix J (a + b) = expSmulIntMatrix J a * expSmulIntMatrix J b := by
  unfold expSmulIntMatrix; rw [add_smul]
  exact hE.add _ n _ _ (fun i => (hE.facB A i).2 hA) (CoefficientMapCompatibility.nil_smul _ (isNilpotent_map_intCast hJ))
    (CoefficientMapCompatibility.nil_smul _ (isNilpotent_map_intCast hJ)) (((Commute.refl _).smul_left _).smul_right _)

theorem expSmulIntMatrix_mul_neg (a : BdRPlusWithCoefficients p A) : expSmulIntMatrix J a * expSmulIntMatrix J (-a) = 1 := by
  rw [← expSmulIntMatrix_add hE hA hJ, add_neg_cancel]; unfold expSmulIntMatrix; rw [zero_smul]; exact hE.zero _ n

theorem expSmulIntMatrix_comm (a b : BdRPlusWithCoefficients p A) : expSmulIntMatrix J a * expSmulIntMatrix J b = expSmulIntMatrix J b * expSmulIntMatrix J a := by
  rw [← expSmulIntMatrix_add hE hA hJ, ← expSmulIntMatrix_add hE hA hJ, add_comm]

theorem expSmulIntMatrix_map {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (f : BdRPlusWithCoefficients p A →+* BdRPlusWithCoefficients p A') (s : BdRPlusWithCoefficients p A) :
    (expSmulIntMatrix J s).map f = expSmulIntMatrix J (f s) := by
  unfold expSmulIntMatrix
  rw [hE.map _ _ f n _ (fun i => (hE.facB A i).2 hA) (CoefficientMapCompatibility.nil_smul _ (isNilpotent_map_intCast hJ)), CoefficientMapCompatibility.map_smul']
  congr 2; ext i j; simp

theorem rexp_map_eq_expSmulIntMatrix (g : Γ p) :
    (rexp (J.map (Int.castRingHom (BmaxPlusWithCoefficients p A))) g).map (io hA) = expSmulIntMatrix J (io hA (logKummerCocycle A g)) := by
  unfold rexp expSmulIntMatrix
  rw [hE.map _ _ (io hA) n _ (fun i => (hE.facB A i).1) (CoefficientMapCompatibility.nil_smul _ (isNilpotent_map_intCast hJ)), CoefficientMapCompatibility.map_smul']
  congr 2; ext i j; simp

variable {ℓ : BdRPlusWithCoefficients p A} (hℓ : ∀ g, gD A g ℓ = ℓ + io hA (logKummerCocycle A g))
include hℓ

theorem mul_exp_neg_invariant {g : Γ p} {ρ : Matrix (Fin n) (Fin n) A} {P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (h : ρ.map (aB A) * P.map (gB A g) = P * rexp (J.map (Int.castRingHom (BmaxPlusWithCoefficients p A))) g) :
    ρ.map ((io hA).comp (aB A)) * (P.map (io hA) * expSmulIntMatrix J (-ℓ)).map (gD A g) = P.map (io hA) * expSmulIntMatrix J (-ℓ) := by
  have e1 := BreuilKisin.ART.map_io_mul_map_gD_eq hA h
  have e2 : (expSmulIntMatrix J (-ℓ)).map (gD A g) = expSmulIntMatrix J (-(io hA (logKummerCocycle A g))) * expSmulIntMatrix J (-ℓ) := by
    rw [expSmulIntMatrix_map hE hA hJ, map_neg, hℓ, add_comm, neg_add, expSmulIntMatrix_add hE hA hJ]
  rw [Matrix.map_mul, ← Matrix.mul_assoc, e1, e2, Matrix.map_mul, rexp_map_eq_expSmulIntMatrix hE hA hJ, Matrix.mul_assoc,
    ← Matrix.mul_assoc (expSmulIntMatrix J _), expSmulIntMatrix_mul_neg hE hA hJ, Matrix.one_mul]

theorem twistFixed_exp_neg_mul {U : Subgroup (Γ p)} {γ : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)} (h : ∀ g ∈ U, γ.map (gD A g) = γ) :
    TwFix (J.map (Int.castRingHom (BmaxPlusWithCoefficients p A))) U (expSmulIntMatrix J (-ℓ) * γ) := fun g hg => by
  rw [← coe_bmaxToDeRham_eq_iota hA, rexp_map_eq_expSmulIntMatrix hE hA hJ, Matrix.map_mul, h g hg, expSmulIntMatrix_map hE hA hJ, map_neg, hℓ, add_comm,
    neg_add, expSmulIntMatrix_add hE hA hJ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, expSmulIntMatrix_mul_neg hE hA hJ, Matrix.one_mul]

theorem eqv2 {g : Γ p} {W : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)} (h : W.map (gD A g) = W) :
    (rexp (J.map (Int.castRingHom (BmaxPlusWithCoefficients p A))) g).map (iota p A) * (expSmulIntMatrix J (-ℓ) * W * expSmulIntMatrix J ℓ).map (gD A g) =
      (expSmulIntMatrix J (-ℓ) * W * expSmulIntMatrix J ℓ) * (rexp (J.map (Int.castRingHom (BmaxPlusWithCoefficients p A))) g).map (iota p A) := by
  rw [← coe_bmaxToDeRham_eq_iota hA, rexp_map_eq_expSmulIntMatrix hE hA hJ, Matrix.map_mul, Matrix.map_mul, h, expSmulIntMatrix_map hE hA hJ, expSmulIntMatrix_map hE hA hJ,
    map_neg, hℓ, add_comm, neg_add, expSmulIntMatrix_add hE hA hJ, expSmulIntMatrix_add hE hA hJ, expSmulIntMatrix_comm hE hA hJ (io hA _) ℓ]
  simp only [← Matrix.mul_assoc, expSmulIntMatrix_mul_neg hE hA hJ, Matrix.one_mul]
end

section
variable {G R A A' T₀ T T' : Type} [Group G] [CommRing R] [CommRing A] [Algebra R A] [CommRing T₀]
  [CommRing A'] [Algebra R A'] [CommRing T] [CommRing T'] {d d' : ℕ}
  {e : Module.Basis (Fin d) R A} {e' : Module.Basis (Fin d') R A'} {z : R →+* T₀}
  {σ₀ : G → T₀ →+* T₀} {X : TensorByCoordinates e z σ₀ T} {X' : TensorByCoordinates e' z σ₀ T'} {x : A →+* A'} {f : T →+* T'}
  {o : A' →+* A} {s : T' →+* T}

theorem co_mul (X : TensorByCoordinates e z σ₀ T) (t : T) (b : T₀) (i : Fin d) :
    X.co.symm (t * X.j b) i = b * X.co.symm t i := by
  obtain ⟨c, rfl⟩ := X.co.surjective t
  rw [mul_comm, ← X.co_smul, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]; rfl

theorem exists_fixed_commuting_coordinates {H : Set G} (hf : TensorByCoordinates.IsTensorOneMorphism X X' x f) (hs : TensorByCoordinates.IsTensorOneMorphism X' X o s) (η : Matrix (Fin n) (Fin n) T)
    (h0 : η.map f = 0) (h1 : ∀ g ∈ H, η.map (X.σ g) = η)
    (hc : η * J.map (Int.castRingHom T) = J.map (Int.castRingHom T) * η) :
    ∃ w : Fin d → Matrix (Fin n) (Fin n) T',
      (∀ i, ∀ g ∈ H, (w i).map (X'.σ g) = w i) ∧
      (∀ i, w i * J.map (Int.castRingHom T') = J.map (Int.castRingHom T') * w i) ∧
      η = ∑ i, X.a (e i - o (x (e i))) • (w i).map s := by
  let w : Fin d → Matrix (Fin n) (Fin n) T' := fun i => .of fun k l => X'.j (X.co.symm (η k l) i)
  have ej : ∀ m : ℤ, (m : T) = X.j m := fun m => (map_intCast X.j m).symm
  refine ⟨w, fun i g hg => Matrix.ext fun k l => ?_, fun i => Matrix.ext fun k l => ?_,
    Matrix.ext fun k l => ?_⟩
  · simp only [w, Matrix.map_apply, Matrix.of_apply, X'.σj]
    rw [X.fix (congrFun (congrFun (h1 g hg) k) l)]
  · have := congrArg (fun M => X'.j (X.co.symm (M k l) i)) hc
    simp only [Matrix.mul_apply, Matrix.map_apply, eq_intCast] at this
    simp only [ej, map_sum, Finset.sum_apply, co_mul, mul_comm (X.j _)] at this
    simp only [map_mul, map_intCast] at this
    simp only [w, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, eq_intCast]
    exact (Finset.sum_congr rfl fun m _ => mul_comm _ _).trans this
  · rw [hf.ker hs (congrFun (congrFun h0 k) l)]
    simp [Matrix.sum_apply, w, hs.2]
end
end
end SemistableCompatibility.JordanExponentialDecomposition
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.ART Matrix.GeneralLinearGroup

namespace SemistableCompatibility.DeRhamMatrixLift
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {d d' n : ℕ}

theorem exists_fixed_deRham_lift {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K)
    (hE : ∀ g ∈ K.fixingSubgroup, ∀ (σ : Sg E) a, g (σ a) = σ a) (hA : Coef p A)
    {e : Module.Basis (Fin d) ℤ_[p] A} {e' : Module.Basis (Fin d') ℤ_[p] (OE E)} (F : T.FiniteFlatCoefficientCoordinates p A e)
    (F' : T.FiniteFlatCoefficientCoordinates p (OE E) e') (I : T.PeriodRingInvariants p A K) (y : A →ₐ[ℤ_[p]] OE E) (o : OE E →ₐ[ℤ_[p]] A)
    (yo : ∀ a, y (o a) = a) {c : ℕ} {P Q : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)}
    (hr : ∀ g ∈ K.fixingSubgroup, ∃ r : GL (Fin n) (BdRPlusWithCoefficients p A), r.val * P.map (gD A g) = P)
    (h : P * Q = io hA (tB p A) ^ c • 1) {lam : Sg E → Fin n → ℕ}
    (γ M : GL (Fin n) (BdRPlusWithCoefficients p (OE E))) (hγ : ∀ g ∈ K.fixingSubgroup, γ.val.map (gD _ g) = γ.val)
    (lat : P.map (xD y) * γ.val = M.val * Del lam (AlgHom.id _ _)) :
    ∃ X : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A), (∀ g ∈ K.fixingSubgroup, X.map (gD A g) = X) ∧
      X.map (xD y) = 1 ∧ ∃ Y, P * X = Y * (P.map (xD y)).map (xD o) := by
  have hO := integers_isCoefficientRing E
  obtain ⟨l, l1, l2, l3, l4⟩ := exists_invariant_linear_map_tD_pow_eq_one K c
  have hl : ∀ s b, l (((fD p).comp (algebraMap ℤ_[p] _)) s * b) =
      ((fD p).comp (algebraMap ℤ_[p] _)) s * l b := fun s => l1 _ (K.algebraMap_mem (s : ℚ_[p]))
  have lin : ∀ s, (∀ g ∈ K.fixingSubgroup, gD A g s = s) → ∀ t,
      (deRhamPlusTensor hA F).ex l (s * t) = s * (deRhamPlusTensor hA F).ex l t := fun s hs =>
    (deRhamPlusTensor hA F).ex_lin hl (by
      rintro s ⟨a, k, hk, e⟩
      exact ⟨a, fD p k, by rw [e, coe_algClosureToBdRPlus]; rfl, l1 k hk⟩) (I.D s hs)
  obtain ⟨v, hv⟩ := associated_io_tB_xiD hA
  have q2 : P * (v.val ^ c • Q) = xiD p A ^ c • (1 : Matrix (Fin n) (Fin n) _) := by
    rw [Matrix.mul_smul, h, smul_smul, ← mul_pow, mul_comm, hv]
  have := liftγ (ξ := xiD p A) (t' := io hO (tB p _)) (c := c) (f := xD y) (s := xD o) (associated_io_tB_xiD hA).symm.dvd
    (by rw [← jD_tD_eq_io_tB, ← jD_tD_eq_io_tB, xD_jD_eq_jD]) (by
      obtain ⟨v, hv⟩ := associated_io_tB_xiD hO
      exact (mul_mem_nonZeroDivisors.1 (hv ▸ (drs _ hO).nzd)).1)
    ((deRhamPlusTensor hA F).ex l) ((deRhamPlusTensor hO F').ex l) ((mrD hA hO F F' y).ex hl) (by
      have := (deRhamPlusTensor hO F').ex_pure hl 1 (tD p ^ c)
      rw [l3, map_one, one_mul, one_mul, map_one, map_pow] at this
      rwa [← jD_tD_eq_io_tB])
    ((mrD hA hO F F' y).sec (mrD hO hA F' F o) yo) _ _ h γ M (fun σ => xD o (eS E σ))
    ((deRham_component_decomposition.idem E).1.map (xD o)) lam (by rw [lat, Matrix.map_mul, Dat.map_xD_Del_eq_Del_comp]; rfl)
    (fun σ => lin _ fun g hg => by rw [← xD_gD_comm, deRham_component_decomposition.fix E g σ (hE g hg σ)])
    (fun i j => lin _ fun g hg => by rw [← xD_gD_comm]; exact congrArg _ (congrFun (congrFun (hγ g hg) i) j))
    (by
      rw [← jD_xB_eq_xiD]
      refine fil (X := deRhamPlusTensor hA F) (N := K.fixingSubgroup) (c' := c)
        (mem_nonZeroDivisors_iff_left.2 eq_zero_of_xB_mul_eq_zero) l l4 (fun m P Q h1 h2 => ?_) _ _ (q2.trans (by rw [← jD_xB_eq_xiD]; rfl))
        hr
      obtain ⟨γ, M, lam, -, g1, g2⟩ := core (bdRPlusProperties_holds p) m c _ P Q K.fixingSubgroup_isOpen h1 h2
      refine ⟨map (fD p) γ, M, lam, fun i j => l1 _ ?_, by rw [← g2, ← coe_algClosureToBdRPlus]; rfl⟩
      rw [← InfiniteGalois.fixedField_fixingSubgroup K]
      exact fun g => congrFun (congrFun (g1 g.1 g.2) i) j)
  exact ⟨_, fun g hg => Matrix.ext fun i j => (deRhamPlusTensor hA F).ex_fix (l2 g hg) _, this⟩
end
end SemistableCompatibility.DeRhamMatrixLift
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.ART Matrix.GeneralLinearGroup Polynomial

namespace SemistableCompatibility.MonodromyTypePoint
noncomputable section
open FixedPeriodUnit PeriodMatrixLift JordanExponentialDecomposition
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem monodromyType_and_isNilpotent_of_periodMatrix (hW : T.WeilDeligneOfPeriodMatrix p) (hL : T.WeilDeligneLaws p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {c : ℕ}
    {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) (OE E)} {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E))}
    {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))} {J : Matrix (Fin n) (Fin n) ℤ}
    (ty : TyL J H (toL ρ)) (inv : HasInvariantPeriodColumns H ρ P) (PQ : P * Q = tSp p (OE E) ^ c • 1)
    (der : (P.map fun f => derivative f) = -(P * N.map C)) : TyN J N ∧ IsNilpotent J := by
  obtain ⟨r', hr'⟩ := ty
  obtain ⟨r, N₀, w1, -, -, w4⟩ := hW E n c H ρ P Q N inferInstance hr'.1 inv PQ der
  obtain ⟨Y, hY, -⟩ := hL.uq n H (toL ρ) r' _ r N₀ hr' w1
  have jr := ((hL.jordanForm (Qp p) n 0 0 IsNilpotent.zero).2.2 J).2
  refine ⟨(w4 J).2 fun i => ?_, ?_⟩
  · have e : N₀ ^ i = Y.val * (J.map (Int.castRingHom (Qp p))) ^ i * Y⁻¹.val := by
      have : N₀ ^ i * Y.val = Y.val * (J.map (Int.castRingHom (Qp p))) ^ i := by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [pow_succ, Matrix.mul_assoc, hY, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
      rw [← this, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [e, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnits_det_units Y⁻¹),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnits_det_units Y), jr]
  · obtain ⟨k, hk⟩ := (hL.str n H (toL ρ) r' _ hr').1
    refine ⟨k, Matrix.ext fun i j => ?_⟩
    have := congrFun (congrFun ((map_pow (Int.castRingHom (Qp p)).mapMatrix J k).trans hk) i) j
    simpa using this

def expJordanUnit (hE : T.NilpotentExpLaws p) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A) {J : Matrix (Fin n) (Fin n) ℤ}
    (hJ : IsNilpotent J) (s : BdRPlusWithCoefficients p A) : GL (Fin n) (BdRPlusWithCoefficients p A) :=
  ⟨expSmulIntMatrix J s, expSmulIntMatrix J (-s), expSmulIntMatrix_mul_neg hE hA hJ s, by simpa using expSmulIntMatrix_mul_neg hE hA hJ (-s)⟩

theorem point (hE : T.NilpotentExpLaws p) (hI : T.PeriodInvariants₂ p) (hW : T.WeilDeligneOfPeriodMatrix p) (hJ0 : T.MonodromyJordanConjugacy p) (hL : T.WeilDeligneLaws p)
    {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K) {K' : Subgroup (Γ p)}
    (oK' : IsOpen (K' : Set (Γ p))) (le : K' ≤ K.fixingSubgroup)
    (nor : ∀ g ∈ K.fixingSubgroup, ∀ x ∈ K', g * x * g⁻¹ ∈ K')
    (hEK : ∀ g ∈ K', ∀ (σ : Sg E) a, g (σ a) = σ a) {h : ℕ} {ρ : Γ p → GL (Fin n) (OE E)}
    (hom : BreuilKisin.Hom K.fixingSubgroup ρ) (one : ∀ g ∈ K', ∀ i j, (p : OE E) ∣ ((ρ g).val - 1) i j)
    (cont : ∀ k : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
      ∀ g ∈ U, g ∈ K' → ∀ i j, (p : OE E) ^ k ∣ ((ρ g).val - 1) i j)
    {J : Matrix (Fin n) (Fin n) ℤ} (ty : TyL J K.fixingSubgroup (toL ρ))
    {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E))} (inv : HasInvariantPeriodColumns K.fixingSubgroup ρ P)
    (PQ : P * Q = tSp p (OE E) ^ h • 1) (l : BdRPlus p)
    (hl : ∀ g, gD (OE E) g (jD p (OE E) l) = jD p (OE E) l + io (integers_isCoefficientRing E) (logKummerCocycle (OE E) g)) :
    ∃ (x : MonodromyPointDatum E n K.fixingSubgroup ρ) (Pn Qn : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E)))
      (γℓ : GL (Fin n) (BdRPlusWithCoefficients p (OE E))),
      IsNilpotent J ∧ x.N = J.map (Int.castRingHom _) ∧ x.N₀ = K' ∧ HasInvariantPeriodColumns K.fixingSubgroup ρ Pn ∧
      Pn * Qn = tSp p (OE E) ^ h • 1 ∧
      (Pn.map fun f => derivative f) = -(Pn * (J.map (Int.castRingHom (BmaxPlusWithCoefficients p (OE E)))).map C) ∧
      x.δ.P = Pn.map constantCoeff ∧ (∀ g ∈ K.fixingSubgroup, x.δ.A0.val.map (gB _ g) = x.δ.A0.val) ∧
      (∀ g ∈ K', γℓ.val.map (gD _ g) = γℓ.val) ∧ x.δ.γ.val = expSmulIntMatrix J (-(jD p (OE E) l)) * γℓ.val := by
  have ffO : FF p (OE E) := ⟨inferInstance, inferInstance⟩
  have hO := integers_isCoefficientRing E
  have I' := BreuilKisin.iv' p (OE E) K ffO hK
  have oH := K.fixingSubgroup_isOpen
  obtain ⟨a, N, f1, f2, f3, f4, f5, -, f7⟩ := hI.phi _ K n h ρ P Q ffO hK inv PQ
  obtain ⟨tyN, nJ⟩ := monodromyType_and_isNilpotent_of_periodMatrix hW hL ty inv PQ f2
  obtain ⟨u, u1, u2⟩ := hJ0 E K n J N inferInstance hK nJ (fun i j => (f5 i j).2.2) tyN
  have fx : ∀ {M : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))}, (∀ i j, M i j ∈ K0 _ K) →
      ∀ g ∈ K.fixingSubgroup, M.map (gB _ g) = M := fun hM g hg =>
    Matrix.ext fun i j => (I'.fix _ (hM i j)).2.2 g hg
  have fxφ : ∀ {M : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))}, (∀ i j, M i j ∈ K0 _ K) →
      ∀ i j, (M.map (fB _)) i j ∈ K0 _ K := fun hM i j => (I'.fix _ (hM i j)).2.1
  set Jb := J.map (Int.castRingHom (BmaxPlusWithCoefficients p (OE E))) with hJb
  set Pn := P * u.val.map C with hPn
  set Qn := u⁻¹.val.map C * Q with hQn
  have gC : ∀ g (M : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))), (M.map C).map (galoisActionPolynomial _ g) = (M.map (gB _ g)).map C :=
    fun g M => Matrix.ext fun i j => galoisActionPolynomial_C g _
  have invn : HasInvariantPeriodColumns K.fixingSubgroup ρ Pn := fun g hg => by
    rw [hPn, Matrix.map_mul, gC, fx (fun i j => (u1 i j).1) g hg, ← Matrix.mul_assoc, inv g hg]
  have PQn : Pn * Qn = tSp p (OE E) ^ h • 1 := by
    rw [hPn, hQn, Matrix.mul_assoc, ← Matrix.mul_assoc (u.val.map C), ← Matrix.map_mul, u.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, PQ]
  have dern : Pn.map (fun f => derivative f) = -(Pn * Jb.map C) := by
    rw [hPn, der_mulC, f2, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.map_mul, u2, Matrix.map_mul,
      ← Matrix.mul_assoc]
  set P0 := P.map constantCoeff with hP0
  have act0 : ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (aB _) * P0.map (gB _ g) = P0 * rexp N g := f7
  have phi0 : P0.map (fB _) = P0 * a.val := by
    have h1 : (P.map (fSp p (OE E))).map constantCoeff = P0 * a.val := by rw [f1, Matrix.map_mul, map_C_map_constantCoeff]
    rw [← h1]; ext i j
    exact (cc_ev (fB _) (q := (p : SemistablePeriodRing₂ p (OE E)) * X) (by simp) (P i j)).symm
  let A0 : GL (Fin n) (BmaxPlusWithCoefficients p (OE E)) := u⁻¹ * a * Matrix.GeneralLinearGroup.map (fB _) u
  have hA0 : A0.val = u⁻¹.val * a.val * u.val.map (fB _) := rfl
  have phiA : (P0 * u.val).map (fB _) = (P0 * u.val) * A0.val := by
    rw [hA0, Matrix.map_mul, phi0]; simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]
  have hmatrixFixed : ∀ g ∈ K.fixingSubgroup, A0.val.map (gB _ g) = A0.val := fun g hg => by
    rw [hA0, Matrix.map_mul, Matrix.map_mul, fx (fun i j => (u1 i j).2) g hg, fx (fun i j => (f5 i j).1) g hg,
      fx (fxφ fun i j => (u1 i j).1) g hg]
  have isIsometricSemilinearAction_coefficients : ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (aB _) * (P0 * u.val).map (gB _ g) =
      (P0 * u.val) * rexp Jb g := fun g hg => by
    rw [Matrix.map_mul, fx (fun i j => (u1 i j).1) g hg, ← Matrix.mul_assoc, act0 g hg, Matrix.mul_assoc,
      Matrix.mul_assoc]
    congr 1
    exact hE.expIntertwine _ n n _ _ u.val (CoefficientMapCompatibility.nil_smul _ f3) (CoefficientMapCompatibility.nil_smul _ (isNilpotent_map_intCast nJ))
      (by rw [Matrix.smul_mul, Matrix.mul_smul, u2])
  have Jf : Jb.map (fB _) = Jb := Matrix.ext fun i j => by simp [hJb]
  have uJ : u⁻¹.val * N = Jb * u⁻¹.val := by
    calc u⁻¹.val * N = u⁻¹.val * (N * u.val) * u⁻¹.val := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = Jb * u⁻¹.val := by rw [u2, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have rel : Jb * A0.val = (p : BmaxPlusWithCoefficients p (OE E)) • (A0.val * Jb.map (fB _)) := by
    have e3 : N.map (fB _) * u.val.map (fB _) = u.val.map (fB _) * Jb.map (fB _) := by
      rw [← Matrix.map_mul, u2, Matrix.map_mul]
    rw [hA0]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jb, ← uJ, Matrix.mul_assoc, ← Matrix.mul_assoc N, f4, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc, e3]
  set ℓ := jD p (OE E) l with hℓd
  have hℓ : ∀ g, gD (OE E) g ℓ = ℓ + io hO (logKummerCocycle (OE E) g) := hl
  have PQ0 : (P0 * u.val) * (Qn.map constantCoeff) = tB p (OE E) ^ h • 1 := by
    have := congrArg (·.map constantCoeff) PQn
    simp only [hPn, Matrix.map_mul, map_C_map_constantCoeff, map_smul_one_matrix, map_pow] at this
    rw [this]; simp
  obtain ⟨-, Q', q2⟩ := map_mul_map_eq_smul_one hO PQ0
  have hPQℓ : ((P0 * u.val).map (io hO) * expSmulIntMatrix J (-ℓ)) * (expSmulIntMatrix J ℓ * Q') = xiD p (OE E) ^ h • 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (expSmulIntMatrix J (-ℓ)), show expSmulIntMatrix J (-ℓ) * expSmulIntMatrix J ℓ = 1 by
      simpa using expSmulIntMatrix_mul_neg hE hO nJ (-ℓ), Matrix.one_mul, q2]
  obtain ⟨lam, γℓ, M, -, g1, g2⟩ := step_two (bdRPlusProperties_holds p) deRham_component_decomposition (core (bdRPlusProperties_holds p)) (drs _ hO) K' oK' hEK _ _ h hPQℓ
    fun g hg => ⟨map ((io hO).comp (aB _)) (ρ g), mul_exp_neg_invariant hE hO nJ hℓ (isIsometricSemilinearAction_coefficients g (le hg))⟩
  let δ : Dat lam (AlgHom.id ℤ_[p] (OE E)) := ⟨P0 * u.val, Qn.map constantCoeff, h, PQ0, A0, phiA,
    fun i j => ⟨_, oH, fun g hg => congrFun (congrFun (hmatrixFixed g hg) i) j⟩, expJordanUnit hE hO nJ (-ℓ) * γℓ, M, by
      rw [← coe_bmaxToDeRham_eq_iota hO]
      show (P0 * u.val).map (io hO) * (expSmulIntMatrix J (-ℓ) * γℓ.val) = _
      rw [← Matrix.mul_assoc]; exact g2⟩
  have gal : GalN δ Jb K' ρ := ⟨⟨isNilpotent_map_intCast nJ, fun i j => ⟨_, oH, fun g _ => by simp [hJb]⟩, rel⟩, oK',
    fun a ha b hb => hom a (le ha) b (le hb), one, cont, fun g hg => isIsometricSemilinearAction_coefficients g (le hg),
    fun g _ => Matrix.ext fun i j => by simp [hJb], twistFixed_exp_neg_mul hE hO nJ hℓ g1, hEK⟩
  refine ⟨⟨lam, δ, Jb, K', le, nor, gal, hom, isIsometricSemilinearAction_coefficients, fun g _ => Matrix.ext fun i j => by simp [hJb]⟩,
    Pn, Qn, γℓ, nJ, rfl, rfl, invn, PQn, dern, ?_, hmatrixFixed, g1, rfl⟩
  show P0 * u.val = Pn.map constantCoeff
  rw [hPn, Matrix.map_mul, map_C_map_constantCoeff]
end
end SemistableCompatibility.MonodromyTypePoint
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.ART Matrix.GeneralLinearGroup Polynomial

namespace SemistableCompatibility.SemistableDeformationLift
noncomputable section
open FixedPeriodUnit PeriodMatrixLift JordanExponentialDecomposition
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_lift_periodMatrix_frobenius (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) (hI : T.PeriodInvariants₂ p) (hF : SemistableCompatibility.T.NilIdealJordanLifting)
    {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K)
    {Cr : Type} [CommRing Cr] [Algebra ℤ_[p] Cr] {o : OE E →ₐ[ℤ_[p]] Cr} {y : Cr →ₐ[ℤ_[p]] OE E} (th : Thick o y)
    {ρ : Γ p → GL (Fin n) Cr} {h : ℕ} {J : Matrix (Fin n) (Fin n) ℤ} (nJ : IsNilpotent J)
    (a1 : IsSpannedByInvariantsMonodromyLe J K.fixingSubgroup ρ h) {Pn Qn : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E))}
    (invn : HasInvariantPeriodColumns K.fixingSubgroup (psh y.toRingHom ρ) Pn) (PQn : Pn * Qn = tSp p (OE E) ^ h • 1)
    (dern : (Pn.map fun f => derivative f) = -(Pn * (J.map (Int.castRingHom (BmaxPlusWithCoefficients p (OE E)))).map C))
    {A0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))}
    (phi0 : (Pn.map constantCoeff).map (fB _) = Pn.map constantCoeff * A0) :
    ∃ (P' Q' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p Cr)) (c : ℕ) (A0' : GL (Fin n) (BmaxPlusWithCoefficients p Cr)),
      P' * Q' = tB p Cr ^ c • 1 ∧ P'.map (fB Cr) = P' * A0'.val ∧
      (∀ g ∈ K.fixingSubgroup, A0'.val.map (gB Cr g) = A0'.val) ∧
      J.map (Int.castRingHom (BmaxPlusWithCoefficients p Cr)) * A0'.val =
        (p : BmaxPlusWithCoefficients p Cr) • (A0'.val * (J.map (Int.castRingHom (BmaxPlusWithCoefficients p Cr))).map (fB Cr)) ∧
      (∀ g ∈ K.fixingSubgroup, (ρ g).val.map (aB Cr) * P'.map (gB Cr g) =
        P' * rexp (J.map (Int.castRingHom (BmaxPlusWithCoefficients p Cr))) g) ∧
      P'.map (mx y).B = Pn.map constantCoeff ∧ A0'.val.map (mx y).B = A0 := by
  obtain ⟨d, P₁, Q₁, a1i, a1q, a1r⟩ := a1
  have ffO : FF p (OE E) := ⟨inferInstance, inferInstance⟩
  have hO := integers_isCoefficientRing E
  have cC := (BreuilKisin.fn p Cr th.ff).1
  have := th.ff.1
  have := th.ff.2
  have F := (BreuilKisin.fn p Cr th.ff).2 _ (Module.finBasis ℤ_[p] Cr)
  have F' := (BreuilKisin.fn p _ ffO).2 _ (Module.finBasis ℤ_[p] (OE E))
  have yo : ∀ a, y (o a) = a := fun a => AlgHom.congr_fun th.sec a
  have fB' := mrB F F' y
  have sB := mrB F' F o
  have b1 := fB'.sec sB yo
  have b2 := fun t => fB'.nil sB yo th.nil (t := t)
  have oH := K.fixingSubgroup_isOpen
  have IvC := BreuilKisin.iv' p Cr K th.ff hK
  have htO := (PadicHodge.max _ hO).t_nzd
  have htC := (PadicHodge.max Cr cC).t_nzd
  set H := K.fixingSubgroup with hH
  set Jb := J.map (Int.castRingHom (BmaxPlusWithCoefficients p Cr)) with hJb
  obtain ⟨Z, z1, z2⟩ := exists_invariant_lift₂ hC hI hK hO ffO F' y o th.sec a1i a1q invn PQn
  set P₂ := P₁ * Z.map C with hP₂
  have gC : ∀ g (M : Matrix (Fin d) (Fin n) (BmaxPlusWithCoefficients p Cr)), (M.map C).map (galoisActionPolynomial Cr g) = (M.map (gB Cr g)).map C :=
    fun g M => Matrix.ext fun i j => galoisActionPolynomial_C g _
  have inv₂ : HasInvariantPeriodColumns H ρ P₂ := fun g hg => by
    rw [hP₂, Matrix.map_mul, gC, z1 g hg, ← Matrix.mul_assoc, a1i g hg]
  obtain ⟨k, Q₂, q₂⟩ := lift_inv (f := xSp y) (s := xSp o) (map_sec (f := (mx y).B) (s := (mx o).B) b1)
    (map_nil b2) P₂ Qn _ (z2 ▸ PQn)
  rw [map_pow, baseChange_t_polynomialPeriods] at q₂
  set T₀ := tSp p Cr ^ h with hT₀
  set c := h * (k + 1) with hc
  have PQ₂ : P₂ * (T₀ • Q₂) = tSp p Cr ^ c • 1 := by
    rw [Matrix.mul_smul, q₂, smul_smul, ← pow_succ', hT₀, ← pow_mul, hc]
  have PQ₁ : P₁ * (T₀ ^ k • Q₁) = tSp p Cr ^ c • 1 := by
    rw [Matrix.mul_smul, a1q, smul_smul, ← pow_succ, hT₀, ← pow_mul, hc]
  have hts : tSp p Cr ^ c ∈ nonZeroDivisors (SemistablePeriodRing₂ p Cr) := pow_mem (C_mem_nonZeroDivisors_polynomial htC) c
  obtain ⟨a', N', g1, g2, g3, g4, g5, -, g7⟩ := hI.phi Cr K n c ρ P₂ (T₀ • Q₂) th.ff hK inv₂ PQ₂
  have th' := hI.theta Cr H n d c ρ P₂ (T₀ • Q₂) P₁ (T₀ ^ k • Q₁) th.ff oH inv₂ a1i PQ₂ PQ₁
  have rkN : RkLe J N' := by
    have r1 : RkLe J ((P₂.map fun f => derivative f) * (T₀ • Q₂)) := by
      rw [th', Matrix.mul_smul]; exact rk_smul J _ a1r
    rw [g2] at r1
    exact rk_map C Polynomial.C_injective J N' (rk_of J hts PQ₂ r1)
  have eNy : N'.map (mx y).B = J.map (Int.castRingHom (BmaxPlusWithCoefficients p (OE E))) := by
    have e2 : (P₂.map fun f => derivative f).map (xSp y) = -(Pn * (N'.map (mx y).B).map C) := by
      rw [g2, Matrix.map_neg _ (map_neg _), Matrix.map_mul, z2]
      congr 2; ext i j; simp [xSp]
    have e3 : (P₂.map fun f => derivative f).map (xSp y) = Pn.map fun f => derivative f := by
      rw [← z2]; exact Matrix.ext fun i j => (Polynomial.derivative_map _ _).symm
    rw [e3, dern, neg_inj] at e2
    have := matrix_left_cancel_of_mul_eq_smul_one (pow_mem (C_mem_nonZeroDivisors_polynomial htO) h) PQn e2
    exact Matrix.ext fun i j => Polynomial.C_injective (congrFun (congrFun this i) j).symm
  have Nfix : ∀ i j, ∀ g ∈ H, gB Cr g (N' i j) = N' i j := fun i j g hg => (IvC.fix _ (g5 i j).2.2).2.2 g hg
  let _ : Algebra ℚ (galoisFixedSubring₂ Cr H) := qAlg (fix_unit Cr H)
  let sT := (galoisFixedSubring₂ (p := p) Cr H).subtype
  let NT : Matrix (Fin n) (Fin n) (galoisFixedSubring₂ Cr H) := Matrix.of fun i j => ⟨N' i j, Nfix i j⟩
  have NTs : NT.map sT = N' := rfl
  obtain ⟨uT, uT1, uT2⟩ := hF (galoisFixedSubring₂ Cr H) n (RingHom.ker ((mx y).B.comp sT)) J NT
    (fun t ht => by
      obtain ⟨m, hm⟩ := b2 t (RingHom.mem_ker.1 ht)
      exact ⟨m, Subtype.ext (by simpa using hm)⟩)
    nJ (fun i j => RingHom.mem_ker.2 (by
      have eij : (mx y).B (N' i j) = (J i j : BmaxPlusWithCoefficients p (OE E)) := by simpa using congrFun (congrFun eNy i) j
      simp [NT, sT, eij]))
    (rk_map sT Subtype.val_injective J NT (NTs ▸ rkN))
  let u : GL (Fin n) (BmaxPlusWithCoefficients p Cr) := Matrix.GeneralLinearGroup.map sT uT
  have uv : u.val = uT.val.map sT := rfl
  have uiv : u⁻¹.val = uT⁻¹.val.map sT := by rw [← map_inv]; rfl
  have apply_mul_expG_eq_of_casimir_re_nonpos : ∀ g ∈ H, u.val.map (gB Cr g) = u.val := fun g hg =>
    Matrix.ext fun i j => (uT.val i j).2 g hg
  have uifix : ∀ g ∈ H, u⁻¹.val.map (gB Cr g) = u⁻¹.val := fun g hg => by
    rw [uiv]; exact Matrix.ext fun i j => (uT⁻¹.val i j).2 g hg
  have uN : N' * u.val = u.val * Jb := by
    have := congrArg (·.map sT) uT2
    simp only [Matrix.map_mul, NTs] at this
    rw [uv, this]
    congr 1
  have uy : u.val.map (mx y).B = 1 := Matrix.ext fun i j => by
    have := RingHom.mem_ker.1 (uT1 i j)
    simp only [RingHom.comp_apply, Matrix.sub_apply, map_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, uv, Matrix.map_apply, this]
    by_cases e : i = j <;> simp [e, Matrix.one_apply, sT]
  set P0 := P₂.map constantCoeff with hP0
  have act0 : ∀ g ∈ H, (ρ g).val.map (aB Cr) * P0.map (gB Cr g) = P0 * rexp N' g := g7
  have phi0' : P0.map (fB Cr) = P0 * a'.val := by
    have h1 : (P₂.map (fSp p Cr)).map constantCoeff = P0 * a'.val := by rw [g1, Matrix.map_mul, map_C_map_constantCoeff]
    rw [← h1]; ext i j
    exact (cc_ev (fB _) (q := (p : SemistablePeriodRing₂ p Cr) * X) (by simp) (P₂ i j)).symm
  let A0' : GL (Fin n) (BmaxPlusWithCoefficients p Cr) := u⁻¹ * a' * Matrix.GeneralLinearGroup.map (fB Cr) u
  have hA0 : A0'.val = u⁻¹.val * a'.val * u.val.map (fB Cr) := rfl
  have a'fix : ∀ g ∈ H, a'.val.map (gB Cr g) = a'.val := fun g hg =>
    Matrix.ext fun i j => (IvC.fix _ (g5 i j).1).2.2 g hg
  have φufix : ∀ g ∈ H, (u.val.map (fB Cr)).map (gB Cr g) = u.val.map (fB Cr) := fun g hg =>
    Matrix.ext fun i j => (σB_φB g _).trans (congrArg _ (congrFun (congrFun (apply_mul_expG_eq_of_casimir_re_nonpos g hg) i) j))
  have hmatrixFixed : ∀ g ∈ H, A0'.val.map (gB Cr g) = A0'.val := fun g hg => by
    rw [hA0, Matrix.map_mul, Matrix.map_mul, uifix g hg, a'fix g hg, φufix g hg]
  have phiA : (P0 * u.val).map (fB Cr) = (P0 * u.val) * A0'.val := by
    rw [hA0, Matrix.map_mul, phi0']; simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]
  have uJ : u⁻¹.val * N' = Jb * u⁻¹.val := by
    calc u⁻¹.val * N' = u⁻¹.val * (N' * u.val) * u⁻¹.val := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = Jb * u⁻¹.val := by rw [uN, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have rel : Jb * A0'.val = (p : BmaxPlusWithCoefficients p Cr) • (A0'.val * Jb.map (fB Cr)) := by
    have e3 : N'.map (fB Cr) * u.val.map (fB Cr) = u.val.map (fB Cr) * Jb.map (fB Cr) := by
      rw [← Matrix.map_mul, uN, Matrix.map_mul]
    rw [hA0]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jb, ← uJ, Matrix.mul_assoc, ← Matrix.mul_assoc N', g4, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc, e3]
  have isIsometricSemilinearAction_coefficients : ∀ g ∈ H, (ρ g).val.map (aB Cr) * (P0 * u.val).map (gB Cr g) = (P0 * u.val) * rexp Jb g :=
    fun g hg => by
    rw [Matrix.map_mul, apply_mul_expG_eq_of_casimir_re_nonpos g hg, ← Matrix.mul_assoc, act0 g hg, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    exact hE.expIntertwine _ n n _ _ u.val (CoefficientMapCompatibility.nil_smul _ g3) (CoefficientMapCompatibility.nil_smul _ (isNilpotent_map_intCast nJ))
      (by rw [Matrix.smul_mul, Matrix.mul_smul, uN])
  have PQ0 : (P0 * u.val) * (u⁻¹.val * (T₀ • Q₂).map constantCoeff) = tB p Cr ^ c • 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc u.val, Units.mul_inv, Matrix.one_mul, hP0, ← Matrix.map_mul, PQ₂,
      map_smul_one_matrix, map_pow]
    simp
  have P0y : (P0 * u.val).map (mx y).B = Pn.map constantCoeff := by
    rw [Matrix.map_mul, uy, Matrix.mul_one, ← z2, hP0]
    ext i j; simp [xSp, Polynomial.constantCoeff_apply, Polynomial.coeff_map]
  have A0y : A0'.val.map (mx y).B = A0 := by
    have PQn0 : Pn.map constantCoeff * Qn.map constantCoeff = tB p (OE E) ^ h • 1 := by
      rw [← Matrix.map_mul, PQn, map_smul_one_matrix, map_pow]; simp
    refine matrix_left_cancel_of_mul_eq_smul_one (pow_mem htO h) PQn0 ?_
    rw [← phi0, ← P0y, ← Matrix.map_mul, ← phiA]
    ext i j; exact coeffMap_frobenius_comm y _
  exact ⟨P0 * u.val, _, c, A0', PQ0, phiA, hmatrixFixed, rel, isIsometricSemilinearAction_coefficients, P0y, A0y⟩
end
end SemistableCompatibility.SemistableDeformationLift
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.ART Matrix.GeneralLinearGroup Polynomial

namespace SemistableCompatibility.GaloisFixedLift
noncomputable section
open FixedPeriodUnit PeriodMatrixLift JordanExponentialDecomposition DeRhamMatrixLift MonodromyTypePoint
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem map_fixed_mul_map_galois {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
    (x : A →ₐ[ℤ_[p]] A') {g : Γ p} {R P : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)} (h : R * P.map (gD A g) = P) :
    R.map (xD x) * (P.map (xD x)).map (gD A' g) = P.map (xD x) := by
  have := congrArg (·.map (xD x)) h
  simp only [Matrix.map_mul] at this
  refine Eq.trans ?_ this
  congr 1; ext i j; exact (xD_gD_comm x g _).symm

theorem liftG (hE : T.NilpotentExpLaws p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {K K₂ : PadicCoeffField p} (hK₂ : FiniteDimensional ℚ_[p] K₂)
    (le : K₂.fixingSubgroup ≤ K.fixingSubgroup)
    [Finite (K.fixingSubgroup ⧸ K₂.fixingSubgroup.subgroupOf K.fixingSubgroup)]
    (hEK : ∀ g ∈ K₂.fixingSubgroup, ∀ (σ : Sg E) a, g (σ a) = σ a)
    {Cr : Type} [CommRing Cr] [Algebra ℤ_[p] Cr] {o : OE E →ₐ[ℤ_[p]] Cr} {y : Cr →ₐ[ℤ_[p]] OE E}
    (th : Thick o y) {ρ : Γ p → GL (Fin n) Cr} {J : Matrix (Fin n) (Fin n) ℤ} (nJ : IsNilpotent J)
    (l : BdRPlus p) (hl : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], Coef p A → ∀ g,
      gD A g (jD p A l) = jD p A l + iota p A (logKummerCocycle A g))
    {c : ℕ} {P' Q' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p Cr)} (PQ : P' * Q' = tB p Cr ^ c • 1)
    (act : ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (aB Cr) * P'.map (gB Cr g) =
      P' * rexp (J.map (Int.castRingHom (BmaxPlusWithCoefficients p Cr))) g)
    {lam : Sg E → Fin n → ℕ} (γℓ M : GL (Fin n) (BdRPlusWithCoefficients p (OE E)))
    (hγ : ∀ g ∈ K₂.fixingSubgroup, γℓ.val.map (gD _ g) = γℓ.val)
    (lat : (P'.map (mx y).B).map (iota p (OE E)) * (expSmulIntMatrix J (-(jD p (OE E) l)) * γℓ.val) =
      M.val * Del lam (AlgHom.id _ _)) :
    ∃ (Y : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p Cr)) (γ' M' : GL (Fin n) (BdRPlusWithCoefficients p Cr)),
      (∀ g ∈ K.fixingSubgroup, Y.map (gD Cr g) = Y) ∧ Y.map (xD y) = 1 ∧
      γ'.val = expSmulIntMatrix J (-(jD p Cr l)) * Y * expSmulIntMatrix J (jD p Cr l) *
        (expSmulIntMatrix J (-(jD p (OE E) l)) * γℓ.val).map (xD o) ∧
      P'.map (iota p Cr) * γ'.val = M'.val * Del lam o := by
  have ffO : FF p (OE E) := ⟨inferInstance, inferInstance⟩
  have hO := integers_isCoefficientRing E
  have cC := (BreuilKisin.fn p Cr th.ff).1
  have := th.ff.1
  have := th.ff.2
  have F := (BreuilKisin.fn p Cr th.ff).2 _ (Module.finBasis ℤ_[p] Cr)
  have F' := (BreuilKisin.fn p _ ffO).2 _ (Module.finBasis ℤ_[p] (OE E))
  have yo : ∀ a, y (o a) = a := fun a => AlgHom.congr_fun th.sec a
  have fD' := mrD cC hO F F' y
  have sD := mrD hO cC F' F o
  have d1 := fD'.sec sD yo
  have d2 := fun t => fD'.nil sD yo th.nil (t := t)
  have IvC := BreuilKisin.iv' p Cr K₂ th.ff hK₂
  set ℓC := jD p Cr l with hℓCd
  set ℓO := jD p (OE E) l with hℓOd
  have hℓC : ∀ g, gD Cr g ℓC = ℓC + io cC (logKummerCocycle Cr g) := fun g => by rw [coe_bmaxToDeRham_eq_iota]; exact hl Cr cC g
  have eo : ∀ s : BdRPlusWithCoefficients p (OE E), (expSmulIntMatrix J s).map (xD o) = expSmulIntMatrix J (xD o s) := expSmulIntMatrix_map hE hO nJ (xD o)
  have ey : ∀ s : BdRPlusWithCoefficients p Cr, (expSmulIntMatrix J s).map (xD y) = expSmulIntMatrix J (xD y s) := expSmulIntMatrix_map hE cC nJ (xD y)
  have e1C : expSmulIntMatrix J (-ℓC) * expSmulIntMatrix J ℓC = 1 := by simpa using expSmulIntMatrix_mul_neg hE cC nJ (-ℓC)
  set PD := P'.map (io cC) * expSmulIntMatrix J (-ℓC) with hPD
  set QD := expSmulIntMatrix J ℓC * Q'.map (io cC) with hQD
  have PQD : PD * QD = io cC (tB p Cr) ^ c • 1 := by
    rw [hPD, hQD, Matrix.mul_assoc, ← Matrix.mul_assoc (expSmulIntMatrix J (-ℓC)), e1C, Matrix.one_mul, ← Matrix.map_mul, PQ,
      map_smul_one_matrix, map_pow]
  have hrD : ∀ g ∈ K.fixingSubgroup, (map ((io cC).comp (aB Cr)) (ρ g)).val * PD.map (gD Cr g) = PD :=
    fun g hg => mul_exp_neg_invariant hE cC nJ hℓC (act g hg)
  have PDy : PD.map (xD y) = (P'.map (mx y).B).map (io hO) * expSmulIntMatrix J (-ℓO) := by
    rw [hPD, Matrix.map_mul, ey, map_neg, xD_jD_eq_jD]
    congr 1; ext i j; exact xD_io cC hO y _
  have latD : PD.map (xD y) * γℓ.val = M.val * Del lam (AlgHom.id _ _) := by
    rw [PDy, Matrix.mul_assoc, coe_bmaxToDeRham_eq_iota hO]; exact lat
  obtain ⟨X₀, x1, x2, Y₀, x3⟩ := exists_fixed_deRham_lift hK₂ hEK cC F F' IvC y o yo (fun g hg => ⟨_, hrD g (le hg)⟩) PQD γℓ M
    hγ latD
  obtain ⟨Yv, y1, y2, y3⟩ := exists_average_map_eq_mem_submodule (H := K.fixingSubgroup) (N := K₂.fixingSubgroup)
    (fun m hm => by simpa using (natB m hm).map (io hO)) fD' sD yo
    (a := fun _ => 1) (fun g _ k _ => by simp) (r := fun _ => 1) (fun g _ k _ => by simp) X₀
    (fun g _ hn => ⟨by simp only [Units.val_one, Matrix.one_mul]; exact x1 g hn, rfl⟩) (fun g _ => by simp [x2])
  have memS : Yv ∈ IntertwiningMatrixSubmodule PD ((PD.map (xD y)).map (xD o)) := y3 _ fun g hg => by
    have h1 : (map ((io cC).comp (aB Cr)) (ρ g)).val * PD.map (gD Cr g) =
        PD * (1 : GL (Fin n) (BdRPlusWithCoefficients p Cr)).val := by rw [Units.val_one, Matrix.mul_one]; exact hrD g hg
    have h2 : (map (xD o) (map (xD y) (map ((io cC).comp (aB Cr)) (ρ g)))).val *
        ((PD.map (xD y)).map (xD o)).map (gD Cr g) = (PD.map (xD y)).map (xD o) * (1 : GL (Fin n) (BdRPlusWithCoefficients p Cr)).val := by
      rw [Units.val_one, Matrix.mul_one]; exact map_fixed_mul_map_galois o (map_fixed_mul_map_galois y (hrD g hg))
    exact ⟨_, by rw [map_one]; exact stab (gD Cr g) 1 _ h1 h2 x3⟩
  obtain ⟨Z, hZ⟩ := memS
  have Yy : Yv.map (xD y) = 1 := y2.trans x2
  have PDyQ : PD.map (xD y) * QD.map (xD y) = io hO (tB p (OE E)) ^ c • 1 := by
    rw [← Matrix.map_mul, PQD, map_smul_one_matrix, map_pow, xD_io cC hO y, coeffMap_period_t]
  obtain ⟨v, hv⟩ := associated_io_tB_xiD hO
  have Zy : Z.map (xD y) = 1 := right_cancel (pow_mem (drs _ hO).nzd c) (P := PD.map (xD y))
    (Q := (v.val ^ c) • QD.map (xD y)) (by rw [Matrix.mul_smul, PDyQ, smul_smul, ← mul_pow, mul_comm, hv]) (by
      have := congrArg (·.map (xD y)) hZ
      simp only [Matrix.map_mul, Yy, Matrix.mul_one] at this
      rw [Matrix.one_mul]; refine Eq.trans ?_ this.symm
      congr 1; ext i j; exact (d1 _).symm)
  obtain ⟨Yu, hYu⟩ := lift_gl d1 d2 Yv 1 (Yy.trans Units.val_one.symm)
  obtain ⟨Zu, hZu⟩ := lift_gl d1 d2 Z 1 (Zy.trans Units.val_one.symm)
  have key : (PD.map (xD y)).map (xD o) * (expSmulIntMatrix J ℓC * (expSmulIntMatrix J (-ℓO) * γℓ.val).map (xD o)) =
      M.val.map (xD o) * Del lam o := by
    have lat' := congrArg (·.map (xD o)) latD
    simp only [Matrix.map_mul, Dat.map_xD_Del_eq_Del_comp, AlgHom.comp_id] at lat'
    rw [Matrix.map_mul (L := expSmulIntMatrix J (-ℓO)), eo, map_neg, xD_jD_eq_jD, ← hℓCd, ← Matrix.mul_assoc (expSmulIntMatrix J ℓC),
      show expSmulIntMatrix J ℓC * expSmulIntMatrix J (-ℓC) = 1 from expSmulIntMatrix_mul_neg hE cC nJ ℓC, Matrix.one_mul, lat']
  refine ⟨Yv, expJordanUnit hE cC nJ (-ℓC) * Yu * expJordanUnit hE cC nJ ℓC * map (xD o) (expJordanUnit hE hO nJ (-ℓO) * γℓ),
    Zu * map (xD o) M, fun g hg => by
      have := y1 g hg
      simp only [Units.val_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at this
      exact this, Yy, by
      show expSmulIntMatrix J (-ℓC) * Yu.val * expSmulIntMatrix J ℓC * (expSmulIntMatrix J (-ℓO) * γℓ.val).map (xD o) = _
      rw [hYu], ?_⟩
  rw [← coe_bmaxToDeRham_eq_iota cC]
  show P'.map (io cC) * (expSmulIntMatrix J (-ℓC) * Yu.val * expSmulIntMatrix J ℓC * (expSmulIntMatrix J (-ℓO) * γℓ.val).map (xD o)) =
    Zu.val * M.val.map (xD o) * Del lam o
  rw [hYu, hZu, show P'.map (io cC) * (expSmulIntMatrix J (-ℓC) * Yv * expSmulIntMatrix J ℓC * (expSmulIntMatrix J (-ℓO) * γℓ.val).map (xD o)) =
    PD * Yv * (expSmulIntMatrix J ℓC * (expSmulIntMatrix J (-ℓO) * γℓ.val).map (xD o)) by rw [hPD]; simp only [Matrix.mul_assoc],
    hZ, Matrix.mul_assoc, key, Matrix.mul_assoc]
end
end SemistableCompatibility.GaloisFixedLift
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.ART Matrix.GeneralLinearGroup Polynomial

namespace SemistableCompatibility
open FixedPeriodUnit PeriodMatrixLift JordanExponentialDecomposition MonodromyTypePoint
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1600000 in
theorem artinian_statement_of_jordan_lifting (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) (hI : T.PeriodInvariants₂ p) (hW : T.WeilDeligneOfPeriodMatrix p) (hJ0 : T.MonodromyJordanConjugacy p)
    (hF : T.NilIdealJordanLifting) (hL : T.WeilDeligneLaws p) : T.SemistableDeformationLiftsToDatum p := by
  intro E _ n h H N₀ C _ _ o y ρ J oH oN le th hom cts a1 aS ty
  obtain ⟨KH, hKH, eKH⟩ := (trans p).fixed H oH
  subst eKH
  obtain ⟨U₁, u1, u2⟩ := cts 1
  obtain ⟨U₂, u3, u4⟩ := exists_open_subgroup_fix_embeddings E
  obtain ⟨K₂, hK₂, k1, nor⟩ := ex_N (U := N₀ ⊓ (U₁ ⊓ U₂)) (oN.inter (u1.inter u3))
  have oK := K₂.fixingSubgroup_isOpen
  have leH : K₂.fixingSubgroup ≤ KH.fixingSubgroup := fun g hg => le (k1 hg).1
  have hE' : ∀ g ∈ K₂.fixingSubgroup, ∀ (σ : Sg E) a, g (σ a) = σ a := fun g hg => u4 g (k1 hg).2.2
  have : Finite (KH.fixingSubgroup ⧸ K₂.fixingSubgroup.subgroupOf KH.fixingSubgroup) := by
    have := K₂.fixingSubgroup.quotient_finite_of_isOpen oK
    have : K₂.fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    infer_instance
  have ffO : FF p (OE E) := ⟨inferInstance, inferInstance⟩
  have hO := integers_isCoefficientRing E
  have cC := (BreuilKisin.fn p C th.ff).1
  have := th.ff.1
  have := th.ff.2
  let e := Module.finBasis ℤ_[p] C
  have F := (BreuilKisin.fn p C th.ff).2 _ e
  have F' := (BreuilKisin.fn p _ ffO).2 _ (Module.finBasis ℤ_[p] (OE E))
  have yo : ∀ a, y (o a) = a := fun a => AlgHom.congr_fun th.sec a
  have b1 := (mrB F F' y).sec (mrB F' F o) yo
  have hom' : BreuilKisin.Hom KH.fixingSubgroup (psh y.toRingHom ρ) := fun a ha b hb => by
    simp only [psh, hom a ha b hb, map_mul]
  have dv : ∀ g k, (∀ i j, (p : C) ^ k ∣ ((ρ g).val - 1) i j) →
      ∀ i j, (p : OE E) ^ k ∣ ((psh y.toRingHom ρ g).val - 1) i j := fun g k hk i j => by
    simpa [Matrix.one_apply, apply_ite y] using map_dvd y (hk i j)
  obtain ⟨l, -, hl⟩ := hC.ell
  have hlO : ∀ g, gD (OE E) g (jD p (OE E) l) = jD p (OE E) l + io hO (logKummerCocycle (OE E) g) := fun g => by
    rw [coe_bmaxToDeRham_eq_iota]; exact hl _ hO g
  obtain ⟨P, Q, inv, PQ⟩ := aS
  obtain ⟨x, Pn, Qn, γℓ, nJ, xN, -, invn, PQn, dern, xP, hmatrixFixed, gfix, xγ⟩ := point hE hI hW hJ0 hL hKH oK leH
    (fun g _ a ha => nor.conj_mem a ha g) hE' hom'
    (fun g hg i j => by simpa using dv g 1 (u2 g (k1 hg).2.1 (leH hg)) i j)
    (fun k => (cts k).imp fun U hU => ⟨hU.1, fun g hg hg' => dv g k (hU.2 g hg (leH hg'))⟩) ty inv PQ l hlO
  obtain ⟨P', Q', c, A0', PQ', phi', A0'fix, rel', act', P'y, A0'y⟩ := SemistableDeformationLift.exists_lift_periodMatrix_frobenius hE hC hI hF hKH th nJ a1
    invn PQn dern (A0 := x.δ.A0.val) (by rw [← xP]; exact x.δ.phi)
  obtain ⟨Y, γ', M', Yfix, Yy, γ'eq, lat'⟩ := GaloisFixedLift.liftG hE hK₂ leH hE' th nJ l hl PQ' act' γℓ x.δ.M gfix
    (by rw [P'y, ← xP, ← xγ]; exact x.δ.lat)
  have Jo_o : (J.map (Int.castRingHom (BmaxPlusWithCoefficients p (OE E)))).map (mx o).B = J.map (Int.castRingHom (BmaxPlusWithCoefficients p C)) :=
    Matrix.ext fun i j => by simp
  have Jo_id : (J.map (Int.castRingHom (BmaxPlusWithCoefficients p (OE E)))).map (mx (AlgHom.id ℤ_[p] (OE E))).B =
      J.map (Int.castRingHom (BmaxPlusWithCoefficients p (OE E))) := Matrix.ext fun i j => coeffMap_id_apply _
  have JfO : (J.map (Int.castRingHom (BmaxPlusWithCoefficients p (OE E)))).map (fB (OE E)) = J.map (Int.castRingHom (BmaxPlusWithCoefficients p (OE E))) :=
    Matrix.ext fun i j => by simp
  have JfC : (J.map (Int.castRingHom (BmaxPlusWithCoefficients p C))).map (fB C) = J.map (Int.castRingHom (BmaxPlusWithCoefficients p C)) :=
    Matrix.ext fun i j => by simp
  rw [JfC] at rel'
  have r0 := x.gal.mon.rel
  rw [xN, JfO] at r0
  have r1 := congrArg (·.map (mx o).B) r0
  simp only [Matrix.map_mul, CoefficientMapCompatibility.map_smul', map_natCast, Jo_o] at r1
  have hmatrixInvFixed : ∀ g ∈ KH.fixingSubgroup, (x.δ.A0⁻¹).val.map (gB _ g) = (x.δ.A0⁻¹).val := fun g hg => by
    have hm : map (gB (OE E) g) x.δ.A0 = x.δ.A0 := Units.ext (hmatrixFixed g hg)
    rw [show (x.δ.A0⁻¹).val.map (gB _ g) = (map (gB (OE E) g) x.δ.A0)⁻¹.val by rw [← map_inv]; rfl, hm]
  have hmapInvEq : (map (mx o).B x.δ.A0)⁻¹.val = (x.δ.A0⁻¹).val.map (mx o).B := by rw [← map_inv]; rfl
  have e4 : (map (mx o).B x.δ.A0)⁻¹.val * J.map (Int.castRingHom (BmaxPlusWithCoefficients p C)) =
      (p : BmaxPlusWithCoefficients p C) • (J.map (Int.castRingHom (BmaxPlusWithCoefficients p C)) * (map (mx o).B x.δ.A0)⁻¹.val) := by
    calc (map (mx o).B x.δ.A0)⁻¹.val * J.map (Int.castRingHom (BmaxPlusWithCoefficients p C))
        = (map (mx o).B x.δ.A0)⁻¹.val * (J.map (Int.castRingHom (BmaxPlusWithCoefficients p C)) * (map (mx o).B x.δ.A0).val) *
            (map (mx o).B x.δ.A0)⁻¹.val := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = _ := by
          rw [show (map (mx o).B x.δ.A0).val = x.δ.A0.val.map (mx o).B from rfl, r1, Matrix.mul_smul,
            Matrix.smul_mul, ← Matrix.mul_assoc, show x.δ.A0.val.map (mx o).B = (map (mx o).B x.δ.A0).val from rfl,
            Units.inv_mul, Matrix.one_mul]
  have hc : (A0'.val * (map (mx o).B x.δ.A0)⁻¹.val - 1) * J.map (Int.castRingHom (BmaxPlusWithCoefficients p C)) =
      J.map (Int.castRingHom (BmaxPlusWithCoefficients p C)) * (A0'.val * (map (mx o).B x.δ.A0)⁻¹.val - 1) := by
    have : A0'.val * (map (mx o).B x.δ.A0)⁻¹.val * J.map (Int.castRingHom (BmaxPlusWithCoefficients p C)) =
        J.map (Int.castRingHom (BmaxPlusWithCoefficients p C)) * (A0'.val * (map (mx o).B x.δ.A0)⁻¹.val) := by
      calc A0'.val * (map (mx o).B x.δ.A0)⁻¹.val * J.map (Int.castRingHom (BmaxPlusWithCoefficients p C))
          = A0'.val * ((map (mx o).B x.δ.A0)⁻¹.val * J.map (Int.castRingHom (BmaxPlusWithCoefficients p C))) := Matrix.mul_assoc _ _ _
        _ = ((p : BmaxPlusWithCoefficients p C) • (A0'.val * J.map (Int.castRingHom (BmaxPlusWithCoefficients p C)))) * (map (mx o).B x.δ.A0)⁻¹.val := by
          rw [e4, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = _ := by rw [← rel', Matrix.mul_assoc]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, this]
  obtain ⟨w₁, obj604, obj603, obj605⟩ := exists_fixed_commuting_coordinates (X := periodRingTensor F) (X' := periodRingTensor F') (J := J) (H := (KH.fixingSubgroup : Set (Γ p)))
    (mrB F F' y) (mrB F' F o) (A0'.val * (map (mx o).B x.δ.A0)⁻¹.val - 1) (by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, A0'y, sub_eq_zero,
        ← map_inv, ← x.δ.A0.mul_inv]
      congr 1; ext i j; exact b1 _) (fun g hg => by
      show (A0'.val * (map (mx o).B x.δ.A0)⁻¹.val - 1).map (gB C g) = _
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, A0'fix g hg, hmapInvEq,
        CoefficientMapCompatibility.map_fix o (hmatrixInvFixed g hg)]) hc
  obtain ⟨w, wfix, -, wsum⟩ := exists_fixed_commuting_coordinates (X := deRhamPlusTensor cC F) (X' := deRhamPlusTensor hO F') (J := (0 : Matrix (Fin n) (Fin n) ℤ))
    (H := (KH.fixingSubgroup : Set (Γ p))) (mrD cC hO F F' y) (mrD hO cC F' F o) (Y - 1)
    (by rw [Matrix.map_sub _ (map_sub _), Yy, Matrix.map_one _ (map_zero _) (map_one _), sub_self]) (fun g hg => by
      show (Y - 1).map (gD C g) = Y - 1
      rw [Matrix.map_sub _ (map_sub _), Yfix g hg, Matrix.map_one _ (map_zero _) (map_one _)]) (by simp)
  have e1C : expSmulIntMatrix J (-(jD p C l)) * expSmulIntMatrix J (jD p C l) = 1 := by simpa using expSmulIntMatrix_mul_neg hE cC nJ (-(jD p C l))
  have eo : ∀ s, (expSmulIntMatrix J s).map (xD o) = expSmulIntMatrix J (xD o s) := expSmulIntMatrix_map hE hO nJ (xD o)
  have hexpConjSum : expSmulIntMatrix J (-(jD p C l)) * Y * expSmulIntMatrix J (jD p C l) - 1 = ∑ i, coeffAinfToBdRPlus p C (aR p C (e i - o (y (e i)))) •
      (expSmulIntMatrix J (-(jD p (OE E) l)) * w i * expSmulIntMatrix J (jD p (OE E) l)).map (xD o) := by
    have e5 : expSmulIntMatrix J (-(jD p C l)) * Y * expSmulIntMatrix J (jD p C l) - 1 = expSmulIntMatrix J (-(jD p C l)) * (Y - 1) * expSmulIntMatrix J (jD p C l) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, e1C]
    rw [e5, wsum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.map_mul, Matrix.map_mul, eo, eo, map_neg, xD_jD_eq_jD]
    rfl
  let δ' : Dat x.lam o := ⟨P', Q', c, PQ', A0', phi',
    fun i j => ⟨_, KH.fixingSubgroup_isOpen, fun g hg => congrFun (congrFun (A0'fix g hg) i) j⟩, γ', M', lat'⟩
  refine ⟨x, δ', _, 0, fun i => e i - o (y (e i)), w₁, fun i => expSmulIntMatrix J (-(jD p (OE E) l)) * w i * expSmulIntMatrix J (jD p (OE E) l),
    A0'.val * (map (mx o).B x.δ.A0)⁻¹.val - 1, expSmulIntMatrix J (-(jD p C l)) * Y * expSmulIntMatrix J (jD p C l) - 1, ⟨?_, ?_⟩, ?_,
    fun g hg => ?_, fun i => by simp [yo], fun i => ⟨fun g hg => obj604 i g hg, ?_, fun g hg => ?_⟩,
    by rw [pow_zero, one_smul]; exact obj605, by rw [pow_zero, one_smul]; exact hexpConjSum⟩
  · show A0'.val = (1 + (A0'.val * (map (mx o).B x.δ.A0)⁻¹.val - 1)) * x.δ.A0.val.map (mx o).B
    rw [add_sub_cancel]; exact ((map (mx o).B x.δ.A0).inv_mul_cancel_right _).symm
  · show γ'.val = (1 + (expSmulIntMatrix J (-(jD p C l)) * Y * expSmulIntMatrix J (jD p C l) - 1)) * x.δ.γ.val.map (xD o)
    rw [add_sub_cancel, γ'eq, xγ]
  · show P'.map (mx y).B = _
    rw [P'y, xP]
  · rw [xN, Jo_o]; exact act' g hg
  · rw [xN, Jo_id]; exact obj603 i
  · rw [xN, Jo_id]; exact eqv2 hE hO nJ hlO (wfix i g hg)
end SemistableCompatibility
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PadicHodge

namespace SemistableCompatibility
namespace WeilDeligneEmbeddingTransport
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {P : Ideal Zb} {k : Fld} {j j' : Qb →+* Qp p}

theorem wd_conj (h : Ind j P) (h' : Ind j' P) [FiniteDimensional ℚ k] (σ : Rep n (Ol p)) :
    ∀ r N, IsWeilDeligneRepOf (localGaloisComap j k P) (localPullbackRep j σ) r N → ∃ r', IsWeilDeligneRepOf (localGaloisComap j' k P) (localPullbackRep j' σ) r' N := by
  intro r N w
  obtain ⟨γ, e⟩ := exists_gal h.max h h'
  obtain ⟨-, -, -, -, d⟩ := (local_admissibility_laws p).res n (localGaloisComap j k P) (localGaloisComap j' k P) (localPullbackRep j σ) (localPullbackRep j' σ) 1 γ
    (isOpen_localGaloisSubgroup h' k) (fun g => (mem_localSubgroup_iff_conj_mem h h' e g).1) fun g _ => by
      rw [localPullbackRep, localPullbackRep, res_conj e]; simp
  exact ⟨_, d r N w⟩

end WeilDeligneEmbeddingTransport

open WeilDeligneEmbeddingTransport in
theorem boxSj (hN : ∀ (p : ℕ) [Fact p.Prime], T.SemistableRepLaws p) : T.SemistableBoxAtEmbedding := by
  intro p n _ k P j σ lo hi J a hj hr
  have : FiniteDimensional ℚ k := a.1
  refine ⟨⟨fun b => ⟨b.1.2 j hj, fun γ i hi => ?_⟩, fun b => ?_⟩, ⟨fun l => l j hj, fun l j' hj' => ?_⟩,
    ⟨fun l => l j hj, fun l j' hj' => ?_⟩⟩
  · obtain ⟨M, c, w⟩ := b.2
    have ht := deRhamWithHodgeTateWeights.ht c hj γ i
    have hm : i ∈ M ((γ : Qp p →+* Qp p).comp j) := by
      rw [← Multiset.count_ne_zero, ht]; exact hi
    exact w _ (Ind.gal hj γ) i hm
  · have s : ∀ j', Ind j' P → SSt (localGaloisComap j' k P) (localPullbackRep j' σ) := fun j' hj' =>
      (local_properties_change_embedding (local_admissibility_laws p) hj hj' σ).2.1 b.1
    obtain ⟨M, c⟩ := exists_deRham_weights (local_admissibility_laws p) a fun j' hj' => (hN p).dR _ _ _ (s j' hj')
    refine ⟨⟨⟨a.1, a.2.1, a.2.2, hr⟩, s⟩, M, c, fun j' hj' x hx => ?_⟩
    obtain ⟨γ, e⟩ := exists_gal a.2.1 hj hj'
    obtain rfl : (γ : Qp p →+* Qp p).comp j = j' := RingHom.ext e
    have ht := deRhamWithHodgeTateWeights.ht c hj γ x
    exact b.2 γ x (by rw [← ht, Multiset.count_ne_zero]; exact hx)
  · obtain ⟨r, N, w, hl⟩ := l
    obtain ⟨r', w'⟩ := wd_conj hj hj' σ r N w
    exact ⟨r', N, w', hl⟩
  · obtain ⟨r, w⟩ := l
    exact wd_conj hj hj' σ r _ w

end SemistableCompatibility
end
