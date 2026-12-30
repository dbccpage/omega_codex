import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenTraceBound
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.Statement
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Minors.OrthogonalIdempotentBasis
section

open scoped TensorProduct Matrix Classical
open PadicHodge Polynomial

namespace SemistableCompatibility
noncomputable section
section loc
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def weightSpace₃ (ι : Qp p ≃+* ℂ) (Φ : Matrix (Fin n) (Fin n) (Qp p)) (c : ℝ) : Submodule (Qp p) (Fin n → Qp p) :=
  ⨆ α ∈ {α : Qp p | ‖ι α‖ ^ 2 = c}, Module.End.maxGenEigenspace (Matrix.toLin' Φ) α
def PurePair (ι : Qp p ≃+* ℂ) (q : ℝ) (w : ℤ) (Φ N : Matrix (Fin n) (Fin n) (Qp p)) : Prop :=
  (⨆ i : ℤ, weightSpace₃ ι Φ (q ^ (w + i))) = ⊤ ∧
    ∀ i : ℕ, Set.BijOn (fun x => (N ^ i) *ᵥ x) (weightSpace₃ ι Φ (q ^ (w + i))) (weightSpace₃ ι Φ (q ^ (w - i)))
def IsWeilDelignePure (ι : Qp p ≃+* ℂ) (w : ℤ) (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop :=
  ∃ r N, IsWeilDeligneRepOf H ρ r N ∧ ∀ g ∈ H, ∀ f : ℕ, 0 < f → Deg g 0 f → PurePair ι ((p : ℝ) ^ f) w (r g) N
def IsWeilDelignePureZeroMonodromy (ι : Qp p ≃+* ℂ) (w : ℤ) (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop :=
  ∃ r, IsWeilDeligneRepOf H ρ r 0 ∧ ∀ g ∈ H, ∀ f : ℕ, 0 < f → Deg g 0 f →
    ∀ α, (r g).charpoly.IsRoot α → ‖ι α‖ ^ 2 = ((p : ℝ) ^ f) ^ w
def jordanBlock₂ (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => if j.val = i.val + 1 then 1 else 0
def IsBlk {I : Type} {N d : ℕ} (H : Set (Γ p)) (e : Fin N ≃ I × Fin d) (ρ : I → LRep p d) (τ : LRep p N) : Prop :=
  ∀ g ∈ H, ∀ s t, (τ g).val s t = if (e s).1 = (e t).1 then (ρ (e s).1 g).val (e s).2 (e t).2 else 0
namespace T
variable (p)
structure PurityLaws : Prop where
  gen : ∀ ι w n (H H' : Subgroup (Γ p)) (ρ : LRep p n), IsWeilDelignePure ι w H ρ → H' ≤ H → IsOpen (H' : Set (Γ p)) → IsWeilDeligneGeneric H' ρ
  res : ∀ ι w n (H H' : Subgroup (Γ p)) (ρ ρ' : LRep p n) (Y : GL (Fin n) (Qp p)) (s : Γ p),
    IsOpen (H' : Set (Γ p)) → (∀ g ∈ H', s⁻¹ * g * s ∈ H) → (∀ g ∈ H', ρ' g = Y * ρ (s⁻¹ * g * s) * Y⁻¹) →
    (IsWeilDelignePure ι w H ρ → IsWeilDelignePure ι w H' ρ') ∧ (IsWeilDelignePureZeroMonodromy ι w H ρ → IsWeilDelignePureZeroMonodromy ι w H' ρ') ∧ ∀ J, TyL J H ρ → TyL J H' ρ'
  of0 : ∀ ι w n (H : Subgroup (Γ p)) (ρ : LRep p n), IsWeilDelignePureZeroMonodromy ι w H ρ → IsWeilDelignePure ι w H ρ
  tens : ∀ ι w w' n n' (H : Subgroup (Γ p)) (ρ : LRep p n) (ρ' : LRep p n') τ, IsTensorOn H ρ ρ' τ →
    (IsWeilDelignePure ι w H ρ → IsWeilDelignePureZeroMonodromy ι w' H ρ' → IsWeilDelignePure ι (w + w') H τ) ∧
    (IsWeilDelignePureZeroMonodromy ι w H ρ → IsWeilDelignePure ι w' H ρ' → IsWeilDelignePure ι (w + w') H τ) ∧
    (IsWeilDelignePureZeroMonodromy ι w H ρ → IsWeilDelignePureZeroMonodromy ι w' H ρ' → IsWeilDelignePureZeroMonodromy ι (w + w') H τ)
  dual : ∀ ι w n (H : Subgroup (Γ p)) (ρ τ : LRep p n) (e : ℤ),
    (∀ g ∈ H, (τ g).val = ((epsL g ^ (-e) : (Qp p)ˣ) : Qp p) • (ρ g)⁻¹.valᵀ) →
    (IsWeilDelignePure ι w H ρ → IsWeilDelignePure ι (2 * e - w) H τ) ∧ (IsWeilDelignePureZeroMonodromy ι w H ρ → IsWeilDelignePureZeroMonodromy ι (2 * e - w) H τ) ∧
    ∀ J, TyL J H ρ → TyL J H τ
  two : ∀ ι w (H : Subgroup (Γ p)) (ρ : LRep p 2) r N (f₀ : ℕ) (g₀ : Γ p), IsWeilDeligneRepOf H ρ r N → N ≠ 0 →
    (∀ g ∈ H, Deg g 0 0 → r g = 1) → g₀ ∈ H → 0 < f₀ → Deg g₀ 0 f₀ →
    ‖ι (r g₀).det‖ = ((p : ℝ) ^ f₀) ^ w → IsWeilDelignePure ι w H ρ ∧ TyL (jordanBlock₂ 2) H ρ
def FiniteDirectSumLaws : Prop := ∀ (I : Type) [Fintype I] (N d : ℕ) (H : Subgroup (Γ p)) (e : Fin N ≃ I × Fin d)
  (ρ : I → LRep p d) (τ : LRep p N), IsOpen (H : Set (Γ p)) → IsBlk H e ρ τ →
  ((∀ i, SSt H (ρ i)) → SSt H τ) ∧ ((∀ i, Crys H (ρ i)) → Crys H τ) ∧ ((∀ i, DeR H (ρ i)) → DeR H τ ∧
    ∀ γ (M : I → Multiset ℤ), (∀ i, HasHT H (ρ i) γ (M i)) → HasHT H τ γ (∑ i, M i)) ∧
  (∀ ι w, (∀ i, IsWeilDelignePure ι w H (ρ i)) → IsWeilDelignePure ι w H τ) ∧ (∀ ι w, (∀ i, IsWeilDelignePureZeroMonodromy ι w H (ρ i)) → IsWeilDelignePureZeroMonodromy ι w H τ) ∧
  ∀ J : I → Matrix (Fin d) (Fin d) ℤ, (∀ i, TyL (J i) H (ρ i)) →
    ∃ J', TyL J' H τ ∧ ∀ k, rkJ J' k = ∑ i, rkJ (J i) k
def SymL : Prop := ∀ (k : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p 2) (S : LRep p (k + 1)),
  (∀ g ∈ H, (S g).val = DeRhamReciprocity.F.symMat k (ρ g).val) →
  (SSt H ρ → SSt H S) ∧ (Crys H ρ → Crys H S) ∧
  (DeR H ρ → DeR H S ∧ ∀ γ a b, HasHT H ρ γ {a, b} → HasHT H S γ (DeRhamReciprocity.F.symPowerWeights k a b)) ∧
  (∀ ι w, IsWeilDelignePure ι w H ρ → IsWeilDelignePure ι (k * w) H S) ∧ (∀ ι w, IsWeilDelignePureZeroMonodromy ι w H ρ → IsWeilDelignePureZeroMonodromy ι (k * w) H S) ∧
  (TyL (jordanBlock₂ 2) H ρ → TyL (jordanBlock₂ (k + 1)) H S) ∧
  ∀ r N, IsWeilDeligneRepOf H ρ r N → ∃ N', IsWeilDeligneRepOf H S (fun g => DeRhamReciprocity.F.symMat k (r g)) N'
end T
end loc

section glob
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open AutomorphicRepresentationsGL (Cusp)
variable {p n : ℕ} [Fact p.Prime]
def semistableBox (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) : FramedDeformation.LocalRepCondition l m := fun k P σ => IsSemistableWeightsInRange m lo hi k P σ
def DrW (K : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
  PadicHodge.D.dR n p K P r μ
def RelAtS (ι : Ql p ≃+* ℂ) (P : Ideal Zb) (R' R : Rep n (Ol p)) : Prop := ∀ j : Qb →+* Ql p, PadicHodge.Ind j P →
  ∃ (J : Matrix (Fin n) (Fin n) ℤ) (H : Subgroup (Γ p)) (w : ℤ), SSt H (localPullbackRep j R') ∧ TyL J H (localPullbackRep j R') ∧
    IsWeilDelignePure ι w H (localPullbackRep j R') ∧ OrbitConnected J (localPullbackRep j R') (localPullbackRep j R)
def locSt : DeRhamReciprocity.LocalTheoryOverP := ⟨fun _ _ _ K μ r => DrW K μ r,
  fun p _ _ ι _ r' r => ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → RelAtS ι P r' r, False⟩
namespace T
def SemistableLocalLaws : Prop := ∀ (p : ℕ) [Fact p.Prime], SemistableRepLaws p ∧ WeilDeligneLaws p ∧ OrbitConnectedBasicLaws p ∧ PurityLaws p ∧ FiniteDirectSumLaws p ∧ SymL p ∧ PhiModuleTheory.X.Mono p
def SphericalCrystallinePure : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (π : Cusp K (Fin n)), 0 < n → Fd K → DeRhamReciprocity.Aut K ι e μ r π → Irr (Gal K) (gen r) →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Sph π P → ∀ j, PadicHodge.Ind j P →
    ∃ H ≤ localGaloisComap j K P, IsWeilDelignePureZeroMonodromy ι e H (localPullbackRep j r)
def SemistableBoxLimit : Prop := ∀ (l m : ℕ) [Fact l.Prime] (lo hi : ℤ), lo ≤ hi → (semistableBox l m lo hi).Lim
def AutS : Prop := ∀ (l m : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ)
  (lo hi : ℤ), 1 < m → AutomorphyLifting.IsDefiniteUnitaryBaseField l m L → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → m ≤ PerfectRingCohomology.deg l L P) →
  (∀ φ i, lo ≤ wt φ i ∧ wt φ i + m ≤ hi) → (semistableBox l m lo hi).Aut True L ι wt
def SemistableLinksAtP : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L : Fld) (a : G → Ql l) (ι : Ql l ≃+* ℂ)
  (r r' : G → FramedDeformation.BlockMatrix₃ m (Ql l)) (R R' S S' : Rep m (Ol l)) (lo hi : ℤ), Fd L → 0 < m → lo ≤ hi →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P) →
  FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r → FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r' → FramedDeformation.Ext L r R → FramedDeformation.Ext L r' R' →
  (∀ g ∈ Gal L, (r g).toBlocks₂₂ = (gen S g).val ∧ (r' g).toBlocks₂₂ = (gen S' g).val) →
  IsRep (Gal L) R → IsRep (Gal L) R' → IsRep (Gal L) S → IsRep (Gal L) S' →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → RelAtS ι P R' R ∧ IsSemistableWeightsInRange m lo hi L P R' ∧
    (¬ pol → RelAtS ι P S' S ∧ IsSemistableWeightsInRange m lo hi L P S')) →
  ∃ tp : Fld → ℕ, FramedDeformation.LocalConditionAtPrime pol L a r r' (if pol then (semistableBox l m lo hi).up else (semistableBox l m lo hi).up2) tp ∧
    ∀ L', FieldTower₃ L L' → Fd L' →
      tp L' ≤ Module.finrank ℚ (kp L') * (if pol then m * (m - 1) / 2 else m * (m - 1)) ∧
      (Module.finrank ℚ (kp L') * (if pol then m * (m - 1) / 2 else m * (m - 1)) ≤ tp L' → FramedDeformation.RegAt L' R')
def LawsOf : Prop := SemistableLocalLaws → SphericalCrystallinePure → locSt.Laws
def LiftOf : Prop := DeRhamReciprocity.SharedTransferHypotheses → SemistableLocalLaws → AutomorphyLifting.T.PotentiallyIwahoriLevel → AutomorphyLifting.T.BfF → FramedDeformation.T.PZeroC → SemistableBoxLimit → AutS → SemistableLinksAtP →
  DeRhamReciprocity.AutomorphyLiftingStatement₂ locSt True False
end T
end glob
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def RelAtN {m : ℕ} (P : Ideal Zb) (R R' : Rep m (Ol p)) : Prop :=
  ∃ (j : Qb →+* Ql p) (J : Matrix (Fin m) (Fin m) ℤ), PadicHodge.Ind j P ∧ OrbitConnected J (PadicHodge.localPullbackRep j R') (PadicHodge.localPullbackRep j R)
namespace T
def FamSt : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (lo hi : ℤ) (W : Type) [Fintype W] (k₀ : Fld)
  (P : W → Ideal Zb) (r' r : W → Rep m (Ol p)), lo ≤ hi →
  (∀ w, IsRep (loc k₀ (P w)) (r w) ∧ IsSemistableWeightsInRange m lo hi k₀ (P w) (r' w) ∧ LocalLiftingRing.At p k₀ (P w) ∧
    IsRep (loc k₀ (P w)) (r' w) ∧ RelAtN (P w) (r w) (r' w)) → (semistableBox p m lo hi).Fam P r' r
end T
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
section data
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {lam : Sg E → Fin n → ℕ}
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] {o : OE E →ₐ[ℤ_[p]] A}
def IsKummerExpEquivariant (δ : Dat lam o) (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (H : Subgroup (Γ p))
    (ρ : Γ p → GL (Fin n) A) : Prop :=
  ∀ g ∈ H, (ρ g).val.map (aB A) * δ.P.map (gB A g) = δ.P * rexp N g
end data
variable {p : ℕ} [Fact p.Prime]
structure MonodromyPointDatum (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n : ℕ) (H : Subgroup (Γ p))
    (ρ : Γ p → GL (Fin n) (OE E)) where
  lam : Sg E → Fin n → ℕ
  δ : Dat lam (AlgHom.id ℤ_[p] (OE E))
  N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))
  N₀ : Subgroup (Γ p)
  le : N₀ ≤ H
  nor : ∀ g ∈ H, ∀ x ∈ N₀, g * x * g⁻¹ ∈ N₀
  gal : GalN δ N N₀ ρ
  hom : BreuilKisin.Hom H ρ
  act : IsKummerExpEquivariant δ N H ρ
  fixN : ∀ g ∈ H, N.map (gB _ g) = N
section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) (OE E)}
structure IsEquivariantCommutingMonodromy (x : MonodromyPointDatum E n H ρ) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A)
    (η₁ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (η₂ : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) : Prop where
  e1 : ∀ g ∈ H, η₁.map (gB A g) = η₁
  c1 : η₁ * x.N.map (mx o).B = x.N.map (mx o).B * η₁
  e2 : ∀ g ∈ H, (rexp (x.N.map (mx o).B) g).map (iota p A) * η₂.map (gD A g) =
    η₂ * (rexp (x.N.map (mx o).B) g).map (iota p A)
structure IsDatumDeformation (x : MonodromyPointDatum E n H ρ) {A : Type} [CommRing A] [Algebra ℤ_[p] A] {o : OE E →ₐ[ℤ_[p]] A}
    (η₁ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (η₂ : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) (δ' : Dat x.lam o) : Prop where
  A0 : δ'.A0.val = (1 + η₁) * x.δ.A0.val.map (mx o).B
  γ : δ'.γ.val = (1 + η₂) * x.δ.γ.val.map (xD o)
end
def HasSemistableTypeOf {n : ℕ} (H : Subgroup (Γ p)) (x y : LRep p n) : Prop :=
  SSt H y ∧ DeR H y ∧ (∀ γ M, HasHT H x γ M → HasHT H y γ M) ∧ ∀ J, TyL J H x → TyL J H y
def FormallySmoothAtQuotient {E : LocalLiftingRing.Cf p} (A : Type) [CommRing A] [Algebra (LocalLiftingRing.OE E) A] (I : Ideal A)
    (x : A →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) : Prop :=
  ∀ (B C : Type) [CommRing B] [Algebra E B] [CommRing C] [Algebra E C], LiftingRingComputation.IsArtinLocalAlgebra E B → LiftingRingComputation.IsArtinLocalAlgebra E C →
    ∀ φ : B →ₐ[E] C, Function.Surjective φ → ∀ f : A →+* C, I ≤ RingHom.ker f →
    (∀ o : LocalLiftingRing.OE E, f (algebraMap _ A o) = algebraMap E C ⟨o, o.2.1⟩) →
    (∀ (π : C →ₐ[E] E) a, ((π (f a) : E) : AutomorphyLiftingStatement.Ql p) = ((x a : LocalLiftingRing.OE E) : AutomorphyLiftingStatement.Ql p)) →
    ∃ f' : A →+* B, I ≤ RingHom.ker f' ∧ (∀ o : LocalLiftingRing.OE E, f' (algebraMap _ A o) = algebraMap E B ⟨o, o.2.1⟩) ∧
      (φ : B →+* C).comp f' = f

namespace T
variable (p)
def NilIdealJordanLifting : Prop := ∀ (T : Type) [CommRing T] [Algebra ℚ T] (n : ℕ) (I : Ideal T)
  (J : Matrix (Fin n) (Fin n) ℤ) (N : Matrix (Fin n) (Fin n) T), (∀ t ∈ I, IsNilpotent t) → IsNilpotent J →
  (∀ i j, N i j - J.map (Int.castRingHom T) i j ∈ I) → RkLe J N →
  ∃ u : GL (Fin n) T, (∀ i j, (u.val - 1) i j ∈ I) ∧ N * u.val = u.val * J.map (Int.castRingHom T)
def MonodromyJordanConjugacy : Prop := ∀ (E K : PadicCoeffField p) (n : ℕ) (J : Matrix (Fin n) (Fin n) ℤ) (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))),
  FiniteDimensional ℚ_[p] E → FiniteDimensional ℚ_[p] K → IsNilpotent J → (∀ i j, N i j ∈ K0 (OE E) K) → TyN J N →
  ∃ u : GL (Fin n) (BmaxPlusWithCoefficients p (OE E)), (∀ i j, u.val i j ∈ K0 (OE E) K ∧ u⁻¹.val i j ∈ K0 (OE E) K) ∧
    N * u.val = u.val * J.map (Int.castRingHom _)
def MinorVanishingMulStable : Prop := ∀ (R : Type) [CommRing R] (n k : ℕ) (X Y Z : Matrix (Fin n) (Fin n) R),
  (∀ r c : Fin k → Fin n, (X.submatrix r c).det = 0) → ∀ r c : Fin k → Fin n, ((Y * X * Z).submatrix r c).det = 0
def FixedMonodromyDeformationAdmissible : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n : ℕ) (H : Subgroup (Γ p)) ρ
  (x : MonodromyPointDatum E n H ρ), IsOpen (H : Set (Γ p)) → ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A]
    (o : OE E →ₐ[ℤ_[p]] A), Coef p A → ∃ κ m : ℕ, ∀ η₁ η₂, IsEquivariantCommutingMonodromy x o η₁ η₂ → (∀ i j, IsPowMultipleOfAmax p A m (η₁ i j)) →
    (∀ i j, IsSmallInDeRham p A κ m (η₂ i j)) → ∃ (δ' : Dat x.lam o) (ρ' : Γ p → GL (Fin n) A),
      IsDatumDeformation x η₁ η₂ δ' ∧ IsKummerExpEquivariant δ' (x.N.map (mx o).B) H ρ' ∧ BreuilKisin.Hom H ρ' ∧ GalN δ' (x.N.map (mx o).B) x.N₀ ρ' ∧
      (∀ g ∈ H, ∀ i j, (p : A) ∣ (ρ' g).val i j - o ((ρ g).val i j)) ∧
      ∀ y : A →ₐ[ℤ_[p]] OE E, y.comp o = AlgHom.id _ _ → η₁.map (mx y).B = 0 → η₂.map (xD y) = 0 →
        ∃ c : Matrix (Fin n) (Fin n) (OE E), δ'.P.map (mx y).B = (1 + (p : OE E) • c).map (aB _) * x.δ.P
def FixedMonodromyFamilyPoints : Prop := ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (le : E ≤ E') (n : ℕ)
  (H : Subgroup (Γ p)) ρ (x : MonodromyPointDatum E n H ρ) (δ' : Dat x.lam (inc le)) (ρ' : Γ p → GL (Fin n) (OE E')),
  IsOpen (H : Set (Γ p)) → FiniteDimensional ℚ_[p] E' → IsKummerExpEquivariant δ' (x.N.map (mx (inc le)).B) H ρ' →
  BreuilKisin.Hom H ρ' → GalN δ' (x.N.map (mx (inc le)).B) x.N₀ ρ' → IsRepL H (toL ρ') ∧ HasSemistableTypeOf H (toL ρ) (toL ρ')
def SemistableDeformationLiftsToDatum : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n h : ℕ) (H N₀ : Subgroup (Γ p))
  (C : Type) [CommRing C] [Algebra ℤ_[p] C] (o : OE E →ₐ[ℤ_[p]] C) (y : C →ₐ[ℤ_[p]] OE E)
  (ρ : Γ p → GL (Fin n) C) (J : Matrix (Fin n) (Fin n) ℤ), IsOpen (H : Set (Γ p)) →
  IsOpen (N₀ : Set (Γ p)) → N₀ ≤ H → Thick o y → BreuilKisin.Hom H ρ → BreuilKisin.IsPadicContinuousAtOne H ρ → IsSpannedByInvariantsMonodromyLe J H ρ h →
  IsSemistableBoundedWeights H (psh y.toRingHom ρ) h → TyL J H (toL (psh y.toRingHom ρ)) →
  ∃ (x : MonodromyPointDatum E n H (psh y.toRingHom ρ)) (δ' : Dat x.lam o) (m a : ℕ) (c : Fin m → C)
    (w₁ : Fin m → Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)))
    (w₂ : Fin m → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E))) (η₁ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p C))
    (η₂ : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p C)), IsDatumDeformation x η₁ η₂ δ' ∧ δ'.P.map (mx y).B = x.δ.P ∧
    IsKummerExpEquivariant δ' (x.N.map (mx o).B) H ρ ∧ (∀ i, y (c i) = 0) ∧
    (∀ i, IsEquivariantCommutingMonodromy x (AlgHom.id _ _) (w₁ i) (w₂ i)) ∧
    (p : BmaxPlusWithCoefficients p C) ^ a • η₁ = ∑ i, aB (p := p) C (c i) • (w₁ i).map (mx o).B ∧
    (p : BdRPlusWithCoefficients p C) ^ a • η₂ = ∑ i, coeffAinfToBdRPlus p C (aR p C (c i)) • (w₂ i).map (xD o)
def BoundedMonodromyLocalStructure : Prop := ∀ (E : PadicCoeffField p) (n h : ℕ) (H N₀ : Subgroup (Γ p))
  (C : Type) [CommRing C] [Algebra ℤ_[p] C] (o : OE E →ₐ[ℤ_[p]] C) (y : C →ₐ[ℤ_[p]] OE E)
  (ρ : Γ p → GL (Fin n) C) (J : Matrix (Fin n) (Fin n) ℤ), FiniteDimensional ℚ_[p] E →
  IsOpen (H : Set (Γ p)) → IsOpen (N₀ : Set (Γ p)) → N₀ ≤ H → Thick o y →
  BreuilKisin.Hom H ρ → BreuilKisin.IsPadicContinuousAtOne H ρ → IsSpannedByInvariantsMonodromyLe J H ρ h → IsSemistableBoundedWeights H (psh y.toRingHom ρ) h →
  TyL J H (toL (psh y.toRingHom ρ)) →
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℤ_[p] A) (oA : OE E →ₐ[ℤ_[p]] A)
    (ρA : Γ p → GL (Fin n) A), Coef p A ∧ BreuilKisin.Hom H ρA ∧ BreuilKisin.IsPadicContinuousAtOne H ρA ∧
    (∀ g ∈ H, ∀ i j, (p : A) ∣ (ρA g).val i j - oA (y ((ρ g).val i j))) ∧
    Sep oA (fun _ x => IsRepL H (toL (psh x.toRingHom ρA)) ∧
      HasSemistableTypeOf H (toL (psh y.toRingHom ρ)) (toL (psh x.toRingHom ρA))) ∧
    ∀ (B C₁ : Type) [CommRing B] [CommRing C₁] (φ : B →+* C₁) (oB : OE E →+* B) (q : C →+* C₁),
      IsUnit (p : B) → Function.Surjective φ → (∀ b, φ b = 0 → IsNilpotent b) →
      φ.comp oB = q.comp o.toRingHom → ∃ F : A →+* B, F.comp oA.toRingHom = oB ∧ Bdd oB F ∧
        ∀ g ∈ H, psh (φ.comp F) ρA g = psh q ρ g
end T
namespace T
open CharactersWithLocalConditions AutomorphyLiftingStatement
def SmJ : Prop := ∀ (n p : ℕ) [Fact p.Prime] (k : Fld) (P : Ideal Zb) (E : LocalLiftingRing.Cf p)
  (ρb : Rep n (kl p)) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (J : Matrix (Fin n) (Fin n) ℤ) (lo hi : ℤ)
  (x : R.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (σ : Rep n (Ol p)), lo ≤ hi → PerfectRingCohomology.UniversalLiftingRingData k P E ρb R ρ →
  LocalLiftingRing.IsPt (loc k P) ρ ((Algebra.ofId (LocalLiftingRing.OE E) (Ql p)).comp x : R.R →+* Ql p) σ →
  IsSemistableWeightsInRange n lo hi k P σ → HasMonodromyTypeAt J k P σ → FormallySmoothAtQuotient R.R (idS R ρ (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P)) x
def UniqueMinimalPrimeOfFormallySmooth : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : LocalLiftingRing.Cf p) (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (I : Ideal A.R)
  (x : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E), FiniteDimensional ℚ_[p] E → I ≤ RingHom.ker x → FormallySmoothAtQuotient A.R I x →
  ∃ 𝔭 ∈ I.minimalPrimes, 𝔭 ≤ RingHom.ker x ∧ ∀ 𝔭' ∈ I.minimalPrimes, 𝔭' ≤ RingHom.ker x → 𝔭' = 𝔭
def JointDilation : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : LocalLiftingRing.Cf p) (ι : Type) [Fintype ι] (R : ι → LocalLiftingRing.CompleteNoetherianLocalAlgebra E)
  (I : ∀ i, Ideal (R i).R) (z : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (c : ℕ), FiniteDimensional ℚ_[p] E →
  (∀ i, I i ≤ RingHom.ker (z i)) → ∃ (D : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ψ : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] D.R),
    (∀ i, ∀ r ∈ I i, ψ i r = 0) ∧ (∀ i r, z i r = 0 → ψ i r ∈ Ideal.span {(p : D.R) ^ c}) ∧
    (∀ y : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] Ql p, (∀ i, I i ≤ RingHom.ker (y i)) →
      (∀ i r, z i r = 0 → ‖y i r‖ ≤ ‖(p : Ql p)‖ ^ (c + 1)) →
      ∃! w : D.R →ₐ[LocalLiftingRing.OE E] Ql p, ∀ i, w.comp (ψ i) = y i) ∧
    (∀ (y : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (w : D.R →ₐ[LocalLiftingRing.OE E] Ql p),
      (∀ i, w.comp (ψ i) = (Algebra.ofId (LocalLiftingRing.OE E) (Ql p)).comp (y i)) →
      ∃ w' : D.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E, w = (Algebra.ofId (LocalLiftingRing.OE E) (Ql p)).comp w') ∧
    (∀ (X : Type) (𝒜 : Subalgebra (Ql p) (X → ℂ_[p])) (w : X → D.R →ₐ[LocalLiftingRing.OE E] Ql p), LocalLiftingRing.Closed 𝒜 →
      (∀ x i r, z i r = 0 → ‖w x (ψ i r)‖ ≤ ‖(p : Ql p)‖ ^ (c + 1)) →
      (∀ i r, (fun x => ((w x (ψ i r) : Ql p) : ℂ_[p])) ∈ 𝒜) →
      ∀ d, (fun x => ((w x d : Ql p) : ℂ_[p])) ∈ 𝒜) ∧
    ∀ w : D.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E, (∀ i, FormallySmoothAtQuotient (R i).R (I i) (w.comp (ψ i))) → FormallySmoothAtQuotient D.R ⊥ w
def LatticeChangeSwissCheeseFamily : Prop := ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) ℤ) (ρ ρ' : LRep p n), AreLatticesInSemistableOfType J ρ ρ' →
  ∃ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) ∧ ∀ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) → U ≤ H →
    ∃ σ σ' : LRep p n, (∀ g ∈ U, σ g = ρ g ∧ σ' g = ρ' g) ∧ AreInIrreducibleFamilyOfType J σ σ'
end T
end
end SemistableCompatibility
end
section

open Matrix

namespace SemistableCompatibility

theorem minorVanishingMulStable_holds : SemistableCompatibility.T.MinorVanishingMulStable := fun _ _ _ _ X Y Z h r c =>
  MinorsOfProduct.minors_mul_right (Y * X) Z (MinorsOfProduct.minors_mul_left X Y h) r c

theorem nilIdealJordanLifting_holds : SemistableCompatibility.T.NilIdealJordanLifting := by
  intro T _ _ n I J N hI hJ hN hR
  obtain ⟨u, hm, hc⟩ := NilIdealJordanConjugacy.exists_conj_of_minors_vanish I hI J N hJ (by
    ext i j
    rw [map_apply, map_apply, Ideal.Quotient.eq.2 (hN i j)]
    simp) hR
  refine ⟨u, fun i j => ?_, hc⟩
  have e := congrFun (congrFun hm i) j
  rw [map_apply] at e
  rw [Matrix.sub_apply, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, e, one_apply, one_apply]
  split_ifs <;> simp

end SemistableCompatibility
end
