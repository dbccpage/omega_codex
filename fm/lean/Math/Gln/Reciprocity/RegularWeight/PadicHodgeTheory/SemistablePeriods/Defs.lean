import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
section

open scoped TensorProduct Matrix Nat
open PadicHodge PadicHodge.Z BreuilKisin Polynomial

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section ring
variable (A : Type) [CommRing A] [Algebra ℤ_[p] A]
def logKummerCocycle (g : Γ p) : BmaxPlusWithCoefficients p A := algebraMap (AmaxWithCoefficients p A) _ (cM p A (logT (kummerCocycle₃ g)))
variable (p) in
abbrev SemistablePeriodRing₂ : Type := (BmaxPlusWithCoefficients p A)[X]
def galoisActionPolynomial (g : Γ p) : SemistablePeriodRing₂ p A →+* SemistablePeriodRing₂ p A := eval₂RingHom (C.comp (gB A g)) (X + C (logKummerCocycle A g))
variable (p) in
def fSp : SemistablePeriodRing₂ p A →+* SemistablePeriodRing₂ p A := eval₂RingHom (C.comp (fB A)) ((p : SemistablePeriodRing₂ p A) * X)
variable (p) in
abbrev coeffToPolynomialPeriods : A →+* SemistablePeriodRing₂ p A := C.comp (aB A)
variable (p) in
abbrev tSp : SemistablePeriodRing₂ p A := C (tB p A)
variable {A} {n : ℕ}
abbrev xSp {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A') : SemistablePeriodRing₂ p A →+* SemistablePeriodRing₂ p A' :=
  mapRingHom (mx x).B
def HasInvariantPeriodColumns (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) A) {d : ℕ}
    (P : Matrix (Fin n) (Fin d) (SemistablePeriodRing₂ p A)) : Prop :=
  ∀ g ∈ H, ((ρ g).val.map (coeffToPolynomialPeriods p A) : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A)) *
    (P.map (galoisActionPolynomial A g) : Matrix (Fin n) (Fin d) (SemistablePeriodRing₂ p A)) = P
def IsSpannedByInvariantPeriods (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) A) (h : ℕ) : Prop :=
  ∃ (d : ℕ) (P : Matrix (Fin n) (Fin d) (SemistablePeriodRing₂ p A)) (Q : Matrix (Fin d) (Fin n) (SemistablePeriodRing₂ p A)),
    HasInvariantPeriodColumns H ρ P ∧ P * Q = tSp p A ^ h • (1 : Matrix (Fin n) (Fin n) _)
def IsSemistableBoundedWeights (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) A) (h : ℕ) : Prop :=
  ∃ P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A),
    HasInvariantPeriodColumns H ρ P ∧ P * Q = tSp p A ^ h • (1 : Matrix (Fin n) (Fin n) _)
end ring

section types
variable {n : ℕ}
def rkJ (J : Matrix (Fin n) (Fin n) ℤ) (i : ℕ) : ℕ := ((J.map (Int.castRingHom ℚ)) ^ i).rank
def RkLe (J : Matrix (Fin n) (Fin n) ℤ) {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ (i : ℕ) (r c : Fin (rkJ J i + 1) → Fin n), ((M ^ i).submatrix r c).det = 0
def nilpotentExp {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  ∑ i ∈ Finset.range (nilpotencyClass M), Ring.inverse ((i ! : ℕ) : R) • M ^ i
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
def IsSpannedByInvariantsMonodromyLe (J : Matrix (Fin n) (Fin n) ℤ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) A) (h : ℕ) : Prop :=
  ∃ (d : ℕ) (P : Matrix (Fin n) (Fin d) (SemistablePeriodRing₂ p A)) (Q : Matrix (Fin d) (Fin n) (SemistablePeriodRing₂ p A)),
    HasInvariantPeriodColumns H ρ P ∧ P * Q = tSp p A ^ h • (1 : Matrix (Fin n) (Fin n) _) ∧
    RkLe J ((P.map fun f => derivative f : Matrix (Fin n) (Fin d) (SemistablePeriodRing₂ p A)) * Q)
def rexp (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (g : Γ p) : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A) :=
  nilpotentExp (logKummerCocycle A g • N)
def TyN (J : Matrix (Fin n) (Fin n) ℤ) (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) : Prop :=
  ∃ u : GL (Fin n) (BmaxPlusWithCoefficients p A), N * u.val = u.val * J.map (Int.castRingHom _)

def SWt (H : Subgroup (Γ p)) (ρ : LRep p n) (S : Set ℤ) : Prop := SSt H ρ ∧ PerfectRingCohomology.Wt H ρ S
def TyL (J : Matrix (Fin n) (Fin n) ℤ) (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop :=
  ∃ r, IsWeilDeligneRepOf H ρ r (J.map (Int.castRingHom _))
def LeL (J : Matrix (Fin n) (Fin n) ℤ) (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop :=
  ∃ r N, IsWeilDeligneRepOf H ρ r N ∧ RkLe J N
def IsWeilDeligneGeneric (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop :=
  ∀ r N, IsWeilDeligneRepOf H ρ r N → ∀ Y : Matrix (Fin n) (Fin n) (Qp p),
    (∀ g ∈ H, ∀ a b, Deg g a b → (p : Qp p) ^ a • (r g * Y) = (p : Qp p) ^ b • (Y * r g)) →
    Y * N = N * Y → Y = 0
def AreLatticesInSemistableOfType (J : Matrix (Fin n) (Fin n) ℤ) (ρ ρ' : LRep p n) : Prop :=
  ∃ (H : Subgroup (Γ p)) (Y : GL (Fin n) (Qp p)),
    SSt H ρ ∧ TyL J H ρ ∧ IsIntegralRepOn H ρ ∧ IsIntegralRepOn H ρ' ∧ ∀ g ∈ H, ρ' g = Y * ρ g * Y⁻¹
def AreInIrreducibleFamilyOfType (J : Matrix (Fin n) (Fin n) ℤ) (ρ ρ' : LRep p n) : Prop :=
  ∃ (H : Subgroup (Γ p)) (Y : Type) (𝒜 : Subalgebra (Qp p) (Y → ℂ_[p])) (r : Y → LRep p n)
    (M : Γ p → Multiset ℤ) (x y : Y), IsDomain 𝒜 ∧
    (∀ f : Y → ℂ_[p], (∀ ε > 0, ∃ a ∈ 𝒜, ∀ x, ‖f x - a x‖ ≤ ε) → f ∈ 𝒜) ∧
    (∀ g ∈ H, ∀ i j, (fun x => (((r x g).val i j : Qp p) : ℂ_[p])) ∈ 𝒜) ∧
    (∀ x, ∀ g ∈ H, ∀ i j, ‖((r x g).val - 1) i j‖ ≤ ‖(p : Qp p)‖) ∧
    (∀ ε > 0, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
      ∀ g ∈ U, g ∈ H → ∀ x i j, ‖((r x g).val - 1) i j‖ ≤ ε) ∧
    (∀ x, SSt H (r x) ∧ TyL J H (r x) ∧ DeR H (r x) ∧ ∀ γ, HasHT H (r x) γ (M γ)) ∧ r x = ρ ∧ r y = ρ'
def OrbitConnected (J : Matrix (Fin n) (Fin n) ℤ) : LRep p n → LRep p n → Prop :=
  Relation.ReflTransGen fun a b => AreLatticesInSemistableOfType J a b ∨ AreInIrreducibleFamilyOfType J a b
end types

section data
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {lam : Sg E → Fin n → ℕ}
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] {o : OE E →ₐ[ℤ_[p]] A}
structure IsMon (δ : Dat lam o) (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) : Prop where
  nil : IsNilpotent N
  sm : ∀ i j, Smooth (fun g => (mσ A g).B) (N i j)
  rel : N * δ.A0.val = (p : BmaxPlusWithCoefficients p A) • (δ.A0.val * N.map (fB A))
def TwFix (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (H : Subgroup (Γ p)) (γ : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) :
    Prop := ∀ g ∈ H, (rexp N g).map (iota p A) * γ.map (gD A g) = γ
structure GalN (δ : Dat lam o) (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (H : Subgroup (Γ p))
    (ρ : Γ p → GL (Fin n) A) : Prop where
  mon : IsMon δ N
  op : IsOpen (H : Set (Γ p))
  hom : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b
  one : ∀ g ∈ H, ∀ i j, (p : A) ∣ ((ρ g).val - 1) i j
  cont : ∀ k : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, g ∈ H → ∀ i j, (p : A) ^ k ∣ ((ρ g).val - 1) i j
  inv : ∀ g ∈ H, (ρ g).val.map (aB A) * δ.P.map (gB A g) = δ.P * rexp N g
  fixN : ∀ g ∈ H, N.map (gB A g) = N
  fixγ : TwFix N H δ.γ.val
  fixE : ∀ g ∈ H, ∀ (σ : Sg E) a, g (σ a) = σ a
def IsAttachedWithMonodromy (J : Matrix (Fin n) (Fin n) ℤ) {E' : PadicCoeffField p} {o : OE E →ₐ[ℤ_[p]] OE E'} (δ : Dat lam o)
    (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E'))) (ρ : LRep p n) : Prop :=
  ∀ κ m, ∃ (δ' : Dat lam o) (H : Subgroup (Γ p)) (ρ' : Γ p → GL (Fin n) (OE E')), δ'.A0 = δ.A0 ∧
    (∀ i j, IsSmallInDeRham p _ κ m ((δ'.γ.val - δ.γ.val) i j)) ∧ GalN δ' N H ρ' ∧ OrbitConnected J ρ (toL ρ')
end data

section glob
open CharactersWithLocalConditions AutomorphyLiftingStatement
variable {n : ℕ}
def IsSemistableWeightsInRange (n : ℕ) (lo hi : ℤ) (k : Fld) (P : Ideal Zb) (σ : Rep n (Ol p)) : Prop :=
  PadicHodge.sst n p k P σ ∧ ∃ M : LocalLiftingRing.HodgeTateWeightFamily p, PadicHodge.deRhamWithHodgeTateWeights n p k P σ M ∧ ∀ j, Ind j P → ∀ x ∈ M j, lo ≤ x ∧ x ≤ hi
def LeAt (J : Matrix (Fin n) (Fin n) ℤ) (k : Fld) (P : Ideal Zb) (σ : Rep n (Ol p)) : Prop :=
  ∀ j, Ind j P → LeL J (localGaloisComap j k P) (localPullbackRep j σ)
def HasMonodromyTypeAt (J : Matrix (Fin n) (Fin n) ℤ) (k : Fld) (P : Ideal Zb) (σ : Rep n (Ol p)) : Prop :=
  ∀ j, Ind j P → TyL J (localGaloisComap j k P) (localPullbackRep j σ)
def GenAt (k : Fld) (P : Ideal Zb) (σ : Rep n (Ol p)) : Prop :=
  ∀ j, Ind j P → IsWeilDeligneGeneric (localGaloisComap j k P) (localPullbackRep j σ)
end glob
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Nat Kronecker
open PadicHodge PadicHodge.Z BreuilKisin Polynomial

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def reindexedKronecker₂ {R : Type} [Mul R] {n n' : ℕ} (M : Matrix (Fin n) (Fin n) R) (M' : Matrix (Fin n') (Fin n') R) :
    Matrix (Fin (n * n')) (Fin (n * n')) R := Matrix.reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ M')
def reindexedBlockSum {R : Type} [Zero R] {n n' : ℕ} (M : Matrix (Fin n) (Fin n) R) (M' : Matrix (Fin n') (Fin n') R) :
    Matrix (Fin (n + n')) (Fin (n + n')) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M 0 0 M')
def IsTensorOn {n n' : ℕ} (H : Set (Γ p)) (ρ : LRep p n) (ρ' : LRep p n') (τ : LRep p (n * n')) : Prop :=
  ∀ g ∈ H, (τ g).val = reindexedKronecker₂ (ρ g).val (ρ' g).val
def IsSum {n n' : ℕ} (H : Set (Γ p)) (ρ : LRep p n) (ρ' : LRep p n') (τ : LRep p (n + n')) : Prop :=
  ∀ g ∈ H, (τ g).val = reindexedBlockSum (ρ g).val (ρ' g).val
def InWeilGroup (g : Γ p) : Prop := ∃ a b, Deg g a b

namespace T
variable (p)
structure NilpotentExpLaws : Prop where
  add : ∀ (R : Type) [CommRing R] (n : ℕ) (M M' : Matrix (Fin n) (Fin n) R), (∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) →
    IsNilpotent M → IsNilpotent M' → Commute M M' → nilpotentExp (M + M') = nilpotentExp M * nilpotentExp M'
  zero : ∀ (R : Type) [CommRing R] (n : ℕ), nilpotentExp (0 : Matrix (Fin n) (Fin n) R) = 1
  sum : ∀ (R : Type) [CommRing R] (n k : ℕ) (M : Matrix (Fin n) (Fin n) R), M ^ k = 0 →
    nilpotentExp M = ∑ i ∈ Finset.range k, Ring.inverse ((i ! : ℕ) : R) • M ^ i
  map : ∀ (R R' : Type) [CommRing R] [CommRing R'] (f : R →+* R') (n : ℕ) (M : Matrix (Fin n) (Fin n) R),
    (∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) → IsNilpotent M → (nilpotentExp M).map f = nilpotentExp (M.map f)
  expIntertwine : ∀ (R : Type) [CommRing R] (n d : ℕ) (M : Matrix (Fin n) (Fin n) R) (M' : Matrix (Fin d) (Fin d) R)
    (Y : Matrix (Fin n) (Fin d) R), IsNilpotent M → IsNilpotent M' → M * Y = Y * M' → nilpotentExp M * Y = Y * nilpotentExp M'
  facB : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (i : ℕ), IsUnit ((i ! : ℕ) : BmaxPlusWithCoefficients p A) ∧
    (Coef p A → IsUnit ((i ! : ℕ) : BdRPlusWithCoefficients p A))
structure LogCocycleLaws : Prop where
  mul : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] g h, logKummerCocycle (p := p) A (g * h) = logKummerCocycle A g + gB A g (logKummerCocycle A h)
  phi : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] g, fB A (logKummerCocycle (p := p) A g) = p * logKummerCocycle A g
  map : ∀ (A A' : Type) [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A') g,
    (mx x).B (logKummerCocycle (p := p) A g) = logKummerCocycle A' g
  zt : ∃ z : Γ p → ℤ_[p], (∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] g, logKummerCocycle A g = W.zB p A (z g) * tB p A) ∧
    (∀ k : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, (p : ℤ_[p]) ^ k ∣ z g) ∧
    ∀ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) → ∃ g ∈ U, Deg g 0 0 ∧ z g ≠ 0
  ell : ∃ l : BdRPlus p, aD p (xi p) ∣ l ∧ ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], Coef p A → ∀ g,
    gD A g (jD p A l) = jD p A l + iota p A (logKummerCocycle A g)
structure PeriodInvariants₂ : Prop where
  inv : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (K : PadicCoeffField p) (d : ℕ) (b : SemistablePeriodRing₂ p A), FF p A →
    FiniteDimensional ℚ_[p] K → (∀ g ∈ K.fixingSubgroup, galoisActionPolynomial A g b = C (W.zB p A (chi g)) ^ d * b) →
    ∃ b' ∈ K0 A K, b = C (tB p A ^ d * b')
  phi : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (K : PadicCoeffField p) (n c : ℕ) (ρ : Γ p → GL (Fin n) A)
    (P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A)), FF p A → FiniteDimensional ℚ_[p] K →
    HasInvariantPeriodColumns K.fixingSubgroup ρ P → P * Q = tSp p A ^ c • (1 : Matrix (Fin n) (Fin n) _) →
    ∃ (a : GL (Fin n) (BmaxPlusWithCoefficients p A)) (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)), P.map (fSp p A) = P * a.val.map C ∧
      (P.map fun f => derivative f) = -(P * N.map C) ∧ IsNilpotent N ∧
      N * a.val = (p : BmaxPlusWithCoefficients p A) • (a.val * N.map (fB A)) ∧
      (∀ i j, a.val i j ∈ K0 A K ∧ a⁻¹.val i j ∈ K0 A K ∧ N i j ∈ K0 A K) ∧
      P = (P.map fun f => C (f.coeff 0)) * nilpotentExp (-((X : SemistablePeriodRing₂ p A) • N.map C)) ∧
      ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (aB A) * (P.map fun f => f.coeff 0).map (gB A g) =
        (P.map fun f => f.coeff 0) * rexp N g
  ofN : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (H : Subgroup (Γ p)) (n d : ℕ) (ρ : Γ p → GL (Fin n) A)
    (P : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p A)) (N : Matrix (Fin d) (Fin d) (BmaxPlusWithCoefficients p A)), IsNilpotent N →
    (∀ g ∈ H, N.map (gB A g) = N) → (∀ g ∈ H, (ρ g).val.map (aB A) * P.map (gB A g) = P * rexp N g) →
    HasInvariantPeriodColumns H ρ (P.map C * nilpotentExp (-((X : SemistablePeriodRing₂ p A) • N.map C)))
  theta : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (H : Subgroup (Γ p)) (n d' h : ℕ)
    (ρ : Γ p → GL (Fin n) A) (P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A))
    (P' : Matrix (Fin n) (Fin d') (SemistablePeriodRing₂ p A)) (Q' : Matrix (Fin d') (Fin n) (SemistablePeriodRing₂ p A)), FF p A →
    IsOpen (H : Set (Γ p)) → HasInvariantPeriodColumns H ρ P → HasInvariantPeriodColumns H ρ P' → P * Q = tSp p A ^ h • (1 : Matrix (Fin n) (Fin n) _) →
    P' * Q' = tSp p A ^ h • (1 : Matrix (Fin n) (Fin n) _) →
    (P.map fun f => derivative f : Matrix (Fin n) (Fin n) _) * Q =
      (P'.map fun f => derivative f : Matrix (Fin n) (Fin d') _) * Q'
def SqP : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (n h : ℕ) (H : Subgroup (Γ p))
  (ρ : Γ p → GL (Fin n) A), FF p A → IsReduced A → IsOpen (H : Set (Γ p)) →
  IsSpannedByInvariantPeriods H ρ h → IsSpannedByInvariantPeriods H (dualCyclotomicTwist h ρ) h → IsSemistableBoundedWeights H ρ h
def SemistableIntegralPeriods : Prop := ∀ (E : PadicCoeffField p) (n h : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) (OE E)),
  FiniteDimensional ℚ_[p] E → IsRepL H (toL ρ) → (IsSemistableBoundedWeights H ρ h ↔ SWt H (toL ρ) (Set.Icc 0 h)) ∧
    ∀ J, IsSemistableBoundedWeights H ρ h → (IsSpannedByInvariantsMonodromyLe J H ρ h ↔ LeL J H (toL ρ))
structure PeriodFormalOperations : Prop where
  res : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (n d : ℕ) (e : Module.Basis (Fin d) ℤ_[p] A),
    ∃ (r : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A) →+* Matrix (Fin (n * d)) (Fin (n * d)) (SemistablePeriodRing₂ p ℤ_[p]))
      (r₀ : Matrix (Fin n) (Fin n) A →+* Matrix (Fin (n * d)) (Fin (n * d)) ℤ_[p])
      (c : (Fin (n * d) → SemistablePeriodRing₂ p ℤ_[p]) ≃+ (Fin n → SemistablePeriodRing₂ p A)),
      (∀ y i, c y i = ∑ k, coeffToPolynomialPeriods p A (e k) * xSp (Algebra.ofId ℤ_[p] A) (y (finProdFinEquiv (i, k)))) ∧
      (∀ P y, c (r P *ᵥ y) = P *ᵥ c y) ∧ (∀ a, r (a.map (coeffToPolynomialPeriods p A)) = (r₀ a).map (coeffToPolynomialPeriods p ℤ_[p])) ∧
      (∀ P g, r (P.map (galoisActionPolynomial A g)) = (r P).map (galoisActionPolynomial _ g)) ∧ (∀ P, r (P.map (fSp p A)) = (r P).map (fSp p _)) ∧
      (∀ P, r (P.map fun f => derivative f) = (r P).map fun f => derivative f) ∧
      ∀ b : SemistablePeriodRing₂ p ℤ_[p], r (xSp (Algebra.ofId ℤ_[p] A) b • (1 : Matrix _ _ _)) = b • 1
  dual : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (n h : ℕ) (H : Subgroup (Γ p))
    (ρ : Γ p → GL (Fin n) A), Coef p A → IsSemistableBoundedWeights H ρ h → IsSemistableBoundedWeights H (dualCyclotomicTwist h ρ) h
  pts : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (n h : ℕ) (H : Subgroup (Γ p))
    (ρ : Γ p → GL (Fin n) A), FF p A → (∀ a : A, a ≠ 0 → ∃ (E : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] OE E),
      FiniteDimensional ℚ_[p] E ∧ x a ≠ 0 ∧ IsSpannedByInvariantPeriods H (psh x.toRingHom ρ) h) → IsSpannedByInvariantPeriods H ρ h
  ptsJ : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (n h : ℕ) (H : Subgroup (Γ p))
    (ρ : Γ p → GL (Fin n) A) J, FF p A → IsOpen (H : Set (Γ p)) → (∀ a : A, a ≠ 0 → ∃ (E : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] OE E),
      FiniteDimensional ℚ_[p] E ∧ x a ≠ 0 ∧ IsSemistableBoundedWeights H (psh x.toRingHom ρ) h ∧
        IsSpannedByInvariantsMonodromyLe J H (psh x.toRingHom ρ) h) → IsSpannedByInvariantsMonodromyLe J H ρ h
structure SemistableRepLaws : Prop where
  dR : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n), SSt H ρ → DeR H ρ
  cris : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n), Crys H ρ → SSt H ρ
  tens : ∀ n n' (H : Subgroup (Γ p)) (ρ : LRep p n) (ρ' : LRep p n') τ, IsTensorOn H ρ ρ' τ →
    SSt H ρ → SSt H ρ' → SSt H τ
  dual : ∀ n (H : Subgroup (Γ p)) (ρ τ : LRep p n), (∀ g ∈ H, (τ g).val = (ρ g)⁻¹.valᵀ) → SSt H ρ → SSt H τ
  sum : ∀ n n' (H : Subgroup (Γ p)) (ρ : LRep p n) (ρ' : LRep p n') τ, IsSum H ρ ρ' τ →
    (SSt H τ ↔ SSt H ρ ∧ SSt H ρ') ∧ (Crys H τ ↔ Crys H ρ ∧ Crys H ρ') ∧ (DeR H τ ↔ DeR H ρ ∧ DeR H ρ') ∧
    (IsHodgeTateLocal H ρ → IsHodgeTateLocal H ρ' → ∀ γ M M', HasHT H ρ γ M → HasHT H ρ' γ M' → HasHT H τ γ (M + M'))
structure WeilDeligneLaws : Prop where
  ex : ∀ n (H H' : Subgroup (Γ p)) (ρ : LRep p n), IsRepL H ρ → H' ≤ H → SSt H' ρ →
    ∃ r, ∃ J : Matrix (Fin n) (Fin n) ℤ, IsWeilDeligneRepOf H ρ r (J.map (Int.castRingHom _))
  uq : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) r N r' N', IsWeilDeligneRepOf H ρ r N → IsWeilDeligneRepOf H ρ r' N' →
    ∃ Y : GL (Fin n) (Qp p), N' * Y.val = Y.val * N ∧ ∀ g ∈ H, InWeilGroup g → r' g * Y.val = Y.val * r g
  conj : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) r N (Y : GL (Fin n) (Qp p)), IsWeilDeligneRepOf H ρ r N →
    IsWeilDeligneRepOf H ρ (fun g => Y⁻¹.val * r g * Y.val) (Y⁻¹.val * N * Y.val)
  str : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) r N, IsWeilDeligneRepOf H ρ r N → IsNilpotent N ∧
    (∀ g ∈ H, InWeilGroup g → IsUnit (r g)) ∧ (∀ g ∈ H, ∀ h ∈ H, InWeilGroup g → InWeilGroup h → r (g * h) = r g * r h) ∧
    (∀ g ∈ H, ∀ a b, Deg g a b → (p : Qp p) ^ b • (r g * N) = (p : Qp p) ^ a • (N * r g)) ∧
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H → Deg g 0 0 → r g = 1
  sst : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) r N, IsWeilDeligneRepOf H ρ r N → (∀ g ∈ H, Deg g 0 0 → r g = 1) → SSt H ρ
  tens : ∀ n n' (H : Subgroup (Γ p)) (ρ : LRep p n) (ρ' : LRep p n') τ r N r' N', IsTensorOn H ρ ρ' τ →
    IsWeilDeligneRepOf H ρ r N → IsWeilDeligneRepOf H ρ' r' N' → IsWeilDeligneRepOf H τ (fun g => reindexedKronecker₂ (r g) (r' g)) (reindexedKronecker₂ N 1 + reindexedKronecker₂ 1 N')
  sum : ∀ n n' (H : Subgroup (Γ p)) (ρ : LRep p n) (ρ' : LRep p n') τ r N r' N', IsSum H ρ ρ' τ →
    IsWeilDeligneRepOf H ρ r N → IsWeilDeligneRepOf H ρ' r' N' → IsWeilDeligneRepOf H τ (fun g => reindexedBlockSum (r g) (r' g)) (reindexedBlockSum N N')
  dual : ∀ n (H : Subgroup (Γ p)) (ρ τ : LRep p n) r N, (∀ g ∈ H, (τ g).val = (ρ g)⁻¹.valᵀ) →
    IsWeilDeligneRepOf H ρ r N → IsWeilDeligneRepOf H τ (fun g => (r g)⁻¹ᵀ) (-Nᵀ)
  jordanForm : ∀ (F : Type) [Field F] [CharZero F] n (N N' : Matrix (Fin n) (Fin n) F), IsNilpotent N →
    (∃ J : Matrix (Fin n) (Fin n) ℤ, ∀ i, (N ^ i).rank = rkJ J i) ∧
    ((∀ i, (N ^ i).rank = (N' ^ i).rank) → ∃ Y : GL (Fin n) F, N' * Y.val = Y.val * N) ∧
    ∀ J : Matrix (Fin n) (Fin n) ℤ, (RkLe J N ↔ ∀ i, (N ^ i).rank ≤ rkJ J i) ∧
      ∀ i, ((J.map (Int.castRingHom F)) ^ i).rank = rkJ J i
def MonodromyDatumPoints : Prop := ∀ (n : ℕ) (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E')
  (lam : Sg E → Fin n → ℕ) (δ : Dat lam (inc h)) N H ρ, FiniteDimensional ℚ_[p] E' → GalN δ N H ρ →
  SSt H (toL ρ) ∧ DeR H (toL ρ) ∧ (∀ (γ : Γ p) (σ : Sg E), (∀ a : E, γ (σ a) = a) →
    HasHT H (toL ρ) γ (Finset.univ.val.map fun l => (lam σ l : ℤ))) ∧
  ∀ J, TyN J N ↔ TyL J H (toL ρ)
def TwistedDatumGaloisAction : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
  (n : ℕ) (lam : Sg E → Fin n → ℕ) (o : OE E →ₐ[ℤ_[p]] A) (δ : Dat lam o) N, Coef p A → IsMon δ N →
  ((∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ TwFix N U δ.γ.val) → ∃ H ρ, GalN δ N H ρ) ∧
  ∀ κ m, ∃ (γ' : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) (U : Subgroup (Γ p)), IsOpen (U : Set (Γ p)) ∧
    TwFix N U γ' ∧ ∀ i j, IsSmallInDeRham p A κ m ((γ' - δ.γ.val) i j)
structure OrbitConnectedBasicLaws : Prop where
  symm : ∀ n J (ρ ρ' : LRep p n), OrbitConnected J ρ ρ' → OrbitConnected J ρ' ρ
  cris : ∀ n (ρ ρ' : LRep p n), Rel ρ ρ' → OrbitConnected 0 ρ ρ'
  ty : ∀ n (J J' : Matrix (Fin n) (Fin n) ℤ) (ρ ρ' : LRep p n), IsNilpotent J → (∀ i, rkJ J i = rkJ J' i) →
    OrbitConnected J ρ ρ' → OrbitConnected J' ρ ρ'
  tens : ∀ n n' J J' (H : Subgroup (Γ p)) (ρ ρ' : LRep p n) (σ : LRep p n') τ τ', SSt H σ → IsIntegralRepOn H σ →
    TyL J' H σ → IsTensorOn Set.univ ρ σ τ → IsTensorOn Set.univ ρ' σ τ' → OrbitConnected J ρ ρ' →
    OrbitConnected (reindexedKronecker₂ J 1 + reindexedKronecker₂ 1 J') τ τ'
  wt : ∀ n J (ρ ρ' : LRep p n) (H : Subgroup (Γ p)), SSt H ρ → TyL J H ρ → IsIntegralRepOn H ρ → OrbitConnected J ρ ρ' →
    ∃ H' ≤ H, SSt H' ρ' ∧ TyL J H' ρ' ∧ IsIntegralRepOn H' ρ' ∧ ∀ γ M, HasHT H' ρ γ M ↔ HasHT H' ρ' γ M
def SemistableLinkPotentiallyDiagonalizable : Prop := ∀ (n n' a b : ℕ) (H : Subgroup (Γ p)) (r : LRep p n) (B : LRep p n') J J',
  SSt H r → SSt H B → IsIntegralRepOn H r → IsIntegralRepOn H B → TyL J H r → TyL J' H B → 0 < a * n →
  (∀ i, a * rkJ J i = b * rkJ J' i) →
  ∃ (H' : Subgroup (Γ p)) (χ : Fin n → Γ p → (Qp p)ˣ) (ψ : Fin n' → Γ p → (Qp p)ˣ) (G₀ : ℕ), H' ≤ H ∧
    Crys H' (dgL χ) ∧ IsIntegralRepOn H' (dgL χ) ∧ Crys H' (dgL ψ) ∧ IsIntegralRepOn H' (dgL ψ) ∧
    (∀ γ M, HasHT H' r γ M ↔ HasHT H' (dgL χ) γ M) ∧ (∀ γ M, HasHT H' B γ M ↔ HasHT H' (dgL ψ) γ M) ∧
    ∀ G ≥ G₀, Even G → ∃ (H'' : Subgroup (Γ p)) (c : Fin (a * n) → Γ p → (Qp p)ˣ), H'' ≤ H' ∧
      Crys H'' (dgL c) ∧ IsIntegralRepOn H'' (dgL c) ∧
      (∀ γ, HasHT H'' (dgL c) γ (Finset.univ.val.map fun i : Fin (a * n) => ((i.val * G : ℕ) : ℤ))) ∧
      ∀ (rc : LRep p (n * (a * n))) (xc : LRep p (n * (a * n))) (τ τ' : LRep p (n * (a * n) * n')),
        IsTensorOn Set.univ r (dgL c) rc → IsTensorOn Set.univ rc (dgL ψ) τ →
        IsTensorOn Set.univ (dgL χ) (dgL c) xc → IsTensorOn Set.univ xc B τ' → OrbitConnected (reindexedKronecker₂ (reindexedKronecker₂ J 1) 1) τ τ'
end T
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin Polynomial

namespace SemistableCompatibility
noncomputable section
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def IsSemistableInRangeMonodromyLe (J : Matrix (Fin n) (Fin n) ℤ) (lo hi : ℤ) (k : Fld) (P : Ideal Zb) (σ : Rep n (Ol p)) : Prop :=
  IsSemistableWeightsInRange n lo hi k P σ ∧ LeAt J k P σ
def idS {E : LocalLiftingRing.Cf p} (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (H : Subgroup G) (S : Rep n (Ol p) → Prop) : Ideal R.R :=
  sInf {I | ∃ (x : R.R →ₐ[LocalLiftingRing.OE E] Ql p) (σ : Rep n (Ol p)),
    LocalLiftingRing.IsPt H ρ (x : R.R →+* Ql p) σ ∧ S σ ∧ I = RingHom.ker x}
end
namespace T
variable (p : ℕ) [Fact p.Prime]
def SemistableUniformBound : Prop := ∀ (K : PadicCoeffField p) (h : ℕ), FiniteDimensional ℚ_[p] K → ∃ c : ℕ,
  ∀ (N : ℕ) (ρ : Γ p → GL (Fin N) ℤ_[p]), IsSemistableBoundedWeights K.fixingSubgroup ρ h →
    ∃ P Q : Matrix (Fin N) (Fin N) (SemistablePeriodRing₂ p ℤ_[p]), HasInvariantPeriodColumns K.fixingSubgroup ρ P ∧
      P * Q = (C ((p : B0 p) ^ c) * tSp p _ ^ h) • (1 : Matrix (Fin N) (Fin N) _) ∧
      ∀ i j, (P i j).natDegree ≤ h ∧ (Q i j).natDegree ≤ h ∧
        ∀ k, IsPowMultipleOfAmax p _ 0 ((P i j).coeff k) ∧ IsPowMultipleOfAmax p _ 0 ((Q i j).coeff k)
def SemistableLimitMonodromyBound : Prop := ∀ (R A : Type) [CommRing R] [Algebra ℤ_[p] R] [CommRing A] [Algebra ℤ_[p] A]
  (I : ℕ → Ideal R) (f : R →ₐ[ℤ_[p]] A) (n h : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) R),
  IsOpen (H : Set (Γ p)) → Tower R A I f → (∀ m, IsSemistableBoundedWeights H (psh (Ideal.Quotient.mk (I m)) ρ) h) →
  IsSpannedByInvariantPeriods H (psh f.toRingHom ρ) h ∧
    ∀ J, (∀ m, IsSpannedByInvariantsMonodromyLe J H (psh (Ideal.Quotient.mk (I m)) ρ) h) → IsSpannedByInvariantsMonodromyLe J H (psh f.toRingHom ρ) h
open CharactersWithLocalConditions AutomorphyLiftingStatement
def ClJ : Prop := ∀ (n p : ℕ) [Fact p.Prime] (k : Fld) (P : Ideal Zb) (E : LocalLiftingRing.Cf p)
  (ρb : Rep n (kl p)) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (J : Matrix (Fin n) (Fin n) ℤ) (lo hi : ℤ), lo ≤ hi →
  PerfectRingCohomology.UniversalLiftingRingData k P E ρb R ρ →
  LocalLiftingRing.IsQuot (loc k P) R ρ (IsSemistableInRangeMonodromyLe J lo hi k P) (idS R ρ (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P)) ∧
    ∀ j : Qb →+* Ql p, Ind j P → ∀ (C : Type) [CommRing C] [Algebra ℤ_[p] C] (f : R.R →+* C), FF p C →
      (∀ r ∈ IsLocalRing.maximalIdeal R.R, ∃ m, (p : C) ∣ f r ^ m) →
      idS R ρ (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P) ≤ RingHom.ker f →
      IsSpannedByInvariantsMonodromyLe J (localGaloisComap j k P) (tw lo (psh f fun g => ρ (res j g))) (hi - lo).toNat ∧
      IsSpannedByInvariantPeriods (localGaloisComap j k P) (dualCyclotomicTwist (hi - lo).toNat (tw lo (psh f fun g => ρ (res j g)))) (hi - lo).toNat
def BoxReg : Prop := ∀ n : ℕ, ∃ J : Matrix (Fin n) (Fin n) ℤ, ∀ (p : ℕ) [Fact p.Prime] (lo hi : ℤ) (k : Fld)
  (P : Ideal Zb) (σ : Rep n (Ol p)), IsSemistableWeightsInRange n lo hi k P σ ↔ IsSemistableInRangeMonodromyLe J lo hi k P σ
def SemistableGenericTangentBound : Prop := ∀ (n p : ℕ) [Fact p.Prime] (k : Fld) (P : Ideal Zb) (E : LocalLiftingRing.Cf p)
  (ρb : Rep n (kl p)) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (lo hi : ℤ) I, lo ≤ hi → PerfectRingCohomology.UniversalLiftingRingData k P E ρb R ρ →
  LocalLiftingRing.IsQuot (loc k P) R ρ (IsSemistableWeightsInRange n lo hi k P) I → ∀ y ∈ PolarisedDeformation.V R I, ∀ σ : Rep n (Ol p),
    LocalLiftingRing.IsPt (loc k P) ρ (y : R.R →+* Ql p) σ → GenAt k P σ → ∀ M, PadicHodge.deRhamWithHodgeTateWeights n p k P σ M →
    Module.finrank (Ql p) (PolarisedDeformation.Tan R I y) ≤ PerfectRingCohomology.dm n k P M
end T
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Topology
open PadicHodge PadicHodge.Z PadicHodge.W Polynomial Filter

namespace SemistableCompatibility
noncomputable section
section alg
variable {F : Type} [CommRing F] {n : ℕ}
def tpw (i : ℕ) (T : Matrix (Fin n) (Fin n) F) : Matrix (Fin i → Fin n) (Fin i → Fin n) F :=
  fun I J => ∏ k, T (I k) (J k)
def tensorDerivation (i : ℕ) (N : Matrix (Fin n) (Fin n) F) : Matrix (Fin i → Fin n) (Fin i → Fin n) F :=
  fun I J => ∑ k, N (I k) (J k) * ∏ k' ∈ Finset.univ.erase k, if I k' = J k' then 1 else 0
def wedgeMatrix (i : ℕ) (x : (Fin i → Fin n) → F) : Matrix (Fin (i + 1) → Fin n) (Fin n) F :=
  fun I l => ∑ k : Fin (i + 1), (-1) ^ (k : ℕ) * if I k = l then x (I ∘ k.succAbove) else 0
def MinZ {a b : Type} (s : ℕ) (M : Matrix a b F) : Prop :=
  ∀ (r : Fin s → a) (c : Fin s → b), (M.submatrix r c).det = 0
def IsAlternatingTensor (i : ℕ) (x : (Fin i → Fin n) → F) : Prop :=
  (∀ I (k k' : Fin i), k ≠ k' → I k = I k' → x I = 0) ∧
    ∀ I (σ : Equiv.Perm (Fin i)), x (I ∘ σ) = (Equiv.Perm.sign σ : ℤ) • x I
def WedgeFlagRelations (x : ∀ i : Fin (n + 1), (Fin i → Fin n) → F) : Prop :=
  (∀ i : Fin (n + 1), IsAlternatingTensor i (x i)) ∧ (∀ i : Fin (n + 1), (i : ℕ) < n → MinZ (n - i + 1) (wedgeMatrix i (x i))) ∧
  ∀ i : Fin n, MinZ (n - i + 1) (Matrix.fromRows (wedgeMatrix i (x i.castSucc)) (wedgeMatrix (i + 1) (x i.succ)))
end alg
variable {p : ℕ} [Fact p.Prime]
def ExD (H : Subgroup (Γ p)) (f : ℕ) : Prop :=
  EichlerShimuraIwahori.ResidueFieldDegreeDivides H f ∧ ∀ g ∈ H, ∀ ζ : Qp p, ζ ^ (p ^ f) = ζ → g ζ = ζ
def lowSum (M : Multiset ℤ) (i : ℕ) : ℤ := ((M.sort (· ≤ ·)).take i).sum
abbrev galoisActionTensor (g : Γ p) : TT p →ₐ[Qp p] TT p := algClosureTensorMap (σT ℤ_[p] g)
abbrev frobeniusTensor : TT p →ₐ[Qp p] TT p := algClosureTensorMap (φT (p := p))

namespace T
variable (p)
def WedgeFlagLinearAlgebra : Prop := ∀ (F : Type) [Field F] [CharZero F] (n : ℕ) (x : ∀ i : Fin (n + 1), (Fin i → Fin n) → F)
  (𝒯 : Set (Matrix (Fin n) (Fin n) F)) (c : Matrix (Fin n) (Fin n) F → Fin (n + 1) → F)
  (N : Matrix (Fin n) (Fin n) F), (∀ i, x i ≠ 0) → WedgeFlagRelations x → (∀ T ∈ 𝒯, IsUnit T.det) → (∀ T ∈ 𝒯, ∀ i : Fin (n + 1), tpw i T *ᵥ x i = c T i • x i) →
  (∀ i : Fin (n + 1), tensorDerivation i N *ᵥ x i = 0) → ∃ Y : GL (Fin n) F,
    (∀ T ∈ 𝒯, (Y⁻¹.val * T * Y.val).BlockTriangular id ∧
      ∀ j : Fin n, c T j.castSucc * (Y⁻¹.val * T * Y.val) j j = c T j.succ) ∧
    (Y⁻¹.val * N * Y.val).BlockTriangular id ∧ ∀ j, (Y⁻¹.val * N * Y.val) j j = 0
def OpenSubgroupInvariantsStructure : Prop := ∀ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) → ∃ (f : ℕ) (ε : Fin (f + 1) → TT p),
  CompleteOrthogonalIdempotents ε ∧ (∀ j, ∀ g ∈ U, galoisActionTensor g (ε j) = ε j) ∧ (∀ j, ∃ j', frobeniusTensor (ε j) = ε j') ∧
  (∀ j j', ∃ k : ℕ, (frobeniusTensor (p := p))^[k] (ε j) = ε j') ∧
  ∀ y : TT p, (∀ g ∈ U, galoisActionTensor g y = y) → ∃ c : Fin (f + 1) → Qp p, y = ∑ j, algebraMap _ _ (c j) * ε j
def Eig : Prop := ∀ (n f : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n) (A : Matrix (Fin n) (Fin n) (Qp p))
  (α β : Fin n → Qp p), IsOpen (H : Set (Γ p)) → ExD H f → Crys H ρ → EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A →
  A.charpoly = ∏ l, (X - C (α l)) → Function.Injective α → (∀ l, β l ^ f = α l) →
  ∃ d : GL (Fin n) (TT p), (∀ g ∈ H, acT galoisActionTensor ρ g d.val = d.val) ∧
    d.val.map frobeniusTensor = d.val * Matrix.diagonal (fun l => algebraMap _ _ (β l))
def InvariantMinorsFiltrationBound : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n) (M : Γ p → Multiset ℤ) (d : GL (Fin n) (TT p)),
  IsOpen (H : Set (Γ p)) → DeR H ρ → (∀ γ, HasHT H ρ γ (M γ)) → (∀ g ∈ H, acT galoisActionTensor ρ g d.val = d.val) →
  ∀ (i : ℕ) (r c : Fin i → Fin n) (δ : Γ p), ∃ y : BdRPlus p,
    evT δ (d.val.submatrix r c).det = ((tU p ^ lowSum (M δ⁻¹) i : (BdR p)ˣ) : BdR p) * dD p y
def IntegralPeriodLimit : Prop := ∀ (E : PadicCoeffField p) (H : Subgroup (Γ p)) (ι : Type) [Fintype ι] (σ : ι → Type) [∀ i, Fintype (σ i)]
  [∀ i, DecidableEq (σ i)] (ρ : ∀ i, Γ p → Matrix (σ i) (σ i) (OE E)) (a : ι → OE E)
  (𝓕 : Set (MvPolynomial (Σ i, σ i) ℤ)), FiniteDimensional ℚ_[p] E → IsOpen (H : Set (Γ p)) → (∀ i, a i ≠ 0) →
  (∀ i, ∀ g ∈ H, ∀ h ∈ H, ρ i (g * h) = ρ i g * ρ i h) → (∀ i, ContinuousOn (ρ i) H) →
  (∀ F ∈ 𝓕, ∃ d, MvPolynomial.IsWeightedHomogeneous (fun v : Σ i, σ i => Finsupp.single v.1 1) F d) →
  (∀ m : ℕ, ∃ (E' : PadicCoeffField p) (h : E ≤ E') (ρ' : ∀ i, Γ p → Matrix (σ i) (σ i) (OE E')) (a' : ι → OE E')
      (x : ∀ i, σ i → BmaxPlusWithCoefficients p (OE E')), FiniteDimensional ℚ_[p] E' ∧
      (∀ i, ∀ g ∈ H, ∀ s t, (p : OE E') ^ m ∣ ρ' i g s t - inc h (ρ i g s t)) ∧
      (∀ i, (p : OE E') ^ m ∣ a' i - inc h (a i)) ∧ (∀ i, x i ≠ 0) ∧
      (∀ i, ∀ g ∈ H, (ρ' i g).map (BreuilKisin.aB _) *ᵥ (fun s => BreuilKisin.gB _ g (x i s)) = x i) ∧
      (∀ i s, BreuilKisin.fB _ (x i s) = BreuilKisin.aB _ (a' i) * x i s) ∧
      ∀ F ∈ 𝓕, MvPolynomial.aeval (fun v : Σ i, σ i => x v.1 v.2) F = 0) →
  ∃ (E' : PadicCoeffField p) (h : E ≤ E') (x : ∀ i, σ i → BmaxPlusWithCoefficients p (OE E')), FiniteDimensional ℚ_[p] E' ∧ (∀ i, x i ≠ 0) ∧
    (∀ i, ∀ g ∈ H, ((ρ i g).map (inc h)).map (BreuilKisin.aB _) *ᵥ (fun s => BreuilKisin.gB _ g (x i s)) = x i) ∧
    (∀ i s, BreuilKisin.fB _ (x i s) = BreuilKisin.aB _ (inc h (a i)) * x i s) ∧
    ∀ F ∈ 𝓕, MvPolynomial.aeval (fun v : Σ i, σ i => x v.1 v.2) F = 0
def BoundedPolePeriodLimit : Prop := ∀ (H : Subgroup (Γ p)) (ι : Type) [Fintype ι] (σ : ι → Type) [∀ i, Fintype (σ i)]
  [∀ i, DecidableEq (σ i)] (ρ : ∀ i, Γ p → Matrix (σ i) (σ i) (Qp p))
  (ρs : ℕ → ∀ i, Γ p → Matrix (σ i) (σ i) (Qp p)) (a : ι → Qp p) (as : ℕ → ι → Qp p) (b : ℕ)
  (𝓕 : Set (MvPolynomial (Σ i, σ i) ℤ)) (x : ℕ → ∀ i, σ i → TT p), IsOpen (H : Set (Γ p)) →
  (∀ i, ∀ g ∈ H, ∀ h ∈ H, ρ i (g * h) = ρ i g * ρ i h) → (∀ i, ContinuousOn (ρ i) H) →
  (∀ i, ∀ g ∈ H, ∀ s t, ‖ρ i g s t‖ ≤ 1) → (∀ i, a i ≠ 0) →
  (∀ m i, ∀ g ∈ H, ∀ h ∈ H, ρs m i (g * h) = ρs m i g * ρs m i h) → (∀ m i, ContinuousOn (ρs m i) H) →
  (∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ i, ∀ g ∈ H, ∀ s t, ‖ρs m i g s t - ρ i g s t‖ ≤ ε) →
  (∀ i, Tendsto (fun m => as m i) atTop (𝓝 (a i))) →
  (∀ F ∈ 𝓕, ∃ d, MvPolynomial.IsWeightedHomogeneous (fun v : Σ i, σ i => Finsupp.single v.1 1) F d) →
  (∀ m i, x m i ≠ 0) →
  (∀ m i, ∀ g ∈ H, (ρs m i g).map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g (x m i s)) = x m i) →
  (∀ m i s, frobeniusTensor (x m i s) = algebraMap _ _ (as m i) * x m i s) →
  (∀ m i s, (tT p).val ^ b * x m i s ∈ F0 p) → (∀ m, ∀ F ∈ 𝓕, MvPolynomial.aeval (fun v : Σ i, σ i => x m v.1 v.2) F = 0) →
  ∃ y : ∀ i, σ i → TT p, (∀ i, y i ≠ 0) ∧
    (∀ i, ∀ g ∈ H, (ρ i g).map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g (y i s)) = y i) ∧
    (∀ i s, frobeniusTensor (y i s) = algebraMap _ _ (a i) * y i s) ∧ (∀ i s, (tT p).val ^ b * y i s ∈ F0 p) ∧
    ∀ F ∈ 𝓕, MvPolynomial.aeval (fun v : Σ i, σ i => y v.1 v.2) F = 0
end T
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Topology
open PadicHodge PadicHodge.Z PadicHodge.W Polynomial Filter
open scoped Classical

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
abbrev ch1 (ψ : Γ p → (Qp p)ˣ) : LRep p 1 := dgL fun _ : Fin 1 => ψ
def SameOn (H : Subgroup (Γ p)) (γ γ' : Γ p) : Prop := ∀ a : Qp p, (∀ g ∈ H, g a = a) → γ a = γ' a
def IsSemistableWithWeilDeligneFlag (H : Subgroup (Γ p)) (f : ℕ) {n : ℕ} (ρ : LRep p n) (a : Fin (n + 1) → Qp p) : Prop :=
  SSt H ρ ∧ ∀ r N, IsWeilDeligneRepOf H ρ r N → (∀ g ∈ H, Deg g 0 0 → r g = 1) ∧ ∃ Y : GL (Fin n) (Qp p),
    (∀ g ∈ H, Deg g 0 f → (Y⁻¹.val * r g * Y.val).BlockTriangular id ∧
      ∀ j : Fin n, a j.castSucc * (Y⁻¹.val * r g * Y.val) j j = a j.succ) ∧
    (Y⁻¹.val * N * Y.val).BlockTriangular id ∧ ∀ j, (Y⁻¹.val * N * Y.val) j j = 0
namespace T
variable (p)
def CrystallineFrobeniusFlagLimit : Prop := ∀ (n f b : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n) (ρs : ℕ → LRep p n)
  (A : ℕ → Matrix (Fin n) (Fin n) (Qp p)) (α : ℕ → Fin n → Qp p) (M : ℕ → Γ p → Multiset ℤ)
  (ψ : ℕ → Fin (n + 1) → Γ p → (Qp p)ˣ) (κ : ℕ → Fin (n + 1) → Qp p) (k : ℕ → Fin (n + 1) → Γ p → ℤ)
  (a : Fin (n + 1) → Qp p), IsOpen (H : Set (Γ p)) → 0 < f → ExD H f → DeR H ρ → IsIntegralRepOn H ρ →
  (∀ m, Crys H (ρs m) ∧ IsIntegralRepOn H (ρs m)) →
  (∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ g ∈ H, ∀ s t, ‖(ρs m g).val s t - (ρ g).val s t‖ ≤ ε) →
  (∀ m γ, HasHT H (ρs m) γ (M m γ)) → (∀ m, EichlerShimuraIwahori.HasFrobeniusMatrix H (ρs m) f (A m)) →
  (∀ m, (A m).charpoly = ∏ l, (X - C (α m l))) → (∀ m, Function.Injective (α m)) →
  (∀ m i, Crys H (ch1 (ψ m i)) ∧ ∀ γ, HasHT H (ch1 (ψ m i)) γ {k m i γ}) →
  (∀ m i, EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 (ψ m i)) f (Matrix.scalar _ (κ m i))) → (∀ m i, κ m i ≠ 0) →
  (∀ m (i : Fin (n + 1)) γ, k m i γ ≤ lowSum (M m γ) i + b) →
  (∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ i, ∀ g ∈ H, ‖((ψ m i g : (Qp p)ˣ) : Qp p) - 1‖ ≤ ε) →
  (∀ i, a i ≠ 0) →
  (∀ i : Fin (n + 1), Tendsto (fun m => (∏ l ∈ Finset.univ.filter (fun l : Fin n => (l : ℕ) < i), α m l) / κ m i) atTop (𝓝 (a i))) →
  IsSemistableWithWeilDeligneFlag H f ρ a
def Theta : Prop := ∀ (H : Subgroup (Γ p)) (f : ℕ) (γ₀ : Γ p), IsOpen (H : Set (Γ p)) → ExD H f → 0 < f →
  ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, d ∣ M → ∃ (θ : Γ p → (Qp p)ˣ) (κ : Qp p) (E : PadicCoeffField p), FiniteDimensional ℚ_[p] E ∧
    Crys H (ch1 θ) ∧ (∀ g ∈ H, ((θ g : (Qp p)ˣ) : Qp p) ∈ OE E ∧ ((θ g)⁻¹ : (Qp p)ˣ).val ∈ OE E) ∧
    (∀ γ, HasHT H (ch1 θ) γ {if SameOn H γ γ₀ then (M : ℤ) else 0}) ∧ EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 θ) f (Matrix.scalar _ κ)
end T
end
end SemistableCompatibility
end
section

open scoped Matrix
open Matrix

namespace SemistableCompatibility.SmallestWeightMinors
noncomputable section

theorem low_cons (m : ℤ) (M : Multiset ℤ) (h : ∀ x ∈ M, m ≤ x) (i : ℕ) :
    lowSum (m ::ₘ M) (i + 1) = m + lowSum M i := by
  simp only [lowSum]
  rw [Multiset.sort_cons m M (fun x1 x2 : ℤ => x1 ≤ x2) h, List.take_succ_cons, List.sum_cons]

theorem low_zero (M : Multiset ℤ) : lowSum M 0 = 0 := by simp [lowSum]

theorem low_le : ∀ (i : ℕ) (M S : Multiset ℤ), S ≤ M → Multiset.card S = i → lowSum M i ≤ S.sum
  | 0, M, S, _, hc => by rw [Multiset.card_eq_zero.1 hc, low_zero]; simp
  | i + 1, M, S, hS, hc => by
    have hS0 : S ≠ 0 := fun e => by simp [e] at hc
    have hM0 : M ≠ 0 := fun e => hS0 (Multiset.le_zero.1 (e ▸ hS))
    obtain ⟨m, hm, hmin⟩ := Multiset.exists_min_image id hM0
    have e : M = m ::ₘ M.erase m := (Multiset.cons_erase hm).symm
    have h1 : ∀ x ∈ M.erase m, m ≤ x := fun x hx => hmin x (Multiset.mem_of_mem_erase hx)
    rw [e, low_cons m _ h1]
    by_cases hmS : m ∈ S
    · have eS : S = m ::ₘ S.erase m := (Multiset.cons_erase hmS).symm
      have := low_le i (M.erase m) (S.erase m) (Multiset.erase_le_erase m hS)
        (by rw [Multiset.card_erase_of_mem hmS, hc]; rfl)
      rw [eS, Multiset.sum_cons, Multiset.erase_cons_head] at *
      linarith
    · obtain ⟨s, hs⟩ := Multiset.exists_mem_of_ne_zero hS0
      have h2 : S ≤ M.erase m := by
        rw [e] at hS
        exact (Multiset.le_cons_of_notMem hmS).1 hS
      have := low_le i (M.erase m) (S.erase s) ((Multiset.erase_le s S).trans h2)
        (by rw [Multiset.card_erase_of_mem hs, hc]; rfl)
      have h3 : m ≤ s := hmin s (Multiset.mem_of_le hS hs)
      rw [← Multiset.cons_erase hs, Multiset.sum_cons]
      linarith

theorem low_inj {n i : ℕ} (a : Fin n → ℤ) (f : Fin i → Fin n) (hf : Function.Injective f) :
    lowSum (Finset.univ.val.map a) i ≤ ∑ j, a (f j) := by
  have := low_le i (Finset.univ.val.map a) ((Finset.univ.map ⟨f, hf⟩).val.map a)
    (Multiset.map_le_map (Finset.val_le_iff.2 (Finset.subset_univ _))) (by simp)
  have e : ((Finset.univ.map ⟨f, hf⟩).val.map a).sum = ∑ j, a (f j) :=
    (Finset.sum_map Finset.univ ⟨f, hf⟩ a : ∑ x ∈ Finset.univ.map ⟨f, hf⟩, a x = _)
  exact e ▸ this

theorem prod_zpow_eq_zpow_sum₁₄ {G : Type} [CommGroup G] (t : G) : ∀ {k : ℕ} (g : Fin k → ℤ), ∏ j, t ^ g j = t ^ ∑ j, g j
  | 0, g => by simp
  | k + 1, g => by rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, prod_zpow_eq_zpow_sum₁₄ t (fun j => g j.castSucc), _root_.zpow_add]

theorem minor_shape {T : Type} [CommRing T] {n : ℕ} (F : Subring T) (t : Tˣ) (ht : t.val ∈ F)
    {X G : Matrix (Fin n) (Fin n) T} (hX : ∀ i j, X i j ∈ F) (hG : ∀ i j, G i j ∈ F) (a : Fin n → ℤ)
    (i : ℕ) (r c : Fin i → Fin n) : ∃ x ∈ F, ((X * (diagonal (fun l => (t ^ a l).val) * G)).submatrix r c).det =
      (t ^ lowSum (Finset.univ.val.map a) i).val * x := by
  have dm : ∀ f : Fin i → Fin n, (X.submatrix r f).det ∈ F := fun f => by
    rw [det_apply']
    exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => hX _ _)
  have key : ∀ f : Fin i → Fin n, ∃ x ∈ F, (∏ j, ((diagonal (fun l => (t ^ a l).val) * G).submatrix id c) (f j) j) *
      ((X.submatrix r id).submatrix id f).det = (t ^ lowSum (Finset.univ.val.map a) i).val * x := fun f => by
    by_cases h : Function.Injective f
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (low_inj a f h))
      refine ⟨t.val ^ d * (∏ j, G (f j) (c j)) * (X.submatrix r f).det,
        mul_mem (mul_mem (pow_mem ht _) (prod_mem fun _ _ => hG _ _)) (dm f), ?_⟩
      have e1 : ∏ j, (t ^ a (f j)).val = (t ^ lowSum (Finset.univ.val.map a) i).val * t.val ^ d := by
        rw [show (∏ j, (t ^ a (f j)).val) = (∏ j, t ^ a (f j) : Tˣ).val from
          (map_prod (Units.coeHom T) _ _).symm, prod_zpow_eq_zpow_sum₁₄ t (fun j => a (f j)),
          show ∑ j, a (f j) = lowSum (Finset.univ.val.map a) i + (d : ℤ) by omega, _root_.zpow_add,
          Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
      simp only [submatrix_apply, id, diagonal_mul, Finset.prod_mul_distrib, e1, submatrix_submatrix,
        Function.comp_id, Function.id_comp]
      ring
    · obtain ⟨u, v, e, ne⟩ := Function.not_injective_iff.1 h
      refine ⟨0, zero_mem _, ?_⟩
      rw [det_zero_of_column_eq ne fun _ => by simp [e]]
      simp
  choose x h1 h2 using key
  refine ⟨∑ f, x f, sum_mem fun f _ => h1 f, ?_⟩
  rw [submatrix_mul _ _ _ id _ Function.bijective_id, PadicHodge.TriangularMinors.cb, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => h2 f

end
end SemistableCompatibility.SmallestWeightMinors
end
