import Mathlib
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenTraceBound
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C
noncomputable section

def teichmullerDigitSum {F B : Type} [Field F] [CommRing B] (tm : F →*₀ B) (π : Bˣ) (x : ℤ →₀ F) : B :=
  x.sum fun i c => tm c * ((π ^ i : Bˣ) : B)

structure AnnulusRings (p : ℕ) (F : Type) [NormedField F] where
  B : Type
  B1 : Type
  B2 : Type
  [nB : NormedCommRing B]
  [nB1 : NormedCommRing B1]
  [nB2 : NormedCommRing B2]
  cB : CompleteSpace B
  cB1 : CompleteSpace B1
  cB2 : CompleteSpace B2
  uB : IsUltrametricDist B
  uB1 : IsUltrametricDist B1
  uB2 : IsUltrametricDist B2
  e : ℕ
  he : 0 < e
  ρ : ℝ
  ρ0 : 0 < ρ
  ρ1 : ρ < 1
  a1 : B →+* B1
  a2 : B →+* B2
  φ : B2 ≃+* B1
  tm : F →*₀ B
  π : Bˣ
  hp : (p : B) = (π : B) ^ e
  nm : ∀ f, ‖f‖ = max ‖a1 f‖ ‖a2 f‖
  nφ : ∀ f, ‖φ f‖ = ‖f‖ ^ p
  φtm : ∀ x, φ (a2 (tm x)) = a1 (tm (x ^ p))
  φπ : φ (a2 π) = a1 π
  term1 : ∀ (c : F) (i : ℤ), ‖a1 (tm c * ((π ^ i : Bˣ) : B))‖ = ‖c‖ * (ρ ^ p) ^ i
  term2 : ∀ (c : F) (i : ℤ), ‖a2 (tm c * ((π ^ i : Bˣ) : B))‖ = ‖c‖ * ρ ^ i
  orth1 : ∀ (x : ℤ →₀ F) (i : ℤ), ‖x i‖ * (ρ ^ p) ^ i ≤ ‖a1 (teichmullerDigitSum tm π x)‖
  orth2 : ∀ (x : ℤ →₀ F) (i : ℤ), ‖x i‖ * ρ ^ i ≤ ‖a2 (teichmullerDigitSum tm π x)‖
  dense : ∀ (f : B) (ε : ℝ), 0 < ε → ∃ x, ‖f - teichmullerDigitSum tm π x‖ < ε
  dense1 : ∀ (f : B1) (ε : ℝ), 0 < ε → ∃ x, ‖f - a1 (teichmullerDigitSum tm π x)‖ < ε
  dense2 : ∀ (f : B2) (ε : ℝ), 0 < ε → ∃ x, ‖f - a2 (teichmullerDigitSum tm π x)‖ < ε
  carry : ∀ (n : ℕ) (c : Fin n → F) (s : Fin n → ℤ) (C : ℝ), 0 ≤ C → (∀ j, ‖c j‖ ≤ C) →
    ∃ d : ℕ → F, (∀ k, ‖d k‖ ≤ C) ∧ HasSum (fun k => tm (d k) * (π : B) ^ (e * (k + 1)))
      (∑ j, (s j : B) * tm (c j) - tm (∑ j, (s j : F) * c j))

variable {p : ℕ} {F : Type} [NormedField F]

instance instNormedCommRingAnnulus (A : AnnulusRings p F) : NormedCommRing A.B := A.nB
instance instNormedCommRingAnnulusInner (A : AnnulusRings p F) : NormedCommRing A.B1 := A.nB1
instance instNormedCommRingAnnulusOuter (A : AnnulusRings p F) : NormedCommRing A.B2 := A.nB2
instance instCompleteSpaceAnnulus (A : AnnulusRings p F) : CompleteSpace A.B := A.cB
instance instCompleteSpaceAnnulusInner (A : AnnulusRings p F) : CompleteSpace A.B1 := A.cB1
instance instCompleteSpaceAnnulusOuter (A : AnnulusRings p F) : CompleteSpace A.B2 := A.cB2
instance instUltrametricAnnulus (A : AnnulusRings p F) : IsUltrametricDist A.B := A.uB
instance instUltrametricAnnulusInner (A : AnnulusRings p F) : IsUltrametricDist A.B1 := A.uB1
instance instUltrametricAnnulusOuter (A : AnnulusRings p F) : IsUltrametricDist A.B2 := A.uB2

namespace AnnulusRings
variable (A : AnnulusRings p F)
def trm (c : F) (i : ℤ) : A.B := A.tm c * ((A.π ^ i : A.Bˣ) : A.B)
def ds (x : ℤ →₀ F) : A.B := teichmullerDigitSum A.tm A.π x
def fa : A.B →+* A.B1 := A.φ.toRingHom.comp A.a2
def pw (k : ℤ) : A.B1 := A.a1 ((A.π ^ k : A.Bˣ) : A.B)

section side
variable {R : Type} [NormedCommRing R] (a : A.B →+* R) (r : ℝ)
def IsDominantIndex₂ (f : R) (n : ℤ) : Prop := f ≠ 0 ∧ ∃ x, ‖f - a (A.ds x)‖ < ‖f‖ ∧ ‖x n‖ * r ^ n = ‖f‖
def lo (f : R) : ℤ := sInf {n | A.IsDominantIndex₂ a r f n}
def hi (f : R) : ℤ := sSup {n | A.IsDominantIndex₂ a r f n}
structure Side : Prop where
  mul : ∀ f g : R, ‖f * g‖ = ‖f‖ * ‖g‖
  one : ‖(1 : R)‖ = 1
  inj : Function.Injective a
  le : ∀ (f : R) x, ‖f - a (A.ds x)‖ < ‖f‖ → ∀ n, ‖x n‖ * r ^ n ≤ ‖f‖
  spec : ∀ (f : R) x, ‖f - a (A.ds x)‖ < ‖f‖ → ‖x (A.lo a r f)‖ * r ^ (A.lo a r f) = ‖f‖ ∧
    ‖x (A.hi a r f)‖ * r ^ (A.hi a r f) = ‖f‖ ∧
    ∀ n, ‖x n‖ * r ^ n = ‖f‖ → A.lo a r f ≤ n ∧ n ≤ A.hi a r f
  lo_le : ∀ f : R, f ≠ 0 → A.lo a r f ≤ A.hi a r f
  lo_mul : ∀ f g : R, f ≠ 0 → g ≠ 0 → A.lo a r (f * g) = A.lo a r f + A.lo a r g
  hi_mul : ∀ f g : R, f ≠ 0 → g ≠ 0 → A.hi a r (f * g) = A.hi a r f + A.hi a r g
  trm : ∀ c i, c ≠ 0 → A.lo a r (a (A.trm c i)) = i ∧ A.hi a r (a (A.trm c i)) = i
  neg : ∀ f : R, A.lo a r (-f) = A.lo a r f ∧ A.hi a r (-f) = A.hi a r f
  pert : ∀ f g : R, ‖g‖ < ‖f‖ → A.lo a r (f + g) = A.lo a r f ∧ A.hi a r (f + g) = A.hi a r f
  unit : ∀ f : R, IsUnit f ↔ f ≠ 0 ∧ A.lo a r f = A.hi a r f
  orth : ∀ (z : ℤ → F) (f : R), HasSum (fun i => a (A.trm (z i) i)) f → ∀ i, ‖z i‖ * r ^ i ≤ ‖f‖
end side

def lo1 (f : A.B1) : ℤ := A.lo A.a1 (A.ρ ^ p) f
def hi1 (f : A.B1) : ℤ := A.hi A.a1 (A.ρ ^ p) f
def lo2 (f : A.B2) : ℤ := A.lo A.a2 A.ρ f
def hi2 (f : A.B2) : ℤ := A.hi A.a2 A.ρ f

structure HasIndexTheory : Prop where
  s1 : A.Side A.a1 (A.ρ ^ p)
  s2 : A.Side A.a2 A.ρ
  dom : IsDomain A.B
  dom1 : IsDomain A.B1
  dom2 : IsDomain A.B2
  cross : ∀ f : A.B, f ≠ 0 → A.hi1 (A.a1 f) ≤ A.lo2 (A.a2 f)
  phi : ∀ f, A.lo1 (A.φ f) = A.lo2 f ∧ A.hi1 (A.φ f) = A.hi2 f
  unit : ∀ f : A.B, IsUnit f ↔ f ≠ 0 ∧ A.hi2 (A.a2 f) = A.lo1 (A.a1 f)

def Merge : Prop := ∀ (n : ℕ) (c : Fin n → F) (s k : Fin n → ℤ), ∃ z : ℤ → F,
  HasSum (fun i => A.trm (z i) i) (∑ j, (s j : A.B) * A.trm (c j) (k j)) ∧
  ∀ (i : ℤ) (C : ℝ), 0 ≤ C → (∀ j, k j + A.e ≤ i → ‖c j‖ ≤ C) →
    ‖z i - ∑ j with k j = i, (s j : F) * c j‖ ≤ C

def Homo {n m : ℕ} (𝒜 : Matrix (Fin n) (Fin n) A.B1) (𝒜' : Matrix (Fin m) (Fin m) A.B1)
    (U : Matrix (Fin m) (Fin n) A.B) : Prop := 𝒜' * U.map A.fa = U.map A.a1 * 𝒜
def Sect {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) A.B1) (c : ℤ) (x : Fin n → A.B) : Prop :=
  𝒜 *ᵥ (fun i => A.fa (x i)) = A.pw (-c) • fun i => A.a1 (x i)
def phiModuleDegree {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) A.B1) : ℤ := - A.lo1 𝒜.det
def line (k : ℤ) : Matrix (Fin 1) (Fin 1) A.B1 := Matrix.diagonal fun _ => A.pw (-k)
def IsShortExactPhiModules {k n l : ℕ} (𝒦 : Matrix (Fin k) (Fin k) A.B1) (𝒜 : Matrix (Fin n) (Fin n) A.B1)
    (𝒬 : Matrix (Fin l) (Fin l) A.B1) (I : Matrix (Fin n) (Fin k) A.B)
    (Q : Matrix (Fin l) (Fin n) A.B) : Prop :=
  A.Homo 𝒦 𝒜 I ∧ A.Homo 𝒜 𝒬 Q ∧ ∃ (R : Matrix (Fin k) (Fin n) A.B) (S : Matrix (Fin n) (Fin l) A.B),
    R * I = 1 ∧ Q * S = 1 ∧ Q * I = 0 ∧ R * S = 0 ∧ I * R + S * Q = 1
def push (m : ℕ) (c : ℤ) : Matrix (Fin m) (Fin m) A.B1 :=
  Matrix.of fun i j => if ((i : ℤ) - c) % m = (j : ℤ) then A.pw (((i : ℤ) - c) / m) else 0
end AnnulusRings

structure RootExtensionData (A A' : AnnulusRings p F) (m : ℕ) where
  hm : 0 < m
  β : A.B →+* A'.B
  β1 : A.B1 →+* A'.B1
  β2 : A.B2 →+* A'.B2
  he : A'.e = A.e * m
  hρ : A'.ρ ^ m = A.ρ
  a1 : ∀ f, A'.a1 (β f) = β1 (A.a1 f)
  a2 : ∀ f, A'.a2 (β f) = β2 (A.a2 f)
  φ : ∀ f, A'.φ (β2 f) = β1 (A.φ f)
  tm : ∀ x, β (A.tm x) = A'.tm x
  π : β A.π = (A'.π : A'.B) ^ m
  n1 : ∀ f, ‖β1 f‖ = ‖f‖
  n2 : ∀ f, ‖β2 f‖ = ‖f‖
  bij : Function.Bijective fun b : Fin m → A.B => ∑ j, β (b j) * (A'.π : A'.B) ^ (j : ℕ)
  bij1 : Function.Bijective fun b : Fin m → A.B1 => ∑ j, β1 (b j) * A'.a1 A'.π ^ (j : ℕ)
  bij2 : Function.Bijective fun b : Fin m → A.B2 => ∑ j, β2 (b j) * A'.a2 A'.π ^ (j : ℕ)
  co1 : ∀ (b : Fin m → A.B1) (i : Fin m),
    ‖b i‖ * (A'.ρ ^ p) ^ (i : ℕ) ≤ ‖∑ j, β1 (b j) * A'.a1 A'.π ^ (j : ℕ)‖
  co2 : ∀ (b : Fin m → A.B2) (i : Fin m),
    ‖b i‖ * A'.ρ ^ (i : ℕ) ≤ ‖∑ j, β2 (b j) * A'.a2 A'.π ^ (j : ℕ)‖

end
end PhiModuleTheory.C
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C.T
variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

abbrev AnnulusSquareMatrix {p : ℕ} {F : Type} [NormedField F] (A : AnnulusRings p F) (n : ℕ) : Type :=
  Matrix (Fin n) (Fin n) A.B1

def AnnulusIndexTheory : Prop := ∀ A : AnnulusRings p F, A.HasIndexTheory
def TMerge : Prop := ∀ A : AnnulusRings p F, A.Merge
def RootExtensionIndices : Prop := ∀ (A A' : AnnulusRings p F) (m : ℕ) (X : RootExtensionData A A' m) (f : A.B1), f ≠ 0 →
  A'.lo1 (X.β1 f) = m * A.lo1 f ∧ A'.hi1 (X.β1 f) = m * A.hi1 f
def RootExtensionRefl : Prop := ∀ A : AnnulusRings p F, Nonempty (RootExtensionData A A 1)
def RootExtensionTrans : Prop := ∀ (A A' A'' : AnnulusRings p F) (m m' : ℕ) (X : RootExtensionData A A' m) (Y : RootExtensionData A' A'' m'),
  ∃ Z : RootExtensionData A A'' (m * m'), Z.β = Y.β.comp X.β ∧ Z.β1 = Y.β1.comp X.β1 ∧ Z.β2 = Y.β2.comp X.β2
def RootExtensionExists : Prop := ∀ (A : AnnulusRings p F) (m : ℕ), 0 < m → ∃ A' : AnnulusRings p F, Nonempty (RootExtensionData A A' m)
def AnnulusPrincipalIdeal : Prop := ∀ A : AnnulusRings p F, IsPrincipalIdealRing A.B
def LeastAbsoluteValueRoot : Prop := ∀ (P : Polynomial F) (c : F), P.coeff 0 = 0 → P ≠ 0 →
  ∃ x, P.eval x = c ∧ ∀ i, ‖P.coeff i‖ * ‖x‖ ^ i ≤ ‖c‖
def AnnulusArtinSchreier : Prop := ∀ (A : AnnulusRings p F) (y : A.B1), ∃ x : A.B,
  A.fa x - A.a1 x = y ∧ ‖A.a1 x‖ ≤ ‖y‖ ∧ ‖A.a2 x‖ ^ p ≤ ‖y‖
def PhiModulePicard : Prop := ∀ (A : AnnulusRings p F) (u : A.B1), IsUnit u →
  ∃ v : A.Bˣ, u * A.fa v = A.a1 v * A.pw (A.lo1 u)
def AbstractPeriodExists : Prop := ∀ (A : AnnulusRings p F) (x : F), A.ρ ^ p < ‖x‖ → ‖x‖ < A.ρ →
  IsUnit (A.a1 (A.π - A.tm x)) ∧
  ∃ u : A.Bˣ, A.fa (u * (A.π - A.tm x)) = A.pw 1 * A.a1 (u * (A.π - A.tm x))
structure LineBundleCohomology (A : AnnulusRings p F) : Prop where
  neg : ∀ (k : ℤ) (f : A.B), k < 0 → A.fa f = A.pw k * A.a1 f → f = 0
  ex : ∀ k : ℤ, 0 ≤ k → ∃ f : A.B, IsUnit (A.a1 f) ∧ A.fa f = A.pw k * A.a1 f
  h1 : ∀ k : ℤ, 0 ≤ k → ∀ y : A.B1, ∃ x : A.B, A.pw (-k) * A.fa x - A.a1 x = y
def LineBundleCohomologyTheorem : Prop := ∀ A : AnnulusRings p F, LineBundleCohomology p F A
def TGen : Prop := ∀ (A : AnnulusRings p F) (n : ℕ) (𝒜 : AnnulusSquareMatrix A n), IsUnit 𝒜.det →
  ∃ (k : ℕ) (U : Matrix (Fin n) (Fin n) A.B), U.det ≠ 0 ∧
    𝒜 * U.map A.fa = A.pw k • U.map A.a1
def LineSlopesBounded : Prop := ∀ (A : AnnulusRings p F) (n : ℕ) (𝒜 : AnnulusSquareMatrix A n), IsUnit 𝒜.det → ∃ k : ℕ,
  (∀ c x, x ≠ 0 → A.Sect 𝒜 c x → c ≤ k) ∧
  (∀ (d : ℤ) U, U ≠ 0 → A.Homo 𝒜 (A.line d) U → -(k : ℤ) ≤ d) ∧
  (0 < n → (∃ x, x ≠ 0 ∧ A.Sect 𝒜 (-k) x) ∧ ∃ U, U ≠ 0 ∧ A.Homo 𝒜 (A.line k) U)
structure PhiModuleDegreeProperties (A : AnnulusRings p F) : Prop where
  dle : ∀ n (𝒜 𝒜' : AnnulusSquareMatrix A n) U, IsUnit 𝒜.det → IsUnit 𝒜'.det → A.Homo 𝒜 𝒜' U → U.det ≠ 0 →
    A.phiModuleDegree 𝒜 ≤ A.phiModuleDegree 𝒜' ∧ (A.phiModuleDegree 𝒜 = A.phiModuleDegree 𝒜' → IsUnit U.det)
  add : ∀ k n l (𝒦 : AnnulusSquareMatrix A k) (𝒜 : AnnulusSquareMatrix A n) (𝒬 : AnnulusSquareMatrix A l) I Q, IsUnit 𝒦.det → IsUnit 𝒬.det →
    A.IsShortExactPhiModules 𝒦 𝒜 𝒬 I Q → n = k + l ∧ IsUnit 𝒜.det ∧ A.phiModuleDegree 𝒜 = A.phiModuleDegree 𝒦 + A.phiModuleDegree 𝒬
  img : ∀ n m (𝒜 : AnnulusSquareMatrix A n) (𝒜' : AnnulusSquareMatrix A m) U, IsUnit 𝒜.det → IsUnit 𝒜'.det → A.Homo 𝒜 𝒜' U →
    ∃ (ν : ℕ) (𝒞 : AnnulusSquareMatrix A ν) (S : Matrix (Fin ν) (Fin n) A.B) (I : Matrix (Fin m) (Fin ν) A.B)
      (S' : Matrix (Fin n) (Fin ν) A.B) (I' : Matrix (Fin ν) (Fin m) A.B) (d : A.B),
      IsUnit 𝒞.det ∧ U = I * S ∧ A.Homo 𝒜 𝒞 S ∧ A.Homo 𝒞 𝒜' I ∧ S * S' = 1 ∧ d ≠ 0 ∧
      I' * I = d • 1 ∧ ν ≤ n ∧ ν ≤ m
  ker : ∀ n ν (𝒜 : AnnulusSquareMatrix A n) (𝒞 : AnnulusSquareMatrix A ν) S (S' : Matrix (Fin n) (Fin ν) A.B), IsUnit 𝒜.det →
    IsUnit 𝒞.det → A.Homo 𝒜 𝒞 S → S * S' = 1 →
    ∃ (k : ℕ) (𝒦 : AnnulusSquareMatrix A k) (I : Matrix (Fin n) (Fin k) A.B), IsUnit 𝒦.det ∧ A.IsShortExactPhiModules 𝒦 𝒜 𝒞 I S
  sat : ∀ ν m (𝒞 : AnnulusSquareMatrix A ν) (𝒜 : AnnulusSquareMatrix A m) I (I' : Matrix (Fin ν) (Fin m) A.B) (d : A.B),
    IsUnit 𝒞.det → IsUnit 𝒜.det → A.Homo 𝒞 𝒜 I → d ≠ 0 → I' * I = d • 1 →
    ∃ (l : ℕ) (𝒞' : AnnulusSquareMatrix A ν) (𝒬 : AnnulusSquareMatrix A l) (J : Matrix (Fin m) (Fin ν) A.B)
      (V : Matrix (Fin ν) (Fin ν) A.B) (Q : Matrix (Fin l) (Fin m) A.B),
      IsUnit 𝒞'.det ∧ IsUnit 𝒬.det ∧ A.IsShortExactPhiModules 𝒞' 𝒜 𝒬 J Q ∧ A.Homo 𝒞 𝒞' V ∧ I = J * V ∧ V.det ≠ 0
  one : ∀ 𝒜 : AnnulusSquareMatrix A 1, IsUnit 𝒜.det → ∃ U : Matrix (Fin 1) (Fin 1) A.B, IsUnit U.det ∧
    A.Homo (A.line (A.phiModuleDegree 𝒜)) 𝒜 U
  line : ∀ k, IsUnit (A.line k).det ∧ A.phiModuleDegree (A.line k) = k
  twist : ∀ n (𝒜 : AnnulusSquareMatrix A n) (k : ℤ), IsUnit 𝒜.det →
    IsUnit (A.pw (-k) • 𝒜).det ∧ A.phiModuleDegree (A.pw (-k) • 𝒜) = A.phiModuleDegree 𝒜 + n * k
def PhiModuleDegreeTheorem : Prop := ∀ A : AnnulusRings p F, PhiModuleDegreeProperties p F A
structure PushforwardBaseChangeBounds (A A' : AnnulusRings p F) (m : ℕ) (X : RootExtensionData A A' m) : Prop where
  bc : ∀ n (𝒜 : AnnulusSquareMatrix A n), IsUnit 𝒜.det →
    IsUnit (𝒜.map X.β1).det ∧ A'.phiModuleDegree (𝒜.map X.β1) = m * A.phiModuleDegree 𝒜
  det : ∀ c : ℤ, IsUnit (A.push m c).det ∧ A.phiModuleDegree (A.push m c) = c
  hom : ∀ n (𝒜 : AnnulusSquareMatrix A n) (c : ℤ) x, x ≠ 0 → A'.Sect (𝒜.map X.β1) c x →
    ∃ U, U ≠ 0 ∧ A.Homo (A.push m c) 𝒜 U
  quo : ∀ ν (𝒞 : AnnulusSquareMatrix A ν) (c : ℤ) S (S' : Matrix (Fin m) (Fin ν) A.B), IsUnit 𝒞.det →
    A.Homo (A.push m c) 𝒞 S → S * S' = 1 → c * ν ≤ m * A.phiModuleDegree 𝒞
def PushforwardBaseChangeTheorem : Prop := ∀ (A A' : AnnulusRings p F) (m : ℕ) (X : RootExtensionData A A' m), PushforwardBaseChangeBounds p F A A' m X
def TKey : Prop := ∀ (A A' : AnnulusRings p F) (m : ℕ) (X : RootExtensionData A A' m) (a : A'.B1),
  ∃ (f : A.B) (z : A'.B), f ≠ 0 ∧ A.fa f = A.pw 1 * A.a1 f ∧
    X.β1 (A.a1 f) * a = A'.a1 z - A'.pw 1 * A'.fa z
def TKeyM : Prop := ∀ (A : AnnulusRings p F) (m n : ℕ) (𝒜 : AnnulusSquareMatrix A n) I Q, 0 < m →
  A.IsShortExactPhiModules (A.push m (-1)) 𝒜 (A.line 1) I Q → ∃ x, x ≠ 0 ∧ A.Sect 𝒜 0 x
def PhiModuleRankStatement : Prop := ∀ (n : ℕ) (A : AnnulusRings p F) (𝒜 : AnnulusSquareMatrix A n), 0 < n → IsUnit 𝒜.det → 0 ≤ A.phiModuleDegree 𝒜 →
  ∃ x, x ≠ 0 ∧ A.Sect 𝒜 0 x
def TTn : Prop := ∀ (n : ℕ) (A : AnnulusRings p F) (𝒜 : AnnulusSquareMatrix A n), IsUnit 𝒜.det →
  ∃ (m : ℕ) (A' : AnnulusRings p F) (X : RootExtensionData A A' m) (k : Fin n → ℤ) (U : Matrix (Fin n) (Fin n) A'.B),
    IsUnit U.det ∧ A'.Homo (Matrix.diagonal fun i => A'.pw (-k i)) (𝒜.map X.β1) U
def PositiveSlopeIntegralDigitSums : Prop := ∀ (A : AnnulusRings p F) (d : ℤ) (f : A.B), 0 < d → A.fa f = A.pw d * A.a1 f →
  ∀ ε : ℝ, 0 < ε → ∃ x : ℤ →₀ F, (∀ i, ‖x i‖ ≤ 1) ∧ ‖f - A.ds x‖ < ε

end PhiModuleTheory.C.T
end
section

open Polynomial

namespace PhiModuleTheory.C
namespace PolynomialCoeffBound
theorem ultrametric_norm_sub_le_max₁₃ {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E] (a b : E) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
  rw [norm_neg]

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem coeffBound (m : ℝ) (hm : 0 ≤ m) (s : Multiset F) (hs : ∀ y ∈ s, m ≤ ‖y‖) (i : ℕ) :
    ‖((s.map fun a => (X - C a : F[X])).prod).coeff i‖ * m ^ i ≤
      ‖((s.map fun a => (X - C a : F[X])).prod).coeff 0‖ := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    cases i with
    | zero => simp
    | succ n =>
      simp [Polynomial.coeff_one]
  | cons y s ih =>
    have ih' := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
    have hy : m ≤ ‖y‖ := hs y (Multiset.mem_cons_self y s)
    set Q : F[X] := (s.map fun a => (X - C a : F[X])).prod with hQ
    simp only [Multiset.map_cons, Multiset.prod_cons, ← hQ]
    have h0 : ((X - C y) * Q).coeff 0 = - y * Q.coeff 0 := by
      simp [sub_mul, Polynomial.coeff_zero_eq_eval_zero]
    rw [h0, norm_mul, norm_neg]
    cases i with
    | zero =>
      rw [h0, norm_mul, norm_neg]; simp
    | succ n =>
      have h1 : ((X - C y) * Q).coeff (n + 1) = Q.coeff n - y * Q.coeff (n + 1) := by
        simp [sub_mul, Polynomial.coeff_X_mul]
      rw [h1]
      have a1 := ih' n
      have a2 := ih' (n + 1)
      have hq := norm_nonneg (Q.coeff 0)
      have b1 : ‖Q.coeff n‖ * m ^ (n + 1) ≤ ‖y‖ * ‖Q.coeff 0‖ := by
        calc ‖Q.coeff n‖ * m ^ (n + 1) = (‖Q.coeff n‖ * m ^ n) * m := by ring
          _ ≤ ‖Q.coeff 0‖ * m := by gcongr
          _ ≤ ‖Q.coeff 0‖ * ‖y‖ := by gcongr
          _ = _ := by ring
      have b2 : ‖y * Q.coeff (n + 1)‖ * m ^ (n + 1) ≤ ‖y‖ * ‖Q.coeff 0‖ := by
        rw [norm_mul, mul_assoc]; gcongr
      have hmn : 0 ≤ m ^ (n + 1) := by positivity
      calc ‖Q.coeff n - y * Q.coeff (n + 1)‖ * m ^ (n + 1)
          ≤ max ‖Q.coeff n‖ ‖y * Q.coeff (n + 1)‖ * m ^ (n + 1) := by
            gcongr; exact ultrametric_norm_sub_le_max₁₃ _ _
        _ ≤ _ := by
            rw [max_mul_of_nonneg _ _ hmn]; exact max_le b1 b2
end PolynomialCoeffBound

theorem tRoot (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [IsAlgClosed F] :
    T.LeastAbsoluteValueRoot F := by
  classical
  intro P c h0 hP
  set Q : F[X] := P - C c with hQ
  have hdeg : Q.degree ≠ 0 := by
    intro h
    have hc := Polynomial.eq_C_of_degree_eq_zero h
    apply hP
    ext i
    cases i with
    | zero => simpa using h0
    | succ n =>
      have := congrArg (fun R => R.coeff (n + 1)) hc
      simpa [hQ, Polynomial.coeff_C] using this
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q hdeg
  have hQ0 : Q ≠ 0 := by
    intro h
    apply hP
    have h1 : P = C c := sub_eq_zero.mp h
    have h2 : c = 0 := by
      have := congrArg (fun R => R.coeff 0) h1
      simpa [h0] using this.symm
    rw [h1, h2, C_0]
  have hmem : r ∈ Q.roots.toFinset := by
    simpa [hQ0] using hr
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image Q.roots.toFinset (fun a => ‖a‖) ⟨r, hmem⟩
  have hxr : Q.IsRoot x := by
    have := Multiset.mem_toFinset.mp hx
    exact (Polynomial.mem_roots hQ0).mp this
  refine ⟨x, ?_, ?_⟩
  · have : Q.eval x = 0 := hxr
    simpa [hQ, sub_eq_zero] using this
  · intro i
    have hs := (IsAlgClosed.splits Q).eq_prod_roots
    set R : F[X] := (Q.roots.map fun a => (X - C a : F[X])).prod with hR
    have hb := PolynomialCoeffBound.coeffBound ‖x‖ (norm_nonneg _) Q.roots
      (fun y hy => hmin y (Multiset.mem_toFinset.mpr hy)) i
    rw [← hR] at hb
    have hc : ∀ j, Q.coeff j = Q.leadingCoeff * R.coeff j := by
      intro j
      conv_lhs => rw [hs]
      simp
    have hQb : ‖Q.coeff i‖ * ‖x‖ ^ i ≤ ‖Q.coeff 0‖ := by
      rw [hc i, hc 0, norm_mul, norm_mul, mul_assoc]; gcongr
    have hq0 : Q.coeff 0 = - c := by simp [hQ, h0]
    rw [hq0, norm_neg] at hQb
    cases i with
    | zero => simp [h0]
    | succ n =>
      have : Q.coeff (n + 1) = P.coeff (n + 1) := by simp [hQ]
      rwa [this] at hQb

end PhiModuleTheory.C
end
section

open Filter Topology

namespace PhiModuleTheory.C
namespace AnnulusCarryBound
open PolynomialCoeffBound

section gen
variable {p : ℕ} {F : Type} [NormedField F] (A : AnnulusRings p F)

theorem norm_firstRestriction_le (f : A.B) : ‖A.a1 f‖ ≤ ‖f‖ := by rw [A.nm f]; exact le_max_left _ _
theorem norm_secondRestriction_le (f : A.B) : ‖A.a2 f‖ ≤ ‖f‖ := by rw [A.nm f]; exact le_max_right _ _

theorem continuous_firstRestriction : Continuous A.a1 :=
  AddMonoidHomClass.continuous_of_bound A.a1 1 (fun x => by simpa using norm_firstRestriction_le A x)
theorem continuous_secondRestriction : Continuous A.a2 :=
  AddMonoidHomClass.continuous_of_bound A.a2 1 (fun x => by simpa using norm_secondRestriction_le A x)

theorem norm_frobenius_annulus (f : A.B) : ‖A.fa f‖ = ‖A.a2 f‖ ^ p := A.nφ _

theorem continuous_annulus_frob (hp : 0 < p) : Continuous A.fa := by
  refine continuous_of_continuousAt_zero A.fa ?_
  unfold ContinuousAt
  rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have h0 : Tendsto (fun x : A.B => ‖x‖ ^ p) (𝓝 0) (𝓝 0) := by
    have : Continuous fun x : A.B => ‖x‖ ^ p := by fun_prop
    have h := this.tendsto 0
    simpa [hp.ne'] using h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) h0
  rw [norm_frobenius_annulus]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_secondRestriction_le A x) p

theorem normHasSum {E ι : Type} [NormedAddCommGroup E] [IsUltrametricDist E] {f : ι → E} {s : E}
    {C : ℝ} (hC : 0 ≤ C) (h : HasSum f s) (hb : ∀ i, ‖f i‖ ≤ C) : ‖s‖ ≤ C := by
  rw [← h.tsum_eq]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC hb

theorem frobenius_uniformizer_zpow (i : ℤ) : A.fa ((A.π ^ i : A.Bˣ) : A.B) = A.a1 ((A.π ^ i : A.Bˣ) : A.B) := by
  have h : Units.map (A.fa : A.B →* A.B1) A.π = Units.map (A.a1 : A.B →* A.B1) A.π := by
    ext; exact A.φπ
  have h1 := congrArg (fun u : A.B1ˣ => u ^ i) h
  simp only [← map_zpow] at h1
  exact congrArg Units.val h1

theorem frobenius_teichmuller₇ (c : F) : A.fa (A.tm c) = A.a1 (A.tm (c ^ p)) := A.φtm c

theorem frobenius_term (c : F) (i : ℤ) : A.fa (A.trm c i) = A.a1 (A.trm (c ^ p) i) := by
  simp only [AnnulusRings.trm, map_mul, frobenius_teichmuller₇, frobenius_uniformizer_zpow]

theorem rpos : 0 < A.ρ ^ p := pow_pos A.ρ0 p
theorem rle : A.ρ ^ p ≤ 1 := pow_le_one₀ A.ρ0.le A.ρ1.le

theorem digitSum_eq_sum_term (x : ℤ →₀ F) : A.ds x = ∑ i ∈ x.support, A.trm (x i) i := rfl

theorem carryBound (v w a : F) (h : v - w - a = 0) (hv : ‖v‖ ≤ ‖a‖) (hw : ‖w‖ ≤ ‖a‖)
    (i : ℤ) :
    ‖A.a1 ((A.tm v - A.tm w - A.tm a) * ((A.π ^ i : A.Bˣ) : A.B))‖ ≤
      (A.ρ ^ p) ^ A.e * (‖a‖ * (A.ρ ^ p) ^ i) := by
  obtain ⟨d, hd, hs⟩ := A.carry 3 ![v, w, a] ![1, -1, -1] ‖a‖ (norm_nonneg _) (by
    intro j; fin_cases j <;> simp [hv, hw])
  have e1 : (∑ j, ((![1, -1, -1] : Fin 3 → ℤ) j : A.B) * A.tm ((![v, w, a] : Fin 3 → F) j) -
      A.tm (∑ j, ((![1, -1, -1] : Fin 3 → ℤ) j : F) * (![v, w, a] : Fin 3 → F) j)) =
      A.tm v - A.tm w - A.tm a := by
    have : (∑ j, ((![1, -1, -1] : Fin 3 → ℤ) j : F) * (![v, w, a] : Fin 3 → F) j) = 0 := by
      simp [Fin.sum_univ_three]; linear_combination h
    rw [this, map_zero]
    simp [Fin.sum_univ_three]; ring
  rw [e1] at hs
  have h2 := (hs.mul_right ((A.π ^ i : A.Bˣ) : A.B)).map A.a1 (continuous_firstRestriction A)
  refine normHasSum (by have := rpos A; positivity) h2 (fun k => ?_)
  have e2 : (A.a1 ∘ fun k : ℕ => A.tm (d k) * (A.π : A.B) ^ (A.e * (k + 1)) *
      ((A.π ^ i : A.Bˣ) : A.B)) k = A.a1 (A.trm (d k) ((A.e * (k + 1) : ℕ) + i)) := by
    simp only [Function.comp, AnnulusRings.trm, zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, mul_assoc]
  rw [e2]
  change ‖A.a1 (A.tm (d k) * ((A.π ^ _ : A.Bˣ) : A.B))‖ ≤ _
  rw [A.term1]
  have hr := rpos A
  have h3 : (A.ρ ^ p) ^ ((A.e * (k + 1) : ℕ) + i) ≤ (A.ρ ^ p) ^ ((A.e : ℤ) + i) := by
    apply zpow_le_zpow_right_of_le_one₀ hr (rle A)
    have : (A.e : ℤ) ≤ ((A.e * (k + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
    linarith
  calc ‖d k‖ * (A.ρ ^ p) ^ ((A.e * (k + 1) : ℕ) + i)
      ≤ ‖a‖ * (A.ρ ^ p) ^ ((A.e : ℤ) + i) := by
        gcongr
        exact hd k
    _ = _ := by
        rw [zpow_add₀ hr.ne', zpow_natCast]; ring
end gen

end AnnulusCarryBound
end PhiModuleTheory.C
end
section

open Filter Topology Polynomial

namespace PhiModuleTheory.C
namespace AnnulusArtinSchreierStep
open PolynomialCoeffBound AnnulusCarryBound

section step
variable (p : ℕ) [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F]

theorem asRoot (a : F) : ∃ w : F, w ^ p - w = a ∧ ‖w‖ ≤ ‖a‖ ∧ ‖w‖ ^ p ≤ ‖a‖ := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : p ≠ 1 := by omega
  have hp0 : p ≠ 0 := by omega
  have c1 : ((X ^ p - X : F[X])).coeff 1 = -1 := by
    simp [Polynomial.coeff_X_pow, hp1.symm]
  have cp : ((X ^ p - X : F[X])).coeff p = 1 := by
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, hp1.symm]
  have c0 : ((X ^ p - X : F[X])).coeff 0 = 0 := by
    simp [Polynomial.coeff_X_pow, hp0.symm]
  have hne : (X ^ p - X : F[X]) ≠ 0 := by
    intro h; rw [h] at cp; simp at cp
  obtain ⟨w, hw, hb⟩ := tRoot F (X ^ p - X : F[X]) a c0 hne
  refine ⟨w, by simpa using hw, ?_, ?_⟩
  · have := hb 1
    rw [c1] at this
    simpa using this
  · have := hb p
    rw [cp] at this
    simpa using this

variable {p}

theorem asStep (A : AnnulusRings p F) (y : A.B1) : ∃ (x : A.B) (y' : A.B1),
    A.fa x - A.a1 x = y - y' ∧ ‖A.a1 x‖ ≤ ‖y‖ ∧ ‖A.a2 x‖ ^ p ≤ ‖y‖ ∧
      ‖y'‖ ≤ (A.ρ ^ p) ^ A.e * ‖y‖ := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hy : y = 0
  · exact ⟨0, 0, by simp [hy], by simp [hy], by simp [hy, show p ≠ 0 by omega], by simp [hy]⟩
  have hr := rpos A
  have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set q : ℝ := (A.ρ ^ p) ^ A.e with hq
  have hq0 : 0 < q := pow_pos hr _
  have hq1 : q ≤ 1 := pow_le_one₀ hr.le (rle A)
  obtain ⟨z, hz⟩ := A.dense1 y (q * ‖y‖) (by positivity)
  have hzle : ‖y - A.a1 (teichmullerDigitSum A.tm A.π z)‖ ≤ ‖y‖ := hz.le.trans (by nlinarith)
  have hds : ‖A.a1 (A.ds z)‖ ≤ ‖y‖ := by
    have : A.a1 (A.ds z) = y - (y - A.a1 (A.ds z)) := by ring
    rw [this]
    exact (ultrametric_norm_sub_le_max₁₃ _ _).trans (max_le le_rfl hzle)
  have hzi : ∀ i, ‖z i‖ * (A.ρ ^ p) ^ i ≤ ‖y‖ := fun i => (A.orth1 z i).trans hds
  choose w hw1 hw2 hw3 using asRoot p (F := F)
  set E : F → A.B := fun a => A.tm (w a ^ p) - A.tm (w a) - A.tm a with hE
  refine ⟨∑ i ∈ z.support, A.trm (w (z i)) i,
    (y - A.a1 (A.ds z)) - ∑ i ∈ z.support, A.a1 (E (z i) * ((A.π ^ i : A.Bˣ) : A.B)), ?_, ?_, ?_, ?_⟩
  · rw [digitSum_eq_sum_term, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    have : y - (y - ∑ i ∈ z.support, A.a1 (A.trm (z i) i) -
        ∑ i ∈ z.support, A.a1 (E (z i) * ((A.π ^ i : A.Bˣ) : A.B))) =
        ∑ i ∈ z.support, (A.a1 (A.trm (z i) i) + A.a1 (E (z i) * ((A.π ^ i : A.Bˣ) : A.B))) := by
      rw [Finset.sum_add_distrib]; ring
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frobenius_term]
    simp only [AnnulusRings.trm, hE, map_mul, map_sub]
    ring
  · rw [map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hyp.le fun i _ => ?_
    change ‖A.a1 (A.tm _ * _)‖ ≤ _
    rw [A.term1]
    refine le_trans ?_ (hzi i)
    have := zpow_pos hr i
    gcongr
    exact hw2 _
  · rw [← norm_frobenius_annulus, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hyp.le fun i _ => ?_
    rw [frobenius_term]
    change ‖A.a1 (A.tm _ * _)‖ ≤ _
    rw [A.term1, norm_pow]
    refine le_trans ?_ (hzi i)
    have := zpow_pos hr i
    gcongr
    exact hw3 _
  · refine (ultrametric_norm_sub_le_max₁₃ _ _).trans (max_le hz.le ?_)
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    have hb := carryBound A (w (z i) ^ p) (w (z i)) (z i) (by rw [hw1]; ring)
      (by rw [norm_pow]; exact hw3 _) (hw2 _) i
    refine hb.trans ?_
    gcongr
    exact hzi i
end step

end AnnulusArtinSchreierStep

theorem tAS (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [IsAlgClosed F] [CharP F p] (_h1 : T.AnnulusIndexTheory p F) : T.AnnulusArtinSchreier p F := by
  intro A y
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  choose gx gy h1 h2 h3 h4 using AnnulusArtinSchreierStep.asStep (p := p) (F := F) A
  set ys : ℕ → A.B1 := fun n => gy^[n] y with hys
  have ysS : ∀ n, ys (n + 1) = gy (ys n) := fun n => Function.iterate_succ_apply' gy n y
  set xs : ℕ → A.B := fun n => gx (ys n) with hxs
  set q : ℝ := (A.ρ ^ p) ^ A.e with hq
  have hr := AnnulusCarryBound.rpos A
  have hq0 : 0 < q := pow_pos hr _
  have hq1 : q < 1 := pow_lt_one₀ hr.le (pow_lt_one₀ A.ρ0.le A.ρ1 hp0.ne') A.he.ne'
  have ysB : ∀ n, ‖ys n‖ ≤ q ^ n * ‖y‖ := by
    intro n
    induction n with
    | zero => simp [hys]
    | succ n ih =>
      rw [ysS]
      refine (h4 _).trans ?_
      calc q * ‖ys n‖ ≤ q * (q ^ n * ‖y‖) := by gcongr
        _ = _ := by ring
  have ysL : Tendsto (fun n => q ^ n * ‖y‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const ‖y‖
  have ysT : Tendsto ys atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) ysB ysL
  have ysC : ∀ n, ‖ys n‖ ≤ ‖y‖ := fun n => (ysB n).trans
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq0.le hq1.le))
  have x1 : ∀ n, ‖A.a1 (xs n)‖ ≤ q ^ n * ‖y‖ := fun n => (h2 _).trans (ysB n)
  have x2 : ∀ n, ‖A.a2 (xs n)‖ ≤ (q ^ n * ‖y‖) ^ ((p : ℝ)⁻¹) := by
    intro n
    have hb := (h3 (ys n)).trans (ysB n)
    have := Real.rpow_le_rpow (by positivity) hb (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (norm_nonneg _) hp0.ne'] at this
  have xsT : Tendsto xs atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hL : Tendsto (fun n => (q ^ n * ‖y‖) ^ ((p : ℝ)⁻¹)) atTop (𝓝 0) := by
      have := ysL.rpow_const (p := (p : ℝ)⁻¹) (Or.inr (by positivity))
      rwa [Real.zero_rpow (by positivity)] at this
    have hM : Tendsto (fun n => max (q ^ n * ‖y‖) ((q ^ n * ‖y‖) ^ ((p : ℝ)⁻¹))) atTop (𝓝 0) := by
      simpa using ysL.max hL
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hM
    rw [A.nm]
    exact max_le_max (x1 n) (x2 n)
  have hsum : Summable xs := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (by rwa [Nat.cofinite_eq_atTop])
  obtain ⟨x, hx⟩ := hsum
  have hx1 := hx.map A.a1 (AnnulusCarryBound.continuous_firstRestriction A)
  have hxf := hx.map A.fa (AnnulusCarryBound.continuous_annulus_frob A hp0)
  refine ⟨x, ?_, ?_, ?_⟩
  · have hd := (hxf.sub hx1).tendsto_sum_nat
    have he : ∀ n, ∑ i ∈ Finset.range n, ((A.fa ∘ xs) i - (A.a1 ∘ xs) i) = y - ys n := by
      intro n
      induction n with
      | zero => simp [hys]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, ysS]
        have := h1 (ys n)
        simp only [Function.comp, hxs]
        rw [this]; ring
    simp only [he] at hd
    have h0 : Tendsto (fun n => y - ys n) atTop (𝓝 (y - 0)) := tendsto_const_nhds.sub ysT
    rw [sub_zero] at h0
    exact tendsto_nhds_unique hd h0
  · exact AnnulusCarryBound.normHasSum (norm_nonneg _) hx1 (fun n => (h2 _).trans (ysC n))
  · rw [← AnnulusCarryBound.norm_frobenius_annulus]
    refine AnnulusCarryBound.normHasSum (norm_nonneg _) hxf (fun n => ?_)
    simp only [Function.comp]
    rw [AnnulusCarryBound.norm_frobenius_annulus]
    exact (h3 _).trans (ysC n)

end PhiModuleTheory.C
end
section

open Filter Topology

namespace PhiModuleTheory.C
namespace OneUnitFrobeniusCoboundary
open PolynomialCoeffBound AnnulusCarryBound

section gen
variable {p : ℕ} {F : Type} [NormedField F]

theorem normOne (A : AnnulusRings p F) : ‖(1 : A.B)‖ ≤ 1 := by
  have h := A.term1 1 0
  have h2 := A.term2 1 0
  simp only [map_one, zpow_zero, Units.val_one, mul_one, norm_one] at h h2
  rw [A.nm, map_one, map_one, h, h2, max_self]

theorem normLt (A : AnnulusRings p F) (x : A.B) (h1 : ‖A.a1 x‖ < 1) (h2 : ‖A.a2 x‖ ^ p < 1) :
    ‖x‖ < 1 := by
  rw [A.nm]
  refine max_lt h1 ?_
  by_contra h
  exact absurd h2 (not_lt.mpr (one_le_pow₀ (not_lt.mp h)))

end gen

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F]

theorem picStep (A : AnnulusRings p F) (hI : A.HasIndexTheory) (hAS : T.AnnulusArtinSchreier p F) (z : A.B1) :
    ∃ (x : A.B) (z' : A.B1), ‖z‖ < 1 → ‖A.a1 x‖ ≤ ‖z‖ ∧ ‖A.a2 x‖ ^ p ≤ ‖z‖ ∧ ‖z'‖ ≤ ‖z‖ ^ 2 ∧
      (1 + z') * A.a1 (1 - x) = (1 + z) * A.fa (1 - x) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  by_cases hz : ‖z‖ < 1
  swap
  · exact ⟨0, 0, fun h => absurd h hz⟩
  obtain ⟨x, hx, h1, h2⟩ := hAS A z
  have hxn : ‖x‖ < 1 := normLt A x (h1.trans_lt hz) (h2.trans_lt hz)
  set v : A.Bˣ := Units.oneSub x hxn with hv
  have hvv : (v : A.B) = 1 - x := rfl
  set w : A.B1ˣ := Units.map (A.a1 : A.B →* A.B1) v with hw
  have hwv : (w : A.B1) = A.a1 (1 - x) := by rw [← hvv]; rfl
  set z' : A.B1 := (1 + z) * A.fa (1 - x) * ((w⁻¹ : A.B1ˣ) : A.B1) - 1 with hz'
  have hrel : (1 + z') * A.a1 (1 - x) = (1 + z) * A.fa (1 - x) := by
    rw [hz', ← hwv]
    simp only [add_sub_cancel, mul_assoc, Units.inv_mul, mul_one]
  refine ⟨x, z', fun _ => ⟨h1, h2, ?_, hrel⟩⟩
  have hone := hI.s1.one
  have hm := hI.s1.mul
  have hw1 : ‖A.a1 (1 - x)‖ = 1 := by
    rw [map_sub, map_one]
    apply le_antisymm
    · refine (ultrametric_norm_sub_le_max₁₃ _ _).trans (max_le hone.le ?_)
      exact (h1.trans hz.le)
    · by_contra hlt
      rw [not_le] at hlt
      have : ‖(1 : A.B1)‖ < 1 := by
        have e : (1 : A.B1) = (1 - A.a1 x) + A.a1 x := by ring
        rw [e]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt (h1.trans_lt hz))
      exact absurd hone this.ne
  have key : z' * A.a1 (1 - x) = -(z * (A.a1 x + z)) := by
    have e1 : z' * A.a1 (1 - x) = (1 + z) * A.fa (1 - x) - A.a1 (1 - x) := by
      rw [← hrel]; ring
    rw [e1]
    simp only [map_sub, map_one]
    rw [hx.symm]
    ring
  have : ‖z'‖ = ‖z * (A.a1 x + z)‖ := by
    have := congrArg norm key
    rwa [hm, hw1, mul_one, norm_neg] at this
  rw [this, hm, sq]
  gcongr
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 le_rfl)

theorem picOne (A : AnnulusRings p F) (hI : A.HasIndexTheory) (hAS : T.AnnulusArtinSchreier p F) (z : A.B1) (hz : ‖z‖ < 1) :
    ∃ v : A.Bˣ, (1 + z) * A.fa v = A.a1 v := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  choose gx gz hg using picStep A hI hAS
  set zs : ℕ → A.B1 := fun n => gz^[n] z with hzs
  have zsS : ∀ n, zs (n + 1) = gz (zs n) := fun n => Function.iterate_succ_apply' gz n z
  set xs : ℕ → A.B := fun n => gx (zs n) with hxs
  set c : ℝ := ‖z‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  have zsB : ∀ n, ‖zs n‖ ≤ c ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp [hzs, hc]
    | succ n ih =>
      have hlt : ‖zs n‖ < 1 := ih.trans_lt (pow_lt_one₀ hc0 hz (by omega))
      rw [zsS]
      refine (hg _ hlt).2.2.1.trans ?_
      have h1 : ‖zs n‖ ≤ c := ih.trans (by simpa using pow_le_pow_of_le_one hc0 hz.le (by omega : 1 ≤ n + 1))
      calc ‖zs n‖ ^ 2 = ‖zs n‖ * ‖zs n‖ := sq _
        _ ≤ c ^ (n + 1) * c := by gcongr
        _ = _ := by ring
  have zsC : ∀ n, ‖zs n‖ ≤ c := fun n => (zsB n).trans
    (by simpa using pow_le_pow_of_le_one hc0 hz.le (by omega : 1 ≤ n + 1))
  have zsLt : ∀ n, ‖zs n‖ < 1 := fun n => (zsC n).trans_lt hz
  have zsL : Tendsto (fun n => c ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hz).comp (tendsto_add_atTop_nat 1)
  have zsT : Tendsto zs atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) zsB zsL
  have x1 : ∀ n, ‖A.a1 (xs n)‖ ≤ c ^ (n + 1) := fun n => (hg _ (zsLt n)).1.trans (zsB n)
  have x2 : ∀ n, ‖A.a2 (xs n)‖ ≤ (c ^ (n + 1)) ^ ((p : ℝ)⁻¹) := by
    intro n
    have hb := (hg _ (zsLt n)).2.1.trans (zsB n)
    have := Real.rpow_le_rpow (by positivity) hb (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (norm_nonneg _) hp0.ne'] at this
  have xsT : Tendsto xs atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hL : Tendsto (fun n => (c ^ (n + 1)) ^ ((p : ℝ)⁻¹)) atTop (𝓝 0) := by
      have := zsL.rpow_const (p := (p : ℝ)⁻¹) (Or.inr (by positivity))
      rwa [Real.zero_rpow (by positivity)] at this
    have hM : Tendsto (fun n => max (c ^ (n + 1)) ((c ^ (n + 1)) ^ ((p : ℝ)⁻¹))) atTop (𝓝 0) := by
      simpa using zsL.max hL
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hM
    rw [A.nm]
    exact max_le_max (x1 n) (x2 n)
  set d : ℝ := max c (c ^ ((p : ℝ)⁻¹)) with hd
  have hd0 : 0 ≤ d := hc0.trans (le_max_left _ _)
  have hd1 : d < 1 := max_lt hz (Real.rpow_lt_one hc0 hz (by positivity))
  have xsD : ∀ n, ‖xs n‖ ≤ d := by
    intro n
    have hcn : c ^ (n + 1) ≤ c := by
      simpa using pow_le_pow_of_le_one hc0 hz.le (by omega : 1 ≤ n + 1)
    rw [A.nm]
    refine max_le_max ((x1 n).trans hcn) ((x2 n).trans ?_)
    exact Real.rpow_le_rpow (by positivity) hcn (by positivity)
  set Vs : ℕ → A.B := fun n => ∏ k ∈ Finset.range n, (1 - xs k) with hVs
  have VsS : ∀ n, Vs (n + 1) = Vs n * (1 - xs n) := fun n => Finset.prod_range_succ _ n
  have V1 : ∀ n, ‖Vs n - 1‖ ≤ d := by
    intro n
    induction n with
    | zero => simpa [hVs] using hd0
    | succ n ih =>
      have hn : ‖Vs n‖ ≤ 1 := by
        have e : Vs n = (Vs n - 1) + 1 := by ring
        rw [e]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (ih.trans hd1.le) (normOne A))
      have e : Vs (n + 1) - 1 = (Vs n - 1) - Vs n * xs n := by rw [VsS]; ring
      rw [e]
      refine (ultrametric_norm_sub_le_max₁₃ _ _).trans (max_le ih ?_)
      calc ‖Vs n * xs n‖ ≤ ‖Vs n‖ * ‖xs n‖ := norm_mul_le _ _
        _ ≤ 1 * d := by gcongr; exact xsD n
        _ = d := one_mul d
  have Vb : ∀ n, ‖Vs n‖ ≤ 1 := by
    intro n
    have e : Vs n = (Vs n - 1) + 1 := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((V1 n).trans hd1.le) (normOne A))
  have Vc : CauchySeq Vs := by
    apply NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hxn : Tendsto (fun n => ‖xs n‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp xsT
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hxn
    have e : Vs (n + 1) - Vs n = - (Vs n * xs n) := by rw [VsS]; ring
    rw [e, norm_neg]
    calc ‖Vs n * xs n‖ ≤ ‖Vs n‖ * ‖xs n‖ := norm_mul_le _ _
      _ ≤ 1 * ‖xs n‖ := by gcongr; exact Vb n
      _ = _ := one_mul _
  obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete Vc
  have hVd : ‖1 - V‖ ≤ d := by
    have h0 : Tendsto (fun n => ‖1 - Vs n‖) atTop (𝓝 ‖1 - V‖) :=
      (tendsto_const_nhds.sub hV).norm
    refine le_of_tendsto' h0 (fun n => ?_)
    rw [norm_sub_rev]
    exact V1 n
  have rel : ∀ n, (1 + zs n) * A.a1 (Vs n) = (1 + z) * A.fa (Vs n) := by
    intro n
    induction n with
    | zero => simp [hzs, hVs]
    | succ n ih =>
      have h := (hg _ (zsLt n)).2.2.2
      rw [← zsS] at h
      rw [VsS, map_mul, map_mul]
      change (1 + zs (n + 1)) * (A.a1 (Vs n) * A.a1 (1 - xs n)) = _
      linear_combination (A.a1 (Vs n)) * h + (A.fa (1 - xs n)) * ih
  refine ⟨Units.oneSub (1 - V) (hVd.trans_lt hd1), ?_⟩
  have hval : ((Units.oneSub (1 - V) (hVd.trans_lt hd1) : A.Bˣ) : A.B) = V := by
    change 1 - (1 - V) = V
    ring
  rw [hval]
  have t1 : Tendsto (fun n => (1 + zs n) * A.a1 (Vs n)) atTop (𝓝 ((1 + 0) * A.a1 V)) :=
    (tendsto_const_nhds.add zsT).mul (((continuous_firstRestriction A).tendsto V).comp hV)
  have t2 : Tendsto (fun n => (1 + z) * A.fa (Vs n)) atTop (𝓝 ((1 + z) * A.fa V)) :=
    tendsto_const_nhds.mul (((continuous_annulus_frob A hp0).tendsto V).comp hV)
  simp only [rel] at t1
  have := tendsto_nhds_unique t2 t1
  simpa using this

end OneUnitFrobeniusCoboundary
end PhiModuleTheory.C
end
section

open Filter Topology

namespace PhiModuleTheory.C
namespace AnnulusLeadingTermNorm
open PolynomialCoeffBound AnnulusCarryBound OneUnitFrobeniusCoboundary

section gen
variable {p : ℕ} {F : Type} [NormedField F] (A : AnnulusRings p F)

theorem normSumLt {E ι : Type} [NormedAddCommGroup E] [IsUltrametricDist E] (s : Finset ι)
    (f : ι → E) {C : ℝ} (hC : 0 < C) (h : ∀ i ∈ s, ‖f i‖ < C) : ‖∑ i ∈ s, f i‖ < C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem power_eq_restrict_term (k : ℤ) : A.pw k = A.a1 (A.trm 1 k) := by
  simp [AnnulusRings.pw, AnnulusRings.trm]

theorem uniformizerPow_add₇ (m n : ℤ) : A.pw (m + n) = A.pw m * A.pw n := by
  simp [AnnulusRings.pw, zpow_add]

theorem power_zero_eq_one : A.pw 0 = 1 := by simp [AnnulusRings.pw]

theorem uniformizer_pow_neg_mul_self (k : ℤ) : A.pw (-k) * A.pw k = 1 := by
  rw [← uniformizerPow_add₇, neg_add_cancel, power_zero_eq_one]

theorem lead (s1 : A.Side A.a1 (A.ρ ^ p)) (u : A.B1) (hu : IsUnit u) :
    ∃ (a : F) (z : A.B1), a ≠ 0 ∧ ‖z‖ < 1 ∧
      u = A.a1 (A.tm a) * A.pw (A.lo1 u) * (1 + z) := by
  classical
  obtain ⟨hne, hlh⟩ := (s1.unit u).mp hu
  have hup : 0 < ‖u‖ := norm_pos_iff.mpr hne
  obtain ⟨x, hx⟩ := A.dense1 u ‖u‖ hup
  obtain ⟨hlo, -, hall⟩ := s1.spec u x hx
  set k : ℤ := A.lo A.a1 (A.ρ ^ p) u with hk
  have hk1 : A.lo1 u = k := rfl
  set a : F := x k with ha
  have hr := rpos A
  have hrk := zpow_pos hr k
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_mul] at hlo
    exact hup.ne hlo
  set T0 : A.B1 := A.a1 (A.trm a k) with hT
  have hTn : ‖T0‖ = ‖u‖ := by
    rw [← hlo]; exact A.term1 a k
  set g : A.B1 := A.a1 (A.trm a⁻¹ (-k)) with hg
  have hTg : T0 * g = 1 := by
    rw [hT, hg, ← map_mul]
    have : A.trm a k * A.trm a⁻¹ (-k) = 1 := by
      simp only [AnnulusRings.trm]
      have e : A.tm a * ((A.π ^ k : A.Bˣ) : A.B) * (A.tm a⁻¹ * ((A.π ^ (-k) : A.Bˣ) : A.B)) =
          A.tm (a * a⁻¹) * (((A.π ^ k * A.π ^ (-k) : A.Bˣ)) : A.B) := by
        rw [map_mul, Units.val_mul]; ring
      rw [e, mul_inv_cancel₀ ha0, map_one, zpow_neg, mul_inv_cancel]
      simp
    rw [this, map_one]
  have hsplit : u - T0 = (u - A.a1 (A.ds x)) +
      ∑ i ∈ x.support.erase k, A.a1 (A.trm (x i) i) := by
    have h1 : A.a1 (A.ds x) = T0 + ∑ i ∈ x.support.erase k, A.a1 (A.trm (x i) i) := by
      have hkm : k ∈ x.support := by
        rw [Finsupp.mem_support_iff]; exact ha0
      rw [digitSum_eq_sum_term, map_sum, ← Finset.add_sum_erase _ _ hkm]
    rw [h1]; ring
  have hlt : ‖u - T0‖ < ‖u‖ := by
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx ?_)
    refine normSumLt _ _ hup fun i hi => ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    change ‖A.a1 (A.tm _ * _)‖ < _
    rw [A.term1]
    have hle : ‖x i‖ * (A.ρ ^ p) ^ i ≤ ‖u‖ := s1.le u x hx i
    refine lt_of_le_of_ne hle fun heq => hik ?_
    obtain ⟨h3, h4⟩ := hall i heq
    rw [← hlh] at h4
    omega
  have hgn : ‖T0‖ * ‖g‖ = 1 := by rw [← s1.mul, hTg, s1.one]
  refine ⟨a, (u - T0) * g, ha0, ?_, ?_⟩
  · rw [s1.mul, ← hgn, hTn]
    have hg0 : 0 < ‖g‖ := by
      by_contra h
      have : ‖g‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
      rw [this, mul_zero] at hgn
      exact zero_ne_one hgn
    gcongr
  · rw [hk1, power_eq_restrict_term]
    have e : A.a1 (A.tm a) * A.a1 (A.trm 1 k) = T0 := by
      rw [hT, ← map_mul]; simp [AnnulusRings.trm]
    rw [e]
    linear_combination (-(u - T0)) * hTg
end gen

section main
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsAlgClosed F]

theorem existsNorm (A : AnnulusRings p F) : ∃ x : F, A.ρ ^ p < ‖x‖ ∧ ‖x‖ < A.ρ := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt_one F
  set l : ℝ := Real.log ‖c‖ with hl
  have hl0 : l < 0 := Real.log_neg hc0 hc1
  set L : ℝ := Real.log A.ρ with hL
  have hL0 : L < 0 := Real.log_neg A.ρ0 A.ρ1
  have hq0 : 0 < L / l := div_pos_of_neg_of_neg hL0 hl0
  have hpr : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hab : L / l < p * (L / l) := by nlinarith
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hab
  have hr0 : (0 : ℝ) < r := hq0.trans hr1
  have hrq : 0 < r := by exact_mod_cast hr0
  have hnum : 0 < r.num := Rat.num_pos.mpr hrq
  have hden : 0 < r.den := r.den_pos
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ r.num.toNat) hden
  have hc : c ≠ 0 := norm_pos_iff.mp hc0
  have hyn : y ≠ 0 := by
    intro h
    rw [h, zero_pow hden.ne'] at hy
    exact pow_ne_zero _ hc hy.symm
  have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hyn
  have hlog : (r.den : ℝ) * Real.log ‖y‖ = r.num.toNat * l := by
    have := congrArg (fun t : F => Real.log ‖t‖) hy
    simpa [norm_pow, Real.log_pow] using this
  have hnn : ((r.num.toNat : ℕ) : ℝ) = r * r.den := by
    have h1 : ((r.num.toNat : ℤ)) = r.num := Int.toNat_of_nonneg hnum.le
    have h2 : ((r.num.toNat : ℕ) : ℚ) = r * r.den := by
      rw [Rat.mul_den_eq_num]
      exact_mod_cast h1
    exact_mod_cast h2
  have hd0 : (0 : ℝ) < r.den := by exact_mod_cast hden
  have hly : Real.log ‖y‖ = r * l := by
    rw [hnn] at hlog
    have : (r.den : ℝ) * (Real.log ‖y‖ - r * l) = 0 := by linear_combination hlog
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hd0.ne'
    · linarith
  have h1 : r * l < L := by
    have := (div_lt_iff_of_neg hl0).mp hr1
    exact this
  have h2 : p * L < r * l := by
    have e : (p : ℝ) * (L / l) = (p * L) / l := by ring
    rw [e] at hr2
    exact (lt_div_iff_of_neg hl0).mp hr2
  refine ⟨y, ?_, ?_⟩
  · rw [← Real.log_lt_log_iff (pow_pos A.ρ0 p) hyp, Real.log_pow, hly]
    exact h2
  · rw [← Real.log_lt_log_iff hyp A.ρ0, hly]
    exact h1
end main

end AnnulusLeadingTermNorm
end PhiModuleTheory.C
end
section

namespace PhiModuleTheory.C
open AnnulusCarryBound AnnulusLeadingTermNorm

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem tPic (h1 : T.AnnulusIndexTheory p F) (h2 : T.AnnulusArtinSchreier p F) : T.PhiModulePicard p F := by
  intro A u hu
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hI := h1 A
  obtain ⟨a, z, ha, hz, hu'⟩ := lead A hI.s1 u hu
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (by omega : 0 < p - 1)
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hb
    exact inv_ne_zero ha hb.symm
  obtain ⟨v, hv⟩ := OneUnitFrobeniusCoboundary.picOne A hI h2 z hz
  have hab : a * b ^ p = b := by
    have e : b ^ p = b ^ (p - 1) * b := by
      rw [← pow_succ]; congr 1; omega
    rw [e, hb, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  refine ⟨Units.map (A.tm : F →* A.B) (Units.mk0 b hb0) * v, ?_⟩
  have e : ((Units.map (A.tm : F →* A.B) (Units.mk0 b hb0) * v : A.Bˣ) : A.B) = A.tm b * v := by
    simp
  rw [e, map_mul, map_mul, frobenius_teichmuller₇]
  have hbm : A.a1 (A.tm a) * A.a1 (A.tm (b ^ p)) = A.a1 (A.tm b) := by
    rw [← map_mul, ← map_mul, hab]
  linear_combination (A.a1 (A.tm (b ^ p)) * A.fa v) * hu' +
    (A.pw (A.lo1 u) * (1 + z) * A.fa v) * hbm + (A.pw (A.lo1 u) * A.a1 (A.tm b)) * hv

theorem abstractPeriodExists_of_indexTheory_tPic (h1 : T.AnnulusIndexTheory p F) (h2 : T.PhiModulePicard p F) : T.AbstractPeriodExists p F := by
  intro A x hx1 hx2
  have hI := h1 A
  have s1 := hI.s1
  have s2 := hI.s2
  have hxp : 0 < ‖x‖ := (pow_pos A.ρ0 p).trans hx1
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxp
  have e0 : A.trm x 0 = A.tm x := by simp [AnnulusRings.trm]
  have e1 : A.trm 1 1 = (A.π : A.B) := by simp [AnnulusRings.trm]
  have n11 : ‖A.a1 (A.trm 1 1)‖ = A.ρ ^ p := by
    have := A.term1 1 1
    simpa [AnnulusRings.trm] using this
  have n21 : ‖A.a2 (A.trm 1 1)‖ = A.ρ := by
    have := A.term2 1 1
    simpa [AnnulusRings.trm] using this
  have n10 : ‖A.a1 (A.trm x 0)‖ = ‖x‖ := by
    have := A.term1 x 0
    simpa [AnnulusRings.trm] using this
  have n20 : ‖A.a2 (A.trm x 0)‖ = ‖x‖ := by
    have := A.term2 x 0
    simpa [AnnulusRings.trm] using this
  set ξ : A.B := (A.π : A.B) - A.tm x with hξ
  have d1 : A.a1 ξ = -(A.a1 (A.trm x 0)) + A.a1 (A.trm 1 1) := by
    rw [e0, e1, hξ, map_sub]; ring
  have d2 : A.a2 ξ = A.a2 (A.trm 1 1) + -(A.a2 (A.trm x 0)) := by
    rw [e0, e1, hξ, map_sub]; ring
  have l1 := s1.pert (-(A.a1 (A.trm x 0))) (A.a1 (A.trm 1 1)) (by rw [norm_neg, n11, n10]; exact hx1)
  have l2 := s2.pert (A.a2 (A.trm 1 1)) (-(A.a2 (A.trm x 0))) (by rw [norm_neg, n21, n20]; exact hx2)
  rw [← d1] at l1
  rw [← d2] at l2
  have m1 := s1.neg (A.a1 (A.trm x 0))
  have t1 := s1.trm x 0 hx0
  have t2 := s2.trm 1 1 one_ne_zero
  have lo1v : A.lo1 (A.a1 ξ) = 0 := by
    change A.lo A.a1 (A.ρ ^ p) (A.a1 ξ) = 0
    rw [l1.1, m1.1, t1.1]
  have hi1v : A.hi1 (A.a1 ξ) = 0 := by
    change A.hi A.a1 (A.ρ ^ p) (A.a1 ξ) = 0
    rw [l1.2, m1.2, t1.2]
  have lo2v : A.lo2 (A.a2 ξ) = 1 := by
    change A.lo A.a2 A.ρ (A.a2 ξ) = 1
    rw [l2.1, t2.1]
  have hi2v : A.hi2 (A.a2 ξ) = 1 := by
    change A.hi A.a2 A.ρ (A.a2 ξ) = 1
    rw [l2.2, t2.2]
  have hξ1 : A.a1 ξ ≠ 0 := by
    intro h
    rw [d1] at h
    have e : A.a1 (A.trm 1 1) = A.a1 (A.trm x 0) := by linear_combination h
    have := congrArg norm e
    rw [n11, n10] at this
    exact hx1.ne this
  have hξ2 : A.a2 ξ ≠ 0 := by
    intro h
    rw [d2] at h
    have e : A.a2 (A.trm 1 1) = A.a2 (A.trm x 0) := by linear_combination h
    have := congrArg norm e
    rw [n21, n20] at this
    exact hx2.ne' this
  have u1 : IsUnit (A.a1 ξ) := (s1.unit _).mpr ⟨hξ1, lo1v.trans hi1v.symm⟩
  have fξ : A.fa ξ ≠ 0 := fun h => hξ2 (A.φ.injective (by rw [map_zero]; exact h))
  have ph := hI.phi (A.a2 ξ)
  have lof : A.lo1 (A.fa ξ) = 1 := ph.1.trans lo2v
  have hif : A.hi1 (A.fa ξ) = 1 := ph.2.trans hi2v
  refine ⟨u1, ?_⟩
  obtain ⟨w, hw⟩ := u1
  set W : A.B1 := A.fa ξ * ((w⁻¹ : A.B1ˣ) : A.B1) with hWd
  have hW' : W * A.a1 ξ = A.fa ξ := by
    rw [← hw, hWd, mul_assoc, Units.inv_mul, mul_one]
  have hWne : W ≠ 0 := by
    intro h
    rw [h, zero_mul] at hW'
    exact fξ hW'.symm
  have loW : A.lo1 W = 1 := by
    have h := s1.lo_mul W (A.a1 ξ) hWne hξ1
    rw [hW'] at h
    have h' : A.lo1 (A.fa ξ) = A.lo1 W + A.lo1 (A.a1 ξ) := h
    rw [lof, lo1v] at h'
    omega
  have hiW : A.hi1 W = 1 := by
    have h := s1.hi_mul W (A.a1 ξ) hWne hξ1
    rw [hW'] at h
    have h' : A.hi1 (A.fa ξ) = A.hi1 W + A.hi1 (A.a1 ξ) := h
    rw [hif, hi1v] at h'
    omega
  have hWu : IsUnit W := (s1.unit W).mpr ⟨hWne, loW.trans hiW.symm⟩
  obtain ⟨v, hv⟩ := h2 A W hWu
  rw [loW] at hv
  refine ⟨v, ?_⟩
  rw [map_mul, map_mul]
  linear_combination (A.a1 ξ) * hv - (A.fa v) * hW'

theorem tLine (h1 : T.AnnulusIndexTheory p F) (h2 : T.AnnulusArtinSchreier p F) (h3 : T.AbstractPeriodExists p F) : T.LineBundleCohomologyTheorem p F := by
  intro A
  have hI := h1 A
  have s1 := hI.s1
  have pieceRestrictionNaturality_holds : ∀ k, A.lo1 (A.pw k) = k := by
    intro k
    rw [power_eq_restrict_term]
    exact (s1.trm 1 k one_ne_zero).1
  have pwNe : ∀ k, A.pw k ≠ 0 := by
    intro k h
    have e := uniformizer_pow_neg_mul_self A k
    rw [h, mul_zero] at e
    have := s1.one
    rw [← e, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨x, hx1, hx2⟩ := existsNorm A
  obtain ⟨hξ, u, hu⟩ := h3 A x hx1 hx2
  set t : A.B := u * ((A.π : A.B) - A.tm x) with ht
  have ht1 : IsUnit (A.a1 t) := by
    rw [ht, map_mul]
    exact (u.isUnit.map A.a1).mul hξ
  have pows : ∀ n : ℕ, IsUnit (A.a1 (t ^ n)) ∧ A.fa (t ^ n) = A.pw n * A.a1 (t ^ n) := by
    intro n
    induction n with
    | zero => simp [power_zero_eq_one]
    | succ n ih =>
      refine ⟨by rw [map_pow]; exact ht1.pow _, ?_⟩
      have e : A.pw ((n + 1 : ℕ) : ℤ) = A.pw n * A.pw 1 := by
        rw [← uniformizerPow_add₇]; simp
      rw [e, pow_succ, map_mul A.fa (t ^ n) t, ih.2, hu, map_mul A.a1 (t ^ n) t]
      ring
  have hex : ∀ k : ℤ, 0 ≤ k → ∃ f : A.B, IsUnit (A.a1 f) ∧ A.fa f = A.pw k * A.a1 f := by
    intro k hk
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    exact ⟨t ^ n, pows n⟩
  refine ⟨?_, hex, ?_⟩
  · intro k f hk hf
    by_contra hne
    have hactionNeZero : A.a1 f ≠ 0 := fun h => hne (s1.inj (by rw [h, map_zero]))
    have e1 : A.lo1 (A.fa f) = A.lo2 (A.a2 f) := (hI.phi (A.a2 f)).1
    have e2 : A.lo1 (A.pw k * A.a1 f) = A.lo1 (A.pw k) + A.lo1 (A.a1 f) :=
      s1.lo_mul _ _ (pwNe k) hactionNeZero
    have e3 : A.lo1 (A.a1 f) ≤ A.hi1 (A.a1 f) := s1.lo_le _ hactionNeZero
    have e4 := hI.cross f hne
    rw [hf, e2, pieceRestrictionNaturality_holds] at e1
    omega
  · intro k hk y
    obtain ⟨f, ⟨w, hw⟩, hf⟩ := hex k hk
    obtain ⟨z, hz, -, -⟩ := h2 A (y * ((w⁻¹ : A.B1ˣ) : A.B1))
    refine ⟨f * z, ?_⟩
    rw [map_mul, map_mul, hf]
    have e : A.pw (-k) * (A.pw k * A.a1 f * A.fa z) = A.a1 f * A.fa z := by
      linear_combination (A.a1 f * A.fa z) * uniformizer_pow_neg_mul_self A k
    rw [e, ← mul_sub, hz, ← hw, mul_comm y, Units.mul_inv_cancel_left]

end PhiModuleTheory.C
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C
open PadicHodge
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F]

def IsTilt (al : Fl p →+* F) : Prop := (∀ x, ‖al x‖ = nF x) ∧ ∀ y : F, ‖y‖ ≤ 1 → ∃ x, al x = y

structure IsBase (al : Fl p →+* F) (A : AnnulusRings p F) (j : Ainf p →+* A.B) : Prop where
  e : A.e = 1
  ρ : A.ρ ^ 3 = ‖(p : ℂ_[p])‖ ^ 2
  tm : ∀ x, j (PadicHodge.tm x) = A.tm (al x)
  le : ∀ a, ‖j a‖ ≤ 1

def SmP (κ m : ℕ) (y : BdRPlus p) : Prop :=
  ∃ r d, y = (p : BdRPlus p) ^ m * aD p r + aD p (xi p) ^ κ * d

def IsBdRPlusEmbedding {A : AnnulusRings p F} (j : Ainf p →+* A.B) (ι : A.B →+* BdRPlus p) : Prop :=
  (∀ a, ι (j a) = aD p a) ∧ ∀ κ m, ∃ ε : ℝ, 0 < ε ∧ ∀ f, ‖f‖ < ε → SmP κ m (ι f)

structure Kappa (al : Fl p →+* F) (A : AnnulusRings p F) (C : Type) [CommRing C] [Algebra ℤ_[p] C]
    (w : C) where
  P : Subring A.B1
  cl : IsClosed (P : Set A.B1)
  κ : P →+* BmaxPlusWithCoefficients p C
  mπ : A.a1 A.π ∈ P
  mπ' : A.a1 (A.π⁻¹ : A.Bˣ) ∈ P
  mt : ∀ x, A.a1 (A.tm (al x)) ∈ P
  κπ : κ ⟨_, mπ⟩ = rB p C (aR p C w)
  κt : ∀ x, κ ⟨_, mt x⟩ = rB p C (iR p C (PadicHodge.tm x))
  cont : ∀ m, ∃ ε : ℝ, 0 < ε ∧ ∀ f : P, ‖(f : A.B1)‖ < ε → IsPowMultipleOfAmax p C m (κ f)

structure IsDeRhamMap (al : Fl p →+* F) (A : AnnulusRings p F) (C : Type) [CommRing C] [Algebra ℤ_[p] C]
    (w : C) (ι : A.B →+* BdRPlusWithCoefficients p C) : Prop where
  π : ι A.π = coeffAinfToBdRPlus p C (aR p C w)
  tm : ∀ x, ι (A.tm (al x)) = coeffAinfToBdRPlus p C (iR p C (PadicHodge.tm x))
  cont : ∀ κ m, ∃ ε : ℝ, 0 < ε ∧ ∀ f, ‖f‖ < ε → IsSmallInDeRham p C κ m (ι f)

def PositiveSlopeEigenvectorsMem (A : AnnulusRings p F) (C : Type) [CommRing C] [Algebra ℤ_[p] C] (w : C)
    (ι : A.B →+* BdRPlusWithCoefficients p C) : Prop := ∃ (P : Subring A.B) (κ : P →+* BmaxPlusWithCoefficients p C),
  ∀ (d : ℕ) (f : A.B), 0 < d → A.fa f = A.pw d * A.a1 f → ∃ h : f ∈ P,
    (mφ p C).B (κ ⟨f, h⟩) = rB p C (aR p C w) ^ d * κ ⟨f, h⟩ ∧ iota p C (κ ⟨f, h⟩) = ι f

structure AinfGaussNorms (N : ℝ → Ainf p → ℝ) : Prop where
  nonneg : ∀ ρ a, 0 < ρ → ρ < 1 → 0 ≤ N ρ a ∧ N ρ a ≤ 1
  zero : ∀ ρ a, 0 < ρ → ρ < 1 → (N ρ a = 0 ↔ a = 0)
  neg : ∀ ρ a, 0 < ρ → ρ < 1 → N ρ (-a) = N ρ a
  add : ∀ ρ a b, 0 < ρ → ρ < 1 → N ρ (a + b) ≤ max (N ρ a) (N ρ b)
  mul : ∀ ρ a b, 0 < ρ → ρ < 1 → N ρ (a * b) ≤ N ρ a * N ρ b
  trm : ∀ ρ (x : Fl p) (i : ℕ) a, 0 < ρ → ρ < 1 →
    N ρ (PadicHodge.tm x * (p : Ainf p) ^ i * a) = nF x * ρ ^ i * N ρ a
  one : ∀ ρ, 0 < ρ → ρ < 1 → N ρ 1 = 1
  phi : ∀ ρ a, 0 < ρ → ρ < 1 → N (ρ ^ p) (φA a) = N ρ a ^ p
  orth : ∀ ρ (n : ℕ) (x : ℕ → Fl p) (b : Ainf p) (i : ℕ), 0 < ρ → ρ < 1 → i < n →
    nF (x i) * ρ ^ i ≤ N ρ (∑ k ∈ Finset.range n, PadicHodge.tm (x k) * (p : Ainf p) ^ k + (p : Ainf p) ^ n * b)
  dig : ∀ a : Ainf p, ∃ x : ℕ → Fl p, ∀ n, ∃ b,
    a = ∑ k ∈ Finset.range n, PadicHodge.tm (x k) * (p : Ainf p) ^ k + (p : Ainf p) ^ n * b
  existsDigitZero : ∀ (n : ℕ) (c : Fin n → Fl p) (s : Fin n → ℤ), ∃ b,
    ∑ j, (s j : Ainf p) * PadicHodge.tm (c j) - PadicHodge.tm (∑ j, (s j : Fl p) * c j) = (p : Ainf p) * b

namespace T
variable (p)
def AinfGaussNormTheorem : Prop := ∃ N : ℝ → Ainf p → ℝ, AinfGaussNorms N
def TTilt : Prop := ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : IsUltrametricDist F)
  (_ : IsAlgClosed F) (_ : CharP F p) (al : Fl p →+* F), IsTilt al
variable (F) [IsUltrametricDist F] [IsAlgClosed F] [CharP F p]
def TBase : Prop := ∀ al : Fl p →+* F, IsTilt al → ∃ (A : AnnulusRings p F) (j : Ainf p →+* A.B), IsBase al A j
def TIo : Prop := ∀ (al : Fl p →+* F) A j, IsTilt al → IsBase al A j → ∃ ι, IsBdRPlusEmbedding (A := A) j ι
def TKap : Prop := ∀ (al : Fl p →+* F) A j (C : Type) [CommRing C] [Algebra ℤ_[p] C],
  IsTilt al → IsBase al A j → Coef p C → Nonempty (Kappa al A C (p : C))
def CoordinateExtension : Prop := ∀ (al : Fl p →+* F) (A A' : AnnulusRings p F) (m : ℕ) (X : RootExtensionData A A' m)
  (C : Type) [CommRing C] [Algebra ℤ_[p] C] (w w' : C), w' ^ m = w →
  (Nonempty (Kappa al A C w) → Nonempty (Kappa al A' C w')) ∧
  ∀ ι, IsDeRhamMap al A C w ι → ∃ ι', IsDeRhamMap al A' C w' ι' ∧ ι'.comp X.β = ι
def AnnulusPeriodComparison : Prop := ∀ (al : Fl p →+* F) (A : AnnulusRings p F) (C : Type) [CommRing C] [Algebra ℤ_[p] C]
  (w : C) ι, IsTilt al → Coef p C → Nonempty (Kappa al A C w) → IsDeRhamMap al A C w ι → PositiveSlopeEigenvectorsMem A C w ι
def ModificationAtXi : Prop := ∀ (al : Fl p →+* F) (A : AnnulusRings p F) j ι, IsTilt al → IsBase al A j →
  IsBdRPlusEmbedding (A := A) j ι → ∃ t : A.B, A.fa t = A.pw 1 * A.a1 t ∧ IsUnit (A.a1 t) ∧
    Associated (ι t) (aD p (xi p)) ∧
    ∀ (n h : ℕ) (G G' : Matrix (Fin n) (Fin n) (BdRPlus p)),
      G * G' = aD p (xi p) ^ h • (1 : Matrix (Fin n) (Fin n) _) →
      ∃ (S S' : Matrix (Fin n) (Fin n) A.B) (γ : GL (Fin n) (BdRPlus p)),
        S * S' = t ^ h • (1 : Matrix (Fin n) (Fin n) _) ∧ S.map ι = G * γ.val
end T
end PhiModuleTheory.C
end
section

namespace PhiModuleTheory.C
namespace AnnulusPeriodRelation
open PadicHodge Ideal

variable {p : ℕ} [Fact p.Prime] {C : Type} [CommRing C] [Algebra ℤ_[p] C]

theorem haus_zero {R : Type} [CommRing R] {c x : R} (hc : IsHausdorff (span {c}) R)
    (h : ∀ n : ℕ, c ^ n ∣ x) : x = 0 := by
  refine hc.haus x fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact h n

theorem padicFiltration_add_mem {m : ℕ} {y z : BmaxPlusWithCoefficients p C} (h : IsPowMultipleOfAmax p C m y) (h' : IsPowMultipleOfAmax p C m z) :
    IsPowMultipleOfAmax p C m (y + z) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [map_add, mul_add]⟩

theorem padicFiltration_neg_mem {m : ℕ} {y : BmaxPlusWithCoefficients p C} (h : IsPowMultipleOfAmax p C m y) : IsPowMultipleOfAmax p C m (-y) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨-a, by rw [map_neg, mul_neg]⟩

theorem padicFiltration_frobenius_mem {m : ℕ} {y : BmaxPlusWithCoefficients p C} (h : IsPowMultipleOfAmax p C m y) : IsPowMultipleOfAmax p C m ((mφ p C).B y) := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨(mφ p C).M a, ?_⟩
  rw [map_mul, map_pow, map_natCast]
  congr 1
  exact IsLocalization.map_eq _ _

theorem eq_zero_of_forall_padicFiltration_mem (hM : T.AmaxCoefficientProperties p C) {y : BmaxPlusWithCoefficients p C} (h : ∀ m, IsPowMultipleOfAmax p C m y) : y = 0 := by
  have hp : (p : AmaxWithCoefficients p C) ∈ nonZeroDivisors (AmaxWithCoefficients p C) :=
    mem_nonZeroDivisors_iff_right.2 fun x hx => hM.tf x (by rwa [mul_comm])
  have hi : Function.Injective (algebraMap (AmaxWithCoefficients p C) (BmaxPlusWithCoefficients p C)) :=
    IsLocalization.injective (M := Submonoid.powers (p : AmaxWithCoefficients p C)) _
      (Submonoid.powers_le.2 hp)
  obtain ⟨z, rfl⟩ := h 0
  have : z = 0 := by
    refine haus_zero (c := (p : AmaxWithCoefficients p C)) hM.complete.toIsHausdorff fun n => ?_
    obtain ⟨w, hw⟩ := h n
    refine ⟨w, hi ?_⟩
    rw [map_mul, map_pow, map_natCast, ← hw]
    simp
  simp [this]

theorem deRhamSmall_add {κ m : ℕ} {y z : BdRPlusWithCoefficients p C} (h : IsSmallInDeRham p C κ m y) (h' : IsSmallInDeRham p C κ m z) :
    IsSmallInDeRham p C κ m (y + z) := by
  obtain ⟨r, d, rfl⟩ := h
  obtain ⟨r', d', rfl⟩ := h'
  exact ⟨r + r', d + d', by rw [map_add]; ring⟩

theorem deRhamSmall_map_of_padicFiltration_mem (ι : BmaxPlusWithCoefficients p C →+* BdRPlusWithCoefficients p C) (hι : IsIota p C ι) {κ m : ℕ} {y : BmaxPlusWithCoefficients p C}
    (h : IsPowMultipleOfAmax p C (m + κ) y) : IsSmallInDeRham p C κ m (ι y) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨r, d, e⟩ := hι.2 κ ((p : BmaxPlusWithCoefficients p C) ^ κ * algebraMap _ _ a) ⟨a, rfl⟩
  refine ⟨r, (p : BdRPlusWithCoefficients p C) ^ m * d, ?_⟩
  have : (p : BmaxPlusWithCoefficients p C) ^ (m + κ) * algebraMap _ _ a =
      (p : BmaxPlusWithCoefficients p C) ^ m * ((p : BmaxPlusWithCoefficients p C) ^ κ * algebraMap _ _ a) := by ring
  rw [this, map_mul, e, map_pow, map_natCast]
  ring

theorem d_zero (hD : T.DeRhamRingEmbedding p C) {y : BdRPlusWithCoefficients p C} (h : ∀ κ m, IsSmallInDeRham p C κ m y) : y = 0 :=
  haus_zero (c := xiD p C) hD.complete.toIsHausdorff fun κ => hD.sep κ y (h κ)

section rel
variable {F : Type} [NontriviallyNormedField F] {al : Fl p →+* F} {A : AnnulusRings p F} {w : C}
  (K : Kappa al A C w)

def IsKappaValue (b : A.B1) (y : BmaxPlusWithCoefficients p C) : Prop := ∃ h : b ∈ K.P, K.κ ⟨b, h⟩ = y

variable {K}
theorem rel_add {b b' : A.B1} {y y' : BmaxPlusWithCoefficients p C} (h : IsKappaValue K b y) (h' : IsKappaValue K b' y') :
    IsKappaValue K (b + b') (y + y') := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨h2, rfl⟩ := h'
  exact ⟨add_mem h1 h2, by rw [← map_add]; rfl⟩

theorem rel_mul {b b' : A.B1} {y y' : BmaxPlusWithCoefficients p C} (h : IsKappaValue K b y) (h' : IsKappaValue K b' y') :
    IsKappaValue K (b * b') (y * y') := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨h2, rfl⟩ := h'
  exact ⟨mul_mem h1 h2, by rw [← map_mul]; rfl⟩

theorem rel_neg {b : A.B1} {y : BmaxPlusWithCoefficients p C} (h : IsKappaValue K b y) : IsKappaValue K (-b) (-y) := by
  obtain ⟨h1, rfl⟩ := h
  exact ⟨neg_mem h1, by rw [← map_neg]; rfl⟩

theorem rel_one : IsKappaValue K 1 1 := ⟨one_mem _, map_one K.κ⟩
theorem rel_zero : IsKappaValue K 0 0 := ⟨zero_mem _, map_zero K.κ⟩

theorem rel_sub {b b' : A.B1} {y y' : BmaxPlusWithCoefficients p C} (h : IsKappaValue K b y) (h' : IsKappaValue K b' y') :
    IsKappaValue K (b - b') (y - y') := by
  simpa [sub_eq_add_neg] using rel_add h (rel_neg h')

theorem rel_uniq {b : A.B1} {y y' : BmaxPlusWithCoefficients p C} (h : IsKappaValue K b y) (h' : IsKappaValue K b y') : y = y' := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨h2, rfl⟩ := h'
  rfl

theorem rel_small (m : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ (b : A.B1) (y : BmaxPlusWithCoefficients p C), IsKappaValue K b y → ‖b‖ < ε →
    IsPowMultipleOfAmax p C m y := by
  obtain ⟨ε, h0, h⟩ := K.cont m
  refine ⟨ε, h0, fun b y hr hb => ?_⟩
  obtain ⟨h1, rfl⟩ := hr
  exact h ⟨b, h1⟩ hb

theorem rel_pi : IsKappaValue K (A.a1 A.π) (rB p C (aR p C w)) := ⟨K.mπ, K.κπ⟩
theorem rel_pi' : ∃ y, IsKappaValue K (A.a1 (A.π⁻¹ : A.Bˣ)) y := ⟨_, K.mπ', rfl⟩
theorem isKappaValue_teichmuller (x : Fl p) : IsKappaValue K (A.a1 (A.tm (al x))) (rB p C (iR p C (PadicHodge.tm x))) :=
  ⟨K.mt x, K.κt x⟩
end rel
end AnnulusPeriodRelation
end PhiModuleTheory.C
end
