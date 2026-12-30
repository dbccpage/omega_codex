import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian MvPolynomial
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar Family Same)
open VersalFamily (Framed sp PP IsCoords Univ Versal Data)

attribute [local instance] MvPolynomial.gradedAlgebra

def ForallGoodLevelThree (p : ∀ {g n : ℕ}, Par g n 3 → Prop) : Prop := ∀ (g n : ℕ) (m : Par g n 3), n + 1 = 3 ^ g → Good m → p m

def ANormal : Prop := ForallGoodLevelThree fun {_ n} m => ∀ (e : ℕ) (f), 0 < e → IsClassicalThetaFunction (3 * e) m.1 m.2.1 f →
  ∃ Q : MvPolynomial (Fin (n + 1)) ℂ, Q.IsHomogeneous e ∧ ∀ z, f z = eval (ProjectiveMapComplex m z) Q

def ALefschetz : Prop := ForallGoodLevelThree fun {g _} m => (∀ z w, Same (ProjectiveMapComplex m z) (ProjectiveMapComplex m w) ↔ ∃ a : HomologyBasisIndex g → ℤ, z = w + pos m.1 fun i => a i) ∧
  ∀ z v (c : ℂ), fderiv ℂ (ProjectiveMapComplex m) z v = c • ProjectiveMapComplex m z → v = 0

def ZClosed {V : Type} {n : ℕ} (P : V → Fin (n + 1) → ℂ) : Prop := ∀ x : Fin (n + 1) → ℂ, x ≠ 0 →
  (∀ (e : ℕ) (Q : MvPolynomial (Fin (n + 1)) ℂ), Q.IsHomogeneous e → (∀ z, eval (P z) Q = 0) → eval x Q = 0) → ∃ z, Same x (P z)

def ChowTheoremLevelThree : Prop := ForallGoodLevelThree fun m => ZClosed (ProjectiveMapComplex m)

def SubLaw {V : Type} [Sub V] {n : ℕ} (P : V → Fin (n + 1) → ℂ) : Prop := ∀ z₀ w₀,
  ∃ (G : Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ) (c : V → V → ℂ) (a b : ℕ), c z₀ w₀ ≠ 0 ∧
    ∀ (z w) (s t : ℂ) (j), eval (Sum.elim (s • P z) (t • P w)) (G j) = s ^ a * t ^ b * c z w * P (z - w) j

def AdditionFormulasLevelThree : Prop := ForallGoodLevelThree fun m => SubLaw (ProjectiveMapComplex m)

def RegularCoordinatesMorphism : Prop := ∀ (N : ℕ) (T : Scheme.{0}) (t : T ⟶ Spec (.of ℂ)) (s : SchemeHomOver (𝟙 _) t → Fin (N + 1) → ℂ),
  IsReduced T → LocallyOfFiniteType t → (∀ x : SchemeHomOver (𝟙 _) t, ∃ (U : T.Opens) (r : Fin (N + 1) → Γ(T, U)), AppellHumbert₂.In x.1 U ∧
    ∀ y : SchemeHomOver (𝟙 _) t, AppellHumbert₂.In y.1 U → Same (fun j => AppellHumbert₂.val y.1 U (r j)) (s y)) →
  ∃ φ : T ⟶ PP ℂ N, φ ≫ ProjSpace.π ℂ N = t ∧ ∀ x, IsCoords (x.1 ≫ φ) (s x)

structure Image {V : Type} {n : ℕ} (P : V → Fin (n + 1) → ℂ) where
  Z : Scheme.{0}
  ι : Z ⟶ PP ℂ n
  closed : IsClosedImmersion ι
  integral : IsIntegral Z
  pt : V → SchemeHomOver (𝟙 _) (ι ≫ ProjSpace.π ℂ n)
  surj : Function.Surjective pt
  coords (z) : IsCoords ((pt z).1 ≫ ι) (P z)

def SImage : Prop := ∀ (g n : ℕ) (P : (Fin g → ℂ) → Fin (n + 1) → ℂ), (∀ z, AnalyticAt ℂ P z) → (∀ z, P z ≠ 0) → ZClosed P →
  Nonempty (Image P)

def DifferenceIsMorphism : Prop := ∀ (V : Type) [AddCommGroup V] (n : ℕ) (P : V → Fin (n + 1) → ℂ) (I : Image P), SubLaw P →
  ∃ δ : pullback (I.ι ≫ ProjSpace.π ℂ n) (I.ι ≫ ProjSpace.π ℂ n) ⟶ I.Z,
    δ ≫ I.ι ≫ ProjSpace.π ℂ n = pullback.fst _ _ ≫ I.ι ≫ ProjSpace.π ℂ n ∧
    ∀ z w, pullback.lift (I.pt z).1 (I.pt w).1 ((I.pt z).2.trans (I.pt w).2.symm) ≫ δ = (I.pt (z - w)).1

def SGroup : Prop := ∀ (V : Type) [AddCommGroup V] (n : ℕ) (P : V → Fin (n + 1) → ℂ) (I : Image P), SubLaw P →
  ∃ L : RelativeGroupLaw ℂ (I.ι ≫ ProjSpace.π ℂ n), L.IsCommutative ∧ AbelianSchemePropertyBundle ℂ (I.ι ≫ ProjSpace.π ℂ n) ∧
    ∀ z w, I.pt (z + w) = L.mul _ (I.pt z) (I.pt w)

def AFrame : Prop := ForallGoodLevelThree fun {g n} m => ∃ F : Frame g n 3, F.Realises m 1

def ImageUniformisedByTorus : Prop := ∀ (g n d : ℕ) (F : Frame g n d) (I : Image F.θ) (L : RelativeGroupLaw ℂ (I.ι ≫ ProjSpace.π ℂ n))
    (hc : L.IsCommutative) (hb : AbelianSchemePropertyBundle ℂ (I.ι ≫ ProjSpace.π ℂ n)),
  (∀ z w, I.pt (z + w) = L.mul _ (I.pt z) (I.pt w)) →
  ∃ (hd : _) (u : AppellHumbert₂.Unif (⟨I.Z, _, L, hc, hb, hd⟩ : AppellHumbert₂.AV g)), u.Ω = F.Ω ∧ ∀ z, u.e z = (I.pt z).1

def SFramed : Prop := ∀ (g n d : ℕ) (F : Frame g n d) (A : AppellHumbert₂.AV g) (u : AppellHumbert₂.Unif A) (ι : A.A ⟶ PP ℂ n), 0 < d → n + 1 = d ^ g →
  IsClosedImmersion ι → ι ≫ ProjSpace.π ℂ n = A.f → u.Ω = F.Ω → (∀ z, IsCoords (u.e z ≫ ι) (F.θ z)) →
  ∃ (Y : Framed g n ℂ) (j : A.A ≅ Y.A), VersalFamily.Good d Y ∧ j.hom ≫ Y.frame.toProj = ι ∧ origin Y = u.e 0 ≫ ι

def GoodLevelThreeParametersRealised : Prop := AllL fun {_ _ g d X} Φ => d = 3 → ∀ m : Par g X.n d, Good m → ∃ z T, (Φ.fr z).Realises m T

def PrincipalTorusInLevelThreeFamily : Prop := AllL fun {_ _ g d X} _ => d = 3 → ∀ Ω : AppellHumbert₂.Period g, AppellHumbert₂.Principal Ω →
  ∃ (z : Pts X) (T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) (L : AppellHumbert₂.E g ≃ₗᵢ[ℂ] AppellHumbert₂.E g), IsUnit T ∧ ∀ a, chg (X.period z) T a = L (Ω a)

end AbelianMotives.ClassicalResults₂.SiegelFamily
