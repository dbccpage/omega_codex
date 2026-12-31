import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.AdicCohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.ConstantSheaf
import Gln.Results.Clauses.AbelianVarieties.Statements.AlgebraicSteps

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian MonObj EtaleCohomologyTheory

noncomputable section
namespace MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.AbelianCuspForms (AbelianVariety)

section
variable {Λ : Type} [CommRing Λ] {X Y : Scheme.{0}}

def val (π : Y ⟶ X) {M : Type} (z : LocallyConstant (pullback π π : Scheme.{0}) M) {T : Scheme.{0}} (a b : T ⟶ Y) (h : a ≫ π = b ≫ π) : LocallyConstant T M :=
  z.comap (pullback.lift a b h).base.hom

def IsCocycle (π : Y ⟶ X) {M : Type} [Add M] (z : LocallyConstant (pullback π π : Scheme.{0}) M) : Prop :=
  ∀ (T : Scheme.{0}) (a b c : T ⟶ Y) (h : a ≫ π = b ≫ π) (h' : b ≫ π = c ≫ π), val π z a b h + val π z b c h' = val π z a c (h.trans h')

def constantSheafSection (M : ModuleCat.{0} Λ) (V : X.Etale) (m : LocallyConstant V.left M) : ((cst Λ X).obj M).obj.obj (op V) :=
  ((lcIso X M).inv.hom.app (op V)).hom m

def IsClass (π : Y ⟶ X) [Etale π] (M : ModuleCat.{0} Λ) (z : LocallyConstant (pullback π π : Scheme.{0}) M) (c : ConstantSheafCohomology X M 1) : Prop :=
  ∃ (E Q : Sh Λ X) (j : (cst Λ X).obj M ⟶ E) (p : E ⟶ Q) (w : j ≫ p = 0) (h : (ShortComplex.mk j p w).ShortExact) (q : one Λ X ⟶ Q)
    (s : E.obj.obj (op (Scheme.Etale.mk π))), c = (Ext.mk₀ q).comp h.extClass (zero_add 1) ∧
    (p.hom.app _).hom s = (q.hom.app _).hom (constantSheafSection (ModuleCat.of Λ Λ) _ (LocallyConstant.const _ (1 : Λ))) ∧
    ∀ (T : X.Etale) (a b : T ⟶ Scheme.Etale.mk π),
      (E.obj.map a.op).hom s - (E.obj.map b.op).hom s = (j.hom.app _).hom (constantSheafSection M T (val π z a.left b.left ((e_w a).trans (e_w b).symm)))
end

def CechCohomologyIsKernel : Prop := ∀ (Λ : Type) [CommRing Λ] (M : ModuleCat.{0} Λ) (X Y : Scheme.{0}) (π : Y ⟶ X) [Etale π] [Surjective π],
  (∀ z, IsCocycle π z → ∃ c, IsClass π M z c) ∧ (∀ c, IsClass π M 0 c → c = 0) ∧
  (∀ z, IsClass π M z 0 → ∃ s : LocallyConstant Y M, ∀ (T : Scheme.{0}) (a b : T ⟶ Y) h, val π z a b h = s.comap a.base.hom - s.comap b.base.hom) ∧
  ∀ c, ConstantSheafCohomology.pull π M 1 c = 0 → ∃ z, IsCocycle π z ∧ IsClass π M z c

def CechClassAdditiveNatural : Prop := ∀ (Λ : Type) [CommRing Λ] (M : ModuleCat.{0} Λ) (X Y : Scheme.{0}) (π : Y ⟶ X) [Etale π] z c, IsClass π M z c →
  (∀ z' c', IsClass π M z' c' → IsClass π M (z + z') (c + c')) ∧ (∀ (N : ModuleCat.{0} Λ) (a : M ⟶ N), IsClass π N (z.map a) (ConstantSheafCohomology.map X a 1 c)) ∧
  ∀ (X' Y' : Scheme.{0}) (π' : Y' ⟶ X') [Etale π'] (g : X' ⟶ X) (g' : Y' ⟶ Y), g' ≫ π = π' ≫ g → ∀ h,
    IsClass π' M (val π z (pullback.fst π' π' ≫ g') (pullback.snd π' π' ≫ g') h) (ConstantSheafCohomology.pull g M 1 c)

def St_kill : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (A : AbelianVariety Ω) (ℓ n : ℕ) [Fact ℓ.Prime] (c : TorsionEtaleCohomology ℓ A.X.left n 1),
  ConstantSheafCohomology.pull (𝟙 A.X ^ ℓ ^ n).left (Zn ℓ n) 1 c = 0

section
variable {Ω : Type} [Field Ω] {Λ : Type} [CommRing Λ]

def Torsion (A : AbelianVariety Ω) (N : ℕ) : Type := {y : A.Pt // y ^ N = 1}

def IsCharacter {A : AbelianVariety Ω} {N : ℕ} {M : Type} [Add M] (χ : Torsion A N → M) : Prop := ∀ x y z : Torsion A N, z.1 = x.1 * y.1 → χ z = χ x + χ y

structure IsLevel (cl : ∀ (A : AbelianVariety Ω) (N : ℕ) (M : ModuleCat.{0} Λ), (Torsion A N → M) → ConstantSheafCohomology A.X.left M 1) : Prop where
  add (A N M χ χ') : N ≠ 0 → IsCharacter χ → IsCharacter χ' → cl A N M (χ + χ') = cl A N M χ + cl A N M χ'
  coefficients (A N M M') (a : M ⟶ M') (χ) : N ≠ 0 → IsCharacter χ → cl A N M' (a ∘ χ) = ConstantSheafCohomology.map _ a 1 (cl A N M χ)
  injective (A N M χ) : N ≠ 0 → IsCharacter χ → cl A N M χ = 0 → χ = 0
  surjective (A : AbelianVariety Ω) (N M c) : N ≠ 0 → ConstantSheafCohomology.pull (𝟙 A.X ^ N).left M 1 c = 0 → ∃ χ, IsCharacter χ ∧ cl A N M χ = c
  natural (A B : AbelianVariety Ω) (N N' M) (g g' : A.X.left ⟶ B.X.left) (s : Spec (.of Ω) ⟶ Spec (.of Ω)) (u : Torsion A N → Torsion B N') (χ) : N ≠ 0 → N' ≠ 0 →
    g' ≫ (𝟙 B.X ^ N').left = (𝟙 A.X ^ N).left ≫ g → (∀ y, y.1.left ≫ g' = s ≫ (u y).1.left) → (1 : A.Pt).left ≫ g' = s ≫ (1 : B.Pt).left →
    IsCharacter χ → IsCharacter (χ ∘ u) → cl A N M (χ ∘ u) = ConstantSheafCohomology.pull g M 1 (cl B N' M χ)
end

def St_level : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (Λ : Type) [CommRing Λ], ∃ cl, IsLevel (Ω := Ω) (Λ := Λ) cl

end MainClauses.ArithmeticGeometry.AbelGeometry
