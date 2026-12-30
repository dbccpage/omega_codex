import Gln.Results.Clauses.AbelianVarieties.Statements.AlgebraicSteps
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.GroupObject
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.EndomorphismDegree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RiemannForm
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationPicZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.ProjPresentation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.Monoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.TensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry MonObj NumberField Filter Matrix Polynomial NeronModelInfra GoodReductionJacobian

def law {R : Type} [CommRing R] (X : Over (Spec (.of R))) [h : GrpObj X] : RelativeGroupLaw R X.hom := @relativeGroupLawOfGrpObj R _ _ X.hom h
def homAsPoint {R : Type} [CommRing R] {T X : Over (Spec (.of R))} (x : T ⟶ X) : SchemeHomOver T.hom X.hom := ⟨x.left, Over.w x⟩
def Additive' {R : Type} [CommRing R] {X Y : Scheme.{0}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)} (L : RelativeGroupLaw R f) (M : RelativeGroupLaw R g) (φ : SchemeHomOver f g) : Prop :=
  ∀ {T : Scheme.{0}} (t : T ⟶ Spec (.of R)) (x y : SchemeHomOver t f),
    NeronModelInfra.schemeHomOverComp (L.mul t x y) φ = M.mul t (NeronModelInfra.schemeHomOverComp x φ) (NeronModelInfra.schemeHomOverComp y φ)

def St_law : Prop := ∀ (R : Type) [CommRing R] (X : Over (Spec (.of R))) [GrpObj X], (∀ T : Over (Spec (.of R)), Function.Bijective (homAsPoint : (T ⟶ X) → _) ∧ homAsPoint (1 : T ⟶ X) = (law X).one T.hom ∧
    ∀ x : T ⟶ X, homAsPoint x⁻¹ = (law X).inv T.hom (homAsPoint x) ∧ (∀ n : ℕ, homAsPoint (x ^ n) = (law X).nsmul T.hom n (homAsPoint x)) ∧ ∀ y, homAsPoint (x * y) = (law X).mul T.hom (homAsPoint x) (homAsPoint y)) ∧
  (IsCommMonObj X → (law X).IsCommutative) ∧ ∀ (Y : Over (Spec (.of R))) [GrpObj Y] (φ : X ⟶ Y), IsMonHom φ ↔ Additive' (law X) (law Y) (homAsPoint φ)
def St_to_bundle : Prop := (∀ (K : Type) [Field K] (A : AbelianVariety K), AbelianSchemePropertyBundle K A.X.hom ∧ (law A.X).IsCommutative ∧
    (∀ φ : A.X ⟶ A.X, A.deg φ = (law A.X).endDegree (homAsPoint φ)) ∧
    ∀ g : ℕ, SmoothOfRelativeDimension g A.X.hom → ∀ s : ↥(Spec (CommRingCat.of K)), topologicalKrullDim ↥(A.X.hom.base ⁻¹' {s}) = g) ∧
  ∀ (R : Type) [CommRing R] (𝒜 : AbelianScheme R), AbelianSchemePropertyBundle R 𝒜.X.hom
def St_of_bundle : Prop := (∀ (K : Type) [Field K] (X : Scheme.{0}) (f : X ⟶ Spec (.of K)) (L : RelativeGroupLaw K f), AbelianSchemePropertyBundle K f →
    ∃ (h₁ : IsProper (Over.mk f).hom) (h₂ : GeometricallyIntegral (Over.mk f).hom), @law K _ _ (@AbelianVariety.mk K _ (Over.mk f) L.grpObjOverMk h₁ h₂).grp = L) ∧
  ∀ (R : Type) [CommRing R] (X : Scheme.{0}) (f : X ⟶ Spec (.of R)) (L : RelativeGroupLaw R f), AbelianSchemePropertyBundle R f →
    ∃ (h₁ : IsProper (Over.mk f).hom) (h₂ : Smooth (Over.mk f).hom) (h₃ : GeometricallyIntegral (Over.mk f).hom), @law R _ _ (@AbelianScheme.mk R _ (Over.mk f) L.grpObjOverMk h₁ h₂ h₃).grp = L

section
variable {k : Type} [Field k]
def h0 (A : AbelianVariety k) (𝓜 : A.X.left.Modules) : ℕ :=
  letI : Algebra k Γ(A.X.left, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ A.X.hom.appLE ⊤ ⊤ le_top).hom.toAlgebra
  letI : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A.X.left, ⊤))
  Module.finrank k Γ(𝓜, ⊤)
abbrev pull {A : AbelianVariety k} (x : A.X ⟶ A.X) (𝓛 : A.X.left.Modules) : A.X.left.Modules := (Scheme.Modules.pullback x.left).obj 𝓛
def Ample (A : AbelianVariety k) (𝓛 : A.X.left.Modules) : Prop := Scheme.Modules.IsInvertible 𝓛 ∧ 𝓛.FiniteBySections A.X.hom
def Symmetric' (A : AbelianVariety k) (𝓛 : A.X.left.Modules) : Prop := Nonempty (pull (𝟙 A.X)⁻¹ 𝓛 ≅ 𝓛)
def IsRootSystem (ℓ : ℕ) (ζ : ℕ → k) : Prop := ∀ m, IsPrimitiveRoot (ζ m) (ℓ ^ m) ∧ ζ (m + 1) ^ ℓ = ζ m
def IsForm (A : AbelianVariety k) {ℓ n : ℕ} [Fact ℓ.Prime] (S : Coord ℓ n A.Pt) (𝓛 : A.X.left.Modules) (ζ : ℕ → k) (Ψ : Matrix (Fin n) (Fin n) ℚ_[ℓ]) : Prop :=
  (∀ i j, ‖Ψ i j‖ ≤ 1) ∧ ∀ (m c : ℕ) (a b : Fin n → ℚ_[ℓ]), (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) → ‖a ⬝ᵥ Ψ *ᵥ b - c‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ m‖ →
    RiemannForm.IsLevelPairingValue A.X.hom (law A.X) 𝓛 (ℓ ^ m) (homAsPoint (S.p (.ofAdd (((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • a)))) (homAsPoint (S.p (.ofAdd (((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • b)))) (ζ m ^ c)
end

def St_theta_kernel : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (A : AbelianVariety k) (𝓜 : A.X.left.Modules), Ample A 𝓜 → 0 < h0 A 𝓜 ∧
  ∃ (G : Scheme.{0}) (κ : G ⟶ A.X.left), IsSubgroupScheme A κ ∧ IsFinite (κ ≫ A.X.hom) ∧ schemeRank A κ = h0 A 𝓜 ^ 2 ∧
    ∀ x : A.Pt, (∃ t, t ≫ κ = x.left) ↔ Nonempty ((Scheme.Modules.pullback (RiemannForm.translation A.X.hom (law A.X) (homAsPoint x))).obj 𝓜 ≅ 𝓜)
def St_riemann_roch : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (A : AbelianVariety k) (g n : ℕ) (𝓛 𝓝 : A.X.left.Modules), SmoothOfRelativeDimension g A.X.hom → Ample A 𝓛 → 0 < n →
  Nonempty (𝓝 ≅ 𝓛.tensorPow n) → Ample A 𝓝 ∧ h0 A 𝓝 = n ^ g * h0 A 𝓛
def St_pull_sections : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (A : AbelianVariety k) (x : A.X ⟶ A.X) (𝓛 𝓜 : A.X.left.Modules), Ample A 𝓛 → Ample A 𝓜 →
  Scheme.Modules.IsInvertible (pull x 𝓛) ∧ Ample A (𝓜 ⊗ pull x 𝓛) ∧ ∃ s : Γ(pull x 𝓛, ⊤), s ≠ 0
def GlobalSectionsTensorMonotone : Prop := ∀ (k : Type) [Field k] (A : AbelianVariety k) (𝓜 𝓝 𝓠 : A.X.left.Modules) (s : Γ(𝓝, ⊤)), Scheme.Modules.IsInvertible 𝓜 → Scheme.Modules.IsInvertible 𝓝 → s ≠ 0 →
  Nonempty (𝓠 ≅ 𝓜 ⊗ 𝓝) → 0 < h0 A 𝓠 → h0 A 𝓜 ≤ h0 A 𝓠
def St_form : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : k) ≠ 0 → (∃ ζ : ℕ → k, IsRootSystem ℓ ζ) ∧
  ∀ (A : AbelianVariety k) (n : ℕ) (S : Coord ℓ n A.Pt) (𝓛 : A.X.left.Modules) (ζ : ℕ → k), Scheme.Modules.IsInvertible 𝓛 → IsRootSystem ℓ ζ →
    (∃! Ψ, IsForm A S 𝓛 ζ Ψ) ∧ ∀ Ψ, IsForm A S 𝓛 ζ Ψ → Ψᵀ = -Ψ
def St_pairing_pull : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (A : AbelianVariety k) (x : A.X ⟶ A.X) (𝓛 : A.X.left.Modules) (n : ℕ) (y z : A.Pt) (c : k), IsMonHom x →
  Scheme.Modules.IsInvertible 𝓛 → (n : k) ≠ 0 → y ^ n = 1 → z ^ n = 1 → RiemannForm.IsLevelPairingValue A.X.hom (law A.X) 𝓛 n (homAsPoint (y ≫ x)) (homAsPoint (z ≫ x)) c →
  RiemannForm.IsLevelPairingValue A.X.hom (law A.X) (pull x 𝓛) n (homAsPoint y) (homAsPoint z) c
def St_form_functor : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (A : AbelianVariety k) (ℓ n : ℕ) [Fact ℓ.Prime] (S : Coord ℓ n A.Pt) (ζ : ℕ → k) (𝓛 : A.X.left.Modules)
  (Ψ : Matrix (Fin n) (Fin n) ℚ_[ℓ]), (ℓ : k) ≠ 0 → IsRootSystem ℓ ζ → Scheme.Modules.IsInvertible 𝓛 → IsForm A S 𝓛 ζ Ψ →
  (∀ (𝓜 𝓝 : A.X.left.Modules) Ψ', Scheme.Modules.IsInvertible 𝓜 → IsForm A S 𝓜 ζ Ψ' → Nonempty (𝓝 ≅ 𝓛 ⊗ 𝓜) → IsForm A S 𝓝 ζ (Ψ + Ψ')) ∧
  (∀ (m : ℕ) (𝓝 : A.X.left.Modules), Nonempty (𝓝 ≅ 𝓛.tensorPow m) → IsForm A S 𝓝 ζ (m • Ψ)) ∧
  ∀ (x : A.X ⟶ A.X) F, IsMonHom x → S.Induces S (· ≫ x) F → IsForm A S (pull x 𝓛) ζ (Fᵀ * Ψ * F)
def St_form_size : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (A : AbelianVariety k) (ℓ n : ℕ) [Fact ℓ.Prime] (S : Coord ℓ n A.Pt) (ζ : ℕ → k)
  (𝓜 : A.X.left.Modules) (Ψ : Matrix (Fin n) (Fin n) ℚ_[ℓ]), ℓ ≠ p → IsRootSystem ℓ ζ → Ample A 𝓜 → IsForm A S 𝓜 ζ Ψ → Ψ.det ≠ 0 ∧ ‖(h0 A 𝓜 : ℚ_[ℓ]) ^ 2‖ = ‖Ψ.det‖
def St_positivity : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (A : AbelianVariety k) (𝓛 : A.X.left.Modules) (x y : A.X ⟶ A.X) (c : ℕ) (U : ℚ[X]),
  Ample A 𝓛 → IsMonHom x → Nonempty (pull x 𝓛 ⊗ pull y 𝓛 ≅ 𝓛.tensorPow c) → (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ∃ (n : ℕ) (S : Coord ℓ n A.Pt) (ζ : ℕ → k) (Ψ F u : Matrix (Fin n) (Fin n) ℚ_[ℓ]),
    IsRootSystem ℓ ζ ∧ IsForm A S 𝓛 ζ Ψ ∧ S.Induces S (· ≫ x) F ∧ Fᵀ * Ψ * F = Ψ * u ∧ (-u).charpoly = U.map (algebraMap ℚ _)) → 0 ≤ U.nextCoeff

def St_parallelogram : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (A : AbelianVariety k) (𝓛 : A.X.left.Modules) (y z : A.X ⟶ A.X) (a b : ℕ), Scheme.Modules.IsInvertible 𝓛 → Symmetric' A 𝓛 →
  Nonempty (pull (𝟙 A.X ^ a) 𝓛 ≅ 𝓛.tensorPow (a ^ 2)) ∧ (IsMonHom y → IsMonHom z → Nonempty (pull y 𝓛 ≅ 𝓛.tensorPow a) → Nonempty (pull z 𝓛 ≅ 𝓛.tensorPow b) →
    Nonempty (pull (y * z) 𝓛 ⊗ pull (y * z⁻¹) 𝓛 ≅ 𝓛.tensorPow (2 * a + 2 * b)))
def St_frobenius_pull : Prop := ∀ (X : Scheme.{0}) (p r : ℕ) (Φ : X ⟶ X) (𝓛 : X.Modules), p.Prime → (p : Γ(X, ⊤)) = 0 → Scheme.Modules.IsInvertible 𝓛 →
  (∀ (R : Type) [CommRing R] (τ : R →+* R), (∀ x, τ x = x ^ p ^ r) → ∀ y : Spec (.of R) ⟶ X, y ≫ Φ = Spec.map (CommRingCat.ofHom τ) ≫ y) →
  Nonempty ((Scheme.Modules.pullback Φ).obj 𝓛 ≅ 𝓛.tensorPow (p ^ r))
def St_ample_fixed : Prop := ∀ (k : Type) [Field k] [Finite k] (A₀ : AbelianVariety k) (B : AbelianVariety (AlgebraicClosure k)) (pr : B.X.left ⟶ A₀.X.left) (𝓛 : B.X.left.Modules),
  IsBaseChange (algebraMap _ _) A₀.X B.X pr → Ample B 𝓛 → ∃ r : ℕ, 0 < r ∧ ∀ (τ : AlgebraicClosure k →+* AlgebraicClosure k) (s : B.X.left ⟶ B.X.left), (∀ x, τ x = x ^ Nat.card k ^ r) →
    s ≫ pr = pr → s ≫ B.X.hom = B.X.hom ≫ Spec.map (CommRingCat.ofHom τ) → Nonempty ((Scheme.Modules.pullback s).obj 𝓛 ≅ 𝓛)
def St_polarised : Prop := ∀ (k : Type) [Field k] [Finite k] (A₀ : AbelianVariety k) (B : AbelianVariety (AlgebraicClosure k)) (pr : B.X.left ⟶ A₀.X.left), IsBaseChange (algebraMap _ _) A₀.X B.X pr →
  ∃ (r : ℕ) (𝓛 : B.X.left.Modules), 0 < r ∧ Ample B 𝓛 ∧ Symmetric' B 𝓛 ∧ ∀ (π₀ : A₀.X ⟶ A₀.X) (ϖ : B.X ⟶ B.X), IsPowerMap A₀ π₀ (Nat.card k ^ r) → ϖ.left ≫ pr = pr ≫ π₀.left →
    Nonempty (pull ϖ 𝓛 ≅ 𝓛.tensorPow (Nat.card k ^ r))
def St_frobenius_traces : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (A : AbelianVariety k) (g Q : ℕ) (𝓛 : A.X.left.Modules) (ϖ : A.X ⟶ A.X) (P : ℤ[X]),
  SmoothOfRelativeDimension g A.X.hom → 0 < Q → Ample A 𝓛 → Symmetric' A 𝓛 → IsMonHom ϖ → Nonempty (pull ϖ 𝓛 ≅ 𝓛.tensorPow Q) → IsCharpoly A ϖ P →
  P.coeff 0 ^ 2 = (Q : ℤ) ^ (2 * g) ∧ ∀ j : ℕ, ‖((P.aroots ℂ).map (· ^ j)).sum‖ ≤ 2 * g * √(Q : ℝ) ^ j

structure PremisesFromStepsConjunction : Prop where
  homology : Homology
  weil : Weil
  classical : ClassicalFacts
  real : RealStructure
  shimuraTaniyama : CitedAbelianVarietyFacts → St_frobenius_exists → ShimuraTaniyamaFormula
theorem premises_of_tree (h₁ : Tree) (h₂ : PremisesFromTree) : PremisesFromStepsConjunction := ⟨(h₂ h₁).1, (h₂ h₁).2.1, (h₂ h₁).2.2.1, (h₂ h₁).2.2.2.1, (h₂ h₁).2.2.2.2⟩
theorem premises_of (h : PremisesFromStepsConjunction) (hF : Faltings) (hσ : St_frobenius_exists) : CitedAbelianVarietyFacts ∧ Weil ∧ ClassicalFacts ∧ RealStructure ∧ ShimuraTaniyamaFormula :=
  ⟨published_of_homology_faltings h.homology hF, h.weil, h.classical, h.real, h.shimuraTaniyama (published_of_homology_faltings h.homology hF) hσ⟩

end MainClauses.AbelianCuspForms
