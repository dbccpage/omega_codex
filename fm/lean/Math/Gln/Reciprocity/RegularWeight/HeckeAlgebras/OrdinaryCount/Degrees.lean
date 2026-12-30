import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.Defs
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.SchemeCriteria
import Gln.Reciprocity.RegularWeight.Statements.MiddleDegreeVanishing.Vanishing
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
structure IsNormalisedAddValuation {A : Type} [CommRing A] (v : A → ℝ) (l : ℕ) : Prop where
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b
  dvd : ∀ a b, a ≠ 0 → b ≠ 0 → (a ∣ b ↔ v a ≤ v b)
  one : v l = 1
def FrCalc : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (T : Type) [CommRing T] (E : PlaceEmbeddings L T) (w : W),
  (∀ (X Y : AbelianSchemeWithAction O T g) (F : Frm E X) (F' : Frm E Y) (φ : Hom X.X Y.X), Lie.IsDifferentialOf F.d F'.d φ (dif F.d F'.d φ) ∧
    (∀ (n : ℕ), F.mat F' w (n • φ) = n • F.mat F' w φ) ∧
    (IsOrderLinearHom X.i Y.i φ → (∀ i, dif F.d F'.d φ (F.β (w, i)) = ∑ k, F.mat F' w φ k i • F'.β (w, k)) ∧
      (∀ (Z : AbelianSchemeWithAction O T g) (F'' : Frm E Z) (ψ : Hom Y.X Z.X), F.mat F'' w (Hom.comp ψ φ) = F'.mat F'' w ψ * F.mat F' w φ) ∧
      ∀ δ δ', IsDifferentialDetAt E w φ δ → IsDifferentialDetAt E w φ δ' → Associated δ δ')) ∧
  (∀ (X : AbelianSchemeWithAction O T g) (F : Frm E X), F.mat F w (Hom.id X.X) = 1 ∧ ∀ b, F.mat F w (End.h (X.i b)) = E.χ w b • (1 : Matrix _ _ T)) ∧
  ∀ (T' : Type) [CommRing T'] (σ : T →+* T') (X Y : AbelianSchemeWithAction O T g) (X' Y' : AbelianSchemeWithAction O T' g) (a : X'.X.A ⟶ X.X.A) (b : Y'.X.A ⟶ Y.X.A),
    IsActionBaseChange σ X X' a → IsActionBaseChange σ Y Y' b → ∀ (F : Frm E X) (G : Frm E Y), ∃ (F' : Frm (E.map σ) X') (G' : Frm (E.map σ) Y'),
      ∀ (φ : Hom X.X Y.X) (φ' : Hom X'.X Y'.X), Hom.m φ' ≫ b = a ≫ Hom.m φ → ∀ u, F'.mat G' u φ' = (F.mat G u φ).map σ
def FrEx : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : IwahoriModel.SG.Dat k) (L : SplitPlaceIdempotents D.O D.I) (R : Type) [CommRing R]
  [IsLocalRing R] (s₀ : 𝓞 k →+* R), IwahoriModel.SG.OvL L s₀ → IsUnit (s₀ D.dis) → ∃ E : PlaceEmbeddings L R, (∀ j, E.χ j = s₀.comp (D.τ j)) ∧
  ∀ (T : Type) [CommRing T] (s : R →+* T) (X : AbelianSchemeWithAction D.O T D.g) (𝔭 : PrimeSpectrum T), IwahoriModel.SG.KottwitzCondition D (s.comp s₀) X.X X.i →
    ∃ f ∉ 𝔭.asIdeal, ∀ (T' : Type) [CommRing T'] (σ : T →+* T') (X' : AbelianSchemeWithAction D.O T' D.g) (a : X'.X.A ⟶ X.X.A),
      IsUnit (σ f) → IsActionBaseChange σ X X' a → Nonempty (Frm (E.map (σ.comp s)) X')
def ConjugatePlaceDvdReversal : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (T : Type) [CommRing T] [IsNoetherianRing T] (w : W) (t : ℕ) (X : AbelianSchemeWithAction O T g) (c : Cl.Pic X.X.A)
  (y₁ y₂ : Tgt X t), ¬ L.l ∣ t → IsPol X c t → L.AtW w 1 c y₁.c y₁.f → L.AtW w 1 c y₂.c y₂.f →
  (L.DividesAtPlace w y₁.f y₂.f ↔ L.DividesAtPlace (L.c w) y₂.f y₁.f) ∧
  ((L.l : T) = 0 → ∀ (Y' : AbelianSchemeWithAction O T g) (τ : L.FrobeniusTwistData₃ 1 y₁.Y Y'),
    L.DividesAtPlace w y₂.f (Hom.comp τ.F y₁.f) ↔ L.DividesAtPlace (L.c w) (Hom.comp τ.F y₁.f) (L.l • y₂.f))
def KernelsOnGeometricGenericFibre : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (T : Type) [CommRing T] [IsDomain T]
  [IsNoetherianRing T] [IsLocalRing T] [Algebra T Ω] [FaithfulSMul T Ω] (w : W) (X Y : AbelianSchemeWithAction O T g) (f : Hom X.X Y.X), IsLinearQuasiInvertible f →
  (∀ d, L.HasKernelDegreeAtPlace w f d → Nat.card {x : X.X.P Ω // L.KernelAtPlace w f Ω x} = L.l ^ d) ∧
  ∀ (Z : AbelianSchemeWithAction O T g) (f' : Hom X.X Z.X), IsOrderLinearHom X.i Z.i f' → (∀ x : X.X.P Ω, L.KernelAtPlace w f Ω x → Hom.app f' _ x = 0) → L.DividesAtPlace w f f'
def IntegralPointsReduction : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [Algebra T 𝒪]
  [Algebra T Ω] [IsScalarTower T 𝒪 Ω] (g : ℕ) (X : AbS T g),
  Function.Bijective (P.map X (IsScalarTower.toAlgHom T 𝒪 Ω)) ∧
  ∀ (S : PointSubfunctor X) (n : ℕ), Ord X S n → ∀ x : X.P (ResidueField 𝒪), S _ x →
    ∃ z : X.P 𝒪, S _ z ∧ P.map X (IsScalarTower.toAlgHom T 𝒪 (ResidueField 𝒪)) z = x
def PointCountSpecializationInvariant : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (w : W) (X Y : AbelianSchemeWithAction O T g)
  (f : Hom X.X Y.X) (ι : Type) [Finite ι] (Z : ι → AbS T g) (h : ∀ i, Hom X.X (Z i)) (Ω Ω' : Type) [Field Ω] [IsAlgClosed Ω]
  [Field Ω'] [IsAlgClosed Ω'] [Algebra T Ω] [Algebra T Ω'], IsUnit (L.l : T) → IsLinearQuasiInvertible f →
  Nat.card {x : X.X.P Ω // L.KernelAtPlace w f Ω x ∧ ∀ i, Hom.app (h i) _ x = 0} =
    Nat.card {x : X.X.P Ω' // L.KernelAtPlace w f Ω' x ∧ ∀ i, Hom.app (h i) _ x = 0}
def StepDetEqProdValuations : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  (E : PlaceEmbeddings L T) (w : W), (L.l : T) ∈ maximalIdeal T →
  ∀ (Y Z : AbelianSchemeWithAction O T g) (F : Frm E Y) (F' : Frm E Z) (ρ : Hom Y.X Z.X), IsLinearQuasiInvertible ρ → L.HasKernelDegreeAtPlace w ρ 1 →
  (∃ τ : {z : Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z ∧ z ≠ 0} → 𝒪, Nat.card {z : Y.X.P 𝒪 // L.KernelAtPlace w ρ 𝒪 z ∧ z ≠ 0} = L.l - 1 ∧
    (∀ z, τ z ≠ 0 ∧ ∀ a : 𝒪, Cong a z.1 ↔ a ∣ τ z) ∧ Associated (algebraMap T 𝒪 (F.mat F' w ρ).det) (∏ᶠ z, τ z)) ∧
  Module.finrank (ResidueField 𝒪) (LinearMap.ker ((F.mat F' w ρ).map (algebraMap T (ResidueField 𝒪))).mulVecLin) ≤ 1 ∧
  L.DividesAtPlace w ρ (L.mul Y 1) ∧ (F.mat F' w ρ).det ∣ (L.l : T)
def StepMapTangentInjective : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  (E : PlaceEmbeddings L T) (w : W), (L.l : T) ∈ maximalIdeal T →
  ∀ (Y Z Y' : AbelianSchemeWithAction O T g) (F : Frm E Y) (F' : Frm E Z) (G : Frm E Y') (ρ : Hom Y.X Z.X) (ψ : Hom Y.X Y'.X), IsLinearQuasiInvertible ρ → L.HasKernelDegreeAtPlace w ρ 1 →
  IsOrderLinearHom Y.i Y'.i ψ → (∀ (z : Y.X.P 𝒪) (a : 𝒪), L.KernelAtPlace w ρ 𝒪 z → Cong a (Hom.app ψ _ z) → Cong a z) →
  ∀ x : Fin Rank.r → ResidueField 𝒪, (F.mat F' w ρ).map (algebraMap T _) *ᵥ x = 0 →
    (F.mat G w ψ).map (algebraMap T _) *ᵥ x = 0 → x = 0
def StepDegreeOneIffFrobeniusKills : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  (E : PlaceEmbeddings L T) (w : W), (L.l : T) ∈ maximalIdeal T →
  ∀ (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X) (δ : T), IsLinearQuasiInvertible ρ → L.HasKernelDegreeAtPlace w ρ 1 → IsDifferentialDetAt E w ρ δ →
  ∀ (Y₀ Z₀ Y₀' : AbelianSchemeWithAction O (T ⧸ Ideal.span {(L.l : T)}) g) (a : Y₀.X.A ⟶ Y.X.A) (b : Z₀.X.A ⟶ Z.X.A) (ρ₀ : Hom Y₀.X Z₀.X)
    (τ : L.FrobeniusTwistData₃ 1 Y₀ Y₀'), IsActionBaseChange (Ideal.Quotient.mk _) Y Y₀ a → IsActionBaseChange (Ideal.Quotient.mk _) Z Z₀ b → Hom.m ρ₀ ≫ b = a ≫ Hom.m ρ →
    ((L.l : T) ∣ δ ↔ L.DividesAtPlace w ρ₀ τ.F)
def StepHasNonzeroResiduePoint : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  (E : PlaceEmbeddings L T) (w : W), (L.l : T) ∈ maximalIdeal T →
  ∀ (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X), IsLinearQuasiInvertible ρ → L.HasKernelDegreeAtPlace w ρ 1 →
  ∀ (Y₀ Z₀ Z₀' : AbelianSchemeWithAction O (T ⧸ Ideal.span {(L.l : T)}) g) (a : Y₀.X.A ⟶ Y.X.A) (b : Z₀.X.A ⟶ Z.X.A) (ρ₀ : Hom Y₀.X Z₀.X)
    (τ : L.FrobeniusTwistData₃ 1 Z₀ Z₀'), IsActionBaseChange (Ideal.Quotient.mk _) Y Y₀ a → IsActionBaseChange (Ideal.Quotient.mk _) Z Z₀ b → Hom.m ρ₀ ≫ b = a ≫ Hom.m ρ →
    (L.DividesAtPlace w (Hom.comp τ.F ρ₀) (L.mul Y₀ 1) ↔ ∃ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x ∧ x ≠ 0)
def FullChainDegrees : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  (E : PlaceEmbeddings L T) (w : W), (L.l : T) ∈ maximalIdeal T →
  ∀ (v : 𝒪 → ℝ) (t : ℕ) (X : AbelianSchemeWithAction O T g) (c : Cl.Pic X.X.A) (C : IsogenyChainAtPlace L w t X c jA) (δ : ℕ → T), IsNormalisedAddValuation v L.l → ¬ L.l ∣ t →
  (∀ a ∈ jA, Nonempty (Frm E (C.y a).Y)) → C.Det E w δ →
  (∀ a ∈ jA, δ a ≠ 0) ∧ v (algebraMap T 𝒪 (δ 0)) = 0 ∧ v (algebraMap T 𝒪 (δ (2 * Rank.r))) = Rank.r ∧ ∀ a < 2 * Rank.r,
    v (algebraMap T 𝒪 (δ a)) ≤ v (algebraMap T 𝒪 (δ (a + 1))) ∧
    v (algebraMap T 𝒪 (δ (a + 1))) ≤ v (algebraMap T 𝒪 (δ a)) + 1 ∧
    (v (algebraMap T 𝒪 (δ (a + 1))) = v (algebraMap T 𝒪 (δ a)) ↔ C.StE (ResidueField 𝒪) a (a + 1)) ∧
    (v (algebraMap T 𝒪 (δ (a + 1))) = v (algebraMap T 𝒪 (δ a)) + 1 ↔ C.StM (ResidueField 𝒪) a (a + 1))
def ChainDegreesMonotoneUnderU : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  (E : PlaceEmbeddings L T) (w : W), (L.l : T) ∈ maximalIdeal T →
  ∀ (v : 𝒪 → ℝ) (t : ℕ) (X X' : AbelianSchemeWithAction O T g) (c : Cl.Pic X.X.A) (c' : Cl.Pic X'.X.A) (C : IsogenyChainAtPlace L w t X c jA)
    (C' : IsogenyChainAtPlace L w t X' c' jA) (γ : Hom X.X X'.X) (j : ℕ) (δ δ' : ℕ → T), IsNormalisedAddValuation v L.l → ¬ L.l ∣ t → IsUCorrespondencePoint C C' γ j Ω →
  C.Det E w δ → C'.Det E w δ' →
  (∀ a ≤ 2 * Rank.r, v (algebraMap T 𝒪 (δ a)) ≤ v (algebraMap T 𝒪 (δ' a))) ∧
  (v (algebraMap T 𝒪 (δ' j)) = v (algebraMap T 𝒪 (δ j)) → ∃ m : ℕ, v (algebraMap T 𝒪 (δ j)) = m)
def StepDegreesEqOfShiftedKernels : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  (E : PlaceEmbeddings L T) (w : W), (L.l : T) ∈ maximalIdeal T →
  ∀ (v : 𝒪 → ℝ) (t : ℕ) (X X' : AbelianSchemeWithAction O T g) (c : Cl.Pic X.X.A) (c' : Cl.Pic X'.X.A) (J J' : Finset ℕ) (C : IsogenyChainAtPlace L w t X c J)
    (C' : IsogenyChainAtPlace L w t X' c' J') (γ : Hom X.X X'.X) (δ δ' : ℕ → T) (a b a' b' m m' : ℕ), IsNormalisedAddValuation v L.l → IsLinearQuasiInvertible γ → C.Det E w δ →
  C'.Det E w δ' → a ∈ J → b ∈ J → a' ∈ J' → b' ∈ J' →
  (∀ x : X.X.P Ω, L.IsPrimaryPoint X w x → (Hom.app (C'.y a').f _ (Hom.app γ _ (L.l ^ m' • x)) = 0 ↔ Hom.app (C.y a).f _ (L.l ^ m • x) = 0) ∧
    (Hom.app (C'.y b').f _ (Hom.app γ _ (L.l ^ m' • x)) = 0 ↔ Hom.app (C.y b).f _ (L.l ^ m • x) = 0)) →
  v (algebraMap T 𝒪 (δ' b')) - v (algebraMap T 𝒪 (δ' a')) = v (algebraMap T 𝒪 (δ b)) - v (algebraMap T 𝒪 (δ a))
def StepTypeClassification : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 →
  ∀ (E : PlaceEmbeddings L κ) (w : W) (t : ℕ) (X : AbelianSchemeWithAction O κ g) (c : Cl.Pic X.X.A) (J : Finset ℕ) (C : IsogenyChainAtPlace L w t X c J), ¬ L.l ∣ t → L.HasHeightAndDimension X →
  (∀ a ∈ J, a + 1 ∈ J → ¬ (C.StE κ a (a + 1) ∧ C.StM κ a (a + 1)) ∧
    (∀ (b : O) (ρ : Hom (C.y a).Y.X (C.y (a + 1)).Y.X) (s : κ), L.IsUnitAtPlace w b →
      Hom.comp (C.y (a + 1)).f (End.h (X.i b)) = Hom.comp ρ (C.y a).f → IsDifferentialDetAt E w ρ s → (s ≠ 0 ↔ C.StE κ a (a + 1))) ∧
    ∀ (b : O) (ρ : Hom (C.y (a + 1)).Y.X (C.y a).Y.X) (s : κ), L.IsUnitAtPlace (L.c w) b →
      Hom.comp (C.y a).f (End.h (X.i b)) = Hom.comp ρ (C.y (a + 1)).f → IsDifferentialDetAt E (L.c w) ρ s → (s ≠ 0 ↔ C.StM κ a (a + 1))) ∧
  (∀ A : Finset ℕ, (∀ a ∈ A, a ∈ J ∧ a + 1 ∈ J) → ((∀ a ∈ A, C.StE κ a (a + 1)) → L.l ^ A.card ≤ primaryTorsionPointCard L w X κ) ∧
    ((∀ a ∈ A, C.StM κ a (a + 1)) → L.l ^ A.card ≤ primaryTorsionPointCard L (L.c w) X κ)) ∧
  (J = jA → primaryTorsionPointCard L w X κ = L.l ^ Nat.card {a // a < 2 * Rank.r ∧ C.StE κ a (a + 1)} ∧
    primaryTorsionPointCard L (L.c w) X κ = L.l ^ Nat.card {a // a < 2 * Rank.r ∧ C.StM κ a (a + 1)})
def StepTypeBaseChange : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (T T' A : Type) [CommRing T] [CommRing T'] [CommRing A] [Algebra T A] [Algebra T' A] (σ : T →+* T')
  (w : W) (t : ℕ) (J : Finset ℕ) (X : AbelianSchemeWithAction O T g) (c : Cl.Pic X.X.A) (C : IsogenyChainAtPlace L w t X c J) (X' : AbelianSchemeWithAction O T' g) (c' : Cl.Pic X'.X.A)
  (C' : IsogenyChainAtPlace L w t X' c' J) e ea, (algebraMap T' A).comp σ = algebraMap T A → C.IsChainBaseChange σ C' e ea →
  (∀ u, primaryTorsionPointCard L u X A = primaryTorsionPointCard L u X' A) ∧ ∀ a ∈ J, ∀ b ∈ J, (C.StE A a b ↔ C'.StE A a b) ∧ (C.StM A a b ↔ C'.StM A a b)
def FactQ : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 →
  ∀ (w : W) (r t : ℕ) (X Y₁ Y₂ : AbelianSchemeWithAction O κ g) (c : Cl.Pic X.X.A) (c₁ : Cl.Pic Y₁.X.A)
  (c₂ : Cl.Pic Y₂.X.A) (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X) (d : ℕ), ¬ L.l ∣ t → L.HasHeightAndDimension X → IsPol X c t → IsPol Y₁ c₁ t →
  IsPol Y₂ c₂ t → L.AtW w r c c₁ f₁ → L.AtW w r c c₂ f₂ → L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L w X κ →
  L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (L.c w) X κ → L.HasKernelDegreeAtPlace w f₁ d → L.HasKernelDegreeAtPlace w f₂ d →
  (∀ x : X.X.P κ, L.IsPrimaryPoint X w x ∨ L.IsPrimaryPoint X (L.c w) x → (Hom.app f₁ _ x = 0 ↔ Hom.app f₂ _ x = 0)) → IsoBy c₁ c₂ f₁ f₂
def OrdinaryBlockMiddleRigidity : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 →
  ∀ (w : W) (t i : ℕ) (X : AbelianSchemeWithAction O κ g) (c : Cl.Pic X.X.A) (C C' : IsogenyChainAtPlace L w t X c jA), ¬ L.l ∣ t → L.HasHeightAndDimension X → L.IsOrdinaryAtPlace₂ w X →
  L.IsOrdinaryAtPlace₂ (L.c w) X → i + 2 ≤ 2 * Rank.r → L.Eqv w (C.y i).f (C'.y i).f → L.Eqv w (C.y (i + 2)).f (C'.y (i + 2)).f →
  (C.StE κ i (i + 1) ∧ C.StM κ (i + 1) (i + 2) ∧ C'.StE κ i (i + 1) ∧ C'.StM κ (i + 1) (i + 2)) ∨
    (C.StM κ i (i + 1) ∧ C.StE κ (i + 1) (i + 2) ∧ C'.StM κ i (i + 1) ∧ C'.StE κ (i + 1) (i + 2)) →
  IsoBy (C.y (i + 1)).c (C'.y (i + 1)).c (C.y (i + 1)).f (C'.y (i + 1)).f
def ReductionSystemRanksAndTypes : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (K : Type) [Field K] [NumberField K] (u : AutomorphyLiftingStatement.Pl K) (w : W) (t : ℕ)
  (S : ReductionSystem κ g L w u t), (L.l : κ) = 0 → DegOne u L.l → ¬ L.l ∣ t → ∀ p : S.P,
  primaryTorsionPointCard L w (S.ob p) κ = L.l ^ (2 * Rank.r - Module.finrank (DefiniteUnitaryGroup.Ew K u) (S.W₂ p)) ∧
  primaryTorsionPointCard L (L.c w) (S.ob p) κ = L.l ^ Module.finrank (DefiniteUnitaryGroup.Ew K u) (S.W₁ p) ∧
  ∀ δ δ' r φ φ', HasBoundedDenominators L.l r δ → HasBoundedDenominators L.l r δ' → S.Red p δ r φ → S.Red p δ' r φ' →
  ((∀ x : (S.ob p).X.P κ, L.IsPrimaryPoint (S.ob p) w x → Hom.app φ' _ x = 0 → Hom.app φ _ x = 0) ↔
    (S.W₂ p).mkQ '' UnitarySimilitudeShimura.lat u (2 * Rank.r) δ' ⊆ (S.W₂ p).mkQ '' UnitarySimilitudeShimura.lat u (2 * Rank.r) δ) ∧
  ((∀ x : (S.ob p).X.P κ, L.IsPrimaryPoint (S.ob p) (L.c w) x → Hom.app φ _ x = 0 → Hom.app φ' _ x = 0) ↔
    UnitarySimilitudeShimura.lat u (2 * Rank.r) δ' ∩ S.W₁ p ⊆ UnitarySimilitudeShimura.lat u (2 * Rank.r) δ ∩ S.W₁ p) ∧
  (Module.finrank (DefiniteUnitaryGroup.Ew K u) (S.W₂ p) ≤ Module.finrank (DefiniteUnitaryGroup.Ew K u) (S.W₁ p) + 2 → SameInv (S.W₁ p) (S.W₂ p) δ δ' →
    IsoBy (S.c _) (S.c _) φ φ')
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf AbelianSchemeWithAction Tgt)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
def sJ {ι : Type} (Jf : ι → Finset ℕ) : Set (ι × ℕ) := {x | 1 ≤ x.2 ∧ x.2 < 2 * Rank.r ∧ x.2 ∈ Jf x.1}
def OkJ {ι : Type} (Jf : ι → Finset ℕ) : Prop := ∀ a, 0 ∈ Jf a ∧ 2 * Rank.r ∈ Jf a ∧ Jf a ⊆ jA
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}
structure IsogenyChainsAtPoint (X : FlagLevelScheme c (sJ Jf)) {T : Type} [CommRing T] (s : c.O₀ →+* T) (z : Sp T ⟶ X.C) : Type 1 where
  u : NaiveModuliObject c.i T
  hu : c.cx.IsObjectAtPoint s (z ≫ X.π) u
  C : ∀ a, IsogenyChainAtPlace c.L (c.w a) c.i.t (toAbelianSchemeWithAction u) (pcl u) (Jf a)
  rep : ∀ x (hx : x ∈ sJ Jf), ∃ (u' : NaiveModuliObject c.i T) (φ : Hom u.X u'.X) (h : IwahoriModel.IsPol (toAbelianSchemeWithAction u') (pcl u') c.i.t),
    (c.SubgroupSchemeAtPlace x.1 x.2).Rep s (z ≫ X.pr x hx) u u' φ ∧ (C x.1).y x.2 = ⟨toAbelianSchemeWithAction u', pcl u', h, φ⟩
  fr : ∀ E : PlaceEmbeddings c.L c.O₀, (∀ j, E.χ j = c.s₀.comp (c.D.τ j)) →
    Nonempty (Frm (E.map s) (toAbelianSchemeWithAction u)) ∧ ∀ a, ∀ b ∈ Jf a, Nonempty (Frm (E.map s) ((C a).y b).Y)
def IsogenyChainsExist : Prop := ∀ (c : AllPlacesAboveLSetting) (Jf : c.ι → Finset ℕ) (X : FlagLevelScheme c (sJ Jf)) (T : Type) [CommRing T] [IsNoetherianRing T]
  [IsLocalRing T] (s : c.O₀ →+* T), OkJ Jf → (∀ z : Sp T ⟶ X.C, z ≫ X.toXL₀.f = spm s → Nonempty (IsogenyChainsAtPoint X s z)) ∧
  (∀ (z : Sp T ⟶ X.C) (K : IsogenyChainsAtPoint X s z) (T' : Type) [CommRing T'] [IsNoetherianRing T'] [IsLocalRing T'] (σ : T →+* T'),
    ∃ (K' : IsogenyChainsAtPoint X (σ.comp s) (spm σ ≫ z)) (e : K'.u.X.A ⟶ K.u.X.A), IsBaseChangeUpToLocallyTrivial σ K.u K'.u e ∧
      ∀ a, ∃ ea, (K.C a).IsChainBaseChange σ (K'.C a) e ea) ∧
  ∀ (z z' : Sp T ⟶ X.C) (K : IsogenyChainsAtPoint X s z) (K' : IsogenyChainsAtPoint X s z') (θ : Hom K.u.X K'.u.X) (m : ℕ), IsIso (Hom.m θ) →
    IsOrderLinearHom K.u.ι K'.u.ι θ → IwahoriModel.Mult (pcl K.u) (pcl K'.u) θ 1 → Lvl (c.L.l ^ m) K.u K'.u (c.L.l ^ m • θ) →
    (∀ x ∈ sJ Jf, c.L.Eqv (c.w x.1) (X := toAbelianSchemeWithAction K.u) (Y₁ := ((K.C x.1).y x.2).Y) (Y₂ := ((K'.C x.1).y x.2).Y)
      ((K.C x.1).y x.2).f (Hom.comp ((K'.C x.1).y x.2).f θ)) → z = z'
def IntegralPointFromDVR : Prop := ∀ (c : Cy) (C : SmallScheme₄) (f : C ⟶ Sp c.O₀) [LocallyOfFiniteType f] (y : Sp c.𝒪 ⟶ C), y ≫ f = spm c.r →
  ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : IsDiscreteValuationRing T) (ρ : T →+* c.𝒪) (s : c.O₀ →+* T)
    (z : Sp T ⟶ C), IsLocalHom ρ ∧ Function.Injective ρ ∧ ρ.comp s = c.r ∧ spm ρ ≫ z = y ∧ z ≫ f = spm s
structure ModelBaseChange₃ (c : Cy) {C : SmallScheme₄} (f : C ⟶ Sp c.O₀) : Type 1 where
  A : NearbyCycles.IntegralModel₂ c.𝒪 c.Ω
  b : A.M ⟶ C
  sq : IsPullback b A.f f (spm c.r)
abbrev ModelBaseChange₃.up {c : Cy} {C : SmallScheme₄} {f : C ⟶ Sp c.O₀} (M : ModelBaseChange₃ c f) (y : M.A.Pt) : Sp c.𝒪 ⟶ C := y.1 ≫ M.b
abbrev ModelBaseChange₃.uq {c : Cy} {C : SmallScheme₄} {f : C ⟶ Sp c.O₀} (M : ModelBaseChange₃ c f) (x : M.A.SpecialFibrePoints₂) : Sp c.κ ⟶ C := x.1 ≫ M.b
def IsCorrespondenceBaseChange {S S' : Set (c.ι × ℕ)} {X : FlagLevelScheme c S} {X' : FlagLevelScheme c S'} {a : c.ι} {j : ℕ} {hj : j ≤ 2 * Rank.r} (γ : XC₀ X X' a j hj)
    (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (M' : ModelBaseChange₃ c.toCy X'.toXL₀.f) (Γ : NearbyCycles.ModelCorrespondence M'.A M.A) : Prop :=
  ∃ b : Γ.C.M ⟶ γ.C, IsPullback b Γ.c₂ γ.c₂ M.b ∧ IsPullback b Γ.c₁ γ.c₁ M'.b
def ModelBaseChangeExists : Prop := ∀ c : AllPlacesAboveLSetting, (∃ ν : NearbyCycles.TraitValuation c.𝒪, ν.v c.L.l = 1) ∧
  (∀ (S : Set (c.ι × ℕ)) (X : FlagLevelScheme c S), ∃ M : ModelBaseChange₃ c.toCy X.toXL₀.f, M.A.QP) ∧
  (∀ (S S' : Set (c.ι × ℕ)) (X : FlagLevelScheme c S) (X' : FlagLevelScheme c S') a j hj g (γ : HeckeCorrespondenceScheme₃ X X' a j hj g) (M : ModelBaseChange₃ c.toCy X.toXL₀.f)
    (M' : ModelBaseChange₃ c.toCy X'.toXL₀.f), ∃ Γ : NearbyCycles.ModelCorrespondence M'.A M.A, IsCorrespondenceBaseChange γ.toXC₀ M M' Γ) ∧
  (∀ (S S' : Set (c.ι × ℕ)) (X : FlagLevelScheme c S) (X' : FlagLevelScheme c S') (h : S' ⊆ S) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (M' : ModelBaseChange₃ c.toCy X'.toXL₀.f),
    ∃ (m : X.C ⟶ X'.C) (p : NearbyCycles.Cov M.A M'.A), m ≫ X'.π = X.π ∧ (∀ x hx, m ≫ X'.pr x hx = X.pr x (h hx)) ∧
      p.π ≫ M'.b = M.b ≫ m) ∧
  (∃ M₀ : ModelBaseChange₃ c.toCy c.S.f, M₀.A.QP ∧ SmoothOfRelativeDimension c.dm M₀.A.f ∧
    (∃ (e : M₀.A.M ≅ c.A.X) (e' : M₀.A.G ≅ c.A.Xe), e.hom ≫ c.a = M₀.b ∧ e.hom ≫ c.A.f = M₀.A.f ∧
      e'.hom ≫ c.A.g = M₀.A.g ≫ e.hom ∧ e'.hom ≫ c.A.fe = M₀.A.fG) ∧
    ∀ (S : Set (c.ι × ℕ)) (X : FlagLevelScheme c S) (M : ModelBaseChange₃ c.toCy X.toXL₀.f), ∃ p : NearbyCycles.Cov M.A M₀.A, p.π ≫ M₀.b = M.b ≫ X.π) ∧
  ∀ A : NearbyCycles.IntegralModel₂ c.𝒪 c.Ω, ∃ Γ : NearbyCycles.ModelCorrespondence A A, Γ.hk = LinearMap.id ∧ Γ.kh = LinearMap.id ∧ (∀ y' y, Γ.Rel y' y ↔ y' = y) ∧
    IsIso Γ.d₂ ∧ Γ.d₁ = Γ.d₂
def IsChainDegreeSystem {X : FlagLevelScheme c (sJ Jf)} (M : ModelBaseChange₃ c.toCy X.toXL₀.f) {ν : NearbyCycles.TraitValuation c.𝒪} {I : Type} (κ : I → c.ι × ℕ) (Δ : NearbyCycles.DegreeFunctions ν M.A I) : Prop :=
  ∀ (E : PlaceEmbeddings c.L c.O₀), (∀ j, E.χ j = c.s₀.comp (c.D.τ j)) → ∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T]
    (ρ : T →+* c.𝒪) (s : c.O₀ →+* T) (z : Sp T ⟶ X.C) (K : IsogenyChainsAtPoint X s z) (y : M.A.Pt) (i : I) (δ : T), ρ.comp s = c.r →
    spm ρ ≫ z = M.up y → IsDifferentialDetAt (E.map s) (c.w (κ i).1) ((K.C (κ i).1).y (κ i).2).f δ → Δ.deg i y = ν.v (ρ δ)
def LocalFunctionsComeFromModel {X : FlagLevelScheme c (sJ Jf)} (M : ModelBaseChange₃ c.toCy X.toXL₀.f) {ν : NearbyCycles.TraitValuation c.𝒪} {I : Type} (Δ : NearbyCycles.DegreeFunctions ν M.A I) : Prop :=
  ∀ a, ∃ (V : X.C.Opens) (δ : I → Γ(X.C, V)) (h : Δ.U a ≤ M.b ⁻¹ᵁ V), IsAffineOpen V ∧ Δ.U a = M.b ⁻¹ᵁ V ∧
    ∀ i, Δ.δ a i = M.b.appLE V (Δ.U a) h (δ i) ∧
      δ i ∣ X.toXL₀.f.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of c.O₀)).inv ((c.L.l : c.O₀) ^ (2 * Rank.r)))
def ChainDegreeSystemExists : Prop := ∀ (c : AllPlacesAboveLSetting) (Jf : c.ι → Finset ℕ) (X : FlagLevelScheme c (sJ Jf)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (ν : NearbyCycles.TraitValuation c.𝒪) (I : Type)
  [Finite I] (κ : I → c.ι × ℕ), (∀ i, κ i ∈ sJ Jf) → ∃ Δ : NearbyCycles.DegreeFunctions ν M.A I, IsChainDegreeSystem M κ Δ ∧ LocalFunctionsComeFromModel M Δ
def HasStepTypesAtClosedPoint (X : FlagLevelScheme c (sJ Jf)) (A : c.ι → Finset ℕ × Finset ℕ) (x : Sp c.κ ⟶ X.C) : Prop :=
  ∀ K : IsogenyChainsAtPoint X c.sκ x, ∀ a, (∀ b ∈ (A a).1, (K.C a).StM c.κ b (b + 1)) ∧ ∀ b ∈ (A a).2, (K.C a).StE c.κ b (b + 1)
def OkT (Jf : c.ι → Finset ℕ) (A : c.ι → Finset ℕ × Finset ℕ) : Prop := ∀ a, Disjoint (A a).1 (A a).2 ∧
  ((Jf a = jA ∧ (A a).1 ∪ (A a).2 = Finset.range (2 * Rank.r) ∧ (A a).1.card = Rank.r) ∨
   ∃ i, i + 2 ≤ 2 * Rank.r ∧ Jf a = jP (i + 1) ∧ (A a).1 ∪ (A a).2 = ((Finset.range (2 * Rank.r)).erase i).erase (i + 1) ∧
     (A a).1.card + 1 = Rank.r)
def IsCell (X : FlagLevelScheme c (sJ Jf)) (A : c.ι → Finset ℕ × Finset ℕ) (V : X.C.Opens) : Prop :=
  (∀ t : X.C, (X.toXL₀.f t).asIdeal = ⊥ → t ∈ V) ∧
  ∀ x : Sp c.κ ⟶ X.C, x ≫ X.toXL₀.f = spm c.sκ → (x (closedPoint c.κ) ∈ V ↔ HasStepTypesAtClosedPoint X A x)
def CellEx : Prop := ∀ (c : AllPlacesAboveLSetting) (Jf : c.ι → Finset ℕ) (X : FlagLevelScheme c (sJ Jf)) (A : c.ι → Finset ℕ × Finset ℕ), OkJ Jf →
  (∀ a, ∀ b ∈ (A a).1 ∪ (A a).2, b ∈ Jf a ∧ b + 1 ∈ Jf a) → ∃ V, IsCell X A V
def CellSmoothness : Prop := ∀ (c : AllPlacesAboveLSetting) (Jf : c.ι → Finset ℕ) (X : FlagLevelScheme c (sJ Jf)) (A : c.ι → Finset ℕ × Finset ℕ) (V : X.C.Opens),
  OkJ Jf → OkT Jf A → IsCell X A V → SmoothOfRelativeDimension c.dm (V.ι ≫ X.toXL₀.f) ∧
    ((∀ a, Jf a = jA ∧ (A a).1 = Finset.range Rank.r) → ∀ (Ys : SmallScheme₄) (e : Ys ⟶ V) (π' : Ys ⟶ c.A.Xs),
      IsPullback e π' (V.ι ≫ X.π) c.toCy.ia → Etale π')
def NonOrdinaryLocusSmoothDivisor : Prop := ∀ (c : AllPlacesAboveLSetting) (Jf : c.ι → Finset ℕ) (X : FlagLevelScheme c (sJ Jf)) (A : c.ι → Finset ℕ × Finset ℕ) (V : X.C.Opens)
  (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (a : c.ι) (i : ℕ), OkJ Jf → OkT Jf A → IsCell X A V → Jf a = jP (i + 1) → i + 2 ≤ 2 * Rank.r →
  ∃ Z : Set M.A.M, IsClosed Z ∧ Disjoint Z (Set.range M.A.g) ∧
    (∀ (x : M.A.SpecialFibrePoints₂) u, c.cx.IsObjectAtPoint c.sκ (M.uq x ≫ X.π) u → (x.pt ∈ Z ↔ ¬ c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction u))) ∧
    ∀ x : M.A.SpecialFibrePoints₂, x.pt ∈ M.b ⁻¹ᵁ V → x.pt ∈ Z → ∃ (W : M.A.M.Opens) (h : Γ(M.A.M, W)), x.pt ∈ W ∧
      (∀ x' : M.A.SpecialFibrePoints₂, x'.pt ∈ W → (x'.pt ∈ Z ↔ x'.pt ∉ M.A.M.basicOpen h)) ∧
      ∃ (ξ : Sp (DualNumber c.κ) ⟶ M.A.M) (hξ : ⊤ ≤ ξ ⁻¹ᵁ W), ξ ≫ M.A.f = spm ((algebraMap _ _).comp (residue c.𝒪)) ∧
        spm (TrivSqZeroExt.fstHom c.κ _ _).toRingHom ≫ ξ = x.1 ∧ ξ.appLE W ⊤ hξ h ≠ 0
end UnitaryVanishing
end
end
section
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
structure DK : Prop where
  frCalc : FrCalc
  frEx : FrEx
  conjugatePlaceDvdReversal₂ : ConjugatePlaceDvdReversal
  genK : KernelsOnGeometricGenericFibre
  spPts : IntegralPointsReduction
  degC : FullChainDegrees
  monoC : ChainDegreesMonotoneUnderU
  sameC : StepDegreesEqOfShiftedKernels
  degreeStepTypeClassification : StepTypeClassification
  stepTypeBaseChange₂ : StepTypeBaseChange
  chnRig : OrdinaryBlockMiddleRigidity
  rsysQ : ReductionSystemRanksAndTypes
  smC : SmC
  smP : SmP
  smZ : HasseZeroParameterDrop
  smE : SmE
  hasseW : HasseW
  degreeSmoothOfTangentBound : SmoothOfTangentBound
  tanEx : TanEx
  etCrit : EtCrit
  assOf : AssociatedOfValuation
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace JumpCoordinateCovering
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem lt_one_le {a : WithZero (Multiplicative ℤ)} (h : a < 1) : a ≤ WithZero.exp (-1) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le'
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]; omega

theorem l_ne' (hd : DegOne u l) : (l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := fun h => by
  have := hd.2; rw [h, map_zero] at this; exact WithZero.zero_ne_coe this

theorem exp_lt : WithZero.exp (-1 : ℤ) < 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem small_mul (hd : DegOne u l) {y : DefiniteUnitaryGroup.Ew E u} (hy : Valued.v y ≤ 1) :
    Valued.v ((l : DefiniteUnitaryGroup.Ew E u) * y) < 1 := by
  rw [map_mul, hd.2]
  calc WithZero.exp (-1 : ℤ) * Valued.v y ≤ WithZero.exp (-1 : ℤ) * 1 := by gcongr
    _ < 1 := by rw [mul_one]; exact exp_lt

theorem div_l_int (hd : DegOne u l) {x : DefiniteUnitaryGroup.Ew E u} (hx : Valued.v x < 1) :
    Valued.v (x / (l : DefiniteUnitaryGroup.Ew E u)) ≤ 1 := by
  rw [map_div₀, hd.2]
  have h0 : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (-1) := by
    rw [pos_iff_ne_zero]; exact WithZero.coe_ne_zero
  exact (div_le_one₀ h0).2 (lt_one_le hx)

theorem mem_lat (hd : DegOne u l) (b : ℕ) (x : VLf u) :
    x ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl b) ↔ ∀ i : Ixh, Valued.v (x i) ≤ 1 ∧ (b ≤ i.val → Valued.v (x i) < 1) := by
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    simp only [dlt, diagonalPrimePowers, Matrix.mulVec_diagonal]
    split_ifs with h
    · simp only [zpow_zero, one_mul]; exact ⟨hy i, fun h' => absurd h (by omega)⟩
    · simp only [zpow_one]
      have := small_mul hd (hy i)
      exact ⟨this.le, fun _ => this⟩
  · intro hx
    refine ⟨fun i => if i.val < b then x i else x i / (l : DefiniteUnitaryGroup.Ew E u), fun i => ?_, funext fun i => ?_⟩
    · show Valued.v (if i.val < b then x i else x i / (l : DefiniteUnitaryGroup.Ew E u)) ≤ 1
      split_ifs with h
      · exact (hx i).1
      · exact div_l_int hd ((hx i).2 (by omega))
    · simp only [dlt, diagonalPrimePowers, Matrix.mulVec_diagonal]
      split_ifs with h
      · simp
      · simp only [zpow_one]; field_simp [l_ne' hd]

theorem lat_mono (hd : DegOne u l) (b : ℕ) : UnitarySimilitudeShimura.lat u _ (dlt u l hl b) ⊆ UnitarySimilitudeShimura.lat u _ (dlt u l hl (b + 1)) := by
  intro x hx
  rw [mem_lat hd] at hx ⊢
  exact fun i => ⟨(hx i).1, fun h => (hx i).2 (by omega)⟩

theorem jump_iff_lat_inter_ne (hd : DegOne u l) (W : Subs u) (b : Ixh) :
    Jmp W b ↔ UnitarySimilitudeShimura.lat u _ (dlt u l hl (b.val + 1)) ∩ W ≠ UnitarySimilitudeShimura.lat u _ (dlt u l hl b.val) ∩ W := by
  constructor
  · rintro ⟨y, hyW, hint, hb, hgt⟩ heq
    have h1 : y ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl (b.val + 1)) ∩ (W : Set (VLf u)) := by
      refine ⟨(mem_lat hd _ y).2 fun i => ⟨hint i, fun h => hgt i ?_⟩, hyW⟩
      exact Fin.lt_def.2 (by omega)
    rw [heq] at h1
    have := ((mem_lat hd _ y).1 h1.1 b).2 le_rfl
    rw [hb] at this; exact lt_irrefl _ this
  · intro hne
    by_contra hj
    refine hne (Set.ext fun x => ⟨fun hx => ⟨(mem_lat hd _ x).2 fun i => ?_, hx.2⟩,
      fun hx => ⟨lat_mono hd _ hx.1, hx.2⟩⟩)
    have h1 := (mem_lat hd _ x).1 hx.1
    refine ⟨(h1 i).1, fun hi => ?_⟩
    rcases Nat.lt_or_ge b.val i.val with h | h
    · exact (h1 i).2 h
    · have hib : i = b := Fin.ext (by omega)
      subst hib
      refine lt_of_le_of_ne (h1 i).1 fun h2 => hj ⟨x, hx.2, fun c => (h1 c).1, h2, fun c hc => (h1 c).2 ?_⟩
      exact Fin.lt_def.1 hc

theorem jump_iff_forall_exists_sub_mem_lat (hd : DegOne u l) (W : Subs u) (b : Ixh) :
    Jmp W b ↔ ∀ y ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl (b.val + 1)), ∃ z ∈ W, y - z ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl b.val) := by
  constructor
  · rintro ⟨w, hwW, hint, hb, hgt⟩ y hy
    have hy' := (mem_lat hd _ y).1 hy
    have hw0 : w b ≠ 0 := fun h => by rw [h, map_zero] at hb; exact zero_ne_one hb
    refine ⟨(y b / w b) • w, W.smul_mem _ hwW, (mem_lat hd _ _).2 fun i => ?_⟩
    have hc : Valued.v (y b / w b) ≤ 1 := by rw [map_div₀, hb, div_one]; exact (hy' b).1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨le_trans (Valuation.map_sub _ _ _) (max_le (hy' i).1 ?_), fun hi => ?_⟩
    · rw [map_mul]; exact mul_le_one' hc (hint i)
    · rcases Nat.lt_or_ge b.val i.val with h | h
      · refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ((hy' i).2 (by omega)) ?_)
        rw [map_mul]
        calc Valued.v (y b / w b) * Valued.v (w i) ≤ 1 * Valued.v (w i) := by gcongr
          _ < 1 := by rw [one_mul]; exact hgt i (Fin.lt_def.2 h)
      · have hib : i = b := Fin.ext (by omega)
        subst hib
        rw [div_mul_cancel₀ _ hw0, sub_self, map_zero]; exact zero_lt_one
  · intro h
    obtain ⟨z, hzW, hz⟩ := h (Pi.single b 1) ((mem_lat hd _ _).2 fun i => by
      by_cases hi : i = b
      · subst hi; simp only [Pi.single_eq_same, map_one, le_refl, true_and]; intro h; omega
      · simp only [Pi.single_eq_of_ne hi, map_zero, zero_le', true_and]; exact fun _ => zero_lt_one)
    have hz' := (mem_lat hd _ _).1 hz
    have hzi : ∀ i, z i = (Pi.single b (1 : DefiniteUnitaryGroup.Ew E u) : VLf u) i - ((Pi.single b (1 : DefiniteUnitaryGroup.Ew E u) : VLf u) - z) i :=
      fun i => by simp
    refine ⟨z, hzW, fun c => ?_, ?_, fun c hc => ?_⟩
    · rw [hzi c]; refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (hz' c).1)
      by_cases hc : c = b
      · subst hc; simp
      · simp [Pi.single_eq_of_ne hc]
    · rw [hzi b, Pi.single_eq_same, Valuation.map_one_sub_of_lt _ ((hz' b).2 le_rfl)]
    · have hcb : c ≠ b := fun h => by subst h; exact lt_irrefl _ hc
      rw [hzi c, Pi.single_eq_of_ne hcb, zero_sub, Valuation.map_neg]
      exact (hz' c).2 (le_of_lt (Fin.lt_def.1 hc))

theorem jump_crd_iff (τ : Ixh → Fin 3) (t : Fin 3) (b : Ixh) : Jmp (coordinateSubspace₃ u τ t) b ↔ τ b ≤ t := by
  constructor
  · rintro ⟨y, hy, -, hb, -⟩
    by_contra h
    rw [hy b (not_le.1 h), map_zero] at hb; exact zero_ne_one hb
  · intro h
    refine ⟨Pi.single b 1, fun c hc => ?_, fun c => ?_, by simp, fun c hc => ?_⟩
    · have : c ≠ b := fun e => by subst e; exact absurd h (not_le.2 hc)
      simp [Pi.single_eq_of_ne this]
    · by_cases hc : c = b
      · subst hc; simp
      · simp [Pi.single_eq_of_ne hc]
    · have : c ≠ b := fun e => by subst e; exact lt_irrefl _ hc
      simp [Pi.single_eq_of_ne this]
end JumpCoordinateCovering
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (TraitValuation IntegralModel₂ ModelCorrespondence Cov DegreeFunctions DegreeSwap Sys lin)
variable [Rank] {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]
structure Tow (v : ι → AutomorphyLiftingStatement.Pl E) (l : ℕ) : Type 2 where
  hl : l ≠ 0
  one : ∀ a, DegOne (v a) l
  P : Type 1
  act : P → GG v → P
  act_one : ∀ p, act p 1 = p
  act_mul : ∀ p g g', act p (g * g') = act (act p g) g'
  W₁ : P → ∀ a, Subs (v a)
  W₂ : P → ∀ a, Subs (v a)
  W₁_act : ∀ p g a, W₁ (act p g) a = mvW (g a) (W₁ p a)
  W₂_act : ∀ p g a, W₂ (act p g) a = mvW (g a) (W₂ p a)
  W_alt : ∀ p a, (W₁ p a = W₂ p a ∧ Module.finrank (DefiniteUnitaryGroup.Ew E (v a)) (W₁ p a) = Rank.r) ∨
    (W₁ p a ≤ W₂ p a ∧ Module.finrank (DefiniteUnitaryGroup.Ew E (v a)) (W₁ p a) + 1 ≤ Rank.r ∧
      Rank.r + 1 ≤ Module.finrank (DefiniteUnitaryGroup.Ew E (v a)) (W₂ p a))
  sd : P → ι → Ixh → ℝ
  sd_ge : ∀ p a b, 0 ≤ sd p a b
  sd_le : ∀ p a b, sd p a b ≤ 1
  sd_zero : ∀ p a b, sd p a b = 0 ↔ ¬ Jmp (W₂ p a) b
  sd_one : ∀ p a b, sd p a b = 1 ↔ Jmp (W₁ p a) b
  sd_sum : ∀ p a, ∑ b, sd p a b = Rank.r
  Sim : ι → P → P → Prop
  Sim_refl : ∀ a p, Sim a p p
  Sim_W : ∀ a p p', Sim a p p' → W₁ p a = W₁ p' a ∧ W₂ p a = W₂ p' a
variable {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}
namespace Tow
variable (T : Tow v l)
def mv (p : T.P) (a : ι) (g : LocalGL₃ (v a)) : T.P := T.act p (Pi.mulSingle a g)
def dg (p : T.P) (a : ι) (j : ℕ) : ℝ := ∑ b : Ixh with b.val < j, T.sd p a b
def Blk (p : T.P) (a : ι) : Prop := Module.finrank (DefiniteUnitaryGroup.Ew E (v a)) (T.W₂ p a) ≤ Rank.r + 1 ∧
  Rank.r ≤ Module.finrank (DefiniteUnitaryGroup.Ew E (v a)) (T.W₁ p a) + 1
abbrev lev (a : ι) (S : Set ℕ) : Subgroup (LocalGL₃ (v a)) := ParahoricSubgroup (v a) l T.hl S
abbrev lm (a : ι) (j : ℕ) : LocalGL₃ (v a) := lam (v a) l T.hl j
end Tow
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K]
structure IntegralPointsOfModel (T : Tow v l) (σ : ι → Set ℕ) (A : IntegralModel₂ O K) where
  pt : T.P → A.Pt
  surj : Function.Surjective pt
  inv : ∀ p a, ∀ k ∈ T.lev a (σ a), pt (T.mv p a k) = pt p
  lift : ∀ x : A.SpecialFibrePoints₂, ∃ y : A.Pt, y.red = x
namespace IntegralPointsOfModel
variable {T : Tow v l} {σ : ι → Set ℕ} {A : IntegralModel₂ O K} (L : IntegralPointsOfModel T σ A)
structure ReductionInvariance (a : ι) : Prop where
  s₁ : ∀ p p' (g g' : LocalGL₃ (v a)), T.Sim a p p' → T.Blk p a → (∀ b, b = 0 ∨ b ∈ σ a →
    SameInv (T.W₁ p a) (T.W₂ p a) (g * dlt (v a) l T.hl b) (g' * dlt (v a) l T.hl b)) →
    (L.pt (T.mv p a g)).red = (L.pt (T.mv p' a g')).red
  s₂ : ∀ p p', T.Blk p a → (L.pt p).red = (L.pt p').red → ∃ k ∈ T.lev a (σ a), T.Sim a (T.mv p a k) p'
structure Cnt (γ : ModelCorrespondence A A) (a : ι) (g : LocalGL₃ (v a)) : Prop where
  hk : ∀ p, γ.hk (Finsupp.single (L.pt p) 1) =
    doubleCosetOperator₄ (T.lev a (σ a)) (T.lev a (σ a)) g (fun x => Finsupp.single (L.pt (T.mv p a x)) (1 : ℤ)) 1
  kh : ∀ p, γ.kh (Finsupp.single (L.pt p) 1) =
    doubleCosetOperator₄ (T.lev a (σ a)) (T.lev a (σ a)) g⁻¹ (fun x => Finsupp.single (L.pt (T.mv p a x)) (1 : ℤ)) 1
  rel : ∀ p y', γ.Rel y' (L.pt p) → ∃ k ∈ T.lev a (σ a), y' = L.pt (T.mv p a (k * g))
end IntegralPointsOfModel
variable (ι) in
abbrev InnerVertexIndex : Type := ι × Fin (2 * Rank.r - 1)
variable (ι) in
abbrev UOperatorIndex : Type := ι × Fin (2 * Rank.r + 1)
def stI (j : InnerVertexIndex ι) : UOperatorIndex ι := (j.1, ⟨j.2.val + 1, by omega⟩)
def cellDegreeVector (I : ι → Finset Ixh) : InnerVertexIndex ι → ℕ := fun j => ((I j.1).filter fun b => b.val < j.2.val + 1).card
variable (ι) in
def cells : Finset (InnerVertexIndex ι → ℕ) := (Finset.univ.filter fun I : ι → Finset Ixh => ∀ a, (I a).card = Rank.r).image cellDegreeVector
def bump (d : InnerVertexIndex ι → ℕ) (i : InnerVertexIndex ι) : InnerVertexIndex ι → ℕ := fun j => d j + if j = i then 1 else 0
def Swb (d : InnerVertexIndex ι → ℕ) (i : InnerVertexIndex ι) : Prop := d ∈ cells ι ∧ bump d i ∈ cells ι
def levelForgettingVertex (i : InnerVertexIndex ι) : ι → Set ℕ := fun a => if a = i.1 then indicesExcept (i.2.val + 1) else sAll
variable (ι l) in
def clearedRootDifferenceProduct : MvPolynomial (UOperatorIndex ι) ℤ := ∏ a : ι, ∏ x : Ixh × Ixh with x.1 ≠ x.2,
  ((l : MvPolynomial (UOperatorIndex ι) ℤ) ^ (x.1.val + 1) * .X (a, x.1.succ) * .X (a, x.2.castSucc) -
    (l : MvPolynomial (UOperatorIndex ι) ℤ) ^ x.2.val * .X (a, x.2.succ) * .X (a, x.1.castSucc))
structure ParahoricLevelData (ν : TraitValuation O) (n : ℕ) {T : Tow v l} {X : IntegralModel₂ O K} (Δ : DegreeFunctions ν X (InnerVertexIndex ι)) (L : IntegralPointsOfModel T (fun _ => sAll) X) (i : InnerVertexIndex ι) where
  XP : IntegralModel₂ O K
  qp : XP.QP
  p : Cov X XP
  ΔP : DegreeFunctions ν XP {j // j ≠ i}
  deg_p : ∀ j (y : X.Pt), ΔP.deg j (y.map p.π p.ov) = Δ.deg j.1 y
  LP : IntegralPointsOfModel T (levelForgettingVertex i) XP
  pt_p : ∀ q, LP.pt q = (L.pt q).map p.π p.ov
  rd : LP.ReductionInvariance i.1
  UP : Option {g : UOperatorIndex ι // g ≠ stI i} → ModelCorrespondence XP XP
  mono : ∀ g j y' y, (UP g).Rel y' y → ΔP.deg j y ≤ ΔP.deg j y'
  cntT : LP.Cnt (UP none) i.1 (T.lm i.1 (i.2.val + 1))
  cntU : ∀ g, LP.Cnt (UP (some g)) g.1.1 (T.lm g.1.1 g.1.2.val)
  YP : (InnerVertexIndex ι → ℕ) → XP.M.Opens
  lim : ∀ d, Swb d i → ΔP.Lim n (fun j => d j.1) (YP d)
  Z : Set XP.M
  clZ : IsClosed Z
  Zs : Disjoint Z (Set.range XP.g)
  Z_mem : ∀ q, (LP.pt q).red.pt ∈ Z ↔ T.W₁ q i.1 ≠ T.W₂ q i.1
  Z_loc : ∀ d, Swb d i → ∀ x : XP.SpecialFibrePoints₂, x.pt ∈ YP d → x.pt ∈ Z → ∃ (W : XP.M.Opens) (h : Γ(XP.M, W)), x.pt ∈ W ∧
    (∀ x' : XP.SpecialFibrePoints₂, x'.pt ∈ W → (x'.pt ∈ Z ↔ x'.pt ∉ XP.M.basicOpen h)) ∧
    ∃ (ξ : EtaleCohomologyTheory.Sp (DualNumber (ResidueField O)) ⟶ XP.M) (hξ : ⊤ ≤ ξ ⁻¹ᵁ W),
      ξ ≫ XP.f = EtaleCohomologyTheory.specMapOfRingHom₂ ((algebraMap _ _).comp (residue O)) ∧
      EtaleCohomologyTheory.specMapOfRingHom₂ (TrivSqZeroExt.fstHom (ResidueField O) _ _).toRingHom ≫ ξ = x.1 ∧ ξ.appLE W ⊤ hξ h ≠ 0
variable (v l K) in
structure GeometricHeckeSystem (ν : TraitValuation O) (n : ℕ) where
  T : Tow v l
  X : IntegralModel₂ O K
  qp : X.QP
  Δ : DegreeFunctions ν X (InnerVertexIndex ι)
  L : IntegralPointsOfModel T (fun _ => sAll) X
  deg_eq : ∀ j p, Δ.deg j (L.pt p) = T.dg p j.1 (j.2.val + 1)
  rd : ∀ a, L.ReductionInvariance a
  U : UOperatorIndex ι → ModelCorrespondence X X
  cnt : ∀ g, L.Cnt (U g) g.1 (T.lm g.1 g.2.val)
  mono : ∀ g j y' y, (U g).Rel y' y → Δ.deg j y ≤ Δ.deg j y'
  strict : ∀ j y' y, (U (stI j)).Rel y' y → Δ.deg j y' = Δ.deg j y → ∃ m : ℕ, Δ.deg j y = m
  Y : (InnerVertexIndex ι → ℕ) → X.M.Opens
  lim : ∀ d ∈ cells ι, Δ.Lim n d (Y d)
  ParahoricLevels : ∀ i, ParahoricLevelData ν n Δ L i
variable (ι) in
def dMin : InnerVertexIndex ι → ℕ := fun j => j.2.val + 1 - Rank.r
variable (ι) in
def dMax : InnerVertexIndex ι → ℕ := fun j => min (j.2.val + 1) Rank.r
abbrev bdB (d : ℕ) : ℕ := (2 ^ (2 * Rank.r)) ^ d
abbrev bdR (d : ℕ) : ℕ := d * (2 * Rank.r * Rank.r)
namespace GeometricHeckeSystem
variable {ν : TraitValuation O} {n : ℕ} (G : GeometricHeckeSystem v l K ν n)
structure Rest : Prop where
  st_inj : Function.Injective (stI (ι := ι))
  comm : ∀ g g', (G.U g).hk ∘ₗ (G.U g').hk = (G.U g').hk ∘ₗ (G.U g).hk
  card : (cells ι).card ≤ bdB (Fintype.card ι)
  rounding₂ : ∀ (y : G.X.Pt) (d : InnerVertexIndex ι → ℕ), (∀ j, (d j : ℝ) - 1 / 2 < G.Δ.deg j y ∧ G.Δ.deg j y ≤ d j + 1 / 2) → d ∈ cells ι
  lo₀ : ∀ (y : G.X.Pt) j, (dMin ι j : ℝ) ≤ G.Δ.deg j y
  rk_le : ∀ d ∈ cells ι, ∑ j, d j ≤ bdR (Fintype.card ι)
  swp : ∀ d' ∈ cells ι, d' ≠ dMin ι → ∃ d ∈ cells ι, ∃ i, d' = (fun j => d j + if j = i then 1 else 0) ∧
    ∑ j, d j < ∑ j, d' j ∧ Nonempty (DegreeSwap ν n l G.X G.Δ G.U stI G.Y (clearedRootDifferenceProduct ι l) d i)
def toSys (h : G.Rest) : Sys (K := K) ν n l (bdB (Fintype.card ι)) (bdR (Fintype.card ι)) where
  X := G.X
  qp := G.qp
  J := InnerVertexIndex ι
  Gn := UOperatorIndex ι
  Δ := G.Δ
  U := G.U
  st := stI
  st_inj := h.st_inj
  mono := G.mono
  strict := G.strict
  comm := h.comm
  Cl := cells ι
  card := h.card
  rounding₂ := h.rounding₂
  Y := G.Y
  lim := G.lim
  Q := clearedRootDifferenceProduct ι l
  d₀ := dMin ι
  lo₀ := h.lo₀
  rk d := ∑ j, d j
  rk_le := h.rk_le
  swp := h.swp
end GeometricHeckeSystem
def RestAll : Prop := ∀ (E : Type) [Field E] [NumberField E] (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → AutomorphyLiftingStatement.Pl E) (l : ℕ)
  (O K : Type) [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] (ν : TraitValuation O) (n : ℕ) (G : GeometricHeckeSystem v l K ν n), G.Rest
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf AbelianSchemeWithAction Tgt IsRed IsPrimaryPointsMarking HasBoundedDenominators SameInv)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
structure IsReductionAtPlace (c : AllPlacesAboveLSetting) (a : c.ι) (r : ℕ) (δ : LocalGL₃ (c.v a)) (u u' : NaiveModuliObject c.i c.κ) (sp : c.D.V →+ u.X.P c.κ)
    (sp' : c.D.V →+ u'.X.P c.κ) (φ : Hom u.X u'.X) : Prop where
  red : IsRed c.L (c.w a) r δ (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') (pcl u) (pcl u') (sp.comp (c.lw a).ι₁) (sp.comp (c.lw a).ι₂)
    (sp'.comp (c.lw a).ι₁) (sp'.comp (c.lw a).ι₂) φ
  lvl : Lvl (c.L.l ^ r) u u' φ
  pin : ∀ y, Hom.app φ _ (sp ((c.lw a).inc δ • y)) = sp' (c.L.l ^ r • y)
structure GoodReductionInfiniteLevelPoints (c : AllPlacesAboveLSetting) : Type 2 where
  P : Type 1
  act : P → GG c.v → P
  act_one : ∀ p, act p 1 = p
  act_mul : ∀ p g g', act p (g * g') = act (act p g) g'
  tpt : P → InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)
  rel : ∀ p g, Rel (c.inc g) (tpt p) (tpt (act p g))
  pt : P → c.A.Lifts
  gen : ∀ p, c.cx.IsPointOfTowerPoint c.sΩ (tpt p) (spm c.𝒪.subtype ≫ (pt p).1 ≫ c.a)
  surj : ∀ (y : c.A.Lifts) q, c.cx.IsPointOfTowerPoint c.sΩ q (spm c.𝒪.subtype ≫ y.1 ≫ c.a) → ∃ p, tpt p = q ∧ pt p = y
  u : P → NaiveModuliObject c.i c.κ
  holds_at_field : ∀ p, c.toCy.AtK (pt p).red (u p)
  pol : ∀ p, IwahoriModel.IsPol (toAbelianSchemeWithAction (u p)) (pcl (u p)) c.i.t
  rk : ∀ p, c.L.HasHeightAndDimension (toAbelianSchemeWithAction (u p))
  sp : ∀ p, c.D.V →+ (u p).X.P c.κ
  specializationSurjTorsion : ∀ p (n : ℕ) (x : (u p).X.P c.κ), 0 < n → n • x = 0 → ∃ y, sp p y = x
  sp₁ : ∀ p a, IsPrimaryPointsMarking c.L (c.w a) (toAbelianSchemeWithAction (u p)) ((sp p).comp (c.lw a).ι₁)
  sp₂ : ∀ p a, IsPrimaryPointsMarking c.L (c.L.c (c.w a)) (toAbelianSchemeWithAction (u p)) ((sp p).comp (c.lw a).ι₂)
  isog : ∀ p a δ r, HasBoundedDenominators c.L.l r δ →
    ∃ φ, IsReductionAtPlace c a r δ (u p) (u (act p (Pi.mulSingle a δ))) (sp p) (sp (act p (Pi.mulSingle a δ))) φ
  redJ : ∀ a j (J : HeckeCorrespondenceScheme c.cx (c.w a) j) p, 1 ≤ j → j ≤ 2 * Rank.r → ∀ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j,
    ∀ (z : Sp c.𝒪 ⟶ J.C) φ, IsPt J c.sΩ ((c.lw a).inc δ) (spm c.𝒪.subtype ≫ z) (tpt p) (tpt (act p (Pi.mulSingle a δ))) →
    J.Rep c.sκ (spm (residue c.𝒪) ≫ z) (u p) (u (act p (Pi.mulSingle a δ))) φ →
    IsReductionAtPlace c a 1 δ (u p) (u (act p (Pi.mulSingle a δ))) (sp p) (sp (act p (Pi.mulSingle a δ))) φ
variable {c : AllPlacesAboveLSetting}
namespace GoodReductionInfiniteLevelPoints
variable (R : GoodReductionInfiniteLevelPoints c)
abbrev mv (p : R.P) (a : c.ι) (g : LocalGL₃ (c.v a)) : R.P := R.act p (Pi.mulSingle a g)
def W₂ (p : R.P) (a : c.ι) : Subs (c.v a) := IwahoriModel.conn ((R.sp p).comp (c.lw a).ι₁)
def W₁ (p : R.P) (a : c.ι) : Subs (c.v a) := IwahoriModel.perp (IwahoriModel.conn ((R.sp p).comp (c.lw a).ι₂))
abbrev Red (p : R.P) (a : c.ι) (r : ℕ) (δ : LocalGL₃ (c.v a)) (φ : Hom (R.u p).X (R.u (R.mv p a δ)).X) : Prop :=
  IsReductionAtPlace c a r δ (R.u p) (R.u (R.mv p a δ)) (R.sp p) (R.sp (R.mv p a δ)) φ
def Sim (a : c.ι) (p p' : R.P) : Prop := ∃ θ : Hom (R.u p).X (R.u p').X, IsIso (Hom.m θ) ∧ IsOrderLinearHom (R.u p).ι (R.u p').ι θ ∧
  IwahoriModel.Mult (pcl (R.u p)) (pcl (R.u p')) θ 1 ∧ Lvl 1 (R.u p) (R.u p') θ ∧
  (∀ y, Hom.app θ _ (R.sp p ((c.lw a).ι₁ y)) = R.sp p' ((c.lw a).ι₁ y) ∧
    Hom.app θ _ (R.sp p ((c.lw a).ι₂ y)) = R.sp p' ((c.lw a).ι₂ y)) ∧
  ∀ a', a' ≠ a → ∀ b, 1 ≤ b → b < 2 * Rank.r → ∀ φ φ', R.Red p a' 1 (c.dl a' b) φ → R.Red p' a' 1 (c.dl a' b) φ' →
    c.L.Eqv (c.w a') (X := toAbelianSchemeWithAction (R.u p)) (Y₁ := toAbelianSchemeWithAction (R.u _)) (Y₂ := toAbelianSchemeWithAction (R.u _)) φ (Hom.comp φ' θ)
structure HasCompatibleSubspaces : Prop where
  W₁_act : ∀ p g a, R.W₁ (R.act p g) a = mvW (g a) (R.W₁ p a)
  W₂_act : ∀ p g a, R.W₂ (R.act p g) a = mvW (g a) (R.W₂ p a)
  ord : ∀ p a, c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction (R.u p)) →
    R.W₁ p a = R.W₂ p a ∧ Module.finrank (DefiniteUnitaryGroup.Ew c.E (c.v a)) (R.W₁ p a) = Rank.r
  non : ∀ p a, ¬ c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction (R.u p)) → R.W₁ p a ≤ R.W₂ p a ∧
    Module.finrank (DefiniteUnitaryGroup.Ew c.E (c.v a)) (R.W₁ p a) + 1 ≤ Rank.r ∧ Rank.r + 1 ≤ Module.finrank (DefiniteUnitaryGroup.Ew c.E (c.v a)) (R.W₂ p a)
  refl : ∀ a p, R.Sim a p p
  sim : ∀ a p p', R.Sim a p p' → R.W₁ p a = R.W₁ p' a ∧ R.W₂ p a = R.W₂ p' a
def IsPtM {S : Set (c.ι × ℕ)} {X : FlagLevelScheme c S} (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (pt : R.P → M.A.Pt) : Prop :=
  ∀ p, M.up (pt p) ≫ X.π = (R.pt p).1 ≫ c.a ∧ X.toXL₀.IsLevelPointOf c.sΩ (spm c.𝒪.subtype ≫ M.up (pt p)) (R.tpt p)
end GoodReductionInfiniteLevelPoints
abbrev AllPlacesAboveLSetting.lv (c : AllPlacesAboveLSetting) (S : Set (c.ι × ℕ)) (a : c.ι) : Subgroup (LocalGL₃ (c.v a)) := ParahoricSubgroup (c.v a) c.L.l c.lne {b | (a, b) ∈ S}
def InfiniteLevelPointsExist : Prop := ∀ c : AllPlacesAboveLSetting, Nonempty (GoodReductionInfiniteLevelPoints c)
def InfiniteLevelSubspacesExist : Prop := ∀ (c : AllPlacesAboveLSetting) (R : GoodReductionInfiniteLevelPoints c), R.HasCompatibleSubspaces
def PtS : Prop := ∀ (c : AllPlacesAboveLSetting) (R : GoodReductionInfiniteLevelPoints c) (S : Set (c.ι × ℕ)) (X : FlagLevelScheme c S) (M : ModelBaseChange₃ c.toCy X.toXL₀.f), S ⊆ SIw c.ι →
  ∃ pt : R.P → M.A.Pt, R.IsPtM M pt ∧ Function.Surjective pt ∧ (∀ p a, ∀ k ∈ c.lv S a, pt (R.mv p a k) = pt p) ∧
    ∀ x : M.A.SpecialFibrePoints₂, ∃ y : M.A.Pt, y.red = x
def GeometricCorrespondencePointCount : Prop := ∀ (c : AllPlacesAboveLSetting) (S : Set (c.ι × ℕ)) (X : FlagLevelScheme c S) (a : c.ι) (j : ℕ) (hj : j ≤ 2 * Rank.r) (g : LocalGL₃ (c.v a))
  (γ : HeckeCorrespondenceScheme₃ X X a j hj g) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω)
  (q : LocalGL₃ (c.v a) → InfiniteLevelPoint c.D (s.comp c.s₀)) (z : LocalGL₃ (c.v a) → (Sp Ω ⟶ X.C)), S ⊆ SIw c.ι → 1 ≤ j →
  g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j → Function.Injective s → (∀ h, Rel ((c.lw a).inc h) (q 1) (q h)) →
  (∀ h, X.toXL₀.IsLevelPointOf s (z h) (q h)) →
  (∃ e : {t : Sp Ω ⟶ γ.C // t ≫ γ.c₂ = z 1} ≃ MulAction.orbit (c.lv S a) (g : LocalGL₃ (c.v a) ⧸ c.lv S a),
    ∀ t, t.1 ≫ γ.c₁ = z (e t).1.out) ∧
  ∃ e : {t : Sp Ω ⟶ γ.C // t ≫ γ.c₁ = z 1} ≃ MulAction.orbit (c.lv S a) ((g⁻¹ : LocalGL₃ (c.v a)) : LocalGL₃ (c.v a) ⧸ c.lv S a),
    ∀ t, t.1 ≫ γ.c₂ = z (e t).1.out
def IntegralCorrespondencePointCount : Prop := ∀ (c : AllPlacesAboveLSetting) (R : GoodReductionInfiniteLevelPoints c) (S : Set (c.ι × ℕ)) (X : FlagLevelScheme c S) (a : c.ι) (j : ℕ) (hj : j ≤ 2 * Rank.r)
  (g : LocalGL₃ (c.v a)) (γ : HeckeCorrespondenceScheme₃ X X a j hj g) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (Γ : NearbyCycles.ModelCorrespondence M.A M.A) (pt : R.P → M.A.Pt), S ⊆ SIw c.ι →
  1 ≤ j → g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j → IsCorrespondenceBaseChange γ.toXC₀ M M Γ → R.IsPtM M pt → ∀ p,
  Γ.hk (Finsupp.single (pt p) 1) = doubleCosetOperator₄ (c.lv S a) (c.lv S a) g (fun x => Finsupp.single (pt (R.mv p a x)) (1 : ℤ)) 1 ∧
  Γ.kh (Finsupp.single (pt p) 1) = doubleCosetOperator₄ (c.lv S a) (c.lv S a) g⁻¹ (fun x => Finsupp.single (pt (R.mv p a x)) (1 : ℤ)) 1 ∧
  ∀ y', Γ.Rel y' (pt p) ↔ ∃ k ∈ c.lv S a, y' = pt (R.mv p a (k * g))
def StepTypesFromSubspaces : Prop := ∀ (c : AllPlacesAboveLSetting) (R : GoodReductionInfiniteLevelPoints c) (Jf : c.ι → Finset ℕ) (X : FlagLevelScheme c (sJ Jf)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (pt : R.P → M.A.Pt),
  OkJ Jf → R.IsPtM M pt → ∀ (p : R.P) (K : IsogenyChainsAtPoint X c.sκ (M.uq (pt p).red)) (a : c.ι) (b : Ixh), b.val ∈ Jf a → b.val + 1 ∈ Jf a →
  ((K.C a).StE c.κ b (b + 1) ↔ ¬ Jmp (R.W₂ p a) b) ∧ ((K.C a).StM c.κ b (b + 1) ↔ Jmp (R.W₁ p a) b)
def indexVertex {ι : Type} (j : InnerVertexIndex ι) : ι × ℕ := (j.1, j.2.val + 1)
def dgx {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {ν : NearbyCycles.TraitValuation O} {A : NearbyCycles.IntegralModel₂ O K} {ι : Type}
    (Δ : NearbyCycles.DegreeFunctions ν A (InnerVertexIndex ι)) (y : A.Pt) (a : ι) (j : ℕ) : ℝ :=
  if h : 1 ≤ j ∧ j < 2 * Rank.r then Δ.deg (a, ⟨j - 1, by omega⟩) y else if j = 0 then 0 else Rank.r
def IwahoriLevelDegrees : Prop := ∀ (c : AllPlacesAboveLSetting) (R : GoodReductionInfiniteLevelPoints c) (X : FlagLevelScheme c (sJ fun _ => jA)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (pt : R.P → M.A.Pt)
  (ν : NearbyCycles.TraitValuation c.𝒪) (Δ : NearbyCycles.DegreeFunctions ν M.A (InnerVertexIndex c.ι)), ν.v c.L.l = 1 → R.IsPtM M pt → IsChainDegreeSystem M indexVertex Δ → ∀ (p : R.P) (a : c.ι) (b : Ixh),
  dgx Δ (pt p) a b ≤ dgx Δ (pt p) a (b + 1) ∧ dgx Δ (pt p) a (b + 1) ≤ dgx Δ (pt p) a b + 1 ∧
  (dgx Δ (pt p) a (b + 1) = dgx Δ (pt p) a b ↔ ¬ Jmp (R.W₂ p a) b) ∧
  (dgx Δ (pt p) a (b + 1) = dgx Δ (pt p) a b + 1 ↔ Jmp (R.W₁ p a) b)
def IwahoriLevelMonotonicity : Prop := ∀ (c : AllPlacesAboveLSetting) (R : GoodReductionInfiniteLevelPoints c) (X : FlagLevelScheme c (sJ fun _ => jA)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (pt : R.P → M.A.Pt)
  (ν : NearbyCycles.TraitValuation c.𝒪) (Δ : NearbyCycles.DegreeFunctions ν M.A (InnerVertexIndex c.ι)), ν.v c.L.l = 1 → R.IsPtM M pt → IsChainDegreeSystem M indexVertex Δ → ∀ (p : R.P) (a : c.ι),
  (∀ j ≤ 2 * Rank.r, (∀ b, dgx Δ (pt p) a b ≤ dgx Δ (pt (R.mv p a (c.lm a j))) a b) ∧
    (dgx Δ (pt (R.mv p a (c.lm a j))) a j = dgx Δ (pt p) a j → ∃ m : ℕ, dgx Δ (pt p) a j = m)) ∧
  ∀ j, 1 ≤ j → j ≤ 2 * Rank.r → ∀ g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j, ∀ a', a' ≠ a → ∀ b,
    dgx Δ (pt (R.mv p a g)) a' b = dgx Δ (pt p) a' b
def GoodReductionInfiniteLevelPoints.Blk (R : GoodReductionInfiniteLevelPoints c) (p : R.P) (a : c.ι) : Prop := Module.finrank (DefiniteUnitaryGroup.Ew c.E (c.v a)) (R.W₂ p a) ≤ Rank.r + 1 ∧
  Rank.r ≤ Module.finrank (DefiniteUnitaryGroup.Ew c.E (c.v a)) (R.W₁ p a) + 1
def InfiniteLevelPointReductions : Prop := ∀ (c : AllPlacesAboveLSetting) (R : GoodReductionInfiniteLevelPoints c) (Jf : c.ι → Finset ℕ) (X : FlagLevelScheme c (sJ Jf)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (pt : R.P → M.A.Pt)
  (a : c.ι), OkJ Jf → R.IsPtM M pt → ∀ p p' (g g' : LocalGL₃ (c.v a)), R.Sim a p p' → R.Blk p a →
  (∀ b, b = 0 ∨ (a, b) ∈ sJ Jf → SameInv (R.W₁ p a) (R.W₂ p a) (g * c.dl a b) (g' * c.dl a b)) →
  (pt (R.mv p a g)).red = (pt (R.mv p' a g')).red
def SimP : Prop := ∀ (c : AllPlacesAboveLSetting) (R : GoodReductionInfiniteLevelPoints c) (Jf : c.ι → Finset ℕ) (X : FlagLevelScheme c (sJ Jf)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (pt : R.P → M.A.Pt)
  (a : c.ι), (∀ a', a' ≠ a → Jf a' = jA) → (Jf a = jA ∨ ∃ i, 1 ≤ i ∧ i < 2 * Rank.r ∧ Jf a = jP i) → R.IsPtM M pt →
  ∀ p p', (pt p).red = (pt p').red → ∃ k ∈ c.lv (sJ Jf) a, R.Sim a (R.mv p a k) p'
def OpenSetOfCell : Prop := ∀ (c : AllPlacesAboveLSetting) (Jf : c.ι → Finset ℕ) (X : FlagLevelScheme c (sJ Jf)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (ν : NearbyCycles.TraitValuation c.𝒪) (I : Type)
  (Δ : NearbyCycles.DegreeFunctions ν M.A I) (d : I → ℕ) (V : X.C.Opens), ν.v c.L.l = 1 → LocalFunctionsComeFromModel M Δ →
  SmoothOfRelativeDimension c.dm (V.ι ≫ X.toXL₀.f) → (∀ t : X.C, (X.toXL₀.f t).asIdeal = ⊥ → t ∈ V) →
  (∀ y : M.A.Pt, M.uq y.red (closedPoint c.κ) ∈ V ↔ ∀ i, Δ.deg i y = d i) → Δ.Lim c.dm d (M.b ⁻¹ᵁ V)
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (TraitValuation IntegralModel₂ ModelCorrespondence Cov DegreeFunctions DegreeSwap Sys lin)
variable [Rank]
structure LocalHeckeResults : Prop where
  cosU : LevelDoubleCosetDecomposition
  cosT : ParahoricDoubleCosetDecomposition
  uOperatorsCommute₃ : UOperatorsCommute
  jumpNormalForm : JumpNormalFormRotation
  outU : CellRepresentativeInParabolic
  levS : LatticeInvariantsDependOnLevi
  cntZ : SupersingularLocusCount
  cntO : OrdinaryLocusCount
def tyW (I : Finset Ixh) : Ixh → Fin 3 := fun b => if b ∈ I then 0 else 2
def WordsAndTubes : Prop := ∀ (E : Type) [Field E] [NumberField E] (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → AutomorphyLiftingStatement.Pl E) (l : ℕ)
  (T : Tow v l),
  Function.Injective (stI (ι := ι)) ∧ (cells ι).card ≤ bdB (Fintype.card ι) ∧
  (∀ d ∈ cells ι, ∑ j, d j ≤ bdR (Fintype.card ι)) ∧ dMin ι ∈ cells ι ∧ dMax ι ∈ cells ι ∧
  (∀ d' ∈ cells ι, d' ≠ dMin ι → ∃ d i, Swb d i ∧ d' = bump d i) ∧
  (∀ d i, Swb d i → ∃ I : ι → Finset Ixh, (∀ a, (I a).card = Rank.r) ∧ d = cellDegreeVector I ∧ AtB (tyW (I i.1)) (i.2.val + 1) 2 0 ∧
    bump d i = cellDegreeVector (Function.update I i.1 ((I i.1).map (adjacentTransposition (i.2.val + 1)).toEmbedding)) ∧
    tyW ((I i.1).map (adjacentTransposition (i.2.val + 1)).toEmbedding) = tyW (I i.1) ∘ adjacentTransposition (i.2.val + 1)) ∧
  (∀ p (d : InnerVertexIndex ι → ℕ), (∀ j : InnerVertexIndex ι, (d j : ℝ) - 1 / 2 < T.dg p j.1 (j.2.val + 1) ∧ T.dg p j.1 (j.2.val + 1) ≤ d j + 1 / 2) →
    d ∈ cells ι) ∧
  (∀ p (j : InnerVertexIndex ι), (dMin ι j : ℝ) ≤ T.dg p j.1 (j.2.val + 1)) ∧
  (∀ p d i, Swb d i →
    ((∀ j, j ≠ i → T.dg p j.1 (j.2.val + 1) ≤ d j) → T.dg p i.1 (i.2.val + 1) ≤ d i + 1) ∧
    ∀ c : ℝ, 0 < c → (∀ j, j ≠ i → (d j : ℝ) - c < T.dg p j.1 (j.2.val + 1)) → (d i : ℝ) - c < T.dg p i.1 (i.2.val + 1)) ∧
  ∀ p (I : ι → Finset Ixh), (∀ a, (I a).card = Rank.r) →
    ((∀ j : InnerVertexIndex ι, T.dg p j.1 (j.2.val + 1) = cellDegreeVector I j) ↔ ∀ a, HasJumpPatternOn (fun _ => True) (tyW (I a)) (T.W₁ p a) (T.W₂ p a)) ∧
    ((∀ j : InnerVertexIndex ι, T.dg p j.1 (j.2.val + 1) = cellDegreeVector I j) → ∀ a, T.W₁ p a = T.W₂ p a ∧ T.Blk p a) ∧
    ∀ i : InnerVertexIndex ι, AtB (tyW (I i.1)) (i.2.val + 1) 2 0 →
      ((∀ j : InnerVertexIndex ι, j ≠ i → T.dg p j.1 (j.2.val + 1) = cellDegreeVector I j) ↔
        (∀ a, a ≠ i.1 → HasJumpPatternOn (fun _ => True) (tyW (I a)) (T.W₁ p a) (T.W₂ p a)) ∧
        HasJumpPatternOn (IsOffBlock (i.2.val + 1)) (tyW (I i.1)) (T.W₁ p i.1) (T.W₂ p i.1)) ∧
      ((∀ j : InnerVertexIndex ι, j ≠ i → T.dg p j.1 (j.2.val + 1) = cellDegreeVector I j) → T.Blk p i.1 ∧
        (T.W₁ p i.1 = T.W₂ p i.1 ↔ T.dg p i.1 (i.2.val + 1) = cellDegreeVector I i ∨ T.dg p i.1 (i.2.val + 1) = cellDegreeVector I i + 1) ∧
        (T.W₁ p i.1 ≠ T.W₂ p i.1 → HasJumpPatternOn (fun _ => True)
          (fun b => if IsOffBlock (i.2.val + 1) b then tyW (I i.1) b else 1) (T.W₁ p i.1) (T.W₂ p i.1)))
def ReducedCountsExist : Prop := ∀ (E : Type) [Field E] [NumberField E] (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → AutomorphyLiftingStatement.Pl E) (l : ℕ)
  (O K : Type) [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] (T : Tow v l) (σ : ι → Set ℕ) (A : IntegralModel₂ O K) (L : IntegralPointsOfModel T σ A)
  (a : ι) (γ : ModelCorrespondence A A) (g : LocalGL₃ (v a)) (Y : Set A.M), L.ReductionInvariance a → L.Cnt γ a g → (∀ p, (L.pt p).red.pt ∈ Y → T.Blk p a) →
  (∃ ρ, γ.Red Y Y ρ) ∧ (∃ ρ, γ.Der Y Y ρ) ∧
  (∀ ρ, γ.Red Y Y ρ → ∀ p, (L.pt p).red.pt ∈ Y → ρ (L.pt p).red = doubleCosetOperator₄ (T.lev a (σ a)) (T.lev a (σ a)) g
    (fun x => if (L.pt (T.mv p a x)).red.pt ∈ Y then Finsupp.single (L.pt (T.mv p a x)).red (1 : ℤ) else 0) 1) ∧
  ∀ ρ, γ.Der Y Y ρ → ∀ p, (L.pt p).red.pt ∈ Y → ρ (L.pt p).red = doubleCosetOperator₄ (T.lev a (σ a)) (T.lev a (σ a)) g⁻¹
    (fun x => if (L.pt (T.mv p a x)).red.pt ∈ Y then Finsupp.single (L.pt (T.mv p a x)).red (1 : ℤ) else 0) 1
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def succOperatorIndex (i : InnerVertexIndex ι) : {g : UOperatorIndex ι // g ≠ stI i} :=
  ⟨(i.1, ⟨i.2.val + 2, by omega⟩), fun h => by have := congrArg (fun x : UOperatorIndex ι => x.2.val) h; simp [stI] at this⟩
def predOperatorIndex (i : InnerVertexIndex ι) : {g : UOperatorIndex ι // g ≠ stI i} :=
  ⟨(i.1, ⟨i.2.val, by omega⟩), fun h => by have := congrArg (fun x : UOperatorIndex ι => x.2.val) h; simp [stI] at this⟩
abbrev side (d : InnerVertexIndex ι → ℕ) (i : InnerVertexIndex ι) (ε : Bool) : InnerVertexIndex ι → ℕ := fun j => d j + if ε ∧ j = i then 1 else 0
end
def GeometricCommutation : Prop := ∀ (E : Type) [Field E] [NumberField E] (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → AutomorphyLiftingStatement.Pl E) (l : ℕ)
  (O K : Type) [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] (ν : TraitValuation O) (n : ℕ) (G : GeometricHeckeSystem v l K ν n),
  (∀ g g', (G.U g).hk ∘ₗ (G.U g').hk = (G.U g').hk ∘ₗ (G.U g).hk) ∧ ∀ i,
  (∀ g g', ((G.ParahoricLevels i).UP g).hk ∘ₗ ((G.ParahoricLevels i).UP g').hk = ((G.ParahoricLevels i).UP g').hk ∘ₗ ((G.ParahoricLevels i).UP g).hk) ∧
  ∀ (g : {g : UOperatorIndex ι // g ≠ stI i}) (y : G.X.Pt),
    ((G.U g.1).hk (Finsupp.single y 1)).mapDomain (fun y => y.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov) =
      ((G.ParahoricLevels i).UP (some g)).hk (Finsupp.single (y.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov) 1)
def NonOrdinaryLocusTwoCells : Prop := ∀ (E : Type) [Field E] [NumberField E] (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → AutomorphyLiftingStatement.Pl E) (l : ℕ)
  (O K : Type) [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] (ν : TraitValuation O) (n : ℕ) (G : GeometricHeckeSystem v l K ν n) d i, Swb d i →
  (∀ y : G.X.Pt, (y.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov).red.pt ∈ (G.ParahoricLevels i).YP d →
    ((y.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov).red.pt ∉ (G.ParahoricLevels i).Z ↔ G.Δ.deg i y = d i ∨ G.Δ.deg i y = d i + 1)) ∧
  (∀ g y' y, ((G.ParahoricLevels i).UP g).Rel y' y → (y'.red.pt ∈ (G.ParahoricLevels i).Z ↔ y.red.pt ∈ (G.ParahoricLevels i).Z)) ∧
  (∀ (g : {g : UOperatorIndex ι // g ≠ stI i}) y' y, (G.U g.1).Rel y' y → (y'.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov).red.pt ∈ (G.ParahoricLevels i).YP d →
    (y.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov).red.pt ∈ (G.ParahoricLevels i).YP d → G.Δ.deg i y' = d i + 1 → G.Δ.deg i y = d i + 1) ∧
  ∀ (ε : Bool) (x : (G.ParahoricLevels i).XP.SpecialFibrePoints₂), x.pt ∈ (G.ParahoricLevels i).YP d → x.pt ∉ (G.ParahoricLevels i).Z →
    ∃! x' : G.X.SpecialFibrePoints₂, x'.pt ∈ G.Y (side d i ε) ∧ x'.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov = x
def CountsOnZ : Prop := ∀ (E : Type) [Field E] [NumberField E] (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → AutomorphyLiftingStatement.Pl E) (l : ℕ)
  (O K : Type) [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] (ν : TraitValuation O) (n : ℕ) (G : GeometricHeckeSystem v l K ν n) d i, Swb d i →
  ∀ ρ σ : Option {g : UOperatorIndex ι // g ≠ stI i} → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ,
  (∀ g, g = none ∨ g = some (succOperatorIndex i) ∨ g = some (predOperatorIndex i) →
    ((G.ParahoricLevels i).UP g).Red ((G.ParahoricLevels i).YP d) ((G.ParahoricLevels i).YP d) (ρ g) ∧ ((G.ParahoricLevels i).UP g).Der ((G.ParahoricLevels i).YP d) ((G.ParahoricLevels i).YP d) (σ g)) →
  ∀ x : (G.ParahoricLevels i).XP.SpecialFibrePoints₂, x.pt ∈ (G.ParahoricLevels i).YP d → x.pt ∈ (G.ParahoricLevels i).Z →
    lin (ρ none) (ρ none x) = (((l : ℤ) + 1) ^ 2) • lin (ρ (some (succOperatorIndex i))) (ρ (some (predOperatorIndex i)) x) ∧
    lin (σ none) (σ none x) = (((l : ℤ) + 1) ^ 2) • lin (σ (some (predOperatorIndex i))) (σ (some (succOperatorIndex i)) x)
def OrdinaryPartCounts : Prop := ∀ (E : Type) [Field E] [NumberField E] (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → AutomorphyLiftingStatement.Pl E) (l : ℕ)
  (O K : Type) [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] (ν : TraitValuation O) (n : ℕ) (G : GeometricHeckeSystem v l K ν n) d i, Swb d i →
  ∀ (ρ : Option {g : UOperatorIndex ι // g ≠ stI i} → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ) (ρU : Bool → G.X.SpecialFibrePoints₂ → G.X.SpecialFibrePoints₂ →₀ ℤ)
    (ρS : Bool → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ → (G.ParahoricLevels i).XP.SpecialFibrePoints₂ →₀ ℤ),
  (∀ g, g = none ∨ g = some (succOperatorIndex i) ∨ g = some (predOperatorIndex i) → ((G.ParahoricLevels i).UP g).Red ((G.ParahoricLevels i).YP d) ((G.ParahoricLevels i).YP d) (ρ g)) →
  (∀ ε : Bool, (G.U (stI i)).Red (G.Y (side d i ε)) (G.Y (side d i ε)) (ρU ε)) →
  (∀ (ε : Bool) (x : G.X.SpecialFibrePoints₂), x.pt ∈ G.Y (side d i ε) → ρS ε (x.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov) =
    (ρU ε x).mapDomain fun x => x.map (G.ParahoricLevels i).p.π (G.ParahoricLevels i).p.ov) →
  ∀ (ε : Bool) (x : (G.ParahoricLevels i).XP.SpecialFibrePoints₂), x.pt ∈ (G.ParahoricLevels i).YP d → x.pt ∉ (G.ParahoricLevels i).Z →
    lin (ρ none) (ρS ε x) = lin (ρS ε) (ρ none x) ∧
    lin (ρ none) (ρS ε x) = (1 : ℤ) • lin (ρS ε) (ρS ε x) + ((l : ℤ) ^ 1) • lin (ρ (some (succOperatorIndex i))) (ρ (some (predOperatorIndex i)) x)
def ParahoricPolynomialExists : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (l : ℕ) (i : InnerVertexIndex ι),
  ∃ QP : MvPolynomial (Option {g : UOperatorIndex ι // g ≠ stI i}) ℤ, ∀ (R : Type 1) [CommRing R] (u : UOperatorIndex ι → Rˣ) (t : R), IsUnit (l : R) →
    (u (stI i) : R) * t = ((1 : ℤ) : R) * (u (stI i) : R) ^ 2 + (l : R) ^ 1 * ((u (succOperatorIndex i).1 : R) * u (predOperatorIndex i).1) →
    Associated (MvPolynomial.aeval (fun g : Option {g : UOperatorIndex ι // g ≠ stI i} => g.elim t fun g => (u g.1 : R)) QP)
      (MvPolynomial.aeval (fun g => (u g : R)) (clearedRootDifferenceProduct ι l)) ∧
    t ^ 2 - ((((l : ℤ) + 1) ^ 2 : ℤ) : R) * ((u (succOperatorIndex i).1 : R) * u (predOperatorIndex i).1) ∣
      MvPolynomial.aeval (fun g => (u g : R)) (clearedRootDifferenceProduct ι l)
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
section
variable {E : Type} [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) {A : Type} [AddCommGroup A]
abbrev IwH : Subgroup (LocalGL₃ u) := ParahoricSubgroup u l hl sAll
abbrev MxH : Subgroup (LocalGL₃ u) := ParahoricSubgroup u l hl ∅
abbrev opU (j : ℕ) (f : LocalGL₃ u → A) : LocalGL₃ u → A := doubleCosetOperator₄ (IwH u l hl) (IwH u l hl) (lam u l hl j) f
abbrev opS (i : ℕ) (f : LocalGL₃ u → A) : LocalGL₃ u → A := doubleCosetOperator₄ (IwH u l hl) (IwH u l hl) (localPermutationMatrix₂ u (adjacentTransposition i)) f
abbrev opP (f : LocalGL₃ u → A) : LocalGL₃ u → A := doubleCosetOperator₄ (MxH u l hl) (IwH u l hl) 1 f
abbrev opT (j : ℕ) (f : LocalGL₃ u → A) : LocalGL₃ u → A := doubleCosetOperator₄ (MxH u l hl) (MxH u l hl) (lam u l hl j) f
end
def fullFlagCount (l m : ℕ) : ℕ := ∏ i ∈ Finset.range m, ∑ k ∈ Finset.range (i + 1), l ^ k
def IwahoriHeckeRelations : Prop := ∀ (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0), DegOne u l →
  ∀ (A : Type) [AddCommGroup A] (f : LocalGL₃ u → A), IsRightInvariantUnder (IwH u l hl) f → ∀ i, 1 ≤ i → i < 2 * Rank.r →
  IsRightInvariantUnder (IwH u l hl) (opS u l hl i f) ∧
  opS u l hl i (opS u l hl i f) + opS u l hl i f = l • opS u l hl i f + l • f ∧
  (∀ j, j ≤ 2 * Rank.r → j ≠ i → opS u l hl i (opU u l hl j f) = opU u l hl j (opS u l hl i f)) ∧
  opU u l hl i (opS u l hl i (opU u l hl i f)) + opU u l hl i (opU u l hl i f) =
    l • opU u l hl i (opU u l hl i f) + l • opU u l hl (i - 1) (opU u l hl (i + 1) (opS u l hl i f)) ∧
  opP u l hl (opS u l hl i f) = l • opP u l hl f ∧
  IsRightInvariantUnder (ParahoricSubgroup u l hl (indicesExcept i)) (f + opS u l hl i f) ∧ (IsRightInvariantUnder (ParahoricSubgroup u l hl (indicesExcept i)) f → opS u l hl i f = l • f)
def IwahoriHeckeGenerationCounts : Prop := ∀ (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0), DegOne u l →
  ∀ (A : Type) [AddCommGroup A] (f : LocalGL₃ u → A),
  ((∀ i, 1 ≤ i → i < 2 * Rank.r → IsRightInvariantUnder (ParahoricSubgroup u l hl (indicesExcept i)) f) → IsRightInvariantUnder (MxH u l hl) f) ∧
  (IsRightInvariantUnder (IwH u l hl) f → IsRightInvariantUnder (MxH u l hl) (opP u l hl f) ∧ opU u l hl 0 f = f) ∧
  (IsRightInvariantUnder (MxH u l hl) f → opP u l hl f = fullFlagCount l (2 * Rank.r) • f ∧ ∀ j, j ≤ 2 * Rank.r → IsRightInvariantUnder (MxH u l hl) (opT u l hl j f) ∧
    opP u l hl (opU u l hl j f) = (l ^ (j * (2 * Rank.r - j)) * fullFlagCount l j * fullFlagCount l (2 * Rank.r - j)) • opT u l hl j f)
def UOneEqReflectionsMulRotation : Prop := ∀ (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0), DegOne u l →
  ∀ (A : Type) [AddCommGroup A] [Module ℚ A],
  Set.BijOn (opU u l hl 1 (A := A)) {f | IsRightInvariantUnder (IwH u l hl) f} {f | IsRightInvariantUnder (IwH u l hl) f}
def RightInvariantFunctions₄ {G : Type} [Group G] (H : Subgroup G) (A : Type) [AddCommGroup A] : Submodule ℤ (G → A) where
  carrier := {f | IsRightInvariantUnder H f}
  zero_mem' _ _ _ := rfl
  add_mem' ha hb x k hk := by simp [ha x k hk, hb x k hk]
  smul_mem' c f hf x k hk := by simp [hf x k hk]
def esymmUPolynomial (l j : ℕ) : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ := ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset Ixh),
  (∏ b ∈ I, (l : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ) ^ b.val * .X b.succ) * ∏ b ∈ Iᶜ, .X b.castSucc
def SatakeActionOnSphericalVectors : Prop := ∀ (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0), DegOne u l →
  ∀ (A : Type) [AddCommGroup A] [Module ℚ A]
    (ρ : MvPolynomial (Fin (2 * Rank.r + 1)) ℤ →+* Module.End ℤ (RightInvariantFunctions₄ (IwH u l hl) A)),
  (∀ j f, (ρ (.X j) f).1 = opU u l hl j.val f.1) → (∀ j, IsUnit (ρ (.X j))) ∧
  ∀ j, j ≤ 2 * Rank.r → ∀ f g : RightInvariantFunctions₄ (IwH u l hl) A, IsRightInvariantUnder (MxH u l hl) f.1 → g.1 = opT u l hl j f.1 →
    ρ (esymmUPolynomial l j) f = l ^ (j * (j - 1) / 2) • ρ (∏ b : Ixh, .X b.castSucc) g
section
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0)
def prL (S : Set ℕ) : Subgroup (GG v) := Subgroup.pi Set.univ fun a => ParahoricSubgroup (v a) l hl S
def atP {A : Type} (a : ι) (D : (LocalGL₃ (v a) → A) → LocalGL₃ (v a) → A) (f : GG v → A) (x : GG v) : A :=
  D (fun y => f (x * Pi.mulSingle a y)) 1
structure HMod (A : Type) [AddCommGroup A] where
  ρU : MvPolynomial (UOperatorIndex ι) ℤ →+* Module.End ℤ (RightInvariantFunctions₄ (prL v l hl sAll) A)
  ρT : MvPolynomial (ι × ℕ) ℤ →+* Module.End ℤ (RightInvariantFunctions₄ (prL v l hl ∅) A)
  pu : RightInvariantFunctions₄ (prL v l hl sAll) A →ₗ[ℤ] RightInvariantFunctions₄ (prL v l hl ∅) A
  pl : RightInvariantFunctions₄ (prL v l hl ∅) A →ₗ[ℤ] RightInvariantFunctions₄ (prL v l hl sAll) A
  hU : ∀ g f, (ρU (.X g) f).1 = atP v g.1 (opU (v g.1) l hl g.2.val) f.1
  hT : ∀ a j f, (ρT (.X (a, j)) f).1 = atP v a (opT (v a) l hl (min j (2 * Rank.r))) f.1
  hpu : ∀ f, (pu f).1 = doubleCosetOperator₄ (prL v l hl ∅) (prL v l hl sAll) 1 f.1
  hpl : ∀ f, (pl f).1 = f.1
end
def SphericalAlgebraCommutative : Prop := ∀ (E : Type) [Field E] [NumberField E] (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → AutomorphyLiftingStatement.Pl E) (l : ℕ)
  (hl : l ≠ 0), (∀ a, DegOne (v a) l) → ∀ (A : Type) [AddCommGroup A], Nonempty (HMod v l hl A) ∧
  ∀ (M : HMod v l hl A) r t, M.ρT t ∘ₗ M.pu ∘ₗ M.ρU r ∘ₗ M.pl = M.pu ∘ₗ M.ρU r ∘ₗ M.pl ∘ₗ M.ρT t
def HFin : Prop := ∀ (E : Type) [Field E] [NumberField E] (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → AutomorphyLiftingStatement.Pl E) (l : ℕ)
  (hl : l ≠ 0), (∀ a, DegOne (v a) l) → ∀ m N : ℕ, 0 < N → ∃ (e k s : ℕ) (Pc : Fin s → MvPolynomial (ι × ℕ) ℤ)
    (r : Fin s → MvPolynomial (UOperatorIndex ι) ℤ), ∀ (A : Type) [AddCommGroup A] (M : HMod v l hl A),
    M.ρT ((l : MvPolynomial (ι × ℕ) ℤ) ^ e * (∏ a, .X (a, 2 * Rank.r)) ^ k * (∏ a, genericHeckeElement₂ l fun j => .X (a, j)) ^ N) =
      ∑ i, M.ρT (Pc i) ∘ₗ M.pu ∘ₗ M.ρU (r i * (∏ g, .X g) ^ m * clearedRootDifferenceProduct ι l ^ N) ∘ₗ M.pl
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
namespace PolynomialFactorAtPlace
variable [Rank]
section gen
variable {S : Type*} [CommRing S]
def facR (l : ℕ) (w : ℕ → S) (b c : ℕ) : S :=
  (l : S) ^ (b + 1) * w (b + 1) * w c - (l : S) ^ c * w (c + 1) * w b
def placeP (l : ℕ) (w : ℕ → S) : S := ∏ x : Ixh × Ixh with x.1 ≠ x.2, facR l w x.1.val x.2.val
def adjacentRowPairQuotient (l m : ℕ) (w : ℕ → S) (T : S) (z : ℕ) : S :=
  (l : S) ^ (2 * m + 3) * w (m + 2) * w m * w z ^ 2 - (l : S) ^ z * (l : S) ^ (m + 1) * w (z + 1) * w z * w m * T +
    (l : S) ^ (2 * z) * w (z + 1) ^ 2 * w m ^ 2
def adjacentColumnPairQuotient (l m : ℕ) (w : ℕ → S) (T : S) (z : ℕ) : S :=
  (l : S) ^ (2 * z + 2) * w (z + 1) ^ 2 * w m ^ 2 - (l : S) ^ z * (l : S) ^ (m + 1) * w (z + 1) * w z * w m * T +
    (l : S) ^ (2 * m + 1) * w (m + 2) * w m * w z ^ 2
def pairC (l m : ℕ) (w : ℕ → S) (T : S) : S := T ^ 2 - ((((l : ℤ) + 1) ^ 2 : ℤ) : S) * (w (m + 2) * w m)
def stepsOffAdjacentPair (m : ℕ) : Finset Ixh := Finset.univ.filter fun b => b.val ≠ m ∧ b.val ≠ m + 1
def adjacentPairQuotientProduct (l m : ℕ) (w : ℕ → S) (T : S) : S :=
  pairC l m w T * (∏ c ∈ stepsOffAdjacentPair m, adjacentRowPairQuotient l m w T c.val) *
    ∏ b ∈ stepsOffAdjacentPair m, (adjacentColumnPairQuotient l m w T b.val * ∏ c ∈ stepsOffAdjacentPair m, if b ≠ c then facR l w b.val c.val else 1)
theorem mul_facR_mul_facR_eq_adjacentRowPairQuotient (l m : ℕ) (w : ℕ → S) (T : S) (h : w (m + 1) * T = w (m + 1) ^ 2 + l * (w (m + 2) * w m)) (z : ℕ) :
    w m * (facR l w m z * facR l w (m + 1) z) = w (m + 1) * adjacentRowPairQuotient l m w T z := by
  unfold facR adjacentRowPairQuotient
  linear_combination ((l : S) ^ z * (l : S) ^ (m + 1) * w (z + 1) * w z * w m) * h
theorem mul_facR_mul_facR_eq_adjacentColumnPairQuotient (l m : ℕ) (w : ℕ → S) (T : S) (h : w (m + 1) * T = w (m + 1) ^ 2 + l * (w (m + 2) * w m)) (z : ℕ) :
    w m * (facR l w z m * facR l w z (m + 1)) = w (m + 1) * adjacentColumnPairQuotient l m w T z := by
  unfold facR adjacentColumnPairQuotient
  linear_combination ((l : S) ^ z * (l : S) ^ (m + 1) * w (z + 1) * w z * w m) * h
theorem facR_succ_mul_facR_swap_eq_pairC (l m : ℕ) (w : ℕ → S) (T : S) (h : w (m + 1) * T = w (m + 1) ^ 2 + l * (w (m + 2) * w m)) :
    facR l w m (m + 1) * facR l w (m + 1) m = -((l : S) ^ (2 * m + 1) * w (m + 1) ^ 2) * pairC l m w T := by
  unfold facR pairC
  push_cast
  linear_combination ((l : S) ^ (2 * m + 1) * (w (m + 1) * T + w (m + 1) ^ 2 + l * (w (m + 2) * w m))) * h

theorem split3 (m : ℕ) (hm : m + 1 < 2 * Rank.r) (f : Ixh → S) :
    ∏ b, f b = f ⟨m, by omega⟩ * f ⟨m + 1, hm⟩ * ∏ b ∈ stepsOffAdjacentPair m, f b := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨m, by omega⟩ : Ixh)),
    ← Finset.mul_prod_erase (Finset.univ.erase (⟨m, by omega⟩ : Ixh)) _
      (show (⟨m + 1, hm⟩ : Ixh) ∈ Finset.univ.erase ⟨m, by omega⟩ by simp [Fin.ext_iff])]
  have : (Finset.univ.erase (⟨m, by omega⟩ : Ixh)).erase ⟨m + 1, hm⟩ = stepsOffAdjacentPair m := by
    ext b; simp [stepsOffAdjacentPair, Fin.ext_iff]; tauto
  rw [this, mul_assoc]
theorem ne_and_ne_succ_of_mem_stepsOffAdjacentPair {m : ℕ} {b : Ixh} (h : b ∈ stepsOffAdjacentPair m) : b.val ≠ m ∧ b.val ≠ m + 1 := by
  simpa [stepsOffAdjacentPair] using h
theorem eq_neg_mul_adjacentPairQuotientProduct (l m : ℕ) (hm : m + 1 < 2 * Rank.r) (w : ℕ → S) (T : S)
    (h : w (m + 1) * T = w (m + 1) ^ 2 + l * (w (m + 2) * w m)) :
    placeP l w * (w m ^ (stepsOffAdjacentPair m).card * w m ^ (stepsOffAdjacentPair m).card) =
      -((l : S) ^ (2 * m + 1) * w (m + 1) ^ 2) * (w (m + 1) ^ (stepsOffAdjacentPair m).card * w (m + 1) ^ (stepsOffAdjacentPair m).card) * adjacentPairQuotientProduct l m w T := by
  have e0 : placeP l w = ∏ b : Ixh, ∏ c : Ixh, if b ≠ c then facR l w b.val c.val else 1 := by
    rw [placeP, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  set k := (stepsOffAdjacentPair m).card
  rw [e0, split3 m hm, split3 m hm, split3 m hm]
  have r3 : ∀ b ∈ stepsOffAdjacentPair m, (∏ c : Ixh, if b ≠ c then facR l w b.val c.val else 1) =
      facR l w b.val m * facR l w b.val (m + 1) * ∏ c ∈ stepsOffAdjacentPair m, (if b ≠ c then facR l w b.val c.val else 1) := by
    intro b hb
    have := ne_and_ne_succ_of_mem_stepsOffAdjacentPair hb
    rw [split3 m hm, if_pos (by simp [Fin.ext_iff]; omega), if_pos (by simp [Fin.ext_iff]; omega)]
  rw [Finset.prod_congr rfl r3]
  have c1 : ∀ c ∈ stepsOffAdjacentPair m, (if (⟨m, by omega⟩ : Ixh) ≠ c then facR l w m c.val else 1) = facR l w m c.val := fun c hc =>
    if_pos (by have := ne_and_ne_succ_of_mem_stepsOffAdjacentPair hc; simp [Fin.ext_iff]; omega)
  have c2 : ∀ c ∈ stepsOffAdjacentPair m, (if (⟨m + 1, hm⟩ : Ixh) ≠ c then facR l w (m + 1) c.val else 1) = facR l w (m + 1) c.val :=
    fun c hc => if_pos (by have := ne_and_ne_succ_of_mem_stepsOffAdjacentPair hc; simp [Fin.ext_iff]; omega)
  simp only [Finset.prod_congr rfl c1, Finset.prod_congr rfl c2]
  simp only [ne_eq, not_true_eq_false, if_false, Fin.mk.injEq, show m ≠ m + 1 by omega, show m + 1 ≠ m by omega,
    not_false_eq_true, if_true, one_mul]
  have h1 : w m ^ k * ((∏ c ∈ stepsOffAdjacentPair m, facR l w m c.val) * ∏ c ∈ stepsOffAdjacentPair m, facR l w (m + 1) c.val) =
      w (m + 1) ^ k * ∏ c ∈ stepsOffAdjacentPair m, adjacentRowPairQuotient l m w T c.val := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun c _ => mul_facR_mul_facR_eq_adjacentRowPairQuotient l m w T h c.val
  have h2 : w m ^ k * ∏ b ∈ stepsOffAdjacentPair m, (facR l w b.val m * facR l w b.val (m + 1) *
        ∏ c ∈ stepsOffAdjacentPair m, (if b ≠ c then facR l w b.val c.val else 1)) =
      w (m + 1) ^ k * ∏ b ∈ stepsOffAdjacentPair m, (adjacentColumnPairQuotient l m w T b.val * ∏ c ∈ stepsOffAdjacentPair m, if b ≠ c then facR l w b.val c.val else 1) := by
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    linear_combination (∏ c ∈ stepsOffAdjacentPair m, if b ≠ c then facR l w b.val c.val else 1) * mul_facR_mul_facR_eq_adjacentColumnPairQuotient l m w T h b.val
  have h3 := facR_succ_mul_facR_swap_eq_pairC l m w T h
  unfold adjacentPairQuotientProduct
  set A := ∏ c ∈ stepsOffAdjacentPair m, facR l w m c.val
  set B := ∏ c ∈ stepsOffAdjacentPair m, facR l w (m + 1) c.val
  set P1 := ∏ b ∈ stepsOffAdjacentPair m, (facR l w b.val m * facR l w b.val (m + 1) * ∏ c ∈ stepsOffAdjacentPair m, (if b ≠ c then facR l w b.val c.val else 1))
  set G1 := ∏ c ∈ stepsOffAdjacentPair m, adjacentRowPairQuotient l m w T c.val
  set G2 := ∏ b ∈ stepsOffAdjacentPair m, (adjacentColumnPairQuotient l m w T b.val * ∏ c ∈ stepsOffAdjacentPair m, if b ≠ c then facR l w b.val c.val else 1)
  set cc := -((l : S) ^ (2 * m + 1) * w (m + 1) ^ 2)
  linear_combination ((w m ^ k * (A * B)) * (w m ^ k * P1)) * h3 + (cc * pairC l m w T * (w m ^ k * P1)) * h1 +
    (cc * pairC l m w T * (w (m + 1) ^ k * G1)) * h2
end gen

section ev
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def unitValueAtPlace₂ {R : Type*} [CommRing R] (u : UOperatorIndex ι → Rˣ) (a : ι) (j : ℕ) : R :=
  if h : j < 2 * Rank.r + 1 then (u (a, ⟨j, h⟩) : R) else 0
theorem unitValueAtPlace_succ {R : Type*} [CommRing R] (u : UOperatorIndex ι → Rˣ) (a : ι) (b : Ixh) : unitValueAtPlace₂ u a (b.val + 1) = (u (a, b.succ) : R) := by
  rw [unitValueAtPlace₂, dif_pos (by omega)]; rfl
theorem unitValueAtPlace_castSucc {R : Type*} [CommRing R] (u : UOperatorIndex ι → Rˣ) (a : ι) (b : Ixh) : unitValueAtPlace₂ u a b.val = (u (a, b.castSucc) : R) := by
  rw [unitValueAtPlace₂, dif_pos (by omega)]; rfl
theorem aeval_clearedRootDifferenceProduct (l : ℕ) {R : Type*} [CommRing R] (u : UOperatorIndex ι → Rˣ) :
    MvPolynomial.aeval (fun g => (u g : R)) (clearedRootDifferenceProduct ι l) = ∏ a, placeP l (unitValueAtPlace₂ u a) := by
  simp only [clearedRootDifferenceProduct, map_prod, map_sub, map_mul, map_pow, map_natCast, MvPolynomial.aeval_X]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun x _ => ?_
  simp only [facR, unitValueAtPlace_succ, unitValueAtPlace_castSucc]
def parahoricPolynomialVar (i : InnerVertexIndex ι) (a : ι) (j : ℕ) : MvPolynomial (Option {g : UOperatorIndex ι // g ≠ stI i}) ℤ :=
  if h : j < 2 * Rank.r + 1 then (if h' : ((a, ⟨j, h⟩) : UOperatorIndex ι) = stI i then 0 else .X (some ⟨(a, ⟨j, h⟩), h'⟩)) else 0
theorem aeval_parahoricPolynomialVar (i : InnerVertexIndex ι) {R : Type 1} [CommRing R] (u : UOperatorIndex ι → Rˣ) (t : R) (a : ι) (j : ℕ)
    (hj : a ≠ i.1 ∨ j ≠ i.2.val + 1) :
    MvPolynomial.aeval (fun g : Option {g : UOperatorIndex ι // g ≠ stI i} => g.elim t fun g => (u g.1 : R)) (parahoricPolynomialVar i a j) = unitValueAtPlace₂ u a j := by
  unfold parahoricPolynomialVar unitValueAtPlace₂
  split_ifs with h h'
  · exfalso
    have e1 := congrArg Prod.fst h'
    have e2 := congrArg (fun x : UOperatorIndex ι => x.2.val) h'
    rcases hj with hj | hj
    · exact hj (by simpa [stI] using e1)
    · exact hj (by simpa [stI] using e2)
  · simp
  · simp
theorem map_placeP {S S' F : Type*} [CommRing S] [CommRing S'] [FunLike F S S'] [RingHomClass F S S'] (φ : F) (l : ℕ)
    (w : ℕ → S) : φ (placeP l w) = placeP l (fun j => φ (w j)) := by
  simp only [placeP, facR, map_prod, map_sub, map_mul, map_pow, map_natCast]
theorem map_adjacentPairQuotientProduct {S S' F : Type*} [CommRing S] [CommRing S'] [FunLike F S S'] [RingHomClass F S S'] (φ : F) (l m : ℕ)
    (w : ℕ → S) (T : S) : φ (adjacentPairQuotientProduct l m w T) = adjacentPairQuotientProduct l m (fun j => φ (w j)) (φ T) := by
  simp only [adjacentPairQuotientProduct, adjacentRowPairQuotient, adjacentColumnPairQuotient, pairC, facR, map_prod, map_sub, map_add, map_mul, map_pow, map_natCast, map_intCast, apply_ite φ, map_one]
end ev

theorem adjacentPairQuotientProduct_congr {S : Type*} [CommRing S] (l m : ℕ) (w w' : ℕ → S) (T : S) (hw : ∀ j, j ≠ m + 1 → w j = w' j) :
    adjacentPairQuotientProduct l m w T = adjacentPairQuotientProduct l m w' T := by
  have e0 := hw m (by omega)
  have e2 := hw (m + 2) (by omega)
  have hA : ∀ c ∈ stepsOffAdjacentPair m, adjacentRowPairQuotient l m w T c.val = adjacentRowPairQuotient l m w' T c.val := fun c hc => by
    have := ne_and_ne_succ_of_mem_stepsOffAdjacentPair hc; unfold adjacentRowPairQuotient; rw [hw c.val (by omega), hw (c.val + 1) (by omega), e0, e2]
  have hB : ∀ c ∈ stepsOffAdjacentPair m, adjacentColumnPairQuotient l m w T c.val = adjacentColumnPairQuotient l m w' T c.val := fun c hc => by
    have := ne_and_ne_succ_of_mem_stepsOffAdjacentPair hc; unfold adjacentColumnPairQuotient; rw [hw c.val (by omega), hw (c.val + 1) (by omega), e0, e2]
  have hF : ∀ b ∈ stepsOffAdjacentPair m, ∀ c ∈ stepsOffAdjacentPair m, (if b ≠ c then facR l w b.val c.val else 1) =
      (if b ≠ c then facR l w' b.val c.val else 1) := fun b hb c hc => by
    have := ne_and_ne_succ_of_mem_stepsOffAdjacentPair hb; have := ne_and_ne_succ_of_mem_stepsOffAdjacentPair hc; unfold facR
    rw [hw c.val (by omega), hw (c.val + 1) (by omega), hw b.val (by omega), hw (b.val + 1) (by omega)]
  have hC : pairC l m w T = pairC l m w' T := by unfold pairC; rw [e0, e2]
  unfold adjacentPairQuotientProduct
  rw [hC, Finset.prod_congr rfl hA]
  congr 1
  exact Finset.prod_congr rfl fun b hb => by rw [hB b hb, Finset.prod_congr rfl (hF b hb)]
end PolynomialFactorAtPlace
variable [Rank]
open PolynomialFactorAtPlace in
theorem algG : ParahoricPolynomialExists := by
  intro ι _ _ l i
  refine ⟨(∏ a ∈ Finset.univ.erase i.1, placeP l (parahoricPolynomialVar i a)) * adjacentPairQuotientProduct l i.2.val (parahoricPolynomialVar i i.1) (MvPolynomial.X none),
    fun R _ u t hl hrel => ?_⟩
  have hm : i.2.val + 1 < 2 * Rank.r := by have := i.2.isLt; omega
  set m := i.2.val with hmdef
  have eQ : MvPolynomial.aeval (fun g : Option {g : UOperatorIndex ι // g ≠ stI i} => g.elim t fun g => (u g.1 : R))
      ((∏ a ∈ Finset.univ.erase i.1, placeP l (parahoricPolynomialVar i a)) * adjacentPairQuotientProduct l m (parahoricPolynomialVar i i.1) (MvPolynomial.X none)) =
      (∏ a ∈ Finset.univ.erase i.1, placeP l (unitValueAtPlace₂ u a)) * adjacentPairQuotientProduct l m (unitValueAtPlace₂ u i.1) t := by
    rw [map_mul, map_prod, map_adjacentPairQuotientProduct]
    simp_rw [map_placeP]
    congr 1
    · refine Finset.prod_congr rfl fun a ha => ?_
      congr 1; funext j; exact aeval_parahoricPolynomialVar i u t a j (Or.inl (Finset.ne_of_mem_erase ha))
    · rw [MvPolynomial.aeval_X]; exact adjacentPairQuotientProduct_congr l m _ _ t fun j hj => aeval_parahoricPolynomialVar i u t i.1 j (Or.inr hj)
  have hx : unitValueAtPlace₂ u i.1 (m + 1) = (u (stI i) : R) := by rw [unitValueAtPlace₂, dif_pos (by omega)]; rfl
  have hP : unitValueAtPlace₂ u i.1 (m + 2) = (u (succOperatorIndex i).1 : R) := by rw [unitValueAtPlace₂, dif_pos (by omega)]; rfl
  have hD : unitValueAtPlace₂ u i.1 m = (u (predOperatorIndex i).1 : R) := by rw [unitValueAtPlace₂, dif_pos (by omega)]; rfl
  have hrel' : unitValueAtPlace₂ u i.1 (m + 1) * t = unitValueAtPlace₂ u i.1 (m + 1) ^ 2 + l * (unitValueAtPlace₂ u i.1 (m + 2) * unitValueAtPlace₂ u i.1 m) := by
    rw [hx, hP, hD]; push_cast at hrel ⊢; linear_combination hrel
  have key := eq_neg_mul_adjacentPairQuotientProduct l m hm (unitValueAtPlace₂ u i.1) t hrel'
  set k := (stepsOffAdjacentPair m).card
  have hDu : IsUnit (unitValueAtPlace₂ u i.1 m) := by rw [hD]; exact Units.isUnit _
  have hxu : IsUnit (unitValueAtPlace₂ u i.1 (m + 1)) := by rw [hx]; exact Units.isUnit _
  obtain ⟨c, hc, hpR⟩ : ∃ c : R, IsUnit c ∧ placeP l (unitValueAtPlace₂ u i.1) = c * adjacentPairQuotientProduct l m (unitValueAtPlace₂ u i.1) t := by
    obtain ⟨U, hU⟩ := (hDu.pow k).mul (hDu.pow k)
    refine ⟨-((l : R) ^ (2 * m + 1) * unitValueAtPlace₂ u i.1 (m + 1) ^ 2) * (unitValueAtPlace₂ u i.1 (m + 1) ^ k * unitValueAtPlace₂ u i.1 (m + 1) ^ k) * ↑U⁻¹,
      ?_, ?_⟩
    · exact ((((hl.pow _).mul (hxu.pow 2)).neg).mul ((hxu.pow k).mul (hxu.pow k))).mul (Units.isUnit _)
    · calc placeP l (unitValueAtPlace₂ u i.1) = placeP l (unitValueAtPlace₂ u i.1) * ((U : R) * ↑U⁻¹) := by rw [Units.mul_inv, mul_one]
        _ = (placeP l (unitValueAtPlace₂ u i.1) * ↑U) * ↑U⁻¹ := by ring
        _ = _ := by rw [hU, key]; ring
  rw [aeval_clearedRootDifferenceProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i.1), eQ, hpR]
  refine ⟨⟨hc.unit, ?_⟩, ?_⟩
  · rw [IsUnit.unit_spec]; ring
  · refine Dvd.dvd.mul_right (Dvd.dvd.mul_left ?_ c) _
    unfold adjacentPairQuotientProduct pairC
    rw [hP, hD]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right dvd_rfl _) _
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
namespace CellDegreeInequality
variable [Rank] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem stI_injective : Function.Injective (stI (ι := ι)) := by
  intro x y h
  have e1 := congrArg Prod.fst h
  have e2 := congrArg (fun g : UOperatorIndex ι => g.2.val) h
  simp only [stI] at e1 e2
  exact Prod.ext e1 (Fin.ext (by omega))
theorem card_cells : (cells ι).card ≤ bdB (Fintype.card ι) := by
  refine (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans ?_)
  simp [Finset.card_univ, Fintype.card_pi, Fintype.card_finset]
theorem cellDegreeVector_le (I : ι → Finset Ixh) (hI : ∀ a, (I a).card = Rank.r) (j : InnerVertexIndex ι) : cellDegreeVector I j ≤ Rank.r := by
  unfold cellDegreeVector; exact (Finset.card_filter_le _ _).trans (hI j.1).le
theorem sum_cells : ∀ d ∈ cells ι, ∑ j, d j ≤ bdR (Fintype.card ι) := by
  intro d hd
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hd
  have hI' : ∀ a, (I a).card = Rank.r := by simpa using hI
  calc ∑ j, cellDegreeVector I j ≤ ∑ _j : InnerVertexIndex ι, Rank.r := Finset.sum_le_sum fun j _ => cellDegreeVector_le I hI' j
    _ = Fintype.card ι * ((2 * Rank.r - 1) * Rank.r) := by simp [Finset.card_univ, Fintype.card_prod]; ring
    _ ≤ bdR (Fintype.card ι) := by
      unfold bdR; exact Nat.mul_le_mul_left _ (by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _) |>.trans (by rw [mul_assoc]))

def sumBelow {α : Type*} [AddCommMonoid α] (f : Ixh → α) (k : ℕ) : α := ∑ b : Ixh with b.val < k, f b
theorem sumBelow_zero {α : Type*} [AddCommMonoid α] (f : Ixh → α) : sumBelow f 0 = 0 := by
  simp [sumBelow]
theorem sumBelow_succ {α : Type*} [AddCommMonoid α] (f : Ixh → α) (k : ℕ) (hk : k < 2 * Rank.r) :
    sumBelow f (k + 1) = sumBelow f k + f ⟨k, hk⟩ := by
  unfold sumBelow
  have : (Finset.univ.filter fun b : Ixh => b.val < k + 1) = insert ⟨k, hk⟩ (Finset.univ.filter fun b : Ixh => b.val < k) := by
    ext b; simp [Fin.ext_iff]; omega
  rw [this, Finset.sum_insert (by simp), add_comm]
theorem sumBelow_top {α : Type*} [AddCommMonoid α] (f : Ixh → α) : sumBelow f (2 * Rank.r) = ∑ b, f b := by
  unfold sumBelow; congr 1; ext b; simp [b.isLt]
theorem card_eq_sumBelow (S : Finset Ixh) (k : ℕ) :
    (S.filter fun b => b.val < k).card = sumBelow (fun b => if b ∈ S then 1 else 0) k := by
  unfold sumBelow
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun b hb => ?_; simp [hb]
  · intro b _ hb; simp [hb]
def extendedDegree (d : InnerVertexIndex ι → ℕ) (a : ι) (k : ℕ) : ℕ :=
  if h : 1 ≤ k ∧ k < 2 * Rank.r then d (a, ⟨k - 1, by omega⟩) else if k = 0 then 0 else Rank.r
theorem ex_mid (d : InnerVertexIndex ι → ℕ) (j : InnerVertexIndex ι) : extendedDegree d j.1 (j.2.val + 1) = d j := by
  unfold extendedDegree; rw [dif_pos (by omega)]; rfl
theorem extendedDegree_cellDegreeVector (I : ι → Finset Ixh) (hI : ∀ a, (I a).card = Rank.r) (a : ι) (k : ℕ) (hk : k ≤ 2 * Rank.r) :
    extendedDegree (cellDegreeVector I) a k = ((I a).filter fun b => b.val < k).card := by
  unfold extendedDegree cellDegreeVector
  split_ifs with h1 h2
  · simp only; congr 2; ext b; simp; omega
  · subst h2; simp
  · have : k = 2 * Rank.r := by omega
    subst this; rw [Finset.filter_true_of_mem fun b _ => b.isLt, hI a]
theorem steps_of_mem {d : InnerVertexIndex ι → ℕ} (hd : d ∈ cells ι) (a : ι) (k : ℕ) (hk : k < 2 * Rank.r) :
    extendedDegree d a (k + 1) = extendedDegree d a k ∨ extendedDegree d a (k + 1) = extendedDegree d a k + 1 := by
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hd
  have hI' : ∀ a, (I a).card = Rank.r := by simpa using hI
  rw [extendedDegree_cellDegreeVector I hI' a _ (by omega), extendedDegree_cellDegreeVector I hI' a _ (by omega), card_eq_sumBelow, card_eq_sumBelow, sumBelow_succ _ _ hk]
  split_ifs <;> simp
theorem mem_of_steps (d : InnerVertexIndex ι → ℕ) (h : ∀ a, ∀ k < 2 * Rank.r, extendedDegree d a (k + 1) = extendedDegree d a k ∨ extendedDegree d a (k + 1) = extendedDegree d a k + 1) :
    d ∈ cells ι := by
  let I : ι → Finset Ixh := fun a => Finset.univ.filter fun b => extendedDegree d a (b.val + 1) = extendedDegree d a b.val + 1
  have key : ∀ a, ∀ k ≤ 2 * Rank.r, ((I a).filter fun b => b.val < k).card = extendedDegree d a k := by
    intro a k
    induction k with
    | zero => intro _; simp [extendedDegree]
    | succ k ih =>
      intro hk
      rw [card_eq_sumBelow, sumBelow_succ _ _ (by omega), ← card_eq_sumBelow, ih (by omega)]
      rcases h a k (by omega) with e | e
      · rw [e, if_neg]; · simp
        simp [I, e]
      · rw [e, if_pos]; simp [I, e]
  have hI : ∀ a, (I a).card = Rank.r := fun a => by
    have := key a (2 * Rank.r) le_rfl
    rw [show extendedDegree d a (2 * Rank.r) = Rank.r by simp [extendedDegree]; intro h; have := Rank.pos; omega] at this
    rw [← this]; congr 1; ext b; simp [b.isLt]
  refine Finset.mem_image.2 ⟨I, by simpa using hI, funext fun j => ?_⟩
  rw [← ex_mid d j, ← key j.1 _ (by omega)]; rfl

theorem dMin_mem : dMin ι ∈ cells ι := by
  refine mem_of_steps _ fun a k hk => ?_
  have := Rank.pos
  unfold extendedDegree dMin; split_ifs <;> simp_all <;> omega
theorem dMax_mem : dMax ι ∈ cells ι := by
  refine mem_of_steps _ fun a k hk => ?_
  have := Rank.pos
  unfold extendedDegree dMax; split_ifs <;> simp_all <;> omega
theorem ex_all {d : InnerVertexIndex ι → ℕ} {F : ι → ℕ → ℝ} (P : ℕ → ℝ → Prop) (H : ∀ j : InnerVertexIndex ι, P (d j) (F j.1 (j.2.val + 1)))
    (a : ι) (k : ℕ) (h1 : 1 ≤ k) (h2 : k < 2 * Rank.r) : P (extendedDegree d a k) (F a k) := by
  have := H (a, ⟨k - 1, by omega⟩)
  rw [← ex_mid d] at this
  simp only at this
  rwa [Nat.sub_add_cancel h1] at this
section tow
variable {E : Type} [Field E] [NumberField E] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ} (T : Tow v l)
theorem dg_eq_sumBelow (p : T.P) (a : ι) (k : ℕ) : T.dg p a k = sumBelow (T.sd p a) k := rfl
theorem degree_index_zero (p : T.P) (a : ι) : T.dg p a 0 = 0 := by rw [dg_eq_sumBelow, sumBelow_zero]
theorem dg_two_mul_rank (p : T.P) (a : ι) : T.dg p a (2 * Rank.r) = Rank.r := by rw [dg_eq_sumBelow, sumBelow_top, T.sd_sum]
theorem dg_succ_eq_add_sd (p : T.P) (a : ι) (k : ℕ) (hk : k < 2 * Rank.r) : T.dg p a (k + 1) = T.dg p a k + T.sd p a ⟨k, hk⟩ := by
  rw [dg_eq_sumBelow, dg_eq_sumBelow, sumBelow_succ _ _ hk]
theorem dg_le_dg_add_and_le_add (p : T.P) (a : ι) (k n : ℕ) (h : k + n ≤ 2 * Rank.r) :
    T.dg p a k ≤ T.dg p a (k + n) ∧ T.dg p a (k + n) ≤ T.dg p a k + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (by omega)
    rw [← add_assoc, dg_succ_eq_add_sd T p a _ (by omega)]
    have := T.sd_ge p a ⟨k + n, by omega⟩
    have := T.sd_le p a ⟨k + n, by omega⟩
    push_cast; constructor <;> linarith
theorem mem_cells_of_round_dg (p : T.P) (d : InnerVertexIndex ι → ℕ)
    (H : ∀ j : InnerVertexIndex ι, (d j : ℝ) - 1 / 2 < T.dg p j.1 (j.2.val + 1) ∧ T.dg p j.1 (j.2.val + 1) ≤ d j + 1 / 2) :
    d ∈ cells ι := by
  have hb : ∀ a, ∀ k ≤ 2 * Rank.r, (extendedDegree d a k : ℝ) - 1 / 2 < T.dg p a k ∧ T.dg p a k ≤ extendedDegree d a k + 1 / 2 := by
    intro a k hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp [extendedDegree, degree_index_zero]
    by_cases h2 : k = 2 * Rank.r
    · subst h2; rw [dg_two_mul_rank, show extendedDegree d a (2 * Rank.r) = Rank.r by simp [extendedDegree]; omega]; constructor <;> linarith
    exact ex_all (fun x y => (x : ℝ) - 1 / 2 < y ∧ y ≤ x + 1 / 2) H a k h0 (by omega)
  refine mem_of_steps _ fun a k hk => ?_
  have h1 := hb a k hk.le
  have h2 := hb a (k + 1) hk
  have h3 := dg_le_dg_add_and_le_add T p a k 1 hk
  push_cast at h3
  have u1 : (extendedDegree d a (k + 1) : ℝ) < extendedDegree d a k + 2 := by linarith
  have u2 : (extendedDegree d a k : ℝ) < extendedDegree d a (k + 1) + 1 := by linarith
  have v1 : extendedDegree d a (k + 1) < extendedDegree d a k + 2 := by exact_mod_cast u1
  have v2 : extendedDegree d a k < extendedDegree d a (k + 1) + 1 := by exact_mod_cast u2
  omega
theorem dMin_le_dg (p : T.P) (j : InnerVertexIndex ι) : (dMin ι j : ℝ) ≤ T.dg p j.1 (j.2.val + 1) := by
  have h := (dg_le_dg_add_and_le_add T p j.1 (j.2.val + 1) (2 * Rank.r - (j.2.val + 1)) (by omega)).2
  rw [show j.2.val + 1 + (2 * Rank.r - (j.2.val + 1)) = 2 * Rank.r by omega, dg_two_mul_rank] at h
  have h0 := (dg_le_dg_add_and_le_add T p j.1 0 (j.2.val + 1) (by omega)).1
  rw [degree_index_zero, zero_add] at h0
  unfold dMin
  rcases le_total Rank.r (j.2.val + 1) with hr | hr
  · rw [Nat.cast_sub hr]; rw [Nat.cast_sub (by omega : j.2.val + 1 ≤ 2 * Rank.r)] at h; push_cast at h ⊢; linarith
  · rw [Nat.sub_eq_zero_of_le hr]; simpa using h0
end tow

theorem ex_at (d : InnerVertexIndex ι → ℕ) (a : ι) (k : ℕ) (h1 : 1 ≤ k) (h2 : k < 2 * Rank.r) : extendedDegree d a k = d (a, ⟨k - 1, by omega⟩) := by
  unfold extendedDegree; rw [dif_pos ⟨h1, h2⟩]
theorem ex_bump_at (d : InnerVertexIndex ι → ℕ) (i : InnerVertexIndex ι) : extendedDegree (bump d i) i.1 (i.2.val + 1) = extendedDegree d i.1 (i.2.val + 1) + 1 := by
  rw [ex_mid, ex_mid, bump, if_pos rfl]
theorem ex_bump_ne (d : InnerVertexIndex ι → ℕ) (i : InnerVertexIndex ι) (k : ℕ) (hk : k ≠ i.2.val + 1) : extendedDegree (bump d i) i.1 k = extendedDegree d i.1 k := by
  unfold extendedDegree bump
  split_ifs with h1 h2 <;> try rfl
  exfalso; have := congrArg (fun x : InnerVertexIndex ι => x.2.val) h2; simp at this; omega
theorem extendedDegree_succ_eq_of_swb {d : InnerVertexIndex ι → ℕ} {i : InnerVertexIndex ι} (h : Swb d i) : extendedDegree d i.1 (i.2.val + 2) = extendedDegree d i.1 (i.2.val + 1) + 1 ∧
    extendedDegree d i.1 (i.2.val + 1) = extendedDegree d i.1 i.2.val := by
  have hm : i.2.val + 2 ≤ 2 * Rank.r := by have := i.2.isLt; omega
  have s1 := steps_of_mem h.2 i.1 (i.2.val + 1) (by omega)
  have s2 := steps_of_mem h.2 i.1 i.2.val (by omega)
  have t1 := steps_of_mem h.1 i.1 (i.2.val + 1) (by omega)
  have t2 := steps_of_mem h.1 i.1 i.2.val (by omega)
  rw [ex_bump_at, ex_bump_ne d i _ (by omega)] at s1 s2
  simp only [show i.2.val + 1 + 1 = i.2.val + 2 by omega] at s1 t1
  omega
section tow
variable {E : Type} [Field E] [NumberField E] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ} (T : Tow v l)
theorem dg_bounds_of_swb (p : T.P) (d : InnerVertexIndex ι → ℕ) (i : InnerVertexIndex ι) (hs : Swb d i) :
    ((∀ j, j ≠ i → T.dg p j.1 (j.2.val + 1) ≤ d j) → T.dg p i.1 (i.2.val + 1) ≤ d i + 1) ∧
    ∀ c : ℝ, 0 < c → (∀ j, j ≠ i → (d j : ℝ) - c < T.dg p j.1 (j.2.val + 1)) → (d i : ℝ) - c < T.dg p i.1 (i.2.val + 1) := by
  have hm : i.2.val + 2 ≤ 2 * Rank.r := by have := i.2.isLt; omega
  obtain ⟨g1, g2⟩ := extendedDegree_succ_eq_of_swb hs
  rw [ex_mid] at g1 g2
  constructor
  · intro H
    have h3 := (dg_le_dg_add_and_le_add T p i.1 i.2.val 1 (by omega)).2
    push_cast at h3
    have h4 : T.dg p i.1 i.2.val ≤ extendedDegree d i.1 i.2.val := by
      rcases Nat.eq_zero_or_pos i.2.val with h0 | h0
      · rw [h0, degree_index_zero]; exact Nat.cast_nonneg _
      have := H (i.1, ⟨i.2.val - 1, by omega⟩) (by intro e; have := congrArg (fun x : InnerVertexIndex ι => x.2.val) e; simp at this; omega)
      simp only at this
      rw [Nat.sub_add_cancel h0] at this
      rw [ex_at d _ _ h0 (by omega)]; exact this
    rw [← g2] at h4
    linarith
  · intro c hc H
    have h3 := (dg_le_dg_add_and_le_add T p i.1 (i.2.val + 1) 1 (by omega)).2
    push_cast at h3
    have h4 : (extendedDegree d i.1 (i.2.val + 2) : ℝ) - c < T.dg p i.1 (i.2.val + 2) := by
      by_cases h5 : i.2.val + 2 = 2 * Rank.r
      · rw [h5, dg_two_mul_rank, show extendedDegree d i.1 (2 * Rank.r) = Rank.r by simp [extendedDegree]; omega]; linarith
      have := H (i.1, ⟨i.2.val + 1, by omega⟩) (by intro e; have := congrArg (fun x : InnerVertexIndex ι => x.2.val) e; simp at this)
      simp only at this
      rw [ex_at d _ _ (by omega) (by omega)]; exact this
    rw [g1] at h4
    push_cast at h4
    rw [show i.2.val + 1 + 1 = i.2.val + 2 by omega] at h3
    linarith
end tow
end CellDegreeInequality
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (IntegralModel₂ ModelCorrespondence)
variable [Rank]
namespace DoubleCosetHeckeAction₂

theorem sameInv_self {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E} (W₁ W₂ : Subs w) (δ : LocalGL₃ w) :
    SameInv W₁ W₂ δ δ := ⟨rfl, rfl, rfl⟩

theorem doubleCosetOperator_apply_one_eq_finsum {G : Type} [Group G] {B : Type} [AddCommGroup B] (H : Subgroup G) (g : G) (f : G → B) :
    doubleCosetOperator₄ H H g f 1 = ∑ᶠ c ∈ MulAction.orbit H (g : G ⧸ H), f c.out := by
  simp only [doubleCosetOperator₄, one_mul]

variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}
  {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K]
  {T : Tow v l} {σ : ι → Set ℕ} {A : IntegralModel₂ O K}

theorem orb_fin (h : LevelDoubleCosetDecomposition) (a : ι) (S S' : Set ℕ) (g : LocalGL₃ (v a)) :
    (MulAction.orbit (T.lev a S) (g : LocalGL₃ (v a) ⧸ T.lev a S')).Finite :=
  (h E (v a) l T.hl (T.one a) S).2.1 S' g

variable (L : IntegralPointsOfModel T σ A)

theorem red_eq (h : LevelDoubleCosetDecomposition) (a : ι) (g : LocalGL₃ (v a)) (F : (A.Pt →₀ ℤ) →ₗ[ℤ] (A.Pt →₀ ℤ))
    (hF : ∀ p, F (Finsupp.single (L.pt p) 1) = doubleCosetOperator₄ (T.lev a (σ a)) (T.lev a (σ a)) g
      (fun x => Finsupp.single (L.pt (T.mv p a x)) (1 : ℤ)) 1) (p : T.P) :
    (F (Finsupp.single (L.pt p) 1)).mapDomain IntegralModel₂.Pt.red = doubleCosetOperator₄ (T.lev a (σ a)) (T.lev a (σ a)) g
      (fun x => Finsupp.single (L.pt (T.mv p a x)).red (1 : ℤ)) 1 := by
  rw [hF, doubleCosetOperator_apply_one_eq_finsum, doubleCosetOperator_apply_one_eq_finsum]
  have := AddMonoidHom.map_finsum_mem (fun c : LocalGL₃ (v a) ⧸ T.lev a (σ a) =>
    Finsupp.single (L.pt (T.mv p a c.out)) (1 : ℤ)) (Finsupp.mapDomain.addMonoidHom IntegralModel₂.Pt.red)
    (orb_fin h a (σ a) (σ a) g)
  simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single] at this
  exact this

theorem red_agree (h : LevelDoubleCosetDecomposition) (a : ι) (hd : L.ReductionInvariance a) (g : LocalGL₃ (v a)) (F : (A.Pt →₀ ℤ) →ₗ[ℤ] (A.Pt →₀ ℤ))
    (hF : ∀ p, F (Finsupp.single (L.pt p) 1) = doubleCosetOperator₄ (T.lev a (σ a)) (T.lev a (σ a)) g
      (fun x => Finsupp.single (L.pt (T.mv p a x)) (1 : ℤ)) 1)
    (Y : Set A.M) (hY : ∀ p, (L.pt p).red.pt ∈ Y → T.Blk p a) (p p' : T.P)
    (hp : (L.pt p).red.pt ∈ Y) (he : (L.pt p).red = (L.pt p').red) :
    (F (Finsupp.single (L.pt p) 1)).mapDomain IntegralModel₂.Pt.red = (F (Finsupp.single (L.pt p') 1)).mapDomain IntegralModel₂.Pt.red := by
  obtain ⟨k, hk, hs⟩ := hd.s₂ p p' (hY p hp) he
  have e0 : L.pt (T.mv p a k) = L.pt p := L.inv p a k hk
  have hb : T.Blk (T.mv p a k) a := hY _ (by rw [e0]; exact hp)
  rw [← e0, red_eq L h a g F hF, red_eq L h a g F hF, doubleCosetOperator_apply_one_eq_finsum, doubleCosetOperator_apply_one_eq_finsum]
  exact finsum_mem_congr rfl fun c _ => by
    rw [hd.s₁ (T.mv p a k) p' c.out c.out hs hb (fun b _ => sameInv_self _ _ _)]

def IsRed (F : (A.Pt →₀ ℤ) →ₗ[ℤ] (A.Pt →₀ ℤ)) (Y : Set A.M) (ρ : A.SpecialFibrePoints₂ → A.SpecialFibrePoints₂ →₀ ℤ) : Prop :=
  ∀ y : A.Pt, y.red.pt ∈ Y → (∀ x', x'.pt ∈ Y → ρ y.red x' = (F (Finsupp.single y 1)).mapDomain IntegralModel₂.Pt.red x') ∧
    ∀ x', x'.pt ∉ Y → ρ y.red x' = 0

theorem ex_rho (h : LevelDoubleCosetDecomposition) (a : ι) (hd : L.ReductionInvariance a) (g : LocalGL₃ (v a)) (F : (A.Pt →₀ ℤ) →ₗ[ℤ] (A.Pt →₀ ℤ))
    (hF : ∀ p, F (Finsupp.single (L.pt p) 1) = doubleCosetOperator₄ (T.lev a (σ a)) (T.lev a (σ a)) g
      (fun x => Finsupp.single (L.pt (T.mv p a x)) (1 : ℤ)) 1)
    (Y : Set A.M) (hY : ∀ p, (L.pt p).red.pt ∈ Y → T.Blk p a) : ∃ ρ, IsRed F Y ρ := by
  choose lf hlf using L.lift
  refine ⟨fun x => ((F (Finsupp.single (lf x) 1)).mapDomain IntegralModel₂.Pt.red).filter (fun x' => x'.pt ∈ Y),
    fun y hy => ?_⟩
  have key : (F (Finsupp.single (lf y.red) 1)).mapDomain IntegralModel₂.Pt.red =
      (F (Finsupp.single y 1)).mapDomain IntegralModel₂.Pt.red := by
    obtain ⟨p, hp⟩ := L.surj (lf y.red)
    obtain ⟨p', rfl⟩ := L.surj y
    rw [← hp]
    exact red_agree L h a hd g F hF Y hY p p' (by rw [hp, hlf]; exact hy) (by rw [hp, hlf])
  refine ⟨fun x' hx' => ?_, fun x' hx' => ?_⟩
  · show (Finsupp.filter _ _) x' = _
    rw [Finsupp.filter_apply, if_pos hx', key]
  · show (Finsupp.filter _ _) x' = _
    rw [Finsupp.filter_apply, if_neg hx']

theorem rho_eq (h : LevelDoubleCosetDecomposition) (a : ι) (g : LocalGL₃ (v a)) (F : (A.Pt →₀ ℤ) →ₗ[ℤ] (A.Pt →₀ ℤ))
    (hF : ∀ p, F (Finsupp.single (L.pt p) 1) = doubleCosetOperator₄ (T.lev a (σ a)) (T.lev a (σ a)) g
      (fun x => Finsupp.single (L.pt (T.mv p a x)) (1 : ℤ)) 1)
    (Y : Set A.M) (ρ : A.SpecialFibrePoints₂ → A.SpecialFibrePoints₂ →₀ ℤ) (hρ : IsRed F Y ρ) (p : T.P) (hp : (L.pt p).red.pt ∈ Y) :
    ρ (L.pt p).red = doubleCosetOperator₄ (T.lev a (σ a)) (T.lev a (σ a)) g
      (fun x => if (L.pt (T.mv p a x)).red.pt ∈ Y then Finsupp.single (L.pt (T.mv p a x)).red (1 : ℤ) else 0) 1 := by
  have e1 : doubleCosetOperator₄ (T.lev a (σ a)) (T.lev a (σ a)) g
      (fun x => if (L.pt (T.mv p a x)).red.pt ∈ Y then Finsupp.single (L.pt (T.mv p a x)).red (1 : ℤ) else 0) 1 =
      ((F (Finsupp.single (L.pt p) 1)).mapDomain IntegralModel₂.Pt.red).filter (fun x' => x'.pt ∈ Y) := by
    rw [red_eq L h a g F hF, doubleCosetOperator_apply_one_eq_finsum, doubleCosetOperator_apply_one_eq_finsum]
    have := AddMonoidHom.map_finsum_mem (fun c : LocalGL₃ (v a) ⧸ T.lev a (σ a) =>
      Finsupp.single (L.pt (T.mv p a c.out)).red (1 : ℤ)) (Finsupp.filterAddHom (fun x' : A.SpecialFibrePoints₂ => x'.pt ∈ Y))
      (orb_fin h a (σ a) (σ a) g)
    refine (this.trans (finsum_mem_congr rfl fun c _ => ?_)).symm
    show Finsupp.filter _ _ = _
    by_cases hc : (L.pt (T.mv p a c.out)).red.pt ∈ Y
    · rw [if_pos hc]; exact Finsupp.filter_single_of_pos (p := fun x' : A.SpecialFibrePoints₂ => x'.pt ∈ Y) hc
    · rw [if_neg hc]; exact Finsupp.filter_single_of_neg (p := fun x' : A.SpecialFibrePoints₂ => x'.pt ∈ Y) hc
  rw [e1]
  ext x'
  by_cases hx : x'.pt ∈ Y
  · rw [Finsupp.filter_apply, if_pos hx, (hρ _ hp).1 x' hx]
  · rw [Finsupp.filter_apply, if_neg hx, (hρ _ hp).2 x' hx]

end DoubleCosetHeckeAction₂

theorem reducedCountsExist_of_cosU (h : LevelDoubleCosetDecomposition) : ReducedCountsExist := by
  intro E _ _ ι _ _ v l O K _ _ _ _ T σ A L a γ g Y hd hc hY
  exact ⟨DoubleCosetHeckeAction₂.ex_rho L h a hd g γ.hk hc.hk Y hY, DoubleCosetHeckeAction₂.ex_rho L h a hd g⁻¹ γ.kh hc.kh Y hY,
    fun ρ hρ p hp => DoubleCosetHeckeAction₂.rho_eq L h a g γ.hk hc.hk Y ρ hρ p hp,
    fun ρ hρ p hp => DoubleCosetHeckeAction₂.rho_eq L h a g⁻¹ γ.kh hc.kh Y ρ hρ p hp⟩

end UnitaryVanishing
end
end
