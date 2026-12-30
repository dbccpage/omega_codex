import Gln.Results.AllFields.WeightFiltration.GeometricStatements
import Gln.Results.Clauses.EtaleCohomology.Mixed.DevissageStatement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory NumberField IsDedekindDomain Filter

namespace MainClauses.ArithmeticGeometry.Mixed

def St_Smooth : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (P : ∀ {X : Scheme.{0}}, (X ⟶ Spec (.of k)) → X.Opens → Prop),
  (∀ {X} (f : X ⟶ Spec (.of k)), IsSeparatedOfFiniteType f → P f ⊥) →
  (∀ {X Z} (f : X ⟶ Spec (.of k)) (i : Z ⟶ X) (V' V W), IsSeparatedOfFiniteType f → IsTriple i V' V W → P f V' → P (i ≫ f) W → P f V) →
  (∀ {X O} (f : X ⟶ Spec (.of k)) (Y : Variety k) (j : O ⟶ Y.Y) [IsOpenImmersion j] (π : O ⟶ X) (W), IsSeparatedOfFiniteType f → SmoothOfRelativeDimension Y.d f →
    j ≫ Y.g = π ≫ f → IsModif f Y.d π W → P f ⊤) →
  ∀ {X} (f : X ⟶ Spec (.of k)), IsSeparatedOfFiniteType f → Smooth f → P f ⊤

structure St_Space (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  bot {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (i) : Subsingleton (relative f ⊥ ℓ i).V
  top {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (i) : (relative f ⊤ ℓ i).Iso (cohomology f ℓ i)
  iso {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k)) (j : Y ⟶ X) [IsIso j] (i) : (cohomology (j ≫ f) ℓ i).Iso (cohomology f ℓ i)
  rep {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (U i) : (relative f U ℓ i).act 1 = 1 ∧ ∀ g h, (relative f U ℓ i).act (g * h) = (relative f U ℓ i).act g * (relative f U ℓ i).act h
  mixed {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (U i) : IsSeparatedOfFiniteType f → ∃ W, IsWeightFiltration (relative f U ℓ i) W
  vanish (Y : Variety k) {O} (j : O ⟶ Y.Y) [IsOpenImmersion j] (i) : 2 * Y.d < i → Subsingleton (cohomology (j ≫ Y.g) ℓ i).V
  les {X Z : Scheme.{0}} (f : X ⟶ Spec (.of k)) (i : Z ⟶ X) (V' V W) : IsSeparatedOfFiniteType f → IsTriple i V' V W →
    ∃ (a : ∀ m, (relative f V' ℓ m).V →ₗ[ℚ_[ℓ]] (relative f V ℓ m).V) (b : ∀ m, (relative f V ℓ m).V →ₗ[ℚ_[ℓ]] (relative (i ≫ f) W ℓ m).V)
      (δ : ∀ m, (relative (i ≫ f) W ℓ m).V →ₗ[ℚ_[ℓ]] (relative f V' ℓ (m + 1)).V), Function.Injective (a 0) ∧ ∀ m, OperatorSpace.IsMap _ _ (a m) ∧ OperatorSpace.IsMap _ _ (b m) ∧
        OperatorSpace.IsMap _ _ (δ m) ∧ Exact (a m) (b m) ∧ Exact (b m) (δ m) ∧ Exact (δ m) (a (m + 1))
  exc {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k)) (π : Y ⟶ X) (V i) : IsSeparatedOfFiniteType f → IsRelProj f π → IsIso (π ∣_ V) →
    (relative f V ℓ i).Iso (relative (π ≫ f) (π ⁻¹ᵁ V) ℓ i)
  inj {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k)) (d) (π : Y ⟶ X) (W i) : IsSeparatedOfFiniteType f → SmoothOfRelativeDimension d f → IsModif f d π W →
    (relative f ⊤ ℓ i).IsSubquotient (cohomology (π ≫ f) ℓ i)
  dual (Y : Variety k) (U : Scheme.{0}) (j : U ⟶ Y.Y) [IsOpenImmersion j] (i i' : ℕ) : i + i' = 2 * Y.d →
    ∃ β : (cohomology (j ≫ Y.g) ℓ i).V →ₗ[ℚ_[ℓ]] (relative Y.g j.opensRange ℓ i').V →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Bijective β ∧
      ∀ g x y, cyclotomic k ℓ g ^ Y.d * β (OperatorSpace.act _ g x) (OperatorSpace.act _ g y) = β x y

def St_Spaces : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime], St_Space k ℓ

def ProperExcisionStatement : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k)) (π : Y ⟶ X) (V), IsSeparatedOfFiniteType f → IsProper π →
  IsIso (π ∣_ V) → ∀ i n, Bijective (relPull f ℓ π rfl V (π ⁻¹ᵁ V) i n)

def IsSmoothOver {R : Type} [CommRing R] {Y : Scheme.{0}} (Q : ∀ Z : Scheme.{0}, (Z ⟶ Y) → Prop) (g : Y ⟶ Spec (.of R)) : Prop :=
  IsFamily Q ∧ ∀ Z i, Q Z i → ∃ d, UnitarySimilitudeShimura.SP d (i ≫ g)

def St_Spread : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] {Y : Scheme.{0}} (g : Y ⟶ Spec (.of k)) (Q) (O W : Y.Opens), IsSmoothFamily Q g → IsCovered Q O → IsCovered Q W →
  ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∃ (Y₀ : Scheme.{0}) (g₀ : Y₀ ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers v)) (p : Y ⟶ Y₀) (Q₀ : ∀ Z : Scheme.{0}, (Z ⟶ Y₀) → Prop) (O₀ W₀ : Y₀.Opens),
    IsPullback p g g₀ (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toK v)) ∧ IsSmoothOver Q₀ g₀ ∧ IsCovered Q₀ O₀ ∧ IsCovered Q₀ W₀ ∧ p ⁻¹ᵁ O₀ = O ∧ p ⁻¹ᵁ W₀ = W

def IsLisse (Λ : Type) [CommRing Λ] {R : Type} [CommRing R] [IsLocalRing R] (K : Type) [Field K] [Algebra R K] {X : Scheme.{0}} (f : X ⟶ Sp R) (W : X.Opens) : Prop :=
  (∀ {X' : Scheme.{0}} (e : X' ⟶ X) (f' : X' ⟶ Sp K), IsPullback e f' f (specMapOfRingHom₂ (algebraMap R K)) → ∀ i, Bijective (RelativeEtaleCohomology₂.pull e W (e ⁻¹ᵁ W) (ModuleCat.of Λ Λ) i)) ∧
  ∀ {X' : Scheme.{0}} (e : X' ⟶ X) (f' : X' ⟶ Sp (IsLocalRing.ResidueField R)), IsPullback e f' f (specMapOfRingHom₂ (IsLocalRing.residue R)) →
    ∀ i, Bijective (RelativeEtaleCohomology₂.pull e W (e ⁻¹ᵁ W) (ModuleCat.of Λ Λ) i)

def St_SpecOpen : Prop := ∀ (Λ : Type) [CommRing Λ] {l n : ℕ} [Coef Λ l n] (R K : Type) [CommRing R] [Field K] [Algebra R K] [Trait R K], IsUnit (l : R) →
  ∀ {Y O : Scheme.{0}} (g : Y ⟶ Sp R) (d : ℕ) (j : O ⟶ Y) [IsOpenImmersion j] [QuasiCompact j], UnitarySimilitudeShimura.SP d g → IsLisse Λ K g j.opensRange →
    (∀ i, Finite (RelativeEtaleCohomology₂ j.opensRange (ModuleCat.of Λ Λ) i)) → IsLisse Λ K (j ≫ g) ⊤

def St_Spec : Prop := ∀ (Λ : Type) [CommRing Λ] {l n : ℕ} [Coef Λ l n] (R K : Type) [CommRing R] [Field K] [Algebra R K] [Trait R K], IsUnit (l : R) →
  ∀ {Y O : Scheme.{0}} (g : Y ⟶ Sp R) (Q) (j : O ⟶ Y) [IsOpenImmersion j] [QuasiCompact j] (W : Y.Opens), IsSmoothOver Q g → IsCovered Q j.opensRange → IsCovered Q W →
    IsLisse Λ K (j ≫ g) (j ⁻¹ᵁ W)

def IsUnramifiedAt {k : CharactersWithLocalConditions.Fld} {ℓ : ℕ} [Fact ℓ.Prime] (H : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ]) (v : HeightOneSpectrum (𝓞 k)) : Prop :=
  ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∀ g ∈ 𝔓.inertia Gal(CharactersWithLocalConditions.Qb/k), H.act g = 1

def Unramified : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (U : X.Opens), IsSeparatedOfFiniteType f →
    ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), (ℓ : 𝓞 k) ∉ v.asIdeal →
      IsUnramifiedAt (cohomology f ℓ i) v ∧ IsUnramifiedAt (relative f U ℓ i) v

def CompactSupport : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) (U X X' : Scheme.{0}) (f : X ⟶ Spec (.of k)) (f' : X' ⟶ Spec (.of k)) (j : U ⟶ X) (j' : U ⟶ X') [IsOpenImmersion j] [IsOpenImmersion j'],
    IsProper f → IsProper f' → j ≫ f = j' ≫ f' → (relative f j.opensRange ℓ i).Iso (relative f' j'.opensRange ℓ i)

end MainClauses.ArithmeticGeometry.Mixed
