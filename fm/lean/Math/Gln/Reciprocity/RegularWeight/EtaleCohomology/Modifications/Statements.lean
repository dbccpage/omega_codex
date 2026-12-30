import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.BettiComparison.FinitePushforwardStalks
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ConstantCoefficients
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.ModificationProperties
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.QuasiFiniteGenericSplitting
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.DimensionOne
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.FiniteLevelVanishing
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
abbrev NCh (A : Type) [CommRing A] [Algebra O A] (σ : A) (t : O) : Type :=
  Polynomial A ⧸ Ideal.span {Polynomial.C σ * Polynomial.X - Polynomial.C (algebraMap O A t)}
end
def LocalisationCohomologyColimit : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : Type) [CommRing A] [Algebra O A] (σ : A) (t u : ℕ → O),
  (∀ m, t m ≠ 0) → (∀ m, t m = u m * t (m + 1)) → (∀ a : O, a ≠ 0 → 0 < ν.v a → ∃ m, ν.v (t m) < ν.v a) →
  ∀ (lam : ∀ m, NCh A σ (t m) →+* Localization.Away σ) (hlam : ∀ m, (lam m).comp (algebraMap A _) = algebraMap A _),
  ∀ (J : D Λ (Sp A)), Bdd J → VanOn J (PrimeSpectrum.zeroLocus ((maximalIdeal O).map (algebraMap O A))) → ∀ n : ℤ,
  (∀ z : PullbackHypercohomologyAlong J (specMapOfRingHom₂ (algebraMap A (Localization.Away σ))) n, ∃ m, ∃ y : PullbackHypercohomologyAlong J (specMapOfRingHom₂ (algebraMap A (NCh A σ (t m)))) n,
    y.res (specMapOfRingHom₂ (lam m)) _ (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hlam m]) = z) ∧
  ∀ m (y : PullbackHypercohomologyAlong J (specMapOfRingHom₂ (algebraMap A (NCh A σ (t m)))) n),
    y.res (specMapOfRingHom₂ (lam m)) _ (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hlam m]) = 0 →
    ∃ m', m ≤ m' ∧ ∀ (τ : NCh A σ (t m) →+* NCh A σ (t m')), ∀ hτ : τ.comp (algebraMap A _) = algebraMap A _,
      y.res (specMapOfRingHom₂ τ) _ (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hτ]) = 0
def auxTermNine {X T : SmallScheme₂} {K L : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 K L) (a : T ⟶ X) : DerivedArrowOver (𝟙 T) 0 ((derivedEtalePullback Λ a).obj K) ((derivedEtalePullback Λ a).obj L) :=
  Classical.epsilon fun β => β.comp (DerivedArrowOver.cartesianArrow a L) a 0 = (DerivedArrowOver.cartesianArrow a K).comp α a 0
def IsCohomologyColimitAt {X T : SmallScheme₂} (W : ℕ → D Λ X) (W₀ : D Λ X) (ρ : ∀ m m', m ≤ m' → DerivedArrowOver (𝟙 X) 0 (W m') (W m))
    (β : ∀ m, DerivedArrowOver (𝟙 X) 0 W₀ (W m)) (a : T ⟶ X) : Prop := ∀ n : ℤ,
  (∀ z : PullbackHypercohomologyAlong W₀ a n, ∃ m, ∃ y : PullbackHypercohomologyAlong (W m) a n, (auxTermNine Λ (β m) a).act y n = z) ∧
  ∀ m (y : PullbackHypercohomologyAlong (W m) a n), (auxTermNine Λ (β m) a).act y n = 0 → ∃ m', ∃ h : m ≤ m', (auxTermNine Λ (ρ m m' h) a).act y n = 0
def StalkwiseColimitIsGlobal : Prop := ∀ ⦃X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] (W : ℕ → D Λ X) (W₀ : D Λ X) (ρ : ∀ m m', m ≤ m' → DerivedArrowOver (𝟙 X) 0 (W m') (W m))
  (β : ∀ m, DerivedArrowOver (𝟙 X) 0 W₀ (W m)) (a : ℤ), (∀ m, (W m).IsGE a) → W₀.IsGE a →
  (∀ m m' (h : m ≤ m'), (β m').comp (ρ m m' h) (𝟙 X) 0 = β m) →
  (∀ m m' m'' (h : m ≤ m') (h' : m' ≤ m''), (ρ m' m'' h').comp (ρ m m' h) (𝟙 X) 0 = ρ m m'' (h.trans h')) →
  (∀ x : GPt X, IsCohomologyColimitAt Λ W W₀ ρ β x.x) → IsCohomologyColimitAt Λ W W₀ ρ β (𝟙 X)
section geo
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
def globalConstant {T : SmallScheme₂} (q : T ⟶ Sp O) (t : O) : Γ(T, ⊤) := q.appTop ((Scheme.ΓSpecIso (.of O)).inv t)
def LocallyDvdComparable {T : SmallScheme₂} (q : T ⟶ Sp O) (σ : Γ(T, ⊤)) (t : O) : Prop := ∀ x : T, ∃ V : T.Opens, x ∈ V ∧
  (T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (globalConstant q t) ∣ T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ ∨
    T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ ∣ T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (globalConstant q t))
end geo
def AffineBlowupFlatPart : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (U : IntegralModel₂ O K) [IsAffine U.M] (σ : Γ(U.M, ⊤)) (t t₀ : O),
  t ≠ 0 → t₀ ≠ 0 → σ ∣ globalConstant U.f t₀ → ∃ β : ModelModification Λ U, LocallyDvdComparable β.B.f (β.a.appTop σ) t ∧
  (∀ (T : SmallScheme₂) (q : T ⟶ U.M), Flat (q ≫ U.f) → LocallyDvdComparable (q ≫ U.f) (q.appTop σ) t → ∃! q' : T ⟶ β.B.M, q' ≫ β.a = q) ∧
  Flat β.B.f ∧ letI : Algebra O Γ(U.M, ⊤) := (U.f.appTop.hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom).toAlgebra
  ∃ (O' : β.B.M.Opens) (m : (O' : SmallScheme₂) ⟶ Sp (NCh Γ(U.M, ⊤) σ t)), β.B.spᶜ ⊆ O' ∧ IsClosedImmersion m ∧
    m ≫ specMapOfRingHom₂ (algebraMap Γ(U.M, ⊤) _) = O'.ι ≫ β.a ≫ U.M.isoSpec.hom ∧
    ∀ y : β.B.Pt, y.red.pt ∈ O' ↔ ν.v ((y.map β.a β.ov).ev (W := ⊤) (by simp) σ) ≤ ν.v t
def BlowupModificationExists : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J) (μ : ModelModification Λ A) (j : J) (r : ℚ),
  0 ≤ r → ∃ (μ' : ModelModification Λ A) (o : μ'.Over μ), μ'.Cut Δ j r ∧ ∀ Y : μ.B.M.Opens, Flat (Y.ι ≫ μ.B.f) →
    (∀ x ∈ Y, ∃ (V : μ.B.M.Opens) (a : Δ.I) (h : V ≤ μ.a ⁻¹ᵁ Δ.U a) (t : O), x ∈ V ∧ t ≠ 0 ∧ ν.v t = r ∧
      (μ.B.cst V t ∣ μ.a.appLE (Δ.U a) V h (Δ.δ a j) ∨ μ.a.appLE (Δ.U a) V h (Δ.δ a j) ∣ μ.B.cst V t)) → IsIso (o.r ∣_ Y)
def ModificationOverProperties : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J),
  (∀ (μ' μ : ModelModification Λ A) (o : μ'.Over μ), IsProper o.r ∧ IsIso o.d ∧ (∀ j r, μ.Cut Δ j r → μ'.Cut Δ j r) ∧
    (∀ T S, μ.Rep T S → μ'.Rep (o.r ⁻¹' T) S) ∧ (∀ (μ'' : ModelModification Λ A) (o' : μ''.Over μ'), ∃ o'' : μ''.Over μ, o''.r = o'.r ≫ o.r ∧
      ∀ s s' s'', s'.TruncationPieceLeOver o.r s → s''.TruncationPieceLeOver o'.r s' → ∀ b, o''.pul s s'' b = o'.pul s' s'' b ∘ₗ o.pul s s' b) ∧
    (∀ s b, Function.Bijective (o.pul s (s.pre o.r) b)) ∧
    ∃ γ : WeightedCorrespondence μ.B μ'.B, (∀ y y', γ.Rel y y' ↔ y.map μ.a μ.ov = y'.map μ'.a μ'.ov) ∧
      (∀ y y', y.map μ.a μ.ov = y'.map μ'.a μ'.ov → γ.hk (Finsupp.single y' 1) = Finsupp.single y 1) ∧
      ∀ s s', (γ.Adm s s' ↔ s'.TruncationPieceLeOver o.r s) ∧ (s'.TruncationPieceLeOver o.r s → ∀ b, γ.op Λ s s' b = o.pul s s' b)) ∧
  (∀ (μ : ModelModification Λ A) j r, μ.Cut Δ j r → (∃ T, μ.Rep T {y | (r : ℝ) < Δ.deg j y}) ∧ ∃ T, μ.Rep T {y | Δ.deg j y < r}) ∧
  (∀ (μ : ModelModification Λ A), ∃ o : μ.Over μ, o.r = 𝟙 _ ∧ ∀ s s' b, o.pul s s' b = dgo Λ μ.B s s' b) ∧
  (ModelModification.refl Λ A).Fine Δ ∧ (∀ j y, 0 ≤ Δ.deg j y) ∧ ∀ (μ : ModelModification Λ A) (T T' : Set μ.B.M) (S : Set A.Pt), μ.Rep T S → μ.Rep T' S → T = T'
def FibCl : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A A₀ : IntegralModel₂ O K) (p : Cov A A₀) (μ₀ : ModelModification Λ A₀) (μ : ModelModification Λ A),
  ∃ (μ' : ModelModification Λ A) (_ : μ'.Over μ) (p' : Cov μ'.B μ₀.B), p'.π ≫ μ₀.a = μ'.a ≫ p.π ∧ UniversalPushforwardBaseChange Λ p'.π ∧
    ∀ (Y : A.M.Opens) (Y₀ : A₀.M.Opens), Y ≤ p.π ⁻¹ᵁ Y₀ → IsIso (μ₀.a ∣_ Y₀) → IsIso (μ.a ∣_ Y) → IsIso (μ'.a ∣_ Y)
def ModelModification.ovR {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A : IntegralModel₂ O K} (μ : ModelModification Λ A) :
    μ.Over (ModelModification.refl Λ A) where
  r := μ.a
  w := Category.comp_id _
  pbc := μ.pbc
  d := μ.d
  wd := μ.w
def pcU {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] (U : IntegralModel₂ O K) {k : ℕ} (s : Fin k → Γ(U.M, ⊤)) :
    TruncationPiece U.M := ⟨∅, isClosed_empty, U.M.basicOpen (∏ j, s j), Set.empty_disjoint _, spP U⟩
def AffineModelLimitProperty : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (U : IntegralModel₂ O K) [IsAffine U.M] (k : ℕ) (s : Fin k → Γ(U.M, ⊤))
  (t₀ : O), t₀ ≠ 0 → (∀ j, s j ∣ globalConstant U.f t₀) → ∀ b : ℤ,
  (∀ z : HS Λ U (pcU U s) b, ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (μ' : ModelModification Λ U) (c : ℝ) (T : Set μ'.B.M)
    (hT : μ'.Rep T {y | ∀ j, ν.v (y.ev (W := ⊤) (by simp) (s j)) < c}), 0 < c → c ≤ c₀ →
    μ'.ovR.pul (pcU U s) ((pcU U s).pre μ'.a) b z ∈
      Set.range (dgo Λ μ'.B (TruncationPiece.cut (ClosedPair.cl T hT.1)) ((pcU U s).pre μ'.a) b)) ∧
  ∀ (c₁ : ℝ) (μ₁ : ModelModification Λ U) (T₁ : Set μ₁.B.M) (hT₁ : μ₁.Rep T₁ {y | ∀ j, ν.v (y.ev (W := ⊤) (by simp) (s j)) < c₁}),
    0 < c₁ → ∀ x : HS Λ μ₁.B (TruncationPiece.cut (ClosedPair.cl T₁ hT₁.1)) b,
    dgo Λ μ₁.B (TruncationPiece.cut (ClosedPair.cl T₁ hT₁.1)) ((pcU U s).pre μ₁.a) b x = 0 → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (μ' : ModelModification Λ U) (o : μ'.Over μ₁) (c : ℝ) (T : Set μ'.B.M)
    (hT : μ'.Rep T {y | ∀ j, ν.v (y.ev (W := ⊤) (by simp) (s j)) < c}), 0 < c → c ≤ c₀ →
    o.pul (TruncationPiece.cut (ClosedPair.cl T₁ hT₁.1)) (TruncationPiece.cut (ClosedPair.cl T hT.1)) b x = 0
section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
abbrev NaiveChartFamily (A : Type) [CommRing A] [Algebra O A] {k : ℕ} (s : Fin k → A) (t : O) : Type :=
  MvPolynomial (Fin k) A ⧸ Ideal.span (Set.range fun j => MvPolynomial.C (s j) * MvPolynomial.X j -
    MvPolynomial.C (algebraMap O A t))
end
def NaiveChartFamilyLocalProperty : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : Type) [CommRing A] [Algebra O A] (k : ℕ) (s : Fin k → A)
  (t u : ℕ → O), (∀ m, t m ≠ 0) → (∀ m, t m = u m * t (m + 1)) → (∀ a : O, a ≠ 0 → 0 < ν.v a → ∃ m, ν.v (t m) < ν.v a) →
  ∀ (lam : ∀ m, NaiveChartFamily A s (t m) →+* Localization.Away (∏ j, s j))
    (hlam : ∀ m, (lam m).comp (algebraMap A _) = algebraMap A _),
  ∀ (J : D Λ (Sp A)), Bdd J → VanOn J (PrimeSpectrum.zeroLocus ((maximalIdeal O).map (algebraMap O A))) → ∀ n : ℤ,
  (∀ z : PullbackHypercohomologyAlong J (specMapOfRingHom₂ (algebraMap A (Localization.Away (∏ j, s j)))) n, ∃ m, ∃ y : PullbackHypercohomologyAlong J (specMapOfRingHom₂ (algebraMap A (NaiveChartFamily A s (t m)))) n,
    y.res (specMapOfRingHom₂ (lam m)) _ (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hlam m]) = z) ∧
  ∀ m (y : PullbackHypercohomologyAlong J (specMapOfRingHom₂ (algebraMap A (NaiveChartFamily A s (t m)))) n),
    y.res (specMapOfRingHom₂ (lam m)) _ (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hlam m]) = 0 →
    ∃ m', m ≤ m' ∧ ∀ (τ : NaiveChartFamily A s (t m) →+* NaiveChartFamily A s (t m')), ∀ hτ : τ.comp (algebraMap A _) = algebraMap A _,
      y.res (specMapOfRingHom₂ τ) _ (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hτ]) = 0
def AffineBlowupFlatPartUniversal : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (U : IntegralModel₂ O K) [IsAffine U.M] (σ : Γ(U.M, ⊤)) (t t₀ : O),
  t ≠ 0 → t₀ ≠ 0 → σ ∣ globalConstant U.f t₀ → ∃ β : ModelModification Λ U, LocallyDvdComparable β.B.f (β.a.appTop σ) t ∧
  (∀ (T : SmallScheme₂) (q : T ⟶ U.M), Flat (q ≫ U.f) → LocallyDvdComparable (q ≫ U.f) (q.appTop σ) t → ∃! q' : T ⟶ β.B.M, q' ≫ β.a = q) ∧
  Flat β.B.f
def DegreeFunctionLocallyComparable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] (ν : TraitValuation O) {A : IntegralModel₂ O K} {J : Type}
    (Δ : DegreeFunctions ν A J) {T : SmallScheme₂} (q : T ⟶ A.M) (j : J) (r : ℚ) : Prop :=
  ∀ x : T, ∃ (V : T.Opens) (a : Δ.I) (h : V ≤ q ⁻¹ᵁ Δ.U a) (t : O), x ∈ V ∧ t ≠ 0 ∧ ν.v t = r ∧
    (T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (globalConstant (q ≫ A.f) t) ∣ q.appLE (Δ.U a) V h (Δ.δ a j) ∨
      q.appLE (Δ.U a) V h (Δ.δ a j) ∣ T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (globalConstant (q ≫ A.f) t))
def BlowupModificationExistsUniversal : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J) (μ : ModelModification Λ A) (j : J) (r : ℚ),
  0 ≤ r → ∃ (μ' : ModelModification Λ A) (o : μ'.Over μ), μ'.Cut Δ j r ∧ Flat μ'.B.f ∧
    ∀ (T : SmallScheme₂) (q : T ⟶ μ.B.M), Flat (q ≫ μ.B.f) → DegreeFunctionLocallyComparable ν Δ (q ≫ μ.a) j r → ∃! q' : T ⟶ μ'.B.M, q' ≫ o.r = q
def FibCl2 : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A A₀ : IntegralModel₂ O K) (p : Cov A A₀) (μ₀ : ModelModification Λ A₀) (μ : ModelModification Λ A),
  ∃ (μ' : ModelModification Λ A) (_ : μ'.Over μ) (p' : Cov μ'.B μ₀.B), p'.π ≫ μ₀.a = μ'.a ≫ p.π ∧ (UniversalPushforwardBaseChange Λ p.π → UniversalPushforwardBaseChange Λ p'.π) ∧
    ∀ (Y : A.M.Opens) (Y₀ : A₀.M.Opens), Y ≤ p.π ⁻¹ᵁ Y₀ → IsIso (μ₀.a ∣_ Y₀) → IsIso (μ.a ∣_ Y) → IsIso (μ'.a ∣_ Y)
def ModificationPullbackUnique : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (μ' μ : ModelModification Λ A) (o₁ o₂ : μ'.Over μ) (s : TruncationPiece μ.B.M) (s' : TruncationPiece μ'.B.M),
  s'.TruncationPieceLeOver o₁.r s → s'.TruncationPieceLeOver o₂.r s → ∀ b, o₁.pul s s' b = o₂.pul s s' b
def ModificationOverAgreeOnPoints : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (μ' μ : ModelModification Λ A) (o₁ o₂ : μ'.Over μ) (x : μ'.B.M), o₁.r x = o₂.r x
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
section die
variable {Λ : Type} [CommRing Λ] {B X : SmallScheme₂}
def ArrowVanishesOn {V : SmallScheme₂} (v : V ⟶ B) (π : B ⟶ X) (K : D Λ B) (W : Set X) (T₁ T₂ : Set B) : Prop :=
  ∀ (t₁ t₂ : ClosedPair B) (h : t₁.ClosedPairMapsTo (𝟙 B) t₂), t₁.T = π ⁻¹' W → t₂.T = π ⁻¹' W → t₁.T' = T₁ → t₂.T' = T₂ →
  ∀ ⦃L : D Λ X⦄ (φ : DerivedArrowOver π 0 (LocalisedObject t₂ K) L), φ.IsPush →
    (DerivedArrowOver.cartesianArrow v (LocalisedObject t₁ K)).comp ((lo h (DerivedArrowOver.id K)).comp φ π 0) (v ≫ π) 0 = 0
abbrev ArrowVanishes (π : B ⟶ X) (K : D Λ B) (W : Set X) (T₁ T₂ : Set B) : Prop := ArrowVanishesOn (𝟙 B) π K W T₁ T₂
end die
variable (Λ : Type) [CommRing Λ] (l : ℕ)
structure ArrowVanishingFormalProperties : Prop where
  mono : ∀ {V B X : SmallScheme₂} (v : V ⟶ B) (π : B ⟶ X) (K : D Λ B) (W : Set X) {T₁ T₂ T₁' T₂' : Set B}, Bdd K → IsClosed W →
    IsClosed T₁ → IsClosed T₂ → T₁' ⊆ T₁ → T₁ ⊆ T₂ → T₂ ⊆ T₂' → ArrowVanishesOn v π K W T₁ T₂ → ArrowVanishesOn v π K W T₁' T₂'
  dom : ∀ {V' V B' B X : SmallScheme₂} [IsQuasiCompactSeparated B'] [IsQuasiCompactSeparated B] (v' : V' ⟶ B') (v : V ⟶ B) [IsOpenImmersion v'] [IsOpenImmersion v] (r : B' ⟶ B)
    (π : B ⟶ X) {K' : D Λ B'} {K : D Λ B} (ψ : DerivedArrowOver r 0 K' K) (W : Set X) (T₁ T₂ : Set B), UniversalPushforwardBaseChange Λ r → Bdd K' → ψ.IsPush →
    IsClosed W → IsClosed T₁ → IsClosed T₂ → T₁ ⊆ T₂ → Set.range v' = r ⁻¹' Set.range v →
    ArrowVanishesOn v' (r ≫ π) K' W (r ⁻¹' T₁) (r ⁻¹' T₂) → ArrowVanishesOn v π K W T₁ T₂
  on : ∀ {V U B X : SmallScheme₂} (v : V ⟶ B) (u : U ⟶ X) [IsOpenImmersion u] (π' : V ⟶ U) (π : B ⟶ X) {K' : D Λ V} {K : D Λ B}
    (χ : DerivedArrowOver v 0 K' K) (W : Set X) (T₁ T₂ : Set B), IsPullback v π' π u → Bdd K → χ.IsCartesianOfDegree → IsClosed W → IsClosed T₁ →
    IsClosed T₂ → T₁ ⊆ T₂ → ArrowVanishes π' K' (u ⁻¹' W) (v ⁻¹' T₁) (v ⁻¹' T₂) → ArrowVanishesOn v π K W T₁ T₂
  ext : ∀ {V B X : SmallScheme₂} [IsQuasiCompactSeparated X] (v : V ⟶ B) [IsOpenImmersion v] (π : B ⟶ X) (K : D Λ B) (W Z : Set X) (T₂ : Set B), UniversalPushforwardBaseChange Λ π → Bdd K →
    IsClosed W → IsClosed Z → IsClosed T₂ → π ⁻¹' Z ⊆ T₂ → Set.range v = (π ⁻¹' Z)ᶜ → ArrowVanishesOn v π K W ∅ T₂ →
    ArrowVanishes π K W (π ⁻¹' Z) T₂
  comp : ∀ {B X' X : SmallScheme₂} (p : B ⟶ X') (β : X' ⟶ X) (K : D Λ B) (W : Set X) (T₁ T₂ : Set B), Bdd K →
    ArrowVanishes p K (β ⁻¹' W) T₁ T₂ → ArrowVanishes (p ≫ β) K W T₁ T₂
  glue : ∀ {B X : SmallScheme₂} (π : B ⟶ X) (K : D Λ B) (W : Set X) (m : ℕ) (U : Fin m → X.Opens) (T : ℕ → Set B), Bdd K → IsClosed W →
    (∀ i, IsClosed (T i)) → Monotone T → W ⊆ ⋃ i, (U i : Set X) →
    (∀ i : Fin m, ArrowVanishesOn (π ⁻¹ᵁ U i).ι π K W (T i) (T (i + 1))) → ArrowVanishes π K W (T 0) (T m)
  dev : ∀ {V B X : SmallScheme₂} (v : V ⟶ B) [IsOpenImmersion v] (π : B ⟶ X) (U : X.Opens) {K₁ K₂ K₃ : D Λ B} (W : Set X) (T₀ T₁ T₂ : Set B),
    Tri K₁ K₂ K₃ → Bdd K₁ → Bdd K₃ → Set.range v = π ⁻¹' (U : Set X) → IsClosed W → IsClosed T₀ → IsClosed T₁ → IsClosed T₂ →
    T₀ ⊆ T₁ → T₁ ⊆ T₂ → ArrowVanishesOn v π K₃ W T₁ T₂ → ArrowVanishesOn v π K₁ W T₀ T₁ → ArrowVanishesOn v π K₂ W T₀ T₂
  iso : ∀ {V B X : SmallScheme₂} (v : V ⟶ B) (π : B ⟶ X) {K K' : D Λ B} (a : DerivedArrowOver (𝟙 B) 0 K' K) (W : Set X) (T₁ T₂ : Set B), a.IsCartesianOfDegree →
    Bdd K → ArrowVanishesOn v π K W T₁ T₂ → ArrowVanishesOn v π K' W T₁ T₂
def PieceMapOfArrowVanishing : Prop := ∀ ⦃B X : SmallScheme₂⦄ [IsQuasiCompactSeparated B] [IsQuasiCompactSeparated X] (π : B ⟶ X) (K : D Λ B) (W : Set X) (T : Set B) (hT : IsClosed T), UniversalPushforwardBaseChange Λ π →
  Bdd K → IsClosed W → ArrowVanishes π K W ∅ T → ∀ s : TruncationPiece X, s.t.T ⊆ W → ∀ b : ℤ,
  (TruncationPiece.lo (s.pre π) ((s.pre π).wt ⟨(s.t.pre π).T, (s.t.pre π).T' ∪ T, (s.t.pre π).cT, (s.t.pre π).cT'.union hT⟩)
    (DerivedArrowOver.id K)).actLinearMap b b = 0
abbrev cN {Λ : Type} [CommRing Λ] (N : ModuleCat.{0} Λ) (X : SmallScheme₂) : D Λ X := (singleTerm₂ Λ X).obj ((EtaleCohomologyTheory.cst Λ X).obj N)
def AffineGlobalFunctionCase (N : ModuleCat.{0} Λ) : Prop := ForallTraits l fun O K _ _ _ _ => PreValuationRing O → ¬ IsField O →
  ∀ ⦃X : SmallScheme₂⦄ [IsAffine X] (f : X ⟶ Sp O) [LocallyOfFiniteType f] (Φ : Fib O K f) (n : ℕ) [SmoothOfRelativeDimension n Φ.fG]
  (σ : Γ(X, ⊤)) (t₀ : O), t₀ ≠ 0 → σ ∣ globalConstant f t₀ → ∃ t : O, t ≠ 0 ∧ t ∈ maximalIdeal O ∧
  ∀ ⦃B : SmallScheme₂⦄ [IsQuasiCompactSeparated B] (π : B ⟶ X) (g' : Φ.G ⟶ B), UniversalPushforwardBaseChange Λ π → IsPullback g' (𝟙 _) π Φ.g →
  ∀ (U : B.Opens) (τ : Γ(U, ⊤)), IsCompact (U : Set B) → Set.range g' ⊆ U → τ * fn (U.ι ≫ π) σ = globalConstant (U.ι ≫ π ≫ f) t →
  ∀ ⦃K' : D Λ B⦄ (φ : DerivedArrowOver g' 0 (cN N Φ.G) K'), φ.IsPush → ArrowVanishes π K' (SectionZeroSet σ) ∅ (U : Set B)ᶜ
def CoefficientChangeAlongSurjection : Prop := ∀ (Λ' : Type) [CommRing Λ'] (σ : Λ →+* Λ'), Function.Surjective σ →
  (∀ ⦃B X : SmallScheme₂⦄ (π : B ⟶ X), UniversalPushforwardBaseChange Λ π → UniversalPushforwardBaseChange Λ' π) ∧
  ∀ ⦃G B X : SmallScheme₂⦄ (g : G ⟶ B) (π : B ⟶ X) (W : Set X) (T₁ T₂ : Set B), IsClosed W → IsClosed T₁ → IsClosed T₂ → T₁ ⊆ T₂ →
    (∀ ⦃K' : D Λ' B⦄ (φ : DerivedArrowOver g 0 (done Λ' G) K'), φ.IsPush → ArrowVanishes π K' W T₁ T₂) →
    ∀ ⦃K' : D Λ B⦄ (φ : DerivedArrowOver g 0 (cN ((ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ')) G) K'), φ.IsPush → ArrowVanishes π K' W T₁ T₂
def FlatModificationQuotientFunction : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K),
  (∀ μ : ModelModification Λ A, ∃ (μ' : ModelModification Λ A) (_ : μ'.Over μ), Flat μ'.B.f) ∧
  (∀ U : A.M.Opens, ∃ (A' : IntegralModel₂ O K) (e : A'.M ≅ U), e.hom ≫ U.ι ≫ A.f = A'.f) ∧
  ∀ [Flat A.f] (V : A.M.Opens) (σ : Γ(V, ⊤)) (t t₀ : O), t ≠ 0 → t₀ ≠ 0 → σ ∣ globalConstant (V.ι ≫ A.f) t₀ → LocallyDvdComparable (V.ι ≫ A.f) σ t →
    ∀ (U : A.M.Opens) (h : U ≤ V), (∀ (y : A.Pt) (y' : Sp O ⟶ V), y' ≫ V.ι = y.1 → y.red.pt ∈ U →
      ν.v ((Scheme.ΓSpecIso (.of O)).hom (fn y' σ)) ≤ ν.v t) →
    ∃ τ : Γ(U, ⊤), τ * fn (A.M.homOfLE h) σ = globalConstant (U.ι ≫ A.f) t
def SingleChartCase (N : ModuleCat.{0} Λ) : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (n : ℕ)
  [SmoothOfRelativeDimension n A.fG] (J : Type) (Δ : DegreeFunctions ν A J) (j : J) (r : ℚ) (μ : ModelModification Λ A) (W : Set μ.B.M),
  μ.Rep W {y | (r : ℝ) < Δ.deg j y} → ∀ (V : μ.B.M.Opens) (a : Δ.I) (h : V ≤ μ.a ⁻¹ᵁ Δ.U a) (t : O), IsAffineOpen V → t ≠ 0 →
  ν.v t = r → μ.B.cst V t ∣ μ.a.appLE (Δ.U a) V h (Δ.δ a j) → ∀ e₁ : ℚ, 0 < e₁ → ∃ e₂ : ℚ, 0 < e₂ ∧ e₂ ≤ e₁ ∧
  ∀ (μ' : ModelModification Λ A) (o : μ'.Over μ) (e : ℚ) (T₁ T₂ : Set μ'.B.M), e ≤ e₂ → μ'.Rep T₁ {y | (r : ℝ) + e₁ < Δ.deg j y} →
  μ'.Rep T₂ {y | (r : ℝ) + e < Δ.deg j y} → ∀ ⦃K' : D Λ μ'.B.M⦄ (φ : DerivedArrowOver μ'.B.g 0 (cN N μ'.B.G) K'), φ.IsPush →
  ArrowVanishesOn (o.r ⁻¹ᵁ V).ι o.r K' W T₁ T₂
section field
variable (Λ : Type) [Field Λ]
def HomConstructibleDirectSystem : Prop := ∀ ⦃X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] [IsNoetherian X] (W : ℕ → D Λ X) (W₀ : D Λ X)
  (ρ : ∀ m m', m ≤ m' → DerivedArrowOver (𝟙 X) 0 (W m') (W m)) (β : ∀ m, DerivedArrowOver (𝟙 X) 0 W₀ (W m)) (a : ℤ), (∀ m, (W m).IsGE a) → W₀.IsGE a →
  (∀ m m' (h : m ≤ m'), (β m').comp (ρ m m' h) (𝟙 X) 0 = β m) →
  (∀ m m' m'' (h : m ≤ m') (h' : m' ≤ m''), (ρ m' m'' h').comp (ρ m m' h) (𝟙 X) 0 = ρ m m'' (h.trans h')) →
  (∀ x : GPt X, IsCohomologyColimitAt Λ W W₀ ρ β x.x) → ∀ (E : D Λ X), IsConstructibleComplex E → ∀ (n : ℤ) (m : ℕ) (y : DerivedArrowOver (𝟙 X) n (W m) E),
  (β m).comp y (𝟙 X) n = 0 → ∃ m', ∃ h : m ≤ m', (ρ m m' h).comp y (𝟙 X) n = 0
def ArrowToNearbyCyclesLocalVanishing : Prop := ForallTraits l fun O K _ _ _ _ => PreValuationRing O → ¬ IsField O →
  ∀ ⦃X : SmallScheme₂⦄ [IsAffine X] (f : X ⟶ Sp O) [LocallyOfFiniteType f] (Φ : Fib O K f) (σ : Γ(X, ⊤)) (t₀ : O), t₀ ≠ 0 →
  σ ∣ globalConstant f t₀ → ∀ (x : NearbyCyclesData Φ.g Φ.i (done Λ Φ.G)) ⦃E : D Λ Φ.S⦄ (a : DerivedArrowOver (𝟙 Φ.S) 0 x.B₀ E), IsConstructibleComplex E →
  (DerivedArrowOver.cartesianArrow (Φ.S.basicOpen (fn Φ.i σ)).ι x.B₀).comp a (Φ.S.basicOpen (fn Φ.i σ)).ι 0 = 0 →
  ∃ t : O, t ≠ 0 ∧ t ∈ maximalIdeal O ∧ ∀ ⦃U Us : SmallScheme₂⦄ (u : U ⟶ X) (τ : Γ(U, ⊤)) (gU : Φ.G ⟶ U) (hg : gU ≫ u = Φ.g)
    (iU : Us ⟶ U) (us : Us ⟶ Φ.S) (hs : us ≫ Φ.i = iU ≫ u), τ * fn u σ = globalConstant (u ≫ f) t →
    ∀ (y : NearbyCyclesData gU iU (done Λ Φ.G)) (κ₁ : DerivedArrowOver u 0 y.B₁ x.B₁) (κ : DerivedArrowOver us 0 y.B₀ x.B₀), y.φ.comp κ₁ Φ.g 0 hg = x.φ →
    κ.comp x.χ (iU ≫ u) 0 hs = y.χ.comp κ₁ (iU ≫ u) 0 → κ.comp a us 0 = 0
end field
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
theorem coreZ_restrictScalars (Λ : Type) [CommRing Λ] (l : ℕ) (Λ' : Type) [CommRing Λ'] (σ : Λ →+* Λ') (hσ : Function.Surjective σ)
    (hR : CoefficientChangeAlongSurjection Λ) (h : AffineGlobalFunctionCase Λ' l (ModuleCat.of _ Λ')) :
    AffineGlobalFunctionCase Λ l ((ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ')) := by
  intro O K _ _ _ _ _ hl hL hv hf X _ f _ Φ n _ s t₀ h0 hs
  obtain ⟨t, ht, htm, H⟩ := h O K hl hL hv hf f Φ n s t₀ h0 hs
  refine ⟨t, ht, htm, fun B _ π g' hp sq U τ hU hr hτ => ?_⟩
  obtain ⟨r1, r2⟩ := hR Λ' σ hσ
  exact r2 g' π _ _ _ (X.basicOpen s).isOpen.isClosed_compl isClosed_empty U.isOpen.isClosed_compl (Set.empty_subset _)
    fun K' φ hφ => H π g' (r1 π hp) sq U τ hU hr hτ φ hφ
namespace GoodChartCover
set_option linter.unusedSectionVars false
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem ev_cst {A : IntegralModel₂ O K} (y : A.Pt) {W : A.M.Opens} (h : ⊤ ≤ y.1 ⁻¹ᵁ W) (t : O) : y.ev h (A.cst W t) = t := by
  unfold Pt.ev IntegralModel₂.cst
  rw [← CommRingCat.comp_apply (A.f.appLE ⊤ W le_top)]
  erw [Scheme.Hom.appLE_comp_appLE]
  have e : ∀ (g : Sp O ⟶ Sp O) (_ : g = 𝟙 _) (h' : (⊤ : (Sp O).Opens) ≤ g ⁻¹ᵁ ⊤), g.appLE ⊤ ⊤ h' = 𝟙 _ := by
    rintro _ rfl h'
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp]
    exact (Sp O).presheaf.map_id _
  rw [e _ y.2]
  simp

theorem ev_mul {A : IntegralModel₂ O K} (y : A.Pt) {W : A.M.Opens} (h : ⊤ ≤ y.1 ⁻¹ᵁ W) (a b : Γ(A.M, W)) :
    y.ev h (a * b) = y.ev h a * y.ev h b := by
  unfold Pt.ev
  rw [map_mul, map_mul]

theorem ev_dvd {A : IntegralModel₂ O K} (y : A.Pt) {W : A.M.Opens} (h : ⊤ ≤ y.1 ⁻¹ᵁ W) {a b : Γ(A.M, W)} (hab : a ∣ b) :
    y.ev h a ∣ y.ev h b := by
  obtain ⟨c, rfl⟩ := hab
  exact ⟨_, ev_mul y h a c⟩

theorem ev_map {A B : IntegralModel₂ O K} (a : B.M ⟶ A.M) (ov : a ≫ A.f = B.f) (y : B.Pt) {V : B.M.Opens} {U : A.M.Opens}
    (hV : V ≤ a ⁻¹ᵁ U) (h : ⊤ ≤ y.1 ⁻¹ᵁ V) (h' : ⊤ ≤ (y.map a ov).1 ⁻¹ᵁ U) (s : Γ(A.M, U)) :
    y.ev h (a.appLE U V hV s) = (y.map a ov).ev h' s := by
  unfold Pt.ev
  rw [← CommRingCat.comp_apply (a.appLE U V hV), Scheme.Hom.appLE_comp_appLE]
  rfl

theorem deg_bdd {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (j : J)
    (hU : ∀ (U : A.M.Opens) (y : A.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U) : ∃ c : ℝ, ∀ y, Δ.deg j y ≤ c := by
  have hd : IsDomain O := (inferInstance : Trait O K).dom
  obtain ⟨s, hs⟩ := (isCompact_univ (X := A.M)).elim_finite_subcover (fun a => (Δ.U a : Set A.M)) (fun a => (Δ.U a).isOpen)
    fun x _ => by obtain ⟨a, ha⟩ := Δ.cov x; exact Set.mem_iUnion.2 ⟨a, ha⟩
  choose t ht0 ht using fun a => Δ.dv a j
  refine ⟨∑ a ∈ s, |ν.v (t a)|, fun y => ?_⟩
  obtain ⟨a, ha, hy⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ y.red.pt))
  have h := (hU _ y).1 hy
  have d := ev_dvd y h (ht a)
  rw [ev_cst] at d
  have n0 : y.ev h (Δ.δ a j) ≠ 0 := fun e => ht0 a (by rw [e] at d; exact zero_dvd_iff.1 d)
  rw [Δ.deg_eq a j y h]
  exact ((ν.dvd _ _ n0 (ht0 a)).1 d).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun a => |ν.v (t a)|) (fun _ _ => abs_nonneg _) ha))

def Gd {Λ : Type} [CommRing Λ] {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (j : J) (r : ℚ) (μ : ModelModification Λ A)
    (V : μ.B.M.Opens) : Prop := ∃ (a : Δ.I) (h : V ≤ μ.a ⁻¹ᵁ Δ.U a) (t : O), IsAffineOpen V ∧ t ≠ 0 ∧ ν.v t = r ∧
  μ.B.cst V t ∣ μ.a.appLE (Δ.U a) V h (Δ.δ a j)

theorem res_cst {A : IntegralModel₂ O K} {V V' : A.M.Opens} (h : V' ≤ V) (t : O) :
    A.M.presheaf.map (homOfLE h).op (A.cst V t) = A.cst V' t := by
  unfold IntegralModel₂.cst
  rw [← CommRingCat.comp_apply]
  erw [Scheme.Hom.appLE_map]

theorem cover {Λ : Type} [CommRing Λ] {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (j : J) (r : ℚ) (μ : ModelModification Λ A)
    (W : Set μ.B.M) (hc : μ.Cut Δ j r) (hW : μ.Rep W {y | (r : ℝ) < Δ.deg j y})
    (hU : ∀ (U : μ.B.M.Opens) (y : μ.B.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U)
    (hT : ∀ (T : Set μ.B.M), IsLocallyClosed T → T ⊆ μ.B.sp → T.Nonempty → ∃ y : μ.B.Pt, y.red.pt ∈ T) :
    ∃ (m : ℕ) (V : Fin m → μ.B.M.Opens), (∀ i, Gd Δ j r μ (V i)) ∧ W ⊆ ⋃ i, (V i : Set μ.B.M) := by
  have hd : IsDomain O := (inferInstance : Trait O K).dom
  let ι := {V : μ.B.M.Opens // Gd Δ j r μ V}
  have key : W ⊆ ⋃ V : ι, (V.1 : Set μ.B.M) := by
    by_contra hn
    have op : IsOpen (⋃ V : ι, (V.1 : Set μ.B.M)) := isOpen_iUnion fun V => V.1.isOpen
    obtain ⟨y, hy, hy'⟩ := hT (W ∩ (⋃ V : ι, (V.1 : Set μ.B.M))ᶜ) (hW.1.inter op.isClosed_compl).isLocallyClosed
      (Set.inter_subset_left.trans hW.2.1) (by
        obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 hn
        exact ⟨x, hx, hx'⟩)
    obtain ⟨V, a, h, t, hxV, ht, hv, hdv⟩ := hc y.red.pt
    rcases hdv with hdv | hdv
    · obtain ⟨V', hV', hx', hle⟩ := exists_isAffineOpen_mem_and_subset (X := μ.B.M) (U := V) hxV
      refine hy' (Set.mem_iUnion.2 ⟨⟨V', a, hle.trans h, t, hV', ht, hv, ?_⟩, hx'⟩)
      have := map_dvd (μ.B.M.presheaf.map (homOfLE (show V' ≤ V from hle)).op).hom hdv
      rw [res_cst (show V' ≤ V from hle), ← CommRingCat.comp_apply, Scheme.Hom.appLE_map] at this
      exact this
    · have hV := (hU V y).1 hxV
      have h' : ⊤ ≤ (y.map μ.a μ.ov).1 ⁻¹ᵁ Δ.U a := fun p hp => h (hV hp)
      have d := ev_dvd y hV hdv
      rw [ev_cst, ev_map μ.a μ.ov y h hV h'] at d
      have n0 : (y.map μ.a μ.ov).ev h' (Δ.δ a j) ≠ 0 := fun e => ht (by rw [e] at d; exact zero_dvd_iff.1 d)
      have lt : (r : ℝ) < Δ.deg j (y.map μ.a μ.ov) := (hW.2.2 y).1 hy
      rw [Δ.deg_eq a j _ h', ← hv] at lt
      exact absurd ((ν.dvd _ _ n0 ht).1 d) (not_le.2 lt)
  obtain ⟨s, hs⟩ := hW.1.isCompact.elim_finite_subcover (fun V : ι => (V.1 : Set μ.B.M)) (fun V => V.1.isOpen) key
  refine ⟨s.card, fun i => (s.equivFin.symm i).1.1, fun i => (s.equivFin.symm i).1.2, fun x hx => ?_⟩
  obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (hs hx)
  exact Set.mem_iUnion.2 ⟨s.equivFin ⟨V, hV⟩, by simpa using hxV⟩
end GoodChartCover
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace RepresentativeChain
set_option linter.unusedSectionVars false
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {Λ : Type} [CommRing Λ]

theorem rep_mono {A : IntegralModel₂ O K} {μ : ModelModification Λ A} {T T' : Set μ.B.M} {S S' : Set A.Pt} (h : μ.Rep T S) (h' : μ.Rep T' S')
    (hS : S ⊆ S') (hT : ∀ (T : Set μ.B.M), IsLocallyClosed T → T ⊆ μ.B.sp → T.Nonempty → ∃ y : μ.B.Pt, y.red.pt ∈ T) :
    T ⊆ T' := by
  by_contra hn
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 hn
  obtain ⟨y, hy, hy'⟩ := hT (T ∩ T'ᶜ) (h.1.isLocallyClosed.inter h'.1.isOpen_compl.isLocallyClosed)
    (Set.inter_subset_left.trans h.2.1) ⟨x, hx, hx'⟩
  exact hy' ((h'.2.2 y).2 (hS ((h.2.2 y).1 hy)))

theorem chain {m : ℕ} (P : Fin m → ℚ → ℚ → Prop) (h : ∀ i e₁, 0 < e₁ → ∃ e₂, 0 < e₂ ∧ e₂ ≤ e₁ ∧ P i e₁ e₂) (c : ℚ) (hc : 0 < c) :
    ∃ e : ℕ → ℚ, e 0 = c ∧ (∀ i, 0 < e i) ∧ (∀ i, e (i + 1) ≤ e i) ∧ ∀ i : Fin m, P i (e i) (e (i + 1)) := by
  classical
  choose! f hf using h
  let e : ℕ → ℚ := fun i => Nat.rec c (fun i x => if hi : i < m then f ⟨i, hi⟩ x else x) i
  have es : ∀ i, e (i + 1) = if hi : i < m then f ⟨i, hi⟩ (e i) else e i := fun _ => rfl
  have pos : ∀ i, 0 < e i := fun i => by
    induction i with
    | zero => exact hc
    | succ i ih =>
      rw [es]
      split_ifs with hi
      · exact (hf _ _ ih).1
      · exact ih
  refine ⟨e, rfl, pos, fun i => ?_, fun i => ?_⟩
  · rw [es]
    split_ifs with hi
    · exact (hf _ _ (pos i)).2.1
    · exact le_rfl
  · rw [es, dif_pos i.2]
    exact (hf _ _ (pos i)).2.2
end RepresentativeChain
open GoodChartCover RepresentativeChain in
theorem pzV_of (Λ : Type) [CommRing Λ] (l : ℕ) (hD : ArrowVanishingFormalProperties Λ) (hF : PieceMapOfArrowVanishing Λ) (hS : SingleChartCase Λ l (ModuleCat.of Λ Λ))
    (hM : ModEx Λ l) (hA : ModelProperties Λ l) : PzV Λ l := by
  classical
  intro O K _ _ _ _ _ hl hL ν A n _ J Δ j r μ W hc hW
  obtain ⟨a1, -, a3, a4, -⟩ := hA O K hl hL
  obtain ⟨m1, m2, m3, -⟩ := hM O K hl hL ν A J Δ
  have pU := fun B : IntegralModel₂ O K => (a1 B).2.2.2.2.2.2.2.1
  have pT := fun B : IntegralModel₂ O K => (a1 B).2.2.2.2.2.2.2.2
  obtain ⟨m, V, hV, hcov⟩ := cover Δ j r μ W hc hW (pU _) (pT _)
  obtain ⟨c, hcb⟩ := deg_bdd Δ j (pU A)
  obtain ⟨c₀, hc₀⟩ := exists_rat_gt (max (c - r) 0)
  have c0 : (0 : ℚ) < c₀ := by exact_mod_cast (le_max_right _ _).trans_lt hc₀
  let P : Fin m → ℚ → ℚ → Prop := fun i e₁ e₂ => 0 ≤ r ∧ ∀ (μ' : ModelModification Λ A) (o : μ'.Over μ) (e : ℚ) (T₁ T₂ : Set μ'.B.M), e ≤ e₂ →
    μ'.Rep T₁ {y | (r : ℝ) + e₁ < Δ.deg j y} → μ'.Rep T₂ {y | (r : ℝ) + e < Δ.deg j y} → ∀ ⦃K' : D Λ μ'.B.M⦄
    (φ : DerivedArrowOver μ'.B.g 0 (cN (ModuleCat.of Λ Λ) μ'.B.G) K'), φ.IsPush → ArrowVanishesOn (o.r ⁻¹ᵁ V i).ι o.r K' W T₁ T₂
  obtain ⟨e, e0, epos, edec, eP⟩ := chain P (fun i e₁ h₁ => by
    obtain ⟨a, h, t, aff, ht, hv, hd⟩ := hV i
    obtain ⟨e₂, p2, l2, H⟩ := hS O K hl hL ν A n J Δ j r μ W hW (V i) a h t aff ht hv hd e₁ h₁
    refine ⟨e₂, p2, l2, ?_, H⟩
    have h1 : ν.v 1 = 0 := by
      have hd : IsDomain O := (inferInstance : Trait O K).dom
      have := ν.mul 1 1 one_ne_zero one_ne_zero
      rw [mul_one] at this
      linarith
    have hd : IsDomain O := (inferInstance : Trait O K).dom
    have := (ν.dvd 1 t one_ne_zero ht).1 (one_dvd t)
    rw [h1, hv] at this
    exact_mod_cast this) c₀ c0
  refine ⟨e m, epos m, fun μ' o e' T hT he s hs b => ?_⟩
  have anti : Antitone e := antitone_nat_of_succ_le edec
  have bd : ∀ B : IntegralModel₂ O K, Bdd (B.Ψ Λ) := fun B => ⟨0, (a1 B).2.2.1⟩
  refine hF o.r (μ'.B.Ψ Λ) W T hT.1 o.pbc (bd _) hW.1 ?_ s hs b
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := hD.glue o.r (μ'.B.Ψ Λ) W 0 V (fun _ => ∅) (bd _) hW.1 (fun _ => isClosed_empty) monotone_const hcov
      (fun i => i.elim0)
    exact hD.mono _ _ _ _ (bd _) hW.1 isClosed_empty isClosed_empty subset_rfl subset_rfl (Set.empty_subset _) this
  have r0 : 0 ≤ r := (eP ⟨0, hm⟩).1
  obtain ⟨μ'', o', cut, -⟩ := m1 μ' ((Finset.range (m + 1)).image fun i => (j, r + e i)) (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact add_nonneg r0 (epos i).le)
  obtain ⟨-, -, -, -, ovc, -⟩ := m2 μ' μ o
  obtain ⟨o'', ho'', -⟩ := ovc μ'' o'
  obtain ⟨pr', iso', -, rep', -⟩ := m2 μ'' μ' o'
  have ex : ∀ i, ∃ T : Set μ''.B.M, μ''.Rep T {y | (r : ℝ) + e (min i m) < Δ.deg j y} := fun i => by
    obtain ⟨⟨T, hT⟩, -⟩ := m3 μ'' j (r + e (min i m)) (cut (j, r + e (min i m))
      (Finset.mem_image.2 ⟨min i m, Finset.mem_range.2 (by omega), rfl⟩))
    exact ⟨T, by simpa using hT⟩
  choose Ts hTs using ex
  have mono : Monotone Ts := fun i i' hi => rep_mono (hTs i) (hTs i') (fun y hy => by
    have : (e (min i' m) : ℝ) ≤ e (min i m) := by exact_mod_cast anti (min_le_min_right m hi)
    simp only [Set.mem_setOf_eq] at hy ⊢
    linarith) (pT _)
  have G := hD.glue o''.r (μ''.B.Ψ Λ) W m V Ts (bd _) hW.1 (fun i => (hTs i).1) mono hcov fun i =>
    (eP i).2 μ'' o'' (e (i + 1)) (Ts i) (Ts (i + 1)) le_rfl (by simpa [min_eq_left i.2.le] using hTs i)
      (by simpa [min_eq_left (Nat.succ_le_of_lt i.2)] using hTs (i + 1)) (μ''.B.φΨ Λ) (a1 _).2.2.2.1
  have sub : Ts m ⊆ o'.r ⁻¹' T := rep_mono (hTs m) (rep' T _ hT) (fun y hy => by
    have : (e' : ℝ) ≤ e m := by exact_mod_cast he
    simp only [Set.mem_setOf_eq, min_self] at hy ⊢
    linarith) (pT _)
  have G' := hD.mono _ _ _ _ (T₁' := o'.r ⁻¹' ∅) (bd _) hW.1 (hTs 0).1 (hTs m).1 (Set.empty_subset _) (mono (Nat.zero_le m)) sub G
  rw [ho''] at G'
  have hp : (psi Λ o'.r o'.d o'.wd).IsPush := by
    have ov : o'.r ≫ μ'.B.f = μ''.B.f := by rw [← μ'.ov, ← Category.assoc, o'.w, μ''.ov]
    exact (a3 μ'.B ⟨μ''.B, o'.r, ov, o'.pbc, o'.d, o'.wd⟩).2.2
  exact hD.dom (𝟙 _) (𝟙 _) o'.r o.r _ W ∅ T o'.pbc (bd _) hp hW.1 isClosed_empty hT.1 (Set.empty_subset _) (by simp) G'
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace VanishingStepDevissage
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem step_zero (N : ModuleCat.{0} Λ) (hN : IsZero N) : SingleChartCase Λ l N := by
  intro O K _ _ _ _ _ hl hL ν A n _ J Δ j r μ W hW V a h t aff ht hv hd e₁ h₁
  refine ⟨e₁, h₁, le_rfl, fun μ' o e T₁ T₂ _ _ _ K' φ hφ t₁ t₂ hle _ _ _ _ L ψ _ => ?_⟩
  have z : IsZero (cN N μ'.B.G) := (singleTerm₂ Λ _).map_isZero ((EtaleCohomologyTheory.cst Λ _).map_isZero hN)
  have e0 : DerivedArrowOver.id K' = 0 := (hφ 0 0 (add_zero 0) K').1 (((shiftFunctor (D Λ μ'.B.G) (0 : ℤ)).map_isZero z).eq_of_tgt _ _)
  have e1 : lo hle (DerivedArrowOver.id K') = 0 := by
    have := (localisedArrowFunctoriality_full (Λ := Λ)).2.2.1 hle (0 : Λ) 0 (DerivedArrowOver.id K') (DerivedArrowOver.id K')
    simp only [zero_smul, add_zero] at this
    rw [e0]
    exact this
  rw [e1, DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero]

theorem push_iso {G B : SmallScheme₂} {g : G ⟶ B} {M M' : D Λ G} {K K' : D Λ B} {φ : DerivedArrowOver g 0 M K} {φ' : DerivedArrowOver g 0 M' K'} (hφ : φ.IsPush)
    (hφ' : φ'.IsPush) (a : DerivedArrowOver (𝟙 G) 0 M' M) (ha : a.IsCartesianOfDegree) : ∃ b : DerivedArrowOver (𝟙 B) 0 K' K, b.IsCartesianOfDegree := by
  obtain ⟨b, hb⟩ := (hφ' 0 0 (add_zero 0) K).2 (a.comp φ g 0)
  simp only at hb
  refine ⟨b, (DerivedArrowOver.isPush_iff_isCartesianOfDegree b).1 (DerivedArrowOver.IsPush.of_comp (fg := g) (k := 0) (Category.comp_id _) (add_zero 0) ?_ hφ')⟩
  rw [hb]
  exact ((DerivedArrowOver.isPush_iff_isCartesianOfDegree a).2 ha).comp hφ _ _

theorem step_iso (hD : ArrowVanishingFormalProperties Λ) {N N' : ModuleCat.{0} Λ} (i : N ≅ N') (hS : SingleChartCase Λ l N) : SingleChartCase Λ l N' := by
  intro O K _ _ _ _ _ hl hL ν A n _ J Δ j r μ W hW V a h t aff ht hv hd e₁ h₁
  obtain ⟨e₂, p, q, H⟩ := hS O K hl hL ν A n J Δ j r μ W hW V a h t aff ht hv hd e₁ h₁
  refine ⟨e₂, p, q, fun μ' o e T₁ T₂ he r₁ r₂ K' φ hφ => ?_⟩
  obtain ⟨K₀, φ₀, g0, hφ₀⟩ := DerivedArrowOver.exists_push μ'.B.g (cN N μ'.B.G) 0
  obtain ⟨b, hb⟩ := push_iso hφ₀ hφ (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map ((EtaleCohomologyTheory.cst Λ _).map i.hom))) ((DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance)
  exact hD.iso _ _ b W T₁ T₂ hb ⟨0, g0⟩ (H μ' o e T₁ T₂ he r₁ r₂ φ₀ hφ₀)

theorem step_ext (hD : ArrowVanishingFormalProperties Λ) (hM : ModEx Λ l) (hA : ModelProperties Λ l) {S : ShortComplex (ModuleCat.{0} Λ)} (hS : S.ShortExact)
    (h₁ : SingleChartCase Λ l S.X₁) (h₃ : SingleChartCase Λ l S.X₃) : SingleChartCase Λ l S.X₂ := by
  classical
  intro O K _ _ _ _ _ hl hL ν A n _ J Δ j r μ W hW V a h t aff ht hv hd e₁ p₁
  obtain ⟨a1, -, -, a4, -⟩ := hA O K hl hL
  obtain ⟨m1, m2, m3, -⟩ := hM O K hl hL ν A J Δ
  have pT := fun B : IntegralModel₂ O K => (a1 B).2.2.2.2.2.2.2.2
  obtain ⟨e₂, p₂, q₂, H₁⟩ := h₁ O K hl hL ν A n J Δ j r μ W hW V a h t aff ht hv hd e₁ p₁
  obtain ⟨e₃, p₃, q₃, H₃⟩ := h₃ O K hl hL ν A n J Δ j r μ W hW V a h t aff ht hv hd e₂ p₂
  refine ⟨e₃, p₃, q₃.trans q₂, fun μ' o e T₁ T₂ he r₁ r₂ K' φ hφ => ?_⟩
  have r0 : 0 ≤ r := by
    have hd : IsDomain O := (inferInstance : Trait O K).dom
    have h1 : ν.v 1 = 0 := by
      have := ν.mul 1 1 one_ne_zero one_ne_zero
      rw [mul_one] at this
      linarith
    have := (ν.dvd 1 t one_ne_zero ht).1 (one_dvd t)
    rw [h1, hv] at this
    exact_mod_cast this
  obtain ⟨μ'', o', cut, -⟩ := m1 μ' {(j, r + e₂)} (by
    intro x hx
    rw [Finset.mem_singleton.1 hx]
    exact add_nonneg r0 p₂.le)
  obtain ⟨-, -, -, -, ovc, -⟩ := m2 μ' μ o
  obtain ⟨o'', ho'', -⟩ := ovc μ'' o'
  obtain ⟨pr', iso', -, rep', -⟩ := m2 μ'' μ' o'
  obtain ⟨⟨T, hT⟩, -⟩ := m3 μ'' j (r + e₂) (cut (j, r + e₂) (Finset.mem_singleton_self _))
  have hT' : μ''.Rep T {y | (r : ℝ) + e₂ < Δ.deg j y} := by simpa using hT
  have s₁ := rep' T₁ _ r₁
  have s₂ := rep' T₂ _ r₂
  have hs := hS.map_of_exact (EtaleCohomologyTheory.cst Λ μ''.B.G)
  obtain ⟨L₁, L₂, L₃, R, φ₁, φ₂, φ₃, -, c₁, c₂, c₃⟩ := (Tri.ofSES hs).exists_push μ''.B.g (bounded_single₂ _) (bounded_single₂ _)
  have i₁ : o'.r ⁻¹' T₁ ⊆ T := RepresentativeChain.rep_mono s₁ hT' (fun y hy => by
    have : (e₂ : ℝ) ≤ e₁ := by exact_mod_cast q₂
    simp only [Set.mem_ofPred_eq] at hy ⊢
    linarith) (pT _)
  have i₂ : T ⊆ o'.r ⁻¹' T₂ := RepresentativeChain.rep_mono hT' s₂ (fun y hy => by
    have : (e : ℝ) ≤ e₂ := by exact_mod_cast he.trans q₃
    simp only [Set.mem_ofPred_eq] at hy ⊢
    linarith) (pT _)
  have i₀ : T₁ ⊆ T₂ := RepresentativeChain.rep_mono r₁ r₂ (fun y hy => by
    have : (e : ℝ) ≤ e₁ := by exact_mod_cast (he.trans q₃).trans q₂
    simp only [Set.mem_ofPred_eq] at hy ⊢
    linarith) (pT _)
  have G := hD.dev (o''.r ⁻¹ᵁ V).ι o''.r V W _ _ _ R (c₁.bdd (bounded_single₂ _)) (c₃.bdd (bounded_single₂ _)) (by simp) hW.1 s₁.1 hT'.1 s₂.1 i₁ i₂
    (H₃ μ'' o'' e T _ he hT' s₂ φ₃ c₃) (H₁ μ'' o'' e₂ _ T le_rfl s₁ hT' φ₁ c₁)
  have cc : (DerivedArrowOver.cst o'.d S.X₂).IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cst_isCartesianOfDegree _)
  have p1 : ((DerivedArrowOver.cst o'.d S.X₂).comp φ (μ''.B.g ≫ o'.r) 0 o'.wd).IsPush := cc.comp hφ _ _
  obtain ⟨ψ, hψ⟩ := (c₂.bij o'.r (μ''.B.g ≫ o'.r) rfl 0 0 (add_zero 0) K').2 ((DerivedArrowOver.cst o'.d S.X₂).comp φ (μ''.B.g ≫ o'.r) 0 o'.wd)
  simp only at hψ
  have pψ : ψ.IsPush := DerivedArrowOver.IsPush.of_comp (fg := μ''.B.g ≫ o'.r) (k := 0) rfl (add_zero 0) (hψ ▸ p1) c₂
  refine hD.dom (o''.r ⁻¹ᵁ V).ι (o.r ⁻¹ᵁ V).ι o'.r o.r ψ W T₁ T₂ o'.pbc (c₂.bdd (bounded_single₂ _)) pψ hW.1 r₁.1 r₂.1 i₀ ?_ (ho'' ▸ G)
  rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι, ho'']
  rfl
end VanishingStepDevissage
open VanishingStepDevissage in
theorem stepZ_of_restrictScalars (Λ : Type) [CommRing Λ] (l k : ℕ) [hΛ : Coef Λ l k] (Λ' : Type) [Field Λ'] (σ : Λ →+* Λ')
    (hσ : Function.Surjective σ) (hD : ArrowVanishingFormalProperties Λ) (hM : ModEx Λ l) (hA : ModelProperties Λ l)
    (h : SingleChartCase Λ l ((ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ'))) : SingleChartCase Λ l (ModuleCat.of Λ Λ) := by
  obtain ⟨ε⟩ := hΛ.iso
  have : NeZero (l ^ k) := ⟨pow_ne_zero _ hΛ.pr.ne_zero⟩
  have : Fact l.Prime := ⟨hΛ.pr⟩
  have fin : Finite Λ := Finite.of_equiv _ ε.symm.toEquiv
  have nil : ∀ I : Ideal Λ, I.IsMaximal → I = Ideal.span {(l : Λ)} := fun I hI => by
    have hl : (l : Λ) ∈ I := hI.isPrime.mem_of_pow_mem k (by
      have : ((l ^ k : ℕ) : Λ) = 0 := (inferInstance : Tor Λ (l ^ k)).tor
      rw [← Nat.cast_pow, this]
      exact I.zero_mem)
    refine le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem _).2 hl)
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : Λ) = x := ⟨(ε x).val, ε.injective (by rw [map_natCast, ZMod.natCast_zmod_val])⟩
    by_cases hd : l ∣ m
    · exact Ideal.mem_span_singleton.2 (Nat.cast_dvd_cast hd)
    · exfalso
      have c : IsCoprime (l : Λ) (m : Λ) := Nat.Coprime.cast ((Nat.Prime.coprime_iff_not_dvd hΛ.pr).2 hd)
      obtain ⟨a, b, hab⟩ := c
      exact hI.ne_top ((Ideal.eq_top_iff_one _).2 (hab ▸ I.add_mem (I.mul_mem_left a hl) (I.mul_mem_left b hx)))
  have key : ∀ (M : Type) [AddCommGroup M] [Module Λ M], IsFiniteLength Λ M → SingleChartCase Λ l (ModuleCat.of Λ M) := by
    intro M _ _ hM'
    induction hM' with
    | of_subsingleton => exact step_zero _ (ModuleCat.isZero_of_subsingleton _)
    | @of_simple_quotient M _ _ N hs _ ih =>
      obtain ⟨I, hI, ⟨e⟩⟩ := (isSimpleModule_iff_quot_maximal (R := Λ) (M := M ⧸ N)).1 hs
      have hk : RingHom.ker σ = I := by
        rw [nil I hI, nil _ (RingHom.ker_isMaximal_of_surjective σ hσ)]
      let f : Λ →ₗ[Λ] (ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ') :=
        { toFun := σ, map_add' := map_add σ, map_smul' := fun a b => map_mul σ a b }
      have e₂ : (Λ ⧸ I) ≃ₗ[Λ] (ModuleCat.restrictScalars σ).obj (ModuleCat.of Λ' Λ') :=
        (Submodule.quotEquivOfEq _ _ (hk.symm.trans (by ext x; rfl))).trans (f.quotKerEquivOfSurjective hσ)
      have h3 : SingleChartCase Λ l (ModuleCat.of Λ (M ⧸ N)) := step_iso hD (e.trans e₂).symm.toModuleIso h
      let S : ShortComplex (ModuleCat.{0} Λ) := ShortComplex.mk (ModuleCat.ofHom N.subtype) (ModuleCat.ofHom N.mkQ) (by
        ext x
        simp)
      have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S (LinearMap.exact_subtype_mkQ N) N.injective_subtype
        N.mkQ_surjective
      exact step_ext hD hM hA hS ih h3
  exact key Λ (isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
theorem pzV_from (Λ : Type) [CommRing Λ] (l k : ℕ) [hΛ : Coef Λ l k] [Fact l.Prime] (hA : ModelProperties Λ l) (hM : ModEx Λ l)
    (hD : ArrowVanishingFormalProperties Λ) (hF : PieceMapOfArrowVanishing Λ) (hR : CoefficientChangeAlongSurjection Λ) (hC : AffineGlobalFunctionCase (ZMod l) l (ModuleCat.of _ (ZMod l)))
    (hS : ∀ N, AffineGlobalFunctionCase Λ l N → SingleChartCase Λ l N) : PzV Λ l := by
  obtain ⟨ε⟩ := hΛ.iso
  let σ : Λ →+* ZMod l := (ZMod.castHom (dvd_pow_self l hΛ.pos.ne') (ZMod l)).comp ε.toRingHom
  have hσ : Function.Surjective σ := ZMod.ringHom_surjective σ
  exact pzV_of Λ l hD hF (stepZ_of_restrictScalars Λ l k (ZMod l) σ hσ hD hM hA (hS _ (coreZ_restrictScalars Λ l (ZMod l) σ hσ hR hC))) hM hA
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
variable {Λ : Type} [Field Λ]
namespace DerivedArrowAssociativity
theorem arrow_assoc_degree_zero {A B C E : SmallScheme₂} {e : A ⟶ B} {f : B ⟶ C} {g : C ⟶ E} {J : D Λ A} {K : D Λ B} {L : D Λ C} {M : D Λ E}
    (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M) (ef : A ⟶ C) (fg : B ⟶ E) (efg : A ⟶ E) (h₁ : e ≫ f = ef)
    (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 (by rw [← h₂, ← h₃, ← h₁]; simp) :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (by norm_num) (by norm_num) (by norm_num)
end DerivedArrowAssociativity
variable (Λ) in
theorem integralMapPullbackInvariance₂ : IntegralMapPullbackInvariance Λ := by
  intro A W S ν _ s' hu K' K φ hK' hφ
  refine DerivedArrowOver.isCartesianOfDegree_of_small _ fun y _ => ?_
  have h1 := (MiddleDegreeVanishing.ptInt_full (Λ := Λ) φ hφ hK' (y.x ≫ s' ≫ ν)).2 (y.x ≫ s') (by simp)
    (fun z hz hne => absurd (hu y z hz) hne)
  obtain ⟨ι, hι⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree y.x ((derivedEtalePullback Λ s').obj K')).bij (𝟙 _) y.x (by simp) 0 0 (by norm_num)
    ((derivedEtalePullback Λ (y.x ≫ s')).obj K')).2 (DerivedArrowOver.tr K' y.x s' (y.x ≫ s') rfl)
  have hι' : ι.comp (DerivedArrowOver.cartesianArrow y.x ((derivedEtalePullback Λ s').obj K')) y.x 0 = DerivedArrowOver.tr K' y.x s' (y.x ≫ s') rfl := hι
  have hιc : ι.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (by simp) (by norm_num) (hι' ▸ DerivedArrowOver.tr_isCartesianOfDegree K' y.x s' (y.x ≫ s') rfl)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  refine DerivedArrowOver.IsCartesianOfDegree.of_comp_left' (fg := y.x ≫ s' ≫ ν) hιc (Category.id_comp _) ?_
  rw [← DerivedArrowAssociativity.arrow_assoc_degree_zero ι (DerivedArrowOver.cartesianArrow y.x ((derivedEtalePullback Λ s').obj K')) ((DerivedArrowOver.cartesianArrow s' K').comp φ (s' ≫ ν) 0) y.x (y.x ≫ s' ≫ ν)
    (y.x ≫ s' ≫ ν) (by simp) rfl rfl, hι',
    ← DerivedArrowAssociativity.arrow_assoc_degree_zero (DerivedArrowOver.tr K' y.x s' (y.x ≫ s') rfl) (DerivedArrowOver.cartesianArrow s' K') φ (y.x ≫ s') (s' ≫ ν) (y.x ≫ s' ≫ ν) rfl rfl (by simp),
    DerivedArrowOver.tr_comp_cart_eq_cart]
  exact h1
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
open MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
namespace ArrowVanishingMonotone
theorem asc {A B C E : SmallScheme₂} {e : A ⟶ B} {f : B ⟶ C} {g : C ⟶ E} {J : D Λ A} {K : D Λ B} {L : D Λ C} {M : D Λ E}
    (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M) {ef : A ⟶ C} {fg : B ⟶ E} {efg : A ⟶ E} (h₁ : e ≫ f = ef)
    (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) (h₄ : e ≫ fg = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 h₄ :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (by norm_num) (by norm_num) (by norm_num)
theorem push_ex {X Y : SmallScheme₂} (f : X ⟶ Y) {K : D Λ X} (hK : Bdd K) : ∃ (L : D Λ Y) (φ : DerivedArrowOver f 0 K L), φ.IsPush := by
  obtain ⟨a, ha⟩ := hK
  obtain ⟨L, φ, -, hφ⟩ := DerivedArrowOver.exists_push f K a
  exact ⟨L, φ, hφ⟩
theorem boundedBelow_localisation {X : SmallScheme₂} (s : ClosedPair X) {K : D Λ X} (hK : Bdd K) : Bdd (LocalisedObject s K) := by
  obtain ⟨a, ha⟩ := hK
  have h1 : (lc (Λ := Λ) s K).P.IsGE a := (lc s K).hρ.isGE a
  exact ⟨a, (lc s K).hι.isGE a⟩
theorem pre_id {X : SmallScheme₂} (s : ClosedPair X) : ClosedPair.pre (𝟙 X) s = s := by
  cases s; simp [ClosedPair.pre]
theorem lo_comp {X : SmallScheme₂} {s₁ s₂ s₃ : ClosedPair X} (h₁₂ : s₁.ClosedPairMapsTo (𝟙 X) s₂) (h₂₃ : s₂.ClosedPairMapsTo (𝟙 X) s₃) (h₁₃ : s₁.ClosedPairMapsTo (𝟙 X) s₃)
    {K₁ K₂ K₃ : D Λ X} (φ : DerivedArrowOver (𝟙 X) 0 K₁ K₂) (ψ : DerivedArrowOver (𝟙 X) 0 K₂ K₃) :
    (lo h₁₂ φ).comp (lo h₂₃ ψ) (𝟙 X) 0 = lo h₁₃ (φ.comp ψ (𝟙 X) 0) :=
  (MiddleDegreeVanishing.localisedArrowFunctoriality_full Λ).1 (𝟙 X) (Category.comp_id _) h₁₂ h₂₃ h₁₃ φ ψ
theorem lo_id {X : SmallScheme₂} (s : ClosedPair X) (h : s.ClosedPairMapsTo (𝟙 X) s) (K : D Λ X) : lo h (DerivedArrowOver.id K) = DerivedArrowOver.id (LocalisedObject s K) :=
  (MiddleDegreeVanishing.localisedArrowFunctoriality_full Λ).2.1 s K
theorem isCartesian_localisationMap {X : SmallScheme₂} (s : ClosedPair X) (h : s.ClosedPairMapsTo (𝟙 X) s) {K' K : D Λ X} (a : DerivedArrowOver (𝟙 X) 0 K' K) (ha : a.IsCartesianOfDegree) :
    (lo h a).IsCartesianOfDegree := by
  have H : ∀ (s' : ClosedPair X) (hs : ClosedPair.pre (𝟙 X) s = s') (h : s'.ClosedPairMapsTo (𝟙 X) s), (lo h a).IsCartesianOfDegree := by
    intro s' hs h
    subst hs
    exact (MiddleDegreeVanishing.localisedArrowFunctoriality_full Λ).2.2.2.1 s a ha
  exact H s (pre_id s) h
theorem cartesianArrow_naturality {X V : SmallScheme₂} (v : V ⟶ X) {A A' : D Λ X} (a : DerivedArrowOver (𝟙 X) 0 A A') :
    ∃ a' : DerivedArrowOver (𝟙 V) 0 ((derivedEtalePullback Λ v).obj A) ((derivedEtalePullback Λ v).obj A'),
      (DerivedArrowOver.cartesianArrow v A).comp a v 0 = a'.comp (DerivedArrowOver.cartesianArrow v A') v 0 := by
  obtain ⟨a', ha'⟩ := (DerivedArrowOver.cart_isCartesianOfDegree v A').bij (𝟙 V) v (Category.id_comp v) 0 0 (add_zero 0) _ |>.2
    ((DerivedArrowOver.cartesianArrow v A).comp a v 0)
  exact ⟨a', ha'.symm⟩
theorem eq_zero_of_isCartesian_comp_eq_zero {V Y : SmallScheme₂} {f fg : V ⟶ Y} {P Q : D Λ V} {L : D Λ Y} (b : DerivedArrowOver (𝟙 V) 0 P Q) (hb : b.IsCartesianOfDegree)
    (Z : DerivedArrowOver f 0 Q L) (hf : 𝟙 V ≫ f = fg) (H : b.comp Z fg 0 hf = 0) : Z = 0 := by
  apply (hb.isPush.bij f fg hf 0 0 (add_zero 0) L).1
  simp only [DerivedArrowOver.comp_zero]
  exact H
theorem le_of {X : SmallScheme₂} {s s' : ClosedPair X} (hT : s.T ⊆ s'.T) (hT' : s.T' ⊆ s'.T') : s.ClosedPairMapsTo (𝟙 X) s' :=
  ⟨fun x hx => by simpa using hT hx, fun x hx => by simpa using hT' hx⟩
theorem le_refl' {X : SmallScheme₂} (s : ClosedPair X) : s.ClosedPairMapsTo (𝟙 X) s := ⟨fun x hx => by simpa using hx, fun x hx => by simpa using hx⟩
theorem lo_comp2 {X Y Z : SmallScheme₂} {s'' : ClosedPair Z} {s' : ClosedPair Y} {s : ClosedPair X} {g : Z ⟶ Y} {g' : Y ⟶ X} {gg : Z ⟶ X}
    (hg : g ≫ g' = gg) (h : s''.ClosedPairMapsTo g s') (h' : s'.ClosedPairMapsTo g' s) (h'' : s''.ClosedPairMapsTo gg s) {K'' : D Λ Z} {K' : D Λ Y} {K : D Λ X}
    (φ : DerivedArrowOver g 0 K'' K') (ψ : DerivedArrowOver g' 0 K' K) :
    (lo h φ).comp (lo h' ψ) gg 0 hg = lo h'' (φ.comp ψ gg 0 hg) :=
  (MiddleDegreeVanishing.localisedArrowFunctoriality_full Λ).1 gg hg h h' h'' φ ψ
theorem arrowVanishes_comp {B X' X : SmallScheme₂} (p : B ⟶ X') (β : X' ⟶ X) (K : D Λ B) (W : Set X) (T₁ T₂ : Set B) (hK : Bdd K)
    (H : ArrowVanishes p K (β ⁻¹' W) T₁ T₂) : ArrowVanishes (p ≫ β) K W T₁ T₂ := by
  intro t₁ t₂ h e₁ e₂ e₃ e₄ L φ hφ
  obtain ⟨L₁, φ₁, hφ₁⟩ := push_ex p (boundedBelow_localisation t₂ hK)
  obtain ⟨c, hc⟩ := (hφ₁.bij β (p ≫ β) rfl 0 0 (add_zero 0) L).2 φ
  have H0 := H t₁ t₂ h e₁ e₂ e₃ e₄ φ₁ hφ₁
  simp only at hc
  rw [← hc, ← asc (lo h (DerivedArrowOver.id K)) φ₁ c (Category.id_comp p) rfl (by simp) (by simp),
    ← asc _ _ c rfl rfl (by simp) rfl, H0, DerivedArrowOver.zero_comp]
theorem arrowVanishesOn_of_isCartesian {V B X : SmallScheme₂} (v : V ⟶ B) (π : B ⟶ X) {K K' : D Λ B} (a : DerivedArrowOver (𝟙 B) 0 K' K) (W : Set X)
    (T₁ T₂ : Set B) (ha : a.IsCartesianOfDegree) (_hK : Bdd K) (H : ArrowVanishesOn v π K W T₁ T₂) : ArrowVanishesOn v π K' W T₁ T₂ := by
  intro t₁ t₂ h e₁ e₂ e₃ e₄ L φ' hφ'
  obtain ⟨b, hb, -, -⟩ := ha.exists_inv 0 (add_zero 0)
  have h₂ := le_refl' t₂
  have h₁ := le_refl' t₁
  have hB₂ : (lo h₂ b).IsCartesianOfDegree := isCartesian_localisationMap t₂ h₂ b hb
  have hpush : ((lo h₂ b).comp φ' π 0).IsPush := hB₂.isPush.comp hφ' (by simp) (by simp)
  have H0 := H t₁ t₂ h e₁ e₂ e₃ e₄ _ hpush
  have nat : (lo h (DerivedArrowOver.id K)).comp (lo h₂ b) (𝟙 B) 0 = (lo h₁ b).comp (lo h (DerivedArrowOver.id K')) (𝟙 B) 0 := by
    rw [lo_comp h h₂ h, lo_comp h₁ h h]; simp
  obtain ⟨B₁', hB₁'⟩ := cartesianArrow_naturality v (lo h₁ b)
  have hc : (B₁'.comp (DerivedArrowOver.cartesianArrow v (LocalisedObject t₁ K')) v 0).IsCartesianOfDegree := by
    rw [← hB₁']; exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (isCartesian_localisationMap t₁ h₁ b hb) (by simp) (by simp)
  have hB : B₁'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hc (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  apply eq_zero_of_isCartesian_comp_eq_zero B₁' hB _ (Category.id_comp (v ≫ π))
  rw [← asc (lo h (DerivedArrowOver.id K)) (lo h₂ b) φ' (ef := 𝟙 B) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp), nat,
    asc (lo h₁ b) (lo h (DerivedArrowOver.id K')) φ' (ef := 𝟙 B) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp),
    ← asc (DerivedArrowOver.cartesianArrow v (LocalisedObject t₁ K)) (lo h₁ b) _ (ef := v) (fg := π) (efg := v ≫ π) (by simp) (by simp) (by simp) (by simp),
    hB₁', asc B₁' (DerivedArrowOver.cartesianArrow v (LocalisedObject t₁ K')) _ (ef := v) (fg := v ≫ π) (efg := v ≫ π) (by simp) (by simp) (by simp)
      (by simp)] at H0
  exact H0
theorem arrowVanishesOn_mono {V B X : SmallScheme₂} (v : V ⟶ B) (π : B ⟶ X) (K : D Λ B) (W : Set X) {T₁ T₂ T₁' T₂' : Set B}
    (hK : Bdd K) (_hW : IsClosed W) (hT₁ : IsClosed T₁) (hT₂ : IsClosed T₂) (s₁ : T₁' ⊆ T₁) (s₁₂ : T₁ ⊆ T₂)
    (s₂ : T₂ ⊆ T₂') (H : ArrowVanishesOn v π K W T₁ T₂) : ArrowVanishesOn v π K W T₁' T₂' := by
  intro t₁ t₂ h e₁ e₂ e₃ e₄ L φ hφ
  let r₁ : ClosedPair B := ⟨t₁.T, T₁, t₁.cT, hT₁⟩
  let r₂ : ClosedPair B := ⟨t₁.T, T₂, t₁.cT, hT₂⟩
  have a₁ : t₁.ClosedPairMapsTo (𝟙 B) r₁ := le_of subset_rfl (by rw [e₃]; exact s₁)
  have a₁₂ : r₁.ClosedPairMapsTo (𝟙 B) r₂ := le_of subset_rfl s₁₂
  have a₂ : r₂.ClosedPairMapsTo (𝟙 B) t₂ := le_of (by show t₁.T ⊆ t₂.T; rw [e₁, e₂]) (by rw [e₄]; exact s₂)
  have hlo : lo h (DerivedArrowOver.id K) = (lo a₁ (DerivedArrowOver.id K)).comp ((lo a₁₂ (DerivedArrowOver.id K)).comp (lo a₂ (DerivedArrowOver.id K)) (𝟙 B) 0) (𝟙 B) 0 := by
    rw [lo_comp a₁₂ a₂ (le_of (by show t₁.T ⊆ t₂.T; rw [e₁, e₂]) (subset_trans s₁₂ (by rw [e₄]; exact s₂))), lo_comp a₁ _ h]; simp
  obtain ⟨L₂, φ₂, hφ₂⟩ := push_ex π (boundedBelow_localisation r₂ hK)
  obtain ⟨c, hc⟩ := (hφ₂.bij (𝟙 X) π (Category.comp_id π) 0 0 (add_zero 0) L).2 ((lo a₂ (DerivedArrowOver.id K)).comp φ π 0)
  simp only at hc
  have H0 := H r₁ r₂ a₁₂ e₁ e₁ rfl rfl φ₂ hφ₂
  obtain ⟨a', ha'⟩ := cartesianArrow_naturality v (lo a₁ (DerivedArrowOver.id K))
  rw [hlo, asc (lo a₁ (DerivedArrowOver.id K)) _ φ (ef := 𝟙 B) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp),
    asc (lo a₁₂ (DerivedArrowOver.id K)) (lo a₂ (DerivedArrowOver.id K)) φ (ef := 𝟙 B) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp),
    ← hc, ← asc (lo a₁₂ (DerivedArrowOver.id K)) φ₂ c (ef := π) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp),
    ← asc (DerivedArrowOver.cartesianArrow v (LocalisedObject t₁ K)) (lo a₁ (DerivedArrowOver.id K)) _ (ef := v) (fg := π) (efg := v ≫ π) (by simp) (by simp) (by simp)
      (by simp), ha',
    asc a' (DerivedArrowOver.cartesianArrow v (LocalisedObject r₁ K)) _ (ef := v) (fg := v ≫ π) (efg := v ≫ π) (by simp) (by simp) (by simp) (by simp),
    ← asc (DerivedArrowOver.cartesianArrow v (LocalisedObject r₁ K)) _ c (ef := v ≫ π) (fg := π) (efg := v ≫ π) (by simp) (by simp) (by simp) (by simp),
    H0, DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero]
end ArrowVanishingMonotone
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
open MiddleDegreeVanishing ArrowVanishingMonotone
variable {Λ : Type} [CommRing Λ]
namespace ArrowVanishingOnOpen
theorem arrowVanishesOn_of_arrowVanishes_preimage {V U B X : SmallScheme₂} (v : V ⟶ B) (u : U ⟶ X) [IsOpenImmersion u] (π' : V ⟶ U) (π : B ⟶ X)
    {K' : D Λ V} {K : D Λ B} (χ : DerivedArrowOver v 0 K' K) (W : Set X) (T₁ T₂ : Set B) (sq : IsPullback v π' π u) (hK : Bdd K)
    (hχ : χ.IsCartesianOfDegree) (_hW : IsClosed W) (_h₁ : IsClosed T₁) (_h₂ : IsClosed T₂) (_s : T₁ ⊆ T₂)
    (H : ArrowVanishes π' K' (u ⁻¹' W) (v ⁻¹' T₁) (v ⁻¹' T₂)) : ArrowVanishesOn v π K W T₁ T₂ := by
  intro t₁ t₂ h e₁ e₂ e₃ e₄ L φ hφ
  have hp : (ClosedPair.pre v t₁).ClosedPairMapsTo (𝟙 V) (ClosedPair.pre v t₂) :=
    le_of (Set.preimage_mono h.1) (Set.preimage_mono h.2)
  have l₁ : (ClosedPair.pre v t₁).ClosedPairMapsTo v t₁ := ⟨subset_rfl, subset_rfl⟩
  have l₂ : (ClosedPair.pre v t₂).ClosedPairMapsTo v t₂ := ⟨subset_rfl, subset_rfl⟩
  have l₁₂ : (ClosedPair.pre v t₁).ClosedPairMapsTo v t₂ := ⟨Set.preimage_mono h.1, Set.preimage_mono h.2⟩
  have c₁ : (lo l₁ χ).IsCartesianOfDegree := (MiddleDegreeVanishing.localisedArrowFunctoriality_full Λ).2.2.2.1 t₁ χ hχ
  have nat : (lo hp (DerivedArrowOver.id K')).comp (lo l₂ χ) v 0 (Category.id_comp v) =
      (lo l₁ χ).comp (lo h (DerivedArrowOver.id K)) v 0 (Category.comp_id v) := by
    rw [lo_comp2 (Category.id_comp v) hp l₂ l₁₂, lo_comp2 (Category.comp_id v) l₁ h l₁₂]; simp
  obtain ⟨L', φ', hφ'⟩ := push_ex π' (boundedBelow_localisation (ClosedPair.pre v t₂) (hχ.bdd hK))
  obtain ⟨c, hc⟩ := (hφ'.bij u (v ≫ π) sq.w.symm 0 0 (add_zero 0) L).2 ((lo l₂ χ).comp φ (v ≫ π) 0)
  simp only at hc
  have eT : ∀ t : ClosedPair B, t.T = π ⁻¹' W → (ClosedPair.pre v t).T = π' ⁻¹' (u ⁻¹' W) := by
    intro t et
    show v ⁻¹' t.T = _
    rw [et, ← Set.preimage_comp, ← Set.preimage_comp]
    change (⇑(v ≫ π)) ⁻¹' W = (⇑(π' ≫ u)) ⁻¹' W
    rw [sq.w]
  have H0 := H (ClosedPair.pre v t₁) (ClosedPair.pre v t₂) hp (eT t₁ e₁) (eT t₂ e₂) (by rw [← e₃]; rfl) (by rw [← e₄]; rfl) φ' hφ'
  have Y0 := eq_zero_of_isCartesian_comp_eq_zero _ (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _ H0
  obtain ⟨ι, hι⟩ := (c₁.bij (𝟙 V) v (Category.id_comp v) 0 0 (add_zero 0) _).2 (DerivedArrowOver.cartesianArrow v (LocalisedObject t₁ K))
  simp only at hι
  rw [← hι, asc ι (lo l₁ χ) _ (ef := v) (fg := v ≫ π) (efg := v ≫ π) (by simp) (by simp) (by simp) (by simp),
    ← asc (lo l₁ χ) (lo h (DerivedArrowOver.id K)) φ (ef := v) (fg := π) (efg := v ≫ π) (by simp) (by simp) (by simp) (by simp),
    ← nat, asc (lo hp (DerivedArrowOver.id K')) (lo l₂ χ) φ (ef := v) (fg := v ≫ π) (efg := v ≫ π) (by simp) (by simp) (by simp)
      (by simp), ← hc,
    ← asc (lo hp (DerivedArrowOver.id K')) φ' c (ef := π') (fg := v ≫ π) (efg := v ≫ π) (by simp) sq.w.symm sq.w.symm (by simp),
    Y0, DerivedArrowOver.zero_comp]
  exact DerivedArrowOver.comp_zero _ _ _
end ArrowVanishingOnOpen
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
open MiddleDegreeVanishing ArrowVanishingMonotone
variable {Λ : Type} [CommRing Λ]
namespace ArrowVanishingFromPullback
theorem sq_open {V' V B' B : SmallScheme₂} (v' : V' ⟶ B') (v : V ⟶ B) [IsOpenImmersion v'] [IsOpenImmersion v] (r : B' ⟶ B)
    (hr : Set.range v' = r ⁻¹' Set.range v) :
    ∃ rV : V' ⟶ V, IsPullback v' rV r v := by
  have hs : Set.range (v' ≫ r) ⊆ Set.range v := by
    rintro _ ⟨x, rfl⟩
    have : v' x ∈ r ⁻¹' Set.range v := hr ▸ ⟨x, rfl⟩
    simpa using this
  refine ⟨IsOpenImmersion.lift v (v' ≫ r) hs, ?_⟩
  refine (IsOpenImmersion.isPullback _ v' v r (IsOpenImmersion.lift_fac _ _ _).symm ?_).flip
  ext1
  simp [hr]
theorem arrowVanishesOn_of_pullback {V' V B' B X : SmallScheme₂} [IsQuasiCompactSeparated B'] [IsQuasiCompactSeparated B] (v' : V' ⟶ B') (v : V ⟶ B) [IsOpenImmersion v']
    [IsOpenImmersion v] (r : B' ⟶ B) (π : B ⟶ X) {K' : D Λ B'} {K : D Λ B} (ψ : DerivedArrowOver r 0 K' K) (W : Set X)
    (T₁ T₂ : Set B) (hr : UniversalPushforwardBaseChange Λ r) (hK' : Bdd K') (hψ : ψ.IsPush) (_hW : IsClosed W) (_h₁ : IsClosed T₁)
    (_h₂ : IsClosed T₂) (_s : T₁ ⊆ T₂) (hv : Set.range v' = r ⁻¹' Set.range v)
    (H : ArrowVanishesOn v' (r ≫ π) K' W (r ⁻¹' T₁) (r ⁻¹' T₂)) : ArrowVanishesOn v π K W T₁ T₂ := by
  intro t₁ t₂ h e₁ e₂ e₃ e₄ L φ hφ
  obtain ⟨rV, sq⟩ := sq_open v' v r hv
  have hp : (ClosedPair.pre r t₁).ClosedPairMapsTo (𝟙 B') (ClosedPair.pre r t₂) :=
    le_of (Set.preimage_mono h.1) (Set.preimage_mono h.2)
  have l₁ : (ClosedPair.pre r t₁).ClosedPairMapsTo r t₁ := ⟨subset_rfl, subset_rfl⟩
  have l₂ : (ClosedPair.pre r t₂).ClosedPairMapsTo r t₂ := ⟨subset_rfl, subset_rfl⟩
  have l₁₂ : (ClosedPair.pre r t₁).ClosedPairMapsTo r t₂ := ⟨Set.preimage_mono h.1, Set.preimage_mono h.2⟩
  have P₁ : (lo l₁ ψ).IsPush := (MiddleDegreeVanishing.localisedArrowFunctoriality_full Λ).2.2.2.2.1 t₁ ψ hr hK' hψ
  have P₂ : (lo l₂ ψ).IsPush := (MiddleDegreeVanishing.localisedArrowFunctoriality_full Λ).2.2.2.2.1 t₂ ψ hr hK' hψ
  have nat : (lo hp (DerivedArrowOver.id K')).comp (lo l₂ ψ) r 0 (Category.id_comp r) =
      (lo l₁ ψ).comp (lo h (DerivedArrowOver.id K)) r 0 (Category.comp_id r) := by
    rw [lo_comp2 (Category.id_comp r) hp l₂ l₁₂, lo_comp2 (Category.comp_id r) l₁ h l₁₂]; simp
  have eT : ∀ t : ClosedPair B, t.T = π ⁻¹' W → (ClosedPair.pre r t).T = (r ≫ π) ⁻¹' W := by
    intro t et
    show r ⁻¹' t.T = _
    rw [et]; rfl
  have H0 := H (ClosedPair.pre r t₁) (ClosedPair.pre r t₂) hp (eT t₁ e₁) (eT t₂ e₂) (by rw [← e₃]; rfl) (by rw [← e₄]; rfl)
    ((lo l₂ ψ).comp φ (r ≫ π) 0) (P₂.comp hφ rfl (by simp))
  obtain ⟨ΨV, hΨV⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree v (LocalisedObject t₁ K)).bij rV (v' ≫ r) sq.w.symm 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow v' (LocalisedObject (ClosedPair.pre r t₁) K')).comp (lo l₁ ψ) (v' ≫ r) 0)
  simp only at hΨV
  have bc : IsBC ΨV (lo l₁ ψ) (DerivedArrowOver.cartesianArrow v' (LocalisedObject (ClosedPair.pre r t₁) K')) (DerivedArrowOver.cartesianArrow v (LocalisedObject t₁ K)) :=
    ⟨sq, DerivedArrowOver.cart_isCartesianOfDegree _ _, DerivedArrowOver.cart_isCartesianOfDegree _ _, hΨV⟩
  have PV : ΨV.IsPush := baseChangeAlong_etale r v ΨV (lo l₁ ψ) _ _ bc (boundedBelow_localisation _ hK') P₁
  apply (PV.bij (v ≫ π) (v' ≫ r ≫ π) (by rw [← Category.assoc, sq.w.symm, Category.assoc]) 0 0 (add_zero 0) L).1
  simp only [DerivedArrowOver.comp_zero]
  rw [← asc (lo hp (DerivedArrowOver.id K')) (lo l₂ ψ) φ (ef := r) (fg := r ≫ π) (efg := r ≫ π) (by simp) rfl (by simp) (by simp),
    nat, asc (lo l₁ ψ) (lo h (DerivedArrowOver.id K)) φ (ef := r) (fg := π) (efg := r ≫ π) (by simp) (by simp) rfl (by simp),
    ← asc (DerivedArrowOver.cartesianArrow v' (LocalisedObject (ClosedPair.pre r t₁) K')) (lo l₁ ψ) _ (ef := v' ≫ r) (fg := r ≫ π) (efg := v' ≫ r ≫ π) rfl rfl
      (by simp) rfl, ← hΨV,
    asc ΨV (DerivedArrowOver.cartesianArrow v (LocalisedObject t₁ K)) _ (ef := v' ≫ r) (fg := v ≫ π) (efg := v' ≫ r ≫ π) sq.w.symm rfl (by simp)
      (by rw [← Category.assoc, sq.w.symm, Category.assoc])] at H0
  exact H0
end ArrowVanishingFromPullback
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
open MiddleDegreeVanishing ArrowVanishingMonotone
variable {Λ : Type} [CommRing Λ]
namespace ArrowVanishingExtension
theorem subsetPair_ext {X : SmallScheme₂} {s s' : ClosedPair X} (h₁ : s.T = s'.T) (h₂ : s.T' = s'.T') : s = s' := by
  cases s; cases s'; simp_all
theorem lo_isCartesian_of_eq {X : SmallScheme₂} {s' s : ClosedPair X} (e : s' = s) (h : s'.ClosedPairMapsTo (𝟙 X) s) {K' K : D Λ X} (a : DerivedArrowOver (𝟙 X) 0 K' K)
    (ha : a.IsCartesianOfDegree) : (lo h a).IsCartesianOfDegree := by
  subst e; exact isCartesian_localisationMap s' h a ha
theorem ext_zero {U X : SmallScheme₂} (j : U ⟶ X) [IsOpenImmersion j] {L₁ L : D Λ X} (hL : VanOn L (Set.range j)ᶜ)
    (c : DerivedArrowOver (𝟙 X) 0 L₁ L) (hc : (DerivedArrowOver.cartesianArrow j L₁).comp c j 0 = 0) : c = 0 := by
  have hs : IsSub (Set.range j)ᶜ (DerivedArrowOver.id L) := ⟨hL, fun x hx => by simpa using DerivedArrowOver.cart_isCartesianOfDegree x.x L⟩
  have he := IsSub.isExt0 j hs (DerivedArrowOver.cart_isCartesianOfDegree j L)
  apply (DerivedArrowOver.IsExt0.bijective_cartesian_comp_of_ext0 he (IsPullback.id_horiz j).flip (DerivedArrowOver.cartesianArrow j L₁) (DerivedArrowOver.cart_isCartesianOfDegree j L₁) 0 j
    (Category.comp_id j)).1
  simp only [DerivedArrowOver.comp_zero]
  exact hc
theorem arrowVanishes_of_arrowVanishesOn_compl {V B X : SmallScheme₂} [IsQuasiCompactSeparated X] (v : V ⟶ B) [IsOpenImmersion v] (π : B ⟶ X) (K : D Λ B) (W Z : Set X)
    (T₂ : Set B) (hπ : UniversalPushforwardBaseChange Λ π) (hK : Bdd K) (_hW : IsClosed W) (hZ : IsClosed Z) (_hT : IsClosed T₂)
    (hZT : π ⁻¹' Z ⊆ T₂) (hv : Set.range v = (π ⁻¹' Z)ᶜ) (H : ArrowVanishesOn v π K W ∅ T₂) : ArrowVanishes π K W (π ⁻¹' Z) T₂ := by
  intro t₁ t₂ h e₁ e₂ e₃ e₄ L φ hφ
  let Uo : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have hj : Set.range Uo.ι = Zᶜ := Scheme.Opens.range_ι Uo
  have hs : Set.range (v ≫ π) ⊆ Set.range Uo.ι := by
    rintro _ ⟨x, rfl⟩
    have : v x ∈ (π ⁻¹' Z)ᶜ := hv ▸ ⟨x, rfl⟩
    rw [hj]; simpa using this
  let πU : V ⟶ Uo := IsOpenImmersion.lift Uo.ι (v ≫ π) hs
  have sq : IsPullback v πU π Uo.ι := by
    refine (IsOpenImmersion.isPullback πU v Uo.ι π (IsOpenImmersion.lift_fac _ _ _).symm ?_).flip
    ext1
    simp only [Scheme.Hom.coe_opensRange, Scheme.Hom.coe_preimage]
    rw [hj, hv]; rfl
  have hvan : VanOn (LocalisedObject t₂ K) (π ⁻¹' Z) := by
    intro x hx
    exact (lc (Λ := Λ) t₂ K).hι.1 x (by rw [e₄]; exact hZT hx)
  have hL : VanOn L Z := EtaleDuality.MixedExtensionPushforward.push_van hπ hφ (boundedBelow_localisation t₂ hK) hvan
  obtain ⟨L₁, φ₁, hφ₁⟩ := push_ex π (boundedBelow_localisation t₁ hK)
  obtain ⟨c, hc⟩ := (hφ₁.bij (𝟙 X) π (Category.comp_id π) 0 0 (add_zero 0) L).2 ((lo h (DerivedArrowOver.id K)).comp φ π 0)
  simp only at hc
  suffices hY : (lo h (DerivedArrowOver.id K)).comp φ π 0 = 0 by
    rw [hY]; exact DerivedArrowOver.comp_zero _ _ _
  rw [← hc]
  suffices hc0 : c = 0 by rw [hc0]; exact DerivedArrowOver.comp_zero _ _ _
  apply ext_zero Uo.ι (by rw [hj, compl_compl]; exact hL) c
  let s₀ : ClosedPair B := ⟨t₁.T, ∅, t₁.cT, isClosed_empty⟩
  have a₀ : s₀.ClosedPairMapsTo (𝟙 B) t₁ := le_of subset_rfl (Set.empty_subset _)
  have a₀₂ : s₀.ClosedPairMapsTo (𝟙 B) t₂ := le_of (by show t₁.T ⊆ t₂.T; rw [e₁, e₂]) (Set.empty_subset _)
  have H0 := H s₀ t₂ a₀₂ e₁ e₂ rfl e₄ φ hφ
  have hlo : lo a₀₂ (DerivedArrowOver.id K) = (lo a₀ (DerivedArrowOver.id K)).comp (lo h (DerivedArrowOver.id K)) (𝟙 B) 0 := by
    rw [lo_comp a₀ h a₀₂]; simp
  have ep : ClosedPair.pre v s₀ = ClosedPair.pre v t₁ := by
    refine subsetPair_ext rfl ?_
    show v ⁻¹' ∅ = v ⁻¹' t₁.T'
    rw [e₃]
    ext x
    simp only [Set.preimage_empty, Set.mem_empty_iff_false, Set.mem_preimage, false_iff]
    intro hx
    have : v x ∈ (π ⁻¹' Z)ᶜ := hv ▸ ⟨x, rfl⟩
    exact this hx
  have hp : (ClosedPair.pre v s₀).ClosedPairMapsTo (𝟙 V) (ClosedPair.pre v t₁) := le_of subset_rfl (fun x hx => by rw [← ep]; exact hx)
  have l₀ : (ClosedPair.pre v s₀).ClosedPairMapsTo v s₀ := ⟨subset_rfl, subset_rfl⟩
  have l₁ : (ClosedPair.pre v t₁).ClosedPairMapsTo v t₁ := ⟨subset_rfl, subset_rfl⟩
  have l₀₁ : (ClosedPair.pre v s₀).ClosedPairMapsTo v t₁ := ⟨subset_rfl, Set.preimage_mono (Set.empty_subset _)⟩
  have c₀ : (lo l₀ (DerivedArrowOver.cartesianArrow v K)).IsCartesianOfDegree := (MiddleDegreeVanishing.localisedArrowFunctoriality_full Λ).2.2.2.1 s₀ _ (DerivedArrowOver.cart_isCartesianOfDegree v K)
  have c₁ : (lo l₁ (DerivedArrowOver.cartesianArrow v K)).IsCartesianOfDegree := (MiddleDegreeVanishing.localisedArrowFunctoriality_full Λ).2.2.2.1 t₁ _ (DerivedArrowOver.cart_isCartesianOfDegree v K)
  have nat : (lo hp (DerivedArrowOver.id _)).comp (lo l₁ (DerivedArrowOver.cartesianArrow v K)) v 0 (Category.id_comp v) =
      (lo l₀ (DerivedArrowOver.cartesianArrow v K)).comp (lo a₀ (DerivedArrowOver.id K)) v 0 (Category.comp_id v) := by
    rw [lo_comp2 (Category.id_comp v) hp l₁ l₀₁, lo_comp2 (Category.comp_id v) l₀ a₀ l₀₁]; simp
  obtain ⟨ι₀, hι₀⟩ := (c₀.bij (𝟙 V) v (Category.id_comp v) 0 0 (add_zero 0) _).2 (DerivedArrowOver.cartesianArrow v (LocalisedObject s₀ K))
  simp only at hι₀
  have cι : ι₀.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hι₀ ▸ DerivedArrowOver.cart_isCartesianOfDegree v (LocalisedObject s₀ K)) c₀
  rw [hlo, asc (lo a₀ (DerivedArrowOver.id K)) (lo h (DerivedArrowOver.id K)) φ (ef := 𝟙 B) (fg := π) (efg := π) (by simp) (by simp) (by simp)
      (by simp),
    ← asc (DerivedArrowOver.cartesianArrow v (LocalisedObject s₀ K)) (lo a₀ (DerivedArrowOver.id K)) _ (ef := v) (fg := π) (efg := v ≫ π) (by simp) (by simp) (by simp)
      (by simp), ← hι₀,
    asc ι₀ (lo l₀ (DerivedArrowOver.cartesianArrow v K)) (lo a₀ (DerivedArrowOver.id K)) (ef := v) (fg := v) (efg := v) (by simp) (by simp) (by simp)
      (by simp), ← nat,
    ← asc ι₀ (lo hp (DerivedArrowOver.id _)) (lo l₁ (DerivedArrowOver.cartesianArrow v K)) (ef := 𝟙 V) (fg := v) (efg := v) (by simp) (by simp) (by simp)
      (by simp),
    asc (ι₀.comp (lo hp (DerivedArrowOver.id _)) (𝟙 V) 0) (lo l₁ (DerivedArrowOver.cartesianArrow v K)) _ (ef := v) (fg := v ≫ π) (efg := v ≫ π) (by simp)
      (by simp) (by simp) (by simp),
    asc ι₀ (lo hp (DerivedArrowOver.id _)) _ (ef := 𝟙 V) (fg := v ≫ π) (efg := v ≫ π) (by simp) (by simp) (by simp) (by simp)] at H0
  have H1 := eq_zero_of_isCartesian_comp_eq_zero ι₀ cι _ _ H0
  have H2 := eq_zero_of_isCartesian_comp_eq_zero _ (lo_isCartesian_of_eq ep hp _ (DerivedArrowOver.id_isCartesianOfDegree _)) _ _ H1
  rw [← hc, ← asc (lo l₁ (DerivedArrowOver.cartesianArrow v K)) φ₁ c (ef := v ≫ π) (fg := π) (efg := v ≫ π) rfl (by simp) (by simp) rfl] at H2
  obtain ⟨φU, hφU⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree Uo.ι L₁).bij πU (v ≫ π) sq.w.symm 0 0 (add_zero 0) _).2
    ((lo l₁ (DerivedArrowOver.cartesianArrow v K)).comp φ₁ (v ≫ π) 0)
  simp only at hφU
  have PU : φU.IsPush := baseChangeAlong_etale π Uo.ι φU φ₁ _ _ ⟨sq, c₁, DerivedArrowOver.cart_isCartesianOfDegree _ _, hφU⟩ (boundedBelow_localisation t₁ hK) hφ₁
  rw [← hφU, asc φU (DerivedArrowOver.cartesianArrow Uo.ι L₁) c (ef := v ≫ π) (fg := Uo.ι) (efg := v ≫ π) sq.w.symm (by simp) (by simp)
    sq.w.symm] at H2
  exact (PU.bij Uo.ι (v ≫ π) sq.w.symm 0 0 (add_zero 0) L).1 (H2.trans (DerivedArrowOver.comp_zero _ _ _).symm)
end ArrowVanishingExtension
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
open MiddleDegreeVanishing ArrowVanishingMonotone
variable {Λ : Type} [CommRing Λ]
namespace ZeroArrowFactorisation
theorem arrow_eq_zero_of_isZero_source {X Y : SmallScheme₂} {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (hK : IsZero K) (φ : DerivedArrowOver f 0 K L) : φ = 0 := by
  apply DerivedArrowOver.derivedArrowOver_ext
  rw [DerivedArrowOver.derivedArrowOver_zero_hom]
  exact ((shiftFunctor (D Λ X) (0 : ℤ)).map_isZero hK).eq_of_tgt _ _
theorem isZero_of_id {X : SmallScheme₂} {M : D Λ X} (h : DerivedArrowOver.id M = 0) : IsZero M := by
  have hc : (0 : DerivedArrowOver (𝟙 X) 0 M M).IsCartesianOfDegree := h ▸ DerivedArrowOver.id_isCartesianOfDegree M
  have hi : IsIso (0 : DerivedArrowOver (𝟙 X) 0 M M).hom := hc
  rw [DerivedArrowOver.derivedArrowOver_zero_hom] at hi
  have hz : IsZero ((derivedEtalePullback Λ (𝟙 X)).obj M) := by
    rw [IsZero.iff_id_eq_zero]
    rw [← IsIso.hom_inv_id (0 : (derivedEtalePullback Λ (𝟙 X)).obj M ⟶ M⟦(0 : ℤ)⟧), zero_comp]
  exact res_isZero_src (DerivedArrowOver.id_isCartesianOfDegree M) hz
theorem localisation_vanishes_compl {X : SmallScheme₂} (s : ClosedPair X) (K : D Λ X) : VanOn (LocalisedObject s K) s.Tᶜ := by
  intro x hx
  by_cases h' : x.pt ∈ s.T'
  · exact (lc (Λ := Λ) s K).hι.1 x h'
  · exact res_isZero_tgt ((lc (Λ := Λ) s K).hι.2 x h') ((lc (Λ := Λ) s K).hρ.1 x hx)
theorem push_van_open {B X : SmallScheme₂} (π : B ⟶ X) {W : Set X} (hW : IsClosed W) {A : D Λ B} {L : D Λ X} (φ : DerivedArrowOver π 0 A L)
    (hφ : φ.IsPush) (hA : Bdd A) (hv : VanOn A (π ⁻¹' W)ᶜ) : VanOn L Wᶜ := by
  let Oo : X.Opens := ⟨Wᶜ, hW.isOpen_compl⟩
  have sq := (isPullback_morphismRestrict π Oo).flip
  obtain ⟨φO, hφO⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree Oo.ι L).bij (π ∣_ Oo) ((π ⁻¹ᵁ Oo).ι ≫ π) sq.w.symm 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow (π ⁻¹ᵁ Oo).ι A).comp φ ((π ⁻¹ᵁ Oo).ι ≫ π) 0)
  simp only at hφO
  have PO : φO.IsPush := baseChangeAlong_etale π Oo.ι φO φ _ _ ⟨sq, DerivedArrowOver.cart_isCartesianOfDegree _ _, DerivedArrowOver.cart_isCartesianOfDegree _ _, hφO⟩ hA hφ
  have hz : IsZero ((derivedEtalePullback Λ (π ⁻¹ᵁ Oo).ι).obj A) := by
    refine hv.res_isZero _ fun w => ?_
    have hw : (π ⁻¹ᵁ Oo).ι w ∈ Set.range (π ⁻¹ᵁ Oo).ι := ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι] at hw
    simpa [Oo] using hw
  have hM : IsZero ((derivedEtalePullback Λ Oo.ι).obj L) := by
    apply isZero_of_id
    apply (PO.bij (𝟙 _) (π ∣_ Oo) (Category.comp_id _) 0 0 (add_zero 0) _).1
    simp only
    rw [arrow_eq_zero_of_isZero_source hz (φO.comp (DerivedArrowOver.id _) _ 0 _ _), arrow_eq_zero_of_isZero_source hz (φO.comp 0 _ 0 _ _)]
  intro x hx
  obtain ⟨x', hx'⟩ := res_factor_open Oo.ι x (by simpa [Oo] using hx)
  exact ((derivedEtalePullback Λ x').map_isZero hM).of_iso ((derivedPullbackCompIso Λ x' Oo.ι x.x hx').app L).symm
theorem cartesianArrow_comp_eq_zero_of_arrowVanishesOn {V U B X : SmallScheme₂} (v : V ⟶ B) (j : U ⟶ X) [IsOpenImmersion j] (πU : V ⟶ U) (π : B ⟶ X)
    (sq : IsPullback v πU π j) {K : D Λ B} (hK : Bdd K) {W : Set X} {T₁ T₂ : Set B} (H : ArrowVanishesOn v π K W T₁ T₂)
    (s₁ s₂ : ClosedPair B) (h : s₁.ClosedPairMapsTo (𝟙 B) s₂) (e₁ : s₁.T = π ⁻¹' W) (e₂ : s₂.T = π ⁻¹' W) (e₃ : s₁.T' = T₁)
    (e₄ : s₂.T' = T₂) {L₁ L₂ : D Λ X} (φ₁ : DerivedArrowOver π 0 (LocalisedObject s₁ K) L₁) (hφ₁ : φ₁.IsPush) (φ₂ : DerivedArrowOver π 0 (LocalisedObject s₂ K) L₂)
    (hφ₂ : φ₂.IsPush) (c : DerivedArrowOver (𝟙 X) 0 L₁ L₂) (hc : φ₁.comp c π 0 = (lo h (DerivedArrowOver.id K)).comp φ₂ π 0) :
    (DerivedArrowOver.cartesianArrow j L₁).comp c j 0 = 0 := by
  have H0 := H s₁ s₂ h e₁ e₂ e₃ e₄ φ₂ hφ₂
  rw [← hc, ← asc (DerivedArrowOver.cartesianArrow v (LocalisedObject s₁ K)) φ₁ c (ef := v ≫ π) (fg := π) (efg := v ≫ π) rfl (by simp) (by simp) rfl] at H0
  obtain ⟨φU, hφU⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree j L₁).bij πU (v ≫ π) sq.w.symm 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow v (LocalisedObject s₁ K)).comp φ₁ (v ≫ π) 0)
  simp only at hφU
  have PU : φU.IsPush := baseChangeAlong_etale π j φU φ₁ _ _ ⟨sq, DerivedArrowOver.cart_isCartesianOfDegree _ _, DerivedArrowOver.cart_isCartesianOfDegree _ _, hφU⟩ (boundedBelow_localisation s₁ hK) hφ₁
  rw [← hφU, asc φU (DerivedArrowOver.cartesianArrow j L₁) c (ef := v ≫ π) (fg := j) (efg := v ≫ π) sq.w.symm (by simp) (by simp)
    sq.w.symm] at H0
  exact (PU.bij j (v ≫ π) sq.w.symm 0 0 (add_zero 0) L₂).1 (H0.trans (DerivedArrowOver.comp_zero _ _ _).symm)
theorem fact {U X : SmallScheme₂} (j : U ⟶ X) [IsOpenImmersion j] {Z : Set X} (hZ : IsClosed Z) (hj : Set.range j = Zᶜ)
    {A B : D Λ X} (c : DerivedArrowOver (𝟙 X) 0 A B) (hc : (DerivedArrowOver.cartesianArrow j A).comp c j 0 = 0) :
    ∃ (P : D Λ X) (ρ : DerivedArrowOver (𝟙 X) 0 P B) (d : DerivedArrowOver (𝟙 X) 0 A P), IsRes Z ρ ∧ c = d.comp ρ (𝟙 X) 0 := by
  obtain ⟨J, P, R, hs, hr, -, -⟩ := exists_res_tri hZ B
  have hs' : IsSub (Set.range j)ᶜ R.a := by rw [hj, compl_compl]; exact hs
  have he := IsSub.isExt0 j hs' (DerivedArrowOver.cart_isCartesianOfDegree j B)
  have h0 : c.comp R.a (𝟙 X) 0 = 0 := by
    apply (DerivedArrowOver.IsExt0.bijective_cartesian_comp_of_ext0 he (IsPullback.id_horiz j).flip (DerivedArrowOver.cartesianArrow j A) (DerivedArrowOver.cart_isCartesianOfDegree j A) 0 j
      (Category.comp_id j)).1
    simp only [DerivedArrowOver.comp_zero]
    rw [← asc (DerivedArrowOver.cartesianArrow j A) c R.a (ef := j) (fg := 𝟙 X) (efg := j) (by simp) (by simp) (by simp) (by simp), hc,
      DerivedArrowOver.zero_comp]
  obtain ⟨y, hy⟩ := R.hom_pullback_exact_two (𝟙 X) 0 A c h0
  exact ⟨P, R.b, y, hr, hy.symm⟩
theorem step {U X : SmallScheme₂} (j : U ⟶ X) [IsOpenImmersion j] {Z F : Set X} (hZ : IsClosed Z) (hF : IsClosed F)
    (hj : Set.range j = Zᶜ) {P L L' : D Λ X} (hP : VanOn P Fᶜ) (ρ : DerivedArrowOver (𝟙 X) 0 P L) (c : DerivedArrowOver (𝟙 X) 0 L L')
    (hc : (DerivedArrowOver.cartesianArrow j L).comp c j 0 = 0) :
    ∃ (P'' : D Λ X) (ρ'' : DerivedArrowOver (𝟙 X) 0 P'' L') (d'' : DerivedArrowOver (𝟙 X) 0 P P''), VanOn P'' (F ∩ Z)ᶜ ∧
      ρ.comp c (𝟙 X) 0 = d''.comp ρ'' (𝟙 X) 0 := by
  obtain ⟨ρ', hρ'⟩ := cartesianArrow_naturality j ρ
  have h1 : (DerivedArrowOver.cartesianArrow j P).comp (ρ.comp c (𝟙 X) 0) j 0 = 0 := by
    rw [← asc (DerivedArrowOver.cartesianArrow j P) ρ c (ef := j) (fg := 𝟙 X) (efg := j) (by simp) (by simp) (by simp) (by simp), hρ',
      asc ρ' (DerivedArrowOver.cartesianArrow j L) c (ef := j) (fg := j) (efg := j) (by simp) (by simp) (by simp) (by simp), hc]
    exact DerivedArrowOver.comp_zero _ _ _
  obtain ⟨P', ρ₁, d', hρ₁, e₁⟩ := fact j hZ hj _ h1
  let Fo : X.Opens := ⟨Fᶜ, hF.isOpen_compl⟩
  have hFo : Set.range Fo.ι = Fᶜ := Scheme.Opens.range_ι Fo
  have hz : IsZero ((derivedEtalePullback Λ Fo.ι).obj P) := by
    refine hP.res_isZero _ fun w => ?_
    rw [← hFo]; exact ⟨w, rfl⟩
  have h2 : (DerivedArrowOver.cartesianArrow Fo.ι P).comp d' Fo.ι 0 = 0 := by
    rw [arrow_eq_zero_of_isZero_source hz (DerivedArrowOver.cartesianArrow Fo.ι P), DerivedArrowOver.zero_comp]
  obtain ⟨P'', ρ₂, d'', hρ₂, e₂⟩ := fact Fo.ι hF hFo _ h2
  refine ⟨P'', ρ₂.comp ρ₁ (𝟙 X) 0, d'', ?_, ?_⟩
  · intro x hx
    by_cases hxF : x.pt ∈ F
    · have hxZ : x.pt ∈ Zᶜ := fun h => hx ⟨hxF, h⟩
      exact res_isZero_src (hρ₂.2 x hxF) (hρ₁.1 x hxZ)
    · exact hρ₂.1 x hxF
  · rw [e₁, e₂, asc d'' ρ₂ ρ₁ (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (by simp) (by simp) (by simp) (by simp)]
end ZeroArrowFactorisation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
open MiddleDegreeVanishing ArrowVanishingMonotone ArrowVanishingExtension ZeroArrowFactorisation
variable {Λ : Type} [CommRing Λ]
namespace ArrowVanishingGluing
theorem arrowVanishes_of_cover {B X : SmallScheme₂} (π : B ⟶ X) (K : D Λ B) (W : Set X) (m : ℕ) (U : Fin m → X.Opens) (T : ℕ → Set B)
    (hK : Bdd K) (hW : IsClosed W) (hT : ∀ i, IsClosed (T i)) (hmono : Monotone T) (hcov : W ⊆ ⋃ i, (U i : Set X))
    (H : ∀ i : Fin m, ArrowVanishesOn (π ⁻¹ᵁ U i).ι π K W (T i) (T (i + 1))) : ArrowVanishes π K W (T 0) (T m) := by
  have cW : IsClosed (π ⁻¹' W) := hW.preimage π.base.hom.continuous
  let s : ℕ → ClosedPair B := fun k => ⟨π ⁻¹' W, T k, cW, hT k⟩
  have le : ∀ {a b : ℕ}, a ≤ b → (s a).ClosedPairMapsTo (𝟙 B) (s b) := fun hab => le_of subset_rfl (hmono hab)
  choose Lf φf hφf using fun k => push_ex π (boundedBelow_localisation (s k) hK)
  have hcex : ∀ k, ∃ c : DerivedArrowOver (𝟙 X) 0 (Lf k) (Lf (k + 1)),
      (φf k).comp c π 0 = (lo (le (Nat.le_succ k)) (DerivedArrowOver.id K)).comp (φf (k + 1)) π 0 :=
    fun k => ((hφf k).bij (𝟙 X) π (Category.comp_id π) 0 0 (add_zero 0) _).2 _
  choose c hc using hcex
  let C : ∀ k, DerivedArrowOver (𝟙 X) 0 (Lf 0) (Lf k) := fun k =>
    Nat.rec (motive := fun k => DerivedArrowOver (𝟙 X) 0 (Lf 0) (Lf k)) (DerivedArrowOver.id _) (fun k Ck => Ck.comp (c k) (𝟙 X) 0) k
  let F : ℕ → Set X := fun k => ⋂ (i : Fin m) (_ : (i : ℕ) < k), (U i : Set X)ᶜ
  have hFc : ∀ k, IsClosed (F k) := fun k =>
    isClosed_iInter fun i => isClosed_iInter fun _ => (U i).isOpen.isClosed_compl
  have claimA : ∀ k, k ≤ m → ∃ (P : D Λ X) (ρ : DerivedArrowOver (𝟙 X) 0 P (Lf k)) (d : DerivedArrowOver (𝟙 X) 0 (Lf 0) P),
      VanOn P (F k)ᶜ ∧ C k = d.comp ρ (𝟙 X) 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Lf 0, DerivedArrowOver.id _, DerivedArrowOver.id _, fun x hx => absurd ?_ hx, by simp [C]⟩
      simp [F]
    | succ k ih =>
      intro hk
      obtain ⟨P, ρ, d, hP, hC⟩ := ih (by omega)
      let i : Fin m := ⟨k, by omega⟩
      have hci : (DerivedArrowOver.cartesianArrow (U i).ι (Lf k)).comp (c k) (U i).ι 0 = 0 :=
        cartesianArrow_comp_eq_zero_of_arrowVanishesOn (π ⁻¹ᵁ U i).ι (U i).ι (π ∣_ U i) π (isPullback_morphismRestrict π (U i)).flip hK (H i) (s k)
          (s (k + 1)) (le (Nat.le_succ k)) rfl rfl rfl rfl (φf k) (hφf k) (φf (k + 1)) (hφf (k + 1)) (c k) (hc k)
      obtain ⟨P'', ρ'', d'', hP'', e⟩ := step (U i).ι (Z := (U i : Set X)ᶜ) (U i).isOpen.isClosed_compl (hFc k)
        (by rw [Scheme.Opens.range_ι, compl_compl]) hP ρ (c k) hci
      refine ⟨P'', ρ'', d.comp d'' (𝟙 X) 0, ?_, ?_⟩
      · intro x hx
        apply hP'' x
        rintro ⟨h1, h2⟩
        apply hx
        simp only [F, Set.mem_iInter] at h1 ⊢
        intro i' hi'
        by_cases hlt : (i' : ℕ) < k
        · exact h1 i' hlt
        · have : i' = i := Fin.ext (by simp [i]; omega)
          subst this
          exact h2
      · show (C k).comp (c k) (𝟙 X) 0 = _
        rw [hC, asc d ρ (c k) (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (by simp) (by simp) (by simp) (by simp), e,
          ← asc d d'' ρ'' (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (by simp) (by simp) (by simp) (by simp)]
  have claimB : ∀ k, (φf 0).comp (C k) π 0 = (lo (le (Nat.zero_le k)) (DerivedArrowOver.id K)).comp (φf k) π 0 := by
    intro k
    induction k with
    | zero =>
      show (φf 0).comp (DerivedArrowOver.id _) π 0 = _
      rw [lo_id (s 0) _ K]; simp
    | succ k ih =>
      show (φf 0).comp ((C k).comp (c k) (𝟙 X) 0) π 0 = _
      rw [← asc (φf 0) (C k) (c k) (ef := π) (fg := 𝟙 X) (efg := π) (by simp) (by simp) (by simp) (by simp), ih,
        asc (lo _ (DerivedArrowOver.id K)) (φf k) (c k) (ef := π) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp), hc k,
        ← asc (lo _ (DerivedArrowOver.id K)) (lo _ (DerivedArrowOver.id K)) (φf (k + 1)) (ef := 𝟙 B) (fg := π) (efg := π) (by simp) (by simp)
          (by simp) (by simp), lo_comp _ _ (le (Nat.zero_le (k + 1)))]
      simp only [DerivedArrowOver.id_comp]
  obtain ⟨P, ρ, d, hP, hC⟩ := claimA m le_rfl
  have hLm : VanOn (Lf m) Wᶜ := push_van_open π hW (φf m) (hφf m) (boundedBelow_localisation _ hK) (localisation_vanishes_compl (s m) K)
  have hFW : F m ⊆ Wᶜ := by
    intro x hx hxW
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hxW)
    simp only [F, Set.mem_iInter] at hx
    exact hx i i.2 hi
  have hρ : ρ = 0 := DerivedArrowOver.eq_zero_of_van ρ (hFc m) hP hLm (fun x hx => by simpa using hFW hx)
  have hz : (lo (le (Nat.zero_le m)) (DerivedArrowOver.id K)).comp (φf m) π 0 = 0 := by
    rw [← claimB m, hC, hρ]
    simp
  intro t₁ t₂ h e₁ e₂ e₃ e₄ L φ hφ
  obtain rfl : t₁ = s 0 := subsetPair_ext e₁ e₃
  obtain rfl : t₂ = s m := subsetPair_ext e₂ e₄
  obtain ⟨e, he⟩ := ((hφf m).bij (𝟙 X) π (Category.comp_id π) 0 0 (add_zero 0) L).2 φ
  simp only at he
  rw [← he, ← asc (lo h (DerivedArrowOver.id K)) (φf m) e (ef := π) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp), hz,
    DerivedArrowOver.zero_comp]
  exact DerivedArrowOver.comp_zero _ _ _
end ArrowVanishingGluing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
open MiddleDegreeVanishing ArrowVanishingMonotone
variable {Λ : Type} [CommRing Λ]
namespace ArrowTriangleComposition
theorem triangleArrow_comp {X Y Z : SmallScheme₂} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} (hfg : f ≫ g = fg) {K₁ K₂ K₃ : D Λ X}
    {L₁ L₂ L₃ : D Λ Y} {M₁ M₂ M₃ : D Λ Z} {T₁ : Tri K₁ K₂ K₃} {T₂ : Tri L₁ L₂ L₃} {T₃ : Tri M₁ M₂ M₃}
    {φ₁ : DerivedArrowOver f 0 K₁ L₁} {φ₂ : DerivedArrowOver f 0 K₂ L₂} {φ₃ : DerivedArrowOver f 0 K₃ L₃} {ψ₁ : DerivedArrowOver g 0 L₁ M₁} {ψ₂ : DerivedArrowOver g 0 L₂ M₂}
    {ψ₃ : DerivedArrowOver g 0 L₃ M₃} (A : Tri.Arr T₁ T₂ f φ₁ φ₂ φ₃) (B : Tri.Arr T₂ T₃ g ψ₁ ψ₂ ψ₃) :
    Tri.Arr T₁ T₃ fg (φ₁.comp ψ₁ fg 0 hfg) (φ₂.comp ψ₂ fg 0 hfg) (φ₃.comp ψ₃ fg 0 hfg) := by
  constructor
  · rw [← asc T₁.a φ₁ ψ₁ (ef := f) (fg := fg) (efg := fg) (by simp) hfg hfg (by simp), A.a,
      asc φ₂ T₂.a ψ₁ (ef := f) (fg := g) (efg := fg) (by simp) (by simp) hfg hfg, B.a,
      ← asc φ₂ ψ₂ T₃.a (ef := fg) (fg := g) (efg := fg) hfg (by simp) (by simp) hfg]
  · rw [← asc T₁.b φ₂ ψ₂ (ef := f) (fg := fg) (efg := fg) (by simp) hfg hfg (by simp), A.b,
      asc φ₃ T₂.b ψ₂ (ef := f) (fg := g) (efg := fg) (by simp) (by simp) hfg hfg, B.b,
      ← asc φ₃ ψ₃ T₃.b (ef := fg) (fg := g) (efg := fg) hfg (by simp) (by simp) hfg]
  · rw [← DerivedArrowOver.comp_assoc T₁.c φ₃ ψ₃ (ef := f) (fg := fg) (efg := fg) (a := 1) (b := 0) (c := 1) (by simp) hfg hfg
        (by norm_num) (by norm_num) (by norm_num), A.c,
      DerivedArrowOver.comp_assoc φ₁ T₂.c ψ₃ (ef := f) (fg := g) (efg := fg) (a := 1) (b := 1) (c := 1) (by simp) (by simp) hfg
        (by norm_num) (by norm_num) (by norm_num), B.c,
      ← DerivedArrowOver.comp_assoc φ₁ ψ₁ T₃.c (ef := fg) (fg := g) (efg := fg) (a := 0) (b := 1) (c := 1) hfg (by simp) (by simp)
        (by norm_num) (by norm_num) (by norm_num)]
theorem isZero_pullback_third_of_triangle {X S : SmallScheme₂} {K₁ K₂ K₃ : D Λ X} (R : Tri K₁ K₂ K₃) (x : S ⟶ X) (h₁ : IsZero ((derivedEtalePullback Λ x).obj K₁))
    (h₂ : IsZero ((derivedEtalePullback Λ x).obj K₂)) : IsZero ((derivedEtalePullback Λ x).obj K₃) := by
  obtain ⟨Rx, -⟩ := Tri.exists_pull (T' := R) x (DerivedArrowOver.cartesianArrow x K₁) (DerivedArrowOver.cartesianArrow x K₂) (DerivedArrowOver.cartesianArrow x K₃) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  exact res_isZero_src (Rx.isCartesianOfDegree_b_iff.2 h₁) ((derivedEtalePullback Λ (𝟙 S)).map_isZero h₂)
theorem isCart_third_of_triangle {X S : SmallScheme₂} {K₁ K₂ K₃ P₁ P₂ P₃ : D Λ X} {R : Tri K₁ K₂ K₃} {T : Tri P₁ P₂ P₃}
    {φ₁ : DerivedArrowOver (𝟙 X) 0 P₁ K₁} {φ₂ : DerivedArrowOver (𝟙 X) 0 P₂ K₂} {φ₃ : DerivedArrowOver (𝟙 X) 0 P₃ K₃} (A : Tri.Arr T R (𝟙 X) φ₁ φ₂ φ₃)
    (x : S ⟶ X) (h₁ : ((DerivedArrowOver.cartesianArrow x P₁).comp φ₁ x 0).IsCartesianOfDegree) (h₂ : ((DerivedArrowOver.cartesianArrow x P₂).comp φ₂ x 0).IsCartesianOfDegree) :
    ((DerivedArrowOver.cartesianArrow x P₃).comp φ₃ x 0).IsCartesianOfDegree := by
  obtain ⟨Tx, Ax⟩ := Tri.exists_pull (T' := T) x (DerivedArrowOver.cartesianArrow x P₁) (DerivedArrowOver.cartesianArrow x P₂) (DerivedArrowOver.cartesianArrow x P₃) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  exact (triangleArrow_comp (Category.comp_id x) Ax A).isCartesian_three_of_one_two h₁ h₂
theorem pre_id_set {X : SmallScheme₂} (F : Set X) : (𝟙 X : X ⟶ X) ⁻¹' F = F := by
  ext x; simp
theorem res_tri {X : SmallScheme₂} {F : Set X} (hF : IsClosed F) {K₁ K₂ K₃ P₁ P₂ P₃ : D Λ X} (R : Tri K₁ K₂ K₃)
    {ρ₁ : DerivedArrowOver (𝟙 X) 0 P₁ K₁} {ρ₂ : DerivedArrowOver (𝟙 X) 0 P₂ K₂} {ρ₃ : DerivedArrowOver (𝟙 X) 0 P₃ K₃} (h₁ : IsRes F ρ₁) (h₂ : IsRes F ρ₂)
    (h₃ : IsRes F ρ₃) {α : DerivedArrowOver (𝟙 X) 0 P₂ P₁} {β : DerivedArrowOver (𝟙 X) 0 P₃ P₂} (hα : α.comp ρ₁ (𝟙 X) 0 = ρ₂.comp R.a (𝟙 X) 0)
    (hβ : β.comp ρ₂ (𝟙 X) 0 = ρ₃.comp R.b (𝟙 X) 0) : ∃ T : Tri P₁ P₂ P₃, T.a = α ∧ T.b = β := by
  obtain ⟨C, TC, hTa⟩ := Tri.exists_cone α
  obtain ⟨γ, A⟩ := Tri.complete₃ (T := TC) (T' := R) ρ₁ ρ₂ (by rw [hTa]; exact hα)
  have hγ : IsRes F γ := ⟨fun x hx => isZero_pullback_third_of_triangle TC x.x (h₁.1 x hx) (h₂.1 x hx), fun x hx => isCart_third_of_triangle A x.x (h₁.2 x hx) (h₂.2 x hx)⟩
  obtain ⟨ψ, hψ, -⟩ := IsRes.lift (DerivedArrowOver.id K₃) h₃ hγ hF (by rw [pre_id_set])
  have h₃' : IsRes ((𝟙 X : X ⟶ X) ⁻¹' F) ρ₃ := by rw [pre_id_set]; exact h₃
  have hψc : ψ.IsCartesianOfDegree := IsRes.lift_isCartesianOfDegree (DerivedArrowOver.id K₃) h₃' hγ (DerivedArrowOver.id_isCartesianOfDegree _) hψ
  obtain ⟨T, AT⟩ := Tri.exists_pull (T' := TC) (𝟙 X) (DerivedArrowOver.id P₁) (DerivedArrowOver.id P₂) ψ (DerivedArrowOver.id_isCartesianOfDegree _) (DerivedArrowOver.id_isCartesianOfDegree _) hψc
  have ea : T.a = α := by
    have := AT.a
    simp only [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp] at this
    rw [this, hTa]
  refine ⟨T, ea, ?_⟩
  have eb : T.b = ψ.comp TC.b (𝟙 X) 0 := by
    have := AT.b
    simp only [DerivedArrowOver.comp_id] at this
    exact this
  obtain ⟨_, -, u⟩ := IsRes.lift R.b h₃ h₂ hF (by rw [pre_id_set])
  rw [eb, u (ψ.comp TC.b (𝟙 X) 0) ?_, u β hβ]
  show (ψ.comp TC.b (𝟙 X) 0).comp ρ₂ (𝟙 X) 0 = ρ₃.comp R.b (𝟙 X) 0
  rw [asc ψ TC.b ρ₂ (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (by simp) (by simp) (by simp) (by simp), A.b,
    ← asc ψ γ R.b (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (by simp) (by simp) (by simp) (by simp), hψ, DerivedArrowOver.comp_id]
theorem sub_tri {X : SmallScheme₂} {F : Set X} (hF : IsClosed F) {P₁ P₂ P₃ J₁ J₂ J₃ : D Λ X} (R : Tri P₁ P₂ P₃)
    {ι₁ : DerivedArrowOver (𝟙 X) 0 P₁ J₁} {ι₂ : DerivedArrowOver (𝟙 X) 0 P₂ J₂} {ι₃ : DerivedArrowOver (𝟙 X) 0 P₃ J₃} (h₁ : IsSub F ι₁) (h₂ : IsSub F ι₂)
    (h₃ : IsSub F ι₃) {α : DerivedArrowOver (𝟙 X) 0 J₂ J₁} {β : DerivedArrowOver (𝟙 X) 0 J₃ J₂} (hα : ι₂.comp α (𝟙 X) 0 = R.a.comp ι₁ (𝟙 X) 0)
    (hβ : ι₃.comp β (𝟙 X) 0 = R.b.comp ι₂ (𝟙 X) 0) : ∃ T : Tri J₁ J₂ J₃, T.a = α ∧ T.b = β := by
  obtain ⟨C, TC, hTa⟩ := Tri.exists_cone α
  obtain ⟨γ, A⟩ := Tri.complete₃ (T := R) (T' := TC) ι₁ ι₂ (by rw [hTa]; exact hα.symm)
  have hγ : IsSub F γ := ⟨fun x hx => isZero_pullback_third_of_triangle TC x.x (h₁.1 x hx) (h₂.1 x hx), fun x hx => isCart_third_of_triangle A x.x (h₁.2 x hx) (h₂.2 x hx)⟩
  obtain ⟨ψ, hψ, -⟩ := IsSub.lift (DerivedArrowOver.id P₃) hγ h₃ hF (by rw [pre_id_set])
  have hγ' : IsSub ((𝟙 X : X ⟶ X) ⁻¹' F) γ := by rw [pre_id_set]; exact hγ
  have hψc : ψ.IsCartesianOfDegree := IsSub.lift_isCartesianOfDegree (DerivedArrowOver.id P₃) hγ' h₃ (DerivedArrowOver.id_isCartesianOfDegree _) hψ
  obtain ⟨d, hdc, hψd, -⟩ := hψc.exists_inv 0 (add_zero 0)
  obtain ⟨T, AT⟩ := Tri.exists_pull (T' := TC) (𝟙 X) (DerivedArrowOver.id J₁) (DerivedArrowOver.id J₂) d (DerivedArrowOver.id_isCartesianOfDegree _) (DerivedArrowOver.id_isCartesianOfDegree _) hdc
  have ea : T.a = α := by
    have := AT.a
    simp only [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp] at this
    rw [this, hTa]
  refine ⟨T, ea, ?_⟩
  have eb : T.b = d.comp TC.b (𝟙 X) 0 := by
    have := AT.b
    simp only [DerivedArrowOver.comp_id] at this
    exact this
  obtain ⟨_, -, u⟩ := IsSub.lift R.b h₃ h₂ hF (by rw [pre_id_set])
  rw [eb, u (d.comp TC.b (𝟙 X) 0) ?_, u β hβ]
  show ι₃.comp (d.comp TC.b (𝟙 X) 0) (𝟙 X) 0 = R.b.comp ι₂ (𝟙 X) 0
  simp only [DerivedArrowOver.id_comp] at hψ
  rw [← hψ, asc γ ψ _ (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (by simp) (by simp) (by simp) (by simp),
    ← asc ψ d TC.b (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (by simp) (by simp) (by simp) (by simp), hψd, DerivedArrowOver.id_comp,
    A.b]
theorem exists_triangle_localisation {X : SmallScheme₂} (s : ClosedPair X) (h : s.ClosedPairMapsTo (𝟙 X) s) {K₁ K₂ K₃ : D Λ X} (R : Tri K₁ K₂ K₃) :
    ∃ T : Tri (LocalisedObject s K₁) (LocalisedObject s K₂) (LocalisedObject s K₃), T.a = lo h R.a ∧ T.b = lo h R.b := by
  obtain ⟨ψa, ha₁, ha₂⟩ := lo_spec h R.a
  obtain ⟨ψb, hb₁, hb₂⟩ := lo_spec h R.b
  obtain ⟨TP, hTa, hTb⟩ := res_tri s.cT R (lc s K₁).hρ (lc s K₂).hρ (lc s K₃).hρ ha₁ hb₁
  exact sub_tri s.cT' TP (lc s K₁).hι (lc s K₂).hι (lc s K₃).hι (by rw [hTa]; exact ha₂) (by rw [hTb]; exact hb₂)
end ArrowTriangleComposition
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
open MiddleDegreeVanishing ArrowVanishingMonotone ArrowVanishingExtension ZeroArrowFactorisation ArrowTriangleComposition
variable {Λ : Type} [CommRing Λ]
namespace ArrowVanishingDevissage
theorem arrowVanishesOn_of_subset_of_subset {V B X : SmallScheme₂} (v : V ⟶ B) [IsOpenImmersion v] (π : B ⟶ X) (U : X.Opens) {K₁ K₂ K₃ : D Λ B}
    (W : Set X) (T₀ T₁ T₂ : Set B) (R : Tri K₁ K₂ K₃) (hK₁ : Bdd K₁) (hK₃ : Bdd K₃)
    (hv : Set.range v = π ⁻¹' (U : Set X)) (hW : IsClosed W) (h₀ : IsClosed T₀) (h₁ : IsClosed T₁) (h₂ : IsClosed T₂)
    (s₀₁ : T₀ ⊆ T₁) (s₁₂ : T₁ ⊆ T₂) (H₃ : ArrowVanishesOn v π K₃ W T₁ T₂) (H₁ : ArrowVanishesOn v π K₁ W T₀ T₁) :
    ArrowVanishesOn v π K₂ W T₀ T₂ := by
  have hK₂ : Bdd K₂ := R.bdd₂ hK₁ hK₃
  have hs : Set.range (v ≫ π) ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    have : v x ∈ π ⁻¹' (U : Set X) := hv ▸ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]; simpa using this
  let πU : V ⟶ U := IsOpenImmersion.lift U.ι (v ≫ π) hs
  have sq : IsPullback v πU π U.ι := by
    refine (IsOpenImmersion.isPullback πU v U.ι π (IsOpenImmersion.lift_fac _ _ _).symm ?_).flip
    ext1
    simp only [Scheme.Hom.coe_opensRange, Scheme.Hom.coe_preimage, Scheme.Opens.range_ι]
    rw [hv]
  have cW : IsClosed (π ⁻¹' W) := hW.preimage π.base.hom.continuous
  let q₀ : ClosedPair B := ⟨π ⁻¹' W, T₀, cW, h₀⟩
  let q₁ : ClosedPair B := ⟨π ⁻¹' W, T₁, cW, h₁⟩
  let q₂ : ClosedPair B := ⟨π ⁻¹' W, T₂, cW, h₂⟩
  have l₀₁ : q₀.ClosedPairMapsTo (𝟙 B) q₁ := le_of subset_rfl s₀₁
  have l₁₂ : q₁.ClosedPairMapsTo (𝟙 B) q₂ := le_of subset_rfl s₁₂
  have l₀₂ : q₀.ClosedPairMapsTo (𝟙 B) q₂ := le_of subset_rfl (s₀₁.trans s₁₂)
  have r₀ := le_refl' q₀
  have r₁ := le_refl' q₁
  have r₂ := le_refl' q₂
  obtain ⟨TO, hTa, hTb⟩ := exists_triangle_localisation q₁ r₁ R
  obtain ⟨L₁₁, L₂₁, L₃₁, T', φ₁₁, φ₂₁, φ₃₁, A, hφ₁₁, hφ₂₁, hφ₃₁⟩ :=
    Tri.exists_push TO π (boundedBelow_localisation q₁ hK₁) (boundedBelow_localisation q₁ hK₂)
  obtain ⟨L₁₀, φ₁₀, hφ₁₀⟩ := push_ex π (boundedBelow_localisation q₀ hK₁)
  obtain ⟨L₂₀, φ₂₀, hφ₂₀⟩ := push_ex π (boundedBelow_localisation q₀ hK₂)
  obtain ⟨L₂₂, φ₂₂, hφ₂₂⟩ := push_ex π (boundedBelow_localisation q₂ hK₂)
  obtain ⟨L₃₂, φ₃₂, hφ₃₂⟩ := push_ex π (boundedBelow_localisation q₂ hK₃)
  obtain ⟨c1, hc1⟩ := (hφ₁₀.bij (𝟙 X) π (Category.comp_id π) 0 0 (add_zero 0) _).2 ((lo l₀₁ (DerivedArrowOver.id K₁)).comp φ₁₁ π 0)
  obtain ⟨c3, hc3⟩ := (hφ₃₁.bij (𝟙 X) π (Category.comp_id π) 0 0 (add_zero 0) _).2 ((lo l₁₂ (DerivedArrowOver.id K₃)).comp φ₃₂ π 0)
  obtain ⟨ca, hca⟩ := (hφ₂₀.bij (𝟙 X) π (Category.comp_id π) 0 0 (add_zero 0) _).2 ((lo l₀₁ (DerivedArrowOver.id K₂)).comp φ₂₁ π 0)
  obtain ⟨cb, hcb⟩ := (hφ₂₁.bij (𝟙 X) π (Category.comp_id π) 0 0 (add_zero 0) _).2 ((lo l₁₂ (DerivedArrowOver.id K₂)).comp φ₂₂ π 0)
  obtain ⟨A0, hA0⟩ := (hφ₂₀.bij (𝟙 X) π (Category.comp_id π) 0 0 (add_zero 0) _).2 ((lo r₀ R.a).comp φ₁₀ π 0)
  obtain ⟨B2, hB2⟩ := (hφ₃₂.bij (𝟙 X) π (Category.comp_id π) 0 0 (add_zero 0) _).2 ((lo r₂ R.b).comp φ₂₂ π 0)
  simp only at hc1 hc3 hca hcb hA0 hB2
  have hz3 : (DerivedArrowOver.cartesianArrow U.ι L₃₁).comp c3 U.ι 0 = 0 :=
    cartesianArrow_comp_eq_zero_of_arrowVanishesOn v U.ι πU π sq hK₃ H₃ q₁ q₂ l₁₂ rfl rfl rfl rfl φ₃₁ hφ₃₁ φ₃₂ hφ₃₂ c3 hc3
  have hz1 : (DerivedArrowOver.cartesianArrow U.ι L₁₀).comp c1 U.ι 0 = 0 :=
    cartesianArrow_comp_eq_zero_of_arrowVanishesOn v U.ι πU π sq hK₁ H₁ q₀ q₁ l₀₁ rfl rfl rfl rfl φ₁₀ hφ₁₀ φ₁₁ hφ₁₁ c1 hc1
  have N1 : T'.b.comp cb (𝟙 X) 0 = c3.comp B2 (𝟙 X) 0 := by
    apply (hφ₃₁.bij (𝟙 X) π (Category.comp_id π) 0 0 (add_zero 0) _).1
    show φ₃₁.comp (T'.b.comp cb (𝟙 X) 0) π 0 = φ₃₁.comp (c3.comp B2 (𝟙 X) 0) π 0
    rw [← asc φ₃₁ T'.b cb (ef := π) (fg := 𝟙 X) (efg := π) (by simp) (by simp) (by simp) (by simp), ← A.b,
      asc TO.b φ₂₁ cb (ef := π) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp), hcb,
      ← asc TO.b (lo l₁₂ (DerivedArrowOver.id K₂)) φ₂₂ (ef := 𝟙 B) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp), hTb, lo_comp r₁ l₁₂ l₁₂,
      ← asc φ₃₁ c3 B2 (ef := π) (fg := 𝟙 X) (efg := π) (by simp) (by simp) (by simp) (by simp), hc3,
      asc (lo l₁₂ (DerivedArrowOver.id K₃)) φ₃₂ B2 (ef := π) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp), hB2,
      ← asc (lo l₁₂ (DerivedArrowOver.id K₃)) (lo r₂ R.b) φ₂₂ (ef := 𝟙 B) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp), lo_comp l₁₂ r₂ l₁₂]
    simp only [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
  have N2 : ca.comp T'.a (𝟙 X) 0 = A0.comp c1 (𝟙 X) 0 := by
    apply (hφ₂₀.bij (𝟙 X) π (Category.comp_id π) 0 0 (add_zero 0) _).1
    show φ₂₀.comp (ca.comp T'.a (𝟙 X) 0) π 0 = φ₂₀.comp (A0.comp c1 (𝟙 X) 0) π 0
    rw [← asc φ₂₀ ca T'.a (ef := π) (fg := 𝟙 X) (efg := π) (by simp) (by simp) (by simp) (by simp), hca,
      asc (lo l₀₁ (DerivedArrowOver.id K₂)) φ₂₁ T'.a (ef := π) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp), ← A.a,
      ← asc (lo l₀₁ (DerivedArrowOver.id K₂)) TO.a φ₁₁ (ef := 𝟙 B) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp), hTa, lo_comp l₀₁ r₁ l₀₁,
      ← asc φ₂₀ A0 c1 (ef := π) (fg := 𝟙 X) (efg := π) (by simp) (by simp) (by simp) (by simp), hA0,
      asc (lo r₀ R.a) φ₁₀ c1 (ef := π) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp), hc1,
      ← asc (lo r₀ R.a) (lo l₀₁ (DerivedArrowOver.id K₁)) φ₁₁ (ef := 𝟙 B) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp), lo_comp r₀ l₀₁ l₀₁]
    simp only [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
  have hC : φ₂₀.comp (ca.comp cb (𝟙 X) 0) π 0 = (lo l₀₂ (DerivedArrowOver.id K₂)).comp φ₂₂ π 0 := by
    rw [← asc φ₂₀ ca cb (ef := π) (fg := 𝟙 X) (efg := π) (by simp) (by simp) (by simp) (by simp), hca,
      asc (lo l₀₁ (DerivedArrowOver.id K₂)) φ₂₁ cb (ef := π) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp), hcb,
      ← asc (lo l₀₁ (DerivedArrowOver.id K₂)) (lo l₁₂ (DerivedArrowOver.id K₂)) φ₂₂ (ef := 𝟙 B) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp),
      lo_comp l₀₁ l₁₂ l₀₂, DerivedArrowOver.id_comp]
  obtain ⟨TU, AU⟩ := Tri.exists_pull (T' := T') U.ι (DerivedArrowOver.cartesianArrow U.ι L₁₁) (DerivedArrowOver.cartesianArrow U.ι L₂₁) (DerivedArrowOver.cartesianArrow U.ι L₃₁)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hf : TU.b.comp ((DerivedArrowOver.cartesianArrow U.ι L₂₁).comp cb U.ι 0) U.ι 0 = 0 := by
    rw [← asc TU.b (DerivedArrowOver.cartesianArrow U.ι L₂₁) cb (ef := U.ι) (fg := U.ι) (efg := U.ι) (by simp) (by simp) (by simp) (by simp), AU.b,
      asc (DerivedArrowOver.cartesianArrow U.ι L₃₁) T'.b cb (ef := U.ι) (fg := 𝟙 X) (efg := U.ι) (by simp) (by simp) (by simp) (by simp), N1,
      ← asc (DerivedArrowOver.cartesianArrow U.ι L₃₁) c3 B2 (ef := U.ι) (fg := 𝟙 X) (efg := U.ι) (by simp) (by simp) (by simp) (by simp), hz3, DerivedArrowOver.zero_comp]
  obtain ⟨y, hy⟩ := TU.ex₂ 0 L₂₂ _ hf
  obtain ⟨ga, hga⟩ := cartesianArrow_naturality U.ι ca
  obtain ⟨a0', ha0'⟩ := cartesianArrow_naturality U.ι A0
  have hgT : ga.comp TU.a (𝟙 _) 0 = 0 := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree U.ι L₁₁).bij (𝟙 _) U.ι (Category.id_comp _) 0 0 (add_zero 0) _).1
    show (ga.comp TU.a (𝟙 _) 0).comp (DerivedArrowOver.cartesianArrow U.ι L₁₁) U.ι 0 = (0 : DerivedArrowOver (𝟙 _) 0 _ _).comp (DerivedArrowOver.cartesianArrow U.ι L₁₁) U.ι 0
    rw [DerivedArrowOver.zero_comp, asc ga TU.a (DerivedArrowOver.cartesianArrow U.ι L₁₁) (ef := 𝟙 _) (fg := U.ι) (efg := U.ι) (by simp) (by simp) (by simp) (by simp), AU.a,
      ← asc ga (DerivedArrowOver.cartesianArrow U.ι L₂₁) T'.a (ef := U.ι) (fg := U.ι) (efg := U.ι) (by simp) (by simp) (by simp) (by simp), ← hga,
      asc (DerivedArrowOver.cartesianArrow U.ι L₂₀) ca T'.a (ef := U.ι) (fg := 𝟙 X) (efg := U.ι) (by simp) (by simp) (by simp) (by simp), N2,
      ← asc (DerivedArrowOver.cartesianArrow U.ι L₂₀) A0 c1 (ef := U.ι) (fg := 𝟙 X) (efg := U.ι) (by simp) (by simp) (by simp) (by simp), ha0',
      asc a0' (DerivedArrowOver.cartesianArrow U.ι L₁₀) c1 (ef := U.ι) (fg := U.ι) (efg := U.ι) (by simp) (by simp) (by simp) (by simp), hz1]
    exact DerivedArrowOver.comp_zero _ _ _
  have hmain : (DerivedArrowOver.cartesianArrow U.ι L₂₀).comp (ca.comp cb (𝟙 X) 0) U.ι 0 = 0 := by
    rw [← asc (DerivedArrowOver.cartesianArrow U.ι L₂₀) ca cb (ef := U.ι) (fg := 𝟙 X) (efg := U.ι) (by simp) (by simp) (by simp) (by simp), hga,
      asc ga (DerivedArrowOver.cartesianArrow U.ι L₂₁) cb (ef := U.ι) (fg := U.ι) (efg := U.ι) (by simp) (by simp) (by simp) (by simp), ← hy,
      ← asc ga TU.a y (ef := 𝟙 _) (fg := U.ι) (efg := U.ι) (by simp) (by simp) (by simp) (by simp), hgT, DerivedArrowOver.zero_comp]
  intro t₁ t₂ h e₁ e₂ e₃ e₄ L φ hφ
  obtain rfl : t₁ = q₀ := subsetPair_ext e₁ e₃
  obtain rfl : t₂ = q₂ := subsetPair_ext e₂ e₄
  obtain ⟨e, he⟩ := (hφ₂₂.bij (𝟙 X) π (Category.comp_id π) 0 0 (add_zero 0) L).2 φ
  simp only at he
  obtain ⟨φU, hφU⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree U.ι L₂₀).bij πU (v ≫ π) sq.w.symm 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow v (LocalisedObject q₀ K₂)).comp φ₂₀ (v ≫ π) 0)
  simp only at hφU
  rw [← he, ← asc (lo h (DerivedArrowOver.id K₂)) φ₂₂ e (ef := π) (fg := π) (efg := π) (by simp) (by simp) (by simp) (by simp), ← hC,
    asc φ₂₀ (ca.comp cb (𝟙 X) 0) e (ef := π) (fg := 𝟙 X) (efg := π) (by simp) (by simp) (by simp) (by simp),
    ← asc (DerivedArrowOver.cartesianArrow v (LocalisedObject q₀ K₂)) φ₂₀ _ (ef := v ≫ π) (fg := π) (efg := v ≫ π) (by simp) (by simp) (by simp) (by simp), ← hφU,
    asc φU (DerivedArrowOver.cartesianArrow U.ι L₂₀) _ (ef := v ≫ π) (fg := U.ι) (efg := v ≫ π) sq.w.symm (by simp) (by simp) sq.w.symm,
    ← asc (DerivedArrowOver.cartesianArrow U.ι L₂₀) (ca.comp cb (𝟙 X) 0) e (ef := U.ι) (fg := 𝟙 X) (efg := U.ι) (by simp) (by simp) (by simp) (by simp), hmain, DerivedArrowOver.zero_comp]
  exact DerivedArrowOver.comp_zero _ _ _
end ArrowVanishingDevissage
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
theorem dieApi (Λ : Type) [CommRing Λ] : ArrowVanishingFormalProperties Λ where
  mono := ArrowVanishingMonotone.arrowVanishesOn_mono
  dom := ArrowVanishingFromPullback.arrowVanishesOn_of_pullback
  on := ArrowVanishingOnOpen.arrowVanishesOn_of_arrowVanishes_preimage
  ext := ArrowVanishingExtension.arrowVanishes_of_arrowVanishesOn_compl
  comp := ArrowVanishingMonotone.arrowVanishes_comp
  glue := ArrowVanishingGluing.arrowVanishes_of_cover
  dev := ArrowVanishingDevissage.arrowVanishesOn_of_subset_of_subset
  iso := ArrowVanishingMonotone.arrowVanishesOn_of_isCartesian
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [Field Λ] (l : ℕ)
def AffineSpecialFibreProperties : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ ⦃X : SmallScheme₂⦄ [IsAffine X] (f : X ⟶ Sp O) [LocallyOfFiniteType f] (Φ : Fib O K f),
    IsQuasiCompactSeparated Φ.S ∧ IsNoetherian Φ.S ∧ LocallyOfFiniteType Φ.fS ∧ (l : ResidueField O) ≠ 0
def NearbyCupProductBaseChange : Prop := ∀ (T : DerivedTensorData Λ) ⦃G X S B : SmallScheme₂⦄ [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated S] [IsQuasiCompactSeparated B] (g : G ⟶ X) (i : S ⟶ X) (π : B ⟶ X) (g' : G ⟶ B),
  UniversalPushforwardBaseChange Λ π → ∀ (hg : g' ≫ π = g) (x : NP T g i (T.un (done Λ G))) ⦃K' : D Λ B⦄ (φ : DerivedArrowOver g' 0 (done Λ G) K'), φ.IsPush →
  ∃ (Bs : SmallScheme₂) (q : Bs ⟶ B) (p : Bs ⟶ S) (sq : IsPullback q p π i)
    (π' : DerivedArrowOver (𝟙 Bs) 0 ((derivedEtalePullback Λ q).obj K') (T.ten ((derivedEtalePullback Λ q).obj K') ((derivedEtalePullback Λ q).obj K')))
    (ψo : DerivedArrowOver p 0 ((derivedEtalePullback Λ q).obj K') x.o.B₀) (ψe : DerivedArrowOver p 0 ((derivedEtalePullback Λ q).obj K') x.e.B₀)
    (ψb : DerivedArrowOver p 0 ((derivedEtalePullback Λ q).obj K') x.b.B₀), ψo.IsPush ∧ ψe.IsPush ∧ ψb.IsPush ∧
    π'.comp (T.tn ψe ψb) p 0 = ψo.comp x.π₀ p 0 ∧
    ∀ κB : DerivedArrowOver π 0 K' x.b.B₁, φ.comp κB g 0 hg = x.b.φ →
      ψb.comp x.b.χ (q ≫ π) 0 sq.w.symm = (DerivedArrowOver.cartesianArrow q K').comp κB (q ≫ π) 0
def PushforwardVanishesOn : Prop := ∀ ⦃Y' Y : SmallScheme₂⦄ [IsQuasiCompactSeparated Y] (p : Y' ⟶ Y), UniversalPushforwardBaseChange Λ p → ∀ (T : Set Y) ⦃A : D Λ Y'⦄ ⦃Q : D Λ Y⦄
  (ψ : DerivedArrowOver p 0 A Q), ψ.IsPush → Bdd A → VanOn A (p ⁻¹' T) → VanOn Q T
def PushforwardCartesianAt : Prop := ∀ ⦃Y' Y : SmallScheme₂⦄ [IsQuasiCompactSeparated Y] (p : Y' ⟶ Y), UniversalPushforwardBaseChange Λ p → ∀ (T : Set Y) ⦃A₁ A₂ : D Λ Y'⦄ ⦃Q₁ Q₂ : D Λ Y⦄
  (ψ₁ : DerivedArrowOver p 0 A₁ Q₁) (ψ₂ : DerivedArrowOver p 0 A₂ Q₂) (c : DerivedArrowOver (𝟙 Y') 0 A₁ A₂) (d : DerivedArrowOver (𝟙 Y) 0 Q₁ Q₂), ψ₁.IsPush → ψ₂.IsPush →
  Bdd A₁ → Bdd A₂ → ψ₁.comp d p 0 = c.comp ψ₂ p 0 →
  (∀ y : GPt Y', p y.pt ∈ T → ((DerivedArrowOver.cartesianArrow y.x A₁).comp c y.x 0).IsCartesianOfDegree) →
  ∀ x : GPt Y, x.pt ∈ T → ((DerivedArrowOver.cartesianArrow x.x Q₁).comp d x.x 0).IsCartesianOfDegree
def SupportedTargetArrowInjective : Prop := ∀ ⦃X : SmallScheme₂⦄ (T : Set X), IsClosed T → ∀ ⦃M L L' : D Λ X⦄ (d : DerivedArrowOver (𝟙 X) 0 L L'), VanOn M Tᶜ →
  (∀ x : GPt X, x.pt ∈ T → ((DerivedArrowOver.cartesianArrow x.x L).comp d x.x 0).IsCartesianOfDegree) →
  ∀ n : ℤ, Function.Injective fun z : DerivedArrowOver (𝟙 X) n M L => z.comp d (𝟙 X) n
def ZerosInSpecialFibre : Prop := ForallTraits l fun O K _ _ _ _ => ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp O) (Φ : Fib O K f) (σ : Γ(X, ⊤)) (t₀ : O), t₀ ≠ 0 →
  σ ∣ globalConstant f t₀ → SectionZeroSet σ ⊆ Set.range Φ.i
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def AffineModelVanishingStep (N : ModuleCat.{0} Λ) : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (ν : TraitValuation O) (U : IntegralModel₂ O K) [IsAffine U.M] (n : ℕ) [SmoothOfRelativeDimension n U.fG] (σ : Γ(U.M, ⊤)) (t₀ : O),
  t₀ ≠ 0 → σ ∣ globalConstant U.f t₀ → ∀ e₁ : ℚ, 0 < e₁ → ∃ e₂ : ℚ, 0 < e₂ ∧ e₂ ≤ e₁ ∧
  ∀ (μ : ModelModification Λ U) [Flat μ.B.f] (e : ℚ) (t₁ t₂ : O), 0 < e → e ≤ e₂ → t₁ ≠ 0 → t₂ ≠ 0 → ν.v t₁ = e₁ → ν.v t₂ = e →
  LocallyDvdComparable μ.B.f (μ.a.appTop σ) t₁ → LocallyDvdComparable μ.B.f (μ.a.appTop σ) t₂ → ∀ (T₁ T₂ : Set μ.B.M),
  μ.Rep T₁ {y | (e₁ : ℝ) < ν.v (y.ev (W := ⊤) (by simp) σ)} → μ.Rep T₂ {y | (e : ℝ) < ν.v (y.ev (W := ⊤) (by simp) σ)} →
  ∀ ⦃K' : D Λ μ.B.M⦄ (φ : DerivedArrowOver μ.B.g 0 (cN N μ.B.G) K'), φ.IsPush → ArrowVanishes μ.a K' (SectionZeroSet σ) T₁ T₂
def ModelRestrictionToOpen (N : ModuleCat.{0} Λ) : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (A : IntegralModel₂ O K) (μ : ModelModification Λ A) (V : μ.B.M.Opens) (U : IntegralModel₂ O K) (e : U.M ≅ V) (_he : e.hom ≫ V.ι ≫ μ.B.f = U.f),
  (∀ n : ℕ, SmoothOfRelativeDimension n A.fG → SmoothOfRelativeDimension n U.fG) ∧
  ∀ (μ' : ModelModification Λ A) (o : μ'.Over μ), ∃ (μV : ModelModification Λ U) (e' : μV.B.M ≅ (o.r ⁻¹ᵁ V)),
    e'.hom ≫ (o.r ⁻¹ᵁ V).ι ≫ μ'.B.f = μV.B.f ∧ μV.a ≫ e.hom = e'.hom ≫ (o.r ∣_ V) ∧
    (Flat μ'.B.f → Flat μV.B.f) ∧
    (∀ (T : Set μ'.B.M) (S : Set A.Pt), μ'.Rep T S →
      μV.Rep ((e'.hom ≫ (o.r ⁻¹ᵁ V).ι).base ⁻¹' T) {y | ∃ x : μ.B.Pt, x.1 = y.1 ≫ e.hom ≫ V.ι ∧ x.map μ.a μ.ov ∈ S}) ∧
    ∀ ⦃K' : D Λ μ'.B.M⦄ (φ : DerivedArrowOver μ'.B.g 0 (cN N μ'.B.G) K'), φ.IsPush →
      ∃ (K'' : D Λ μV.B.M) (φ' : DerivedArrowOver μV.B.g 0 (cN N μV.B.G) K'') (χ : DerivedArrowOver (e'.hom ≫ (o.r ⁻¹ᵁ V).ι) 0 K'' K'),
        φ'.IsPush ∧ χ.IsCartesianOfDegree
end NearbyCycles
end
end
