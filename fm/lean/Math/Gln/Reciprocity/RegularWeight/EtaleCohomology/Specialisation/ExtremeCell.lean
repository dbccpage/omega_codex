import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.Defs
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.Statements
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.PairingsBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.SkyscraperProducts
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianBounds
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ArrowCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.Existence
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.FieldExtensionLimit
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
def BijectiveSpecialisationModPrime (p : ℕ) : ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (n : ℕ), SmoothAmbientOverTrait O K n → Prop :=
  fun _ _ _ _ _ _ _ A => ∀ b : ℤ, Function.Bijective (puL (ZMod p) A.i b)
def SpreadingOut₃ (Φ : ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (n : ℕ), SmoothAmbientOverTrait O K n → Prop) : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (ψ : R →+* AlgebraicClosure ℚ),
  Function.Injective ψ → ∀ ⦃X U : SmallScheme₂⦄ (f : X ⟶ Sp R), IsProj f → ∀ (j : U ⟶ X) [IsOpenImmersion j] (n : ℕ)
  [SmoothOfRelativeDimension n (j ≫ f)], ∃ r : R, r ≠ 0 ∧
  ∀ (𝒪 : ValuationSubring (AlgebraicClosure ℚ)) [Trait 𝒪 (AlgebraicClosure ℚ)] (ρ : R →+* 𝒪), 𝒪.subtype.comp ρ = ψ →
  IsUnit (ρ r) → ∀ (A : SmoothAmbientOverTrait 𝒪 (AlgebraicClosure ℚ) n) (a : A.X ⟶ U), IsPullback a A.f (j ≫ f) (specMapOfRingHom₂ ρ) → Φ _ _ n A
def SpreadPhi : Prop := ∀ p : ℕ, p.Prime → SpreadingOut₃ (BijectiveSpecialisationModPrime p)
def SpecialisationAtGaloisLevel : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (n p k : ℕ) (A₀ A : SmoothAmbientOverTrait O K n)
  (πA : A.X ⟶ A₀.X) [IsFinite πA] [Etale πA] [Surjective πA] (X₀ X : SmallScheme₂) (π : X ⟶ X₀) (a₀ : A₀.X ⟶ X₀) (a : A.X ⟶ X)
  (Δ : Type) [Group Δ] [Finite Δ] (σ : Δ → (X ⟶ X)), p.Prime → IsPGroup p Δ → UniformisedCompactification.IsGal π σ → IsPullback a πA π a₀ →
  πA ≫ A₀.f = A.f → IsUnit (p : O) → BijectiveSpecialisationModPrime p O K n A₀ → 0 < k → ∀ b : ℤ, Function.Bijective (puL (ZMod (p ^ k)) A.i b)
def SpecialisationForSmoothModel : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (n : ℕ) (Λ : Type) [CommRing Λ]
  (A : SmoothAmbientOverTrait O K n) (M : IntegralModel₂ O K) (e : M.M ≅ A.X), e.hom ≫ A.f = M.f → (∀ b : ℤ, Function.Bijective (puL Λ A.i b)) → SpecialFibreRestrictionInjective Λ M
def ExtRot (l : ℕ) : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (Λ : Type) [CommRing Λ] (k : ℕ) [Coef Λ l k] (n : ℕ)
  (A' A : IntegralModel₂ O K) (γ : ModelCorrespondence A' A) (Y' : A'.M.Opens) (Y : A.M.Opens), A'.QP → A.QP →
  (∀ y' y, γ.Rel y' y → (y'.red.pt ∈ Y' ↔ y.red.pt ∈ Y)) →
  (∀ x : A.SpecialFibrePoints₂, x.pt ∈ Y → ∃! z : γ.C.SpecialFibrePoints₂, z.map γ.c₂ γ.o₂ = x) →
  (∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ Y' → ∃! z : γ.C.SpecialFibrePoints₂, z.map γ.c₁ γ.o₁ = x') →
  (ExtensionByZeroVanishingBelow Λ n A' Y' ↔ ExtensionByZeroVanishingBelow Λ n A Y)
def ExtFin : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (n p k : ℕ)
  (Z₀ Z Y₀ : SmallScheme₂) (U₀ : Z₀.Opens) (π₀ : Y₀ ⟶ U₀.toScheme) [IsFinite π₀] [Etale π₀] (πs : Z ⟶ Z₀) [IsFinite πs] [Etale πs]
  [Surjective πs] (X₀ X : SmallScheme₂) (π : X ⟶ X₀) (a₀ : Z₀ ⟶ X₀) (a : Z ⟶ X) (Δ : Type) [Group Δ] [Finite Δ] (σ : Δ → (X ⟶ X)),
  p.Prime → IsPGroup p Δ → UniformisedCompactification.IsGal π σ → IsPullback a πs π a₀ → 0 < k → IsUnit (p : O) → IsQuasiCompactSeparated Z₀ →
  ∀ (h₀ : Z₀ ⟶ Sp (ResidueField O)) [LocallyOfFiniteType h₀],
  UnitaryCusps.VanPush p n U₀ π₀ → ∀ (A : IntegralModel₂ O K) (Y : A.M.Opens) (As : SmallScheme₂) (i : As ⟶ A.M) (fs : As ⟶ Sp (ResidueField O)),
  IsPullback i fs A.f (specMapOfRingHom₂ (residue O)) → ∀ (g : As ⟶ Z) [IsProper g], UniversalPushforwardBaseChange (ZMod (p ^ k)) g → g ≫ πs ≫ h₀ = fs →
  ∀ (m : (i ⁻¹ᵁ Y).toScheme ⟶ Y₀) [IsProper m], m ≫ π₀ ≫ U₀.ι = (i ⁻¹ᵁ Y).ι ≫ g ≫ πs →
  (∀ (y₀ : Sp (ResidueField O) ⟶ Y₀) (z : Sp (ResidueField O) ⟶ Z), y₀ ≫ π₀ ≫ U₀.ι = z ≫ πs →
    ∃! v : Sp (ResidueField O) ⟶ (i ⁻¹ᵁ Y).toScheme, v ≫ m = y₀ ∧ v ≫ (i ⁻¹ᵁ Y).ι ≫ g = z) →
  ExtensionByZeroVanishingBelow (ZMod (p ^ k)) n A Y
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality MiddleDegreeVanishing
noncomputable section
namespace NearbyCycles
namespace CartesianChainBoundedness
variable {Λ : Type} [Field Λ]
theorem exists_cartesian_at_point {B : SmallScheme₂} (y : GPt B) {K P : D Λ B} (ρ : DerivedArrowOver (𝟙 B) 0 P K) (hc : ((DerivedArrowOver.cartesianArrow y.x P).comp ρ y.x 0).IsCartesianOfDegree) :
    ∃ β : DerivedArrowOver (𝟙 (Sp y.Ω)) 0 ((derivedEtalePullback Λ y.x).obj P) ((derivedEtalePullback Λ y.x).obj K), β.IsCartesianOfDegree ∧
      (DerivedArrowOver.cartesianArrow y.x P).comp ρ y.x 0 = β.comp (DerivedArrowOver.cartesianArrow y.x K) y.x 0 := by
  obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree y.x K).bij (𝟙 _) y.x (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow y.x P).comp ρ y.x 0)
  simp only at hβ
  exact ⟨β, DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hβ ▸ hc) (DerivedArrowOver.cart_isCartesianOfDegree _ _), hβ.symm⟩
theorem isCartesian_at_point_of_comp_eq {B : SmallScheme₂} (y : GPt B) {K P J J' : D Λ B} (ι₂ : DerivedArrowOver (𝟙 B) 0 P J) (r : DerivedArrowOver (𝟙 B) 0 J J')
    (ρ₂ : DerivedArrowOver (𝟙 B) 0 P K) (ι : DerivedArrowOver (𝟙 B) 0 K J') (hr : ι₂.comp r (𝟙 B) 0 = ρ₂.comp ι (𝟙 B) 0)
    (h₁ : ((DerivedArrowOver.cartesianArrow y.x P).comp ι₂ y.x 0).IsCartesianOfDegree) (h₂ : ((DerivedArrowOver.cartesianArrow y.x P).comp ρ₂ y.x 0).IsCartesianOfDegree)
    (h₃ : ((DerivedArrowOver.cartesianArrow y.x K).comp ι y.x 0).IsCartesianOfDegree) : ((DerivedArrowOver.cartesianArrow y.x J).comp r y.x 0).IsCartesianOfDegree := by
  obtain ⟨α, hα, eα⟩ := exists_cartesian_at_point y ι₂ h₁
  obtain ⟨β, hβ, eβ⟩ := exists_cartesian_at_point y ρ₂ h₂
  refine res_of_comp_left hα ?_
  rw [← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ α (DerivedArrowOver.cartesianArrow y.x J) r y.x y.x y.x (Category.id_comp _) (Category.comp_id _) (Category.comp_id _),
    ← eα, NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (DerivedArrowOver.cartesianArrow y.x P) ι₂ r y.x (𝟙 B) y.x (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _), hr,
    ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (DerivedArrowOver.cartesianArrow y.x P) ρ₂ ι y.x (𝟙 B) y.x (Category.comp_id _) (Category.comp_id _) (Category.comp_id _),
    eβ, NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ β (DerivedArrowOver.cartesianArrow y.x K) ι y.x y.x y.x (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)]
  exact DerivedArrowOver.IsCartesianOfDegree.comp hβ h₃ (Category.id_comp _) (by norm_num)
theorem isCartesianOfDegree_of_geometric_points₂ {B : SmallScheme₂} {K P : D Λ B} (φ : DerivedArrowOver (𝟙 B) 0 P K)
    (H : ∀ x : GPt B, ((DerivedArrowOver.cartesianArrow x.x P).comp φ x.x 0).IsCartesianOfDegree) : φ.IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_small φ fun x _ => ?_
  have key : ∀ (fg : Sp x.Ω ⟶ B) (hfg : x.x ≫ 𝟙 B = fg),
      ((DerivedArrowOver.cartesianArrow x.x P).comp φ fg 0 hfg (by norm_num)).IsCartesianOfDegree := by
    intro fg hfg
    obtain rfl : x.x = fg := by simpa using hfg
    exact H x
  exact key _ rfl
theorem loc_van {B : SmallScheme₂} (s : ClosedPair B) {K : D Λ B} (c : Loc (Λ := Λ) s K) : VanOn c.J s.Tᶜ := by
  intro y hy
  by_cases h : y.pt ∈ s.T'
  · exact c.hι.1 y h
  · exact res_isZero_tgt (c.hι.2 y h) (c.hρ.1 y hy)
theorem loc_bdd {B : SmallScheme₂} (s : ClosedPair B) {K : D Λ B} (c : Loc (Λ := Λ) s K) (hK : Bdd K) : Bdd c.J := by
  obtain ⟨a, ha⟩ := hK
  haveI := IsRes.isGE c.hρ a
  exact ⟨a, IsSub.isGE c.hι a⟩
theorem stepFour (hV : PushforwardVanishesOn Λ) (hC : PushforwardCartesianAt Λ) (hI : SupportedTargetArrowInjective Λ) {B X : SmallScheme₂} [IsQuasiCompactSeparated X] (π : B ⟶ X)
    (hπ : UniversalPushforwardBaseChange Λ π) {K' : D Λ B} (hK : Bdd K') (W : Set X) (hW : IsClosed W) (U : B.Opens) {JB : D Λ B}
    (ιB : DerivedArrowOver (𝟙 B) 0 K' JB) (hιB : IsSub (U : Set B)ᶜ ιB)
    (hH : ∀ ⦃P₁ : D Λ B⦄ (ρ₁ : DerivedArrowOver (𝟙 B) 0 P₁ K'), IsRes (π ⁻¹' W) ρ₁ → ∀ ⦃LJ : D Λ X⦄ (φJ : DerivedArrowOver π 0 JB LJ),
      φJ.IsPush → (ρ₁.comp ιB (𝟙 B) 0).comp φJ π 0 = 0) :
    ArrowVanishes π K' W ∅ (U : Set B)ᶜ := by
  intro t₁ t₂ h e1 e2 e1' e2' L φL hφL
  have hJB : Bdd JB := by
    obtain ⟨a, ha⟩ := hK
    exact ⟨a, IsSub.isGE hιB a⟩
  have key : ∀ (lam : DerivedArrowOver (𝟙 B) 0 (lc (Λ := Λ) t₁ K').J (lc (Λ := Λ) t₂ K').J) (φL' : DerivedArrowOver π 0 (lc (Λ := Λ) t₂ K').J L),
      φL'.IsPush → IsLo (DerivedArrowOver.id K') lam → lam.comp φL' π 0 = 0 := by
    intro lam φL' hφL' hlo
    obtain ⟨ψ₁, hψ₁, hι₀⟩ := hlo
    have hι : (lc (Λ := Λ) t₁ K').ι.comp lam (𝟙 B) 0 = ψ₁.comp (lc (Λ := Λ) t₂ K').ι (𝟙 B) 0 := hι₀
    obtain ⟨r, hr, -⟩ := IsSub.lift (lc (Λ := Λ) t₂ K').ρ (lc (Λ := Λ) t₂ K').hι hιB t₂.cT'
      (fun y hy => by simpa [e2'] using hy)
    obtain ⟨M₁, φ₁, hφ₁⟩ := NearbyPushforwardPairingOver.push_ex π (loc_bdd t₁ (lc (Λ := Λ) t₁ K') hK)
    obtain ⟨LJ, φJ, hφJ⟩ := NearbyPushforwardPairingOver.push_ex π hJB
    obtain ⟨γ, hγ⟩ := (hφ₁.bij (𝟙 X) π (Category.comp_id π) 0 0 (add_zero 0) L).2 (lam.comp φL' π 0)
    obtain ⟨D, hD⟩ := (hφL'.bij (𝟙 X) π (Category.comp_id π) 0 0 (add_zero 0) LJ).2 (r.comp φJ π 0)
    simp only at hγ hD
    have hk : (lc (Λ := Λ) t₁ K').ι.comp (lam.comp r (𝟙 B) 0) (𝟙 B) 0 = (lc (Λ := Λ) t₁ K').ρ.comp ιB (𝟙 B) 0 := by
      rw [← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ _ _ r (𝟙 B) (𝟙 B) (𝟙 B) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _), hι,
        NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ _ _ r (𝟙 B) (𝟙 B) (𝟙 B) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _), hr,
        ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ _ _ ιB (𝟙 B) (𝟙 B) (𝟙 B) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _), hψ₁,
        DerivedArrowOver.comp_id]
    have hι₁ : (lc (Λ := Λ) t₁ K').ι.IsCartesianOfDegree :=
      isCartesianOfDegree_of_geometric_points₂ _ fun y => (lc (Λ := Λ) t₁ K').hι.2 y (by rw [e1']; simp)
    have h0 : (lam.comp r (𝟙 B) 0).comp φJ π 0 = 0 := by
      apply (((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 hι₁).bij π π (Category.id_comp π) 0 0 (add_zero 0) LJ).1
      show (lc (Λ := Λ) t₁ K').ι.comp ((lam.comp r (𝟙 B) 0).comp φJ π 0) π 0 = (lc (Λ := Λ) t₁ K').ι.comp 0 π 0
      rw [DerivedArrowOver.comp_zero, ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ _ _ φJ (𝟙 B) π π (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
        hk]
      exact hH _ (e1 ▸ (lc (Λ := Λ) t₁ K').hρ) φJ hφJ
    have hγD : γ.comp D (𝟙 X) 0 = 0 := by
      apply (hφ₁.bij (𝟙 X) π (Category.comp_id π) 0 0 (add_zero 0) LJ).1
      show φ₁.comp (γ.comp D (𝟙 X) 0) π 0 = φ₁.comp 0 π 0
      rw [DerivedArrowOver.comp_zero, ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ φ₁ γ D π (𝟙 X) π (Category.comp_id _) (Category.comp_id _) (Category.comp_id _),
        hγ, NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ lam φL' D π π π (Category.id_comp _) (Category.comp_id _) (Category.comp_id _), hD,
        ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ lam r φJ (𝟙 B) π π (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)]
      exact h0
    have hvM : VanOn M₁ Wᶜ := hV π hπ Wᶜ φ₁ hφ₁ (loc_bdd t₁ (lc (Λ := Λ) t₁ K') hK)
      (by rw [Set.preimage_compl, ← e1]; exact loc_van t₁ (lc (Λ := Λ) t₁ K'))
    have hcD : ∀ x : GPt X, x.pt ∈ W → ((DerivedArrowOver.cartesianArrow x.x L).comp D x.x 0).IsCartesianOfDegree := by
      refine hC π hπ W φL' φJ r D hφL' hφJ (loc_bdd t₂ (lc (Λ := Λ) t₂ K') hK) hJB hD fun y hy => ?_
      by_cases hU : y.pt ∈ (U : Set B)ᶜ
      · exact res_isCartesianOfDegree_of_isZero _ ((lc (Λ := Λ) t₂ K').hι.1 y (by rw [e2']; exact hU)) (hιB.1 y hU)
      · exact CartesianChainBoundedness.isCartesian_at_point_of_comp_eq y _ r _ ιB hr ((lc (Λ := Λ) t₂ K').hι.2 y (by rw [e2']; exact hU))
          ((lc (Λ := Λ) t₂ K').hρ.2 y (by rw [e2]; exact hy)) (hιB.2 y hU)
    have hγ0 : γ = 0 := by
      apply hI W hW D hvM hcD 0
      show γ.comp D (𝟙 X) 0 = (0 : DerivedArrowOver (𝟙 X) 0 M₁ L).comp D (𝟙 X) 0
      rw [DerivedArrowOver.zero_comp, hγD]
    rw [← hγ, hγ0, DerivedArrowOver.comp_zero]
  have hz : (lo h (DerivedArrowOver.id K')).comp φL π 0 = 0 := key _ _ hφL (lo_spec h (DerivedArrowOver.id K'))
  rw [hz, DerivedArrowOver.comp_zero]
end CartesianChainBoundedness
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality MiddleDegreeVanishing
noncomputable section
namespace NearbyCycles
namespace DualVanishing
variable {Λ : Type} [Field Λ]
theorem dual_zero (T : DerivedTensorData Λ) {S : SmallScheme₂} {ω o e Ψ E P J : D Λ S} (tr : DerivedArrowOver (𝟙 S) 0 ω o) (π₀ : DerivedArrowOver (𝟙 S) 0 o (T.ten e Ψ))
    (a : DerivedArrowOver (𝟙 S) 0 Ψ E) (ρ : DerivedArrowOver (𝟙 S) 0 P e) (μ : DerivedArrowOver (𝟙 S) 0 ω (T.ten P E)) (hμ : T.IsDual μ)
    (hμe : μ.comp (T.tn ρ (DerivedArrowOver.id E)) (𝟙 S) 0 = (tr.comp π₀ (𝟙 S) 0).comp (T.tn (DerivedArrowOver.id e) a) (𝟙 S) 0)
    (aJ : DerivedArrowOver (𝟙 S) 0 e J) (h2 : π₀.comp (T.tn aJ a) (𝟙 S) 0 = 0) : ρ.comp aJ (𝟙 S) 0 = 0 := by
  apply (hμ J 0).1
  show μ.comp (T.tn (ρ.comp aJ (𝟙 S) 0) (DerivedArrowOver.id E)) (𝟙 S) 0 = μ.comp (T.tn 0 (DerivedArrowOver.id E)) (𝟙 S) 0
  rw [map_zero, LinearMap.zero_apply, DerivedArrowOver.comp_zero]
  have e1 : T.tn (ρ.comp aJ (𝟙 S) 0) (DerivedArrowOver.id E) = (T.tn ρ (DerivedArrowOver.id E)).comp (T.tn aJ (DerivedArrowOver.id E)) (𝟙 S) 0 := by
    rw [← T.tensorArrow_comp (Category.comp_id _) (add_zero 0), DerivedArrowOver.id_comp]
  have e2 : (T.tn (DerivedArrowOver.id e) a).comp (T.tn aJ (DerivedArrowOver.id E)) (𝟙 S) 0 = T.tn aJ a := by
    rw [← T.tensorArrow_comp (Category.comp_id _) (add_zero 0), DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
  rw [e1, ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ μ _ _ (𝟙 S) (𝟙 S) (𝟙 S) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _), hμe,
    NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ _ _ (T.tn aJ (DerivedArrowOver.id E)) (𝟙 S) (𝟙 S) (𝟙 S) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _), e2,
    NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ tr π₀ (T.tn aJ a) (𝟙 S) (𝟙 S) (𝟙 S) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _), h2,
    DerivedArrowOver.comp_zero]
theorem stepThree (T : DerivedTensorData Λ) (hV : PushforwardVanishesOn Λ) {B X S Bs : SmallScheme₂} [IsQuasiCompactSeparated S] (π : B ⟶ X) (i : S ⟶ X) (q : Bs ⟶ B)
    (p : Bs ⟶ S) (sq : IsPullback q p π i) [IsClosedImmersion q] (hπ : UniversalPushforwardBaseChange Λ π) {K' : D Λ B} (hK : Bdd K')
    (W : Set X) (hWq : ∀ b : B, π b ∈ W → b ∈ Set.range q) (V : Set S) (hVW : ∀ z : Bs, p z ∈ V → π (q z) ∉ W)
    (U : B.Opens) {JB : D Λ B} (ιB : DerivedArrowOver (𝟙 B) 0 K' JB) (hιB : IsSub (U : Set B)ᶜ ιB)
    {ω o e Ψ E P : D Λ S} (tr : DerivedArrowOver (𝟙 S) 0 ω o) (π₀ : DerivedArrowOver (𝟙 S) 0 o (T.ten e Ψ)) (a : DerivedArrowOver (𝟙 S) 0 Ψ E)
    (ρ : DerivedArrowOver (𝟙 S) 0 P e) (hρ : IsRes Vᶜ ρ) (hVc : IsClosed Vᶜ) (μ : DerivedArrowOver (𝟙 S) 0 ω (T.ten P E)) (hμ : T.IsDual μ)
    (hμe : μ.comp (T.tn ρ (DerivedArrowOver.id E)) (𝟙 S) 0 = (tr.comp π₀ (𝟙 S) 0).comp (T.tn (DerivedArrowOver.id e) a) (𝟙 S) 0)
    (π' : DerivedArrowOver (𝟙 Bs) 0 ((derivedEtalePullback Λ q).obj K') (T.ten ((derivedEtalePullback Λ q).obj K') ((derivedEtalePullback Λ q).obj K')))
    (ψo : DerivedArrowOver p 0 ((derivedEtalePullback Λ q).obj K') o) (hψo : ψo.IsPush) (ψe : DerivedArrowOver p 0 ((derivedEtalePullback Λ q).obj K') e) (hψe : ψe.IsPush)
    (ψb : DerivedArrowOver p 0 ((derivedEtalePullback Λ q).obj K') Ψ) (hov : π'.comp (T.tn ψe ψb) p 0 = ψo.comp π₀ p 0)
    (hloc : ((DerivedArrowOver.cartesianArrow (q ⁻¹ᵁ U).ι ((derivedEtalePullback Λ q).obj K')).comp ψb ((q ⁻¹ᵁ U).ι ≫ p) 0).comp a
      ((q ⁻¹ᵁ U).ι ≫ p) 0 = 0) :
    ∀ ⦃P₁ : D Λ B⦄ (ρ₁ : DerivedArrowOver (𝟙 B) 0 P₁ K'), IsRes (π ⁻¹' W) ρ₁ → ∀ ⦃LJ : D Λ X⦄ (φJ : DerivedArrowOver π 0 JB LJ),
      φJ.IsPush → (ρ₁.comp ιB (𝟙 B) 0).comp φJ π 0 = 0 := by
  intro P₁ ρ₁ hρ₁ LJ φJ hφJ
  have hvP : VanOn P₁ (Set.range q)ᶜ := fun y hy => hρ₁.1 y (fun h => hy (hWq _ h))
  have hcq : (DerivedArrowOver.cartesianArrow q P₁).IsPush := (DerivedArrowOver.cart_isCartesianOfDegree q P₁).isPush_closed hvP
  apply (hcq.bij π (q ≫ π) rfl 0 0 (add_zero 0) LJ).1
  show (DerivedArrowOver.cartesianArrow q P₁).comp ((ρ₁.comp ιB (𝟙 B) 0).comp φJ π 0) (q ≫ π) 0 = (DerivedArrowOver.cartesianArrow q P₁).comp 0 (q ≫ π) 0
  rw [DerivedArrowOver.comp_zero]
  have hP₁ : Bdd P₁ := by
    obtain ⟨c, hc⟩ := hK
    exact ⟨c, IsRes.isGE hρ₁ c⟩
  obtain ⟨ρs, hρs⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree q K').bij (𝟙 Bs) q (Category.id_comp q) 0 0 (add_zero 0)
    ((derivedEtalePullback Λ q).obj P₁)).2 ((DerivedArrowOver.cartesianArrow q P₁).comp ρ₁ q 0)
  obtain ⟨ι', hι'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree q JB).bij (𝟙 Bs) q (Category.id_comp q) 0 0 (add_zero 0)
    ((derivedEtalePullback Λ q).obj K')).2 ((DerivedArrowOver.cartesianArrow q K').comp ιB q 0)
  obtain ⟨ψJ, hψJ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree i LJ).bij p (q ≫ π) sq.w.symm 0 0 (add_zero 0) ((derivedEtalePullback Λ q).obj JB)).2
    ((DerivedArrowOver.cartesianArrow q JB).comp φJ (q ≫ π) 0)
  simp only at hρs hι' hψJ
  obtain ⟨aJ, haJ⟩ := (hψe.bij (𝟙 S) p (Category.comp_id p) 0 0 (add_zero 0) ((derivedEtalePullback Λ i).obj LJ)).2 (ι'.comp ψJ p 0)
  simp only at haJ
  have hJ' : VanOn ((derivedEtalePullback Λ q).obj JB) (Set.range (q ⁻¹ᵁ U).ι)ᶜ := by
    have h0 := VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree q JB) hιB.1
    intro y hy
    exact h0 y (by simpa [Scheme.Opens.range_ι] using hy)
  have h2 := LocalLiftSecondReduction.stepTwo T p (q ⁻¹ᵁ U).ι π' ι' hJ' π₀ a ψo hψo ψe ψb ψJ hov aJ haJ hloc
  have hρa := dual_zero T tr π₀ a ρ μ hμ hμe aJ h2
  obtain ⟨PS, ψP, hψP⟩ := NearbyPushforwardPairingOver.push_ex p ((DerivedArrowOver.cart_isCartesianOfDegree q P₁).bdd hP₁)
  obtain ⟨ρS, hρS⟩ := (hψP.bij (𝟙 S) p (Category.comp_id p) 0 0 (add_zero 0) e).2 (ρs.comp ψe p 0)
  simp only at hρS
  have hvPS : VanOn PS V := by
    refine hV p (hπ.bc sq) V ψP hψP ((DerivedArrowOver.cart_isCartesianOfDegree q P₁).bdd hP₁) fun y hy => ?_
    exact VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree q P₁) hρ₁.1 y (hVW _ hy)
  have hid : IsRes Vᶜ (DerivedArrowOver.id PS) := ⟨by rw [compl_compl]; exact hvPS, fun x _ => by
    rw [DerivedArrowOver.comp_id]; exact DerivedArrowOver.cart_isCartesianOfDegree _ _⟩
  obtain ⟨ψ', hψ', -⟩ := IsRes.lift ρS hid hρ hVc (fun y hy => by simpa using hy)
  rw [DerivedArrowOver.id_comp] at hψ'
  have hS : ρS.comp aJ (𝟙 S) 0 = 0 := by
    rw [← hψ', NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ ψ' ρ aJ (𝟙 S) (𝟙 S) (𝟙 S) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _),
      hρa, DerivedArrowOver.comp_zero]
  have hB : (ρs.comp ι' (𝟙 Bs) 0).comp ψJ p 0 = 0 := by
    rw [NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ ρs ι' ψJ (𝟙 Bs) p p (Category.comp_id _) (Category.id_comp _) (Category.id_comp _), ← haJ,
      ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ ρs ψe aJ p p p (Category.id_comp _) (Category.comp_id _) (Category.comp_id _), ← hρS,
      NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ ψP ρS aJ p (𝟙 S) p (Category.comp_id _) (Category.comp_id _) (Category.comp_id _), hS, DerivedArrowOver.comp_zero]
  rw [← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (DerivedArrowOver.cartesianArrow q P₁) (ρ₁.comp ιB (𝟙 B) 0) φJ q π (q ≫ π) (Category.comp_id _) (Category.id_comp _) rfl,
    ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (DerivedArrowOver.cartesianArrow q P₁) ρ₁ ιB q (𝟙 B) q (Category.comp_id _) (Category.comp_id _) (Category.comp_id _), ← hρs,
    NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ ρs (DerivedArrowOver.cartesianArrow q K') ιB q q q (Category.id_comp _) (Category.comp_id _) (Category.comp_id _), ← hι',
    ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ ρs ι' (DerivedArrowOver.cartesianArrow q JB) (𝟙 Bs) q q (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
    NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (ρs.comp ι' (𝟙 Bs) 0) (DerivedArrowOver.cartesianArrow q JB) φJ q (q ≫ π) (q ≫ π) (Category.id_comp _) rfl rfl, ← hψJ,
    ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (ρs.comp ι' (𝟙 Bs) 0) ψJ (DerivedArrowOver.cartesianArrow i LJ) p (q ≫ π) (q ≫ π) (Category.id_comp _) sq.w.symm
      sq.w.symm, hB, DerivedArrowOver.zero_comp]
end DualVanishing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace DegreeZeroVanishing
variable {Λ : Type} [Field Λ]
theorem unit_comp_eq_zero_of_restrict_eq_zero {S V : SmallScheme₂} (k : V ⟶ S) {Ψ E W₀ : D Λ S} (φk : DerivedArrowOver k 0 ((derivedEtalePullback Λ k).obj Ψ) W₀) (hφ : φk.IsPush)
    (η : DerivedArrowOver (𝟙 S) 0 W₀ Ψ) (hη : φk.comp η k 0 = DerivedArrowOver.cartesianArrow k Ψ) (a : DerivedArrowOver (𝟙 S) 0 Ψ E)
    (ha : (DerivedArrowOver.cartesianArrow k Ψ).comp a k 0 = 0) : η.comp a (𝟙 S) 0 = 0 := by
  apply (hφ.bij (𝟙 S) k (by simp) 0 0 (by simp) E).1
  show φk.comp (η.comp a (𝟙 S) 0) k 0 = φk.comp 0 k 0
  rw [← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ φk η a k (𝟙 S) k (by simp) (by simp) (by simp), hη, ha, DerivedArrowOver.comp_zero]
end DegreeZeroVanishing
variable (Λ : Type) [Field Λ] (l : ℕ)
def SpecialFibreIsNoetherian : Prop := ForallTraits l fun O K _ _ _ _ => ∀ ⦃X : SmallScheme₂⦄ [IsAffine X] (f : X ⟶ Sp O) [LocallyOfFiniteType f] (Φ : Fib O K f),
  IsQuasiCompactSeparated Φ.S ∧ IsNoetherian Φ.S
def NearbyCyclesDirectSystem : Prop := ForallTraits l fun O K _ _ _ _ => PreValuationRing O → ¬ IsField O →
  ∀ ⦃X : SmallScheme₂⦄ [IsAffine X] (f : X ⟶ Sp O) [LocallyOfFiniteType f] (Φ : Fib O K f) (σ : Γ(X, ⊤)) (t₀ : O), t₀ ≠ 0 →
  σ ∣ globalConstant f t₀ → ∀ (x : NearbyCyclesData Φ.g Φ.i (done Λ Φ.G)), ∃ (t : ℕ → O) (W : ℕ → D Λ Φ.S) (W₀ : D Λ Φ.S)
    (ρ : ∀ m m', m ≤ m' → DerivedArrowOver (𝟙 Φ.S) 0 (W m') (W m)) (β : ∀ m, DerivedArrowOver (𝟙 Φ.S) 0 W₀ (W m))
    (α : ∀ m, DerivedArrowOver (𝟙 Φ.S) 0 (W m) x.B₀) (η : DerivedArrowOver (𝟙 Φ.S) 0 W₀ x.B₀) (a₀ : ℤ),
    (∀ m, (W m).IsGE a₀) ∧ W₀.IsGE a₀ ∧
    (∀ m m' (h : m ≤ m'), (β m').comp (ρ m m' h) (𝟙 Φ.S) 0 = β m) ∧
    (∀ m m' m'' (h : m ≤ m') (h' : m' ≤ m''), (ρ m' m'' h').comp (ρ m m' h) (𝟙 Φ.S) 0 = ρ m m'' (h.trans h')) ∧
    (∀ y : GPt Φ.S, IsCohomologyColimitAt Λ W W₀ ρ β y.x) ∧
    (∀ m m' (h : m ≤ m'), (ρ m m' h).comp (α m) (𝟙 Φ.S) 0 = α m') ∧
    (∀ m, (β m).comp (α m) (𝟙 Φ.S) 0 = η) ∧
    (∀ ⦃E : D Λ Φ.S⦄ (b : DerivedArrowOver (𝟙 Φ.S) 0 x.B₀ E),
      (DerivedArrowOver.cartesianArrow (Φ.S.basicOpen (fn Φ.i σ)).ι x.B₀).comp b (Φ.S.basicOpen (fn Φ.i σ)).ι 0 = 0 → η.comp b (𝟙 Φ.S) 0 = 0) ∧
    ∀ m, t m ≠ 0 ∧ t m ∈ maximalIdeal O ∧ ∀ ⦃E : D Λ Φ.S⦄ (b : DerivedArrowOver (𝟙 Φ.S) 0 x.B₀ E), (α m).comp b (𝟙 Φ.S) 0 = 0 →
      ∀ ⦃U Us : SmallScheme₂⦄ (u : U ⟶ X) (τ : Γ(U, ⊤)) (gU : Φ.G ⟶ U) (hg : gU ≫ u = Φ.g)
      (iU : Us ⟶ U) (us : Us ⟶ Φ.S) (hs : us ≫ Φ.i = iU ≫ u), τ * fn u σ = globalConstant (u ≫ f) (t m) →
      ∀ (y : NearbyCyclesData gU iU (done Λ Φ.G)) (κ₁ : DerivedArrowOver u 0 y.B₁ x.B₁) (κ : DerivedArrowOver us 0 y.B₀ x.B₀), y.φ.comp κ₁ Φ.g 0 hg = x.φ →
      κ.comp x.χ (iU ≫ u) 0 hs = y.χ.comp κ₁ (iU ≫ u) 0 → κ.comp b us 0 = 0
theorem locV_of_sys (hH : HomConstructibleDirectSystem Λ) (hN : SpecialFibreIsNoetherian l) (hS : NearbyCyclesDirectSystem Λ l) : ArrowToNearbyCyclesLocalVanishing l Λ := by
  intro O K _ _ _ _ _ hl hL hpv hnf X _ f _ Φ σ t₀ ht₀ hσ x E a hE ha
  obtain ⟨hQ, hNo⟩ := hN O K hl hL f Φ
  obtain ⟨t, W, W₀, ρ, β, α, η, a₀, hW, hW₀, hβ, hρ, hci, hα, hαβ, hη, ht⟩ := hS O K hl hL hpv hnf f Φ σ t₀ ht₀ hσ x
  have h0 : (β 0).comp ((α 0).comp a (𝟙 Φ.S) 0) (𝟙 Φ.S) 0 = 0 := by
    rw [← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (β 0) (α 0) a (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) (by simp), hαβ 0]
    exact hη a ha
  obtain ⟨m', hm', hz⟩ := hH W W₀ ρ β a₀ hW hW₀ hβ hρ hci E hE 0 0 ((α 0).comp a (𝟙 Φ.S) 0) h0
  obtain ⟨htm, htmm, hf⟩ := ht m'
  refine ⟨t m', htm, htmm, ?_⟩
  intro U Us u τ gU hg iU us hs hτ y κ₁ κ h₁ h₂
  refine hf a ?_ u τ gU hg iU us hs hτ y κ₁ κ h₁ h₂
  rw [← hα 0 m' hm', NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (ρ 0 m' hm') (α 0) a (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) (by simp)]
  exact hz
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace SpecialFibreNoetherian
theorem spN {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsLocalRing O] {X : SmallScheme₂} [IsAffine X] (f : X ⟶ Sp O)
    [LocallyOfFiniteType f] (Φ : Fib O K f) : IsQuasiCompactSeparated Φ.S ∧ IsNoetherian Φ.S := by
  have h1 : LocallyOfFiniteType Φ.fS := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) Φ.sqS inferInstance
  have h2 : IsAffineHom Φ.i := MorphismProperty.of_isPullback (P := @IsAffineHom) Φ.sqS.flip inferInstance
  have : IsAffine Φ.S := isAffine_of_isAffineHom Φ.i
  have : IsLocallyNoetherian Φ.S := LocallyOfFiniteType.isLocallyNoetherian Φ.fS
  exact ⟨⟨inferInstance, inferInstance⟩, {}⟩
end SpecialFibreNoetherian
theorem specialFibreIsNoetherian₂ (l : ℕ) : SpecialFibreIsNoetherian l := by
  intro O K _ _ _ _ _ _ _ X _ f _ Φ
  exact SpecialFibreNoetherian.spN f Φ
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace BasicOpenConstants
set_option linter.unusedSectionVars false
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {Λ : Type} [CommRing Λ]

theorem appLE_comp' {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) (U V W e₁ e₂) (s : Γ(Z, U)) :
    f.appLE V W e₂ (g.appLE U V e₁ s) = (f ≫ g).appLE U W (e₂.trans ((TopologicalSpace.Opens.map f.base).map (homOfLE e₁)).le) s := by
  rw [← Scheme.Hom.appLE_comp_appLE]; rfl

theorem cst_pull {X T : SmallScheme₂} (fX : X ⟶ Sp O) (m : T ⟶ X) (V : X.Opens) (hm : ⊤ ≤ m ⁻¹ᵁ V) (c : O) :
    m.appLE V ⊤ hm (fX.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of O)).inv c)) = globalConstant (m ≫ fX) c := by
  have := appLE_comp' m fX ⊤ V ⊤ (le_top : V ≤ fX ⁻¹ᵁ ⊤) hm ((Scheme.ΓSpecIso (.of O)).inv c)
  rw [this]
  unfold globalConstant
  simp only [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

theorem ev_cst {A : IntegralModel₂ O K} (y : A.Pt) (c : O) :
    (Scheme.ΓSpecIso (.of O)).hom (y.1.appTop (globalConstant A.f c)) = c := by
  unfold globalConstant
  have hy : y.1 ≫ A.f = 𝟙 _ := y.2
  have e1 : y.1.appTop (A.f.appTop ((Scheme.ΓSpecIso (.of O)).inv c)) =
      (y.1 ≫ A.f).appTop ((Scheme.ΓSpecIso (.of O)).inv c) := by rw [Scheme.Hom.comp_appTop]; rfl
  rw [e1, hy]
  simp

theorem appLE_congr {X Y : SmallScheme₂} {f g : X ⟶ Y} (hfg : f = g) (U V e e') (s : Γ(Y, U)) :
    f.appLE U V e s = g.appLE U V e' s := by subst hfg; rfl

theorem evδ {A : IntegralModel₂ O K} (μ : ModelModification Λ A) {V : μ.B.M.Opens} {A' : IntegralModel₂ O K} {m : A'.M ⟶ μ.B.M} (hm : ⊤ ≤ m ⁻¹ᵁ V)
    {U : A.M.Opens} (h : V ≤ μ.a ⁻¹ᵁ U) (δ : Γ(A.M, U)) (t : O) (σ' : Γ(μ.B.M, V))
    (hσ' : μ.a.appLE U V h δ = μ.B.cst V t * σ') (y : A'.Pt) (x : μ.B.Pt) (hx : x.1 = y.1 ≫ m)
    (hU : ⊤ ≤ (x.map μ.a μ.ov).1 ⁻¹ᵁ U) :
    (x.map μ.a μ.ov).ev hU δ = t * y.ev (W := ⊤) (by simp) (m.appLE V ⊤ hm σ') := by
  have hx1 : ⊤ ≤ x.1 ⁻¹ᵁ V := by rw [hx]; exact fun z _ => hm trivial
  unfold Pt.ev Pt.map
  simp only
  rw [← appLE_comp' x.1 μ.a U V ⊤ h hx1 δ, hσ', map_mul, map_mul]
  congr 1
  · unfold IntegralModel₂.cst
    rw [cst_pull, show x.1 ≫ μ.B.f = 𝟙 _ from x.2]
    simp [globalConstant]
  · rw [appLE_comp' y.1 m V ⊤ ⊤ hm le_top σ']
    exact congrArg _ (appLE_congr hx _ _ _ _ _)

theorem ev_eq {A : IntegralModel₂ O K} (y : A.Pt) (h) (s : Γ(A.M, ⊤)) :
    y.ev (W := ⊤) h s = (Scheme.ΓSpecIso (.of O)).hom (y.1.appTop s) := by
  unfold Pt.ev
  congr 2

theorem ev_ne {A : IntegralModel₂ O K} (y : A.Pt) (s : Γ(A.M, ⊤)) (t₀ : O) (ht₀ : t₀ ≠ 0) (hs : s ∣ globalConstant A.f t₀) :
    y.ev (W := ⊤) (by simp) s ≠ 0 := by
  obtain ⟨c, hc⟩ := hs
  intro h0
  apply ht₀
  rw [← ev_cst y t₀, hc, map_mul, map_mul, ← ev_eq y (by simp) s, h0, zero_mul]

theorem degσ (ν : TraitValuation O) {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (μ : ModelModification Λ A) {V : μ.B.M.Opens} {A' : IntegralModel₂ O K}
    {m : A'.M ⟶ μ.B.M} (hm : ⊤ ≤ m ⁻¹ᵁ V) (a : Δ.I) (j : J) (h : V ≤ μ.a ⁻¹ᵁ Δ.U a) (t : O) (ht : t ≠ 0)
    (σ' : Γ(μ.B.M, V)) (hσ' : μ.a.appLE (Δ.U a) V h (Δ.δ a j) = μ.B.cst V t * σ') (t₀ : O) (ht₀ : t₀ ≠ 0)
    (hdiv : m.appLE V ⊤ hm σ' ∣ globalConstant A'.f t₀) (y : A'.Pt) (x : μ.B.Pt) (hx : x.1 = y.1 ≫ m) :
    Δ.deg j (x.map μ.a μ.ov) = ν.v t + ν.v (y.ev (W := ⊤) (by simp) (m.appLE V ⊤ hm σ')) := by
  have hx1 : ⊤ ≤ x.1 ⁻¹ᵁ V := by rw [hx]; exact fun z _ => hm trivial
  have hU : ⊤ ≤ (x.map μ.a μ.ov).1 ⁻¹ᵁ Δ.U a := fun z _ => h (hx1 trivial)
  rw [Δ.deg_eq a j _ hU, evδ μ hm h _ t σ' hσ' y x hx hU]
  exact ν.mul _ _ ht (ev_ne y _ t₀ ht₀ hdiv)

theorem unit_iff (ν : TraitValuation O) [IsDomain O] (a : O) (ha : a ≠ 0) : IsUnit a ↔ ¬ 0 < ν.v a := by
  have h1 : ν.v 1 = 0 := by
    have := ν.mul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this
    linarith
  have h0 := (ν.dvd 1 a one_ne_zero ha).1 (one_dvd a)
  rw [isUnit_iff_dvd_one, ν.dvd a 1 ha one_ne_zero]
  constructor <;> intro h <;> linarith

theorem closed_eq {A : IntegralModel₂ O K}
    (hpt : ∀ (T : Set A.M), IsLocallyClosed T → T ⊆ A.sp → T.Nonempty → ∃ y : A.Pt, y.red.pt ∈ T)
    {T T' : Set A.M} (hT : IsClosed T) (hT' : IsClosed T') (hs : T ⊆ A.sp) (hs' : T' ⊆ A.sp)
    (h : ∀ y : A.Pt, y.red.pt ∈ T ↔ y.red.pt ∈ T') : T = T' := by
  have k : ∀ {T T' : Set A.M}, IsClosed T → IsClosed T' → T ⊆ A.sp → (∀ y : A.Pt, y.red.pt ∈ T → y.red.pt ∈ T') →
      T ⊆ T' := by
    intro T T' hT hT' hs h
    by_contra hn
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 hn
    obtain ⟨y, hy, hy'⟩ := hpt (T ∩ T'ᶜ) (hT.isLocallyClosed.inter hT'.isOpen_compl.isLocallyClosed)
      (Set.inter_subset_left.trans hs) ⟨x, hx, hx'⟩
    exact hy' (h y hy)
  exact (k hT hT' hs fun y => (h y).1).antisymm (k hT' hT hs' fun y => (h y).2)

theorem sectionZeroSet_subset_sp {A : IntegralModel₂ O K} (σ : Γ(A.M, ⊤)) (t₀ : O) (ht₀ : t₀ ≠ 0) (hσ : σ ∣ globalConstant A.f t₀) : SectionZeroSet σ ⊆ A.sp := by
  have := (inferInstance : Trait O K).fr
  intro x hx
  by_contra hsp
  obtain ⟨z, rfl⟩ := not_not.1 hsp
  apply hx
  obtain ⟨c, hc⟩ := hσ
  have hu : IsUnit (A.g.appTop (globalConstant A.f t₀)) := by
    unfold globalConstant
    have e1 : A.g.appTop (A.f.appTop ((Scheme.ΓSpecIso (.of O)).inv t₀)) =
        A.fG.appTop ((specMapOfRingHom₂ (algebraMap O K)).appTop ((Scheme.ΓSpecIso (.of O)).inv t₀)) := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, A.sq.w, Scheme.Hom.comp_appTop]; rfl
    have e2 : (specMapOfRingHom₂ (algebraMap O K)).appTop ((Scheme.ΓSpecIso (.of O)).inv t₀) =
        (Scheme.ΓSpecIso (.of K)).inv (algebraMap O K t₀) := by
      have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap O K))
      rw [← Iso.eq_comp_inv] at this
      rw [this]
      show (Scheme.ΓSpecIso (.of K)).inv (algebraMap O K ((Scheme.ΓSpecIso (.of O)).hom
        ((Scheme.ΓSpecIso (.of O)).inv t₀))) = _
      rw [Iso.inv_hom_id_apply]
    rw [e1, e2]
    refine IsUnit.map _ (IsUnit.map _ ?_)
    exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective O K)).2 ht₀)
  have hz : z ∈ A.g ⁻¹ᵁ A.M.basicOpen (globalConstant A.f t₀) := by
    rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ hu]
    trivial
  have hz' : A.g z ∈ A.M.basicOpen (σ * c) := hc ▸ hz
  rw [Scheme.basicOpen_mul] at hz'
  exact hz'.1

theorem mem_basic {A : IntegralModel₂ O K} (y : A.Pt) (h : ⊤ ≤ y.1 ⁻¹ᵁ ⊤) (s : Γ(A.M, ⊤)) :
    y.red.pt ∈ A.M.basicOpen s ↔ IsUnit (y.ev (W := ⊤) h s) := by
  rw [ev_eq]
  have e1 : y.red.pt = y.1 (closedPoint O) := by
    show y.1 (specMapOfRingHom₂ (residue O) (closedPoint (ResidueField O))) = _
    have : IsLocalHom (CommRingCat.Hom.hom (CommRingCat.ofHom (residue O))) := (inferInstance : IsLocalHom (residue O))
    exact congrArg _ Spec_closedPoint
  rw [e1]
  change closedPoint O ∈ y.1 ⁻¹ᵁ A.M.basicOpen s ↔ _
  rw [Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine']
  show ¬ (_ ∈ maximalIdeal O) ↔ _
  rw [mem_maximalIdeal, mem_nonunits_iff, not_not]
end BasicOpenConstants
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing BasicOpenConstants
namespace RegularDivisibilityCut
set_option linter.unusedSectionVars false
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {Λ : Type} [CommRing Λ]

theorem isLeftRegular_const_of_flat (K : Type) [Field K] [Algebra O K] [Trait O K] {T : SmallScheme₂} (F : T ⟶ Sp O) [Flat F] (W₁ : T.Opens)
    (hW : IsAffineOpen W₁) (t : O) (ht : t ≠ 0) :
    IsLeftRegular (F.appLE ⊤ W₁ le_top ((Scheme.ΓSpecIso (.of O)).inv t)) := by
  have := (inferInstance : Trait O K).dom
  have hfl : (F.appLE ⊤ W₁ le_top).hom.Flat :=
    HasRingHomProperty.appLE (P := @Flat) _ ‹Flat F› ⟨⊤, isAffineOpen_top _⟩ ⟨W₁, hW⟩ le_top
  letI := (F.appLE ⊤ W₁ le_top).hom.toAlgebra
  haveI : Module.Flat Γ(Sp O, ⊤) Γ(T, W₁) := hfl
  have hreg : IsRegular ((Scheme.ΓSpecIso (.of O)).inv t) := by
    refine ⟨fun a b hab => ?_, fun a b hab => ?_⟩
    · have k := congrArg (Scheme.ΓSpecIso (.of O)).hom hab
      simp only [map_mul, Iso.inv_hom_id_apply] at k
      have := mul_left_cancel₀ ht k
      simpa using congrArg (Scheme.ΓSpecIso (.of O)).inv this
    · have k := congrArg (Scheme.ΓSpecIso (.of O)).hom hab
      simp only [map_mul, Iso.inv_hom_id_apply] at k
      have := mul_right_cancel₀ ht k
      simpa using congrArg (Scheme.ΓSpecIso (.of O)).inv this
  exact Module.Flat.isSMulRegular_of_isRegular hreg

theorem appLE_presheaf_map_homOfLE {X Y : SmallScheme₂} (g : X ⟶ Y) {U U' : Y.Opens} (hU : U ≤ U') (W : X.Opens) (e e') (s : Γ(Y, U')) :
    g.appLE U W e (Y.presheaf.map (homOfLE hU).op s) = g.appLE U' W e' s := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

theorem resLE {X Y : SmallScheme₂} (g : X ⟶ Y) (U : Y.Opens) {W W' : X.Opens} (hW : W' ≤ W) (e e') (s : Γ(Y, U)) :
    X.presheaf.map (homOfLE hW).op (g.appLE U W e s) = g.appLE U W' e' s := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

theorem dvd_cancel {R : Type} [CommRing R] {c a b : R} (hc : IsLeftRegular c) (h : c * a ∣ c * b) : a ∣ b := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hc (show c * b = c * (a * k) by rw [hk, mul_assoc])⟩

theorem locallyComparable_of_cut (ν : TraitValuation O) {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (μ : ModelModification Λ A) {V : μ.B.M.Opens} (a : Δ.I)
    (j : J) (h : V ≤ μ.a ⁻¹ᵁ Δ.U a) (t : O) (ht : t ≠ 0) (r : ℚ) (hvt : ν.v t = r) (σ' : Γ(μ.B.M, V))
    (hσ' : μ.a.appLE (Δ.U a) V h (Δ.δ a j) = μ.B.cst V t * σ') {A' : IntegralModel₂ O K} {m : A'.M ⟶ μ.B.M}
    (hm : ⊤ ≤ m ⁻¹ᵁ V) {μ₂ : ModelModification Λ A} (o : μ₂.Over μ) {T : SmallScheme₂} (q : T ⟶ μ₂.B.M) (p : T ⟶ A'.M)
    (hqp : q ≫ o.r = p ≫ m) [Flat (q ≫ μ₂.B.f)] (c : ℚ) (t₁ : O) (ht₁ : t₁ ≠ 0) (hvt₁ : ν.v t₁ = c)
    (hcut : μ₂.Cut Δ j (r + c)) : LocallyDvdComparable (q ≫ μ₂.B.f) (p.appTop (m.appLE V ⊤ hm σ')) t₁ := by
  have := (inferInstance : Trait O K).dom
  intro x
  obtain ⟨V₀, a', h', t'', hx, ht'', hv'', hd⟩ := hcut (q x)
  obtain ⟨_, ⟨W₁, hW₁, rfl⟩, hxW, hW₁le⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ q ⁻¹ᵁ V₀ from hx) (q ⁻¹ᵁ V₀).2
  have hW₁le' : W₁ ≤ q ⁻¹ᵁ V₀ := hW₁le
  refine ⟨W₁, hxW, ?_⟩
  let F := q ≫ μ₂.B.f
  let C : O →+* Γ(T, W₁) := (F.appLE ⊤ W₁ le_top).hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom
  have hres : ∀ s, T.presheaf.map (homOfLE (le_top : W₁ ≤ ⊤)).op (globalConstant F s) = C s := fun s => by
    unfold globalConstant
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact resLE F ⊤ (W := F ⁻¹ᵁ ⊤) (le_top : W₁ ≤ F ⁻¹ᵁ ⊤) _ _ _
  let g := q ≫ μ₂.a
  have hg : g = (p ≫ m) ≫ μ.a := by
    simp only [g, ← o.w, ← Category.assoc, hqp]
  have hpm : W₁ ≤ (p ≫ m) ⁻¹ᵁ V := fun z _ => hm trivial
  have hWa : W₁ ≤ g ⁻¹ᵁ Δ.U a := by rw [hg]; exact fun z hz => h (hpm hz)
  have hWa' : W₁ ≤ g ⁻¹ᵁ Δ.U a' := fun z hz => h' (hW₁le' hz)
  have hF : (p ≫ m) ≫ μ.B.f = F := by
    simp only [F, ← μ₂.ov, ← μ.ov, ← o.w, ← Category.assoc, hqp]
  have k2 : g.appLE (Δ.U a) W₁ hWa (Δ.δ a j) = C t * T.presheaf.map (homOfLE (le_top : W₁ ≤ ⊤)).op
      (p.appTop (m.appLE V ⊤ hm σ')) := by
    rw [appLE_congr hg _ _ _ (hg ▸ hWa), ← appLE_comp' (p ≫ m) μ.a (Δ.U a) V W₁ h hpm, hσ', map_mul]
    congr 1
    · unfold IntegralModel₂.cst
      exact (appLE_comp' (p ≫ m) μ.B.f ⊤ V W₁ (le_top : V ≤ μ.B.f ⁻¹ᵁ ⊤) hpm _).trans (appLE_congr hF _ _ _ _ _)
    · rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      exact ((resLE p ⊤ (W := p ⁻¹ᵁ ⊤) (le_top : W₁ ≤ p ⁻¹ᵁ ⊤) le_rfl (le_top : W₁ ≤ p ⁻¹ᵁ ⊤) _).trans
        (appLE_comp' p m V ⊤ W₁ hm (le_top : W₁ ≤ p ⁻¹ᵁ ⊤) σ')).symm
  have hass : Associated (g.appLE (Δ.U a') W₁ hWa' (Δ.δ a' j)) (g.appLE (Δ.U a) W₁ hWa (Δ.δ a j)) := by
    have := (Δ.ass a' a j).map (g.appLE (Δ.U a' ⊓ Δ.U a) W₁ (le_inf hWa' hWa)).hom
    convert this using 1
    · exact (appLE_presheaf_map_homOfLE g (inf_le_left : Δ.U a' ⊓ Δ.U a ≤ Δ.U a') W₁ (le_inf hWa' hWa) hWa' _).symm
    · exact (appLE_presheaf_map_homOfLE g (inf_le_right : Δ.U a' ⊓ Δ.U a ≤ Δ.U a) W₁ (le_inf hWa' hWa) hWa _).symm
  have k1 : q.appLE V₀ W₁ hW₁le' (μ₂.a.appLE (Δ.U a') V₀ h' (Δ.δ a' j)) = g.appLE (Δ.U a') W₁ hWa' (Δ.δ a' j) :=
    appLE_comp' _ _ _ _ _ _ _ _
  have k3 : q.appLE V₀ W₁ hW₁le' (μ₂.B.cst V₀ t'') = C t'' := by
    unfold IntegralModel₂.cst
    exact appLE_comp' q μ₂.B.f ⊤ V₀ W₁ (le_top : V₀ ≤ μ₂.B.f ⁻¹ᵁ ⊤) hW₁le' _
  have htt : Associated t'' (t * t₁) := by
    have hv : ν.v t'' = ν.v (t * t₁) := by rw [ν.mul _ _ ht ht₁, hv'', hvt, hvt₁]; push_cast; ring
    exact associated_of_dvd_dvd ((ν.dvd _ _ ht'' (mul_ne_zero ht ht₁)).2 hv.le)
      ((ν.dvd _ _ (mul_ne_zero ht ht₁) ht'').2 hv.ge)
  have hC : Associated (C t'') (C t * C t₁) := by rw [← map_mul]; exact htt.map C
  have hreg : IsLeftRegular (C t) := isLeftRegular_const_of_flat K F W₁ hW₁ t ht
  rw [hres]
  set S := T.presheaf.map (homOfLE (le_top : W₁ ≤ ⊤)).op (p.appTop (m.appLE V ⊤ hm σ'))
  rcases hd with hd | hd
  · have := map_dvd (q.appLE V₀ W₁ hW₁le').hom hd
    rw [k1, k3] at this
    left
    refine dvd_cancel hreg ?_
    rw [← k2]
    exact (hC.symm.dvd.trans this).trans hass.dvd
  · have := map_dvd (q.appLE V₀ W₁ hW₁le').hom hd
    rw [k1, k3] at this
    right
    refine dvd_cancel hreg ?_
    rw [← k2]
    exact (hass.symm.dvd.trans this).trans hC.dvd
end RegularDivisibilityCut
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing BasicOpenConstants RegularDivisibilityCut
namespace PushforwardComparisonArrow
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ]

theorem traitValuation_nonneg {O : Type} [CommRing O] (ν : TraitValuation O) [Nontrivial O] (a : O) (ha : a ≠ 0) : 0 ≤ ν.v a := by
  have h1 : ν.v 1 = 0 := by
    have := ν.mul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this
    linarith
  have := (ν.dvd 1 a one_ne_zero ha).1 (one_dvd a)
  linarith

theorem repMono {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A : IntegralModel₂ O K} {μ : ModelModification Λ A}
    {T T' : Set μ.B.M} {S S' : Set A.Pt} (h : μ.Rep T S) (h' : μ.Rep T' S') (hS : S ⊆ S')
    (hT : ∀ (T : Set μ.B.M), IsLocallyClosed T → T ⊆ μ.B.sp → T.Nonempty → ∃ y : μ.B.Pt, y.red.pt ∈ T) : T ⊆ T' := by
  by_contra hn
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 hn
  obtain ⟨y, hy, hy'⟩ := hT (T ∩ T'ᶜ) (h.1.isLocallyClosed.inter h'.1.isOpen_compl.isLocallyClosed)
    (Set.inter_subset_left.trans h.2.1) ⟨x, hx, hx'⟩
  exact hy' ((h'.2.2 y).2 (hS ((h.2.2 y).1 hy)))

theorem pushMap {X Y G₂ G₁ : SmallScheme₂} (N : ModuleCat.{0} Λ) (r : X ⟶ Y) (g₂ : G₂ ⟶ X) (g₁ : G₁ ⟶ Y) (d : G₂ ⟶ G₁)
    [IsIso d] (w : d ≫ g₁ = g₂ ≫ r) {K₂ : D Λ X} {K₁ : D Λ Y} (φ₂ : DerivedArrowOver g₂ 0 (cN N G₂) K₂) (h₂ : φ₂.IsPush)
    (φ₁ : DerivedArrowOver g₁ 0 (cN N G₁) K₁) (h₁ : φ₁.IsPush) : ∃ ψ : DerivedArrowOver r 0 K₂ K₁, ψ.IsPush := by
  have hc : (DerivedArrowOver.cst d N).IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cst_isCartesianOfDegree N)
  have hω := hc.comp h₁ w (add_zero 0)
  obtain ⟨ψ, hψ⟩ := (h₂.bij r (g₂ ≫ r) rfl 0 0 (add_zero 0) K₁).2 ((DerivedArrowOver.cst d N).comp φ₁ (g₂ ≫ r) 0 w)
  refine ⟨ψ, DerivedArrowOver.IsPush.of_comp rfl (add_zero 0) ?_ h₂⟩
  exact (show φ₂.comp ψ (g₂ ≫ r) 0 = _ from hψ) ▸ hω

theorem stepZ_of (l : ℕ) (N : ModuleCat.{0} Λ) (hD : ArrowVanishingFormalProperties Λ) (hA : ModelProperties Λ l) (hF : FlatModificationQuotientFunction Λ l) (hM : ModEx Λ l)
    (hS : AffineModelVanishingStep Λ l N) (hR : ModelRestrictionToOpen Λ l N) : SingleChartCase Λ l N := by
  intro O K _ _ _ _ _ hl hL ν A n _ J Δ j r μ W hW V a h t hV ht hvt hdiv e₁ he₁
  classical
  have := (inferInstance : Trait O K).dom
  obtain ⟨σ', hσ'⟩ := hdiv
  obtain ⟨-, hF2, -⟩ := hF O K hl hL ν μ.B
  obtain ⟨hF1, -, -⟩ := hF O K hl hL ν A
  obtain ⟨A', e, he⟩ := hF2 V
  have : IsAffine (V : SmallScheme₂) := hV
  have : IsAffine A'.M := IsAffine.of_isIso e.hom
  obtain ⟨hsm, hR2⟩ := hR O K hl hL A μ V A' e he
  have := hsm n inferInstance
  have hle : ⊤ ≤ (e.hom ≫ V.ι) ⁻¹ᵁ V := fun z _ => by
    show (e.hom ≫ V.ι) z ∈ V
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι V]
    exact ⟨_, rfl⟩
  let σ : Γ(A'.M, ⊤) := (e.hom ≫ V.ι).appLE V ⊤ hle σ'
  obtain ⟨t₀, ht₀, hσt₀⟩ : ∃ t₀ : O, t₀ ≠ 0 ∧ σ ∣ globalConstant A'.f t₀ := by
    obtain ⟨t₀, ht₀, c, hc⟩ := Δ.dv a j
    refine ⟨t₀, ht₀, (e.hom ≫ V.ι).appLE V ⊤ hle (μ.a.appLE (Δ.U a) V h c) *
      (e.hom ≫ V.ι).appLE V ⊤ hle (μ.B.cst V t), ?_⟩
    have k1 : μ.a.appLE (Δ.U a) V h (A.cst (Δ.U a) t₀) = μ.B.cst V t₀ := by
      unfold IntegralModel₂.cst
      exact (appLE_comp' μ.a A.f ⊤ (Δ.U a) V (le_top : Δ.U a ≤ A.f ⁻¹ᵁ ⊤) h _).trans
        (appLE_congr μ.ov _ _ _ _ _)
    have k2 : (e.hom ≫ V.ι).appLE V ⊤ hle (μ.B.cst V t₀) = globalConstant A'.f t₀ := by
      unfold IntegralModel₂.cst
      rw [cst_pull, Category.assoc, he]
    rw [← k2, ← k1, hc]
    simp only [map_mul, hσ', σ]
    ring
  have hsets : ∀ c : ℝ, {y : A'.Pt | ∃ x : μ.B.Pt, x.1 = y.1 ≫ e.hom ≫ V.ι ∧ x.map μ.a μ.ov ∈ {z | (r : ℝ) + c < Δ.deg j z}} =
      {y : A'.Pt | c < ν.v (y.ev (W := ⊤) (by simp) σ)} := by
    intro c
    ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, hd⟩
      rw [degσ ν Δ μ hle a j h t ht σ' hσ' t₀ ht₀ hσt₀ y x hx, hvt] at hd
      linarith
    · intro hy
      let x0 : μ.B.Pt := ⟨y.1 ≫ e.hom ≫ V.ι, by rw [Category.assoc, Category.assoc, he]; exact y.2⟩
      refine ⟨x0, rfl, ?_⟩
      show (r : ℝ) + c < Δ.deg j (x0.map μ.a μ.ov)
      rw [degσ ν Δ μ hle a j h t ht σ' hσ' t₀ ht₀ hσt₀ y x0 rfl, hvt]
      linarith
  obtain ⟨e₂, he₂, he₂₁, hP⟩ := hS O K hl hL ν A' n σ t₀ ht₀ hσt₀ e₁ he₁
  refine ⟨e₂, he₂, he₂₁, ?_⟩
  intro μ' o ee T₁ T₂ hee hT₁ hT₂ K' φ hφ
  obtain ⟨hM1, hM2, hM3, -, -, -, -⟩ := hM O K hl hL ν A J Δ
  have hr0 : (0 : ℝ) ≤ r := hvt ▸ traitValuation_nonneg ν t ht
  have hr0' : (0 : ℚ) ≤ r := by exact_mod_cast hr0
  obtain ⟨t₁, ht₁, hvt₁⟩ := ν.sur e₁ he₁.le
  obtain ⟨t₂, ht₂, hvt₂⟩ := ν.sur e₂ he₂.le
  obtain ⟨μ₁, o₁, hcut, -⟩ := hM1 μ' {(j, r + e₁), (j, r + e₂)} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp <;> linarith)
  obtain ⟨μ₂, o₂, hfl⟩ := hF1 μ₁
  have hc₁ : μ₂.Cut Δ j (r + e₁) := (hM2 μ₂ μ₁ o₂).2.2.1 _ _ (hcut _ (Finset.mem_insert_self _ _))
  have hc₂ : μ₂.Cut Δ j (r + e₂) := (hM2 μ₂ μ₁ o₂).2.2.1 _ _ (hcut _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  obtain ⟨o₃, ho₃, -⟩ := (hM2 μ₁ μ' o₁).2.2.2.2.1 μ₂ o₂
  obtain ⟨o₄, ho₄, -⟩ := (hM2 μ' μ o).2.2.2.2.1 μ₂ o₃
  obtain ⟨T₂', hT₂'⟩ := (hM3 μ₂ j _ hc₂).1
  have hT₁' := (hM2 μ₂ μ' o₃).2.2.2.1 _ _ hT₁
  have hT₂'' := (hM2 μ₂ μ' o₃).2.2.2.1 _ _ hT₂
  obtain ⟨μV, e', he', hcomm, hflV, hrep, hK⟩ := hR2 μ₂ o₄
  have hpt := fun (B : IntegralModel₂ O K) => ((hA O K hl hL).1 B).2.2.2.2.2.2.2.2
  obtain ⟨K₀, φ₀, -, hφ₀⟩ := DerivedArrowOver.exists_push μ₂.B.g (cN N μ₂.B.G) 0
  have hb₀ : Bdd K₀ := hφ₀.bdd (bounded_single₂ _)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : DerivedArrowOver o₃.r 0 K₀ K', ψ.IsPush :=
    have := (hM2 μ₂ μ' o₃).2.1
    pushMap N o₃.r μ₂.B.g μ'.B.g o₃.d o₃.wd φ₀ hφ₀ φ hφ
  obtain ⟨K₃, φ₃, χ, hφ₃, hχ⟩ := hK φ₀ hφ₀
  have hfV : Flat μV.B.f := hflV hfl
  have rep1 := hrep _ _ hT₁'
  have rep2 := hrep _ _ hT₂'
  have hs1 : {y : A'.Pt | ∃ x : μ.B.Pt, x.1 = y.1 ≫ e.hom ≫ V.ι ∧ x.map μ.a μ.ov ∈ {y | (r : ℝ) + e₁ < Δ.deg j y}} =
      {y : A'.Pt | (e₁ : ℝ) < ν.v (y.ev (W := ⊤) (by simp) σ)} := hsets e₁
  have hs2 : {y : A'.Pt | ∃ x : μ.B.Pt, x.1 = y.1 ≫ e.hom ≫ V.ι ∧ x.map μ.a μ.ov ∈ {y | ((r + e₂ : ℚ) : ℝ) < Δ.deg j y}} =
      {y : A'.Pt | (e₂ : ℝ) < ν.v (y.ev (W := ⊤) (by simp) σ)} := by
    rw [← hsets e₂]; push_cast; rfl
  rw [hs1] at rep1
  rw [hs2] at rep2
  have hqp : (e'.hom ≫ (o₄.r ⁻¹ᵁ V).ι) ≫ o₄.r = μV.a ≫ e.hom ≫ V.ι := by
    rw [← Category.assoc μV.a, hcomm, Category.assoc, Category.assoc, morphismRestrict_ι]
  have : Flat ((e'.hom ≫ (o₄.r ⁻¹ᵁ V).ι) ≫ μ₂.B.f) := by rw [Category.assoc, he']; exact hfV
  have hdl1 : LocallyDvdComparable μV.B.f (μV.a.appTop σ) t₁ := by
    have := locallyComparable_of_cut ν Δ μ a j h t ht r hvt σ' hσ' hle o₄ _ μV.a hqp e₁ t₁ ht₁ hvt₁ hc₁
    rwa [Category.assoc, he'] at this
  have hdl2 : LocallyDvdComparable μV.B.f (μV.a.appTop σ) t₂ := by
    have := locallyComparable_of_cut ν Δ μ a j h t ht r hvt σ' hσ' hle o₄ _ μV.a hqp e₂ t₂ ht₂ hvt₂ hc₂
    rwa [Category.assoc, he'] at this
  have hdie := hP μV e₂ t₁ t₂ he₂ le_rfl ht₁ ht₂ hvt₁ hvt₂ hdl1 hdl2 _ _ rep1 rep2 φ₃ hφ₃
  have hpb : IsPullback (e'.hom ≫ (o₄.r ⁻¹ᵁ V).ι) μV.a o₄.r (e.hom ≫ V.ι) := by
    refine (isPullback_morphismRestrict o₄.r V).flip.of_iso e'.symm (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp only [Iso.symm_hom]
      rw [Iso.eq_inv_comp, ← Category.assoc, ← hcomm, Category.assoc, e.hom_inv_id, Category.comp_id]
    · simp
    · simp
  have hZ : (e.hom ≫ V.ι) ⁻¹' W = SectionZeroSet σ := by
    have hmd := ((hA O K hl hL).2.2.2.1 A' μ.B (e.hom ≫ V.ι) (μ.B.sq.lift (A'.g ≫ e.hom ≫ V.ι) A'.fG
      (by rw [Category.assoc, Category.assoc, he, A'.sq.w])) (μ.B.sq.lift_fst _ _ _)).2
      (by rw [Category.assoc]; exact he)
    refine closed_eq (hpt A') (hW.1.preimage (e.hom ≫ V.ι).continuous) (A'.M.basicOpen σ).isOpen.isClosed_compl
      (fun x hx => hmd.2 ▸ hW.2.1 hx) (sectionZeroSet_subset_sp σ t₀ ht₀ hσt₀) fun y => ?_
    let x0 : μ.B.Pt := ⟨y.1 ≫ e.hom ≫ V.ι, by rw [Category.assoc, Category.assoc, he]; exact y.2⟩
    have k1 : y.red.pt ∈ (e.hom ≫ V.ι) ⁻¹' W ↔ x0.red.pt ∈ W := Iff.rfl
    rw [k1, hW.2.2 x0]
    show (r : ℝ) < Δ.deg j (x0.map μ.a μ.ov) ↔ y.red.pt ∉ A'.M.basicOpen σ
    rw [degσ ν Δ μ hle a j h t ht σ' hσ' t₀ ht₀ hσt₀ y x0 rfl, hvt, mem_basic y (by simp) σ,
      unit_iff ν _ (ev_ne y σ t₀ ht₀ hσt₀), not_not]
    constructor <;> intro hh <;> linarith
  have hsub : o₃.r ⁻¹' T₁ ⊆ T₂' := repMono hT₁' hT₂' (fun y hy => by
    have h1 : (e₂ : ℝ) ≤ e₁ := by exact_mod_cast he₂₁
    simp only [Set.mem_ofPred_eq] at hy ⊢; push_cast; linarith) (hpt μ₂.B)
  have hsub2 : T₂' ⊆ o₃.r ⁻¹' T₂ := repMono hT₂' hT₂'' (fun y hy => by
    have h1 : (ee : ℝ) ≤ e₂ := by exact_mod_cast hee
    simp only [Set.mem_ofPred_eq] at hy ⊢
    push_cast at hy
    linarith) (hpt μ₂.B)
  have hsub3 : T₁ ⊆ T₂ := repMono hT₁ hT₂ (fun y hy => by
    simp only [Set.mem_ofPred_eq] at hy ⊢; have : (ee : ℝ) ≤ e₁ := by exact_mod_cast hee.trans he₂₁
    linarith) (hpt μ'.B)
  have hon := hD.on (e'.hom ≫ (o₄.r ⁻¹ᵁ V).ι) (e.hom ≫ V.ι) μV.a o₄.r χ W (o₃.r ⁻¹' T₁) T₂' hpb hb₀ hχ hW.1
    hT₁'.1 hT₂'.1 hsub (by rw [hZ]; exact hdie)
  have hmo := hD.mono _ _ _ _ hb₀ hW.1 hT₁'.1 hT₂'.1 subset_rfl hsub hsub2 hon
  have hrange : Set.range (e'.hom ≫ (o₄.r ⁻¹ᵁ V).ι) = o₃.r ⁻¹' Set.range (o.r ⁻¹ᵁ V).ι := by
    have h1 : Set.range (e'.hom ≫ (o₄.r ⁻¹ᵁ V).ι) = Set.range (o₄.r ⁻¹ᵁ V).ι := by
      ext x; constructor
      · rintro ⟨y, rfl⟩; exact ⟨e'.hom y, by simp⟩
      · rintro ⟨y, rfl⟩; exact ⟨e'.inv y, by simp [← Scheme.Hom.comp_apply]⟩
    rw [h1, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    ext x; simp [ho₄]
  have hoi : IsOpenImmersion (e'.hom ≫ (o₄.r ⁻¹ᵁ V).ι) := inferInstance
  generalize e'.hom ≫ (o₄.r ⁻¹ᵁ V).ι = v at hmo hrange hoi
  rw [ho₄] at hmo
  exact hD.dom v (o.r ⁻¹ᵁ V).ι o₃.r o.r ψ W T₁ T₂ o₃.pbc hb₀ hψ hW.1 hT₁.1 hT₂.1 hsub3 hrange hmo
end PushforwardComparisonArrow
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
def GaloisPushforwardDevissage : Prop := ∀ (p k : ℕ) (X₀ X : SmallScheme₂) (π : X ⟶ X₀) [IsFinite π] [Etale π] [Surjective π] (Δ : Type) [Group Δ]
  [Finite Δ] (σ : Δ → (X ⟶ X)), p.Prime → 0 < k → IsPGroup p Δ → UniformisedCompactification.IsGal π σ → ∀ (Pr : D (ZMod (p ^ k)) X₀ → Prop),
  (∀ (K L : D (ZMod (p ^ k)) X₀) (a : DerivedArrowOver (𝟙 X₀) 0 K L), a.IsCartesianOfDegree → Pr L → Pr K) →
  (∀ (K₁ K₂ K₃ : D (ZMod (p ^ k)) X₀), Tri K₁ K₂ K₃ → Pr K₁ → Pr K₃ → Pr K₂) →
  (∀ N : ModuleCat.{0} (ZMod (p ^ k)), Nat.card N = p → Pr ((singleTerm₂ _ X₀).obj ((cst _ X₀).obj N))) →
  ∀ (P : D (ZMod (p ^ k)) X₀) (φ : DerivedArrowOver π 0 (done _ X) P), φ.IsPush → Pr P
def CohomologyCoefficientChange : Prop := ∀ (p k : ℕ) (N : ModuleCat.{0} (ZMod (p ^ k))), p.Prime → 0 < k → Nat.card N = p →
  ∃ e : ∀ (X : SmallScheme₂) (b : ℤ), EtaleHypercohomology (done (ZMod p) X) b ≃+ EtaleHypercohomology ((singleTerm₂ _ X).obj ((cst (ZMod (p ^ k)) X).obj N)) b,
    ∀ (X Y : SmallScheme₂) (f : X ⟶ Y) (b : ℤ) (x : EtaleHypercohomology (done (ZMod p) Y) b), e X b (puL (ZMod p) f b x) = (DerivedArrowOver.cst f N).act (e Y b x) b
def DerivedCoefficientChange : Prop := ∀ (p k : ℕ) (N : ModuleCat.{0} (ZMod (p ^ k))), p.Prime → 0 < k → Nat.card N = p →
  ∀ (Z U Y : SmallScheme₂) (u : U ⟶ Z) [IsOpenImmersion u] (π : Y ⟶ U) [IsFinite π] (b : ℤ),
  (∀ (P : D (ZMod p) U) (φ : DerivedArrowOver π 0 (done _ Y) P), φ.IsPush → ∀ (J : D (ZMod p) Z) (e : DerivedArrowOver u 0 P J), e.IsExt0 →
    Subsingleton (EtaleHypercohomology J b)) →
  ∀ (P : D (ZMod (p ^ k)) U) (φ : DerivedArrowOver π 0 ((singleTerm₂ _ Y).obj ((cst _ Y).obj N)) P), φ.IsPush →
    ∀ (J : D (ZMod (p ^ k)) Z) (e : DerivedArrowOver u 0 P J), e.IsExt0 → Subsingleton (EtaleHypercohomology J b)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace GaloisCoverBaseChange
def galoisActionBaseChange {X₀ X Y₀ Y : SmallScheme₂} {π : X ⟶ X₀} {πA : Y ⟶ Y₀} {a : Y ⟶ X} {a₀ : Y₀ ⟶ X₀}
    (hpb : IsPullback a πA π a₀) {Δ : Type} [Group Δ] (σ : Δ → (X ⟶ X)) (hov : ∀ δ, σ δ ≫ π = π) (δ : Δ) :
    Y ⟶ Y :=
  hpb.lift (a ≫ σ δ) πA (by rw [Category.assoc, hov, hpb.w])

theorem galoisActionBaseChange_fst {X₀ X Y₀ Y : SmallScheme₂} {π : X ⟶ X₀} {πA : Y ⟶ Y₀} {a : Y ⟶ X} {a₀ : Y₀ ⟶ X₀}
    (hpb : IsPullback a πA π a₀) {Δ : Type} [Group Δ] (σ : Δ → (X ⟶ X)) (hov : ∀ δ, σ δ ≫ π = π) (δ : Δ) :
    galoisActionBaseChange hpb σ hov δ ≫ a = a ≫ σ δ := hpb.lift_fst _ _ _

theorem galoisActionBaseChange_snd {X₀ X Y₀ Y : SmallScheme₂} {π : X ⟶ X₀} {πA : Y ⟶ Y₀} {a : Y ⟶ X} {a₀ : Y₀ ⟶ X₀}
    (hpb : IsPullback a πA π a₀) {Δ : Type} [Group Δ] (σ : Δ → (X ⟶ X)) (hov : ∀ δ, σ δ ≫ π = π) (δ : Δ) :
    galoisActionBaseChange hpb σ hov δ ≫ πA = πA := hpb.lift_snd _ _ _

end GaloisCoverBaseChange
open GaloisCoverBaseChange in
theorem exists_isGal_baseChange {X₀ X Y₀ Y : SmallScheme₂} {π : X ⟶ X₀} {πA : Y ⟶ Y₀} {a : Y ⟶ X} {a₀ : Y₀ ⟶ X₀}
    (hpb : IsPullback a πA π a₀) {Δ : Type} [Group Δ] {σ : Δ → (X ⟶ X)} (hG : UniformisedCompactification.IsGal π σ) :
    ∃ σ' : Δ → (Y ⟶ Y), UniformisedCompactification.IsGal πA σ' := by
  refine ⟨galoisActionBaseChange hpb σ hG.ovr, ⟨fun δ => galoisActionBaseChange_snd hpb σ hG.ovr δ, ?_, ?_, ?_⟩⟩
  · apply hpb.hom_ext
    · rw [galoisActionBaseChange_fst, hG.one, Category.comp_id, Category.id_comp]
    · rw [galoisActionBaseChange_snd, Category.id_comp]
  · intro δ δ'
    apply hpb.hom_ext
    · rw [galoisActionBaseChange_fst, Category.assoc, galoisActionBaseChange_fst, ← Category.assoc, galoisActionBaseChange_fst, Category.assoc, hG.mul]
    · rw [galoisActionBaseChange_snd, Category.assoc, galoisActionBaseChange_snd, galoisActionBaseChange_snd]
  · intro y y' hy
    have hy₂ : y' ≫ a ≫ π = (y.x ≫ a) ≫ π := by
      simp only [Category.assoc, hpb.w]; rw [reassoc_of% hy]
    obtain ⟨δ, hδ, hu⟩ := hG.tors (y.map a) (y' ≫ a) (by change (y' ≫ a) ≫ π = (y.x ≫ a) ≫ π; rw [Category.assoc]; exact hy₂)
    have key : ∀ δ₂ : Δ, y.x ≫ galoisActionBaseChange hpb σ hG.ovr δ₂ = y' ↔ (y.map a).x ≫ σ δ₂ = y' ≫ a := by
      intro δ₂
      constructor
      · intro h
        show (y.x ≫ a) ≫ σ δ₂ = y' ≫ a
        rw [← h, Category.assoc, Category.assoc, galoisActionBaseChange_fst]
      · intro h
        change (y.x ≫ a) ≫ σ δ₂ = y' ≫ a at h
        apply hpb.hom_ext
        · rw [Category.assoc, galoisActionBaseChange_fst, ← Category.assoc, h]
        · rw [Category.assoc, galoisActionBaseChange_snd, hy]
    exact ⟨δ, (key δ).2 hδ, fun δ₂ h => hu δ₂ ((key δ₂).1 h)⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ConstantSheafSpecialisation
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
def IsSpecialisationBijective (i : Y ⟶ X) (K : D Λ X) : Prop := (DerivedArrowOver.cartesianArrow i K).Acyc

theorem acyc_of_isCartesian_id {K L : D Λ X} {α : DerivedArrowOver (𝟙 X) 0 K L} (h : α.IsCartesianOfDegree) : α.Acyc :=
  ((DerivedArrowOver.isPush_iff_isCartesianOfDegree α).2 h).acyc

theorem isSpecialisationBijective_of_cartesian (i : Y ⟶ X) {K L : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 K L) (hα : α.IsCartesianOfDegree) (hL : IsSpecialisationBijective i L) : IsSpecialisationBijective i K := by
  obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree i L).bij (𝟙 Y) i (by simp) 0 0 (add_zero 0) ((derivedEtalePullback Λ i).obj K)).2
    ((DerivedArrowOver.cartesianArrow i K).comp α i 0 (by simp) (add_zero 0))
  dsimp only at hβ
  have hc0 : (β.comp (DerivedArrowOver.cartesianArrow i L) i 0 (by simp) (add_zero 0)).IsCartesianOfDegree := by
    rw [hβ]; exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree i K) hα (by simp) (add_zero 0)
  have hc : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (by simp) (add_zero 0) hc0 (DerivedArrowOver.cart_isCartesianOfDegree i L)
  have h2 := DerivedArrowOver.Acyc.comp (ef := i) (d := 0) (acyc_of_isCartesian_id hc) hL (by simp) (add_zero 0)
  rw [hβ] at h2
  exact DerivedArrowOver.Acyc.of_comp_right _ _ h2 (acyc_of_isCartesian_id hα)

theorem isSpecialisationBijective_of_triangle (i : Y ⟶ X) {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃) (h₁ : IsSpecialisationBijective i K₁) (h₃ : IsSpecialisationBijective i K₃) : IsSpecialisationBijective i K₂ := by
  obtain ⟨T₀, hA⟩ := Tri.exists_pull (T' := T) i (DerivedArrowOver.cartesianArrow i K₁) (DerivedArrowOver.cartesianArrow i K₂) (DerivedArrowOver.cartesianArrow i K₃)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  exact hA.acyc₂ h₁ h₃

theorem isSpecialisationBijective_const (i : Y ⟶ X) (N : ModuleCat.{0} Λ) (hN : (DerivedArrowOver.cst i N).Acyc) :
    IsSpecialisationBijective i ((singleTerm₂ Λ X).obj ((EtaleCohomologyTheory.cst Λ X).obj N)) := by
  obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree i ((singleTerm₂ Λ X).obj ((EtaleCohomologyTheory.cst Λ X).obj N))).bij (𝟙 Y) i (by simp) 0 0
    (add_zero 0) ((singleTerm₂ Λ Y).obj ((EtaleCohomologyTheory.cst Λ Y).obj N))).2 (DerivedArrowOver.cst i N)
  dsimp only at hβ
  have hc0 : (β.comp (DerivedArrowOver.cartesianArrow i _) i 0 (by simp) (add_zero 0)).IsCartesianOfDegree := by
    rw [hβ]; exact DerivedArrowOver.cst_isCartesianOfDegree N
  have hc : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (by simp) (add_zero 0) hc0 (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  rw [← hβ] at hN
  exact DerivedArrowOver.Acyc.of_comp_left _ _ hN (acyc_of_isCartesian_id hc)

theorem cst_acyc (hR : CohomologyCoefficientChange) {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (N : ModuleCat.{0} (ZMod (p ^ k)))
    (hN : Nat.card N = p) (i : Y ⟶ X) (hΦ : ∀ b : ℤ, Function.Bijective (puL (ZMod p) i b)) :
    (DerivedArrowOver.cst i N).Acyc := by
  obtain ⟨e, he⟩ := hR p k N hp hk hN
  intro n k' h
  have hk' : k' = n := by omega
  subst hk'
  have hfun : (fun c => (DerivedArrowOver.cst i N).act c k') = (e Y k') ∘ (puL (ZMod p) i k') ∘ (e X k').symm := by
    funext c
    simp only [Function.comp_apply]
    rw [he Y X i k' ((e X k').symm c), AddEquiv.apply_symm_apply]
  rw [hfun]
  exact (e Y k').bijective.comp ((hΦ k').comp (e X k').symm.bijective)

end ConstantSheafSpecialisation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open MiddleDegreeVanishing
namespace SpecialFibreMap
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ}
def specialFibreMap₂ (A₀ A : SmoothAmbientOverTrait O K n) (πA : A.X ⟶ A₀.X) (hf : πA ≫ A₀.f = A.f) : A.Xs ⟶ A₀.Xs :=
  A₀.sqs.lift (A.i ≫ πA) A.fs (by rw [Category.assoc, hf]; exact A.sqs.w)

theorem specialFibreMap₂_sq (A₀ A : SmoothAmbientOverTrait O K n) (πA : A.X ⟶ A₀.X) (hf : πA ≫ A₀.f = A.f) :
    IsPullback A.i (specialFibreMap₂ A₀ A πA hf) πA A₀.i := by
  refine IsPullback.of_bot ?_ (A₀.sqs.lift_fst _ _ _).symm A₀.sqs
  rw [specialFibreMap₂, A₀.sqs.lift_snd, hf]
  exact A.sqs

end SpecialFibreMap
open SpecialFibreMap in
theorem spcDeep (hD : GaloisPushforwardDevissage) (hR : CohomologyCoefficientChange) : SpecialisationAtGaloisLevel := by
  intro O K _ _ _ _ n p k A₀ A πA _ _ _ X₀ X π a₀ a Δ _ _ σ hp hpg hG hpb hf _ hΦ hk b
  obtain ⟨σ', hG'⟩ := exists_isGal_baseChange hpb hG
  have sq := specialFibreMap₂_sq A₀ A πA hf
  obtain ⟨P, φ, hφ, -, -⟩ := exists_push_integral πA (done (ZMod (p ^ k)) A.X)
  obtain ⟨φ', hBC⟩ := exists_isBC sq φ (DerivedArrowOver.u A.i) (DerivedArrowOver.cartesianArrow A₀.i P) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ' : φ'.IsPush := baseChangeAlong_integral πA A₀.i φ' φ _ _ hBC (bounded_single₂ _) hφ
  have hP : ConstantSheafSpecialisation.IsSpecialisationBijective A₀.i P := hD p k A₀.X A.X πA Δ σ' hp hk hpg hG' (ConstantSheafSpecialisation.IsSpecialisationBijective A₀.i)
    (fun _ _ α hα hL => ConstantSheafSpecialisation.isSpecialisationBijective_of_cartesian _ α hα hL) (fun _ _ _ T h₁ h₃ => ConstantSheafSpecialisation.isSpecialisationBijective_of_triangle _ T h₁ h₃)
    (fun N hN => ConstantSheafSpecialisation.isSpecialisationBijective_const _ N (ConstantSheafSpecialisation.cst_acyc hR hp hk N hN A₀.i hΦ)) P φ hφ
  have hsq : ∀ c : EtaleHypercohomology P b, puL (ZMod (p ^ k)) A.i b (φ.act c b (zero_add b)) = φ'.act ((DerivedArrowOver.cartesianArrow A₀.i P).act c b (zero_add b)) b (zero_add b) := by
    intro c
    change (DerivedArrowOver.u A.i).act (φ.act c b (zero_add b)) b (zero_add b) = _
    rw [DerivedArrowOver.act_act (DerivedArrowOver.u A.i) φ c (ef := A.i ≫ πA) rfl (zero_add b) (zero_add b) (add_zero 0), ← hBC.w,
      ← DerivedArrowOver.act_act φ' (DerivedArrowOver.cartesianArrow A₀.i P) c hBC.sq.w.symm (zero_add b) (zero_add b) (add_zero 0)]
  have hfun : ⇑(puL (ZMod (p ^ k)) A.i b) ∘ (fun c => φ.act c b (zero_add b)) =
      (fun d => φ'.act d b (zero_add b)) ∘ (fun c => (DerivedArrowOver.cartesianArrow A₀.i P).act c b (zero_add b)) := funext hsq
  have h₁ := hφ.acyc b b (zero_add b)
  have h₂ := hφ'.acyc b b (zero_add b)
  have h₃ := hP b b (zero_add b)
  have hc : Function.Bijective (⇑(puL (ZMod (p ^ k)) A.i b) ∘ (fun c => φ.act c b (zero_add b))) := by
    rw [hfun]; exact h₂.comp h₃
  exact (Function.Bijective.of_comp_iff _ h₁).1 hc
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace GaloisCoverVanishingProperty
variable {Λ : Type} [CommRing Λ]

def PrV (n : ℕ) {Y Z : SmallScheme₂} (U : Z.Opens) (π : Y ⟶ U.toScheme) (K : D Λ Y) : Prop :=
  Bdd K ∧ ∀ (P : D Λ U.toScheme) (φ : DerivedArrowOver π 0 K P), φ.IsPush → ∀ (J : D Λ Z) (e : DerivedArrowOver U.ι 0 P J), e.IsExt0 →
    ∀ b : ℤ, b < n → Subsingleton (EtaleHypercohomology J b)

theorem subsingleton_cohomology_iff_of_cartesian {Z : SmallScheme₂} {J J' : D Λ Z} {a : DerivedArrowOver (𝟙 Z) 0 J' J} (ha : a.IsCartesianOfDegree) (b : ℤ) :
    Subsingleton (EtaleHypercohomology J b) ↔ Subsingleton (EtaleHypercohomology J' b) :=
  (Equiv.ofBijective _ (((DerivedArrowOver.isPush_iff_isCartesianOfDegree a).2 ha).acyc b b (zero_add b))).subsingleton_congr

theorem push_cmp {X Y : SmallScheme₂} {f : X ⟶ Y} {K : D Λ X} {P P' : D Λ Y} {φ : DerivedArrowOver f 0 K P} {φ' : DerivedArrowOver f 0 K P'}
    (h : φ.IsPush) (h' : φ'.IsPush) : ∃ ι : DerivedArrowOver (𝟙 Y) 0 P P', ι.IsCartesianOfDegree ∧ φ.comp ι f 0 = φ' := by
  obtain ⟨ι, hι⟩ := (h 0 0 (add_zero 0) P').2 φ'
  have hι : φ.comp ι f 0 = φ' := hι
  refine ⟨ι, (DerivedArrowOver.isPush_iff_isCartesianOfDegree ι).1 (DerivedArrowOver.IsPush.of_comp (fg := f) (k := 0) (by simp) (by simp) ?_ h), hι⟩
  rw [hι]; exact h'

theorem exists_cartesian_extensionByZero_of_iso {Z : SmallScheme₂} {U : Z.Opens} {P P' : D Λ U.toScheme} {J J' : D Λ Z} {e : DerivedArrowOver U.ι 0 P J}
    {e' : DerivedArrowOver U.ι 0 P' J'} (he : e.IsExt0) (he' : e'.IsExt0) {ι : DerivedArrowOver (𝟙 _) 0 P P'} (hι : ι.IsCartesianOfDegree) :
    ∃ a : DerivedArrowOver (𝟙 Z) 0 J' J, a.IsCartesianOfDegree := by
  have sq : IsPullback U.ι (𝟙 _) (𝟙 Z) U.ι := IsPullback.id_vert U.ι
  have hχ : (ι.comp e' U.ι 0).IsCartesianOfDegree := hι.comp he'.1 (by simp) (by simp)
  obtain ⟨a, ha, -⟩ := he.bij sq (ι.comp e' U.ι 0) hχ 0 (DerivedArrowOver.id P)
  refine ⟨a, isCartesianOfDegree_of_open_of_vanOn a U.ι (ι.comp e' U.ι 0) hχ ?_ he'.2 he.2 ?_⟩
  · rw [ha]; exact (DerivedArrowOver.id_isCartesianOfDegree P).comp he.1 _ _
  · intro x hx; exact hx

theorem pushVanishing_of_subsingleton (n : ℕ) {Y Z : SmallScheme₂} (U : Z.Opens) (π : Y ⟶ U.toScheme) {K : D Λ Y} (hK : Bdd K)
    {P : D Λ U.toScheme} {φ : DerivedArrowOver π 0 K P} (hφ : φ.IsPush) {J : D Λ Z} {e : DerivedArrowOver U.ι 0 P J} (he : e.IsExt0)
    (h : ∀ b : ℤ, b < n → Subsingleton (EtaleHypercohomology J b)) : PrV n U π K := by
  refine ⟨hK, fun P' φ' hφ' J' e' he' b hb => ?_⟩
  obtain ⟨ι, hι, -⟩ := push_cmp hφ hφ'
  obtain ⟨a, ha⟩ := exists_cartesian_extensionByZero_of_iso he he' hι
  exact (subsingleton_cohomology_iff_of_cartesian ha b).1 (h b hb)

theorem pushVanishing_of_cartesian (n : ℕ) {Y Z : SmallScheme₂} (U : Z.Opens) (π : Y ⟶ U.toScheme) {K L : D Λ Y} {a : DerivedArrowOver (𝟙 Y) 0 K L}
    (ha : a.IsCartesianOfDegree) (hL : PrV n U π L) : PrV n U π K := by
  refine ⟨ha.bdd hL.1, fun P φ hφ J e he b hb => ?_⟩
  obtain ⟨α, hα⟩ := (ha.bij (𝟙 Y) (𝟙 Y) (by simp) 0 0 (by simp) L).2 (DerivedArrowOver.id L)
  have hα' : α.comp a (𝟙 Y) 0 = DerivedArrowOver.id L := hα
  have hαc : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := 𝟙 Y) (k := 0) (by simp) (by simp) (by rw [hα']; exact DerivedArrowOver.id_isCartesianOfDegree L) ha
  exact hL.2 P (α.comp φ π 0) (((DerivedArrowOver.isPush_iff_isCartesianOfDegree α).2 hαc).comp hφ (by simp) (by simp)) J e he b hb

theorem iso_of_zero {C : Type*} [Category C] [HasZeroMorphisms C] {A B : C} (f : A ⟶ B) (hA : IsZero A)
    (hB : IsZero B) : IsIso f := ⟨⟨hB.to_ A, hA.eq_of_src _ _, hB.eq_of_src _ _⟩⟩

theorem van_cone {Z : SmallScheme₂} {J₁ J₂ J₃ : D Λ Z} (T : Tri J₁ J₂ J₃) {S : Set Z} (h₁ : VanOn J₁ S)
    (h₂ : VanOn J₂ S) : VanOn J₃ S := by
  intro x hx
  obtain ⟨T₀, -⟩ := Tri.exists_pull T x.x (DerivedArrowOver.cartesianArrow x.x J₁) (DerivedArrowOver.cartesianArrow x.x J₂) (DerivedArrowOver.cartesianArrow x.x J₃)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  refine T₀.isCartesianOfDegree_a_iff.1 ?_
  exact iso_of_zero _ (Functor.map_isZero _ (h₁ x hx)) (Functor.map_isZero _ (h₂ x hx))

theorem pushVanishing_of_triangle (n : ℕ) {Y Z : SmallScheme₂} (U : Z.Opens) (π : Y ⟶ U.toScheme) {K₁ K₂ K₃ : D Λ Y} (T : Tri K₁ K₂ K₃)
    (h₁ : PrV n U π K₁) (h₃ : PrV n U π K₃) : PrV n U π K₂ := by
  have hb₂ : Bdd K₂ := T.bdd₂ h₁.1 h₃.1
  refine ⟨hb₂, fun P φ₂ hφ₂ J₂ e₂ he₂ b hb => ?_⟩
  obtain ⟨L₁, L₃, T', φ₁, φ₃, -, p₁, p₃⟩ := push_tri T h₁.1 hb₂ hφ₂
  obtain ⟨J₁, e₁, he₁, -⟩ := exists_isExt0 U.ι L₁
  have sq : IsPullback U.ι (𝟙 _) (𝟙 Z) U.ι := IsPullback.id_vert U.ι
  obtain ⟨a, ha, -⟩ := he₁.bij sq e₂ he₂.1 0 T'.a
  obtain ⟨J₃, TJ, rfl⟩ := Tri.exists_cone a
  have ha' : T'.a.comp e₁ U.ι 0 = e₂.comp TJ.a U.ι 0 := ha.symm
  obtain ⟨e₃, A'⟩ := Tri.complete₃ T' TJ e₁ e₂ ha'
  have he₃ : e₃.IsExt0 := ⟨A'.isCartesian_three_of_one_two he₁.1 he₂.1, van_cone TJ he₁.2 he₂.2⟩
  have := h₁.2 L₁ φ₁ p₁ J₁ e₁ he₁ b hb
  have := h₃.2 L₃ φ₃ p₃ J₃ e₃ he₃ b hb
  suffices h : ∀ z : EtaleHypercohomology J₂ b, z = 0 from ⟨fun x y => by rw [h x, h y]⟩
  intro z
  obtain ⟨w, hw⟩ := TJ.ex₂ b (done Λ Z) z (Subsingleton.elim _ _)
  rw [← hw, Subsingleton.elim w 0, DerivedArrowOver.comp_zero]

theorem pushVanishing_const_of_card_eq_prime {n p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hR : DerivedCoefficientChange) {Y Z : SmallScheme₂} (U : Z.Opens)
    (π : Y ⟶ U.toScheme) [IsFinite π] (hV : UnitaryCusps.VanPush p n U π) (N : ModuleCat.{0} (ZMod (p ^ k))) (hN : Nat.card N = p) :
    PrV n U π ((singleTerm₂ _ Y).obj ((cst (ZMod (p ^ k)) Y).obj N)) := by
  refine ⟨bounded_single₂ _, fun P φ hφ J e he b hb => ?_⟩
  haveI := Fact.mk hp
  haveI : Coef (ZMod p) p 1 := ⟨hp, one_pos, ⟨ZMod.ringEquivCongr (pow_one p).symm⟩⟩
  exact hR p k N hp hk hN Z U.toScheme Y U.ι π b
    (fun P' φ' hφ' J' e' he' => hV (ZMod p) P' φ' hφ' J' e' he' b hb) P φ hφ J e he

end GaloisCoverVanishingProperty
open GaloisCoverVanishingProperty

theorem GaloisCoverVanishingProperty.pushVanishing_push_of_isPGroup_galois (hD : GaloisPushforwardDevissage) (hR : DerivedCoefficientChange) {n p k : ℕ} (hp : p.Prime) (hk : 0 < k) {Y₀ Y' Z : SmallScheme₂}
    (U : Z.Opens) (π₀ : Y₀ ⟶ U.toScheme) [IsFinite π₀] (hV : UnitaryCusps.VanPush p n U π₀) (q : Y' ⟶ Y₀) [IsFinite q] [Etale q]
    [Surjective q] {Δ : Type} [Group Δ] [Finite Δ] (σ : Δ → (Y' ⟶ Y')) (hΔ : IsPGroup p Δ) (hg : UniformisedCompactification.IsGal q σ)
    {P : D (ZMod (p ^ k)) Y₀} {φ : DerivedArrowOver q 0 (done _ Y') P} (hφ : φ.IsPush) : PrV n U π₀ P :=
  hD p k Y₀ Y' q Δ σ hp hk hΔ hg (PrV n U π₀) (fun _ _ _ ha hL => pushVanishing_of_cartesian n U π₀ ha hL)
    (fun _ _ _ T h₁ h₃ => pushVanishing_of_triangle n U π₀ T h₁ h₃) (fun N hN => pushVanishing_const_of_card_eq_prime hp hk hR U π₀ hV N hN) P φ hφ
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace RangeInclusionChain
open GaloisCoverVanishingProperty

theorem range_sub {V As Z₀ W : SmallScheme₂} {jV : V ⟶ As} (t : As ⟶ Z₀) (u : W ⟶ Z₀) [IsOpenImmersion u] (jU : V ⟶ pullback t u)
    (hU : jU ≫ pullback.fst t u = jV) : (Set.range jU)ᶜ ⊆ pullback.fst t u ⁻¹' (Set.range jV)ᶜ := by
  intro z hz hz'
  obtain ⟨v, hv⟩ := hz'
  apply hz
  refine ⟨v, (pullback.fst t u).isOpenEmbedding.injective ?_⟩
  rw [← hv, ← Scheme.Hom.comp_apply, hU]

theorem chain (hD : GaloisPushforwardDevissage) (hR : DerivedCoefficientChange) {n p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    {Z₀ Z Y₀ Y' As V : SmallScheme₂} [IsQuasiCompactSeparated Z₀] (U₀ : Z₀.Opens) (π₀ : Y₀ ⟶ U₀.toScheme) [IsFinite π₀] [Etale π₀]
    (πs : Z ⟶ Z₀) [IsFinite πs] (hV : UnitaryCusps.VanPush p n U₀ π₀)
    (q : Y' ⟶ Y₀) [IsFinite q] [Etale q] [Surjective q] {Δ : Type} [Group Δ] [Finite Δ] (σ : Δ → (Y' ⟶ Y'))
    (hΔ : IsPGroup p Δ) (hg : UniformisedCompactification.IsGal q σ)
    (g : As ⟶ Z) [IsProper g] (hpg : UniversalPushforwardBaseChange (ZMod (p ^ k)) g) (jV : V ⟶ As) [IsOpenImmersion jV]
    (m : V ⟶ Y₀) [IsProper m] (hm : m ≫ π₀ ≫ U₀.ι = jV ≫ g ≫ πs) (c : V ⟶ Y') (hcq : c ≫ q = m)
    (hc : (DerivedArrowOver.u (Λ := ZMod (p ^ k)) c).IsPush) {Jx : D (ZMod (p ^ k)) As} {ι : DerivedArrowOver (𝟙 As) 0 (done _ As) Jx}
    (hι : IsSub (Set.range jV)ᶜ ι) (b : ℤ) (hb : b < n) : Subsingleton (EtaleHypercohomology Jx b) := by
  have hιV : ((DerivedArrowOver.u jV).comp ι jV 0).IsExt0 := hι.isExt0 jV (DerivedArrowOver.cst_isCartesianOfDegree _)
  have hJb : Bdd Jx := ⟨0, hι.isGE 0⟩
  obtain ⟨J', Φ, hΦ, -⟩ := exists_push_n (g ≫ πs) Jx hJb 0
  have hpgs : UniversalPushforwardBaseChange (ZMod (p ^ k)) (g ≫ πs) := hpg.comp (universalPushforwardBaseChange_integral πs)
  have hvan : VanOn J' (Set.range U₀.ι)ᶜ := by
    refine vanOn_push_of_properBaseChange hpgs hJb hΦ hι.1 ?_
    intro z hz hzV
    obtain ⟨v, rfl⟩ := hzV
    apply hz
    refine ⟨π₀ (m v), ?_⟩
    have e : (m ≫ π₀ ≫ U₀.ι) v = (jV ≫ g ≫ πs) v := by rw [hm]
    simpa only [Scheme.Hom.comp_apply] using e
  have hxe : (DerivedArrowOver.cartesianArrow U₀.ι J').IsExt0 := ⟨DerivedArrowOver.cart_isCartesianOfDegree _ _, hvan⟩
  have sqU : IsPullback (pullback.fst (g ≫ πs) U₀.ι) (pullback.snd _ _) (g ≫ πs) U₀.ι :=
    IsPullback.of_hasPullback _ _
  obtain ⟨ΦU, hBC⟩ := exists_isBC sqU Φ (DerivedArrowOver.cartesianArrow (pullback.fst (g ≫ πs) U₀.ι) Jx) (DerivedArrowOver.cartesianArrow U₀.ι J')
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hΦU : ΦU.IsPush := baseChangeAlong_etale (g ≫ πs) U₀.ι ΦU Φ _ _ hBC hJb hΦ
  have hw : jV ≫ g ≫ πs = (m ≫ π₀) ≫ U₀.ι := by rw [Category.assoc, hm]
  let jU : V ⟶ pullback (g ≫ πs) U₀.ι := pullback.lift jV (m ≫ π₀) hw
  have hjU₁ : jU ≫ pullback.fst _ _ = jV := pullback.lift_fst _ _ _
  have hjU₂ : jU ≫ pullback.snd _ _ = m ≫ π₀ := pullback.lift_snd _ _ _
  obtain ⟨εU, hεU⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst (g ≫ πs) U₀.ι) Jx).bij jU jV hjU₁ 0 0 (by simp)
    (done _ V)).2 ((DerivedArrowOver.u jV).comp ι jV 0)
  have hεU' : εU.comp (DerivedArrowOver.cartesianArrow (pullback.fst (g ≫ πs) U₀.ι) Jx) jV 0 = (DerivedArrowOver.u jV).comp ι jV 0 := hεU
  have hεc : εU.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := jV) (k := 0) hjU₁ (by simp)
    (by rw [hεU']; exact hιV.1) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hεv : VanOn ((derivedEtalePullback _ (pullback.fst (g ≫ πs) U₀.ι)).obj Jx) (Set.range jU)ᶜ :=
    cpt_vanOn_mono (VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree _ _) hι.1) (range_sub _ _ jU hjU₁)
  have : IsProper (jU ≫ pullback.snd (g ≫ πs) U₀.ι) := by rw [hjU₂]; infer_instance
  have : IsProper jU := IsProper.of_comp jU (pullback.snd (g ≫ πs) U₀.ι)
  have : Mono (jU ≫ pullback.fst (g ≫ πs) U₀.ι) := by rw [hjU₁]; infer_instance
  have : Mono jU := mono_of_mono jU (pullback.fst (g ≫ πs) U₀.ι)
  have : IsClosedImmersion jU := (IsClosedImmersion.iff_isProper_and_mono jU).2 ⟨inferInstance, inferInstance⟩
  have hεp : εU.IsPush := hεc.isPush_closed hεv
  have hXi : (εU.comp ΦU (m ≫ π₀) 0 hjU₂).IsPush := hεp.comp hΦU hjU₂ (by simp)
  obtain ⟨Pq, φq, hφq, -⟩ := exists_push_n q (done (ZMod (p ^ k)) Y') (bounded_single₂ _) 0
  have hPi : ((DerivedArrowOver.u c).comp φq m 0 hcq).IsPush := hc.comp hφq hcq (by simp)
  obtain ⟨φ', hφ'⟩ := (hPi.bij π₀ (m ≫ π₀) (by rw [← hcq, Category.assoc]) 0 0 (by simp) _).2 (εU.comp ΦU (m ≫ π₀) 0 hjU₂)
  have hφ'' : ((DerivedArrowOver.u c).comp φq m 0 hcq).comp φ' (m ≫ π₀) 0 = εU.comp ΦU (m ≫ π₀) 0 hjU₂ := hφ'
  have hφp : φ'.IsPush := DerivedArrowOver.IsPush.of_comp (fg := m ≫ π₀) (k := 0) rfl (by simp) (by rw [hφ'']; exact hXi) hPi
  have hP := (pushVanishing_push_of_isPGroup_galois hD hR hp hk U₀ π₀ hV q σ hΔ hg hφq).2 _ φ' hφp J' _ hxe b hb
  exact (Equiv.ofBijective _ (hΦ.acyc b b (zero_add b))).subsingleton_congr.1 hP

end RangeInclusionChain
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
def RegularStalkData {Λ : Type} [CommRing Λ] {Y : SmallScheme₂} {Δ : Type} [Group Δ] (F : Sh Λ Y) (ρ : Δ → (F ⟶ F))
    (η : one Λ Y ⟶ F) {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Sp Ω ⟶ Y) : Prop :=
  ∃ (E : (Δ → Λ) ≃ₗ[Λ] (stalk Λ x).obj F) (u : (stalk Λ x).obj (one Λ Y)),
    (∀ δ f, (stalk Λ x).map (ρ δ) (E f) = E fun γ => f (δ * γ)) ∧
    Function.Bijective (fun a : Λ => a • u) ∧ ∀ a : Λ, (stalk Λ x).map η (a • u) = E fun _ => a
def GaloisPushforwardStalk : Prop := ∀ (p k : ℕ) (X₀ X : SmallScheme₂) (π : X ⟶ X₀) [IsFinite π] [Etale π] [Surjective π] (Δ : Type)
  [Group Δ] [Finite Δ] (σ : Δ → (X ⟶ X)), p.Prime → 0 < k → UniformisedCompactification.IsGal π σ →
  ∀ (F : Sh (ZMod (p ^ k)) X₀) (ψ : DerivedArrowOver π 0 (done _ X) ((singleTerm₂ _ X₀).obj F)), ψ.IsPush →
  ∃ (ρ : Δ → (F ⟶ F)) (η : one _ X₀ ⟶ F), ρ 1 = 𝟙 F ∧ (∀ δ δ', ρ (δ * δ') = ρ δ ≫ ρ δ') ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ X₀), RegularStalkData F ρ η x
def PGroupSheafDevissage : Prop := ∀ (p k : ℕ) (Y : SmallScheme₂) (Δ : Type) [Group Δ] [Finite Δ], p.Prime → 0 < k → IsPGroup p Δ →
  ∀ (F : Sh (ZMod (p ^ k)) Y) (ρ : Δ → (F ⟶ F)) (η : one _ Y ⟶ F), ρ 1 = 𝟙 F →
  (∀ δ δ', ρ (δ * δ') = ρ δ ≫ ρ δ') → (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Y), RegularStalkData F ρ η x) →
  ∀ (Pr : D (ZMod (p ^ k)) Y → Prop),
  (∀ (K L : D (ZMod (p ^ k)) Y) (a : DerivedArrowOver (𝟙 Y) 0 K L), a.IsCartesianOfDegree → Pr L → Pr K) →
  (∀ (K₁ K₂ K₃ : D (ZMod (p ^ k)) Y), Tri K₁ K₂ K₃ → Pr K₁ → Pr K₃ → Pr K₂) →
  (∀ N : ModuleCat.{0} (ZMod (p ^ k)), Nat.card N = p → Pr ((singleTerm₂ _ Y).obj ((cst _ Y).obj N))) →
  Pr ((singleTerm₂ _ Y).obj F)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory ZeroObject
noncomputable section
namespace NearbyCycles
namespace StalkwiseShortExact
variable {Λ : Type} [CommRing Λ] {Y : SmallScheme₂}
abbrev ptField (y : Y) : Type := AlgebraicClosure (Y.residueField y)
def ptAlg (y : Y) : Sp (ptField y) ⟶ Y :=
  Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) (ptField y))) ≫ Y.fromSpecResidueField y
theorem pt_cover : ⋃ y : Y, Set.range (ptAlg y) = Set.univ := by
  refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨y, ⟨IsLocalRing.closedPoint _, ?_⟩⟩
  exact Scheme.fromSpecResidueField_apply y _
theorem isIso_of_bij {F G : Sh Λ Y} (f : F ⟶ G)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Y), Function.Bijective ((stalk Λ x).map f)) :
    IsIso f :=
  isIso_of_stalks_3a Λ ptAlg pt_cover f fun y => (ConcreteCategory.isIso_iff_bijective _).2 (h _ (ptAlg y))
theorem isZero_of_sub (G : Sh Λ Y)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Y), Subsingleton ((stalk Λ x).obj G)) : IsZero G :=
  isZero_of_family_3a Λ ptAlg pt_cover G fun y => by
    have := h _ (ptAlg y)
    exact ModuleCat.isZero_of_subsingleton _
theorem exact_of_stalk_exact (S : ShortComplex (Sh Λ Y))
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Y), (S.map (stalk Λ x)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  refine isZero_of_family_3a Λ ptAlg pt_cover _ fun y => ?_
  exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).1 (h _ (ptAlg y))) (S.mapHomologyIso (stalk Λ (ptAlg y))).symm
theorem mono_of_inj {F G : Sh Λ Y} (f : F ⟶ G)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Y), Function.Injective ((stalk Λ x).map f)) :
    Mono f := by
  have : (ShortComplex.mk (0 : (0 : Sh Λ Y) ⟶ F) f zero_comp).Exact := exact_of_stalk_exact _ fun Ω _ _ x => by
    rw [ShortComplex.exact_iff_mono _ ((stalk Λ x).map_zero _ _)]
    exact (ModuleCat.mono_iff_injective _).2 (h Ω x)
  exact (ShortComplex.exact_iff_mono _ rfl).1 this
theorem epi_of_surj {F G : Sh Λ Y} (f : F ⟶ G)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Y), Function.Surjective ((stalk Λ x).map f)) :
    Epi f := by
  have : (ShortComplex.mk f (0 : G ⟶ 0) comp_zero).Exact := exact_of_stalk_exact _ fun Ω _ _ x => by
    rw [ShortComplex.exact_iff_epi _ ((stalk Λ x).map_zero _ _)]
    exact (ModuleCat.epi_iff_surjective _).2 (h Ω x)
  exact (ShortComplex.exact_iff_epi _ rfl).1 this
theorem shortExact_of_stalks (S : ShortComplex (Sh Λ Y))
    (h₁ : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Y), Function.Injective ((stalk Λ x).map S.f))
    (h₂ : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Y), ∀ b, (stalk Λ x).map S.g b = 0 →
      ∃ a, (stalk Λ x).map S.f a = b)
    (h₃ : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Y), Function.Surjective ((stalk Λ x).map S.g)) :
    S.ShortExact where
  exact := exact_of_stalk_exact S fun Ω _ _ x => (ShortComplex.moduleCat_exact_iff _).2 (h₂ Ω x)
  mono_f := mono_of_inj _ h₁
  epi_g := epi_of_surj _ h₃
end StalkwiseShortExact
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace StalkKernelProduct
variable {Λ : Type} [CommRing Λ] {Y : SmallScheme₂} {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Sp Ω ⟶ Y)
theorem stalk_kernel_injective_and_exact {F G : Sh Λ Y} (g : F ⟶ G) :
    Function.Injective ((stalk Λ x).map (kernel.ι g)) ∧
    ∀ v, (stalk Λ x).map g v = 0 → ∃ w, (stalk Λ x).map (kernel.ι g) w = v := by
  have hc := KernelFork.mapIsLimit _ (kernelIsKernel g) (stalk Λ x)
  refine ⟨(ModuleCat.mono_iff_injective _).1 (Fork.IsLimit.mono hc), fun v hv => ?_⟩
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hc (ModuleCat.ofHom (LinearMap.ker ((stalk Λ x).map g).hom).subtype)
    (by
      ext ⟨w, hw⟩
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, Submodule.coe_subtype,
        ModuleCat.hom_zero, LinearMap.zero_apply]
      exact hw)
  refine ⟨l ⟨v, hv⟩, ?_⟩
  have := congrArg (fun m => m.hom ⟨v, hv⟩) hl
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, Submodule.coe_subtype] at this
  exact this
theorem stalk_map_pi_lift_eq_zero_iff {F : Sh Λ Y} {I : Type} [Finite I] (e : I → (F ⟶ F)) (v : (stalk Λ x).obj F) :
    (stalk Λ x).map (Pi.lift e) v = 0 ↔ ∀ i, (stalk Λ x).map (e i) v = 0 := by
  constructor
  · intro h i
    have := congrArg ((stalk Λ x).map (Pi.π (fun _ : I => F) i)) h
    rwa [← ConcreteCategory.comp_apply, ← Functor.map_comp, CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π, map_zero] at this
  · intro h
    have hE := isLimitOfPreserves (stalk Λ x) (limit.isLimit (Discrete.functor fun _ : I => F))
    refine Concrete.isLimit_ext _ hE _ _ fun ⟨i⟩ => ?_
    simp only [Functor.mapCone_π_app, limit.cone_π, map_zero]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    have : Pi.lift e ≫ limit.π (Discrete.functor fun _ : I => F) ⟨i⟩ = e i := CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π e i
    rw [this]; exact h i
end StalkKernelProduct
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace EndomorphismPowerKernel
open StalkwiseShortExact StalkKernelProduct
variable {Λ : Type} [CommRing Λ] {Y : SmallScheme₂}
theorem eq_zero_of_stalk_map_eq_zero {F G : Sh Λ Y} (f : F ⟶ G)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Y) v, (stalk Λ x).map f v = 0) : f = 0 := by
  have : Epi (kernel.ι f) := epi_of_surj _ fun Ω _ _ x v => (stalk_kernel_injective_and_exact x f).2 v (h Ω x v)
  exact (cancel_epi (kernel.ι f)).1 (by simp)
variable {F : Sh Λ Y} (d : F ⟶ F)
def dpow : ℕ → (F ⟶ F)
  | 0 => 𝟙 F
  | j + 1 => dpow j ≫ d
variable {I : Type} [Finite I] (e : I → (F ⟶ F))
def familyWithPower (j : ℕ) : Option I → (F ⟶ F) := fun o => o.elim (dpow d j) e
abbrev kernelInfPowerKernel (j : ℕ) : Sh Λ Y := kernel (Pi.lift (familyWithPower d e j))
section stk
variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Sp Ω ⟶ Y)
theorem stalk_map_dpow_succ (j : ℕ) (v) : (stalk Λ x).map (dpow d (j + 1)) v = (stalk Λ x).map d ((stalk Λ x).map (dpow d j) v) := by
  simp only [dpow, Functor.map_comp, ConcreteCategory.comp_apply]
theorem memW (j : ℕ) (v : (stalk Λ x).obj F) :
    (∃ w, (stalk Λ x).map (kernel.ι (Pi.lift (familyWithPower d e j))) w = v) ↔
    (∀ i, (stalk Λ x).map (e i) v = 0) ∧ (stalk Λ x).map (dpow d j) v = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h0 : (stalk Λ x).map (Pi.lift (familyWithPower d e j)) ((stalk Λ x).map (kernel.ι (Pi.lift (familyWithPower d e j))) w) = 0 := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, kernel.condition, Functor.map_zero]; rfl
    have := (stalk_map_pi_lift_eq_zero_iff x _ _).1 h0
    exact ⟨fun i => this (some i), this none⟩
  · rintro ⟨h1, h2⟩
    refine (stalk_kernel_injective_and_exact x _).2 v ((stalk_map_pi_lift_eq_zero_iff x _ _).2 fun o => ?_)
    cases o with
    | none => exact h2
    | some i => exact h1 i
theorem mem_range_stalk_kernel_iff (v : (stalk Λ x).obj F) :
    (∃ w, (stalk Λ x).map (kernel.ι (Pi.lift e)) w = v) ↔ ∀ i, (stalk Λ x).map (e i) v = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    refine (stalk_map_pi_lift_eq_zero_iff x _ _).1 ?_
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, kernel.condition, Functor.map_zero]; rfl
  · intro h
    exact (stalk_kernel_injective_and_exact x _).2 v ((stalk_map_pi_lift_eq_zero_iff x _ _).2 h)
end stk
end EndomorphismPowerKernel
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace KernelFiltrationMaps
open StalkwiseShortExact StalkKernelProduct EndomorphismPowerKernel
variable {Λ : Type} [CommRing Λ] {Y : SmallScheme₂} {F : Sh Λ Y} (d : F ⟶ F) {I : Type} [Finite I] (e : I → (F ⟶ F))
def Pres : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Y) (v : (stalk Λ x).obj F),
  (∀ i, (stalk Λ x).map (e i) v = 0) → ∀ i, (stalk Λ x).map (e i) ((stalk Λ x).map d v) = 0
def powerKernelIncl (j : ℕ) : kernelInfPowerKernel d e j ⟶ kernelInfPowerKernel d e (j + 1) :=
  kernel.lift _ (kernel.ι _) (eq_zero_of_stalk_map_eq_zero _ fun Ω _ _ x v => by
    simp only [Functor.map_comp, ConcreteCategory.comp_apply]
    obtain ⟨h1, h2⟩ := (memW d e x j _).1 ⟨v, rfl⟩
    have h3 : (stalk Λ x).map (dpow d (j + 1)) ((stalk Λ x).map (kernel.ι (Pi.lift (familyWithPower d e j))) v) = 0 := by
      rw [stalk_map_dpow_succ, h2, map_zero]
    obtain ⟨w, hw⟩ := (memW d e x (j + 1) _).2 ⟨h1, h3⟩
    rw [← hw, ← ConcreteCategory.comp_apply, ← Functor.map_comp, kernel.condition, Functor.map_zero]; rfl)
theorem inc_ι (j : ℕ) : powerKernelIncl d e j ≫ kernel.ι _ = kernel.ι _ := kernel.lift_ι _ _ _
variable {d e}
def powerKernelProj (hd : Pres d e) (j : ℕ) : kernelInfPowerKernel d e (j + 1) ⟶ kernelInfPowerKernel d e 1 :=
  kernel.lift _ (kernel.ι _ ≫ dpow d j) (eq_zero_of_stalk_map_eq_zero _ fun Ω _ _ x v => by
    simp only [Functor.map_comp, ConcreteCategory.comp_apply]
    obtain ⟨h1, h2⟩ := (memW d e x (j + 1) _).1 ⟨v, rfl⟩
    set u := (stalk Λ x).map (kernel.ι (Pi.lift (familyWithPower d e (j + 1)))) v
    have h4 : ∀ m : ℕ, ∀ i, (stalk Λ x).map (e i) ((stalk Λ x).map (dpow d m) u) = 0 := by
      intro m
      induction m with
      | zero => simpa [dpow] using h1
      | succ m ih => rw [stalk_map_dpow_succ]; exact hd Ω x _ ih
    have h3 : (stalk Λ x).map (dpow d 1) ((stalk Λ x).map (dpow d j) u) = 0 := by
      have e1 : dpow d 1 = d := Category.id_comp d
      rw [e1, ← stalk_map_dpow_succ]; exact h2
    obtain ⟨w, hw⟩ := (memW d e x 1 _).2 ⟨h4 j, h3⟩
    rw [← hw, ← ConcreteCategory.comp_apply, ← Functor.map_comp, kernel.condition, Functor.map_zero]; rfl)
theorem prj_ι (hd : Pres d e) (j : ℕ) : powerKernelProj hd j ≫ kernel.ι _ = kernel.ι _ ≫ dpow d j := kernel.lift_ι _ _ _
omit [Finite I] in
theorem ι_dpow (j : ℕ) : kernel.ι (Pi.lift (familyWithPower d e j)) ≫ dpow d j = 0 := by
  have := kernel.condition (Pi.lift (familyWithPower d e j)) =≫ Pi.π (fun _ : Option I => F) none
  rwa [Category.assoc, CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π, CompatibilityTheory.CategoryTheory.Limits.zero_comp] at this
end KernelFiltrationMaps
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace NilpotentFiltrationExact
open StalkwiseShortExact StalkKernelProduct EndomorphismPowerKernel KernelFiltrationMaps
variable {Λ : Type} [CommRing Λ] {Y : SmallScheme₂} {F : Sh Λ Y} (d : F ⟶ F) {I : Type} [Finite I] (e : I → (F ⟶ F))
def Lift (n : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Y) (j : ℕ), 1 ≤ j → j < n →
  ∀ v, (∀ i, (stalk Λ x).map (e i) v = 0) → (stalk Λ x).map d v = 0 →
  ∃ w, (∀ i, (stalk Λ x).map (e i) w = 0) ∧ (stalk Λ x).map (dpow d (j + 1)) w = 0 ∧ (stalk Λ x).map (dpow d j) w = v
def IsNilpotentOnKernelStalks (n : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Y) v,
  (∀ i, (stalk Λ x).map (e i) v = 0) → (stalk Λ x).map (dpow d n) v = 0
variable {d e}
theorem inc_prj (hd : Pres d e) (j : ℕ) : powerKernelIncl d e j ≫ powerKernelProj hd j = 0 := by
  rw [← cancel_mono (kernel.ι (Pi.lift (familyWithPower d e 1))), Category.assoc, prj_ι, ← Category.assoc, inc_ι, ι_dpow,
    zero_comp]
omit [Finite I] in
theorem inj_ι {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Sp Ω ⟶ Y) (j : ℕ) {a b} 
    (h : (stalk Λ x).map (kernel.ι (Pi.lift (familyWithPower d e j))) a = (stalk Λ x).map (kernel.ι (Pi.lift (familyWithPower d e j))) b) :
    a = b := (stalk_kernel_injective_and_exact x _).1 h
theorem kernelFiltration_shortExact (hd : Pres d e) {n : ℕ} (hl : Lift d e n) (j : ℕ) (h1 : 1 ≤ j) (h2 : j < n) :
    (ShortComplex.mk (powerKernelIncl d e j) (powerKernelProj hd j) (inc_prj hd j)).ShortExact := by
  refine shortExact_of_stalks _ (fun Ω _ _ x a b hab => ?_) (fun Ω _ _ x b hb => ?_) (fun Ω _ _ x c => ?_)
  · apply inj_ι x j
    have := congrArg ((stalk Λ x).map (kernel.ι (Pi.lift (familyWithPower d e (j + 1))))) hab
    simp only [ShortComplex.map_f] at this
    rwa [← ConcreteCategory.comp_apply, ← Functor.map_comp, inc_ι, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, inc_ι] at this
  · simp only [ShortComplex.map_g, ShortComplex.map_f] at hb ⊢
    set u := (stalk Λ x).map (kernel.ι (Pi.lift (familyWithPower d e (j + 1)))) b
    have h3 : (stalk Λ x).map (dpow d j) u = 0 := by
      have := congrArg ((stalk Λ x).map (kernel.ι (Pi.lift (familyWithPower d e 1)))) hb
      rwa [← ConcreteCategory.comp_apply, ← Functor.map_comp, prj_ι, Functor.map_comp, ConcreteCategory.comp_apply,
        map_zero] at this
    obtain ⟨a, ha⟩ := (memW d e x j u).2 ⟨((memW d e x (j + 1) u).1 ⟨b, rfl⟩).1, h3⟩
    refine ⟨a, inj_ι x (j + 1) ?_⟩
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, inc_ι, ha]
  · simp only [ShortComplex.map_g]
    set v := (stalk Λ x).map (kernel.ι (Pi.lift (familyWithPower d e 1))) c
    obtain ⟨h4, h5⟩ := (memW d e x 1 v).1 ⟨c, rfl⟩
    have e1 : dpow d 1 = d := Category.id_comp d
    rw [e1] at h5
    obtain ⟨w, hw1, hw2, hw3⟩ := hl Ω x j h1 h2 v h4 h5
    obtain ⟨b, hb⟩ := (memW d e x (j + 1) w).2 ⟨hw1, hw2⟩
    refine ⟨b, inj_ι x 1 ?_⟩
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, prj_ι, Functor.map_comp, ConcreteCategory.comp_apply, hb,
      hw3]
theorem filt (Pr : D Λ Y → Prop) (hiso : ∀ (K L : D Λ Y) (a : DerivedArrowOver (𝟙 Y) 0 K L), a.IsCartesianOfDegree → Pr L → Pr K)
    (hext : ∀ (K₁ K₂ K₃ : D Λ Y), Tri K₁ K₂ K₃ → Pr K₁ → Pr K₃ → Pr K₂) {n : ℕ} (hn : 1 ≤ n)
    (hd : Pres d e) (hl : Lift d e n) (hN : IsNilpotentOnKernelStalks d e n) (h1 : Pr ((singleTerm₂ Λ Y).obj (kernelInfPowerKernel d e 1))) :
    Pr ((singleTerm₂ Λ Y).obj (kernel (Pi.lift e))) := by
  have hW : ∀ j, 1 ≤ j → j ≤ n → Pr ((singleTerm₂ Λ Y).obj (kernelInfPowerKernel d e j)) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => h1
    | succ j hj ih => exact fun hjn => hext _ _ _ (Tri.ofSES (kernelFiltration_shortExact hd hl j hj (by omega))) (ih (by omega)) h1
  let m : kernelInfPowerKernel d e n ⟶ kernel (Pi.lift e) := kernel.lift _ (kernel.ι _) (eq_zero_of_stalk_map_eq_zero _ fun Ω _ _ x v => by
    simp only [Functor.map_comp, ConcreteCategory.comp_apply]
    exact (stalk_map_pi_lift_eq_zero_iff x _ _).2 ((memW d e x n _).1 ⟨v, rfl⟩).1)
  have hm : m ≫ kernel.ι _ = kernel.ι _ := kernel.lift_ι _ _ _
  have : IsIso m := isIso_of_bij _ fun Ω _ _ x => by
    constructor
    · intro a b hab
      apply inj_ι x n
      have := congrArg ((stalk Λ x).map (kernel.ι (Pi.lift e))) hab
      rwa [← ConcreteCategory.comp_apply, ← Functor.map_comp, hm, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp, hm] at this
    · intro c
      set v := (stalk Λ x).map (kernel.ι (Pi.lift e)) c
      have h4 := (mem_range_stalk_kernel_iff e x v).1 ⟨c, rfl⟩
      obtain ⟨b, hb⟩ := (memW d e x n v).2 ⟨h4, hN Ω x v h4⟩
      refine ⟨b, (stalk_kernel_injective_and_exact x _).1 ?_⟩
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hm, hb]
  exact hiso _ _ (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map m)) ((DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance) (hW n hn le_rfl)
end NilpotentFiltrationExact
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
theorem galoisPushforwardDevissage_of_halves (hG : GaloisPushforwardStalk) (hA : PGroupSheafDevissage) : GaloisPushforwardDevissage := by
  intro p k X₀ X π _ _ _ Δ _ _ σ hp hk hΔ hgal Pr hiso hext hcst P φ hφ
  obtain ⟨L, φ', hφ', hge, hle⟩ := exists_push_integral π (done (ZMod (p ^ k)) X)
  have : L.IsGE 0 := hge 0 inferInstance
  have : L.IsLE 0 := hle 0 inferInstance
  obtain ⟨F, a, ha⟩ := exists_single_isCartesianOfDegree L 0
  have haP : a.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree a).2 ha
  have hψ : (φ'.comp a π 0).IsPush := hφ'.comp haP _ _
  obtain ⟨ρ, η, h1, hm, hs⟩ := hG p k X₀ X π Δ σ hp hk hgal F _ hψ
  have hF := hA p k X₀ Δ hp hk hΔ F ρ η h1 hm hs Pr hiso hext hcst
  obtain ⟨ξ, hξ⟩ := (hφ.bij (𝟙 X₀) π (Category.comp_id π) 0 0 (by simp) ((singleTerm₂ _ X₀).obj F)).2 (φ'.comp a π 0)
  have hξ' : (φ.comp ξ π 0).IsPush := by simpa only [hξ] using hψ
  have hξP : ξ.IsPush := DerivedArrowOver.IsPush.of_comp _ _ hξ' hφ
  exact hiso P _ ξ ((DerivedArrowOver.isPush_iff_isCartesianOfDegree ξ).1 hξP) hF
end NearbyCycles
end
end
