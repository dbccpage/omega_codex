import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.WeightZeroStatement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.AwayFromP
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
section

open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.T
def StPt : Prop := AllK fun k _ _ => ∀ w : Pl k, IsLargeCMField k 2 → cP w ≠ w → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
  ∃ (l : AlgebraicWeight₂ (A0 k 1)) (D : DefiniteUnitaryForms₂ l) (Y : Submodule ℂ D.M.Y) (lam : Pl k → Multiset ℂ) (α : Fin 2 → ℂ),
    (∀ τ, l.a τ 0 = m ∧ l.a τ 1 = -m) ∧ IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ D.Off Y {w, cP w} lam ∧
    (∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ NonPolarizableAndCovers.HasIwahoriEigenvector ρ α) ∧ α 1 = (SymplecticTransfer.qv w : ℂ) * α 0
def LocalGlobalIwahoriDefinite : Prop := AllL fun k _ _ p _ ι => ∀ n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (S T : Finset (Pl k)) Y lam α
  (r : Rep (n + 1) (Ol p)) (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), 0 < n → NonPolarizableAndCovers.IsGoodField k p ι (n + 1) →
  n + 1 ≤ PerfectRingCohomology.deg p k v.P → NonPolarizableAndCovers.IwahoriPlaceSets p S T → w ∈ T → NonPolarizableAndCovers.PointWithGaloisRep ι D S T Y lam α r →
  PadicHodge.sst (n + 1) p k v.P r ∧ NonPolarizableAndCovers.IsDeRhamInWeightBox ι l.a v.P r ∧ ∀ j : Qb →+* Ql p, PadicHodge.Ind j v.P → ∀ f, UnitarySimilitudeShimura.qw w = p ^ f →
    ∀ R N g, PadicHodge.IsWeilDeligneRepOf (PadicHodge.localGaloisComap j k v.P) (PadicHodge.localPullbackRep j r) R N → g ∈ PadicHodge.localGaloisComap j k v.P → PadicHodge.Deg g 0 f →
      (R g).charpoly.map ι.toRingHom = NormalizedHeckePolynomial (n + 1) w (Finset.univ.val.map (α w))
def MatOf : Prop := DeRhamReciprocity.SharedTransferHypotheses → DeRhamReciprocity.ExistsCrystallineAlgebraicCharacter → DeRhamReciprocity.TwX → SemistableLocalLaws → EichlerShimuraIwahori.EsW → EichlerShimuraIwahori.WdW → EichlerShimuraIwahori.R1 → EichlerShimuraIwahori.RDw → SphericalCrystallinePure
def StPtOf : Prop := SpectralInputs → NonPolarizableAndCovers.IwahoriOperatorsMultiply → NonPolarizableAndCovers.IwahoriRefinements → StPt
end SemistableCompatibility.T
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
variable {p n : ℕ} [Fact p.Prime]
def HasPairingOfSign (K : Fld) (e : ℤ) (ε : ℤˣ) (r : Rep n (Ol p)) : Prop := ∀ c, AutomorphicRepresentationsGL.IsCx c → ∃ X : Matrix (Fin n) (Fin n) (Ql p),
  Xᵀ = ((ε : ℤ) : Ql p) • X ∧ X.det ≠ 0 ∧ Pair K e c r X
def stW (p : ℕ) [Fact p.Prime] (m : ℕ) : HodgeTateWeightFamily p := fun _ => {-(m : ℤ), (m : ℤ) + 1}
structure IsSteinbergBlock (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (P₀ : Ideal Zb) (m : ℕ) (ε : ℤˣ) (Y : Rep 2 (Ol p))
    (π : Cusp M (Fin 2)) : Prop where
  aut : Aut M ι 1 (stW p m) Y π
  big : HasBigAdjointImage M Y
  pol : HasPairingOfSign M 1 ε Y
  sph : ∀ P : Ideal Zb, P.IsMaximal → ¬ Same (kp M) P₀ P → Sph π P
  dr : DrW M (stW p m) Y
  st : ∀ P : Ideal Zb, P.IsMaximal → Same (kp M) P₀ P → ∀ j, PadicHodge.Ind j P →
    PadicHodge.SSt (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j Y) ∧ TyL (jordanBlock₂ 2) (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j Y) ∧
      IsWeilDelignePure ι 1 (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j Y)
namespace T
def StF : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (P₀ : Ideal Zb), AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 M → ContainsTwoPRootsOfUnity p M →
  P₀.IsMaximal → (p : Zb) ∈ P₀ → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ ε Y π, IsSteinbergBlock ι M P₀ m ε Y π
def GLu : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K N : Fld) (ψ : G → (Ol p)ˣ) (t : ℝ) (B : Finset ℕ) (P : Ideal Zb),
  FiniteDimensional ℚ K → IsRep (Gal K) (c1 ψ) →
  (∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∀ j, PadicHodge.Ind j Q → PadicHodge.IsHodgeTateLocal (PadicHodge.localGaloisComap j K Q) (PadicHodge.localPullbackRep j (c1 ψ))) →
  (∀ Q : Ideal Zb, Q.IsMaximal → Off B Q → Unram K Q (c1 ψ) ∧
    ∀ φ, IsFrob K Q φ → ‖ι ((ψ φ : Ol p) : Ql p)‖ = (GaloisComparison.qq K Q : ℝ) ^ t) →
  P.IsMaximal → (p : Zb) ∈ P → K ≤ N → FiniteDimensional ℚ N → Unram N P (c1 ψ) →
  ∀ φ, IsFrob N P φ → ‖ι ((ψ φ : Ol p) : Ql p)‖ = (GaloisComparison.qq N P : ℝ) ^ t
def CjX : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
  (π : Cusp K (Fin n)) (s : G), 0 < n → Fd K → (∀ g, g ∈ Gal K ↔ s⁻¹ * g * s ∈ Gal K) → Aut K ι e μ r π →
  ∃ π' : Cusp K (Fin n), Aut K ι e (fun j => μ (j.comp (s : Qb →+* Qb))) (cjR s r) π' ∧
    ∀ P : Ideal Zb, P.IsMaximal → (Sph π' (s • P) ↔ Sph π P)
def SteinbergConjugateBaseChange : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (P₀ : Ideal Zb) m ε (Y : Rep 2 (Ol p)) π
  (s : G), Fd M → (∀ g, g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M) → IsSteinbergBlock ι M P₀ m ε Y π → ∃ π', IsSteinbergBlock ι M (s • P₀) m ε (cjR s Y) π'
def SeparationByMonodromyOrWeightGap : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (A A' : Rep 2 (Ol p)) (P : Ideal Zb) (j : Qb →+* Ql p)
  (H : Subgroup (PadicHodge.Γ p)), FiniteDimensional ℚ K → IsRep (Gal K) A → IsRep (Gal K) A' → HasBigAdjointImage K A → HasBigAdjointImage K A' →
  P.IsMaximal → PadicHodge.Ind j P → H ≤ PadicHodge.localGaloisComap j K P →
  ((TyL (jordanBlock₂ 2) H (PadicHodge.localPullbackRep j A) ∧ PadicHodge.Crys H (PadicHodge.localPullbackRep j A')) ∨
    ∃ a b a' b' : ℤ, PadicHodge.DeR H (PadicHodge.localPullbackRep j A) ∧ PadicHodge.DeR H (PadicHodge.localPullbackRep j A') ∧ PadicHodge.HasHT H (PadicHodge.localPullbackRep j A) 1 {a, b} ∧
      PadicHodge.HasHT H (PadicHodge.localPullbackRep j A') 1 {a', b'} ∧ |a - b| ≠ |a' - b'|) → Sep K A A' ∧ Sep K A' A
def SymmetricPowerProductSign : Prop := ∀ (p s D : ℕ) [Fact p.Prime] (M : Fld) (Y : Fin s → Rep 2 (Ol p)) (w : Fin s → ℤ) (ε : Fin s → ℤˣ)
  (θ : G → (Ol p)ˣ) (wθ : ℤ) (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (Z : Rep D (Ol p)), Fd M →
  (∀ t, HasPairingOfSign M (w t) (ε t) (Y t)) → IsSymmetricallyPolarised M wθ (c1 θ) → IsPrd (Gal M) θ Y k eZ Z → ∏ t, ε t ^ k t = 1 →
  IsSymmetricallyPolarised M (wθ + ∑ t, k t * w t) Z
end T
def WeightsSeparateCycles (L M M'' : Fld) (o : ℕ) (a : (Qb →+* Ql p) → ℤ) : Prop := ∀ g ∈ Gal L, ∀ s ∈ Gal L, ∀ s' ∈ Gal L,
  s⁻¹ * s' ∈ Gal M → (∀ t : ℕ, (g ^ t * s)⁻¹ * s' ∉ Gal M'') → ∃ j : Qb →+* Ql p,
    ∑ t ∈ Finset.range o, a (j.comp ((g ^ t * s : G) : Qb →+* Qb)) ≠
      ∑ t ∈ Finset.range o, a (j.comp ((g ^ t * s' : G) : Qb →+* Qb))
structure RepeatedBlockData (ι : Ql p ≃+* ℂ) (L M M'' : Fld) [NumberField L] [NumberField M''] (I : Type) [Fintype I] (σ : I → G)
    (s : ℕ) (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M'' (Fin 2)) (w : Fin s → ℤ)
    (a b : Fin s → (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ) (χ : Cusp M'' (Fin 1)) (wθ : ℤ) (aθ : (Qb →+* Ql p) → ℤ) : Prop where
  fdL : Fd L
  fdM : Fd M''
  le : L ≤ M ∧ M ≤ M''
  galM : GalOver L M
  gal : GalOver L M''
  gal' : GalOver (kp L) M''
  cosetRepresentatives : IsCosetRepresentativeSystem L M'' σ
  cyc : ∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal M''
  rep : ∀ t, IsRep (Gal M) (Y t)
  aut : ∀ t, Aut M'' ι (w t) (fun j => {a t j, b t j}) (Y t) (πY t)
  big : ∀ t, HasBigAdjointImage M'' (Y t)
  sep : ∀ i i' t t', (t ≠ t' ∨ (σ i)⁻¹ * σ i' ∉ Gal M) → Sep M'' (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))
  pos : 0 < s
  autθ : Aut M'' ι wθ (fun j => {aθ j}) (c1 θ) χ
  dR : IsPotCrystallineWithWeights M'' (fun j => {aθ j}) (c1 θ)
  ch : WeightsSeparateCycles L M M'' (Fintype.card I) aθ
  pure : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (∀ t, IsPureOfWeightAt ι M'' P (Y t) (w t)) ∧ ChW ι M'' P θ wθ ∧
    ∀ t t', InertiaImageInfinite M'' P (Y t) → InertiaImageInfinite M'' P (Y t') → t = t'
namespace T
def FilCore2 : Prop := ∀ (p s D N : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M M'' : Fld) [NumberField L] [NumberField M'']
  (I : Type) [Fintype I] (σ : I → G) (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M'' (Fin 2)) (w : Fin s → ℤ)
  (a b : Fin s → (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ) (χ : Cusp M'' (Fin 1)) (wθ : ℤ) (aθ : (Qb →+* Ql p) → ℤ)
  (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ I × Fin D) (Z : Rep D (Ol p)) (B : Rep N (Ol p))
  (μ : HodgeTateWeightFamily p), RepeatedBlockData ι L M M'' I σ s Y πY w a b θ χ wθ aθ → (∃ t, ¬ 2 ∣ k t) → IsPrd (Gal M'') θ Y k eZ Z →
  IsInducedInBasis L M'' σ eB Z B → IsRep (Gal L) B → IsRep (Gal M'') Z → IsSymmetricallyPolarised M'' (wθ + ∑ t, k t * w t) Z →
  (∀ j, μ j = inducedWeights σ (symPowerProductWeights₂ aθ a b k) j ∧ (μ j).Nodup) →
  ∃ Ψ : Cusp L (Fin N), Aut L ι (wθ + ∑ t, k t * w t) μ B Ψ ∧ IsSymmetricallyPolarised L (wθ + ∑ t, k t * w t) B ∧
    RegularElementsDense L B ∧ IsIrreducibleOnCyclotomicTower L B ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsGenericAfterTensoring ι L P B
end T
section loc
open PadicHodge PH
structure CrystallineCharacterClusters {I : Type} [Fintype I] (H : Subgroup (Γ p)) (θ : I → Γ p → (Qp p)ˣ) (a : I → Γ p → ℤ) : Prop where
  cr : ∀ y, Crys H (dgL fun _ : Fin 1 => θ y) ∧ IsIntegralRepOn H (dgL fun _ : Fin 1 => θ y) ∧
    ∀ γ, HasHT H (dgL fun _ : Fin 1 => θ y) γ {a y γ}
  cl : ∃ (S : Finset I) (γ₁ γ₂ : Γ p), S.Nonempty ∧ Sᶜ.Nonempty ∧ (∀ x ∈ S, ∀ y ∉ S, a x γ₁ < a y γ₁) ∧
    ∀ x ∈ S, ∀ y ∉ S, a y γ₂ < a x γ₂
def grid (m G : ℕ) (δ₁ δ₂ : ℤ) : Multiset ℤ := multisetSumset ((Multiset.range m).map fun i => ((i * G : ℕ) : ℤ)) {δ₁, δ₂}
namespace T
variable (p)
def LocRel : Prop := ∀ (n D a c : ℕ) (I : Type) [Fintype I] (H : Subgroup (Γ p)) (r : LRep p n) (X : I → LRep p D)
  (J : Matrix (Fin n) (Fin n) ℤ) (JX : I → Matrix (Fin D) (Fin D) ℤ) (μ : Γ p → Multiset ℤ) (ν : I → Γ p → Multiset ℤ)
  (u : I → ℤ), SSt H r → IsIntegralRepOn H r → TyL J H r → (∀ γ, HasHT H r γ (μ γ)) →
  (∀ i, SSt H (X i) ∧ IsIntegralRepOn H (X i) ∧ TyL (JX i) H (X i) ∧ ∀ γ, HasHT H (X i) γ (ν i γ)) → 0 < a * n →
  (∀ k, a * rkJ J k = ∑ i, rkJ (JX i) k) →
  ∃ G₀ : ℕ, ∀ G ≥ G₀, Even G → ∀ (I₂ I₃ : Type) [Fintype I₂] [Fintype I₃] (H' : Subgroup (Γ p))
    (θ : I → I₂ → Γ p → (Qp p)ˣ) (aθ : I → I₂ → Γ p → ℤ) (η : I₃ → Γ p → (Qp p)ˣ) (aη : I₃ → Γ p → ℤ)
    (δ₁ δ₂ : Γ p → ℤ) (e : Fin (n * c) ≃ (I × I₂) × Fin D) (e₃ : Fin c ≃ I₃) (B : LRep p (n * c)) (R : LRep p (n * c)),
    H' ≤ H → IsOpen (H' : Set (Γ p)) → (∀ i, CrystallineCharacterClusters H' (θ i) (aθ i)) → CrystallineCharacterClusters H' η aη →
    (∀ γ, ∀ s ∈ H', δ₁ (γ * s) = δ₁ γ ∧ δ₂ (γ * s) = δ₂ γ) →
    (∀ i γ, Finset.univ.val.map (fun y => aθ i y γ) =
      (multisetSumset (μ γ) (grid (a * n) G (δ₁ γ) (δ₂ γ))).map (· + u i)) →
    (∀ γ, Finset.univ.val.map (fun z => aη z γ) =
      multisetSumset (∑ i, (ν i γ).map (· + u i)) (grid (a * n) G (δ₁ γ) (δ₂ γ))) →
    (∀ γ, (multisetSumset (μ γ) (Finset.univ.val.map fun z => aη z γ)).Nodup) →
    (∃ γ₁ γ₂, (∀ x ∈ multisetSumset (multisetSumset (μ γ₁) (∑ i, (ν i γ₁).map (· + u i))) (grid (a * n) G 0 0),
        ∀ y ∈ multisetSumset (multisetSumset (μ γ₁) (∑ i, (ν i γ₁).map (· + u i))) (grid (a * n) G 0 0), x + δ₁ γ₁ < y + δ₂ γ₁) ∧
      ∀ x ∈ multisetSumset (multisetSumset (μ γ₂) (∑ i, (ν i γ₂).map (· + u i))) (grid (a * n) G 0 0),
        ∀ y ∈ multisetSumset (multisetSumset (μ γ₂) (∑ i, (ν i γ₂).map (· + u i))) (grid (a * n) G 0 0), y + δ₂ γ₂ < x + δ₁ γ₂) →
    (∀ g ∈ H', ∀ s t, (B g).val s t = if (e s).1 = (e t).1 then
      (θ (e s).1.1 (e s).1.2 g : Qp p) * (X (e s).1.1 g).val (e s).2 (e t).2 else 0) →
    IsTensorOn H' r (dgL fun z => η (e₃ z)) R → OrbitConnected (reindexedKronecker₂ J 1) B R
end T
end loc
end SemistableCompatibility
end
end
section

open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.T
def IwahoriCuspFormGaloisRep : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) a (r : Rep (n + 1) (Ol p)) (w : Pl k)
  (v : UnitarySimilitudeShimura.Over k w) (lo hi : ℤ), 0 < n → NonPolarizableAndCovers.IsGoodField k p ι (n + 1) → Coh a P → SphIn P → NonPolarizableAndCovers.IsAttachedAlmostEverywhere ι P r → w ∈ ovP k p →
  n + 1 ≤ PerfectRingCohomology.deg p k v.P → AutomorphicRepresentationsGL.Fixes (P.loc w) (AutomorphicRepresentationsGL.Iw w (n + 1)) → (∀ τ i, lo ≤ a τ i ∧ a τ i + (n + 1) ≤ hi) →
  IsSemistableWeightsInRange (n + 1) lo hi k v.P r
end SemistableCompatibility.T
end
end
