import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.WeightChangeLifting
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TransportAtP
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.GradedRanks
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace EllipticPotCrystallineAtPlace

theorem potCrystalline_at_of_crystalline_restrict {p : ℕ} [Fact p.Prime] {M : Fld} [NumberField M] {P : Ideal Zb} {E : Rep 2 (Ol p)}
    (hP : P.IsMaximal) (hp : (p : Zb) ∈ P)
    (h : ∀ j : Qb →+* Ql p, PadicHodge.Ind j P → ∃ H : Subgroup (PadicHodge.Γ p), PadicHodge.Crys H (PadicHodge.localPullbackRep j E)) : PadicHodge.D.IsPotentiallyCrystalline₂ M P E := by
  obtain ⟨j, hj⟩ := LarsenPink.exists_ind hP hp
  obtain ⟨H, hc⟩ := h j hj
  exact PadicHodge.exists_finite_cris_of_crys_pullL (PadicHodge.local_admissibility_laws p) hj hc

end EllipticPotCrystallineAtPlace

theorem existsEllipticBlockPureOverP_of (hE : SemistableCompatibility.I.T.EllipticBlockGeneral) : ExistsEllipticBlockPureOverP := by
  intro p _ ι M _ U hM hU hne
  obtain ⟨P₀, hP₀⟩ := hne
  have hA : SemistableCompatibility.I.IsStableFinitePlaceSet M U := ⟨fun P h => (hU.max P h).1, hU.fin, hU.inv⟩
  obtain ⟨E, π, h⟩ := hE p ι M U hM hA ⟨P₀, hP₀, (hU.max P₀ hP₀).2⟩
  have off : ∀ P : Ideal Zb, (p : Zb) ∈ P → P ∉ U := fun P hp hPU => (hU.max P hPU).2 hp
  refine ⟨E, π, ⟨h.aut, h.big, h.nz, fun P hP hp => h.sph P hP hp (off P hp), h.pure,
    fun P hP hp => ⟨EllipticPotCrystallineAtPlace.potCrystalline_at_of_crystalline_restrict hP hp fun j hj => ?_, h.dr P hP hp⟩⟩, fun P j hP hp hj => ?_⟩
  · obtain ⟨H, -, -, -, hc⟩ := h.pure_over_p P hP hp j hj
    exact ⟨H, (hc (off P hp)).1⟩
  · obtain ⟨H, -, ho, hq, -⟩ := h.pure_over_p P hP hp j hj
    exact ⟨H, ho, hq⟩

end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
variable {p n : ℕ} [Fact p.Prime]

def IsPureOverP (ι : Ql p ≃+* ℂ) (K : Fld) (w : ℤ) (r : Rep n (Ol p)) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
  ∀ j : Qb →+* Ql p, PadicHodge.Ind j P → ∃ H : Subgroup (PadicHodge.Γ p), H ≤ PadicHodge.localGaloisComap j K P ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧
    IsWeilDelignePure ι w H (PadicHodge.localPullbackRep j r)
def JTp : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (P : Ideal Zb), FiniteDimensional ℚ K → P.IsMaximal → (p : Zb) ∈ P →
  (∀ (m : ℕ) (r : Rep m (Ol p)), IsRep (Gal K) r → (∀ μ, DrW K μ r → ∃ β : Multiset ℕ, 0 ∉ β ∧ β.sum = m ∧ HasWp K P r (blockWeights₃ β)) ∧
    (∀ x x', HasWp K P r x → HasWp K P r x' → x = x') ∧
    (∀ L, K ≤ L → FiniteDimensional ℚ L → ∀ x, HasWp K P r x ↔ HasWp L P r x) ∧
    (∀ s ∈ Gal K, ∀ x, HasWp K (s • P) r x ↔ HasWp K P r x) ∧
    (∀ s : G, (∀ g, g ∈ Gal K ↔ s⁻¹ * g * s ∈ Gal K) → ∀ x, HasWp K (s⁻¹ • P) r x ↔ HasWp K P (cjR s r) x) ∧
    (∀ μ, IsPotCrystallineWithWeights K μ r → HasWp K P r (Multiset.replicate m 0)) ∧
    ∀ (m' : ℕ) (r' : Rep m' (Ol p)) x x', IsRep (Gal K) r' → HasWp K P r x → HasWp K P r' x' →
      HasWp K P (tn r r') (multisetSumset x x')) ∧
  (∀ (ι : Ql p ≃+* ℂ) [NumberField K] (U : Set (Ideal Zb)) a b (Y : Rep 2 (Ol p)) π (k : ℕ) (S : Rep (k + 1) (Ol p)),
    RankTwoBlockWithMonodromy ι K U a b Y π → IsSym k (Gal K) Y S → IsRep (Gal K) S → HasWp K P S (symPowerCharacterAtPlace U k P)) ∧
  ∀ (ι : Ql p ≃+* ℂ) [NumberField K] (s D : ℕ) (θ : G → (Ol p)ˣ) (aθ : (Qb →+* Ql p) → ℤ) (Y : Fin s → Rep 2 (Ol p))
    (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (Z : Rep D (Ol p)) (U : Fin s → Set (Ideal Zb)) (a b : Fin s → ℤ)
    (π : Fin s → Cusp K (Fin 2)), IsRep (Gal K) (c1 θ) → IsPotCrystallineWithWeights K (fun j => {aθ j}) (c1 θ) → (∀ t, RankTwoBlockWithMonodromy ι K (U t) (a t) (b t) (Y t) (π t)) →
    IsRep (Gal K) Z → IsPrd (Gal K) θ Y k e Z → HasWp K P Z (wz U k P)
def DrL : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M], Fd M →
  (∀ (m : ℕ) (r : Rep m (Ol p)) (μ : HodgeTateWeightFamily p), IsRep (Gal M) r → DrW M μ r →
    (∀ M', M ≤ M' → Fd M' → DrW M' μ r ∧ ∀ w, IsPureOverP ι M w r → IsPureOverP ι M' w r) ∧
    (∀ r' : Rep m (Ol p), IsRep (Gal M) r' → Iso (Gal M) (gen r) (gen r') → DrW M μ r' ∧ ∀ w, IsPureOverP ι M w r → IsPureOverP ι M w r') ∧
    (∀ (m' : ℕ) (r' : Rep m' (Ol p)) μ', IsRep (Gal M) r' → DrW M μ' r' → DrW M (fun j => multisetSumset (μ j) (μ' j)) (tn r r') ∧
      ∀ w w', IsPureOverP ι M w r → IsPureOverP ι M w' r' → IsPureOverP ι M (w + w') (tn r r')) ∧
    (∀ (θ : G → (Ol p)ˣ) (a : (Qb →+* Ql p) → ℤ), IsRep (Gal M) (c1 θ) → DrW M (fun j => {a j}) (c1 θ) →
      DrW M (fun j => (μ j).map (· + a j)) (TensorProductLifting.tw r θ)) ∧
    (∀ s : G, (∀ g, g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M) → DrW M (fun j => μ (j.comp (s : Qb →+* Qb))) (cjR s r)) ∧
    (∀ e ν (α : Cusp M (Fin m)), 0 < m → Aut M ι e ν r α → IsSphericalOverP p α → Irr (Gal M) (gen r) → IsPureOverP ι M e r) ∧
    (∃ C : ℤ, ∀ j, ∀ x ∈ μ j, |x| ≤ C) ∧
    ∀ (L : Fld) (I : Type) [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (N : ℕ) (e : Fin N ≃ I × Fin m) (B : Rep N (Ol p)),
      SplitFieldPair p L M σ B₀ → IsInducedInBasis L M σ e r B → IsRep (Gal L) B → DrW L (inducedWeights σ μ) B ∧ (∀ w, IsPureOverP ι M w r → IsPureOverP ι L w B) ∧
      (0 < m → AutomorphyLifting.UnrAe M r → DworkFamily.IsRegularHodgeTate m μ → (∀ j, (inducedWeights σ μ j).Nodup) → IsIrreducibleOnCyclotomicTower M r → IsIrreducibleOnCyclotomicTower L B)) ∧
  (∀ (k : ℕ) (a b : ℤ) (Y : Rep 2 (Ol p)) (S : Rep (k + 1) (Ol p)), IsRep (Gal M) Y → IsSym k (Gal M) Y S →
    IsRep (Gal M) S → DrW M (fun _ => {a, b}) Y → DrW M (fun _ => symPowerWeights k a b) S) ∧
  ∀ (s D : ℕ) (θ : G → (Ol p)ˣ) (χ : Cusp M (Fin 1)) (wθ : ℤ) (aθ : (Qb →+* Ql p) → ℤ) (Y : Fin s → Rep 2 (Ol p))
    (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (Z : Rep D (Ol p)) (U : Fin s → Set (Ideal Zb)) (a b : Fin s → ℤ)
    (π : Fin s → Cusp M (Fin 2)), Aut M ι wθ (fun j => {aθ j}) (c1 θ) χ → IsSphericalOverP p χ → IsPotCrystallineWithWeights M (fun j => {aθ j}) (c1 θ) →
    (∀ t, RankTwoBlockWithMonodromy ι M (U t) (a t) (b t) (Y t) (π t)) → IsRep (Gal M) Z → IsPrd (Gal M) θ Y k e Z →
    DrW M (symPowerProductWeights₂ aθ (fun t _ => a t) (fun t _ => b t) k) Z ∧ IsPureOverP ι M (wθ + ∑ t, k t) Z
def IndependenceByHodgeTateWeights : Prop := ∀ (p d : ℕ) [Fact p.Prime] (M : Fld) (Y : Rep 2 (Ol p)) (τ : Rep d (Ol p)) (a b C : ℤ) (ν : HodgeTateWeightFamily p), Fd M →
  IsRep (Gal M) Y → HasBigAdjointImage M Y → DrW M (fun _ => {a, b}) Y → IsRep (Gal M) τ → AutomorphyLifting.UnrAe M τ → AutomorphyLifting.UnrAe M Y → DrW M ν τ →
  (∀ j, ∀ x ∈ ν j, |x| ≤ C) → 2 * C < |a - b| → Dens M Y τ
def Spec (p : ℕ) [Fact p.Prime] (M₀ M : Fld) (B₀ : Finset ℕ) (U : Set (Ideal Zb)) : Prop :=
  (IsSplitPlaceSetAwayFromEll p M U ∧ ∀ P ∈ U, ¬ Off B₀ P) ∨
    ∃ P₀ : Ideal Zb, P₀.IsMaximal ∧ (p : Zb) ∈ P₀ ∧ U = {P | P.IsMaximal ∧ Same (kp M₀) P₀ P}
def BlkEx : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ),
  (∀ (M₀ L M Yv : Fld) [NumberField L] [NumberField M] (I : Type) [Fintype I] (σ : I → G) (B₀ : Finset ℕ)
    (U : Set (Ideal Zb)) (κ : ℤ), AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 M₀ → ContainsTwoPRootsOfUnity p M₀ → M₀ ≤ M → SplitFieldPair p L M σ B₀ → Spec p M₀ M B₀ U → IsAvoidField L Yv → M ≤ Yv →
    (∀ P ∈ U, (p : Zb) ∈ P → ∀ i i', i ≠ i' → ∃ Q : Ideal Zb, Q.IsMaximal ∧ (σ i)⁻¹ • Q ∈ U ∧ (σ i')⁻¹ • Q ∉ U) →
    ∃ (L' : Fld) (_ : NumberField (M ⊔ L' : Fld)) (a b : ℤ) (Y : Rep 2 (Ol p)) (π π' : Cusp (M ⊔ L' : Fld) (Fin 2)),
      Ext L L' Yv ∧ Fd (M ⊔ L') ∧ a + b = 1 ∧ κ < b - a ∧ RankTwoBlockWithMonodromy ι (M ⊔ L') U a b Y π ∧
      Aut (M ⊔ L') ι 1 (fun _ => {a, b}) Y π' ∧
      ∀ x ∈ Gal L', ∀ x' ∈ Gal L', x⁻¹ * x' ∉ Gal M → Sep (M ⊔ L') (cjR x Y) (cjR x' Y)) ∧
  ∀ (M : Fld) [NumberField M] U a b (Y : Rep 2 (Ol p)) π, Fd M → RankTwoBlockWithMonodromy ι M U a b Y π →
    ∀ (M' : Fld) [NumberField M'], Fd M' → M ≤ M' → ∃ π', RankTwoBlockWithMonodromy ι M' U a b Y π'
def prG {a b : ℕ} (σ₁ : Fin a → G) (σ₂ : Fin b → G) : Fin a × Fin b → G := fun x => σ₁ x.1 * σ₂ x.2
structure BasicCharacterWeights {c c₂ : ℕ} (L M₁ M : Fld) (σ₁ : Fin c → G) (σ₂ : Fin c₂ → G) (m : ℕ)
    (bu bg bd : (Qb →+* Ql p) → ℤ) : Prop where
  wu : AutomorphyLifting.X.IsConjugateSymmetricWeights M 0 fun j => {bu j}
  wg : AutomorphyLifting.X.IsConjugateSymmetricWeights M 0 fun j => {bg j}
  wd : AutomorphyLifting.X.IsConjugateSymmetricWeights M 0 fun j => {bd j}
  loc : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ u : Fin c → ℤ, Function.Injective u ∧
    (∀ j, PadicHodge.Ind j P → ∀ i, (∀ y, bu (j.comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)) = u i) ∧
      (Finset.univ.val.map fun y => (bg (j.comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)), bd (j.comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)))) =
        ((Multiset.range m).map fun l : ℕ => 2 * (l : ℤ) - (m - 1)) ×ˢ ({-1, 1} : Multiset ℤ)) ∧
    ∃ j₁ j₂, PadicHodge.Ind j₁ P ∧ PadicHodge.Ind j₂ P ∧
      ∀ x, bd (j₂.comp (prG σ₁ σ₂ x : Qb →+* Qb)) = -bd (j₁.comp (prG σ₁ σ₂ x : Qb →+* Qb))
  sep : ∀ a b e : ℤ, 0 < b → b * (2 * m) * (c * c₂ : ℕ) < e → WeightsSeparateCycles L M₁ M (c * c₂) fun j => a * bu j + b * bg j + e * bd j
structure ResiduallyTrivialCharacters (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (m : ℕ) (bu bg bd : (Qb →+* Ql p) → ℤ) (t : ℕ)
    (θ : ℕ → ℕ → ℕ → G → (Ol p)ˣ) : Prop where
  pos : 0 < t
  red : ∀ a b e, ∀ g ∈ Gal M, red (c1 (θ a b e)) g = 1
  aut : ∀ a b e : ℕ, ∃ χ : Cusp M (Fin 1), Aut M ι 0
    (fun j => {((t * a : ℕ) : ℤ) * bu j + (t * b : ℕ) * bg j + (t * e : ℕ) * bd j}) (c1 (θ a b e)) χ ∧ IsSphericalOverP p χ
  pcr : ∀ a b e : ℕ, IsPotCrystallineWithWeights M (fun j => {((t * a : ℕ) : ℤ) * bu j + (t * b : ℕ) * bg j + (t * e : ℕ) * bd j}) (c1 (θ a b e))
  zero : ∀ g ∈ Gal M, θ 0 0 0 g = 1
def ExistsFieldWeightsCharacters : Prop := ∀ (p c m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M₁ Y : Fld) (σ₁ : Fin c → G) (B₀ : Finset ℕ), 0 < m →
  SplitFieldPair p L M₁ σ₁ B₀ → IsAvoidField L Y → M₁ ≤ Y →
  ∃ (L' M : Fld) (_ : NumberField M) (σ₁' : Fin c → G) (σ₂ : Fin (2 * m) → G) (bu bg bd : (Qb →+* Ql p) → ℤ) (t : ℕ)
    (θ : ℕ → ℕ → ℕ → G → (Ol p)ˣ), Ext L L' Y ∧ Ext M₁ M Y ∧ (∀ i, (σ₁ i)⁻¹ * σ₁' i ∈ Gal M₁) ∧ M₁ ⊔ L' ≤ M ∧
    SplitFieldPair p L' (M₁ ⊔ L') σ₁' B₀ ∧ IsCosetRepresentativeSystem (M₁ ⊔ L') M σ₂ ∧ SplitFieldPair p L' M (prG σ₁' σ₂) B₀ ∧
    BasicCharacterWeights L' (M₁ ⊔ L') M σ₁' σ₂ m bu bg bd ∧ ResiduallyTrivialCharacters ι M m bu bg bd t θ
def RepeatedBlockFillerCore : Prop := ∀ (p s D N : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M₁ M : Fld) [NumberField L] [NumberField M]
  (I₁ I : Type) [Fintype I₁] [Fintype I] (σ₁ : I₁ → G) (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb))
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (a b : Fin s → ℤ) (θ : G → (Ol p)ˣ) (χ : Cusp M (Fin 1)) (wθ : ℤ)
  (aθ : (Qb →+* Ql p) → ℤ) (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ I × Fin D) (Z : Rep D (Ol p))
  (B : Rep N (Ol p)), SplitFieldPair p L M₁ σ₁ B₀ → SplitFieldPair p L M σ B₀ → M₁ ≤ M → (∀ t, IsRep (Gal M₁) (Y t)) →
  (∀ t, RankTwoBlockWithMonodromy ι M (U t) (a t) (b t) (Y t) (πY t)) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ₁ i) (Y t)) (cjR (σ₁ i') (Y t'))) →
  Aut M ι wθ (fun j => {aθ j}) (c1 θ) χ → IsPotCrystallineWithWeights M (fun j => {aθ j}) (c1 θ) → WeightsSeparateCycles L M₁ M (Fintype.card I) aθ →
  IsPrd (Gal M) θ Y k eZ Z → IsInducedInBasis L M σ eB Z B → IsRep (Gal L) B → IsRep (Gal M) Z → (∃ t, ¬ 2 ∣ k t) →
  (∀ j, (inducedWeights σ (symPowerProductWeights₂ aθ (fun t _ => a t) (fun t _ => b t) k) j).Nodup) →
  ∃ Ψ : Cusp L (Fin N), IsAttachedToUnitaryCuspForm False L ι (wθ + ∑ t, k t) (inducedWeights σ (symPowerProductWeights₂ aθ (fun t _ => a t) (fun t _ => b t) k)) B Ψ ∧
    RegularElementsDense L B ∧ IsIrreducibleOnCyclotomicTower L B ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsGenericAfterTensoring ι L P B
def StG : Prop := ∀ (p c N m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M₁ M : Fld) [NumberField M] (σ₁ : Fin c → G)
  (σ₂ : Fin (2 * (c * N)) → G) (B₀ : Finset ℕ) (bu bg bd : (Qb →+* Ql p) → ℤ) (t : ℕ) (θ : ℕ → ℕ → ℕ → G → (Ol p)ˣ)
  (X X' : Rep N (Ol p)) (A : Rep m (Ol p)) (ν ν' νA : HodgeTateWeightFamily p), 0 < c → 0 < N → 0 < m →
  SplitFieldPair p L M₁ σ₁ B₀ → M₁ ≤ M → IsCosetRepresentativeSystem M₁ M σ₂ → SplitFieldPair p L M (prG σ₁ σ₂) B₀ → BasicCharacterWeights L M₁ M σ₁ σ₂ (c * N) bu bg bd →
  ResiduallyTrivialCharacters ι M (c * N) bu bg bd t θ → IsRep (Gal M₁) X → IsRep (Gal M₁) X' → DrW M₁ ν X → DrW M₁ ν' X' → IsRep (Gal L) A →
  IsPotCrystallineWithWeights L νA A → (∀ j j', (multisetSumset (ν j) (νA j')).Nodup ∧ (multisetSumset (ν' j) (νA j')).Nodup) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ x x' : Fin c → Multiset ℤ,
    (∀ i, HasWp M₁ ((σ₁ i)⁻¹ • P) X (x i) ∧ HasWp M₁ ((σ₁ i)⁻¹ • P) X' (x' i)) ∧ ∑ i, x i = ∑ i, x' i) →
  ∃ a b e : ℕ, 0 < b ∧ t * b * (2 * (c * N)) * (c * (2 * (c * N))) < t * e ∧
    ∀ (N'' : ℕ) (eB : Fin N'' ≃ (Fin c × Fin (2 * (c * N))) × Fin N) (ρ B : Rep N'' (Ol p)),
      IsInducedInBasis L M (prG σ₁ σ₂) eB (TensorProductLifting.tw X (θ a b e)) ρ → IsInducedInBasis L M (prG σ₁ σ₂) eB (TensorProductLifting.tw X' (θ a b e)) B →
      IsRep (Gal L) ρ → IsRep (Gal L) B →
      (∀ j, (multisetSumset (inducedWeights (prG σ₁ σ₂) (fun j => (ν j).map (· + (((t * a : ℕ) : ℤ) * bu j + (t * b : ℕ) * bg j +
          (t * e : ℕ) * bd j))) j) (νA j)).Nodup ∧
        (multisetSumset (inducedWeights (prG σ₁ σ₂) (fun j => (ν' j).map (· + (((t * a : ℕ) : ℤ) * bu j + (t * b : ℕ) * bg j +
          (t * e : ℕ) * bd j))) j) (νA j)).Nodup) ∧
      ∀ h : N'' * m = 2 * m * (c * N) * (c * N), StBase (h ▸ tn B A) (h ▸ tn ρ A)
def PairWithGivenInitialRep : Prop := ∀ (p n m n₀ m₀ : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ μ' ν : HodgeTateWeightFamily p) (e : ℤ)
  (ρ B : Rep n (Ol p)) (A : Rep m (Ol p)) (π : Cusp K (Fin n)) (α : Cusp K (Fin m)) (h : n * m = n₀ * m₀), 1 < n →
  2 * n + 1 < m → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) ρ → AutomorphyLifting.UnrAe K ρ → DrW K μ ρ → (∀ j, (μ j).card = n) →
  IsAttachedToUnitaryCuspForm False K ι e μ' B π → DrW K μ' B → IsPureOverP ι K e B → RegularElementsSpan₂ K ρ B →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P ρ B ∧ IsGenericAfterTensoring ι K P B) →
  IsInitialAutomorphicRep True K ι (AutomorphyLifting.E.hf (n * m) - e) ν A α → Cong K (tn ρ A) (tn B A) →
  (∀ j, (multisetSumset (μ j) (ν j)).Nodup ∧ (multisetSumset (μ' j) (ν j)).Nodup) → StBase (h ▸ tn B A) (h ▸ tn ρ A) →
  ∃ (L : Fld) (_ : NumberField L) (e' : ℤ) (Ψ : Cusp L (Fin (n * m))), Ext K L Y ∧
    IsAttachedToUnitaryCuspForm False L ι e' (fun j => multisetSumset (μ j) (ν j)) (tn ρ A) Ψ
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
namespace JordanTypeOverP

def HasMonodromyTypeAtEmbedding {p m : ℕ} [Fact p.Prime] (j : Qb →+* Ql p) (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p)) (x : Multiset ℤ) : Prop :=
  ∃ (H : Subgroup (PadicHodge.Γ p)) (J : Matrix (Fin m) (Fin m) ℤ) (β : Multiset ℕ),
    H ≤ PadicHodge.localGaloisComap j K P ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧ SemistableCompatibility.TyL J H (PadicHodge.localPullbackRep j r) ∧ 0 ∉ β ∧
    (∀ i, SemistableCompatibility.rkJ J i = (β.map (· - i)).sum) ∧ blockWeights₃ β = x

def TypeIndependentOfEmbedding : Prop := SemistableCompatibility.T.SemistableLocalLaws → ∀ (p m : ℕ) [Fact p.Prime] (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p))
  (x : Multiset ℤ) (j j' : Qb →+* Ql p), FiniteDimensional ℚ K → PadicHodge.Ind j P → PadicHodge.Ind j' P →
  HasMonodromyTypeAtEmbedding j K P r x → HasMonodromyTypeAtEmbedding j' K P r x
def ExJ : Prop := SemistableCompatibility.T.SemistableLocalLaws → ∀ (p m : ℕ) [Fact p.Prime] (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p))
  (j : Qb →+* Ql p), FiniteDimensional ℚ K → PadicHodge.Ind j P → IsRep (loc K P) r →
  PadicHodge.DeR (PadicHodge.localGaloisComap j K P) (PadicHodge.localPullbackRep j r) → ∃ β : Multiset ℕ, 0 ∉ β ∧ β.sum = m ∧ HasMonodromyTypeAtEmbedding j K P r (blockWeights₃ β)
def UqJ : Prop := SemistableCompatibility.T.SemistableLocalLaws → ∀ (p m : ℕ) [Fact p.Prime] (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p))
  (j : Qb →+* Ql p) (x x' : Multiset ℤ), FiniteDimensional ℚ K → PadicHodge.Ind j P →
  HasMonodromyTypeAtEmbedding j K P r x → HasMonodromyTypeAtEmbedding j K P r x' → x = x'
def TypeUnderFiniteExtension : Prop := SemistableCompatibility.T.SemistableLocalLaws → ∀ (p m : ℕ) [Fact p.Prime] (K L : Fld) (P : Ideal Zb) (r : Rep m (Ol p))
  (j : Qb →+* Ql p) (x : Multiset ℤ), FiniteDimensional ℚ K → K ≤ L → FiniteDimensional ℚ L → PadicHodge.Ind j P →
  (HasMonodromyTypeAtEmbedding j K P r x ↔ HasMonodromyTypeAtEmbedding j L P r x)
def GaloisTypeAtConjugatePlace : Prop := SemistableCompatibility.T.SemistableLocalLaws → ∀ (p m : ℕ) [Fact p.Prime] (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p)),
  FiniteDimensional ℚ K → P.IsMaximal → (p : Zb) ∈ P → IsRep (Gal K) r →
  ∀ s ∈ Gal K, ∀ x, HasWp K (s • P) r x ↔ HasWp K P r x
def CjJ : Prop := SemistableCompatibility.T.SemistableLocalLaws → ∀ (p m : ℕ) [Fact p.Prime] (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p)),
  FiniteDimensional ℚ K → P.IsMaximal → (p : Zb) ∈ P → IsRep (Gal K) r →
  ∀ s : G, (∀ g, g ∈ Gal K ↔ s⁻¹ * g * s ∈ Gal K) → ∀ x, HasWp K (s⁻¹ • P) r x ↔ HasWp K P (cjR s r) x
def CrJ : Prop := SemistableCompatibility.T.SemistableLocalLaws → ∀ (p m : ℕ) [Fact p.Prime] (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p)),
  FiniteDimensional ℚ K → P.IsMaximal → (p : Zb) ∈ P → IsRep (Gal K) r →
  ∀ μ, IsPotCrystallineWithWeights K μ r → HasWp K P r (Multiset.replicate m 0)
def TnJ : Prop := SemistableCompatibility.T.SemistableLocalLaws → ∀ (p m m' : ℕ) [Fact p.Prime] (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p))
  (r' : Rep m' (Ol p)) (j : Qb →+* Ql p) (x x' : Multiset ℤ), FiniteDimensional ℚ K → PadicHodge.Ind j P →
  IsRep (Gal K) r → IsRep (Gal K) r' → HasMonodromyTypeAtEmbedding j K P r x → HasMonodromyTypeAtEmbedding j K P r' x' → HasMonodromyTypeAtEmbedding j K P (tn r r') (multisetSumset x x')
def TypeOfSymmetricPower : Prop := SemistableCompatibility.T.SemistableLocalLaws → ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (P : Ideal Zb), FiniteDimensional ℚ K →
  P.IsMaximal → (p : Zb) ∈ P →
  ∀ (ι : Ql p ≃+* ℂ) [NumberField K] (U : Set (Ideal Zb)) a b (Y : Rep 2 (Ol p)) π (k : ℕ) (S : Rep (k + 1) (Ol p)),
    RankTwoBlockWithMonodromy ι K U a b Y π → IsSym k (Gal K) Y S → IsRep (Gal K) S → HasWp K P S (symPowerCharacterAtPlace U k P)
def TwistedSymPowerProductType : Prop := SemistableCompatibility.T.SemistableLocalLaws → ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (P : Ideal Zb), FiniteDimensional ℚ K →
  P.IsMaximal → (p : Zb) ∈ P →
  ∀ (ι : Ql p ≃+* ℂ) [NumberField K] (s D : ℕ) (θ : G → (Ol p)ˣ) (aθ : (Qb →+* Ql p) → ℤ) (Y : Fin s → Rep 2 (Ol p))
    (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (Z : Rep D (Ol p)) (U : Fin s → Set (Ideal Zb)) (a b : Fin s → ℤ)
    (π : Fin s → Cusp K (Fin 2)), IsRep (Gal K) (c1 θ) → IsPotCrystallineWithWeights K (fun j => {aθ j}) (c1 θ) →
    (∀ t, RankTwoBlockWithMonodromy ι K (U t) (a t) (b t) (Y t) (π t)) →
    IsRep (Gal K) Z → IsPrd (Gal K) θ Y k e Z → HasWp K P Z (wz U k P)

theorem jTp_asm (hL : SemistableCompatibility.T.SemistableLocalLaws) (he : TypeIndependentOfEmbedding) (hx : ExJ) (hu : UqJ) (hf : TypeUnderFiniteExtension) (hg : GaloisTypeAtConjugatePlace) (hc : CjJ) (hcr : CrJ)
    (ht : TnJ) (hs : TypeOfSymmetricPower) (hp : TwistedSymPowerProductType) : JTp := by
  intro p _ K P fK hP hpP
  obtain ⟨j₀, h₀⟩ := (PadicHodge.trans p).ex P hP hpP
  refine ⟨fun m r hr => ⟨?_, ?_, ?_, hg hL p m K P r fK hP hpP hr, hc hL p m K P r fK hP hpP hr,
    hcr hL p m K P r fK hP hpP hr, ?_⟩, hs hL p K P fK hP hpP, hp hL p K P fK hP hpP⟩
  · intro μ hd
    obtain ⟨⟨-, -, -, hrep⟩, hj⟩ := hd P hP hpP
    obtain ⟨β, h0, hsum, hw⟩ := hx hL p m K P r j₀ fK h₀ hrep (hj j₀ h₀).1
    exact ⟨β, h0, hsum, fun j hj' => he hL p m K P r _ j₀ j fK h₀ hj' hw⟩
  · intro x x' h h'
    exact hu hL p m K P r j₀ x x' fK h₀ (h j₀ h₀) (h' j₀ h₀)
  · intro L hKL fL x
    exact ⟨fun h j hj => (hf hL p m K L P r j x fK hKL fL hj).1 (h j hj),
      fun h j hj => (hf hL p m K L P r j x fK hKL fL hj).2 (h j hj)⟩
  · intro m' r' x x' hr' h h' j hj
    exact ht hL p m m' K P r r' j x x' fK hj hr hr' (h j hj) (h' j hj)

end JordanTypeOverP
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility.I (HasWp)
open JordanTypeOverP

namespace LocalTypeEmbeddingTransfer

theorem localType_of_conj {p n : ℕ} [Fact p.Prime] {J : Matrix (Fin n) (Fin n) ℤ} {H H' : Subgroup (PadicHodge.Γ p)}
    {ρ ρ' : PadicHodge.LRep p n} (X : GL (Fin n) (PadicHodge.Qp p)) (s : PadicHodge.Γ p) (o : IsOpen (H' : Set (PadicHodge.Γ p)))
    (le : ∀ g ∈ H', s⁻¹ * g * s ∈ H) (e : ∀ g ∈ H', ρ' g = X * ρ (s⁻¹ * g * s) * X⁻¹)
    (h : SemistableCompatibility.TyL J H ρ) : SemistableCompatibility.TyL J H' ρ' := by
  obtain ⟨r, hr⟩ := h
  exact ⟨_, ((PadicHodge.local_admissibility_laws p).res n H H' ρ ρ' X s o le e).2.2.2.2 r _ hr⟩

theorem emb {p m : ℕ} [Fact p.Prime] {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} {x : Multiset ℤ}
    {j j' : Qb →+* Ql p} (hP : P.IsMaximal) (h : PadicHodge.Ind j P) (h' : PadicHodge.Ind j' P) (hw : HasMonodromyTypeAtEmbedding j K P r x) :
    HasMonodromyTypeAtEmbedding j' K P r x := by
  obtain ⟨γ, e⟩ := LarsenPink.exists_gal hP h h'
  obtain ⟨H, J, β, hH, oH, hT, h0, hrk, hx⟩ := hw
  let H' : Subgroup (PadicHodge.Γ p) := H.comap (MulAut.conj γ⁻¹).toMonoidHom
  have mem : ∀ g, g ∈ H' ↔ γ⁻¹ * g * γ ∈ H := fun g => by
    show γ⁻¹ * g * γ⁻¹⁻¹ ∈ H ↔ _
    rw [inv_inv]
  have oH' : IsOpen (H' : Set (PadicHodge.Γ p)) := by
    have : (H' : Set (PadicHodge.Γ p)) = (fun g => γ⁻¹ * g * γ) ⁻¹' (H : Set (PadicHodge.Γ p)) := Set.ext fun g => mem g
    rw [this]
    exact oH.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  refine ⟨H', J, β, fun g hg => ?_, oH', ?_, h0, hrk, hx⟩
  · exact (PadicHodge.mem_localSubgroup_iff_conj_mem h h' e g).2 (hH ((mem g).1 hg))
  · refine localType_of_conj 1 γ oH' (fun g hg => (mem g).1 hg) (fun g _ => ?_) hT
    simp only [PadicHodge.localPullbackRep, inv_one, mul_one, one_mul]
    rw [LarsenPink.res_conj e]

end LocalTypeEmbeddingTransfer
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility.I (HasWp)
open JordanTypeOverP

namespace JordanTypeExistsUnique
open LocalTypeEmbeddingTransfer

theorem jd {p : ℕ} [Fact p.Prime] (hL : SemistableCompatibility.T.SemistableLocalLaws) {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (i : ℕ) :
    ((A.map (Int.castRingHom (PadicHodge.Qp p))) ^ i).rank = SemistableCompatibility.rkJ A i :=
  (((hL p).2.1.jordanForm (PadicHodge.Qp p) m 0 0 IsNilpotent.zero).2.2 A).2 i

theorem uq {p m : ℕ} [Fact p.Prime] (hL : SemistableCompatibility.T.SemistableLocalLaws) {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)}
    {j : Qb →+* Ql p} {x x' : Multiset ℤ} (hw : HasMonodromyTypeAtEmbedding j K P r x) (hw' : HasMonodromyTypeAtEmbedding j K P r x') : x = x' := by
  obtain ⟨H, J, β, -, oH, hT, h0, hrk, rfl⟩ := hw
  obtain ⟨H', J', β', -, oH', hT', h0', hrk', rfl⟩ := hw'
  have o2 : IsOpen ((H ⊓ H' : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := oH.inter oH'
  obtain ⟨q, hq⟩ := localType_of_conj (ρ := PadicHodge.localPullbackRep j r) (ρ' := PadicHodge.localPullbackRep j r) 1 1 o2 (fun g hg => by simpa using hg.1) (fun g _ => by simp) hT
  obtain ⟨q', hq'⟩ := localType_of_conj (ρ := PadicHodge.localPullbackRep j r) (ρ' := PadicHodge.localPullbackRep j r) 1 1 o2 (fun g hg => by simpa using hg.2) (fun g _ => by simp) hT'
  obtain ⟨Y, hY, -⟩ := (hL p).2.1.uq m _ _ _ _ _ _ hq hq'
  have rk : ∀ i, SemistableCompatibility.rkJ J i = SemistableCompatibility.rkJ J' i := fun i => by
    rw [← jd (p := p) hL J i, ← jd (p := p) hL J' i]
    have sc : SemiconjBy Y.val (J.map (Int.castRingHom (PadicHodge.Qp p))) (J'.map (Int.castRingHom (PadicHodge.Qp p))) :=
      hY.symm
    have e := (sc.pow_right i).eq
    rw [← Matrix.rank_mul_eq_right_of_isUnit_det Y.val _ (Matrix.isUnits_det_units Y), e,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnits_det_units Y)]
  have e1 : ∀ i, LefschetzRanks.rkW (blockWeights₃ β) i = LefschetzRanks.rkW (blockWeights₃ β') i := fun i => by
    rw [← (LefschetzRanks.typeCharacterSymmetricRank_holds β).2 i, ← (LefschetzRanks.typeCharacterSymmetricRank_holds β').2 i]
    have a := hrk i
    have b := hrk' i
    rw [rk i] at a
    exact a.symm.trans b
  exact LefschetzRanks.rSym_holds _ _ (LefschetzRanks.typeCharacterSymmetricRank_holds β).1 (LefschetzRanks.typeCharacterSymmetricRank_holds β').1 e1

theorem ex {p m : ℕ} [Fact p.Prime] (hL : SemistableCompatibility.T.SemistableLocalLaws) {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)}
    {j : Qb →+* Ql p} (fK : FiniteDimensional ℚ K) (h : PadicHodge.Ind j P) (hr : IsRep (loc K P) r)
    (hd : PadicHodge.DeR (PadicHodge.localGaloisComap j K P) (PadicHodge.localPullbackRep j r)) : ∃ β : Multiset ℕ, 0 ∉ β ∧ β.sum = m ∧ HasMonodromyTypeAtEmbedding j K P r (blockWeights₃ β) := by
  obtain ⟨H', le, -, hS⟩ := (hL p).2.2.2.2.2.2 m _ _ hd
  obtain ⟨q, J, hq⟩ := (hL p).2.1.ex m _ H' _ (LarsenPink.isRepL h hr) le hS
  have hN := ((hL p).2.1.str m _ _ _ _ hq).1
  obtain ⟨γ, -, -, hγ, -, -⟩ := LefschetzRanks.jmT_holds (PadicHodge.Qp p) m _ hN
  refine ⟨γ, hγ.2.1, hγ.2.2.1, PadicHodge.localGaloisComap j K P, J, γ, le_rfl, LarsenPink.isOpen_localGaloisSubgroup h K, ⟨q, hq⟩, hγ.2.1,
    fun i => ?_, rfl⟩
  rw [← jd (p := p) hL J i]
  exact hγ.2.2.2 i

end JordanTypeExistsUnique

theorem JordanTypeOverP.uqJ_holds : UqJ := fun hL p _ _ _ _ _ _ _ _ _ _ hw hw' => JordanTypeExistsUnique.uq (p := p) hL hw hw'
theorem JordanTypeOverP.exJ_holds : ExJ := fun hL p _ _ _ _ _ _ fK h hr hd => JordanTypeExistsUnique.ex (p := p) hL fK h hr hd
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility.I (HasWp)
open JordanTypeOverP

namespace LocalFieldConjugation
open LocalTypeEmbeddingTransfer

theorem gal_le {K L : Fld} (hKL : K ≤ L) : Gal L ≤ Gal K := fun _ hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (hKL hx)

theorem fld {p m : ℕ} [Fact p.Prime] {K L : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} {j : Qb →+* Ql p}
    {x : Multiset ℤ} (hKL : K ≤ L) (fL : FiniteDimensional ℚ L) (h : PadicHodge.Ind j P) :
    HasMonodromyTypeAtEmbedding j K P r x ↔ HasMonodromyTypeAtEmbedding j L P r x := by
  constructor
  · rintro ⟨H, J, β, hH, oH, hT, h0, hrk, hx⟩
    have o2 : IsOpen ((H ⊓ PadicHodge.localGaloisComap j L P : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) :=
      oH.inter (LarsenPink.isOpen_localGaloisSubgroup h L)
    refine ⟨H ⊓ PadicHodge.localGaloisComap j L P, J, β, inf_le_right, o2, ?_, h0, hrk, hx⟩
    exact localType_of_conj 1 1 o2 (fun g hg => by simpa using hg.1) (fun g _ => by simp) hT
  · rintro ⟨H, J, β, hH, oH, hT, h0, hrk, hx⟩
    refine ⟨H, J, β, fun g hg => ?_, oH, hT, h0, hrk, hx⟩
    exact (LarsenPink.mem_localGaloisSubgroup_iff h).2 (gal_le hKL ((LarsenPink.mem_localGaloisSubgroup_iff h).1 (hH hg)))

theorem comp {p m : ℕ} [Fact p.Prime] {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} {j : Qb →+* Ql p}
    {x : Multiset ℤ} (s : G) (hs : ∀ g, g ∈ Gal K ↔ s⁻¹ * g * s ∈ Gal K) (h : PadicHodge.Ind j P) :
    HasMonodromyTypeAtEmbedding (j.comp (s : Qb →+* Qb)) K (s⁻¹ • P) r x ↔ HasMonodromyTypeAtEmbedding j K P (cjR s r) x := by
  have h' := LarsenPink.Ind.comp h s
  have eL : PadicHodge.localGaloisComap (j.comp (s : Qb →+* Qb)) K (s⁻¹ • P) = PadicHodge.localGaloisComap j K P := by
    ext g
    rw [LarsenPink.mem_localGaloisSubgroup_iff h', LarsenPink.mem_localGaloisSubgroup_iff h, PadicHodge.res_comp]
    exact (hs _).symm
  have eP : PadicHodge.localPullbackRep (j.comp (s : Qb →+* Qb)) r = PadicHodge.localPullbackRep j (cjR s r) := by
    funext g
    simp only [PadicHodge.localPullbackRep]
    rw [PadicHodge.res_comp]
    rfl
  unfold HasMonodromyTypeAtEmbedding
  rw [eL, eP]

theorem cj {p m : ℕ} [Fact p.Prime] {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} (s : G)
    (hs : ∀ g, g ∈ Gal K ↔ s⁻¹ * g * s ∈ Gal K) (x : Multiset ℤ) :
    HasWp K (s⁻¹ • P) r x ↔ HasWp K P (cjR s r) x := by
  constructor
  · intro hw j hj
    exact (comp s hs hj).1 (hw _ (LarsenPink.Ind.comp hj s))
  · intro hw j' hj'
    have hj : PadicHodge.Ind (j'.comp ((s⁻¹ : G) : Qb →+* Qb)) P := by
      simpa [smul_smul] using LarsenPink.Ind.comp hj' s⁻¹
    have e : (j'.comp ((s⁻¹ : G) : Qb →+* Qb)).comp (s : Qb →+* Qb) = j' := by
      ext y
      show j' ((s⁻¹ : G) (s y)) = j' y
      rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    have := (comp s hs hj).2 (hw _ hj)
    rwa [e] at this

end LocalFieldConjugation

theorem JordanTypeOverP.typeIndependentOfEmbedding_holds : TypeIndependentOfEmbedding := fun _ _ _ _ _ _ _ _ _ _ _ h h' hw => LocalTypeEmbeddingTransfer.emb h.max h h' hw
theorem JordanTypeOverP.typeUnderFiniteExtension_holds : TypeUnderFiniteExtension := fun _ _ _ _ _ _ _ _ _ _ _ hKL fL h => LocalFieldConjugation.fld hKL fL h
theorem JordanTypeOverP.cjJ_holds : CjJ := fun _ _ _ _ _ _ _ _ _ _ _ s hs x => LocalFieldConjugation.cj s hs x
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility.I (HasWp)
open JordanTypeOverP

namespace PotCrystallineTrivialMonodromy

theorem rk0 (m i : ℕ) : SemistableCompatibility.rkJ (0 : Matrix (Fin m) (Fin m) ℤ) i = ((Multiset.replicate m 1).map (· - i)).sum := by
  rcases i with _ | i
  · simp [SemistableCompatibility.rkJ]
  · simp [SemistableCompatibility.rkJ, Multiset.map_replicate]

theorem wts_replicate_one (m : ℕ) : blockWeights₃ (Multiset.replicate m 1) = Multiset.replicate m 0 := by
  induction m with
  | zero => simp [blockWeights₃]
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.replicate_succ, ← ih]
    simp [blockWeights₃]

theorem cr {p m : ℕ} [Fact p.Prime] (hL : SemistableCompatibility.T.SemistableLocalLaws) {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} {μ : HodgeTateWeightFamily p}
    (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (hc : IsPotCrystallineWithWeights K μ r) : HasWp K P r (Multiset.replicate m 0) := by
  obtain ⟨⟨k', hk, fk, ⟨-, -, -, hrep⟩, hcr⟩, -⟩ := hc P hP hp
  intro j h
  have hC := hcr j h
  have hS := (hL p).1.cris m _ _ hC
  have := fk
  obtain ⟨q, J, hq⟩ := (hL p).2.1.ex m _ _ _ (LarsenPink.isRepL h hrep) le_rfl hS
  have hJ : J.map (Int.castRingHom (PadicHodge.Qp p)) = 0 :=
    ((PadicHodge.weilDeligne_laws (p := p)).cris m _ _ _ _ hq).1.1 ⟨_, le_rfl, hC⟩
  refine ⟨PadicHodge.localGaloisComap j k' P, 0, Multiset.replicate m 1,
    fun g hg => (LarsenPink.mem_localGaloisSubgroup_iff h).2 (LocalFieldConjugation.gal_le hk ((LarsenPink.mem_localGaloisSubgroup_iff h).1 hg)), LarsenPink.isOpen_localGaloisSubgroup h k', ⟨q, ?_⟩,
    fun h0 => absurd (Multiset.eq_of_mem_replicate h0) (by norm_num), rk0 m, wts_replicate_one m⟩
  rw [Matrix.map_zero _ (map_zero _)]
  rwa [hJ] at hq

end PotCrystallineTrivialMonodromy

theorem JordanTypeOverP.crJ_holds : CrJ := fun hL p _ _ _ _ _ _ hP hp _ μ hc => PotCrystallineTrivialMonodromy.cr (p := p) (μ := μ) hL hP hp hc
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open JordanTypeOverP

theorem jTp_of (hL : SemistableCompatibility.T.SemistableLocalLaws) (hg : GaloisTypeAtConjugatePlace) (ht : TnJ) (hs : TypeOfSymmetricPower) (hp : TwistedSymPowerProductType) : JTp :=
  jTp_asm hL typeIndependentOfEmbedding_holds exJ_holds uqJ_holds typeUnderFiniteExtension_holds hg cjJ_holds crJ_holds ht hs hp

end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
end
