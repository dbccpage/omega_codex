import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p n : ℕ} [Fact p.Prime]

def tau (A : Rep 2 (Ol p)) (h : G) : Ql p := (gen A h).val.trace * (gen A h⁻¹).val.trace
def Sep (K : Fld) (A A' : Rep 2 (Ol p)) : Prop := ∀ N : Fld, FiniteDimensional ℚ N →
  ∃ h ∈ Gal (K ⊔ N), tau A h ≠ 4 ∧ tau A h ≠ tau A' h
def cjR {m : ℕ} {A : Type} [CommRing A] (s : G) (r : Rep m A) : Rep m A := fun g => r (s⁻¹ * g * s)
def InertiaImageInfinite (K : Fld) (P : Ideal Zb) (Y : Rep n (Ol p)) : Prop :=
  ∀ N : Fld, FiniteDimensional ℚ N → ∃ g ∈ Ine P ⊓ Gal K ⊓ Gal N, Y g ≠ 1
def IsPureOfWeightAt (ι : Ql p ≃+* ℂ) (K : Fld) (P : Ideal Zb) (Y : Rep n (Ol p)) (w : ℤ) : Prop := ∃ N : Fld, K ≤ N ∧
  FiniteDimensional ℚ N ∧ ∀ φ, IsFrob N P φ → ∀ α, (gen Y φ).val.charpoly.IsRoot α → ∃ i : ℤ, |i| ≤ 1 ∧
    ‖ι α‖ ^ 2 = (GaloisComparison.qq N P : ℝ) ^ ((i - w : ℤ) : ℝ) ∧ (¬ InertiaImageInfinite K P Y → i = 0)

def JT {m : ℕ} (u : Matrix (Fin m) (Fin m) (Ql p)) (β : Multiset ℕ) : Prop :=
  IsNilpotent (u - 1) ∧ 0 ∉ β ∧ β.sum = m ∧ ∀ i : ℕ, ((u - 1) ^ i).rank = (β.map fun b => b - i).sum
def Wild (P : Ideal Zb) (g : G) : Prop := ∃ (z : Qb) (a : ℕ), (z : Qb) ^ 2 ^ 0 = z ∧ g ∈ Ine P ∧ g z ≠ z ∧
  ∃ π : Zb, (π : Qb) ≠ 0 ∧ π ∈ P ∧ z ^ (Nat.card (Zb ⧸ P)) ^ a = π
def HasJordanType {m : ℕ} (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p)) (β : Multiset ℕ) : Prop :=
  (InertiaImageInfinite K P r → ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, r g = 1 ∨ JT (gen r g).val β) ∧
    (¬ InertiaImageInfinite K P r → β = Multiset.replicate m 1)
def JTa : Prop := ∀ (p : ℕ) [Fact p.Prime],
  (∀ (m : ℕ) (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p)), FiniteDimensional ℚ K → P.IsMaximal → (p : Zb) ∉ P →
    IsRep (loc K P) r → ∃ β, HasJordanType K P r β) ∧
  (∀ (m : ℕ) (K : Fld) (P : Ideal Zb) (r r' : Rep m (Ol p)) (β β' : Multiset ℕ), FiniteDimensional ℚ K → P.IsMaximal →
    (p : Zb) ∉ P → IsRep (loc K P) r → IsRep (loc K P) r' → HasJordanType K P r β → HasJordanType K P r' β' →
    (β = β' ↔ MonEq K P r r')) ∧
  (∀ (m : ℕ) (K L : Fld) (P : Ideal Zb) (r : Rep m (Ol p)) (β : Multiset ℕ), FiniteDimensional ℚ K → K ≤ L →
    FiniteDimensional ℚ L → P.IsMaximal → (p : Zb) ∉ P → IsRep (loc K P) r → (HasJordanType K P r β ↔ HasJordanType L P r β)) ∧
  (∀ (m : ℕ) (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p)) (s : G), FiniteDimensional ℚ K → P.IsMaximal → (p : Zb) ∉ P →
    s ∈ Gal (kp K) → (∀ g, g ∈ Gal K ↔ s⁻¹ * g * s ∈ Gal K) → ∀ β, HasJordanType K (s⁻¹ • P) r β ↔ HasJordanType K P (cjR s r) β) ∧
  (∀ (K : Fld) (P : Ideal Zb) (Y : Rep 2 (Ol p)) (k : ℕ) (S : Rep (k + 1) (Ol p)), FiniteDimensional ℚ K → P.IsMaximal →
    (p : Zb) ∉ P → IsRep (loc K P) Y → IsSym k (Gal K) Y S → (InertiaImageInfinite K P Y → HasJordanType K P S {k + 1}) ∧
    (¬ InertiaImageInfinite K P Y → HasJordanType K P S (Multiset.replicate (k + 1) 1))) ∧
  (∀ (m m' : ℕ) (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p)) (r' : Rep m' (Ol p)) (β : Multiset ℕ),
    FiniteDimensional ℚ K → P.IsMaximal → (p : Zb) ∉ P → IsRep (loc K P) r → IsRep (loc K P) r' → HasJordanType K P r β →
    HasJordanType K P r' (Multiset.replicate m' 1) → HasJordanType K P (tn r r') (m' • β) ∧ HasJordanType K P (tn r' r) (m' • β)) ∧
  ∀ (N d : ℕ) (L M : Fld) (P : Ideal Zb) (I : Type) [Fintype I] (σ : I → G) (e : Fin N ≃ I × Fin d) (Z : Rep d (Ol p))
    (B : Rep N (Ol p)) (β : I → Multiset ℕ), FiniteDimensional ℚ L → FiniteDimensional ℚ M → GalOver L M → P.IsMaximal →
    (p : Zb) ∉ P → IsCosetRepresentativeSystem L M σ → IsInducedInBasis L M σ e Z B → IsRep (Gal L) B → IsRep (Gal M) Z →
    (∀ i, HasJordanType M ((σ i)⁻¹ • P) Z (β i)) → HasJordanType L P B (∑ i, β i)

def IsPrd {s D : ℕ} (H : Subgroup G) (θ : G → (Ol p)ˣ) (Y : Fin s → Rep 2 (Ol p)) (k : Fin s → ℕ)
    (e : Fin D ≃ ∀ t, Fin (k t + 1)) (Z : Rep D (Ol p)) : Prop :=
  ∀ g ∈ H, ∀ u v, (Z g).val u v = (θ g : Ol p) * ∏ t, symMat (k t) (Y t g).val (e u t) (e v t)
def symPowerProductWeights₂ {s : ℕ} (aθ : (Qb →+* Ql p) → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ) (k : Fin s → ℕ) : HodgeTateWeightFamily p := fun j =>
  (Finset.univ : Finset (∀ t : Fin s, Fin (k t + 1))).val.map fun x =>
    aθ j + ∑ t, (((k t : ℤ) - (x t : ℕ)) * a t j + ((x t : ℕ) : ℤ) * b t j)
structure Core (ι : Ql p ≃+* ℂ) (L M : Fld) [NumberField L] [NumberField M] (I : Type) [Fintype I] (σ : I → G)
    (s : ℕ) (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (w : Fin s → ℤ)
    (a b : Fin s → (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ) (χ : Cusp M (Fin 1)) (wθ : ℤ) (aθ : (Qb →+* Ql p) → ℤ) : Prop where
  fdL : Fd L
  fdM : Fd M
  gal : GalOver L M
  gal' : GalOver (kp L) M
  cosetRepresentatives : IsCosetRepresentativeSystem L M σ
  cyc : ∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal M
  aut : ∀ t, Aut M ι (w t) (fun j => {a t j, b t j}) (Y t) (πY t)
  big : ∀ t, HasBigAdjointImage M (Y t)
  sep : ∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))
  autθ : Aut M ι wθ (fun j => {aθ j}) (c1 θ) χ
  pure : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (∀ t, IsPureOfWeightAt ι M P (Y t) (w t)) ∧ ChW ι M P θ wθ ∧
    ∀ t t', InertiaImageInfinite M P (Y t) → InertiaImageInfinite M P (Y t') → t = t'
def RegularElementsDense {N : ℕ} (K : Fld) (B : Rep N (Ol p)) : Prop := ∀ N' : Fld, FiniteDimensional ℚ N' → ∀ g₀ ∈ CyclotomicTowerGalois p K,
  ∃ g ∈ CyclotomicTowerGalois p (K ⊔ N'), (gen B (g₀ * g)).val.charpoly.Separable
def FilCore : Prop := ∀ (p s D N : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M : Fld) [NumberField L] [NumberField M]
  (I : Type) [Fintype I] (σ : I → G) (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (w : Fin s → ℤ)
  (a b : Fin s → (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ) (χ : Cusp M (Fin 1)) (wθ : ℤ) (aθ : (Qb →+* Ql p) → ℤ)
  (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ I × Fin D) (Z : Rep D (Ol p)) (B : Rep N (Ol p))
  (ρ : Rep N (Ol p)) (μ : HodgeTateWeightFamily p),
  Core ι L M I σ s Y πY w a b θ χ wθ aθ → IsPrd (Gal M) θ Y k eZ Z → IsInducedInBasis L M σ eB Z B → IsRep (Gal L) B → IsRep (Gal M) Z →
  IsSymmetricallyPolarised M (wθ + ∑ t, k t * w t) Z → (∃ t, ¬ 2 ∣ k t) → (∀ j, μ j = inducedWeights σ (symPowerProductWeights₂ aθ a b k) j ∧ (μ j).Nodup) → IsRep (Gal L) ρ → IsIrreducibleOnCyclotomicTower L ρ →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ β : I → Multiset ℕ, HasJordanType L P ρ (∑ i, β i) ∧ ∀ i,
    HasJordanType M ((σ i)⁻¹ • P) Z (β i)) →
  ∃ Ψ : Cusp L (Fin N), Aut L ι (wθ + ∑ t, k t * w t) μ B Ψ ∧ IsSymmetricallyPolarised L (wθ + ∑ t, k t * w t) B ∧ RegularElementsSpan₂ L ρ B ∧
    RegularElementsDense L B ∧ IsIrreducibleOnCyclotomicTower L B ∧
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq L P ρ B ∧ IsGenericAfterTensoring ι L P B) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (∀ g ∈ Gal L, Ine (g • P) ⊓ Gal L ≤ Gal M ∧ Sph χ (g • P) ∧ ∀ t, Sph (πY t) (g • P)) →
      Sph Ψ P
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p n : ℕ} [Fact p.Prime]

def cz {T C : Type} (A : T → Rep 2 (Ol p)) (χ : C → G → (Ol p)ˣ) (g : G) (s : T → Matrix (Fin 2) (Fin 2) (Ql p)) :
    (T × Fin 2 × Fin 2) ⊕ C → Ql p :=
  Sum.elim (fun q => ((gen (A q.1) g).val * s q.1) q.2.1 q.2.2) fun c => ((χ c g : Ol p) : Ql p)
def IsJointlyZariskiDense {T C : Type} (K : Fld) (A : T → Rep 2 (Ol p)) (χ : C → G → (Ol p)ˣ) : Prop :=
  ∀ N : Fld, FiniteDimensional ℚ N → ∀ f : MvPolynomial ((T × Fin 2 × Fin 2) ⊕ C) (Ql p),
    (∀ g ∈ CyclotomicTowerGalois p (K ⊔ N), MvPolynomial.eval (cz A χ g 1) f = 0) →
    ∀ g ∈ CyclotomicTowerGalois p (K ⊔ N), ∀ s : T → Matrix (Fin 2) (Fin 2) (Ql p), (∀ t, (s t).det = 1) →
      MvPolynomial.eval (cz A χ g s) f = 0
def JointDensityConjugation : Prop := JointDensityDichotomy → JointDensityByDimension → ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (T C : Type) [Fintype T] [Fintype C] [DecidableEq T]
  (A : T → Rep 2 (Ol p)) (χ : C → G → (Ol p)ˣ), FiniteDimensional ℚ K → (∀ t, IsRep (Gal K) (A t) ∧ HasBigAdjointImage K (A t)) →
  (∀ c, IsRep (Gal K) (c1 (χ c))) → (∀ t t', t ≠ t' → Sep K (A t) (A t')) → IsJointlyZariskiDense K A χ
def CjL : Prop := ∀ (p m : ℕ) [Fact p.Prime] (K : Fld) (s : G) (A : Rep m (Ol p)), FiniteDimensional ℚ K →
  (∀ g, g ∈ Gal K ↔ s⁻¹ * g * s ∈ Gal K) → IsRep (Gal K) A → IsRep (Gal K) (cjR s A) ∧ (HasBigAdjointImage K A → HasBigAdjointImage K (cjR s A)) ∧
    ∀ A' : Rep 2 (Ol p), m = 2 → HEq A A' → ∀ A'' : Rep 2 (Ol p), Sep K A' A'' → Sep K (cjR s A') (cjR s A'')
def SeparableCharpolyDetector : Prop := ∀ (F : Type) [Field F] (m : ℕ), ∃ f : MvPolynomial (Fin m × Fin m) F, ∀ x : Matrix (Fin m) (Fin m) F,
  MvPolynomial.eval (fun q => x q.1 q.2) f ≠ 0 ↔ x.charpoly.Separable
def BlockMonomialRegularity : Prop := ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (I : Type) [Fintype I] [DecidableEq I] (d N : ℕ)
  (e : Fin N ≃ I × Fin d) (π : Equiv.Perm I) (x : I → Matrix (Fin d) (Fin d) F) (Gh Gs : Set (Matrix (Fin d) (Fin d) F)),
  (∀ k : ℕ, (∃ i, (π ^ k) i = i) → π ^ k = 1) → (∀ i, x i ∈ Gh) → (∀ y z, y ∈ Gh → z ∈ Gh → y * z ∈ Gh) → (∀ y z, y ∈ Gh → z ∈ Gs → y * z ∈ Gh) →
  (∀ y ∈ Gh, ∀ T : Finset F, ∃ s ∈ Gs, (y * s).charpoly.Separable ∧ ∀ t ∈ T, ¬ (y * s).charpoly.IsRoot t) →
  ∃ s : I → Matrix (Fin d) (Fin d) F, (∀ i, s i ∈ Gs) ∧
    (Matrix.reindex e.symm e.symm (fun u v => if π u.1 = v.1 then (x u.1 * s u.1) u.2 v.2 else 0)).charpoly.Separable
def SpanningFromDensity : Prop := ∀ (p N : ℕ) [Fact p.Prime] (K : Fld) (ρ B : Rep N (Ol p)), FiniteDimensional ℚ K → IsRep (Gal K) ρ →
  IsRep (Gal K) B → RegularElementsDense K B → IsIrreducibleOnCyclotomicTower K ρ → IsIrreducibleOnCyclotomicTower K B → RegularElementsSpan₂ K ρ B
def SymmetricPowerBlockAlgebra : Prop := ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (s D : ℕ) (k : Fin s → ℕ)
  (e : Fin D ≃ ∀ t, Fin (k t + 1)),
  let Φ : (Fin s → Matrix (Fin 2) (Fin 2) F) → Matrix (Fin D) (Fin D) F := fun y u v => ∏ t, symMat (k t) (y t) (e u t) (e v t)
  (∀ y z, Φ (y * z) = Φ y * Φ z) ∧ Φ 1 = 1 ∧ (∀ (c : F) y, Φ (fun t => if t = t then c • y t else y t) = c ^ (∑ t, k t) • Φ y) ∧
  Submodule.span F (Set.range fun y : Fin s → Matrix (Fin 2) (Fin 2) F => Φ y) = ⊤ ∧
  ((∃ t, ¬ 2 ∣ k t) → ∀ y : Fin s → Matrix (Fin 2) (Fin 2) F, (∀ t, (y t).det ≠ 0) → ∀ T : Finset F,
    ∃ z : Fin s → Matrix (Fin 2) (Fin 2) F, (∀ t, (z t).det = 1) ∧ (Φ (y * z)).charpoly.Separable ∧
      ∀ t ∈ T, ¬ (Φ (y * z)).charpoly.IsRoot t) ∧
  ∀ (A : Type) [CommRing A] (f : A →+* F) (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A), (symMat k x).map f = symMat k (x.map f)
def BlockProductAutomorphy : Prop := ∀ (p s D : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (Y : Fin s → Rep 2 (Ol p))
  (πY : Fin s → Cusp M (Fin 2)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ) (χ : Cusp M (Fin 1))
  (wθ : ℤ) (aθ : (Qb →+* Ql p) → ℤ) (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (Z : Rep D (Ol p)), Fd M →
  (∀ t, Aut M ι (w t) (fun j => {a t j, b t j}) (Y t) (πY t)) → Aut M ι wθ (fun j => {aθ j}) (c1 θ) χ →
  IsPrd (Gal M) θ Y k eZ Z → (∀ j, (symPowerProductWeights₂ aθ a b k j).Nodup) → IsJointlyZariskiDense M Y (fun _ : Unit => θ) →
  IsRep (Gal M) Z ∧ Irr (Gal M) (gen Z) ∧ ∃ Ψ : Cusp M (Fin D), Aut M ι (wθ + ∑ t, k t * w t) (symPowerProductWeights₂ aθ a b k) Z Ψ ∧
    ∀ P : Ideal Zb, P.IsMaximal → Sph χ P → (∀ t, Sph (πY t) P) → Sph Ψ P
def SymmetricPairingBlocksInduction : Prop := ∀ (p s D N : ℕ) [Fact p.Prime] (L M : Fld) (I : Type) [Fintype I] (σ : I → G) (Y : Fin s → Rep 2 (Ol p))
  (w : Fin s → ℤ) (θ : G → (Ol p)ˣ) (wθ : ℤ) (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ I × Fin D)
  (Z : Rep D (Ol p)) (B : Rep N (Ol p)) (e : ℤ), Fd L → Fd M → GalOver L M → GalOver (kp L) M → IsCosetRepresentativeSystem L M σ →
  ((∀ t, IsSymmetricallyPolarised M (w t) (Y t)) → IsSymmetricallyPolarised M wθ (c1 θ) → IsPrd (Gal M) θ Y k eZ Z → IsSymmetricallyPolarised M (wθ + ∑ t, k t * w t) Z) ∧
  (IsInducedInBasis L M σ eB Z B → IsRep (Gal L) B → IsSymmetricallyPolarised M e Z → IsSymmetricallyPolarised L e B)
def GenericityFromPurity : Prop := ∀ (p s D N : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M : Fld) (I : Type) [Fintype I] (σ : I → G)
  (Y : Fin s → Rep 2 (Ol p)) (w : Fin s → ℤ) (θ : G → (Ol p)ˣ) (wθ : ℤ) (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1))
  (eB : Fin N ≃ I × Fin D) (Z : Rep D (Ol p)) (B : Rep N (Ol p)) (P : Ideal Zb), Fd L → Fd M → GalOver L M → IsCosetRepresentativeSystem L M σ →
  P.IsMaximal → (p : Zb) ∉ P → IsPrd (Gal M) θ Y k eZ Z → IsInducedInBasis L M σ eB Z B → IsRep (Gal L) B → IsRep (Gal M) Z →
  (∀ t, IsRep (Gal M) (Y t)) → IsRep (Gal M) (c1 θ) →
  (∀ i, (∀ t, IsPureOfWeightAt ι M ((σ i)⁻¹ • P) (Y t) (w t)) ∧ ChW ι M ((σ i)⁻¹ • P) θ wθ ∧
    ∀ t t', InertiaImageInfinite M ((σ i)⁻¹ • P) (Y t) → InertiaImageInfinite M ((σ i)⁻¹ • P) (Y t') → t = t') → IsGenericAfterTensoring ι L P B
def CoreOf : Prop := JointDensityDichotomy → JointDensityByDimension → JointDensityConjugation → CjL → SeparableCharpolyDetector → BlockMonomialRegularity → SpanningFromDensity → SymmetricPowerBlockAlgebra → BlockProductAutomorphy → SymmetricPairingBlocksInduction → GenericityFromPurity → JTa → IndX → FilCore
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p n : ℕ} [Fact p.Prime]

def CyclicTotallyRealExtension₂ : Prop := ∀ (F L X : Fld) (q : ℕ) (S : Finset (Ideal Zb)), TR F → Fd L → kp L = F → q.Prime →
  FiniteDimensional ℚ X → GalOver F X → (∀ P ∈ S, P.IsMaximal) →
  ∃ F' : Fld, TR F' ∧ GalOver F F' ∧ (Gal F').relIndex (Gal F) = q ∧
    (∀ a ∈ Gal F, ∀ b ∈ Gal F, a * b * a⁻¹ * b⁻¹ ∈ Gal F') ∧ LinearlyDisjointFromGalois F F' X ∧ (∀ P ∈ S, loc F P ≤ Gal F') ∧
    ∀ P : Ideal Zb, P.IsMaximal → Spl L P ∨ Ine P ⊓ Gal F ≤ Gal F'
def EllipticCurveWithReduction : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Fld) (Um Ug : Finset (Ideal Zb)), TR F →
  (∀ P ∈ Um ∪ Ug, P.IsMaximal ∧ (p : Zb) ∉ P) → (∀ P ∈ Um, ∀ Q ∈ Ug, P.under (𝓞 F) ≠ Q.under (𝓞 F)) →
  ∃ W : WeierstrassCurve Qb, EllipticTateModule.IsEllipticCurveOver F W ∧ (∀ P ∈ Um, ¬ TotallyRealModularity.IsJIntegralAt W P) ∧ (∀ P ∈ Ug, ∃ a, EllipticTateModule.GoodAt F W P a) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ a, EllipticTateModule.GoodAt F W P a ∧ ¬ (p : ℤ) ∣ a
structure Blk (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (B₀ : Finset ℕ) (U : Set (Ideal Zb)) (w : ℤ)
    (a b : (Qb →+* Ql p) → ℤ) (Y : Rep 2 (Ol p)) (π : Cusp M (Fin 2)) : Prop where
  aut : Aut M ι w (fun j => {a j, b j}) Y π
  big : HasBigAdjointImage M Y
  pol : IsSymmetricallyPolarised M w Y
  nz : ∀ P ∈ U, InertiaImageInfinite M P Y
  sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → Sph π P
  pure : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsPureOfWeightAt ι M P Y w
def RankTwoBlockExtension : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Yv : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ),
  Fd L → ContainsTwoPRootsOfUnity p L → Fd M → GalOver L M → GalOver (kp L) M → FieldTower₃ L M → IsCosetRepresentativeSystem L M σ → p ∉ B₀ →
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M) →
  (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) →
  IsSplitPlaceSetAwayFromEll p M Un → (∀ P ∈ Un, ¬ Off B₀ P) → (∀ t, Disjoint Un (U t)) →
  an ≠ bn → (∀ j, an j + bn j = 1) → AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {an j, bn j}) → IsAvoidField L Yv → M ≤ Yv →
  ∃ (L' : Fld) (_ : NumberField L') (_ : NumberField (M ⊔ L' : Fld)) (σ' : I → G) (Yn : Rep 2 (Ol p))
    (πn : Cusp (M ⊔ L' : Fld) (Fin 2)) (πY' : Fin s → Cusp (M ⊔ L' : Fld) (Fin 2)),
    FieldTower₃ L L' ∧ Fd L' ∧ Fd (M ⊔ L') ∧ LinearlyDisjointFromGalois L L' Yv ∧ IsCosetRepresentativeSystem L' (M ⊔ L') σ' ∧ (∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L' P ∧ loc L' P ≤ Gal (M ⊔ L')) ∧
    (∀ t, Blk ι (M ⊔ L') B₀ (U t) (w t) (a t) (b t) (Y t) (πY' t)) ∧ Blk ι (M ⊔ L') B₀ Un 1 an bn Yn πn ∧
    ∀ i i' (t t' : Option (Fin s)), (i, t) ≠ (i', t') →
      Sep (M ⊔ L') (cjR (σ' i) (t.elim Yn Y)) (cjR (σ' i') (t'.elim Yn Y))
section loc
open PadicHodge PH
def HasTwoWeightClusters {n₁ n₂ : ℕ} (H : Subgroup (Γ p)) (ρ : LRep p (n₁ + n₂)) (ρ₁ : LRep p n₁) (ρ₂ : LRep p n₂) : Prop :=
  ∃ (X : GL (Fin (n₁ + n₂)) (Qp p)) (M₁ M₂ : Γ p → Multiset ℤ) (γ₁ γ₂ : Γ p), 0 < n₁ ∧ 0 < n₂ ∧
    (∀ g ∈ H, (ρ g).val = X.val * Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (ρ₁ g).val 0 0 (ρ₂ g).val) * X⁻¹.val) ∧
    PadicHodge.Crys H ρ₁ ∧ PadicHodge.Crys H ρ₂ ∧ PadicHodge.IsIntegralRepOn H ρ₁ ∧ PadicHodge.IsIntegralRepOn H ρ₂ ∧ (∀ γ, PadicHodge.HasHT H ρ₁ γ (M₁ γ) ∧ PadicHodge.HasHT H ρ₂ γ (M₂ γ)) ∧
    (∀ x ∈ M₁ γ₁, ∀ y ∈ M₂ γ₁, x < y) ∧ ∀ x ∈ M₁ γ₂, ∀ y ∈ M₂ γ₂, y < x
def RelCl : Prop := PhiModuleTheory.P.PDp p → PadicHodge.T.LocalPotDiagonalizable p → ∀ (N n₁ n₂ n₁' n₂' : ℕ) (H : Subgroup (Γ p)) (ρ ρ' : LRep p N)
  (ρ₁ : LRep p n₁) (ρ₂ : LRep p n₂) (ρ₁' : LRep p n₁') (ρ₂' : LRep p n₂') (M : Γ p → Multiset ℤ) (h : N = n₁ + n₂)
  (h' : N = n₁' + n₂'), IsOpen (H : Set (Γ p)) → (∀ γ, (M γ).Nodup ∧ PadicHodge.HasHT H ρ γ (M γ) ∧ PadicHodge.HasHT H ρ' γ (M γ)) →
  HasTwoWeightClusters H (h ▸ ρ) ρ₁ ρ₂ → HasTwoWeightClusters H (h' ▸ ρ') ρ₁' ρ₂' → PadicHodge.Rel ρ ρ'
end loc
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

def BlkUp : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Yv : Fld) [NumberField M] (B₀ : Finset ℕ)
  (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ) (Y : Fin s → Rep 2 (Ol p))
  (πY : Fin s → Cusp M (Fin 2)), Fd L → Fd M → GalOver L M → IsAvoidField L Yv → M ≤ Yv →
  (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) →
  ∃ Z : Fld, IsAvoidField L Z ∧ Yv ≤ Z ∧ ∀ (L' : Fld) (_ : NumberField (M ⊔ L' : Fld)), FieldTower₃ L L' → Fd L' → Fd (M ⊔ L') →
    LinearlyDisjointFromGalois L L' Z → ∃ πY' : Fin s → Cusp (M ⊔ L' : Fld) (Fin 2), ∀ t, Blk ι (M ⊔ L') B₀ (U t) (w t) (a t) (b t) (Y t) (πY' t)
def ExistsAdditionalRankTwoBlock : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Z : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ),
  Fd L → ContainsTwoPRootsOfUnity p L → Fd M → GalOver L M → GalOver (kp L) M → FieldTower₃ L M → IsCosetRepresentativeSystem L M σ → p ∉ B₀ →
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M) →
  (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) →
  IsSplitPlaceSetAwayFromEll p M Un → (∀ P ∈ Un, ¬ Off B₀ P) → (∀ t, Disjoint Un (U t)) →
  an ≠ bn → (∀ j, an j + bn j = 1) → AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {an j, bn j}) → IsAvoidField L Z → M ≤ Z →
  ∃ (L' : Fld) (_ : NumberField L') (_ : NumberField (M ⊔ L' : Fld)) (σ' : I → G) (Yn : Rep 2 (Ol p))
    (πn : Cusp (M ⊔ L' : Fld) (Fin 2)),
    FieldTower₃ L L' ∧ Fd L' ∧ Fd (M ⊔ L') ∧ LinearlyDisjointFromGalois L L' Z ∧ IsCosetRepresentativeSystem L' (M ⊔ L') σ' ∧ (∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L' P ∧ loc L' P ≤ Gal (M ⊔ L')) ∧
    Blk ι (M ⊔ L') B₀ Un 1 an bn Yn πn ∧
    (∀ i i', i ≠ i' → Sep (M ⊔ L') (cjR (σ' i) Yn) (cjR (σ' i') Yn)) ∧
    ∀ i i' t, Sep (M ⊔ L') (cjR (σ' i) Yn) (cjR (σ' i') (Y t)) ∧ Sep (M ⊔ L') (cjR (σ' i') (Y t)) (cjR (σ' i) Yn)
def ConjugateSeparationPersists : Prop := ∀ (p : ℕ) [Fact p.Prime] (L M L' : Fld) (s s' m m' : G) (A A' : Rep 2 (Ol p)),
  GalOver L M → s ∈ Gal L → s' ∈ Gal L → m ∈ Gal M → m' ∈ Gal M → IsRep (Gal M) A → IsRep (Gal M) A' →
  FiniteDimensional ℚ L' → Sep M (cjR s A) (cjR s' A') → Sep (M ⊔ L') (cjR (s * m) A) (cjR (s' * m') A')

theorem disj_mono {k N Y Y' : Fld} (h : Y ≤ Y') (hD : LinearlyDisjointFromGalois k N Y') : LinearlyDisjointFromGalois k N Y := by
  intro g hg
  obtain ⟨x, hx, hm⟩ := hD g hg
  refine ⟨x, hx, ?_⟩
  unfold CharactersWithLocalConditions.Gal at hm ⊢
  rw [IntermediateField.mem_fixingSubgroup_iff] at hm ⊢
  exact fun y hy => hm y (h hy)

theorem yStep_of (h1 : BlkUp) (h2 : ExistsAdditionalRankTwoBlock) (h3 : ConjugateSeparationPersists) : RankTwoBlockExtension := by
  intro p s _ ι L M Yv _ _ I _ σ B₀ U w a b Y πY Un an bn hL hMu hM hLM hkM hTw hσ hp hspl hB hS hDv hUn hUd hab hsum hW hYv hMY
  obtain ⟨Z, hZ, hYZ, hup⟩ := h1 p s ι L M Yv B₀ U w a b Y πY hL hM hLM hYv hMY hB
  obtain ⟨L', iL', iML', σ', Yn, πn, hT, hF', hFM, hD, hR, hσσ, htow, hBn, hSn, hSo⟩ :=
    h2 p s ι L M Z I σ B₀ U w a b Y πY Un an bn hL hMu hM hLM hkM hTw hσ hp hspl hB hS hDv hUn hUd hab hsum hW hZ
      (hMY.trans hYZ)
  obtain ⟨πY', hB'⟩ := hup L' iML' hT hF' hFM hD
  refine ⟨L', iL', iML', σ', Yn, πn, πY', hT, hF', hFM, disj_mono hYZ hD, hR, hσσ, htow, hB', hBn, ?_⟩
  intro i i' t t' hne
  cases t with
  | none =>
    cases t' with
    | none => exact hSn i i' (fun h => hne (by subst h; rfl))
    | some t' => exact (hSo i i' t').1
  | some t =>
    cases t' with
    | none => exact (hSo i' i t).2
    | some t' =>
      have key := h3 p L M L' (σ i) (σ i') ((σ i)⁻¹ * σ' i) ((σ i')⁻¹ * σ' i') (Y t) (Y t') hLM (hσ.1 i) (hσ.1 i')
        (hσσ i) (hσσ i') (hB t).aut.att.1 (hB t').aut.att.1 inferInstance
        (hS i i' t t' (fun h => hne (by cases h; rfl)))
      simp only [mul_inv_cancel_left] at key
      exact key

end DeRhamReciprocity.F.BlockFamilyStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

def Phi {p s : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M : Fld) (Un : Set (Ideal Zb)) (Y : Fin s → Rep 2 (Ol p))
    (F : Fld) (r : Rep 2 (Ol p)) : Prop :=
  Irr (Gal F) (gen r) ∧ HasBigAdjointImage F r ∧ (IsPolarisedOnTraces F 1 r → IsSymmetricallyPolarised F 1 r) ∧ (∀ P ∈ Un, InertiaImageInfinite F P r) ∧
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsPureOfWeightAt ι F P r 1) ∧
  (∀ x ∈ Gal L, ∀ x' ∈ Gal L, x⁻¹ * x' ∉ Gal M → Sep F (cjR x r) (cjR x' r)) ∧
  ∀ x ∈ Gal L, ∀ x' ∈ Gal L, ∀ t, Sep F (cjR x r) (cjR x' (Y t)) ∧ Sep F (cjR x' (Y t)) (cjR x r)

def ModularTateModuleTower : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Z : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ),
  Fd L → Fd M → GalOver L M → GalOver (kp L) M → IsCosetRepresentativeSystem L M σ → p ∉ B₀ →
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M) →
  (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) →
  IsSplitPlaceSetAwayFromEll p M Un → (∀ P ∈ Un, ¬ Off B₀ P) → (∀ t, Disjoint Un (U t)) →
  an ≠ bn → (∀ j, an j + bn j = 1) → AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {an j, bn j}) → IsAvoidField L Z → M ≤ Z →
  ∃ (L₁ : Fld) (_ : NumberField (M ⊔ L₁ : Fld)) (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp (M ⊔ L₁ : Fld) (Fin 2)),
    FieldTower₃ L L₁ ∧ Fd L₁ ∧ Fd (M ⊔ L₁) ∧ LinearlyDisjointFromGalois L L₁ Z ∧ GalOver (kp L₁) (M ⊔ L₁) ∧ FieldTower₃ L₁ (M ⊔ L₁) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → loc L P ≤ Gal L₁ ∧ Spl L₁ P) ∧
    IsSplitPlaceSetAwayFromEll p (M ⊔ L₁) Un ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights (M ⊔ L₁) (AutomorphyLifting.E.hf 2) (fun j => {an j, bn j}) ∧
    Aut (M ⊔ L₁) ι (AutomorphyLifting.E.hf 2) μ E πE ∧ StrIrr (M ⊔ L₁) E ∧ (∀ P ∈ Un, HasIwahoriFixedVector πE P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → P ∉ Un → Sph πE P) ∧
    HasBoundedValuationWitnesses (M ⊔ L₁) E (Phi ι L M Un Y)

def CosetRepresentativesAscend : Prop := ∀ (L M L₀ Z : Fld) (I : Type) (σ : I → G), IsCosetRepresentativeSystem L M σ → L ≤ L₀ → M ≤ Z → LinearlyDisjointFromGalois L L₀ Z →
  ∃ σ' : I → G, IsCosetRepresentativeSystem L₀ (M ⊔ L₀) σ' ∧ ∀ i, (σ i)⁻¹ * σ' i ∈ Gal M

end DeRhamReciprocity.F.BlockFamilyStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

structure ModularTateModuleData {p s : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M K : Fld) [NumberField K] (B₀ : Finset ℕ)
    (Un : Set (Ideal Zb)) (Y : Fin s → Rep 2 (Ol p)) (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp K (Fin 2)) : Prop where
  fd : Fd K
  galoisOver : GalOver L M
  mle : M ≤ K
  aut : Aut K ι (AutomorphyLifting.E.hf 2) μ E πE
  stronglyIrreducible : StrIrr K E
  big : HasBigAdjointImage K E
  pol : IsSymmetricallyPolarised K 1 E
  nz : ∀ P ∈ Un, InertiaImageInfinite K P E
  iwahoriAtPrimes : ∀ P ∈ Un, HasIwahoriFixedVector πE P
  sph : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → P ∉ Un → Sph πE P
  priv : ∃ P₀ : Ideal Zb, P₀.IsMaximal ∧ (p : Zb) ∉ P₀ ∧ Off B₀ P₀ ∧ InertiaImageInfinite K P₀ E ∧
    (∀ x ∈ Gal L, x ∉ Gal M → Unram K P₀ (cjR x E)) ∧ ∀ x ∈ Gal L, ∀ t, Unram K P₀ (cjR x (Y t))
  old : ∀ t, IsRep (Gal M) (Y t) ∧ HasBigAdjointImage M (Y t)

def CurveAndTower : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Z : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ),
  Fd L → Fd M → GalOver L M → GalOver (kp L) M → IsCosetRepresentativeSystem L M σ → p ∉ B₀ →
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M) →
  (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) →
  IsSplitPlaceSetAwayFromEll p M Un → (∀ P ∈ Un, ¬ Off B₀ P) → (∀ t, Disjoint Un (U t)) →
  an ≠ bn → (∀ j, an j + bn j = 1) → AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {an j, bn j}) → IsAvoidField L Z → M ≤ Z →
  ∃ (L₁ : Fld) (_ : NumberField (M ⊔ L₁ : Fld)) (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp (M ⊔ L₁ : Fld) (Fin 2)),
    FieldTower₃ L L₁ ∧ Fd L₁ ∧ LinearlyDisjointFromGalois L L₁ Z ∧ GalOver (kp L₁) (M ⊔ L₁) ∧ FieldTower₃ L₁ (M ⊔ L₁) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → loc L P ≤ Gal L₁ ∧ Spl L₁ P) ∧
    IsSplitPlaceSetAwayFromEll p (M ⊔ L₁) Un ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights (M ⊔ L₁) (AutomorphyLifting.E.hf 2) (fun j => {an j, bn j}) ∧
    ModularTateModuleData ι L M (M ⊔ L₁) B₀ Un Y μ E πE

def IrreducibleBigWitness : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M K : Fld) [NumberField K] (B₀ : Finset ℕ)
  (Un : Set (Ideal Zb)) (Y : Fin s → Rep 2 (Ol p)) (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp K (Fin 2)),
  ModularTateModuleData ι L M K B₀ Un Y μ E πE → HasBoundedValuationWitnesses K E fun F r => Irr (Gal F) (gen r) ∧ HasBigAdjointImage F r
def WPl : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M K : Fld) [NumberField K] (B₀ : Finset ℕ)
  (Un : Set (Ideal Zb)) (Y : Fin s → Rep 2 (Ol p)) (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp K (Fin 2)),
  ModularTateModuleData ι L M K B₀ Un Y μ E πE → HasBoundedValuationWitnesses K E fun F r => IsPolarisedOnTraces F 1 r → IsSymmetricallyPolarised F 1 r
def WNz : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M K : Fld) [NumberField K] (B₀ : Finset ℕ)
  (Un : Set (Ideal Zb)) (Y : Fin s → Rep 2 (Ol p)) (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp K (Fin 2)),
  ModularTateModuleData ι L M K B₀ Un Y μ E πE → HasBoundedValuationWitnesses K E fun F r => ∀ P ∈ Un, InertiaImageInfinite F P r
def WPu : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M K : Fld) [NumberField K] (B₀ : Finset ℕ)
  (Un : Set (Ideal Zb)) (Y : Fin s → Rep 2 (Ol p)) (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp K (Fin 2)),
  ModularTateModuleData ι L M K B₀ Un Y μ E πE → HasBoundedValuationWitnesses K E fun F r => ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsPureOfWeightAt ι F P r 1
def SeparationFromConjugates : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M K : Fld) [NumberField K] (B₀ : Finset ℕ)
  (Un : Set (Ideal Zb)) (Y : Fin s → Rep 2 (Ol p)) (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp K (Fin 2)),
  ModularTateModuleData ι L M K B₀ Un Y μ E πE → HasBoundedValuationWitnesses K E fun F r =>
    (∀ x ∈ Gal L, ∀ x' ∈ Gal L, x⁻¹ * x' ∉ Gal M → Sep F (cjR x r) (cjR x' r)) ∧
    ∀ x ∈ Gal L, ∀ x' ∈ Gal L, ∀ t, Sep F (cjR x r) (cjR x' (Y t)) ∧ Sep F (cjR x' (Y t)) (cjR x r)

namespace WitnessMonotonicity

theorem universalWitness_mono {p n : ℕ} [Fact p.Prime] {K : Fld} {r : Rep n (Ol p)} {Φ Φ' : Fld → Rep n (Ol p) → Prop}
    (h : HasBoundedValuationWitnesses K r Φ) (hm : ∀ F x, Φ F x → Φ' F x) : HasBoundedValuationWitnesses K r Φ' := by
  obtain ⟨k, Y, hY, hw⟩ := h
  refine ⟨k, Y, hY, fun F hF hFd hD => ?_⟩
  obtain ⟨Q, hQ, hQ'⟩ := hw F hF hFd hD
  exact ⟨Q, hQ, fun r' h1 h2 h3 => hm F r' (hQ' r' h1 h2 h3)⟩

end WitnessMonotonicity

open WitnessMonotonicity in
theorem modularTateModuleTower_of (hK : AvoidFieldsAndWitnesses) (hT : CurveAndTower) (h1 : IrreducibleBigWitness) (h2 : WPl) (h3 : WNz) (h4 : WPu) (h5 : SeparationFromConjugates) : ModularTateModuleTower := by
  have k7 := hK.2.2.2.2.2.2.1
  intro p s _ ι L M Z _ _ I _ σ B₀ U w a b Y πY Un an bn hL hM hLM hkM hσ hp hspl hB hS hDv hUn hUd hab hsum hW hZ hMZ
  obtain ⟨L₁, iK, μ, E, πE, hT1, hF1, hD1, hGO, hTw, hloc, hDv1, hWO, hC⟩ :=
    hT p s ι L M Z I σ B₀ U w a b Y πY Un an bn hL hM hLM hkM hσ hp hspl hB hS hDv hUn hUd hab hsum hW hZ hMZ
  have u := k7 p 2 _ E _ _ hC.fd (h1 p s ι L M _ B₀ Un Y μ E πE hC)
    (k7 p 2 _ E _ _ hC.fd (h2 p s ι L M _ B₀ Un Y μ E πE hC)
      (k7 p 2 _ E _ _ hC.fd (h3 p s ι L M _ B₀ Un Y μ E πE hC)
        (k7 p 2 _ E _ _ hC.fd (h4 p s ι L M _ B₀ Un Y μ E πE hC) (h5 p s ι L M _ B₀ Un Y μ E πE hC))))
  exact ⟨L₁, iK, μ, E, πE, hT1, hF1, hC.fd, hD1, hGO, hTw, hloc, hDv1, hWO, hC.aut, hC.stronglyIrreducible, hC.iwahoriAtPrimes, hC.sph,
    universalWitness_mono u fun F x ⟨⟨c1, c2⟩, c3, c4, c5, c6, c7⟩ => ⟨c1, c2, c3, c4, c5, c6, c7⟩⟩

end DeRhamReciprocity.F.BlockFamilyStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

def IsAuxiliaryPlace {p s : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M K : Fld) (B₀ : Finset ℕ) (Y : Fin s → Rep 2 (Ol p))
    (E : Rep 2 (Ol p)) (P₀ : Ideal Zb) : Prop :=
  P₀.IsMaximal ∧ (p : Zb) ∉ P₀ ∧ Off B₀ P₀ ∧ InertiaImageInfinite K P₀ E ∧
    (∀ x ∈ Gal L, x ∉ Gal M → Unram K P₀ (cjR x E)) ∧ ∀ x ∈ Gal L, ∀ t, Unram K P₀ (cjR x (Y t))

def CurveTowerWithRepresentatives : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Z : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ),
  Fd L → ContainsTwoPRootsOfUnity p L → Fd M → GalOver L M → GalOver (kp L) M → FieldTower₃ L M → IsCosetRepresentativeSystem L M σ → p ∉ B₀ →
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M) →
  (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) →
  IsSplitPlaceSetAwayFromEll p M Un → (∀ P ∈ Un, ¬ Off B₀ P) → (∀ t, Disjoint Un (U t)) →
  an ≠ bn → (∀ j, an j + bn j = 1) → AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {an j, bn j}) → IsAvoidField L Z → M ≤ Z →
  ∃ (L₁ : Fld) (_ : NumberField (M ⊔ L₁ : Fld)) (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp (M ⊔ L₁ : Fld) (Fin 2)),
    FieldTower₃ L L₁ ∧ Fd L₁ ∧ LinearlyDisjointFromGalois L L₁ Z ∧ GalOver (kp L₁) (M ⊔ L₁) ∧ FieldTower₃ L₁ (M ⊔ L₁) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → loc L P ≤ Gal L₁ ∧ Spl L₁ P) ∧
    IsSplitPlaceSetAwayFromEll p (M ⊔ L₁) Un ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights (M ⊔ L₁) (AutomorphyLifting.E.hf 2) (fun j => {an j, bn j}) ∧
    ModularTateModuleData ι L M (M ⊔ L₁) B₀ Un Y μ E πE
def CurveTowerAvoidingPrimes : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Z : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ) (B₁ : Finset ℕ),
  Fd L → ContainsTwoPRootsOfUnity p L → Fd M → GalOver L M → GalOver (kp L) M → FieldTower₃ L M → IsCosetRepresentativeSystem L M σ → p ∉ B₀ →
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M) →
  (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) →
  IsSplitPlaceSetAwayFromEll p M Un → (∀ P ∈ Un, ¬ Off B₀ P) → (∀ t, Disjoint Un (U t)) →
  an ≠ bn → (∀ j, an j + bn j = 1) → AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {an j, bn j}) → IsAvoidField L Z → M ≤ Z →
  ∃ (L₁ : Fld) (_ : NumberField (M ⊔ L₁ : Fld)) (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp (M ⊔ L₁ : Fld) (Fin 2)),
    FieldTower₃ L L₁ ∧ Fd L₁ ∧ LinearlyDisjointFromGalois L L₁ Z ∧ GalOver (kp L₁) (M ⊔ L₁) ∧ FieldTower₃ L₁ (M ⊔ L₁) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → loc L P ≤ Gal L₁ ∧ Spl L₁ P) ∧
    IsSplitPlaceSetAwayFromEll p (M ⊔ L₁) Un ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights (M ⊔ L₁) (AutomorphyLifting.E.hf 2) (fun j => {an j, bn j}) ∧
    ModularTateModuleData ι L M (M ⊔ L₁) B₀ Un Y μ E πE ∧
    ∃ P₀ : Ideal Zb, IsAuxiliaryPlace ι L M (M ⊔ L₁) B₀ Y E P₀ ∧ Off B₁ P₀
def CurveTowerUnipotentInertia : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Z : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ),
  Fd L → ContainsTwoPRootsOfUnity p L → Fd M → GalOver L M → GalOver (kp L) M → FieldTower₃ L M → IsCosetRepresentativeSystem L M σ → p ∉ B₀ →
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M) →
  (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) →
  IsSplitPlaceSetAwayFromEll p M Un → (∀ P ∈ Un, ¬ Off B₀ P) → (∀ t, Disjoint Un (U t)) →
  an ≠ bn → (∀ j, an j + bn j = 1) → AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {an j, bn j}) → IsAvoidField L Z → M ≤ Z →
  ∃ (L₁ : Fld) (_ : NumberField (M ⊔ L₁ : Fld)) (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp (M ⊔ L₁ : Fld) (Fin 2)),
    FieldTower₃ L L₁ ∧ Fd L₁ ∧ LinearlyDisjointFromGalois L L₁ Z ∧ GalOver (kp L₁) (M ⊔ L₁) ∧ FieldTower₃ L₁ (M ⊔ L₁) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → loc L P ≤ Gal L₁ ∧ Spl L₁ P) ∧
    IsSplitPlaceSetAwayFromEll p (M ⊔ L₁) Un ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights (M ⊔ L₁) (AutomorphyLifting.E.hf 2) (fun j => {an j, bn j}) ∧
    ModularTateModuleData ι L M (M ⊔ L₁) B₀ Un Y μ E πE ∧
    ∃ P₀ : Ideal Zb, IsAuxiliaryPlace ι L M (M ⊔ L₁) B₀ Y E P₀ ∧
      ∀ g ∈ Ine P₀ ⊓ Gal (M ⊔ L₁ : Fld), ((gen E g).val - 1) ^ 2 = 0
def CurveTowerUnipotentAvoidingPrimes : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Z : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ) (B₁ : Finset ℕ),
  Fd L → ContainsTwoPRootsOfUnity p L → Fd M → GalOver L M → GalOver (kp L) M → FieldTower₃ L M → IsCosetRepresentativeSystem L M σ → p ∉ B₀ →
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M) →
  (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) →
  IsSplitPlaceSetAwayFromEll p M Un → (∀ P ∈ Un, ¬ Off B₀ P) → (∀ t, Disjoint Un (U t)) →
  an ≠ bn → (∀ j, an j + bn j = 1) → AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {an j, bn j}) → IsAvoidField L Z → M ≤ Z →
  ∃ (L₁ : Fld) (_ : NumberField (M ⊔ L₁ : Fld)) (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp (M ⊔ L₁ : Fld) (Fin 2)),
    FieldTower₃ L L₁ ∧ Fd L₁ ∧ LinearlyDisjointFromGalois L L₁ Z ∧ GalOver (kp L₁) (M ⊔ L₁) ∧ FieldTower₃ L₁ (M ⊔ L₁) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → loc L P ≤ Gal L₁ ∧ Spl L₁ P) ∧
    IsSplitPlaceSetAwayFromEll p (M ⊔ L₁) Un ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights (M ⊔ L₁) (AutomorphyLifting.E.hf 2) (fun j => {an j, bn j}) ∧
    ModularTateModuleData ι L M (M ⊔ L₁) B₀ Un Y μ E πE ∧
    ∃ P₀ : Ideal Zb, IsAuxiliaryPlace ι L M (M ⊔ L₁) B₀ Y E P₀ ∧ Off B₁ P₀ ∧
      ∀ g ∈ Ine P₀ ⊓ Gal (M ⊔ L₁ : Fld), ((gen E g).val - 1) ^ 2 = 0

namespace CurveTowerImplications

theorem curveTowerAvoidingPrimes_of (h : CurveTowerUnipotentAvoidingPrimes) : CurveTowerAvoidingPrimes := by
  intro p s _ ι L M Z _ _ I _ σ B₀ U w a b Y πY Un an bn B₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  obtain ⟨L₁, iK, μ, E, πE, c1, c2, c3, c4, c5, c6, c7, c8, c9, P₀, d1, d2, -⟩ :=
    h p s ι L M Z I σ B₀ U w a b Y πY Un an bn B₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  exact ⟨L₁, iK, μ, E, πE, c1, c2, c3, c4, c5, c6, c7, c8, c9, P₀, d1, d2⟩

theorem curveTowerUnipotentInertia_of (h : CurveTowerUnipotentAvoidingPrimes) : CurveTowerUnipotentInertia := by
  intro p s _ ι L M Z _ _ I _ σ B₀ U w a b Y πY Un an bn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  obtain ⟨L₁, iK, μ, E, πE, c1, c2, c3, c4, c5, c6, c7, c8, c9, P₀, d1, -, d3⟩ :=
    h p s ι L M Z I σ B₀ U w a b Y πY Un an bn ∅ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  exact ⟨L₁, iK, μ, E, πE, c1, c2, c3, c4, c5, c6, c7, c8, c9, P₀, d1, d3⟩

theorem curveTowerWithRepresentatives_of_curveTowerAvoidingPrimes (h : CurveTowerAvoidingPrimes) : CurveTowerWithRepresentatives := by
  intro p s _ ι L M Z _ _ I _ σ B₀ U w a b Y πY Un an bn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  obtain ⟨L₁, iK, μ, E, πE, c1, c2, c3, c4, c5, c6, c7, c8, c9, -⟩ :=
    h p s ι L M Z I σ B₀ U w a b Y πY Un an bn ∅ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  exact ⟨L₁, iK, μ, E, πE, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩

theorem exists_isAuxiliaryPlace_of_modularTateModuleData {p s : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {L M K : Fld} [NumberField K] {B₀ : Finset ℕ}
    {Un : Set (Ideal Zb)} {Y : Fin s → Rep 2 (Ol p)} {μ : HodgeTateWeightFamily p} {E : Rep 2 (Ol p)} {πE : Cusp K (Fin 2)}
    (h : ModularTateModuleData ι L M K B₀ Un Y μ E πE) : ∃ P₀, IsAuxiliaryPlace ι L M K B₀ Y E P₀ := h.priv

end CurveTowerImplications

end DeRhamReciprocity.F.BlockFamilyStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.ResidualRamificationStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyStatements

def IsResiduallyRamifiedOn {p : ℕ} [Fact p.Prime] (K : Fld) (Un : Set (Ideal Zb)) (E : Rep 2 (Ol p)) : Prop :=
  ∀ P ∈ Un, ∃ t ∈ Ine P ⊓ Gal K, ∃ h ∈ Gal K, (red E (t * h)).val.trace ≠ (red E h).val.trace

def WNzR : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M K : Fld) [NumberField K] (B₀ : Finset ℕ)
  (Un : Set (Ideal Zb)) (Y : Fin s → Rep 2 (Ol p)) (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp K (Fin 2)),
  ModularTateModuleData ι L M K B₀ Un Y μ E πE → IsResiduallyRamifiedOn K Un E → HasBoundedValuationWitnesses K E fun F r =>
    (∀ P ∈ Un, Ine P ⊓ Gal K ≤ Gal F) → (∀ P ∈ Un, ∀ g ∈ Ine P ⊓ Gal F, ((gen r g).val - 1) ^ 2 = 0) →
      ∀ P ∈ Un, InertiaImageInfinite F P r

def IwahoriInertiaUnipotent : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (π : Cusp K (Fin 2))
  (r : Rep 2 (Ol p)) (P : Ideal Zb), Fd K → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf 2) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) →
  P.IsMaximal → Spl K P → (p : Zb) ∉ P → HasIwahoriFixedVector π P → ∀ g ∈ Ine P ⊓ Gal K, ((gen r g).val - 1) ^ 2 = 0

def PurityFromAutomorphy : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ : HodgeTateWeightFamily p) (Un : Set (Ideal Zb))
  (r : Rep 2 (Ol p)) (π : Cusp K (Fin 2)), Fd K → Aut K ι 1 μ r π → Irr (Gal K) (gen r) → IsSymmetricallyPolarised K 1 r →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ Un → Sph π P) → (∀ P ∈ Un, InertiaImageInfinite K P r) →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsPureOfWeightAt ι K P r 1

end DeRhamReciprocity.F.ResidualRamificationStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.UnipotentSeparation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

def AdjointQuotientTrace : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (S : Subgroup G) (A ρ : Rep 2 (Ol p)),
  IsHom S A → IsHom S ρ → AdQuo K S A ρ → ∀ g ∈ S, tau A g = tau ρ g

def UnipotentSeparates : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G) (E A : Rep 2 (Ol p)) (u : G), u ∈ S →
  IsHom S E → IsHom S A → AdIrr S (gen E) → (gen E u).val ≠ 1 → ((gen E u).val - 1) ^ 2 = 0 → A u = 1 →
  ∃ h ∈ S, tau E h ≠ tau A h

def SepCrit : Prop := ∀ (p : ℕ) [Fact p.Prime] (F N : Fld) (A A' : Rep 2 (Ol p)), F ≤ N → FiniteDimensional ℚ N →
  IsRep (Gal F) A → IsRep (Gal F) A' → AdIrr (Gal N) (gen A) → Scal (Gal N) A → (∃ h ∈ Gal N, tau A h ≠ tau A' h) →
  Sep F A A'

end DeRhamReciprocity.F.UnipotentSeparation

namespace DeRhamReciprocity.F.UnipotentSeparation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

def NCl : Prop := ∀ N : Fld, FiniteDimensional ℚ N → ∃ N' : Fld, N ≤ N' ∧ FiniteDimensional ℚ N' ∧
  ∀ x : G, ∀ g ∈ Gal N', x⁻¹ * g * x ∈ Gal N'

def NormalClosureCMField : Prop := ∀ K : Fld, Fd K → ∃ K' : Fld, K ≤ K' ∧ Fd K' ∧ ∀ x : G, ∀ g ∈ Gal K', x⁻¹ * g * x ∈ Gal K'

def GaloisSubgroupFiniteLeftCosets : Prop := ∀ K : Fld, FiniteDimensional ℚ K → ∃ T : Finset G, ∀ x : G, ∃ t ∈ T, t⁻¹ * x ∈ Gal K

def ConjRep : Prop := ∀ (p n : ℕ) [Fact p.Prime] (H H' : Subgroup G) (r : Rep n (Ol p)) (x : G), IsRep H r →
  (∀ g ∈ H', x⁻¹ * g * x ∈ H) → IsRep H' (cjR x r)

def AdditionalBlockSeparation {p s : ℕ} [Fact p.Prime] (L M : Fld) (Y : Fin s → Rep 2 (Ol p)) (I : Type) (σF : Fld → I → G)
    (F : Fld) (r : Rep 2 (Ol p)) : Prop :=
  (∀ i, ∀ g ∈ Gal F, (σF F i)⁻¹ * g * σF F i ∈ Gal F) →
    (∀ i i', (σF F i)⁻¹ * σF F i' ∉ Gal M → Sep F (cjR (σF F i) r) (cjR (σF F i') r)) ∧
    ∀ i, ∀ x' ∈ Gal L, ∀ t, Sep F (cjR (σF F i) r) (cjR x' (Y t)) ∧ Sep F (cjR x' (Y t)) (cjR (σF F i) r)

def IsUnipotentAuxiliaryPlace {p s : ℕ} [Fact p.Prime] (L M K : Fld) (Y : Fin s → Rep 2 (Ol p)) (E : Rep 2 (Ol p)) : Prop :=
  ∃ P₀ : Ideal Zb, P₀.IsMaximal ∧ (p : Zb) ∉ P₀ ∧ InertiaImageInfinite K P₀ E ∧ (∀ x ∈ Gal L, x ∉ Gal M → Unram K P₀ (cjR x E)) ∧
    (∀ x ∈ Gal L, ∀ t, Unram K P₀ (cjR x (Y t))) ∧ ∀ g ∈ Ine P₀ ⊓ Gal K, ((gen E g).val - 1) ^ 2 = 0

def RankTwoBlockProperties : Prop := ∀ (p s : ℕ) [Fact p.Prime] (L M K : Fld) (Y : Fin s → Rep 2 (Ol p)) (E : Rep 2 (Ol p)) (I : Type)
  [Fintype I] (σF : Fld → I → G), (∀ F i, σF F i ∈ Gal L) → Fd K → L ≤ M → M ≤ K → IsRep (Gal K) E → HasBigAdjointImage K E →
  (∀ t, IsRep (Gal M) (Y t) ∧ HasBigAdjointImage M (Y t)) → IsUnipotentAuxiliaryPlace L M K Y E → HasBoundedValuationWitnesses K E (AdditionalBlockSeparation L M Y I σF)

end DeRhamReciprocity.F.UnipotentSeparation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.CurveTowerCMGalois
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyStatements DeRhamReciprocity.F.ResidualRamificationStatements DeRhamReciprocity.F.UnipotentSeparation

def CurveTowerResiduallyRamified : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Z : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ) (B₁ : Finset ℕ),
  Fd L → ContainsTwoPRootsOfUnity p L → Fd M → GalOver L M → GalOver (kp L) M → FieldTower₃ L M → IsCosetRepresentativeSystem L M σ → p ∉ B₀ →
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M) →
  (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) →
  IsSplitPlaceSetAwayFromEll p M Un → (∀ P ∈ Un, ¬ Off B₀ P) → (∀ t, Disjoint Un (U t)) →
  an ≠ bn → (∀ j, an j + bn j = 1) → AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {an j, bn j}) → IsAvoidField L Z → M ≤ Z →
  ∃ (L₁ : Fld) (_ : NumberField (M ⊔ L₁ : Fld)) (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp (M ⊔ L₁ : Fld) (Fin 2)),
    FieldTower₃ L L₁ ∧ Fd L₁ ∧ LinearlyDisjointFromGalois L L₁ Z ∧ GalOver (kp L₁) (M ⊔ L₁) ∧ FieldTower₃ L₁ (M ⊔ L₁) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → loc L P ≤ Gal L₁ ∧ Spl L₁ P) ∧
    IsSplitPlaceSetAwayFromEll p (M ⊔ L₁) Un ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights (M ⊔ L₁) (AutomorphyLifting.E.hf 2) (fun j => {an j, bn j}) ∧
    IsResiduallyRamifiedOn (M ⊔ L₁) Un E ∧ ModularTateModuleData ι L M (M ⊔ L₁) B₀ Un Y μ E πE ∧
    ∃ P₀ : Ideal Zb, IsAuxiliaryPlace ι L M (M ⊔ L₁) B₀ Y E P₀ ∧ Off B₁ P₀ ∧
      ∀ g ∈ Ine P₀ ⊓ Gal (M ⊔ L₁ : Fld), ((gen E g).val - 1) ^ 2 = 0

def GalCM : Prop := ∀ K K' : Fld, Fd K → Fd K' → K ≤ K' → Gal (kp K') ⊓ Gal K ≤ Gal K'

def AutomorphicRegularAlgebraic : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p) (r : Rep 2 (Ol p))
  (π : Cusp K (Fin 2)), Aut K ι 1 μ r π → π.IsRegularAlgebraic

def IwahoriUnipotentBigImage : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (π : Cusp K (Fin 2))
  (r : Rep 2 (Ol p)) (P : Ideal Zb), Fd K → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf 2) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) → HasBigAdjointImage K r →
  P.IsMaximal → Spl K P → (p : Zb) ∉ P → HasIwahoriFixedVector π P → ∀ g ∈ Ine P ⊓ Gal K, ((gen r g).val - 1) ^ 2 = 0

def UniformWitnessesUnipotentCurves {p s : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M : Fld) (B₀ B₁ : Finset ℕ) (Un : Set (Ideal Zb))
    (Y : Fin s → Rep 2 (Ol p)) (Φ' : Fld → Rep 2 (Ol p) → Prop) : Prop :=
  ∀ (K : Fld) [NumberField K] (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp K (Fin 2)), ModularTateModuleData ι L M K B₀ Un Y μ E πE →
    IsResiduallyRamifiedOn K Un E → (∃ P₀ : Ideal Zb, IsAuxiliaryPlace ι L M K B₀ Y E P₀ ∧ Off B₁ P₀ ∧
      ∀ g ∈ Ine P₀ ⊓ Gal K, ((gen E g).val - 1) ^ 2 = 0) → HasBoundedValuationWitnesses K E Φ'

def ExistsAdditionalBlockWithWitness : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Z : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ) (B₁ : Finset ℕ)
  (Φ' : Fld → Rep 2 (Ol p) → Prop),
  Fd L → ContainsTwoPRootsOfUnity p L → Fd M → GalOver L M → GalOver (kp L) M → FieldTower₃ L M → IsCosetRepresentativeSystem L M σ → p ∉ B₀ →
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M) →
  (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) →
  IsSplitPlaceSetAwayFromEll p M Un → (∀ P ∈ Un, ¬ Off B₀ P) → (∀ t, Disjoint Un (U t)) →
  an ≠ bn → (∀ j, an j + bn j = 1) → AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {an j, bn j}) → IsAvoidField L Z → M ≤ Z → UniformWitnessesUnipotentCurves ι L M B₀ B₁ Un Y Φ' →
  ∃ (L' : Fld) (_ : NumberField L') (_ : NumberField (M ⊔ L' : Fld)) (σ' : I → G) (Yn : Rep 2 (Ol p))
    (πn : Cusp (M ⊔ L' : Fld) (Fin 2)),
    FieldTower₃ L L' ∧ Fd L' ∧ Fd (M ⊔ L') ∧ LinearlyDisjointFromGalois L L' Z ∧ IsCosetRepresentativeSystem L' (M ⊔ L') σ' ∧ (∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L' P ∧ loc L' P ≤ Gal (M ⊔ L')) ∧
    Blk ι (M ⊔ L') B₀ Un 1 an bn Yn πn ∧ Φ' (M ⊔ L') Yn ∧
    (∀ i i', i ≠ i' → Sep (M ⊔ L') (cjR (σ' i) Yn) (cjR (σ' i') Yn)) ∧
    ∀ i i' t, Sep (M ⊔ L') (cjR (σ' i) Yn) (cjR (σ' i') (Y t)) ∧ Sep (M ⊔ L') (cjR (σ' i') (Y t)) (cjR (σ' i) Yn)

def YStepW : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Yv : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ) (B₁ : Finset ℕ)
  (Φ' : Fld → Rep 2 (Ol p) → Prop),
  Fd L → ContainsTwoPRootsOfUnity p L → Fd M → GalOver L M → GalOver (kp L) M → FieldTower₃ L M → IsCosetRepresentativeSystem L M σ → p ∉ B₀ →
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M) →
  (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) →
  IsSplitPlaceSetAwayFromEll p M Un → (∀ P ∈ Un, ¬ Off B₀ P) → (∀ t, Disjoint Un (U t)) →
  an ≠ bn → (∀ j, an j + bn j = 1) → AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {an j, bn j}) → IsAvoidField L Yv → M ≤ Yv → UniformWitnessesUnipotentCurves ι L M B₀ B₁ Un Y Φ' →
  ∃ (L' : Fld) (_ : NumberField L') (_ : NumberField (M ⊔ L' : Fld)) (σ' : I → G) (Yn : Rep 2 (Ol p))
    (πn : Cusp (M ⊔ L' : Fld) (Fin 2)) (πY' : Fin s → Cusp (M ⊔ L' : Fld) (Fin 2)),
    FieldTower₃ L L' ∧ Fd L' ∧ Fd (M ⊔ L') ∧ LinearlyDisjointFromGalois L L' Yv ∧ IsCosetRepresentativeSystem L' (M ⊔ L') σ' ∧ (∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L' P ∧ loc L' P ≤ Gal (M ⊔ L')) ∧
    (∀ t, Blk ι (M ⊔ L') B₀ (U t) (w t) (a t) (b t) (Y t) (πY' t)) ∧ Blk ι (M ⊔ L') B₀ Un 1 an bn Yn πn ∧ Φ' (M ⊔ L') Yn ∧
    ∀ i i' (t t' : Option (Fin s)), (i, t) ≠ (i', t') →
      Sep (M ⊔ L') (cjR (σ' i) (t.elim Yn Y)) (cjR (σ' i') (t'.elim Yn Y))

end DeRhamReciprocity.F.CurveTowerCMGalois
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BlockInductionStep
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyStatements DeRhamReciprocity.F.ResidualRamificationStatements DeRhamReciprocity.F.UnipotentSeparation

def WNe : Prop := FrattiniAvoidFieldKeepsJointImage → ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (E : Rep n (Ol p)) (T : Finset G), 0 < n → Fd K →
  IsRep (Gal K) E → Irr (Gal K) (gen E) → (∀ t ∈ T, t ∈ Gal K ∧ E t ≠ 1) →
  HasBoundedValuationWitnesses K E fun F r => ∀ t ∈ T, t ∈ Gal F → r t ≠ 1
def FinitelyManyPlaceOrbits : Prop := ∀ (K : Fld) (B₀ : Finset ℕ), FiniteDimensional ℚ K → ∃ S : Finset (Ideal Zb),
  (∀ P ∈ S, P.IsMaximal ∧ ¬ Off B₀ P) ∧ ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → ∃ P' ∈ S, ∃ g ∈ Gal K, P = g • P'
def NZc : Prop := ∀ (p : ℕ) [Fact p.Prime] (K₁ F : Fld) (ρ : Rep 2 (Ol p)) (P : Ideal Zb) (t h : G), K₁ ≤ F →
  FiniteDimensional ℚ F → IsRep (Gal K₁) ρ → t ∈ Ine P → t ∈ Gal K₁ → ρ t ≠ 1 → ((gen ρ t).val - 1) ^ 2 = 0 →
  h ∈ Gal K₁ → InertiaImageInfinite F (h • P) ρ
def UniformWitnessesForCurves {p s : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M : Fld) (B₀ B₁ : Finset ℕ) (Un : Set (Ideal Zb))
    (Y : Fin s → Rep 2 (Ol p)) (Φ' : Fld → Rep 2 (Ol p) → Prop) : Prop :=
  ∀ (K : Fld) [NumberField K] (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp K (Fin 2)), ModularTateModuleData ι L M K B₀ Un Y μ E πE →
    (∃ P₀ : Ideal Zb, IsAuxiliaryPlace ι L M K B₀ Y E P₀ ∧ Off B₁ P₀ ∧
      ∀ g ∈ Ine P₀ ⊓ Gal K, ((gen E g).val - 1) ^ 2 = 0) → HasBoundedValuationWitnesses K E Φ'
def ExistsAdditionalBlockUniformWitness : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Z : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ) (B₁ : Finset ℕ)
  (Φ' : Fld → Rep 2 (Ol p) → Prop),
  Fd L → ContainsTwoPRootsOfUnity p L → Fd M → GalOver L M → GalOver (kp L) M → FieldTower₃ L M → IsCosetRepresentativeSystem L M σ → p ∉ B₀ →
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M) →
  (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) →
  IsSplitPlaceSetAwayFromEll p M Un → (∀ P ∈ Un, ¬ Off B₀ P) → (∀ t, Disjoint Un (U t)) →
  an ≠ bn → (∀ j, an j + bn j = 1) → AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {an j, bn j}) → IsAvoidField L Z → M ≤ Z → UniformWitnessesForCurves ι L M B₀ B₁ Un Y Φ' →
  ∃ (L' : Fld) (_ : NumberField L') (_ : NumberField (M ⊔ L' : Fld)) (σ' : I → G) (Yn : Rep 2 (Ol p))
    (πn : Cusp (M ⊔ L' : Fld) (Fin 2)),
    FieldTower₃ L L' ∧ Fd L' ∧ Fd (M ⊔ L') ∧ LinearlyDisjointFromGalois L L' Z ∧ IsCosetRepresentativeSystem L' (M ⊔ L') σ' ∧ (∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L' P ∧ loc L' P ≤ Gal (M ⊔ L')) ∧
    Blk ι (M ⊔ L') B₀ Un 1 an bn Yn πn ∧ Φ' (M ⊔ L') Yn ∧
    (∀ i i', i ≠ i' → Sep (M ⊔ L') (cjR (σ' i) Yn) (cjR (σ' i') Yn)) ∧
    ∀ i i' t, Sep (M ⊔ L') (cjR (σ' i) Yn) (cjR (σ' i') (Y t)) ∧ Sep (M ⊔ L') (cjR (σ' i') (Y t)) (cjR (σ' i) Yn)

def YStepZ : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Yv : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ) (B₁ : Finset ℕ)
  (Φ' : Fld → Rep 2 (Ol p) → Prop),
  Fd L → ContainsTwoPRootsOfUnity p L → Fd M → GalOver L M → GalOver (kp L) M → FieldTower₃ L M → IsCosetRepresentativeSystem L M σ → p ∉ B₀ →
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M) →
  (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) →
  IsSplitPlaceSetAwayFromEll p M Un → (∀ P ∈ Un, ¬ Off B₀ P) → (∀ t, Disjoint Un (U t)) →
  an ≠ bn → (∀ j, an j + bn j = 1) → AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {an j, bn j}) → IsAvoidField L Yv → M ≤ Yv → UniformWitnessesForCurves ι L M B₀ B₁ Un Y Φ' →
  ∃ (L' : Fld) (_ : NumberField L') (_ : NumberField (M ⊔ L' : Fld)) (σ' : I → G) (Yn : Rep 2 (Ol p))
    (πn : Cusp (M ⊔ L' : Fld) (Fin 2)) (πY' : Fin s → Cusp (M ⊔ L' : Fld) (Fin 2)),
    FieldTower₃ L L' ∧ Fd L' ∧ Fd (M ⊔ L') ∧ LinearlyDisjointFromGalois L L' Yv ∧ IsCosetRepresentativeSystem L' (M ⊔ L') σ' ∧ (∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L' P ∧ loc L' P ≤ Gal (M ⊔ L')) ∧
    (∀ t, Blk ι (M ⊔ L') B₀ (U t) (w t) (a t) (b t) (Y t) (πY' t)) ∧ Blk ι (M ⊔ L') B₀ Un 1 an bn Yn πn ∧ Φ' (M ⊔ L') Yn ∧
    ∀ i i' (t t' : Option (Fin s)), (i, t) ≠ (i', t') →
      Sep (M ⊔ L') (cjR (σ' i) (t.elim Yn Y)) (cjR (σ' i') (t'.elim Yn Y))

end DeRhamReciprocity.F.BlockInductionStep
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyStatements.GaloisCompositumLemmas
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

theorem galMono {A B : Fld} {g : G} (h : A ≤ B) (hg : g ∈ CharactersWithLocalConditions.Gal B) : g ∈ CharactersWithLocalConditions.Gal A := by
  unfold CharactersWithLocalConditions.Gal at hg ⊢
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun y hy => hg y (h hy)

theorem galSup {A B : Fld} {g : G} : g ∈ CharactersWithLocalConditions.Gal (A ⊔ B) ↔ g ∈ CharactersWithLocalConditions.Gal A ∧ g ∈ CharactersWithLocalConditions.Gal B := by
  unfold CharactersWithLocalConditions.Gal
  rw [IntermediateField.fixingSubgroup_sup]
  exact Subgroup.mem_inf

theorem twrLe {K K' : Fld} (h : FieldTower₃ K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
    obtain ⟨d, hd⟩ := hs
    exact ih.trans hd.2.2.2.1

theorem hfTwo : AutomorphyLifting.E.hf 2 = 1 := rfl

theorem regTwo {p : ℕ} [Fact p.Prime] {an bn : (Qb →+* Ql p) → ℤ} (hsum : ∀ j, an j + bn j = 1) :
    DworkFamily.IsRegularHodgeTate 2 (fun j => ({an j, bn j} : Multiset ℤ) : HodgeTateWeightFamily p) := by
  intro j
  have h := hsum j
  refine ⟨?_, by simp⟩
  simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton, Multiset.nodup_singleton, and_true]
  omega

theorem finLe {A B : Fld} (h : A ≤ B) [FiniteDimensional ℚ B] : FiniteDimensional ℚ A :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).toRingHom.injective

end DeRhamReciprocity.F.BlockFamilyStatements.GaloisCompositumLemmas

namespace DeRhamReciprocity.F.BlockFamilyStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F GaloisCompositumLemmas

theorem rpsUp_holds : CosetRepresentativesAscend := by
  intro L M L₀ Z I σ hσ hL hMZ hD
  choose τ hτ hτZ using fun i => hD (σ i) (hσ.1 i)
  have hc : ∀ i, (τ i)⁻¹ * σ i ∈ CharactersWithLocalConditions.Gal M := fun i => galMono hMZ (hτZ i)
  refine ⟨τ, ⟨hτ, fun g hg => ?_⟩, fun i => ?_⟩
  · have key : ∀ j, (τ j)⁻¹ * g ∈ CharactersWithLocalConditions.Gal (M ⊔ L₀) ↔ (σ j)⁻¹ * g ∈ CharactersWithLocalConditions.Gal M := by
      intro j
      have e1 : (σ j)⁻¹ * g = ((τ j)⁻¹ * σ j)⁻¹ * ((τ j)⁻¹ * g) := by group
      have e2 : (τ j)⁻¹ * g = ((τ j)⁻¹ * σ j) * ((σ j)⁻¹ * g) := by group
      rw [galSup]
      constructor
      · rintro ⟨h1, -⟩
        rw [e1]
        exact (CharactersWithLocalConditions.Gal M).mul_mem ((CharactersWithLocalConditions.Gal M).inv_mem (hc j)) h1
      · intro h1
        refine ⟨?_, (CharactersWithLocalConditions.Gal L₀).mul_mem ((CharactersWithLocalConditions.Gal L₀).inv_mem (hτ j)) hg⟩
        rw [e2]
        exact (CharactersWithLocalConditions.Gal M).mul_mem (hc j) h1
    obtain ⟨i, hi, huniq⟩ := hσ.2 g (galMono hL hg)
    exact ⟨i, (key i).2 hi, fun j hj => huniq j ((key j).1 hj)⟩
  · have h := (CharactersWithLocalConditions.Gal M).inv_mem (hc i)
    rwa [mul_inv_rev, inv_inv] at h

end DeRhamReciprocity.F.BlockFamilyStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.CurveTowerCMGalois.ConjugatorFamiliesInTowers
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyStatements.GaloisCompositumLemmas

theorem totallyRealSubfield_mono {K K' : Fld} (h : K ≤ K') : kp K ≤ kp K' := by
  unfold kp
  exact inf_le_inf_right _ h

theorem splUp (hG : GalCM) {K K' : Fld} {P : Ideal Zb} (hK : Fd K) (hK' : Fd K') (hle : K ≤ K') (hS : Spl K P) :
    Spl K' P := by
  intro g hg
  have hg' : g ∈ AutomorphyLiftingStatement.loc (kp K) P :=
    Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, galMono (totallyRealSubfield_mono hle) (Subgroup.mem_inf.1 hg).2⟩
  exact hG K K' hK hK' hle (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).2, hS hg'⟩)

theorem locUp {L M L' : Fld} {P : Ideal Zb} (h : AutomorphyLiftingStatement.loc L P ≤ CharactersWithLocalConditions.Gal M) (hle : L ≤ L') :
    AutomorphyLiftingStatement.loc L' P ≤ CharactersWithLocalConditions.Gal (M ⊔ L') := by
  intro g hg
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
  exact galSup.2 ⟨h (Subgroup.mem_inf.2 ⟨h1, galMono hle h2⟩), h2⟩

theorem muUp {p : ℕ} {L L' : Fld} (h : ContainsTwoPRootsOfUnity p L) (hle : L ≤ L') : ContainsTwoPRootsOfUnity p L' := fun z hz => hle (h z hz)

theorem normSup {L M L' : Fld} (hLM : GalOver L M) (hle : L ≤ L') {x g : G} (hx : x ∈ CharactersWithLocalConditions.Gal L')
    (hg : g ∈ CharactersWithLocalConditions.Gal (M ⊔ L')) : x⁻¹ * g * x ∈ CharactersWithLocalConditions.Gal (M ⊔ L') := by
  obtain ⟨h1, h2⟩ := galSup.1 hg
  have hxL : x⁻¹ ∈ CharactersWithLocalConditions.Gal L := galMono hle ((CharactersWithLocalConditions.Gal L').inv_mem hx)
  have e := hLM.2 _ hxL g h1
  rw [inv_inv] at e
  refine galSup.2 ⟨e, ?_⟩
  exact (CharactersWithLocalConditions.Gal L').mul_mem ((CharactersWithLocalConditions.Gal L').mul_mem ((CharactersWithLocalConditions.Gal L').inv_mem hx) h2) hx

theorem representatives_sup_of_mem_gal {L M L₀ : Fld} {I : Type} {σ τ : I → G} (hσ : IsCosetRepresentativeSystem L M σ) (hL : L ≤ L₀) (hτ : ∀ i, τ i ∈ CharactersWithLocalConditions.Gal L₀)
    (hc' : ∀ i, (σ i)⁻¹ * τ i ∈ CharactersWithLocalConditions.Gal M) : IsCosetRepresentativeSystem L₀ (M ⊔ L₀) τ := by
  have hc : ∀ i, (τ i)⁻¹ * σ i ∈ CharactersWithLocalConditions.Gal M := fun i => by
    have h := (CharactersWithLocalConditions.Gal M).inv_mem (hc' i)
    rwa [mul_inv_rev, inv_inv] at h
  refine ⟨hτ, fun g hg => ?_⟩
  have key : ∀ j, (τ j)⁻¹ * g ∈ CharactersWithLocalConditions.Gal (M ⊔ L₀) ↔ (σ j)⁻¹ * g ∈ CharactersWithLocalConditions.Gal M := by
    intro j
    have e1 : (σ j)⁻¹ * g = ((τ j)⁻¹ * σ j)⁻¹ * ((τ j)⁻¹ * g) := by group
    have e2 : (τ j)⁻¹ * g = ((τ j)⁻¹ * σ j) * ((σ j)⁻¹ * g) := by group
    rw [galSup]
    constructor
    · rintro ⟨h1, -⟩
      rw [e1]
      exact (CharactersWithLocalConditions.Gal M).mul_mem ((CharactersWithLocalConditions.Gal M).inv_mem (hc j)) h1
    · intro h1
      refine ⟨?_, (CharactersWithLocalConditions.Gal L₀).mul_mem ((CharactersWithLocalConditions.Gal L₀).inv_mem (hτ j)) hg⟩
      rw [e2]
      exact (CharactersWithLocalConditions.Gal M).mul_mem (hc j) h1
  obtain ⟨i, hi, huniq⟩ := hσ.2 g (galMono hL hg)
  exact ⟨i, (key i).2 hi, fun j hj => huniq j ((key j).1 hj)⟩

def IsCandidateTowerCompositum (L M : Fld) {I : Type} (σ : I → G) (Q : Fld → Prop) (F : Fld) : Prop :=
  ∃ L' : Fld, ∃ σ' : I → G, Q L' ∧ F = M ⊔ L' ∧ L ≤ L' ∧ (∀ i, σ' i ∈ CharactersWithLocalConditions.Gal L') ∧ ∀ i, (σ i)⁻¹ * σ' i ∈ CharactersWithLocalConditions.Gal M

def chosenConjugators (L M : Fld) {I : Type} (σ : I → G) (Q : Fld → Prop) (F : Fld) : I → G :=
  if h : IsCandidateTowerCompositum L M σ Q F then h.choose_spec.choose else σ

theorem chosenConjugators_spec {L M : Fld} {I : Type} {σ : I → G} {Q : Fld → Prop} {F : Fld} (h : IsCandidateTowerCompositum L M σ Q F) :
    ∃ L' : Fld, Q L' ∧ F = M ⊔ L' ∧ L ≤ L' ∧ (∀ i, chosenConjugators L M σ Q F i ∈ CharactersWithLocalConditions.Gal L') ∧
      ∀ i, (σ i)⁻¹ * chosenConjugators L M σ Q F i ∈ CharactersWithLocalConditions.Gal M := by
  unfold chosenConjugators
  rw [dif_pos h]
  exact ⟨h.choose, h.choose_spec.choose_spec⟩

theorem chosenConjugators_mem_gal {L M : Fld} {I : Type} {σ : I → G} {Q : Fld → Prop} (hσ : ∀ i, σ i ∈ CharactersWithLocalConditions.Gal L) (F : Fld) (i : I) :
    chosenConjugators L M σ Q F i ∈ CharactersWithLocalConditions.Gal L := by
  by_cases h : IsCandidateTowerCompositum L M σ Q F
  · obtain ⟨L', -, -, hle, hm, -⟩ := chosenConjugators_spec h
    exact galMono hle (hm i)
  · unfold chosenConjugators
    rw [dif_neg h]
    exact hσ i

end DeRhamReciprocity.F.CurveTowerCMGalois.ConjugatorFamiliesInTowers
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.CurveTowerCMGalois.FiniteWitness
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyStatements.GaloisCompositumLemmas DeRhamReciprocity.F.CurveTowerCMGalois.ConjugatorFamiliesInTowers DeRhamReciprocity.F.ResidualRamificationStatements

def OutputTowerProperties (p : ℕ) (L M Z : Fld) (B₀ : Finset ℕ) (L' : Fld) : Prop :=
  FieldTower₃ L L' ∧ Fd L' ∧ Fd (M ⊔ L') ∧ FiniteDimensional ℚ (M ⊔ L' : Fld) ∧ LinearlyDisjointFromGalois L L' Z ∧
    ∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L' P ∧ loc L' P ≤ CharactersWithLocalConditions.Gal (M ⊔ L')

theorem conjugates_separated_over_tower {p s : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {L M Z L'' : Fld} {I : Type} {σ : I → G} {B₀ : Finset ℕ}
    {Y : Fin s → Rep 2 (Ol p)} {Un : Set (Ideal Zb)} {an bn : (Qb →+* Ql p) → ℤ} {Φ' : Fld → Rep 2 (Ol p) → Prop}
    (F : Fld) [iF : NumberField F] (σ'' : I → G) (Yn : Rep 2 (Ol p)) (πn : Cusp F (Fin 2))
    (hFe : F = M ⊔ L'') (hQ : OutputTowerProperties p L M Z B₀ L'') (hLL : L ≤ L'') (hm : ∀ i, σ'' i ∈ CharactersWithLocalConditions.Gal L'')
    (hc : ∀ i, (σ i)⁻¹ * σ'' i ∈ CharactersWithLocalConditions.Gal M) (hσ : IsCosetRepresentativeSystem L M σ) (hLM : GalOver L M)
    (hA : Aut F ι (AutomorphyLifting.E.hf 2) (fun j => {an j, bn j}) Yn πn) (hSph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ Un → Sph πn P)
    (hIrr : Irr (CharactersWithLocalConditions.Gal F) (gen Yn)) (hBig : HasBigAdjointImage F Yn) (hPl : IsPolarisedOnTraces F 1 Yn → IsSymmetricallyPolarised F 1 Yn) (hNZ : ∀ P ∈ Un, InertiaImageInfinite F P Yn)
    (hPS : (∀ i, ∀ g ∈ CharactersWithLocalConditions.Gal F, (σ'' i)⁻¹ * g * σ'' i ∈ CharactersWithLocalConditions.Gal F) →
      (∀ i i', (σ'' i)⁻¹ * σ'' i' ∉ CharactersWithLocalConditions.Gal M → Sep F (cjR (σ'' i) Yn) (cjR (σ'' i') Yn)) ∧
      ∀ i, ∀ x' ∈ CharactersWithLocalConditions.Gal L, ∀ t, Sep F (cjR (σ'' i) Yn) (cjR x' (Y t)) ∧ Sep F (cjR x' (Y t)) (cjR (σ'' i) Yn))
    (hΦ' : Φ' F Yn) (hAP : AutPol) (hPu : PurityFromAutomorphy) :
    ∃ (L' : Fld) (_ : NumberField L') (_ : NumberField (M ⊔ L' : Fld)) (σ' : I → G) (Yn : Rep 2 (Ol p))
      (πn : Cusp (M ⊔ L' : Fld) (Fin 2)),
      FieldTower₃ L L' ∧ Fd L' ∧ Fd (M ⊔ L') ∧ LinearlyDisjointFromGalois L L' Z ∧ IsCosetRepresentativeSystem L' (M ⊔ L') σ' ∧ (∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L' P ∧ loc L' P ≤ Gal (M ⊔ L')) ∧
      Blk ι (M ⊔ L') B₀ Un 1 an bn Yn πn ∧ Φ' (M ⊔ L') Yn ∧
      (∀ i i', i ≠ i' → Sep (M ⊔ L') (cjR (σ' i) Yn) (cjR (σ' i') Yn)) ∧
      ∀ i i' t, Sep (M ⊔ L') (cjR (σ' i) Yn) (cjR (σ' i') (Y t)) ∧ Sep (M ⊔ L') (cjR (σ' i') (Y t)) (cjR (σ' i) Yn) := by
  subst hFe
  obtain ⟨hT, hF', hFM, hfin, hD, htow⟩ := hQ
  have : FiniteDimensional ℚ L'' := finLe (le_sup_right : L'' ≤ M ⊔ L'')
  have i0 : NumberField L'' := NumberField.mk
  have hR : IsCosetRepresentativeSystem L'' (M ⊔ L'') σ'' := representatives_sup_of_mem_gal hσ hLL hm hc
  have hPT := (hAP p 2 ι (M ⊔ L'') 1 _ Yn πn (by norm_num) hFM (hfTwo ▸ hA)).1
  have hpur := hPu p ι (M ⊔ L'') _ Un Yn πn hFM (hfTwo ▸ hA) hIrr (hPl hPT) hSph hNZ
  obtain ⟨hSn, hSo⟩ := hPS (fun i g hg => normSup hLM hLL (hm i) hg)
  have hGL : ∀ i, σ'' i ∈ CharactersWithLocalConditions.Gal L := fun i => galMono hLL (hm i)
  refine ⟨L'', i0, iF, σ'', Yn, πn, hT, hF', hFM, hD, hR, hc, htow,
    ⟨hfTwo ▸ hA, hBig, hPl hPT, hNZ, hSph, hpur⟩, hΦ', fun i i' hne => ?_, fun i i' t => hSo i _ (hGL i') t⟩
  refine hSn i i' fun hmem => hne ?_
  have h1 : (σ'' i)⁻¹ * σ'' i' ∈ CharactersWithLocalConditions.Gal (M ⊔ L'') :=
    galSup.2 ⟨hmem, (CharactersWithLocalConditions.Gal L'').mul_mem ((CharactersWithLocalConditions.Gal L'').inv_mem (hR.1 i)) (hR.1 i')⟩
  obtain ⟨k, -, hk⟩ := hR.2 (σ'' i') (hR.1 i')
  have hk1 := hk i h1
  have hk2 := hk i' (by beta_reduce; rw [inv_mul_cancel]; exact (CharactersWithLocalConditions.Gal (M ⊔ L'')).one_mem)
  exact hk1.trans hk2.symm

end DeRhamReciprocity.F.CurveTowerCMGalois.FiniteWitness
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

def AuxiliaryPlaceExists : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M : Fld) [NumberField M] (B₀ B₁ : Finset ℕ)
  (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ) (Y : Fin s → Rep 2 (Ol p))
  (πY : Fin s → Cusp M (Fin 2)), Fd L → Fd M → GalOver L M → (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) →
  ∃ P₀ : Ideal Zb, P₀.IsMaximal ∧ (p : Zb) ∉ P₀ ∧ Off B₀ P₀ ∧ Off B₁ P₀ ∧ Dec P₀ ≤ Gal M ∧
    ∀ x ∈ Gal L, ∀ t, Unram M P₀ (cjR x (Y t))

def HasPrescribedReduction (p : ℕ) (M : Fld) (B₀ : Finset ℕ) (Un : Set (Ideal Zb)) (P₀ : Ideal Zb) (W : WeierstrassCurve Qb) : Prop :=
  EllipticTateModule.IsEllipticCurveOver (kp M) W ∧
  (∀ P : Ideal Zb, P.IsMaximal → ((∃ Q ∈ Un, P.under (𝓞 (kp M)) = Q.under (𝓞 (kp M))) ∨
    P.under (𝓞 (kp M)) = P₀.under (𝓞 (kp M))) → ¬ TotallyRealModularity.IsJIntegralAt W P) ∧
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ ¬ Far P₀ P) → (∀ Q ∈ Un, P.under (𝓞 (kp M)) ≠ Q.under (𝓞 (kp M))) →
    P.under (𝓞 (kp M)) ≠ P₀.under (𝓞 (kp M)) → ∃ a, EllipticTateModule.GoodAt (kp M) W P a) ∧
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ a, EllipticTateModule.GoodAt (kp M) W P a ∧ ¬ (p : ℤ) ∣ a

def PrescribedCurveExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (B₀ : Finset ℕ) (Un : Set (Ideal Zb))
  (P₀ : Ideal Zb), Fd M → IsSplitPlaceSetAwayFromEll p M Un → (∀ P ∈ Un, ¬ Off B₀ P) → p ∉ B₀ → P₀.IsMaximal → (p : Zb) ∉ P₀ → Off B₀ P₀ →
  ∃ W : WeierstrassCurve Qb, HasPrescribedReduction p M B₀ Un P₀ W

def TowerForCurve : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Z : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ) (P₀ : Ideal Zb) (W : WeierstrassCurve Qb),
  Fd L → ContainsTwoPRootsOfUnity p L → Fd M → GalOver L M → GalOver (kp L) M → FieldTower₃ L M → IsCosetRepresentativeSystem L M σ → p ∉ B₀ →
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M) →
  (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) →
  IsSplitPlaceSetAwayFromEll p M Un → (∀ P ∈ Un, ¬ Off B₀ P) → (∀ t, Disjoint Un (U t)) →
  an ≠ bn → (∀ j, an j + bn j = 1) → AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {an j, bn j}) → IsAvoidField L Z → M ≤ Z →
  P₀.IsMaximal → (p : Zb) ∉ P₀ → Off B₀ P₀ → Dec P₀ ≤ Gal M → (∀ x ∈ Gal L, ∀ t, Unram M P₀ (cjR x (Y t))) →
  HasPrescribedReduction p M B₀ Un P₀ W →
  ∃ (L₁ : Fld) (_ : NumberField (M ⊔ L₁ : Fld)) (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp (M ⊔ L₁ : Fld) (Fin 2)),
    FieldTower₃ L L₁ ∧ Fd L₁ ∧ LinearlyDisjointFromGalois L L₁ Z ∧ GalOver (kp L₁) (M ⊔ L₁) ∧ FieldTower₃ L₁ (M ⊔ L₁) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → loc L P ≤ Gal L₁ ∧ Spl L₁ P) ∧
    IsSplitPlaceSetAwayFromEll p (M ⊔ L₁) Un ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights (M ⊔ L₁) (AutomorphyLifting.E.hf 2) (fun j => {an j, bn j}) ∧
    ModularTateModuleData ι L M (M ⊔ L₁) B₀ Un Y μ E πE ∧ IsAuxiliaryPlace ι L M (M ⊔ L₁) B₀ Y E P₀ ∧
      ∀ g ∈ Ine P₀ ⊓ Gal (M ⊔ L₁ : Fld), ((gen E g).val - 1) ^ 2 = 0

theorem curveTowerUnipotentAvoidingPrimes_of (h₁ : AuxiliaryPlaceExists) (h₂ : PrescribedCurveExists) (h₃ : TowerForCurve) : CurveTowerUnipotentAvoidingPrimes := by
  intro p s _ ι L M Z _ _ I _ σ B₀ U w a b Y πY Un an bn B₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  obtain ⟨P₀, q1, q2, q3, q4, q5, q6⟩ := h₁ p s ι L M B₀ B₁ U w a b Y πY h1 h3 h4 h10
  obtain ⟨W, hW⟩ := h₂ p M B₀ Un P₀ h3 h12 h13 h8 q1 q2 q3
  obtain ⟨L₁, iK, μ, E, πE, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ :=
    h₃ p s ι L M Z I σ B₀ U w a b Y πY Un an bn P₀ W h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 q1 q2 q3 q5 q6 hW
  exact ⟨L₁, iK, μ, E, πE, c1, c2, c3, c4, c5, c6, c7, c8, c9, P₀, c10, q4, c11⟩

end DeRhamReciprocity.F.BlockFamilyStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

def CurveTowerSplit : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Z : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ) (B₁ : Finset ℕ),
  Fd L → ContainsTwoPRootsOfUnity p L → Fd M → GalOver L M → GalOver (kp L) M → FieldTower₃ L M → IsCosetRepresentativeSystem L M σ → p ∉ B₀ →
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M) →
  (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) →
  IsSplitPlaceSetAwayFromEll p M Un → (∀ P ∈ Un, ¬ Off B₀ P) → (∀ t, Disjoint Un (U t)) →
  an ≠ bn → (∀ j, an j + bn j = 1) → AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {an j, bn j}) → IsAvoidField L Z → M ≤ Z →
  ∃ (L₁ : Fld) (_ : NumberField (M ⊔ L₁ : Fld)) (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp (M ⊔ L₁ : Fld) (Fin 2)),
    FieldTower₃ L L₁ ∧ Fd L₁ ∧ LinearlyDisjointFromGalois L L₁ Z ∧ GalOver (kp L₁) (M ⊔ L₁) ∧ FieldTower₃ L₁ (M ⊔ L₁) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → Spl L₁ P) ∧
    IsSplitPlaceSetAwayFromEll p (M ⊔ L₁) Un ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights (M ⊔ L₁) (AutomorphyLifting.E.hf 2) (fun j => {an j, bn j}) ∧
    ModularTateModuleData ι L M (M ⊔ L₁) B₀ Un Y μ E πE ∧
    ∃ P₀ : Ideal Zb, IsAuxiliaryPlace ι L M (M ⊔ L₁) B₀ Y E P₀ ∧ Off B₁ P₀ ∧
      ∀ g ∈ Ine P₀ ⊓ Gal (M ⊔ L₁ : Fld), ((gen E g).val - 1) ^ 2 = 0

def TowerForCurveSplit : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Z : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)) (Un : Set (Ideal Zb)) (an bn : (Qb →+* Ql p) → ℤ) (P₀ : Ideal Zb) (W : WeierstrassCurve Qb),
  Fd L → ContainsTwoPRootsOfUnity p L → Fd M → GalOver L M → GalOver (kp L) M → FieldTower₃ L M → IsCosetRepresentativeSystem L M σ → p ∉ B₀ →
  (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L P ∧ loc L P ≤ Gal M) →
  (∀ t, Blk ι M B₀ (U t) (w t) (a t) (b t) (Y t) (πY t)) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) →
  IsSplitPlaceSetAwayFromEll p M Un → (∀ P ∈ Un, ¬ Off B₀ P) → (∀ t, Disjoint Un (U t)) →
  an ≠ bn → (∀ j, an j + bn j = 1) → AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 (fun j => {an j, bn j}) → IsAvoidField L Z → M ≤ Z →
  P₀.IsMaximal → (p : Zb) ∉ P₀ → Off B₀ P₀ → Dec P₀ ≤ Gal M → (∀ x ∈ Gal L, ∀ t, Unram M P₀ (cjR x (Y t))) →
  HasPrescribedReduction p M B₀ Un P₀ W →
  ∃ (L₁ : Fld) (_ : NumberField (M ⊔ L₁ : Fld)) (μ : HodgeTateWeightFamily p) (E : Rep 2 (Ol p)) (πE : Cusp (M ⊔ L₁ : Fld) (Fin 2)),
    FieldTower₃ L L₁ ∧ Fd L₁ ∧ LinearlyDisjointFromGalois L L₁ Z ∧ GalOver (kp L₁) (M ⊔ L₁) ∧ FieldTower₃ L₁ (M ⊔ L₁) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → Spl L₁ P) ∧
    IsSplitPlaceSetAwayFromEll p (M ⊔ L₁) Un ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights (M ⊔ L₁) (AutomorphyLifting.E.hf 2) (fun j => {an j, bn j}) ∧
    ModularTateModuleData ι L M (M ⊔ L₁) B₀ Un Y μ E πE ∧ IsAuxiliaryPlace ι L M (M ⊔ L₁) B₀ Y E P₀ ∧
      ∀ g ∈ Ine P₀ ⊓ Gal (M ⊔ L₁ : Fld), ((gen E g).val - 1) ^ 2 = 0

theorem curveTowerSplit_of (h₁ : AuxiliaryPlaceExists) (h₂ : PrescribedCurveExists) (h₃ : TowerForCurveSplit) : CurveTowerSplit := by
  intro p s _ ι L M Z _ _ I _ σ B₀ U w a b Y πY Un an bn B₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  obtain ⟨P₀, q1, q2, q3, q4, q5, q6⟩ := h₁ p s ι L M B₀ B₁ U w a b Y πY h1 h3 h4 h10
  obtain ⟨W, hW⟩ := h₂ p M B₀ Un P₀ h3 h12 h13 h8 q1 q2 q3
  obtain ⟨L₁, iK, μ, E, πE, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ :=
    h₃ p s ι L M Z I σ B₀ U w a b Y πY Un an bn P₀ W h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 q1 q2 q3 q5 q6 hW
  exact ⟨L₁, iK, μ, E, πE, c1, c2, c3, c4, c5, c6, c7, c8, c9, P₀, c10, q4, c11⟩

end DeRhamReciprocity.F.BlockFamilyStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.PurityAwayFromP
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.ResidualRamificationStatements

def PurityFromAutomorphyOffP : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ : HodgeTateWeightFamily p)
  (Un : Set (Ideal Zb)) (r : Rep 2 (Ol p)) (π : Cusp K (Fin 2)), Fd K → Aut K ι 1 μ r π → Irr (Gal K) (gen r) →
  IsSymmetricallyPolarised K 1 r → (∀ P : Ideal Zb, P.IsMaximal → P ∉ Un → Sph π P) → (∀ P ∈ Un, InertiaImageInfinite K P r) →
  (∀ P ∈ Un, (p : Zb) ∉ P) → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsPureOfWeightAt ι K P r 1

end DeRhamReciprocity.F.PurityAwayFromP
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BlockInductionStep
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyStatements DeRhamReciprocity.F.BlockFamilyStatements.GaloisCompositumLemmas DeRhamReciprocity.F.CurveTowerCMGalois DeRhamReciprocity.F.CurveTowerCMGalois.ConjugatorFamiliesInTowers DeRhamReciprocity.F.CurveTowerCMGalois.FiniteWitness DeRhamReciprocity.F.UnipotentSeparation

theorem universalWitness_of_disjoint {p n k : ℕ} [Fact p.Prime] {K Kz Y Y' : Fld} {r : Rep n (Ol p)} {Φ : Fld → Rep n (Ol p) → Prop}
    (h : ∀ L : Fld, K ≤ L → Fd L → LinearlyDisjointFromGalois K L Y → HasTracePolynomialWitness k L r (Φ L)) (hle : K ≤ Kz) (hD : LinearlyDisjointFromGalois K Kz Y) (hA : IsAvoidField Kz Y')
    (hY : Y ≤ Y') : HasBoundedValuationWitnesses Kz r Φ := by
  refine ⟨k, Y', hA, fun L hL hF hD' => h L (hle.trans hL) hF fun g hg => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hD g hg
  obtain ⟨b, hb, hb'⟩ := hD' a ha
  refine ⟨b, hb, ?_⟩
  have e : b⁻¹ * g = (b⁻¹ * a) * (a⁻¹ * g) := by group
  rw [e]
  exact (CharactersWithLocalConditions.Gal Y).mul_mem (galMono hY hb') ha'

theorem conjugates_separated_over_tower_uniform {p s : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {L M Z L'' : Fld} {I : Type} {σ : I → G} {B₀ : Finset ℕ}
    {Y : Fin s → Rep 2 (Ol p)} {Un : Set (Ideal Zb)} {an bn : (Qb →+* Ql p) → ℤ} {Φ' : Fld → Rep 2 (Ol p) → Prop}
    (F : Fld) [iF : NumberField F] (σ'' : I → G) (Yn : Rep 2 (Ol p)) (πn : Cusp F (Fin 2))
    (hFe : F = M ⊔ L'') (hQ : OutputTowerProperties p L M Z B₀ L'') (hLL : L ≤ L'') (hm : ∀ i, σ'' i ∈ CharactersWithLocalConditions.Gal L'')
    (hc : ∀ i, (σ i)⁻¹ * σ'' i ∈ CharactersWithLocalConditions.Gal M) (hσ : IsCosetRepresentativeSystem L M σ) (hLM : GalOver L M)
    (hA : Aut F ι (AutomorphyLifting.E.hf 2) (fun j => {an j, bn j}) Yn πn) (hSph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ Un → Sph πn P)
    (hIrr : Irr (CharactersWithLocalConditions.Gal F) (gen Yn)) (hBig : HasBigAdjointImage F Yn) (hPl : IsPolarisedOnTraces F 1 Yn → IsSymmetricallyPolarised F 1 Yn) (hNZ : ∀ P ∈ Un, InertiaImageInfinite F P Yn)
    (hPS : (∀ i, ∀ g ∈ CharactersWithLocalConditions.Gal F, (σ'' i)⁻¹ * g * σ'' i ∈ CharactersWithLocalConditions.Gal F) →
      (∀ i i', (σ'' i)⁻¹ * σ'' i' ∉ CharactersWithLocalConditions.Gal M → Sep F (cjR (σ'' i) Yn) (cjR (σ'' i') Yn)) ∧
      ∀ i, ∀ x' ∈ CharactersWithLocalConditions.Gal L, ∀ t, Sep F (cjR (σ'' i) Yn) (cjR x' (Y t)) ∧ Sep F (cjR x' (Y t)) (cjR (σ'' i) Yn))
    (hΦ' : Φ' F Yn) (hAP : AutPol) (hPu : PurityAwayFromP.PurityFromAutomorphyOffP) (hUp : ∀ P ∈ Un, (p : Zb) ∉ P) :
    ∃ (L' : Fld) (_ : NumberField L') (_ : NumberField (M ⊔ L' : Fld)) (σ' : I → G) (Yn : Rep 2 (Ol p))
      (πn : Cusp (M ⊔ L' : Fld) (Fin 2)),
      FieldTower₃ L L' ∧ Fd L' ∧ Fd (M ⊔ L') ∧ LinearlyDisjointFromGalois L L' Z ∧ IsCosetRepresentativeSystem L' (M ⊔ L') σ' ∧ (∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L' P ∧ loc L' P ≤ Gal (M ⊔ L')) ∧
      Blk ι (M ⊔ L') B₀ Un 1 an bn Yn πn ∧ Φ' (M ⊔ L') Yn ∧
      (∀ i i', i ≠ i' → Sep (M ⊔ L') (cjR (σ' i) Yn) (cjR (σ' i') Yn)) ∧
      ∀ i i' t, Sep (M ⊔ L') (cjR (σ' i) Yn) (cjR (σ' i') (Y t)) ∧ Sep (M ⊔ L') (cjR (σ' i') (Y t)) (cjR (σ' i) Yn) := by
  subst hFe
  obtain ⟨hT, hF', hFM, hfin, hD, htow⟩ := hQ
  have : FiniteDimensional ℚ L'' := finLe (le_sup_right : L'' ≤ M ⊔ L'')
  have i0 : NumberField L'' := NumberField.mk
  have hR : IsCosetRepresentativeSystem L'' (M ⊔ L'') σ'' := representatives_sup_of_mem_gal hσ hLL hm hc
  have hPT := (hAP p 2 ι (M ⊔ L'') 1 _ Yn πn (by norm_num) hFM (hfTwo ▸ hA)).1
  have hpur := hPu p ι (M ⊔ L'') _ Un Yn πn hFM (hfTwo ▸ hA) hIrr (hPl hPT) hSph hNZ hUp
  obtain ⟨hSn, hSo⟩ := hPS (fun i g hg => normSup hLM hLL (hm i) hg)
  have hGL : ∀ i, σ'' i ∈ CharactersWithLocalConditions.Gal L := fun i => galMono hLL (hm i)
  refine ⟨L'', i0, iF, σ'', Yn, πn, hT, hF', hFM, hD, hR, hc, htow,
    ⟨hfTwo ▸ hA, hBig, hPl hPT, hNZ, hSph, hpur⟩, hΦ', fun i i' hne => ?_, fun i i' t => hSo i _ (hGL i') t⟩
  refine hSn i i' fun hmem => hne ?_
  have h1 : (σ'' i)⁻¹ * σ'' i' ∈ CharactersWithLocalConditions.Gal (M ⊔ L'') :=
    galSup.2 ⟨hmem, (CharactersWithLocalConditions.Gal L'').mul_mem ((CharactersWithLocalConditions.Gal L'').inv_mem (hR.1 i)) (hR.1 i')⟩
  obtain ⟨k, -, hk⟩ := hR.2 (σ'' i') (hR.1 i')
  have hk1 := hk i h1
  have hk2 := hk i' (by beta_reduce; rw [inv_mul_cancel]; exact (CharactersWithLocalConditions.Gal (M ⊔ L'')).one_mem)
  exact hk1.trans hk2.symm

theorem existsAdditionalBlockUniformWitness_of (hK : AvoidFieldsAndWitnesses) (hFr : FrattiniAvoidFieldKeepsJointImage) (hW : W2I) (hAP : AutPol) (hC : CurveTowerSplit) (hNe : WNe) (hOr : FinitelyManyPlaceOrbits) (hZc : NZc)
    (h1 : IrreducibleBigWitness) (h2 : WPl) (hSp : RankTwoBlockProperties) (hIw : IwahoriUnipotentBigImage)
    (hRA : AutomorphicRegularAlgebraic) (hG : GalCM) (hPu : PurityAwayFromP.PurityFromAutomorphyOffP) : ExistsAdditionalBlockUniformWitness := by
  obtain ⟨k1, k2, k3, -, k5, k6, k7, k8, -, -⟩ := hK
  intro p s _ ι L M Z _ _ I _ σ B₀ U w a b Y πY Un an bn B₁ Φ' hL hMu hM hLM hkM hTw hσ hp hspl hB hS hDv hUn hUd hab
    hsum hW' hZ hMZ hΦ
  obtain ⟨L₁, iK, μ, E, πE, hT1, hF1, hD1, hGO1, hTw1, hloc1, hDv1, hWO1, hCD, P₀, hPrv, hOff1, hUni⟩ :=
    hC p s ι L M Z I σ B₀ U w a b Y πY Un an bn B₁ hL hMu hM hLM hkM hTw hσ hp hspl hB hS hDv hUn hUd hab hsum hW' hZ hMZ
  have hσFL : ∀ F i, chosenConjugators L M σ (FiniteWitness.OutputTowerProperties p L M Z B₀) F i ∈ CharactersWithLocalConditions.Gal L := chosenConjugators_mem_gal hσ.1
  have hPv : IsUnipotentAuxiliaryPlace L M (M ⊔ L₁) Y E :=
    ⟨P₀, hPrv.1, hPrv.2.1, hPrv.2.2.2.1, hPrv.2.2.2.2.1, hPrv.2.2.2.2.2, hUni⟩
  have u := k7 p 2 _ E _ _ hCD.fd (h1 p s ι L M _ B₀ Un Y μ E πE hCD)
    (k7 p 2 _ E _ _ hCD.fd (h2 p s ι L M _ B₀ Un Y μ E πE hCD)
        (k7 p 2 _ E _ _ hCD.fd
          (hSp p s L M _ Y E I (chosenConjugators L M σ (FiniteWitness.OutputTowerProperties p L M Z B₀)) hσFL hCD.fd hLM.1 hCD.mle hCD.aut.att.1 hCD.big
            hCD.old hPv)
          (hΦ _ μ E πE hCD ⟨P₀, hPrv, hOff1, hUni⟩)))
  obtain ⟨k₀, Y₂, hAv2, hWit₀⟩ := u
  obtain ⟨Y₃, hAv3, hY3⟩ := k1 L₁ (Y₂ ⊔ Z) hF1 (@IntermediateField.finiteDimensional_sup _ _ _ _ _ Y₂ Z hAv2.fin hZ.fin)
  have hMu1 : ContainsTwoPRootsOfUnity p L₁ := muUp hMu (twrLe hT1)
  obtain ⟨Lz, hTz, hFz, hDz, -, hFKz, hz, hsec⟩ := hW p 2 ι L₁ (M ⊔ L₁) Y₃ πE E μ (fun j => {an j, bn j}) B₀ Un
    (by norm_num) hF1 hCD.fd hGO1 hTw1 hAv3 (hAv2.le.trans (le_sup_left.trans hY3)) hCD.aut hCD.stronglyIrreducible (regTwo hsum) hWO1
    hp hloc1 hDv1 (fun P hP => ⟨hUn P hP, hCD.iwahoriAtPrimes P hP⟩) hCD.sph hMu1
    (fun P hP h => locUp (hspl P hP (Or.inl h)).2 (twrLe hT1))
  have hDKz : LinearlyDisjointFromGalois (M ⊔ L₁) (M ⊔ L₁ ⊔ Lz) Y₂ :=
    k6 L₁ (M ⊔ L₁) Lz Y₂ le_sup_right hAv2.le (k5 L₁ Lz Y₂ Y₃ hDz (le_sup_left.trans hY3))
  obtain ⟨Y₂', hAv2', hY2'⟩ := k1 (M ⊔ L₁ ⊔ Lz) Y₂ hFKz hAv2.fin
  have hfz : FiniteDimensional ℚ (M ⊔ L₁ ⊔ Lz : Fld) := @finLe _ _ hAv2'.le hAv2'.fin
  have uz := universalWitness_of_disjoint (Kz := M ⊔ L₁ ⊔ Lz) hWit₀ le_sup_left hDKz hAv2' hY2'
  obtain ⟨S, hS1, hS2⟩ := hOr (M ⊔ L₁ ⊔ Lz) B₀ hfz
  have hτ : ∀ P : Ideal Zb, ∃ t : G, P ∈ Un → t ∈ Ine P ∧ t ∈ CharactersWithLocalConditions.Gal (M ⊔ L₁ ⊔ Lz) ∧ E t ≠ 1 := fun P => by
    by_cases hP : P ∈ Un
    · obtain ⟨t, ht, hne⟩ := hCD.nz P hP _ hfz
      exact ⟨t, fun _ => ⟨(Subgroup.mem_inf.1 (Subgroup.mem_inf.1 ht).1).1, (Subgroup.mem_inf.1 ht).2, hne⟩⟩
    · exact ⟨1, fun h => (hP h).elim⟩
  choose τ hτ using hτ
  have hEz : IsRep (CharactersWithLocalConditions.Gal (M ⊔ L₁ ⊔ Lz)) E := hCD.aut.att.1.mono (fun g hg => galMono le_sup_left hg)
  have un := hNe hFr p 2 (M ⊔ L₁ ⊔ Lz) E ((S.filter (· ∈ Un)).image τ) (by norm_num) hFKz hEz
    (hCD.stronglyIrreducible _ le_sup_left hfz) (fun t ht => by
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 ht
      exact (hτ P (Finset.mem_filter.1 hP).2).2)
  obtain ⟨k, Y₅, hAv5, hWit⟩ := k7 p 2 _ E _ _ hFKz uz un
  obtain ⟨Y₄, hAv4, hY45⟩ := k1 Lz (Y₃ ⊔ Y₅) hFz
    (@IntermediateField.finiteDimensional_sup _ _ _ _ _ Y₃ Y₅ hAv3.fin hAv5.fin)
  have hY4 : Y₃ ≤ Y₄ := le_sup_left.trans hY45
  obtain ⟨L₂, L₃, iF, hT2, hT3, hF2, hF3, hD3, -, hFK3, hin, hsp3, -, J, iJ, ρ, hSmallSpreadSmallDefect, hρ⟩ := hsec k Y₄ hAv4
  have hL23 := twrLe hT3
  have hL13 : L₁ ≤ L₃ := (twrLe hTz).trans ((twrLe hT2).trans hL23)
  have hLL3 : L ≤ L₃ := (twrLe hT1).trans hL13
  have e1 := k3 L L₁ Z hL hT1 hD1
  have e2 := k3 L₁ Lz Y₃ hF1 hTz hDz
  have e3 := k3 Lz L₃ Y₄ hFz (hT2.trans hT3) hD3
  have e13 := k2 L₁ Lz L₃ Y₃ Y₄ e2 e3 hY4
  have hDZ : LinearlyDisjointFromGalois L L₃ Z := (k2 L L₁ L₃ Z Y₃ e1 e13 (le_sup_right.trans hY3)).disj
  have hz3 : Lz ≤ L₃ := (twrLe hT2).trans hL23
  have hFz3 : M ⊔ L₁ ⊔ Lz ⊔ L₃ = M ⊔ L₁ ⊔ L₃ := by rw [sup_assoc (M ⊔ L₁), sup_eq_right.2 hz3]
  have hDW : LinearlyDisjointFromGalois (M ⊔ L₁ ⊔ Lz) (M ⊔ L₁ ⊔ L₃) Y₅ := hFz3 ▸
    k6 Lz (M ⊔ L₁ ⊔ Lz) L₃ Y₅ le_sup_right hAv5.le (k5 Lz L₃ Y₅ Y₄ hD3 (le_sup_right.trans hY45))
  have hFe : M ⊔ L₁ ⊔ L₃ = M ⊔ L₃ := by rw [sup_assoc, sup_eq_right.2 hL13]
  have hRep : ∀ j, IsRep (CharactersWithLocalConditions.Gal (M ⊔ L₁ ⊔ L₃)) (ρ j) := fun j =>
    (hρ j).1.mono (fun g hg => galMono (sup_le_sup_left hL23 _) hg)
  obtain ⟨j, hΦj⟩ := k8 p 2 k (M ⊔ L₁ ⊔ L₃) E _ J ρ (hWit (M ⊔ L₁ ⊔ L₃) (sup_le_sup_left hz3 _) hFK3 hDW) hSmallSpreadSmallDefect
    (fun j => ⟨hRep j, (hρ j).2.1⟩)
  obtain ⟨⟨⟨hIrr, hBig⟩, hPl, hPS, hΦ'⟩, hNe'⟩ := hΦj
  obtain ⟨π', hA', hSph', hIw'⟩ := (hρ j).2.2 hIrr
  have hSplF : ∀ P ∈ Un, Spl (M ⊔ L₁ ⊔ L₃) P := fun P hP => splUp hG hCD.fd hFK3 le_sup_left (hDv1.spl P hP)
  have hUn' : ∀ P ∈ Un, ∀ g ∈ Ine P ⊓ CharactersWithLocalConditions.Gal (M ⊔ L₁ ⊔ L₃), ((gen (ρ j) g).val - 1) ^ 2 = 0 := fun P hP =>
    hIw p ι _ π' (ρ j) P hFK3 hA'.conjSelfDual₂ (hRA p _ ι _ _ π' (hfTwo ▸ hA')) hA'.att (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ hIrr) hBig (hDv1.max P hP)
      (hSplF P hP) (hDv1.ne P hP) (hIw' P hP)
  have hIn : ∀ P ∈ Un, Ine P ⊓ CharactersWithLocalConditions.Gal (M ⊔ L₁) ≤ CharactersWithLocalConditions.Gal (M ⊔ L₁ ⊔ L₃) := by
    intro P hP g hg
    obtain ⟨hgI, hgK⟩ := Subgroup.mem_inf.1 hg
    have hP' := hDv1.max P hP
    have hnO := hUn P hP
    have g1 : g ∈ CharactersWithLocalConditions.Gal L₁ := galMono le_sup_right hgK
    have gz : g ∈ CharactersWithLocalConditions.Gal Lz := (hz P hP' hnO).1 (Subgroup.mem_inf.2 ⟨hgI, g1⟩)
    have g2 : g ∈ CharactersWithLocalConditions.Gal L₂ := (hin P hP' hnO).1 (Subgroup.mem_inf.2 ⟨hgI, gz⟩)
    have g3 : g ∈ CharactersWithLocalConditions.Gal L₃ := hsp3 P hP' hnO (Subgroup.mem_inf.2 ⟨CharactersWithLocalConditions.Ine_le_Dec P hgI, g2⟩)
    exact galSup.2 ⟨hgK, g3⟩
  have hfin0 : FiniteDimensional ℚ (M ⊔ L₁ ⊔ L₃ : Fld) := inferInstance
  have hNZ : ∀ P ∈ Un, InertiaImageInfinite (M ⊔ L₁ ⊔ L₃) P (ρ j) := by
    intro P hP
    obtain ⟨Q, hQS, g, hg, rfl⟩ := hS2 P (hDv1.max P hP) (hUn P hP)
    have hgk : g⁻¹ ∈ CharactersWithLocalConditions.Gal (kp (M ⊔ L₁)) :=
      galMono ((inf_le_left : kp (M ⊔ L₁) ≤ M ⊔ L₁).trans le_sup_left) ((CharactersWithLocalConditions.Gal _).inv_mem hg)
    have hQ : Q ∈ Un := by simpa using hDv1.inv _ hP g⁻¹ hgk
    obtain ⟨t1, t2, -⟩ := hτ Q hQ
    have t3 : τ Q ∈ CharactersWithLocalConditions.Gal (M ⊔ L₁ ⊔ L₃) := hIn Q hQ (Subgroup.mem_inf.2 ⟨t1, galMono le_sup_left t2⟩)
    have t4 := hNe' (τ Q) (Finset.mem_image.2 ⟨Q, Finset.mem_filter.2 ⟨hQS, hQ⟩, rfl⟩) t3
    obtain ⟨h, hh, hd⟩ := (hin Q (hS1 Q hQS).1 (hS1 Q hQS).2).2 g hg
    have hst : (h⁻¹ * g) • Q = Q := (Subgroup.mem_inf.1 hd).1
    have e : g • Q = h • Q := by
      conv_rhs => rw [← hst, ← mul_smul, mul_inv_cancel_left]
    rw [e]
    exact hZc p (M ⊔ L₁ ⊔ L₂) _ (ρ j) Q (τ Q) h (sup_le_sup_left hL23 _) hfin0 (hρ j).1 t1
      (galMono (sup_le_sup_left hL23 _) t3) t4 (hUn' Q hQ _ (Subgroup.mem_inf.2 ⟨t1, t3⟩)) hh
  obtain ⟨σ₀, hR0, hc0⟩ := rpsUp_holds L M L₃ Z I σ hσ hLL3 hMZ hDZ
  have hfin : FiniteDimensional ℚ (M ⊔ L₁ ⊔ L₃ : Fld) := inferInstance
  have hQ3 : FiniteWitness.OutputTowerProperties p L M Z B₀ L₃ :=
    ⟨hT1.trans (hTz.trans (hT2.trans hT3)), hF3, hFe ▸ hFK3, hFe ▸ hfin, hDZ,
      fun P hP h => ⟨splUp hG hL hF3 hLL3 (hspl P hP h).1, locUp (hspl P hP h).2 hLL3⟩⟩
  have hCand : IsCandidateTowerCompositum L M σ (FiniteWitness.OutputTowerProperties p L M Z B₀) (M ⊔ L₁ ⊔ L₃) := ⟨L₃, σ₀, hQ3, hFe, hLL3, hR0.1, hc0⟩
  obtain ⟨L'', hQ'', hFe'', hLL'', hm'', hc''⟩ := chosenConjugators_spec hCand
  exact conjugates_separated_over_tower_uniform (M ⊔ L₁ ⊔ L₃) _ (ρ j) π' hFe'' hQ'' hLL'' hm'' hc'' hσ hLM hA' hSph' hIrr hBig hPl hNZ hPS hΦ'
    hAP hPu hDv1.ne

end DeRhamReciprocity.F.BlockInductionStep
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BigImagePurityAscent
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

def BigUp : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Yv : Fld) [NumberField M] (B₀ : Finset ℕ)
  (U : Set (Ideal Zb)) (w : ℤ) (a b : (Qb →+* Ql p) → ℤ) (Y : Rep 2 (Ol p)) (π : Cusp M (Fin 2)),
  Fd L → Fd M → GalOver L M → IsAvoidField L Yv → M ≤ Yv → Blk ι M B₀ U w a b Y π →
  ∃ Z : Fld, IsAvoidField L Z ∧ Yv ≤ Z ∧ ∀ L' : Fld, FieldTower₃ L L' → Fd L' → Fd (M ⊔ L') → LinearlyDisjointFromGalois L L' Z → HasBigAdjointImage (M ⊔ L') Y
def PurityAscends : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M Yv : Fld) [NumberField M] (B₀ : Finset ℕ)
  (U : Set (Ideal Zb)) (w : ℤ) (a b : (Qb →+* Ql p) → ℤ) (Y : Rep 2 (Ol p)) (π : Cusp M (Fin 2)),
  Fd L → Fd M → GalOver L M → IsAvoidField L Yv → M ≤ Yv → Blk ι M B₀ U w a b Y π →
  ∃ Z : Fld, IsAvoidField L Z ∧ Yv ≤ Z ∧ ∀ L' : Fld, FieldTower₃ L L' → Fd L' → Fd (M ⊔ L') → LinearlyDisjointFromGalois L L' Z →
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsPureOfWeightAt ι (M ⊔ L') P Y w
def IrrBig : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (Y : Rep 2 (Ol p)), HasBigAdjointImage K Y → Irr (Gal K) (gen Y)

end DeRhamReciprocity.F.BigImagePurityAscent
end
end
section

namespace DeRhamReciprocity.F.BigImageJointAscent

def BigUpJ : Prop := DeRhamReciprocity.JointDensityDichotomy → DeRhamReciprocity.F.BigImagePurityAscent.BigUp

end DeRhamReciprocity.F.BigImageJointAscent
end
