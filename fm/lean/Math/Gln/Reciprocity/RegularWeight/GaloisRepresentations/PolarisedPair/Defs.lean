import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Statements
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.TruncatedExpLog
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p n m : ℕ} [Fact p.Prime]

def Spans (S : Set G) (r : Rep n (Ql p)) : Prop := Submodule.span (Ql p) ((fun g => (r g).val) '' S) = ⊤
variable (p) in
def CyclotomicTowerGalois (K : Fld) : Set G := {g | g ∈ Gal K ∧ eps p g = 1}
def IsIrreducibleOnCyclotomicTower (K : Fld) (r : Rep n (Ol p)) : Prop := Spans (CyclotomicTowerGalois p K) (gen r)
def StrIrr (K : Fld) (r : Rep n (Ol p)) : Prop := ∀ K' : Fld, K ≤ K' → FiniteDimensional ℚ K' → Irr (Gal K') (gen r)
def AdIrr (S : Subgroup G) (r : Rep n (Ql p)) : Prop := ∀ W : Submodule (Ql p) (Matrix (Fin n) (Fin n) (Ql p)),
  (∀ X ∈ W, X.trace = 0) → (∀ g ∈ S, ∀ X ∈ W, (r g).val * X * (r g)⁻¹.val ∈ W) → W = ⊥ ∨ ∀ X, X.trace = 0 → X ∈ W
def Scal (S : Subgroup G) (r : Rep n (Ol p)) : Prop := ∀ g ∈ S, ∃ c : kl p, (red r g).val.charpoly = (X - C c) ^ n
def HasBigAdjointImage (K : Fld) (r : Rep n (Ol p)) : Prop := 2 ≤ n ∧ ∃ N : Fld, K ≤ N ∧ FiniteDimensional ℚ N ∧
  AdIrr (Gal N) (gen r) ∧ Scal (Gal N) r
def Pair (K : Fld) (e : ℤ) (c : G) (r : Rep n (Ol p)) (X : Matrix (Fin n) (Fin n) (Ql p)) : Prop :=
  ∀ g ∈ Gal K, eps p g ^ e • ((gen r g).valᵀ * X * (gen r (c * g * c)).val) = X
def IsSymmetricallyPolarised (K : Fld) (e : ℤ) (r : Rep n (Ol p)) : Prop := AutomorphicRepresentationsGL.PolOddE K ((n : ℤ) - 1 - e) (gen r)
def Cong (K : Fld) (r r' : Rep n (Ol p)) : Prop := ∀ g ∈ Gal K, (red r g).val.charpoly = (red r' g).val.charpoly
def AbsorbsResidualReps (K M L : Fld) (V : Rep m (Ol p)) : Prop := ∀ (n : ℕ) (σ : Rep n (kl p)), IsHom (Gal K) σ →
  (∀ g ∈ Gal M, σ g = 1) → ∀ g ∈ Gal L, (tn σ (red V) g).val.charpoly = (red V g).val.charpoly ^ n
structure Aut (K : Fld) [NumberField K] (ι : Ql p ≃+* ℂ) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
    (π : Cusp K (Fin n)) : Prop where
  conjSelfDual₂ : IsUnitaryConjSelfDual π
  att : AutomorphyLifting.E.IsAttachedHalfExponent π ι e r
  reg : DworkFamily.IsRegularHodgeTate n μ
  inf : ∀ j : Qb →+* Ql p, π.inf (rsC K (ι.toRingHom.comp j)) = (μ j).map fun a : ℤ => (e : ℂ) / 2 - (a : ℂ)
variable (p) in
def IsSphericalOverP {K : Fld} [NumberField K] (π : Cusp K (Fin n)) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Sph π P
def Chain (K L : Fld) : Prop := Relation.ReflTransGen (fun E E' : Fld => GalOver E E') K L
structure Ext (K L Y : Fld) : Prop where
  fd : Fd L
  chain : Chain K L
  disj : LinearlyDisjointFromGalois K L Y
structure IsAvoidField (K Y : Fld) : Prop where
  fin : FiniteDimensional ℚ Y
  le : K ≤ Y
  gal : GalOver (kp K) Y
def ContainsTwoPRootsOfUnity (p : ℕ) (K : Fld) : Prop := ∀ z : Qb, z ^ (2 * p) = 1 → z ∈ K
def IsPotCrystallineWithWeights (K : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
  PadicHodge.D.IsPotentiallyCrystalline₂ K P r ∧ PadicHodge.D.dR n p K P r μ
def MonEq (K : Fld) (P : Ideal Zb) (r r' : Rep n (Ol p)) : Prop := ∃ (N : Fld) (X : GL (Fin n) (Ql p)),
  FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, gen r g = X * gen r' g * X⁻¹
def IsPotentiallyGenericAt (K : Fld) (P : Ideal Zb) (r : Rep n (Ol p)) : Prop := ∀ (N : Fld) (T : Matrix (Fin n) (Fin n) (Ql p)),
  FiniteDimensional ℚ N → (∀ g ∈ loc K P ⊓ Gal N, T * (gen r g).val = eps p g • ((gen r g).val * T)) → T = 0
def IsPotentiallyUnramifiedPure (ι : Ql p ≃+* ℂ) (K : Fld) (P : Ideal Zb) (r : Rep n (Ol p)) : Prop := ∃ N : Fld, K ≤ N ∧
  FiniteDimensional ℚ N ∧ Unram N P r ∧ ∀ φ, IsFrob N P φ → ∀ α β, (gen r φ).val.charpoly.IsRoot α →
    (gen r φ).val.charpoly.IsRoot β → ‖ι α‖ = ‖ι β‖
def IsGenericAfterTensoring (ι : Ql p ≃+* ℂ) (K : Fld) (P : Ideal Zb) (r : Rep n (Ol p)) : Prop :=
  ∀ (m : ℕ) (L : Fld) (A : Rep m (Ol p)), K ≤ L → FiniteDimensional ℚ L → IsRep (Gal L) A → IsPotentiallyUnramifiedPure ι L P A → IsPotentiallyGenericAt L P (tn r A)
def IsConnectedOverP (r' r : Rep n (Ol p)) : Prop := ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
  PadicHodge.Rel (PadicHodge.localPullbackRep j r') (PadicHodge.localPullbackRep j r)
def RegularElements (K : Fld) (r' : Rep n (Ol p)) : Set G := {g | g ∈ CyclotomicTowerGalois p K ∧ (gen r' g).val.charpoly.Separable}
def RegularElementsSpan₂ (K : Fld) (r r' : Rep n (Ol p)) : Prop := Spans (RegularElements K r') (gen r) ∧ Spans (RegularElements K r') (gen r')
structure Match (K : Fld) [NumberField K] (ι : Ql p ≃+* ℂ) (e : ℤ) (μ : HodgeTateWeightFamily p) (ρ B : Rep n (Ol p))
    (π : Cusp K (Fin n)) : Prop where
  rep : IsRep (Gal K) ρ
  unr : AutomorphyLifting.UnrAe K ρ
  pcr : IsPotCrystallineWithWeights K μ ρ
  potCrystallineWithWeights : IsPotCrystallineWithWeights K μ B
  aut : Aut K ι e μ B π
  pol : IsSymmetricallyPolarised K e B
  sph : IsSphericalOverP p π
  span : RegularElementsSpan₂ K ρ B
  mon : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P ρ B ∧ IsGenericAfterTensoring ι K P B
  rel : IsConnectedOverP B ρ

def Seed0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K M Y : Fld) (m₀ : ℕ), Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K M → IsAvoidField K Y →
  ∃ (m : ℕ) (L : Fld) (_ : NumberField L) (π : Cusp L (Fin m)) (V : Rep m (Ol p)) (μ : HodgeTateWeightFamily p), m₀ < m ∧ Ext K L Y ∧
    Aut L ι (AutomorphyLifting.E.hf m) μ V π ∧ IsSymmetricallyPolarised L (AutomorphyLifting.E.hf m) V ∧ HasBigAdjointImage L V ∧ AbsorbsResidualReps K M L V

def Near {J : Type} (k : ℕ) (L : Fld) (r : Rep n (Ol p)) (ρ : J → Rep n (Ol p)) : Prop :=
  ∀ Q : MvPolynomial (Gal L) (Ol p), (∀ j, MvPolynomial.eval (fun g : Gal L => (ρ j g).val.trace) Q = 0) →
    (p : Ol p) ^ k ∣ MvPolynomial.eval (fun g : Gal L => (r g).val.trace) Q
def W2T : Prop := ∀ (p n k : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K₀ K Y : Fld) [NumberField K] (π : Cusp K (Fin n))
  (r : Rep n (Ol p)) (μ ν : HodgeTateWeightFamily p) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb)), 1 < n → Fd K₀ → Fd K → GalOver (kp K₀) K →
  FieldTower₃ K₀ K → IsAvoidField K₀ Y → K ≤ Y → Aut K ι (AutomorphyLifting.E.hf n) μ r π → StrIrr K r → DworkFamily.IsRegularHodgeTate n ν → AutomorphyLifting.X.IsConjugateSymmetricWeights K (AutomorphyLifting.E.hf n) ν →
  p ∉ B₀ → (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → Spl K₀ P) → IsSplitPlaceSetAwayFromEll p K U₀ → (∀ P ∈ U₀, ¬ Off B₀ P ∧ HasIwahoriFixedVector π P) →
  (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → P ∉ U₀ → Sph π P) →
  ∃ (L₀ : Fld) (_ : NumberField (K ⊔ L₀ : Fld)), FieldTower₃ K₀ L₀ ∧ Fd L₀ ∧ LinearlyDisjointFromGalois K₀ L₀ Y ∧ FieldTower₃ K (K ⊔ L₀) ∧ Fd (K ⊔ L₀) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → loc K₀ P ≤ Gal L₀) ∧
    ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep n (Ol p)), Near k (K ⊔ L₀) r ρ ∧
      ∀ j, IsRep (Gal (K ⊔ L₀)) (ρ j) ∧ Cong (K ⊔ L₀) (ρ j) r ∧ (Irr (Gal (K ⊔ L₀)) (gen (ρ j)) →
        ∃ π' : Cusp (K ⊔ L₀ : Fld) (Fin n), Aut (K ⊔ L₀) ι (AutomorphyLifting.E.hf n) ν (ρ j) π' ∧
          ∀ P : Ideal Zb, P.IsMaximal → P ∉ U₀ → Sph π' P)

def ConjugateMonodromyAgrees (K : Fld) (r : Rep n (Ol p)) : Prop := ∀ c, GreenbergWilesCohomology.Conj c → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
  MonEq K P r fun g => r (c * g * c)
structure InducedCrystallineCharacterData {c : ℕ} (L M : Fld) [NumberField M] (ι : Ql p ≃+* ℂ) (e : ℤ) (σ : Fin c → G) (θ : G → (Ol p)ˣ)
    (a : (Qb →+* Ql p) → ℤ) (χ : Cusp M (Fin 1)) (W : Rep c (Ol p)) (ν : HodgeTateWeightFamily p) : Prop where
  fd : Fd M
  twr : FieldTower₃ L M
  gal : GalOver (kp L) M
  mem : ∀ i, σ i ∈ Gal L
  reps : ∀ g ∈ Gal L, ∃! i, (σ i)⁻¹ * g ∈ Gal M
  ind : TensorProductLifting.IsInd L M σ θ W
  rep : IsRep (Gal L) W
  aut : Aut M ι e (fun j => {a j}) (c1 θ) χ
  sph : IsSphericalOverP p χ
  pcr : IsPotCrystallineWithWeights M (fun j => {a j}) (c1 θ)
  wt : ∀ j, ν j = Finset.univ.val.map fun i => a (j.comp (σ i : Qb →+* Qb))
def FIL : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)),
  1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → IsPotCrystallineWithWeights K μ r → DworkFamily.IsRegularHodgeTate n μ → AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ →
  IsIrreducibleOnCyclotomicTower K r → ConjugateMonodromyAgrees K r →
  ∃ (c : ℕ) (L M : Fld) (_ : NumberField L) (_ : NumberField M) (σ : Fin c → G) (θ : G → (Ol p)ˣ)
    (a : (Qb →+* Ql p) → ℤ) (χ : Cusp M (Fin 1)) (W : Rep c (Ol p)) (ν : HodgeTateWeightFamily p) (B : Rep (n * c) (Ol p))
    (π : Cusp L (Fin (n * c))), 0 < c ∧ Ext K L Y ∧ Ext K M Y ∧
    InducedCrystallineCharacterData L M ι (AutomorphyLifting.E.hf (n * c) - e) σ θ a χ W ν ∧
    Match L ι (AutomorphyLifting.E.hf (n * c)) (fun j => multisetSumset (μ j) (ν j)) (tn r W) B π ∧
    (IsSymmetricallyPolarised K e r → IsSymmetricallyPolarised L (AutomorphyLifting.E.hf (n * c)) (tn r W))

def co2 (x : Matrix (Fin m) (Fin m) (Ql p)) (y : Matrix (Fin n) (Fin n) (Ql p)) :
    (Fin m × Fin m) ⊕ (Fin n × Fin n) → Ql p := Sum.elim (fun q => x q.1 q.2) fun q => y q.1 q.2
def Dens (K : Fld) (A : Rep m (Ol p)) (ρ : Rep n (Ol p)) : Prop := ∀ N : Fld, FiniteDimensional ℚ N → ∀ g₀ ∈ Gal K,
  ∀ f : MvPolynomial ((Fin m × Fin m) ⊕ (Fin n × Fin n)) (Ql p),
    (∀ g ∈ CyclotomicTowerGalois p (K ⊔ N), MvPolynomial.eval (co2 (gen A (g₀ * g)).val (gen ρ (g₀ * g)).val) f = 0) →
    ∀ g ∈ CyclotomicTowerGalois p (K ⊔ N), ∀ s : Matrix (Fin m) (Fin m) (Ql p), s.det = 1 →
      MvPolynomial.eval (co2 ((gen A (g₀ * g)).val * s) (gen ρ (g₀ * g)).val) f = 0
def AdQuo (K : Fld) (S : Subgroup G) (A : Rep m (Ol p)) (ρ : Rep n (Ol p)) : Prop :=
  ∃ (W : Submodule (Ql p) (Matrix (Fin n) (Fin n) (Ql p))) (f : W →ₗ[Ql p] Matrix (Fin m) (Fin m) (Ql p)),
    W ≤ Submodule.span (Ql p) ((fun g => (gen ρ g).val) '' Gal K) ∧ (∀ X, X.trace = 0 ↔ X ∈ LinearMap.range f) ∧
    ∀ g ∈ S, ∀ X : W, ∃ h : (gen ρ g).val * X.1 * (gen ρ g)⁻¹.val ∈ W,
      f ⟨_, h⟩ = (gen A g).val * f X * (gen A g)⁻¹.val
def JointDensityDichotomy : Prop := ∀ (p m n : ℕ) [Fact p.Prime] (K N : Fld) (A : Rep m (Ol p)) (ρ : Rep n (Ol p)), 2 ≤ m → K ≤ N →
  FiniteDimensional ℚ N → IsRep (Gal K) A → IsRep (Gal K) ρ → AdIrr (Gal N) (gen A) → Scal (Gal N) A →
  Dens K A ρ ∨ AdQuo K (Gal N) A ρ
def FrattiniAvoidFieldKeepsJointImage : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (I : Type) [Fintype I] (d : I → ℕ) (ρ : ∀ i, Rep (d i) (Ol p)) (N : Fld),
  Fd K → (∀ i, IsRep (Gal K) (ρ i)) → FiniteDimensional ℚ N → ∃ Y : Fld, IsAvoidField K Y ∧ N ≤ Y ∧
    ∀ L : Fld, K ≤ L → FiniteDimensional ℚ L → LinearlyDisjointFromGalois K L Y →
      ∀ g ∈ Gal K, ∃ h ∈ Gal L, eps p h = eps p g ∧ h⁻¹ * g ∈ Gal N ∧ ∀ i, ρ i h = ρ i g

def BcX : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K L : Fld) [NumberField K] [NumberField L] (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (π : Cusp K (Fin n)), 0 < n → Fd K → Fd L → K ≤ L → Aut K ι e μ r π → Irr (Gal L) (gen r) →
  ∃ π' : Cusp L (Fin n), Aut L ι e μ r π' ∧ ∀ P : Ideal Zb, P.IsMaximal → Sph π P → Sph π' P
def TensorProductProperties : Prop := ∀ (p n m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e e' : ℤ) (μ μ' : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (r' : Rep m (Ol p)) (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)), 0 < n → 0 < m → Fd K →
  Aut K ι e μ r π → Aut K ι e' μ' r' π' → (∀ j, (multisetSumset (μ j) (μ' j)).Nodup) → Irr (Gal K) (gen (tn r r')) →
  ∃ Ψ : Cusp K (Fin (n * m)), Aut K ι (e + e') (fun j => multisetSumset (μ j) (μ' j)) (tn r r') Ψ ∧
    ∀ P : Ideal Zb, P.IsMaximal → Sph π P → Sph π' P → Sph Ψ P
def SphericalPlaceUnramifiedPure : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (π : Cusp K (Fin n)), 0 < n → Fd K → Aut K ι e μ r π → Irr (Gal K) (gen r) →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (Sph π P → Unram K P r ∧ IsPotentiallyUnramifiedPure ι K P r) ∧ (n = 1 → IsPotentiallyUnramifiedPure ι K P r)
def ExistsCrystallineAlgebraicCharacter : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (a : (Qb →+* Ql p) → ℤ), Fd K → IsAvoidField K Y →
  AutomorphyLifting.X.IsConjugateSymmetricWeights K e (fun j => {a j}) → ∃ (L : Fld) (_ : NumberField L) (θ : G → (Ol p)ˣ) (χ : Cusp L (Fin 1)),
    FieldTower₃ K L ∧ Fd L ∧ LinearlyDisjointFromGalois K L Y ∧ Aut L ι e (fun j => {a j}) (c1 θ) χ ∧ IsSphericalOverP p χ ∧ IsSymmetricallyPolarised L e (c1 θ) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.cris 1 p L P (c1 θ) ∧ PadicHodge.D.dR 1 p L P (c1 θ) fun j => {a j}
def CrystallineOverP₂ : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (π : Cusp K (Fin n)), 1 < n → Fd K → Aut K ι (AutomorphyLifting.E.hf n) μ r π → Irr (Gal K) (gen r) →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Sph π P → PadicHodge.D.cris n p K P r ∧ ∃ M : HodgeTateWeightFamily p, PadicHodge.D.dR n p K P r M ∧
    ∀ j, Induces j P → ∀ x ∈ M j, (∃ y ∈ μ j, y ≤ x) ∧ ∃ y ∈ μ j, x ≤ y
def CrystallineExactWeights (R : ℕ → Prop) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (π : Cusp K (Fin n)), R n → Fd K → Aut K ι (AutomorphyLifting.E.hf n) μ r π → HasBigAdjointImage K r → IsSphericalOverP p π →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.cris n p K P r ∧ PadicHodge.D.dR n p K P r μ
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def StrongWeightChange : Prop := ∀ (p n k : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K₀ K Y : Fld) [NumberField K] (π : Cusp K (Fin n))
  (r : Rep n (Ol p)) (μ ν : HodgeTateWeightFamily p) (B₀ : Finset ℕ) (U₀ : Set (Ideal Zb)), 1 < n → Fd K₀ → Fd K → GalOver (kp K₀) K →
  FieldTower₃ K₀ K → IsAvoidField K₀ Y → K ≤ Y → Aut K ι (AutomorphyLifting.E.hf n) μ r π → StrIrr K r → DworkFamily.IsRegularHodgeTate n ν → AutomorphyLifting.X.IsConjugateSymmetricWeights K (AutomorphyLifting.E.hf n) ν →
  p ∉ B₀ → (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → Spl K₀ P) → IsSplitPlaceSetAwayFromEll p K U₀ → (∀ P ∈ U₀, ¬ Off B₀ P ∧ HasIwahoriFixedVector π P) →
  (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → P ∉ U₀ → Sph π P) →
  ∃ (L₀ : Fld) (_ : NumberField (K ⊔ L₀ : Fld)), FieldTower₃ K₀ L₀ ∧ Fd L₀ ∧ LinearlyDisjointFromGalois K₀ L₀ Y ∧ FieldTower₃ K (K ⊔ L₀) ∧ Fd (K ⊔ L₀) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → loc K₀ P ≤ Gal L₀) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L₀ P) ∧
    ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep n (Ol p)), Near k (K ⊔ L₀) r ρ ∧
      ∀ j, IsRep (Gal (K ⊔ L₀)) (ρ j) ∧ Cong (K ⊔ L₀) (ρ j) r ∧ (Irr (Gal (K ⊔ L₀)) (gen (ρ j)) →
        ∃ π' : Cusp (K ⊔ L₀ : Fld) (Fin n), Aut (K ⊔ L₀) ι (AutomorphyLifting.E.hf n) ν (ρ j) π' ∧
          ∀ P : Ideal Zb, P.IsMaximal → P ∉ U₀ → Sph π' P)

theorem StrongWeightChange.w2t (h : StrongWeightChange) : W2T := fun p n k _ ι K₀ K Y _ π r μ ν B₀ U₀ a b c d e f g i j l m o q s t u => by
  obtain ⟨L₀, x, y1, y2, y3, y4, y5, y6, -, y7⟩ := h p n k ι K₀ K Y π r μ ν B₀ U₀ a b c d e f g i j l m o q s t u
  exact ⟨L₀, x, y1, y2, y3, y4, y5, y6, y7⟩
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p n m : ℕ} [Fact p.Prime]

def HasTracePolynomialWitness (k : ℕ) (L : Fld) (r : Rep n (Ol p)) (Φ : Rep n (Ol p) → Prop) : Prop :=
  ∃ Q : MvPolynomial (Gal L) (Ol p), ¬ (p : Ol p) ^ k ∣ MvPolynomial.eval (fun g : Gal L => (r g).val.trace) Q ∧
    ∀ r' : Rep n (Ol p), IsRep (Gal L) r' → Cong L r' r →
      MvPolynomial.eval (fun g : Gal L => (r' g).val.trace) Q ≠ 0 → Φ r'
def HasBoundedValuationWitnesses (K : Fld) (r : Rep n (Ol p)) (Φ : Fld → Rep n (Ol p) → Prop) : Prop :=
  ∃ (k : ℕ) (Y : Fld), IsAvoidField K Y ∧ ∀ L : Fld, K ≤ L → Fd L → LinearlyDisjointFromGalois K L Y → HasTracePolynomialWitness k L r (Φ L)
def IsPolarisedOnTraces (K : Fld) (e : ℤ) (r : Rep n (Ol p)) : Prop := ∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K,
  eps p g ^ e * (gen r (s * g * s⁻¹)).val.trace = (gen r g⁻¹).val.trace
def AvoidFieldsAndWitnesses : Prop :=
  (∀ K X : Fld, Fd K → FiniteDimensional ℚ X → ∃ Y, IsAvoidField K Y ∧ X ≤ Y) ∧
  (∀ K L M Y Y' : Fld, Ext K L Y → Ext L M Y' → Y ≤ Y' → Ext K M Y) ∧
  (∀ K L Y : Fld, Fd K → FieldTower₃ K L → LinearlyDisjointFromGalois K L Y → Ext K L Y) ∧
  (∀ K L Y : Fld, Ext K L Y → K ≤ L) ∧
  (∀ K L Y Y' : Fld, LinearlyDisjointFromGalois K L Y' → Y ≤ Y' → LinearlyDisjointFromGalois K L Y) ∧
  (∀ K₀ K L₀ Y : Fld, K₀ ≤ K → K ≤ Y → LinearlyDisjointFromGalois K₀ L₀ Y → LinearlyDisjointFromGalois K (K ⊔ L₀) Y) ∧
  (∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (r : Rep n (Ol p)) (Φ Φ' : Fld → Rep n (Ol p) → Prop), Fd K →
    HasBoundedValuationWitnesses K r Φ → HasBoundedValuationWitnesses K r Φ' → HasBoundedValuationWitnesses K r fun L x => Φ L x ∧ Φ' L x) ∧
  (∀ (p n k : ℕ) [Fact p.Prime] (L : Fld) (r : Rep n (Ol p)) (Φ : Rep n (Ol p) → Prop) (J : Type) [Fintype J]
    (ρ : J → Rep n (Ol p)), HasTracePolynomialWitness k L r Φ → Near k L r ρ → (∀ j, IsRep (Gal L) (ρ j) ∧ Cong L (ρ j) r) → ∃ j, Φ (ρ j)) ∧
  (∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (r : Rep n (Ol p)), Fd K → IsRep (Gal K) r →
    ∃ M, IsAvoidField K M ∧ ∀ g ∈ Gal M, red r g = 1) ∧
  ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (ι : Ql p ≃+* ℂ) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
    (π : Cusp K (Fin n)), Aut K ι e μ r π → ∃ C : ℤ, ∀ j, ∀ x ∈ μ j, ∀ y ∈ μ j, |x - y| ≤ C
def BigImageHasWitnesses : Prop := FrattiniAvoidFieldKeepsJointImage → ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (r : Rep n (Ol p)), Fd K → IsRep (Gal K) r → HasBigAdjointImage K r →
  HasBoundedValuationWitnesses K r fun L x => HasBigAdjointImage L x
def PolarisationSignInherited : Prop := FrattiniAvoidFieldKeepsJointImage → ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (e : ℤ) (r : Rep n (Ol p)), 0 < n → Fd K →
  IsRep (Gal K) r → Irr (Gal K) (gen r) → IsSymmetricallyPolarised K e r → HasBoundedValuationWitnesses K r fun L x => IsPolarisedOnTraces L e x → IsSymmetricallyPolarised L e x
def AutPol : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (π : Cusp K (Fin n)), 0 < n → Fd K → Aut K ι e μ r π → IsPolarisedOnTraces K e r ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ
def TwX : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e e' : ℤ) (μ : HodgeTateWeightFamily p)
  (a : (Qb →+* Ql p) → ℤ) (r : Rep n (Ol p)) (θ : G → (Ol p)ˣ) (π : Cusp K (Fin n)) (χ : Cusp K (Fin 1)), 0 < n → Fd K →
  Aut K ι e μ r π → Aut K ι e' (fun j => {a j}) (c1 θ) χ → Irr (Gal K) (gen r) →
  ∃ π' : Cusp K (Fin n), Aut K ι (e + e') (fun j => (μ j).map (· + a j)) (TensorProductLifting.tw r θ) π' ∧
    ∀ P : Ideal Zb, P.IsMaximal → Sph π P → Sph χ P → Sph π' P

def repDirectSum {A : Type} [CommRing A] (r : Rep n A) (r' : Rep m A) : Rep (n + m) A := fun g =>
  ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (r g).val 0 0 (r' g).val),
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (r g)⁻¹.val 0 0 (r' g)⁻¹.val),
    by simp [Matrix.fromBlocks_multiply], by simp [Matrix.fromBlocks_multiply]⟩
def JointDensityByDimension : Prop := JointDensityDichotomy → ∀ (p m n : ℕ) [Fact p.Prime] (K : Fld) (A : Rep m (Ol p)) (ρ : Rep n (Ol p)),
  FiniteDimensional ℚ K → IsRep (Gal K) A → IsRep (Gal K) ρ → HasBigAdjointImage K A →
  (n + 1 < m → Dens K A ρ) ∧ StrIrr K A ∧ IsIrreducibleOnCyclotomicTower K A ∧
    ∀ N : Fld, K ≤ N → FiniteDimensional ℚ N → AdIrr (Gal N) (gen A) ∧ HasBigAdjointImage N A
def TensorProductSpans : Prop := ∀ (p m n : ℕ) [Fact p.Prime] (K : Fld) (A : Rep m (Ol p)) (ρ B : Rep n (Ol p)), 0 < m →
  FiniteDimensional ℚ K → IsRep (Gal K) A → IsRep (Gal K) ρ → IsRep (Gal K) B →
  (Dens K A ρ → IsIrreducibleOnCyclotomicTower K ρ → IsIrreducibleOnCyclotomicTower K (tn ρ A)) ∧ (Dens K A (repDirectSum ρ B) → RegularElementsSpan₂ K ρ B → RegularElementsSpan₂ K (tn ρ A) (tn B A)) ∧
  IsRep (Gal K) (repDirectSum ρ B) ∧ (IsIrreducibleOnCyclotomicTower K ρ → Irr (Gal K) (gen ρ))

def IsSymmetricUnimodularPairing (K : Fld) (e : ℤ) (c : G) (r : Rep n (Ol p)) (X : GL (Fin n) (Ol p)) : Prop :=
  X.valᵀ = X.val ∧ Pair K e c r (X.val.map (algebraMap (Ol p) (Ql p)))
def ResiduallyCongruentWithPairings (b : Prop) (K : Fld) (e : ℤ) (R R' : Rep n (Ol p)) : Prop := (∀ g ∈ Gal K, red R g = red R' g) ∧
  (b → ∃ (c : G) (X X' : GL (Fin n) (Ol p)), GreenbergWilesCohomology.Conj c ∧ IsSymmetricUnimodularPairing K e c R X ∧ IsSymmetricUnimodularPairing K e c R' X' ∧
    X.val.map (residue (Ol p)) = X'.val.map (residue (Ol p)))
def LatticesWithEqualReductions (b : Prop) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (e : ℤ) (R R' : Rep n (Ol p)), Fd K →
  IsRep (Gal K) R → IsRep (Gal K) R' → (b → IsSymmetricallyPolarised K e R ∧ IsSymmetricallyPolarised K e R') → Cong K R R' →
  ∃ S S' : Rep n (Ol p), IsRep (Gal K) S ∧ IsRep (Gal K) S' ∧ Iso (Gal K) (gen R) (gen S) ∧ Iso (Gal K) (gen R') (gen S') ∧
    ResiduallyCongruentWithPairings b K e S S'

structure LocalTheoryOverP where
  geo : ∀ (p n : ℕ) [Fact p.Prime], Fld → HodgeTateWeightFamily p → Rep n (Ol p) → Prop
  rel : ∀ (p n : ℕ) [Fact p.Prime], (Ql p ≃+* ℂ) → Fld → Rep n (Ol p) → Rep n (Ol p) → Prop
  sph : Prop
def potCrystallineLocalTheory : LocalTheoryOverP := ⟨fun _ _ _ K μ r => IsPotCrystallineWithWeights K μ r, fun _ _ _ _ _ r' r => IsConnectedOverP r' r, True⟩
def LocalTheoryOverP.Laws (𝓛 : LocalTheoryOverP) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K]
  (ρ B : Rep n (Ol p)) (μ : HodgeTateWeightFamily p), Fd K →
  IsRep (Gal K) ρ → IsRep (Gal K) B → 𝓛.geo p n K μ ρ → 𝓛.geo p n K μ B → 𝓛.rel p n ι K B ρ →
  (∀ L, K ≤ L → Fd L → 𝓛.geo p n L μ ρ ∧ 𝓛.geo p n L μ B ∧ 𝓛.rel p n ι L B ρ) ∧
  (∀ (m : ℕ) (A : Rep m (Ol p)) (ν ν' : HodgeTateWeightFamily p) (e : ℤ) (α : Cusp K (Fin m)), IsPotCrystallineWithWeights K ν A → Aut K ι e ν' A α → IsSphericalOverP p α →
    Irr (Gal K) (gen A) →
    𝓛.geo p _ K (fun j => multisetSumset (μ j) (ν j)) (tn ρ A) ∧ 𝓛.geo p _ K (fun j => multisetSumset (μ j) (ν j)) (tn B A) ∧
    𝓛.rel p _ ι K (tn B A) (tn ρ A)) ∧
  ∀ ρ' B' : Rep n (Ol p), IsRep (Gal K) ρ' → IsRep (Gal K) B' → Iso (Gal K) (gen ρ) (gen ρ') →
    Iso (Gal K) (gen B) (gen B') → 𝓛.geo p n K μ ρ' ∧ 𝓛.geo p n K μ B' ∧ 𝓛.rel p n ι K B' ρ'
def PotentiallyCrystallineLaws : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (ρ B : Rep n (Ol p)) (μ : HodgeTateWeightFamily p), Fd K →
  IsRep (Gal K) ρ → IsRep (Gal K) B → IsPotCrystallineWithWeights K μ ρ → IsPotCrystallineWithWeights K μ B → IsConnectedOverP B ρ →
  (∀ L, K ≤ L → Fd L → IsPotCrystallineWithWeights L μ ρ ∧ IsPotCrystallineWithWeights L μ B ∧ IsConnectedOverP B ρ) ∧
  (∀ (m : ℕ) (A : Rep m (Ol p)) (ν : HodgeTateWeightFamily p), IsRep (Gal K) A → IsPotCrystallineWithWeights K ν A →
    IsPotCrystallineWithWeights K (fun j => multisetSumset (μ j) (ν j)) (tn ρ A) ∧ IsPotCrystallineWithWeights K (fun j => multisetSumset (μ j) (ν j)) (tn B A) ∧
    IsConnectedOverP (tn B A) (tn ρ A)) ∧
  ∀ ρ' B' : Rep n (Ol p), IsRep (Gal K) ρ' → IsRep (Gal K) B' → Iso (Gal K) (gen ρ) (gen ρ') →
    Iso (Gal K) (gen B) (gen B') → IsPotCrystallineWithWeights K μ ρ' ∧ IsPotCrystallineWithWeights K μ B' ∧ IsConnectedOverP B' ρ'
theorem PotentiallyCrystallineLaws.laws (h : PotentiallyCrystallineLaws) : potCrystallineLocalTheory.Laws := fun p n _ _ K _ ρ B μ a b c d e f =>
  ⟨(h p n K ρ B μ a b c d e f).1, fun m A ν _ _ _ x y _ _ => (h p n K ρ B μ a b c d e f).2.1 m A ν y.att.1 x,
    (h p n K ρ B μ a b c d e f).2.2⟩
structure MatchG (𝓛 : LocalTheoryOverP) (K : Fld) [NumberField K] (ι : Ql p ≃+* ℂ) (e : ℤ) (μ : HodgeTateWeightFamily p) (ρ B : Rep n (Ol p))
    (π : Cusp K (Fin n)) : Prop where
  rep : IsRep (Gal K) ρ
  unr : AutomorphyLifting.UnrAe K ρ
  geo : 𝓛.geo p n K μ ρ
  geometricCondition : 𝓛.geo p n K μ B
  aut : Aut K ι e μ B π
  pol : IsSymmetricallyPolarised K e B
  sph : 𝓛.sph → IsSphericalOverP p π
  span : RegularElementsSpan₂ K ρ B
  mon : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P ρ B ∧ IsGenericAfterTensoring ι K P B
  rel : 𝓛.rel p n ι K B ρ
theorem Match.gen {K : Fld} [NumberField K] {ι : Ql p ≃+* ℂ} {e : ℤ} {μ : HodgeTateWeightFamily p} {ρ B : Rep n (Ol p)}
    {π : Cusp K (Fin n)} (h : Match K ι e μ ρ B π) : MatchG potCrystallineLocalTheory K ι e μ ρ B π :=
  ⟨h.rep, h.unr, h.pcr, h.potCrystallineWithWeights, h.aut, h.pol, fun _ => h.sph, h.span, h.mon, h.rel⟩
structure IsAttachedToUnitaryCuspForm (b : Prop) (K : Fld) [NumberField K] (ι : Ql p ≃+* ℂ) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
    (π : Cusp K (Fin n)) : Prop where
  uni : π.Unitary
  conjSelfDual₂ : b → IsUnitaryConjSelfDual π
  att : AutomorphyLifting.E.IsAttachedHalfExponent π ι e r
  reg : DworkFamily.IsRegularHodgeTate n μ
  inf : ∀ j : Qb →+* Ql p, π.inf (rsC K (ι.toRingHom.comp j)) = (μ j).map fun a : ℤ => (e : ℂ) / 2 - (a : ℂ)
def AutomorphyLiftingStatement₂ (𝓛 : LocalTheoryOverP) (b T : Prop) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K]
  (μ : HodgeTateWeightFamily p) (R R' : Rep n (Ol p)) (π' : Cusp K (Fin n)), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) R →
  AutomorphyLifting.UnrAe K R → Aut K ι (AutomorphyLifting.E.hf n) μ R' π' → (𝓛.sph → IsSphericalOverP p π') → IsSymmetricallyPolarised K (AutomorphyLifting.E.hf n) R' →
  ResiduallyCongruentWithPairings b K (AutomorphyLifting.E.hf n) R R' → RegularElementsSpan₂ K R R' →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P R R' ∧ IsPotentiallyGenericAt K P R') → 𝓛.rel p n ι K R' R →
  (∃ ν, 𝓛.geo p n K ν R ∧ 𝓛.geo p n K ν R' ∧ (T → ν = μ)) →
  ∃ (L : Fld) (_ : NumberField L) (π : Cusp L (Fin n)), Ext K L Y ∧ IsAttachedToUnitaryCuspForm b L ι (AutomorphyLifting.E.hf n) μ R π ∧ (𝓛.sph → IsSphericalOverP p π)

def Gap (κ : ℤ) (ν : HodgeTateWeightFamily p) : Prop := ∀ j, ∀ x ∈ ν j, ∀ y ∈ ν j, x ≠ y → κ < |x - y|
structure IsInitialAutomorphicRep (T : Prop) (L : Fld) [NumberField L] (ι : Ql p ≃+* ℂ) (e : ℤ) (ν : HodgeTateWeightFamily p) (A : Rep m (Ol p))
    (π : Cusp L (Fin m)) : Prop where
  aut : Aut L ι e ν A π
  sph : IsSphericalOverP p π
  pol : IsSymmetricallyPolarised L e A
  big : HasBigAdjointImage L A
  pure : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsPotentiallyUnramifiedPure ι L P A
  pcr : ∃ ν', IsPotCrystallineWithWeights L ν' A ∧ (T → ν' = ν)
def InitialAutomorphicRepExists (T : Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K M Y : Fld) (m₀ : ℕ) (κ : ℤ) (e : ℕ → ℤ),
  Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K M → IsAvoidField K Y → ∃ (m : ℕ) (L : Fld) (_ : NumberField L) (π : Cusp L (Fin m)) (A : Rep m (Ol p))
    (ν : HodgeTateWeightFamily p), m₀ < m ∧ Ext K L Y ∧ IsInitialAutomorphicRep T L ι (e m) ν A π ∧ Gap κ ν ∧ AbsorbsResidualReps K M L A
def SphericalLocalCompatibility₂ : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (π : Cusp K (Fin n)), 0 < n → Fd K → Aut K ι e μ r π → Irr (Gal K) (gen r) →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
    (e = AutomorphyLifting.E.hf n → Sph π P → Unram K P r ∧ IsPotentiallyUnramifiedPure ι K P r) ∧ (n = 1 → IsPotentiallyUnramifiedPure ι K P r)
def SeedF : Prop := ∀ T : Prop, AvoidFieldsAndWitnesses → Seed0 → W2T → BigImageHasWitnesses → PolarisationSignInherited → AutPol → TwX → ExistsCrystallineAlgebraicCharacter → BcX → SphericalLocalCompatibility₂ → CrystallineOverP₂ → FrattiniAvoidFieldKeepsJointImage → JointDensityDichotomy →
  JointDensityByDimension → PotentiallyCrystallineLaws → (T → CrystallineExactWeights fun _ => True) → InitialAutomorphicRepExists T

def TnL : Prop := ∀ (p n m : ℕ) [Fact p.Prime] (K : Fld) (ρ B : Rep n (Ol p)) (A : Rep m (Ol p)), Fd K →
  IsRep (Gal K) ρ → IsRep (Gal K) B → IsRep (Gal K) A → IsRep (Gal K) (tn ρ A) ∧
  (∀ e e', IsSymmetricallyPolarised K e ρ → IsSymmetricallyPolarised K e' A → IsSymmetricallyPolarised K (e + e') (tn ρ A)) ∧
  (∀ P, MonEq K P ρ B → MonEq K P (tn ρ A) (tn B A)) ∧
  (AutomorphyLifting.UnrAe K ρ → AutomorphyLifting.UnrAe K A → AutomorphyLifting.UnrAe K (tn ρ A)) ∧
  (∀ K₀ M, K₀ ≤ K → IsRep (Gal K₀) ρ → IsRep (Gal K₀) B → AbsorbsResidualReps K₀ M K A → (∀ g ∈ Gal M, red ρ g = 1 ∧ red B g = 1) →
    Cong K (tn ρ A) (tn B A))
def IsomorphismInvariance₂ : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (R R' S S' : Rep n (Ol p)), 0 < n →
  IsRep (Gal K) S → IsRep (Gal K) S' → IsRep (Gal K) R → Iso (Gal K) (gen R) (gen S) → Iso (Gal K) (gen R') (gen S') → Fd K →
  (AutomorphyLifting.UnrAe K R → AutomorphyLifting.UnrAe K S) ∧ (RegularElementsSpan₂ K R R' → RegularElementsSpan₂ K S S') ∧ (∀ P, MonEq K P R R' → MonEq K P S S') ∧
  (∀ P, IsPotentiallyGenericAt K P R' → IsPotentiallyGenericAt K P S') ∧ (∀ e, IsSymmetricallyPolarised K e R' → IsSymmetricallyPolarised K e S') ∧ (∀ e μ π, Aut K ι e μ R' π → Aut K ι e μ S' π) ∧
  (∀ e μ π, Aut K ι e μ R' π → AutomorphyLifting.UnrAe K R') ∧
  ∀ (L : Fld) [NumberField L] (b : Prop) e μ π, K ≤ L → IsAttachedToUnitaryCuspForm b L ι e μ S π → IsAttachedToUnitaryCuspForm b L ι e μ R π
def UpL : Prop := FrattiniAvoidFieldKeepsJointImage → BcX → JointDensityDichotomy → JointDensityByDimension → TensorProductSpans → PotentiallyCrystallineLaws → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld)
  [NumberField K] (e : ℤ) (μ : HodgeTateWeightFamily p) (B : Rep n (Ol p)) (π : Cusp K (Fin n)), 0 < n → Fd K →
  (∀ (𝓛 : LocalTheoryOverP) ρ, 𝓛.Laws → MatchG 𝓛 K ι e μ ρ B π → ∃ Y, IsAvoidField K Y ∧ ∀ (L : Fld) [NumberField L], Fd L → K ≤ L →
    LinearlyDisjointFromGalois K L Y → ∃ π', MatchG 𝓛 L ι e μ ρ B π') ∧
  ∀ T, IsInitialAutomorphicRep T K ι e μ B π → ∀ (L : Fld) [NumberField L], Fd L → K ≤ L → ∃ π', IsInitialAutomorphicRep T L ι e μ B π'
def PT (𝓛 : LocalTheoryOverP) (b : Prop) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ : HodgeTateWeightFamily p)
  (ρ B : Rep n (Ol p)) (π : Cusp K (Fin n)) (m₀ : ℕ) (κ : ℤ), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y →
  MatchG 𝓛 K ι (AutomorphyLifting.E.hf n) μ ρ B π → (b → IsSymmetricallyPolarised K (AutomorphyLifting.E.hf n) ρ) →
  ∃ (m : ℕ) (L : Fld) (_ : NumberField L) (α : Cusp L (Fin m)) (A : Rep m (Ol p)) (ν : HodgeTateWeightFamily p) (Ψ : Cusp L (Fin (n * m))),
    m₀ < m ∧ Ext K L Y ∧ IsInitialAutomorphicRep False L ι (AutomorphyLifting.E.hf (n * m) - AutomorphyLifting.E.hf n) ν A α ∧ Gap κ ν ∧
    IsAttachedToUnitaryCuspForm b L ι (AutomorphyLifting.E.hf (n * m)) (fun j => multisetSumset (μ j) (ν j)) (tn ρ A) Ψ ∧ (𝓛.sph → IsSphericalOverP p Ψ)
def PTOf : Prop := ∀ (𝓛 : LocalTheoryOverP) (b T : Prop), 𝓛.Laws → AvoidFieldsAndWitnesses → InitialAutomorphicRepExists T → AutomorphyLiftingStatement₂ 𝓛 b T → LatticesWithEqualReductions b → TnL → IsomorphismInvariance₂ → UpL → PotentiallyCrystallineLaws → FrattiniAvoidFieldKeepsJointImage →
  BcX → TensorProductProperties → JointDensityDichotomy → JointDensityByDimension → TensorProductSpans → PT 𝓛 b
def FilOut (𝓛 : LocalTheoryOverP) (b : Prop) (K Y : Fld) (ι : Ql p ≃+* ℂ) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) : Prop :=
  ∃ (c : ℕ) (L M : Fld) (_ : NumberField L) (_ : NumberField M) (σ : Fin c → G) (θ : G → (Ol p)ˣ)
    (a : (Qb →+* Ql p) → ℤ) (χ : Cusp M (Fin 1)) (W : Rep c (Ol p)) (ν : HodgeTateWeightFamily p) (B : Rep (n * c) (Ol p))
    (π : Cusp L (Fin (n * c))), 0 < c ∧ Ext K L Y ∧ Ext K M Y ∧
    InducedCrystallineCharacterData L M ι (AutomorphyLifting.E.hf (n * c) - e) σ θ a χ W ν ∧
    MatchG 𝓛 L ι (AutomorphyLifting.E.hf (n * c)) (fun j => multisetSumset (μ j) (ν j)) (tn r W) B π ∧
    (b → IsSymmetricallyPolarised L (AutomorphyLifting.E.hf (n * c)) (tn r W))
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace FieldAndWeightBounds
variable {p n : ℕ} [Fact p.Prime] {K L M Y Y' K₀ L₀ : Fld}

lemma fd_of (h : Fd K) : FiniteDimensional ℚ K := h.1.fd

lemma plusField_le_self (K : Fld) : kp K ≤ K := inf_le_left

lemma closure_ex (X : Fld) (hX : FiniteDimensional ℚ X) : ∃ Y : Fld, FiniteDimensional ℚ Y ∧ X ≤ Y ∧ IsGaloisOverRat₂ Y := by
  have : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
  refine ⟨IntermediateField.normalClosure ℚ X Qb, inferInstance, IntermediateField.le_normalClosure X, fun g h hh => ?_⟩
  have nn : Normal ℚ (IntermediateField.normalClosure ℚ X Qb) := normalClosure.normal ℚ X Qb
  have st : ∀ (s : G) (x : Qb), x ∈ IntermediateField.normalClosure ℚ X Qb →
      s x ∈ IntermediateField.normalClosure ℚ X Qb := fun s x hx =>
    (IntermediateField.normal_iff_forall_map_le.1 nn s.toAlgHom) ⟨x, hx, rfl⟩
  rw [mem_Gal] at hh ⊢
  intro x hx
  have e := hh _ (st g⁻¹ x hx)
  show g (h (g⁻¹ x)) = x
  rw [e]
  show (g * g⁻¹) x = x
  rw [mul_inv_cancel]; rfl

lemma isAvoidField_of_normal (fd : FiniteDimensional ℚ Y) (le : K ≤ Y) (h : IsGaloisOverRat₂ Y) : IsAvoidField K Y :=
  ⟨fd, le, h.over ((plusField_le_self K).trans le)⟩

lemma exists_normal_isAvoidField (hK : Fd K) {X : Fld} (hX : FiniteDimensional ℚ X) : ∃ Y, IsAvoidField K Y ∧ X ≤ Y ∧ IsGaloisOverRat₂ Y := by
  have := fd_of hK
  obtain ⟨Y, a, b, c⟩ := closure_ex (K ⊔ X) inferInstance
  exact ⟨Y, isAvoidField_of_normal a (le_sup_left.trans b) c, le_sup_right.trans b, c⟩

lemma disj_mono' (a : LinearlyDisjointFromGalois K L Y') (h : Y ≤ Y') : LinearlyDisjointFromGalois K L Y := fun g hg => by
  obtain ⟨h', hh, x⟩ := a g hg
  exact ⟨h', hh, Gal_anti h x⟩

lemma disj_trans' (a : LinearlyDisjointFromGalois K L Y) (b : LinearlyDisjointFromGalois L M Y) : LinearlyDisjointFromGalois K M Y := fun g hg => by
  obtain ⟨h, hh, x⟩ := a g hg
  obtain ⟨h', hh', y⟩ := b h hh
  exact ⟨h', hh', by simpa [mul_assoc] using mul_mem y x⟩

lemma ext_trans (a : Ext K L Y) (b : Ext L M Y') (h : Y ≤ Y') : Ext K M Y :=
  ⟨b.fd, a.chain.trans b.chain, disj_trans' a.disj (disj_mono' b.disj h)⟩

lemma galOver_step {d : ℕ} (h : Step d K L) : GalOver K L := by
  refine ⟨h.2.2.2.1, fun g hg x hx => ?_⟩
  obtain ⟨ξ, hom, ker, -⟩ := h.2.2.2.2.1
  have hle : Gal L ≤ Gal K := Gal_anti h.2.2.2.1
  have xk := hle hx
  have gi := inv_mem hg
  have m : g * x * g⁻¹ ∈ Gal K := mul_mem (mul_mem hg xk) gi
  refine (ker _ m).1 ?_
  rw [hom _ (mul_mem hg xk) _ gi, hom _ hg _ xk, (ker _ xk).2 hx, mul_one, ← hom _ hg _ gi, mul_inv_cancel]
  exact (ker _ (one_mem _)).2 (one_mem _)

lemma chain_of_tower₂ (h : FieldTower₃ K L) : Chain K L := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => obtain ⟨d, s⟩ := s; exact ih.tail (galOver_step s)

lemma fd_of_tower (hK : Fd K) (h : FieldTower₃ K L) : Fd L := by
  induction h with
  | refl => exact hK
  | tail _ s _ => obtain ⟨d, s⟩ := s; exact s.2.1

lemma chain_le (h : Chain K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ s ih => exact ih.trans s.1

lemma disj_sup (a : K₀ ≤ K) (b : K ≤ Y) (d : LinearlyDisjointFromGalois K₀ L₀ Y) : LinearlyDisjointFromGalois K (K ⊔ L₀) Y := fun g hg => by
  obtain ⟨h, hh, x⟩ := d g (Gal_anti a hg)
  have m : h⁻¹ * g ∈ Gal K := Gal_anti b x
  exact ⟨h, mem_Gal_sup.2 ⟨by simpa using mul_mem hg (inv_mem m), hh⟩, x⟩

lemma p_ne : (p : Ol p) ≠ 0 := fun h => by
  have e : ((p : Ol p) : Ql p) = 0 := by rw [h]; rfl
  have : (p : Ql p) = 0 := by simpa using e
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast this)

lemma not_dvd_mul {a b : Ol p} {k k' : ℕ} (ha : ¬ (p : Ol p) ^ k ∣ a) (hb : ¬ (p : Ol p) ^ k' ∣ b) :
    ¬ (p : Ol p) ^ (k + k') ∣ a * b := by
  obtain ⟨c, hc⟩ := (ValuationRing.dvd_total a ((p : Ol p) ^ k)).resolve_right ha
  obtain ⟨d, hd⟩ := (ValuationRing.dvd_total b ((p : Ol p) ^ k')).resolve_right hb
  rintro ⟨e, he⟩
  have a0 : a ≠ 0 := by rintro rfl; exact pow_ne_zero k (p_ne (p := p)) (by simpa using hc)
  have b0 : b ≠ 0 := by rintro rfl; exact pow_ne_zero k' (p_ne (p := p)) (by simpa using hd)
  have z : a * b * (c * d * e - 1) = 0 := by
    linear_combination (-1) * he - e * (p : Ol p) ^ k' * hc - e * a * c * hd
  have o : c * d * e - 1 = 0 := (mul_eq_zero.1 z).resolve_left (mul_ne_zero a0 b0)
  refine ha ⟨d * e, ?_⟩
  linear_combination (-a) * o - e * d * hc

lemma hasTracePolynomialWitness_and {k k' : ℕ} {r : Rep n (Ol p)} {Φ Φ' : Rep n (Ol p) → Prop} (a : HasTracePolynomialWitness k L r Φ) (b : HasTracePolynomialWitness k' L r Φ') :
    HasTracePolynomialWitness (k + k') L r fun x => Φ x ∧ Φ' x := by
  obtain ⟨Q, q1, q2⟩ := a
  obtain ⟨Q', q1', q2'⟩ := b
  refine ⟨Q * Q', by rw [map_mul]; exact not_dvd_mul q1 q1', fun r' h c ne => ?_⟩
  rw [map_mul] at ne
  exact ⟨q2 r' h c (left_ne_zero_of_mul ne), q2' r' h c (right_ne_zero_of_mul ne)⟩

lemma hasBoundedValuationWitnesses_and {r : Rep n (Ol p)} {Φ Φ' : Fld → Rep n (Ol p) → Prop} (a : HasBoundedValuationWitnesses K r Φ) (b : HasBoundedValuationWitnesses K r Φ') :
    HasBoundedValuationWitnesses K r fun L x => Φ L x ∧ Φ' L x := by
  obtain ⟨k, Y, ay, w⟩ := a
  obtain ⟨k', Y', ay', w'⟩ := b
  have := ay.fin
  have := ay'.fin
  refine ⟨k + k', Y ⊔ Y', ⟨inferInstance, ay.le.trans le_sup_left, ay.gal.1.trans le_sup_left, fun g hg h hh =>
    mem_Gal_sup.2 ⟨ay.gal.2 g hg h (Gal_sup_le_left hh), ay'.gal.2 g hg h (Gal_sup_le_right hh)⟩⟩,
    fun L a b d => hasTracePolynomialWitness_and (w L a b (disj_mono' d le_sup_left)) (w' L a b (disj_mono' d le_sup_right))⟩

lemma near_pick {k : ℕ} {r : Rep n (Ol p)} {Φ : Rep n (Ol p) → Prop} {J : Type} {ρ : J → Rep n (Ol p)}
    (w : HasTracePolynomialWitness k L r Φ) (nr : Near k L r ρ) (h : ∀ j, IsRep (Gal L) (ρ j) ∧ Cong L (ρ j) r) : ∃ j, Φ (ρ j) := by
  obtain ⟨Q, q1, q2⟩ := w
  by_contra hn
  refine q1 (nr Q fun j => ?_)
  by_contra hj
  exact hn ⟨j, q2 _ (h j).1 (h j).2 hj⟩

lemma res_eq (x y : Ol p) : residue (Ol p) x = residue (Ol p) y ↔ ‖(x : Ql p) - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff,
    ← PadicAlgCl.valuation_coe]
  push_cast
  exact_mod_cast Iff.rfl

lemma red_ker (hK : Fd K) {r : Rep n (Ol p)} (hr : IsRep (Gal K) r) : ∃ M, IsAvoidField K M ∧ ∀ g ∈ Gal M, red r g = 1 := by
  have : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
  have := fd_of hK
  have r1 : r 1 = 1 := by
    have h := hr.1 1 (one_mem _) 1 (one_mem _)
    simpa using h
  let B : Set (Matrix (Fin n) (Fin n) (Ql p)) := {A | ∀ a b, ‖A a b - (1 : Matrix (Fin n) (Fin n) (Ql p)) a b‖ < 1}
  have oB : IsOpen B := by
    have e : B = ⋂ a, ⋂ b, {A : Matrix (Fin n) (Fin n) (Ql p) | ‖A a b - (1 : Matrix (Fin n) (Fin n) (Ql p)) a b‖ < 1} := by
      ext A; simp [B]
    rw [e]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      isOpen_lt ((continuous_id.matrix_elem a b).sub continuous_const).norm continuous_const
  have o := hr.2.isOpen_inter_preimage (IntermediateField.fixingSubgroup_isOpen K) oB
  have m1 : (1 : G) ∈ (Gal K : Set G) ∩ (fun g => ((gen r g).val : Matrix (Fin n) (Fin n) (Ql p))) ⁻¹' B := by
    refine ⟨one_mem _, fun a b => ?_⟩
    simp [gen, r1]
  obtain ⟨E, fE, -, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ Qb _).1 (o.mem_nhds m1)
  obtain ⟨M, a, b, c⟩ := closure_ex (K ⊔ E) inferInstance
  refine ⟨M, isAvoidField_of_normal a (le_sup_left.trans b) c, fun g hg => ?_⟩
  have gE : g ∈ (E.fixingSubgroup : Set G) := Gal_anti (le_sup_right.trans b) hg
  have hb := (hE gE).2
  refine Units.ext (Matrix.ext fun i j => ?_)
  have e : (residue (Ol p)) ((r g).val i j) = residue (Ol p) ((1 : Matrix (Fin n) (Fin n) (Ol p)) i j) := by
    rw [res_eq]
    have := hb i j
    by_cases ij : i = j <;> simpa [gen, Matrix.one_apply, ij] using this
  by_cases ij : i = j <;> simpa [red, Matrix.one_apply, ij] using e

lemma wt_bound [NumberField K] {ι : Ql p ≃+* ℂ} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {π : Cusp K (Fin n)}
    (h : Aut K ι e μ r π) : ∃ C : ℤ, ∀ j, ∀ x ∈ μ j, ∀ y ∈ μ j, |x - y| ≤ C := by
  have hS : (⋃ τ : K →+* ℂ, {z | z ∈ π.inf τ}).Finite := Set.finite_iUnion fun τ => (π.inf τ).finite_toSet
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 hS.isBounded
  refine ⟨⌈2 * B⌉, fun j x hx y hy => ?_⟩
  have m : ∀ x ∈ μ j, (e : ℂ) / 2 - (x : ℂ) ∈ π.inf (rsC K (ι.toRingHom.comp j)) := fun x hx => by
    rw [h.inf j]; exact Multiset.mem_map_of_mem (fun a : ℤ => (e : ℂ) / 2 - (a : ℂ)) hx
  have bx := hB _ (Set.mem_iUnion.2 ⟨_, m x hx⟩)
  have by' := hB _ (Set.mem_iUnion.2 ⟨_, m y hy⟩)
  have t : ‖((x - y : ℤ) : ℂ)‖ ≤ 2 * B := by
    have e1 : ((x - y : ℤ) : ℂ) = ((e : ℂ) / 2 - (y : ℂ)) - ((e : ℂ) / 2 - (x : ℂ)) := by push_cast; ring
    rw [e1]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [Complex.norm_intCast] at t
  have u : ((|x - y| : ℤ) : ℝ) ≤ (⌈2 * B⌉ : ℝ) := by
    rw [Int.cast_abs]; exact t.trans (Int.le_ceil _)
  exact_mod_cast u

end FieldAndWeightBounds
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
def NonTor {F : Type} [Field F] {m : ℕ} (x : Matrix (Fin m) (Fin m) F) : Prop := ∀ k : ℕ, 0 < k → ∀ c : F, x ^ k ≠ c • 1
def VanishingPolynomials {F ι : Type} [Field F] (S : Set (Matrix ι ι F)) : Set (MvPolynomial (ι × ι) F) :=
  {f | ∀ x ∈ S, MvPolynomial.eval (fun q => x q.1 q.2) f = 0}
def rightDirectionalDeriv {F ι : Type} [Field F] [Fintype ι] (X : Matrix ι ι F) (f : MvPolynomial (ι × ι) F) : MvPolynomial (ι × ι) F :=
  ∑ q : ι × ι, (∑ k, MvPolynomial.X (q.1, k) * MvPolynomial.C (X k q.2)) * MvPolynomial.pderiv q f
def ZariskiLieAlgebra {F ι : Type} [Field F] [Fintype ι] (S : Set (Matrix ι ι F)) : Set (Matrix ι ι F) :=
  {X | ∀ f ∈ VanishingPolynomials S, rightDirectionalDeriv X f ∈ VanishingPolynomials S}
def ZariskiLieAlgebraProperties : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [Fintype ι] [DecidableEq ι] (H : Subgroup (GL ι F)),
  let S : Set (Matrix ι ι F) := (fun g : GL ι F => g.val) '' H
  (0 ∈ ZariskiLieAlgebra S ∧ ∀ X ∈ ZariskiLieAlgebra S, ∀ Y ∈ ZariskiLieAlgebra S, ∀ c : F, X + Y ∈ ZariskiLieAlgebra S ∧ c • X ∈ ZariskiLieAlgebra S ∧ X * Y - Y * X ∈ ZariskiLieAlgebra S) ∧
  (∀ g : GL ι F, (∀ h ∈ H, g * h * g⁻¹ ∈ H ∧ g⁻¹ * h * g ∈ H) → ∀ X ∈ ZariskiLieAlgebra S, g.val * X * g⁻¹.val ∈ ZariskiLieAlgebra S) ∧
  (∀ X ∈ ZariskiLieAlgebra S, X ∈ Submodule.span F S) ∧
  (∀ X ∈ ZariskiLieAlgebra S, X * X = 0 → ∀ f ∈ VanishingPolynomials S, MvPolynomial.eval (fun q => (1 + X) q.1 q.2) f = 0) ∧
  ∀ x y : Matrix ι ι F, (∀ f ∈ VanishingPolynomials S, MvPolynomial.eval (fun q => x q.1 q.2) f = 0) →
    (∀ f ∈ VanishingPolynomials S, MvPolynomial.eval (fun q => y q.1 q.2) f = 0) →
    ∀ f ∈ VanishingPolynomials S, MvPolynomial.eval (fun q => (x * y) q.1 q.2) f = 0
def LogarithmInZariskiLieAlgebra : Prop := ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (m n : ℕ) (H : Subgroup (GL (Fin m ⊕ Fin n) F))
  (h : GL (Fin m ⊕ Fin n) F), h ∈ H → h.val.toBlocks₁₂ = 0 → h.val.toBlocks₂₁ = 0 → NonTor h.val.toBlocks₁₁ →
  ∃ X ∈ ZariskiLieAlgebra ((fun g : GL (Fin m ⊕ Fin n) F => g.val) '' H), X.toBlocks₁₂ = 0 ∧ X.toBlocks₂₁ = 0 ∧
    ∀ c : F, X.toBlocks₁₁ ≠ c • 1
def JDb : Prop := ∀ (p m : ℕ) [Fact p.Prime] (N N' : Fld) (A : Rep m (Ol p)), 2 ≤ m → FiniteDimensional ℚ N →
  FiniteDimensional ℚ N' → IsRep (Gal N) A → AdIrr (Gal N) (gen A) → Scal (Gal N) A →
  ∃ g ∈ CyclotomicTowerGalois p (N ⊔ N'), NonTor (gen A g).val
def JDc : Prop := ZariskiLieAlgebraProperties → LogarithmInZariskiLieAlgebra → JDb → JointDensityDichotomy

def BNc : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (Γ : Type) [Group Γ] (r r' : Γ →* GL (Fin n) k),
  (∀ V : Submodule k (Fin n → k), (∀ g, ∀ v ∈ V, (r g).val *ᵥ v ∈ V) →
    ∃ V' : Submodule k (Fin n → k), (∀ g, ∀ v ∈ V', (r g).val *ᵥ v ∈ V') ∧ IsCompl V V') →
  (∀ V : Submodule k (Fin n → k), (∀ g, ∀ v ∈ V, (r' g).val *ᵥ v ∈ V) →
    ∃ V' : Submodule k (Fin n → k), (∀ g, ∀ v ∈ V', (r' g).val *ᵥ v ∈ V') ∧ IsCompl V V') →
  (∀ g, (r g).val.charpoly = (r' g).val.charpoly) → ∃ X : GL (Fin n) k, ∀ g, r' g = X * r g * X⁻¹
def PairingNormalForm {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k) (X : Matrix (Fin n) (Fin n) k) : Prop :=
  ∃ U U' Z : Submodule k (Fin n → k), (∀ V ∈ [U, U', Z], ∀ g, ∀ v ∈ V, (r g).val *ᵥ v ∈ V) ∧ U ⊔ U' ⊔ Z = ⊤ ∧
    (∀ x ∈ U, ∀ y ∈ U ⊔ Z, x ⬝ᵥ X *ᵥ y = 0) ∧ (∀ x ∈ U', ∀ y ∈ U' ⊔ Z, x ⬝ᵥ X *ᵥ y = 0) ∧
    (∀ V ≤ U, (∀ g, ∀ v ∈ V, (r g).val *ᵥ v ∈ V) → ∃ V' ≤ U, (∀ g, ∀ v ∈ V', (r g).val *ᵥ v ∈ V') ∧ V ⊓ V' = ⊥ ∧ V ⊔ V' = U) ∧
    ∀ V ≤ Z, (∀ g, ∀ v ∈ V, (r g).val *ᵥ v ∈ V) → (∀ x ∈ V, ∀ y ∈ V, x ⬝ᵥ X *ᵥ y = 0) → V = ⊥
def NFu : Prop := BNc → ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (Γ : Type) [Group Γ] (θ : Γ →* Γ) (χ : Γ → k)
  (r r' : Γ →* GL (Fin n) k) (X X' : GL (Fin n) k), (∀ g, θ (θ g) = g) → X.valᵀ = X.val → X'.valᵀ = X'.val →
  (∀ g, χ g • ((r g).valᵀ * X.val * (r (θ g)).val) = X.val) → (∀ g, χ g • ((r' g).valᵀ * X'.val * (r' (θ g)).val) = X'.val) →
  PairingNormalForm r X.val → PairingNormalForm r' X'.val → (∀ g, (r g).val.charpoly = (r' g).val.charpoly) →
  ∃ Y : GL (Fin n) k, (∀ g, r' g = Y * r g * Y⁻¹) ∧ Y.valᵀ * X'.val * Y.val = X.val
def NFe : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (e : ℤ) (c : G) (R : Rep n (Ol p)), Fd K → GreenbergWilesCohomology.Conj c →
  IsRep (Gal K) R → IsSymmetricallyPolarised K e R → ∃ (S : Rep n (Ol p)) (X : GL (Fin n) (Ol p)) (s : Gal K →* GL (Fin n) (kl p)),
    IsRep (Gal K) S ∧ Iso (Gal K) (gen R) (gen S) ∧ IsSymmetricUnimodularPairing K e c S X ∧ (∀ g : Gal K, s g = red S g) ∧
    PairingNormalForm s (X.val.map (residue (Ol p)))
def SSe : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (R : Rep n (Ol p)), FiniteDimensional ℚ K → IsRep (Gal K) R →
  ∃ S : Rep n (Ol p), IsRep (Gal K) S ∧ Iso (Gal K) (gen R) (gen S) ∧
    ∀ V : Submodule (kl p) (Fin n → kl p), (∀ g ∈ Gal K, ∀ v ∈ V, (red S g).val *ᵥ v ∈ V) →
      ∃ V' : Submodule (kl p) (Fin n → kl p), (∀ g ∈ Gal K, ∀ v ∈ V', (red S g).val *ᵥ v ∈ V') ∧ IsCompl V V'
def SSa : Prop := (BNc → SSe → LatticesWithEqualReductions False) ∧ (BNc → NFu → NFe → LatticesWithEqualReductions True)
end DeRhamReciprocity
end
end
section

noncomputable section
namespace DeRhamReciprocity
namespace MatrixPolynomialDerivation
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

abbrev MatrixCoordinateRing (F ι : Type) [Field F] := MvPolynomial (ι × ι) F

def ee {A : Type} [CommRing A] [Algebra F A] (M : Matrix ι ι A) : MatrixCoordinateRing F ι →ₐ[F] A :=
  MvPolynomial.aeval fun q => M q.1 q.2

omit [Fintype ι] [DecidableEq ι] in
lemma ee_mvPolynomial_X {A : Type} [CommRing A] [Algebra F A] (M : Matrix ι ι A) (q : ι × ι) :
    ee (F := F) M (MvPolynomial.X q) = M q.1 q.2 := MvPolynomial.aeval_X _ _

omit [Fintype ι] [DecidableEq ι] in
lemma ee_mvPolynomial_C {A : Type} [CommRing A] [Algebra F A] (M : Matrix ι ι A) (c : F) :
    ee (F := F) M (MvPolynomial.C c) = algebraMap F A c := MvPolynomial.aeval_C _ _

omit [Fintype ι] [DecidableEq ι] in
lemma ee_eq_mvPolynomial_eval (x : Matrix ι ι F) (f : MatrixCoordinateRing F ι) : ee x f = MvPolynomial.eval (fun q => x q.1 q.2) f := by
  exact DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval fun q => x q.1 q.2) f

omit [Fintype ι] [DecidableEq ι] in
lemma algHom_ee_eq_ee_map {A B : Type} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B] (φ : A →ₐ[F] B)
    (N : Matrix ι ι A) (f : MatrixCoordinateRing F ι) : φ (ee N f) = ee (N.map φ) f := by
  have h : φ.comp (ee N) = ee (N.map φ) := MvPolynomial.algHom_ext fun q => by
    simp [ee_mvPolynomial_X]
  exact DFunLike.congr_fun h f

def gm : Matrix ι ι (MatrixCoordinateRing F ι) := Matrix.of fun i j => MvPolynomial.X (i, j)

def cm {A : Type} [CommRing A] [Algebra F A] (a : Matrix ι ι F) : Matrix ι ι A := a.map (algebraMap F A)

omit [DecidableEq ι] in
lemma cm_mul {A : Type} [CommRing A] [Algebra F A] (a b : Matrix ι ι F) :
    (cm (a * b) : Matrix ι ι A) = cm a * cm b := by
  simp only [cm]; exact Matrix.map_mul

omit [Fintype ι] [DecidableEq ι] in
lemma cm_self (a : Matrix ι ι F) : (cm a : Matrix ι ι F) = a := by
  ext i j; simp [cm]

lemma cm_one {A : Type} [CommRing A] [Algebra F A] : (cm (1 : Matrix ι ι F) : Matrix ι ι A) = 1 := by
  simp [cm]

def tt (a b : Matrix ι ι F) : MatrixCoordinateRing F ι →ₐ[F] MatrixCoordinateRing F ι := ee (cm a * gm * cm b)

lemma ee_tt_eq_ee_mul_mul {A : Type} [CommRing A] [Algebra F A] (M : Matrix ι ι A) (a b : Matrix ι ι F) (f : MatrixCoordinateRing F ι) :
    ee M (tt a b f) = ee (cm a * M * cm b) f := by
  have hc : ∀ c : Matrix ι ι F, (cm c : Matrix ι ι (MatrixCoordinateRing F ι)).map (ee M) = cm c := fun c => by
    ext i j
    simp only [cm, Matrix.map_apply]
    exact (ee M).commutes _
  have hg : (gm : Matrix ι ι (MatrixCoordinateRing F ι)).map (ee M) = M := by
    ext i j
    simp [gm, ee_mvPolynomial_X]
  have e1 : ∀ N : Matrix ι ι (MatrixCoordinateRing F ι), N.map (ee M) = (ee M).mapMatrix N := fun _ => rfl
  have hm : (cm a * gm * cm b : Matrix ι ι (MatrixCoordinateRing F ι)).map (ee M) = cm a * M * cm b := by
    rw [e1, map_mul, map_mul, ← e1, ← e1, ← e1, hc, hc, hg]
  rw [tt, algHom_ee_eq_ee_map, hm]

def ln (A B : Matrix ι ι F) : MatrixCoordinateRing F ι →ₐ[F] Polynomial F :=
  ee (cm A + (Polynomial.X : Polynomial F) • cm B)

omit [DecidableEq ι] in
lemma ln_X_eq_C_add_X_mul_C (A B : Matrix ι ι F) (q : ι × ι) : ln A B (MvPolynomial.X q) =
    Polynomial.C (A q.1 q.2) + Polynomial.X * Polynomial.C (B q.1 q.2) := by
  simp [ln, ee_mvPolynomial_X, cm]

lemma ln_tt_eq_ln_mul_mul (A B a b : Matrix ι ι F) (f : MatrixCoordinateRing F ι) : ln A B (tt a b f) = ln (a * A * b) (a * B * b) f := by
  rw [ln, ee_tt_eq_ee_mul_mul, ln]
  congr 2
  simp only [cm_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq ι] in
lemma eval_lineRestriction₂ (A B : Matrix ι ι F) (c : F) (f : MatrixCoordinateRing F ι) : (ln A B f).eval c = ee (A + c • B) f := by
  have h := algHom_ee_eq_ee_map (Polynomial.aeval c : Polynomial F →ₐ[F] F) (cm A + (Polynomial.X : Polynomial F) • cm B) f
  rw [Polynomial.coe_aeval_eq_eval] at h
  rw [ln, h]
  congr 2
  ext i j
  simp [cm]
  exact mul_comm _ _

lemma chain (A B : Matrix ι ι F) (f : MatrixCoordinateRing F ι) : Polynomial.derivative (ln A B f) =
    ∑ q : ι × ι, Polynomial.C (B q.1 q.2) * ln A B (MvPolynomial.pderiv q f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have : ln A B (MvPolynomial.C a) = Polynomial.C a := by
      simp [ln]
    simp [this]
  | add p r hp hr => simp [hp, hr, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h3 : ∀ q : ι × ι, ln A B (MvPolynomial.pderiv q (p * MvPolynomial.X i)) =
        ln A B p * (if i = q then 1 else 0) +
          (Polynomial.C (A i.1 i.2) + Polynomial.X * Polynomial.C (B i.1 i.2)) * ln A B (MvPolynomial.pderiv q p) := by
      intro q
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ln_X_eq_C_add_X_mul_C,
        MvPolynomial.pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    have h1 : ∑ q : ι × ι, Polynomial.C (B q.1 q.2) * (ln A B p * (if i = q then 1 else 0)) =
        Polynomial.C (B i.1 i.2) * ln A B p := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    have h2 : Polynomial.derivative (Polynomial.C (A i.1 i.2) + Polynomial.X * Polynomial.C (B i.1 i.2)) =
        Polynomial.C (B i.1 i.2) := by
      simp
    rw [map_mul, Polynomial.derivative_mul, hp, ln_X_eq_C_add_X_mul_C, h2]
    have h4 : ∑ q : ι × ι, Polynomial.C (B q.1 q.2) * ln A B (MvPolynomial.pderiv q (p * MvPolynomial.X i)) =
        Polynomial.C (B i.1 i.2) * ln A B p + ∑ q : ι × ι, Polynomial.C (B q.1 q.2) *
          ((Polynomial.C (A i.1 i.2) + Polynomial.X * Polynomial.C (B i.1 i.2)) * ln A B (MvPolynomial.pderiv q p)) := by
      simp only [h3, mul_add (Polynomial.C _) (_ * (if _ then _ else _)), Finset.sum_add_distrib]
      rw [h1]
    rw [h4, Finset.sum_mul]
    exact (add_comm _ _).trans (congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun q _ => by ring))

def dd (z V : Matrix ι ι F) (f : MatrixCoordinateRing F ι) : F := (Polynomial.derivative (ln z V f)).eval 0

lemma directionalDeriv_eq_sum_pderiv (z V : Matrix ι ι F) (f : MatrixCoordinateRing F ι) :
    dd z V f = ∑ q : ι × ι, V q.1 q.2 * ee z (MvPolynomial.pderiv q f) := by
  simp [dd, chain, Polynomial.eval_finsetSum, eval_lineRestriction₂]

lemma dd_tt_eq_dd_mul_mul (z V a b : Matrix ι ι F) (f : MatrixCoordinateRing F ι) : dd z V (tt a b f) = dd (a * z * b) (a * V * b) f := by
  rw [dd, ln_tt_eq_ln_mul_mul, dd]

lemma ee_derR_eq_sum_pderiv {A : Type} [CommRing A] [Algebra F A] (M : Matrix ι ι A) (Y : Matrix ι ι F) (f : MatrixCoordinateRing F ι) :
    ee M (rightDirectionalDeriv Y f) = ∑ q : ι × ι, (M * cm Y : Matrix ι ι A) q.1 q.2 * ee M (MvPolynomial.pderiv q f) := by
  simp [rightDirectionalDeriv, ee_mvPolynomial_X, ee_mvPolynomial_C, Matrix.mul_apply, cm]

lemma ee_derR_eq_dd (x Y : Matrix ι ι F) (f : MatrixCoordinateRing F ι) : ee x (rightDirectionalDeriv Y f) = dd x (x * Y) f := by
  rw [ee_derR_eq_sum_pderiv, directionalDeriv_eq_sum_pderiv, cm_self]

end MatrixPolynomialDerivation
end DeRhamReciprocity
end
end
section

noncomputable section
namespace DeRhamReciprocity
namespace UnipotentLieAlgebra
open MatrixPolynomialDerivation
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

lemma coef (Y : Matrix ι ι F) (q : ι × ι) : (gm * cm Y : Matrix ι ι (MatrixCoordinateRing F ι)) q.1 q.2 =
    ∑ k, MvPolynomial.X (q.1, k) * MvPolynomial.C (Y k q.2) := by
  simp [Matrix.mul_apply, gm, cm, MvPolynomial.algebraMap_eq]

def dv (Y : Matrix ι ι F) : Derivation F (MatrixCoordinateRing F ι) (MatrixCoordinateRing F ι) :=
  ∑ q : ι × ι, (gm * cm Y : Matrix ι ι (MatrixCoordinateRing F ι)) q.1 q.2 • MvPolynomial.pderiv q

lemma invariantDerivation_eq_rightDirectionalDeriv (Y : Matrix ι ι F) (f : MatrixCoordinateRing F ι) : dv Y f = rightDirectionalDeriv Y f := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := F) (A := MatrixCoordinateRing F ι) (M := MatrixCoordinateRing F ι))
    (fun q : ι × ι => (gm * cm Y : Matrix ι ι (MatrixCoordinateRing F ι)) q.1 q.2 • MvPolynomial.pderiv q) Finset.univ) f
  simp only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply, smul_eq_mul] at h
  rw [dv, h, rightDirectionalDeriv]
  exact Finset.sum_congr rfl fun q _ => by rw [coef]

lemma invariantDerivation_X₂ (Y : Matrix ι ι F) (q : ι × ι) :
    dv Y (MvPolynomial.X q) = (gm * cm Y : Matrix ι ι (MatrixCoordinateRing F ι)) q.1 q.2 := by
  rw [invariantDerivation_eq_rightDirectionalDeriv, rightDirectionalDeriv, Finset.sum_eq_single q]
  · simp [coef]
  · intro b _ hb; simp [MvPolynomial.pderiv_X, Pi.single_apply, Ne.symm hb]
  · simp

lemma dv_gm_mul_cm_entry (Y N : Matrix ι ι F) (i j : ι) : dv Y ((gm * cm N : Matrix ι ι (MatrixCoordinateRing F ι)) i j) =
    (gm * cm (Y * N) : Matrix ι ι (MatrixCoordinateRing F ι)) i j := by
  rw [cm_mul, ← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h0 : dv Y ((cm N : Matrix ι ι (MatrixCoordinateRing F ι)) k j) = 0 := by
    simp [cm]
  have h1 : dv Y ((gm : Matrix ι ι (MatrixCoordinateRing F ι)) i k) = (gm * cm Y : Matrix ι ι (MatrixCoordinateRing F ι)) i k := invariantDerivation_X₂ Y (i, k)
  rw [Derivation.leibniz, h0, h1]
  simp [mul_comm]

lemma dv_commutator_eq_lie (Y Z : Matrix ι ι F) : dv (Y * Z - Z * Y) = ⁅dv Y, dv Z⁆ := by
  refine MvPolynomial.derivation_ext fun q => ?_
  have hs : (cm (Y * Z - Z * Y) : Matrix ι ι (MatrixCoordinateRing F ι)) = cm (Y * Z) - cm (Z * Y) := by
    ext i j; simp only [cm, Matrix.map_apply, Matrix.sub_apply, map_sub]
  rw [Derivation.commutator_apply, invariantDerivation_X₂, invariantDerivation_X₂, invariantDerivation_X₂, dv_gm_mul_cm_entry, dv_gm_mul_cm_entry, hs, Matrix.mul_sub]
  rfl

lemma invariantDerivation_add₂ (Y Z : Matrix ι ι F) : dv (Y + Z) = dv Y + dv Z := by
  refine MvPolynomial.derivation_ext fun q => ?_
  have hs : (cm (Y + Z) : Matrix ι ι (MatrixCoordinateRing F ι)) = cm Y + cm Z := by
    ext i j; simp [cm]
  rw [Derivation.add_apply, invariantDerivation_X₂, invariantDerivation_X₂, invariantDerivation_X₂, hs, Matrix.mul_add]
  rfl

lemma invariantDerivation_smul (c : F) (Y : Matrix ι ι F) : dv (c • Y) = c • dv Y := by
  refine MvPolynomial.derivation_ext fun q => ?_
  have hs : (cm (c • Y) : Matrix ι ι (MatrixCoordinateRing F ι)) = c • cm Y := by
    ext i j; simp [cm, MvPolynomial.smul_eq_C_mul, MvPolynomial.algebraMap_eq]
  rw [Derivation.smul_apply, invariantDerivation_X₂, invariantDerivation_X₂, hs, Matrix.mul_smul]
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma van_iff {S : Set (Matrix ι ι F)} {f : MatrixCoordinateRing F ι} : f ∈ VanishingPolynomials S ↔ ∀ x ∈ S, ee x f = 0 := by
  simp only [VanishingPolynomials, Set.mem_ofPred_eq, ee_eq_mvPolynomial_eval]

lemma lie_zero {S : Set (Matrix ι ι F)} : (0 : Matrix ι ι F) ∈ ZariskiLieAlgebra S := by
  intro f _
  have : rightDirectionalDeriv (0 : Matrix ι ι F) f = 0 := by simp [rightDirectionalDeriv]
  rw [this, van_iff]
  simp

lemma lie_add {S : Set (Matrix ι ι F)} {Y Z : Matrix ι ι F} (hY : Y ∈ ZariskiLieAlgebra S) (hZ : Z ∈ ZariskiLieAlgebra S) :
    Y + Z ∈ ZariskiLieAlgebra S := by
  intro f hf
  rw [← invariantDerivation_eq_rightDirectionalDeriv, invariantDerivation_add₂, van_iff]
  intro x hx
  rw [Derivation.add_apply, map_add, invariantDerivation_eq_rightDirectionalDeriv, invariantDerivation_eq_rightDirectionalDeriv, van_iff.1 (hY f hf) x hx, van_iff.1 (hZ f hf) x hx, add_zero]

lemma lie_smul {S : Set (Matrix ι ι F)} (c : F) {Y : Matrix ι ι F} (hY : Y ∈ ZariskiLieAlgebra S) : c • Y ∈ ZariskiLieAlgebra S := by
  intro f hf
  rw [← invariantDerivation_eq_rightDirectionalDeriv, invariantDerivation_smul, van_iff]
  intro x hx
  rw [Derivation.smul_apply, map_smul, invariantDerivation_eq_rightDirectionalDeriv, van_iff.1 (hY f hf) x hx, smul_zero]

lemma commutator_mem_zariskiLieAlgebra {S : Set (Matrix ι ι F)} {Y Z : Matrix ι ι F} (hY : Y ∈ ZariskiLieAlgebra S) (hZ : Z ∈ ZariskiLieAlgebra S) :
    Y * Z - Z * Y ∈ ZariskiLieAlgebra S := by
  intro f hf
  rw [← invariantDerivation_eq_rightDirectionalDeriv, dv_commutator_eq_lie, van_iff]
  intro x hx
  rw [Derivation.commutator_apply, map_sub, invariantDerivation_eq_rightDirectionalDeriv, invariantDerivation_eq_rightDirectionalDeriv, invariantDerivation_eq_rightDirectionalDeriv, invariantDerivation_eq_rightDirectionalDeriv,
    van_iff.1 (hY _ (hZ f hf)) x hx, van_iff.1 (hZ _ (hY f hf)) x hx, sub_zero]

lemma conj_id {g gi : Matrix ι ι F} (h1 : g * gi = 1) (Y x : Matrix ι ι F) (f : MatrixCoordinateRing F ι) :
    ee x (rightDirectionalDeriv (g * Y * gi) f) = ee (gi * x * g) (rightDirectionalDeriv Y (tt g gi f)) := by
  rw [ee_derR_eq_dd, ee_derR_eq_dd, dd_tt_eq_dd_mul_mul]
  have e1 : g * (gi * x * g) * gi = x := by
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  have e2 : g * (gi * x * g * Y) * gi = x * (g * Y * gi) := by
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [e1, e2]

lemma tt_van {S : Set (Matrix ι ι F)} {a b : Matrix ι ι F} (h : ∀ x ∈ S, a * x * b ∈ S) {f : MatrixCoordinateRing F ι}
    (hf : f ∈ VanishingPolynomials S) : tt a b f ∈ VanishingPolynomials S := by
  rw [van_iff]
  intro x hx
  rw [ee_tt_eq_ee_mul_mul, cm_self, cm_self]
  exact van_iff.1 hf _ (h x hx)

lemma lie_conj {S : Set (Matrix ι ι F)} {g gi : Matrix ι ι F} (h1 : g * gi = 1) (hS : ∀ x ∈ S, g * x * gi ∈ S)
    (hS' : ∀ x ∈ S, gi * x * g ∈ S) {Y : Matrix ι ι F} (hY : Y ∈ ZariskiLieAlgebra S) : g * Y * gi ∈ ZariskiLieAlgebra S := by
  intro f hf
  rw [van_iff]
  intro x hx
  rw [conj_id h1]
  exact van_iff.1 (hY _ (tt_van hS hf)) _ (hS' x hx)

lemma phi_sum (φ : Module.Dual F (Matrix ι ι F)) (x : Matrix ι ι F) :
    φ x = ∑ q : ι × ι, φ (Matrix.single q.1 q.2 1) * x q.1 q.2 := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single x]
  rw [Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : Matrix.single i j (x i j) = x i j • Matrix.single i j (1 : F) := by
    simp [Matrix.smul_single]
  rw [this, map_smul, smul_eq_mul, mul_comm]

lemma lie_span {S : Set (Matrix ι ι F)} (h1 : (1 : Matrix ι ι F) ∈ S) {Y : Matrix ι ι F} (hY : Y ∈ ZariskiLieAlgebra S) :
    Y ∈ Submodule.span F S := by
  by_contra hn
  obtain ⟨φ, hφ, hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hv : ∀ x ∈ S, φ x = 0 := fun x hx => by
    have := Submodule.mem_map_of_mem (f := φ) (Submodule.subset_span hx)
    rw [hm] at this
    simpa using this
  let f : MatrixCoordinateRing F ι := ∑ q : ι × ι, MvPolynomial.C (φ (Matrix.single q.1 q.2 1)) * MvPolynomial.X q
  have hee : ∀ x : Matrix ι ι F, ee x f = φ x := fun x => by
    rw [phi_sum φ x]
    simp [f, ee_mvPolynomial_X, ee_mvPolynomial_C]
  have hpd : ∀ q : ι × ι, MvPolynomial.pderiv q f = MvPolynomial.C (φ (Matrix.single q.1 q.2 1)) := fun q => by
    simp [f, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_apply]
  have hf : f ∈ VanishingPolynomials S := van_iff.2 fun x hx => by rw [hee, hv x hx]
  have h2 := van_iff.1 (hY f hf) 1 h1
  rw [ee_derR_eq_sum_pderiv, cm_self] at h2
  apply hφ
  rw [phi_sum φ Y, ← h2]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hpd, ee_mvPolynomial_C, Matrix.one_mul, mul_comm]
  rfl

lemma derivative_ln_of_sq_zero {Y : Matrix ι ι F} (hYY : Y * Y = 0) (f : MatrixCoordinateRing F ι) :
    Polynomial.derivative (ln 1 Y f) = ln 1 Y (rightDirectionalDeriv Y f) := by
  have h : ln 1 Y (rightDirectionalDeriv Y f) = ∑ q : ι × ι, ((cm (1 : Matrix ι ι F) + (Polynomial.X : Polynomial F) • cm Y) * cm Y : Matrix ι ι (Polynomial F)) q.1 q.2 *
      ln 1 Y (MvPolynomial.pderiv q f) := ee_derR_eq_sum_pderiv _ Y f
  have h0 : (cm (0 : Matrix ι ι F) : Matrix ι ι (Polynomial F)) = 0 := by
    ext i j; simp [cm]
  rw [chain, h, Matrix.add_mul, cm_one, Matrix.one_mul, Matrix.smul_mul, ← cm_mul, hYY, h0, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [cm]

lemma lineRestriction_eq_zero_of_natDegree {S : Set (Matrix ι ι F)} (h1 : (1 : Matrix ι ι F) ∈ S) {Y : Matrix ι ι F} {f : MatrixCoordinateRing F ι}
    (hf : f ∈ VanishingPolynomials S) (h : (ln 1 Y f).natDegree = 0) : ln 1 Y f = 0 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.coeff_zero_eq_eval_zero, eval_lineRestriction₂]
  simp [van_iff.1 hf 1 h1]

lemma ln_eq_zero_of_mem_vanI_of_sq_zero [CharZero F] {S : Set (Matrix ι ι F)} (h1 : (1 : Matrix ι ι F) ∈ S) {Y : Matrix ι ι F}
    (hY : Y ∈ ZariskiLieAlgebra S) (hYY : Y * Y = 0) (n : ℕ) : ∀ f ∈ VanishingPolynomials S, (ln 1 Y f).natDegree ≤ n → ln 1 Y f = 0 := by
  induction n with
  | zero => exact fun f hf h => lineRestriction_eq_zero_of_natDegree h1 hf (Nat.le_zero.1 h)
  | succ n ih =>
    intro f hf h
    have h2 : ln 1 Y (rightDirectionalDeriv Y f) = 0 := ih _ (hY f hf) (by
      rw [← derivative_ln_of_sq_zero hYY]
      exact (Polynomial.natDegree_derivative_le _).trans (by omega))
    rw [← derivative_ln_of_sq_zero hYY] at h2
    exact lineRestriction_eq_zero_of_natDegree h1 hf (Polynomial.derivative_eq_zero.1 h2)

lemma lie_unip [CharZero F] {S : Set (Matrix ι ι F)} (h1 : (1 : Matrix ι ι F) ∈ S) {Y : Matrix ι ι F}
    (hY : Y ∈ ZariskiLieAlgebra S) (hYY : Y * Y = 0) {f : MatrixCoordinateRing F ι} (hf : f ∈ VanishingPolynomials S) : ee (1 + Y) f = 0 := by
  have h := eval_lineRestriction₂ 1 Y 1 f
  rw [ln_eq_zero_of_mem_vanI_of_sq_zero h1 hY hYY _ f hf le_rfl, one_smul] at h
  simpa using h.symm

lemma van_mul {S : Set (Matrix ι ι F)} (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) {x y : Matrix ι ι F}
    (hx : ∀ f ∈ VanishingPolynomials S, ee x f = 0) (hy : ∀ f ∈ VanishingPolynomials S, ee y f = 0) {f : MatrixCoordinateRing F ι} (hf : f ∈ VanishingPolynomials S) :
    ee (x * y) f = 0 := by
  have s1 : ∀ h ∈ S, ee (h * y) f = 0 := fun h hh => by
    have := hy (tt h 1 f) (tt_van (fun h' hh' => by simpa using hm h hh h' hh') hf)
    rwa [ee_tt_eq_ee_mul_mul, cm_self, cm_self, Matrix.mul_one] at this
  have := hx (tt 1 y f) (van_iff.2 fun h hh => by
    rw [ee_tt_eq_ee_mul_mul, cm_self, cm_self, Matrix.one_mul]; exact s1 h hh)
  rwa [ee_tt_eq_ee_mul_mul, cm_self, cm_self, Matrix.one_mul] at this

end UnipotentLieAlgebra
end DeRhamReciprocity
end
end
section

noncomputable section
namespace DeRhamReciprocity
open MatrixPolynomialDerivation UnipotentLieAlgebra

theorem zariskiLieAlgebraProperties_holds : ZariskiLieAlgebraProperties := by
  intro F ι _ _ _ _ H S
  have h1 : (1 : Matrix ι ι F) ∈ S := ⟨1, H.one_mem, rfl⟩
  have hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b, H.mul_mem ha hb, rfl⟩
  refine ⟨⟨lie_zero, fun X hX Y hY c => ⟨lie_add hX hY, lie_smul c hX, commutator_mem_zariskiLieAlgebra hX hY⟩⟩, ?_,
    fun X hX => lie_span h1 hX, ?_, ?_⟩
  · intro g hg X hX
    refine lie_conj (gi := g⁻¹.val) (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) ?_ ?_ hX
    · rintro _ ⟨h, hh, rfl⟩
      exact ⟨g * h * g⁻¹, (hg h hh).1, rfl⟩
    · rintro _ ⟨h, hh, rfl⟩
      exact ⟨g⁻¹ * h * g, (hg h hh).2, rfl⟩
  · intro X hX hXX f hf
    rw [← ee_eq_mvPolynomial_eval]
    exact lie_unip h1 hX hXX hf
  · intro x y hx hy f hf
    rw [← ee_eq_mvPolynomial_eval]
    exact van_mul hm (fun f hf => by rw [ee_eq_mvPolynomial_eval]; exact hx f hf) (fun f hf => by rw [ee_eq_mvPolynomial_eval]; exact hy f hf) hf

end DeRhamReciprocity

end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.AlgebraicLieAlgebraParts

def rT {F ι : Type} [Field F] [Fintype ι] (h : Matrix ι ι F) :
    MvPolynomial (ι × ι) F →ₐ[F] MvPolynomial (ι × ι) F :=
  MvPolynomial.aeval fun q => ∑ k, MvPolynomial.X (q.1, k) * MvPolynomial.C (h k q.2)

def IsPolynomialInRightTranslation {F ι : Type} [Field F] [Fintype ι] (h X : Matrix ι ι F) : Prop :=
  ∀ f, ∃ p : Polynomial F, rightDirectionalDeriv X f = Polynomial.aeval (rT h).toLinearMap p f

def SemisimplePartLogarithm : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
  (h : Matrix ι ι F), IsUnit h → ∀ l : Additive Fˣ →+ F, ∃ X ∈ Algebra.adjoin F {h}, IsPolynomialInRightTranslation h X ∧
    ∀ (a : Fˣ) (v : ι → F) (N : ℕ), ((h - (a : F) • 1) ^ N) *ᵥ v = 0 → X *ᵥ v = l (Additive.ofMul a) • v

def UnipotentPartLogarithm : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
  (h : Matrix ι ι F), IsUnit h → ∃ X ∈ Algebra.adjoin F {h}, IsPolynomialInRightTranslation h X ∧ IsNilpotent X ∧
    ∀ (a : F) (v : ι → F), ((h - a • 1) ^ 2) *ᵥ v = 0 → (h - a • 1) *ᵥ v ≠ 0 → X *ᵥ v ≠ 0

def EigenvalueRatioNotRootOfUnity : Prop := ∀ (F : Type) [Field F] [IsAlgClosed F] (m : ℕ) (A : Matrix (Fin m) (Fin m) F), IsUnit A →
  (∀ (a : F) (v : Fin m → F), ((A - a • 1) ^ 2) *ᵥ v = 0 → (A - a • 1) *ᵥ v = 0) → NonTor A →
  ∃ (a b : Fˣ) (v w : Fin m → F), v ≠ 0 ∧ w ≠ 0 ∧ A *ᵥ v = (a : F) • v ∧ A *ᵥ w = (b : F) • w ∧
    ∀ k : ℕ, 0 < k → (a / b) ^ k ≠ 1

def AdditiveMapDetectsInfiniteOrder : Prop := ∀ (F : Type) [Field F] [CharZero F] (z : Fˣ), (∀ k : ℕ, 0 < k → z ^ k ≠ 1) →
  ∃ l : Additive Fˣ →+ F, l (Additive.ofMul z) ≠ 0

end DeRhamReciprocity.AlgebraicLieAlgebraParts
end
end
section

noncomputable section
namespace DeRhamReciprocity.AlgebraicLieAlgebraParts
namespace IntegerPowerInjectivity

theorem zpow_inj {F : Type} [Field F] (z : Fˣ) (hz : ∀ k : ℕ, 0 < k → z ^ k ≠ 1) :
    Function.Injective (zmultiplesHom (Additive Fˣ) (Additive.ofMul z)) := by
  rw [injective_iff_map_eq_zero]
  intro n hn
  simp only [zmultiplesHom_apply] at hn
  have h1 : z ^ n = 1 := by
    have := congrArg Additive.toMul hn
    simpa using this
  by_contra hne
  have hk : 0 < n.natAbs := Int.natAbs_pos.mpr hne
  apply hz n.natAbs hk
  rcases Int.natAbs_eq n with h | h
  · rw [h] at h1; simpa using h1
  · rw [h] at h1; simpa using h1

end IntegerPowerInjectivity

theorem additiveMapDetectsInfiniteOrder_holds : AdditiveMapDetectsInfiniteOrder := by
  intro F _ _ z hz
  let _ : DivisibleBy F ℤ :=
    { div := fun a n => a / (n : F)
      div_zero := fun a => by simp
      div_cancel := fun {n} a hn => by
        rw [zsmul_eq_mul]
        have : (n : F) ≠ 0 := Int.cast_ne_zero.mpr hn
        field_simp }
  obtain ⟨l, hl⟩ := (Module.Baer.of_divisible F).extension_property_addMonoidHom
    (zmultiplesHom (Additive Fˣ) (Additive.ofMul z)) (IntegerPowerInjectivity.zpow_inj z hz) (Int.castAddHom F)
  refine ⟨l, ?_⟩
  have := congrArg (fun g : ℤ →+ F => g 1) hl
  simp only [AddMonoidHom.comp_apply, zmultiplesHom_apply, one_smul, Int.coe_castAddHom,
    Int.cast_one] at this
  rw [this]; exact one_ne_zero

end DeRhamReciprocity.AlgebraicLieAlgebraParts
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.AlgebraicLieAlgebraParts
namespace GeneralizedEigenspaceReduction

theorem gen_to_eig {F : Type} [Field F] {m : ℕ} (A : Matrix (Fin m) (Fin m) F) (a : F)
    (hd : ∀ (v : Fin m → F), ((A - a • 1) ^ 2) *ᵥ v = 0 → (A - a • 1) *ᵥ v = 0) :
    ∀ (k : ℕ) (v : Fin m → F), ((A - a • 1) ^ (k + 1)) *ᵥ v = 0 → (A - a • 1) *ᵥ v = 0 := by
  intro k
  induction k with
  | zero => intro v hv; simpa using hv
  | succ k ih =>
    intro v hv
    apply ih
    have h2 := hd ((A - a • 1) ^ k *ᵥ v)
      (by rw [Matrix.mulVec_mulVec, ← pow_add, show 2 + k = k + 1 + 1 by omega]; exact hv)
    rwa [Matrix.mulVec_mulVec, ← pow_succ'] at h2

theorem lin_pow {F : Type} [Field F] {m : ℕ} (A : Matrix (Fin m) (Fin m) F) (a : F) (k : ℕ)
    (v : Fin m → F) :
    ((Matrix.toLin' A - a • (1 : Module.End F (Fin m → F))) ^ k) v = ((A - a • 1) ^ k) *ᵥ v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', ← Matrix.mulVec_mulVec]
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Matrix.toLin'_apply,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem eig_top {F : Type} [Field F] [IsAlgClosed F] {m : ℕ} (A : Matrix (Fin m) (Fin m) F)
    (hd : ∀ (a : F) (v : Fin m → F), ((A - a • 1) ^ 2) *ᵥ v = 0 → (A - a • 1) *ᵥ v = 0) :
    ⨆ a, Module.End.eigenspace (Matrix.toLin' A) a = ⊤ := by
  rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (Matrix.toLin' A)]
  refine iSup_mono fun a => ?_
  intro v hv
  rw [Module.End.mem_maxGenEigenspace] at hv
  obtain ⟨k, hk⟩ := hv
  rw [Module.End.mem_eigenspace_iff]
  have h1 : (A - a • 1) *ᵥ v = 0 := by
    cases k with
    | zero => simp at hk; simp [hk]
    | succ k => rw [lin_pow] at hk; exact gen_to_eig A a (hd a) k v hk
  rw [Matrix.toLin'_apply]
  rw [Matrix.sub_mulVec, sub_eq_zero] at h1
  rw [h1, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem mulVec_pow_eig {F : Type} [Field F] {m : ℕ} (A : Matrix (Fin m) (Fin m) F) (e : F)
    (v : Fin m → F) (h : A *ᵥ v = e • v) (n : ℕ) : (A ^ n) *ᵥ v = e ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

end GeneralizedEigenspaceReduction

open GeneralizedEigenspaceReduction in
theorem eigenvalueRatioNotRootOfUnity_holds : EigenvalueRatioNotRootOfUnity := by
  intro F _ _ m A hA hd hnt
  classical
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact (hnt 1 one_pos 0 (by ext i; exact i.elim0)).elim
  by_contra hcon
  push Not at hcon
  have hne : ∀ {e : F} {v : Fin m → F}, v ≠ 0 → A *ᵥ v = e • v → e ≠ 0 := by
    intro e v hv hAv he
    subst he
    apply hv
    obtain ⟨B, hB⟩ := hA.exists_left_inv
    rw [zero_smul] at hAv
    calc v = (B * A) *ᵥ v := by rw [hB, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero]
  have hev : ∀ {e : F} {v : Fin m → F}, Module.End.HasEigenvector (Matrix.toLin' A) e v → A *ᵥ v = e • v := by
    intro e v hv
    rw [← Matrix.toLin'_apply]; exact hv.apply_eq_smul
  have hc : ∀ a b : F, Module.End.HasEigenvalue (Matrix.toLin' A) a → Module.End.HasEigenvalue (Matrix.toLin' A) b →
      ∃ k : ℕ, 0 < k ∧ (a / b) ^ k = 1 := by
    intro a b ha hb
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    obtain ⟨w, hw⟩ := hb.exists_hasEigenvector
    obtain ⟨k, hk, hk1⟩ := hcon (Units.mk0 a (hne hv.2 (hev hv))) (Units.mk0 b (hne hw.2 (hev hw)))
      v w hv.2 hw.2 (hev hv) (hev hw)
    refine ⟨k, hk, ?_⟩
    have h := congrArg Units.val hk1
    simpa [Units.val_div_eq_div_val] using h
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨a0, ha0⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  have hfin := Module.End.finite_hasEigenvalue (Matrix.toLin' A)
  let kf : F → ℕ := fun e => if he : Module.End.HasEigenvalue (Matrix.toLin' A) e then
    Classical.choose (hc a0 e ha0 he) else 1
  have hkf : ∀ e, Module.End.HasEigenvalue (Matrix.toLin' A) e → 0 < kf e ∧ (a0 / e) ^ (kf e) = 1 := by
    intro e he
    simp only [kf, dif_pos he]
    exact Classical.choose_spec (hc a0 e ha0 he)
  have hK : 0 < ∏ e ∈ hfin.toFinset, kf e :=
    Finset.prod_pos fun e he => (hkf e (hfin.mem_toFinset.mp he)).1
  have hpow : ∀ e : F, Module.End.HasEigenvalue (Matrix.toLin' A) e →
      e ^ (∏ e ∈ hfin.toFinset, kf e) = a0 ^ (∏ e ∈ hfin.toFinset, kf e) := by
    intro e he
    obtain ⟨c, hcK⟩ := Finset.dvd_prod_of_mem kf (hfin.mem_toFinset.mpr he)
    have h1 : (a0 / e) ^ (∏ e ∈ hfin.toFinset, kf e) = 1 := by
      rw [hcK, pow_mul, (hkf e he).2, one_pow]
    obtain ⟨v, hv⟩ := he.exists_hasEigenvector
    have he0 : e ≠ 0 := hne hv.2 (hev hv)
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ he0)] at h1
    exact h1.symm
  apply hnt _ hK (a0 ^ (∏ e ∈ hfin.toFinset, kf e))
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  have hv : v ∈ ⨆ a, Module.End.eigenspace (Matrix.toLin' A) a := by rw [eig_top A hd]; trivial
  refine Submodule.iSup_induction _ (motive := fun v => Matrix.toLin' (A ^ (∏ e ∈ hfin.toFinset, kf e)) v =
    Matrix.toLin' (a0 ^ (∏ e ∈ hfin.toFinset, kf e) • (1 : Matrix (Fin m) (Fin m) F)) v) hv ?_ ?_ ?_
  · intro e w hw
    by_cases h0 : w = 0
    · simp [h0]
    have hw' : Module.End.HasEigenvector (Matrix.toLin' A) e w := ⟨hw, h0⟩
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, mulVec_pow_eig A e w (hev hw'),
      hpow e (Module.End.hasEigenvalue_of_hasEigenvector hw'), Matrix.smul_mulVec, Matrix.one_mulVec]
  · rw [map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

end DeRhamReciprocity.AlgebraicLieAlgebraParts
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.AlgebraicGroupJordan
open DeRhamReciprocity.AlgebraicLieAlgebraParts

def JCm : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
  (h : Matrix ι ι F), IsUnit h → ∃ s ∈ Algebra.adjoin F {h}, ∃ u ∈ Algebra.adjoin F {h},
    h = s * u ∧ s * u = u * s ∧ IsUnit s ∧ IsNilpotent (u - 1) ∧
    (∃ (P : Matrix ι ι F) (e : ι → F), IsUnit P ∧ s = P * Matrix.diagonal e * P⁻¹) ∧
    ∀ (a : F) (v : ι → F), ((h - a • 1) ^ 2) *ᵥ v = 0 → s *ᵥ v = a • v

def TotalDegreeBoundPreserved : Prop := ∀ (F ι : Type) [Field F] [Fintype ι] (d : ℕ) (g X : Matrix ι ι F)
  (f : MvPolynomial (ι × ι) F), f ∈ MvPolynomial.restrictTotalDegree (ι × ι) F d →
    rT g f ∈ MvPolynomial.restrictTotalDegree (ι × ι) F d ∧
    rightDirectionalDeriv X f ∈ MvPolynomial.restrictTotalDegree (ι × ι) F d

def TranslationIsExpOfDerivation : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [Fintype ι] [DecidableEq ι] (X : Matrix ι ι F),
  IsNilpotent X → ∀ d : ℕ, ∃ N : ℕ, ∀ f ∈ MvPolynomial.restrictTotalDegree (ι × ι) F d,
    (rightDirectionalDeriv X)^[N] f = 0 ∧
    rT (AutomorphyLifting.Q.expN X) f = ∑ j ∈ Finset.range N, ((j.factorial : F)⁻¹) • (rightDirectionalDeriv X)^[j] f

def LogNilpotentIsPolynomialInExp : Prop := ∀ (F A : Type) [Field F] [CharZero F] [Ring A] [Algebra F A] (D : A) (N : ℕ),
  D ^ N = 0 → D ∈ Algebra.adjoin F {∑ j ∈ Finset.range N, ((j.factorial : F)⁻¹) • D ^ j}

def TrU : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
  (s u : Matrix ι ι F), IsUnit s → s * u = u * s →
  (∃ (P : Matrix ι ι F) (e : ι → F), IsUnit P ∧ s = P * Matrix.diagonal e * P⁻¹) →
  (∀ d : ℕ, ∃ N : ℕ, ∀ f ∈ MvPolynomial.restrictTotalDegree (ι × ι) F d,
    (((rT u).toLinearMap - 1) ^ N) f = 0) → ∀ d : ℕ,
  ∃ p : Polynomial F, ∀ f ∈ MvPolynomial.restrictTotalDegree (ι × ι) F d,
    rT u f = Polynomial.aeval (rT (s * u)).toLinearMap p f

end DeRhamReciprocity.AlgebraicGroupJordan
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.AlgebraicGroupJordan
namespace RightDerivationLinearMap
open DeRhamReciprocity.AlgebraicLieAlgebraParts

def rightDirectionalDerivLinear {F ι : Type} [Field F] [Fintype ι] (X : Matrix ι ι F) : Module.End F (MvPolynomial (ι × ι) F) where
  toFun := rightDirectionalDeriv X
  map_add' f g := by
    simp only [rightDirectionalDeriv, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [rightDirectionalDeriv, Derivation.map_smul, mul_smul_comm, Finset.smul_sum, RingHom.id_apply]

theorem rightDirectionalDerivLinear_apply {F ι : Type} [Field F] [Fintype ι] (X : Matrix ι ι F) (f : MvPolynomial (ι × ι) F) :
    rightDirectionalDerivLinear X f = rightDirectionalDeriv X f := rfl

theorem powR {F V : Type} [Field F] [AddCommGroup V] [Module F V] {W : Submodule F V} (L : Module.End F V)
    (hL : ∀ g ∈ W, L g ∈ W) (n : ℕ) (g : W) : (((L.restrict hL) ^ n) g : V) = (L ^ n) (g : V) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.restrict_coe_apply, ih, pow_succ', Module.End.mul_apply]

theorem aevalR {F V : Type} [Field F] [AddCommGroup V] [Module F V] {W : Submodule F V} (L : Module.End F V)
    (hL : ∀ g ∈ W, L g ∈ W) (p : Polynomial F) (g : W) :
    ((Polynomial.aeval (L.restrict hL) p) g : V) = Polynomial.aeval L p (g : V) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      Submodule.coe_smul, powR L hL n g]

theorem logUnipotent_mulVec_ne_zero {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι] (h s u : Matrix ι ι F)
    (hsu : h = s * u) (hs : IsUnit s)
    (hJ : ∀ (a : F) (v : ι → F), ((h - a • 1) ^ 2) *ᵥ v = 0 → s *ᵥ v = a • v)
    (a : F) (v : ι → F) (h2 : ((h - a • 1) ^ 2) *ᵥ v = 0) (h1 : (h - a • 1) *ᵥ v ≠ 0) :
    AutomorphyLifting.Q.unipotentLog₃ u *ᵥ v ≠ 0 := by
  set w := (h - a • 1) *ᵥ v with hwdef
  have hw1 : (h - a • 1) *ᵥ w = 0 := by
    rw [hwdef, Matrix.mulVec_mulVec, ← sq]; exact h2
  have hw2 : ((h - a • 1) ^ 2) *ᵥ w = 0 := by
    rw [sq, ← Matrix.mulVec_mulVec, hw1, Matrix.mulVec_zero]
  have hsv := hJ a v h2
  have hsw := hJ a w hw2
  obtain ⟨B, hB⟩ := hs.exists_left_inv
  have sinj : ∀ x y : ι → F, s *ᵥ x = s *ᵥ y → x = y := by
    intro x y hxy
    have := congrArg (fun z => B *ᵥ z) hxy
    simpa [Matrix.mulVec_mulVec, hB] using this
  have ha : a ≠ 0 := by
    rintro rfl
    apply h1
    have hv0 : v = 0 := sinj v 0 (by rw [hsv, zero_smul, Matrix.mulVec_zero])
    rw [hwdef, hv0, Matrix.mulVec_zero]
  have hhv : h *ᵥ v = w + a • v := by
    rw [hwdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; abel
  have hhw : h *ᵥ w = a • w := by
    have := hw1
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
    exact this
  have huv : (u - 1) *ᵥ v = a⁻¹ • w := by
    apply sinj
    rw [Matrix.mulVec_mulVec, mul_sub, mul_one, Matrix.sub_mulVec, ← hsu, hhv, hsv, Matrix.mulVec_smul, hsw,
      smul_smul, inv_mul_cancel₀ ha, one_smul]
    abel
  have huw : (u - 1) *ᵥ w = 0 := by
    apply sinj
    rw [Matrix.mulVec_mulVec, mul_sub, mul_one, Matrix.sub_mulVec, ← hsu, hhw, hsw, sub_self,
      Matrix.mulVec_zero]
  have hpow : ∀ j : ℕ, ((u - 1) ^ (j + 1 + 1)) *ᵥ v = 0 := by
    intro j
    rw [pow_succ, ← Matrix.mulVec_mulVec, huv, Matrix.mulVec_smul, pow_succ, ← Matrix.mulVec_mulVec, huw,
      Matrix.mulVec_zero, smul_zero]
  have hne : 0 < Fintype.card ι := by
    rw [Fintype.card_pos_iff]
    by_contra hem
    rw [not_nonempty_iff] at hem
    exact h1 (funext fun i => (IsEmpty.false i).elim)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne.ne'
  rw [AutomorphyLifting.Q.unipotentLog₃, Matrix.sum_mulVec, hn, Finset.sum_range_succ']
  simp only [Matrix.smul_mulVec, hpow, smul_zero, Finset.sum_const_zero, zero_add, pow_one, huv]
  simp [ha, h1]

end RightDerivationLinearMap
end DeRhamReciprocity.AlgebraicGroupJordan
end
end
section

open MvPolynomial

noncomputable section
namespace DeRhamReciprocity.AlgebraicGroupJordan
namespace DerivationBundling
open DeRhamReciprocity.AlgebraicLieAlgebraParts

def rightDirectionalDerivation {F ι : Type} [Field F] [Fintype ι] (X : Matrix ι ι F) :
    Derivation F (MvPolynomial (ι × ι) F) (MvPolynomial (ι × ι) F) :=
  Derivation.mk' (RightDerivationLinearMap.rightDirectionalDerivLinear X) fun a b => by
    simp only [RightDerivationLinearMap.rightDirectionalDerivLinear_apply, rightDirectionalDeriv, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun q _ => by ring

theorem rightDirectionalDerivation_apply {F ι : Type} [Field F] [Fintype ι] (X : Matrix ι ι F) (f : MvPolynomial (ι × ι) F) :
    rightDirectionalDerivation X f = rightDirectionalDeriv X f := rfl

theorem rightDirectionalDerivation_coe {F ι : Type} [Field F] [Fintype ι] (X : Matrix ι ι F) : ⇑(rightDirectionalDerivation X) = rightDirectionalDeriv X := rfl

end DerivationBundling
end DeRhamReciprocity.AlgebraicGroupJordan
end
end
