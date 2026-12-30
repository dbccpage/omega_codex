import Gln.Results.Clauses.AutomorphicForms.Transfer.Statement
import Gln.Results.Clauses.GaloisRepresentations.Artin.Statement
import Gln.Results.Clauses.Statements.Definitions.ChosenObjects

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical Kronecker

noncomputable section
namespace MainClauses.ArithmeticGeometry.Param
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob dualI twI cf)
open Lift (U)
open Transfer (Grp IsBaseChange IsInduction)

def Iso {G ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (ρ : G → Matrix ι ι ℂ) (τ : G → Matrix κ κ ℂ) : Prop :=
  ∃ (X : Matrix ι κ ℂ) (Y : Matrix κ ι ℂ), X * Y = 1 ∧ Y * X = 1 ∧ ∀ g, ρ g * X = X * τ g
def realWeilUnitaryCharacter (c : Bool × ℝ) (w : Option ℂˣ) : ℂ := w.elim ((-1) ^ c.1.toNat) fun u => chC 0 (c.2 * I) u
def realInducedRep (c : ℕ+ × ℝ) (w : Option ℂˣ) : LocalLanglandsTheory.Mat 2 :=
  w.elim !![0, (-1) ^ (c.1 : ℕ); 1, 0] fun u => !![chC (c.1 : ℕ) (c.2 * I) u, 0; 0, chC (-(c.1 : ℕ)) (c.2 * I) u]

variable (D : Datum) (k : Fld) [NumberField k]
abbrev Rep (n : ℕ) : Type := Grp D k →ₜ* U n
def Classes (n : ℕ) : Type := Quot fun ρ ρ' : Rep D k n => ∃ a : U n, ∀ z, ρ' z = a * ρ z * a⁻¹

section
variable {D k} {n : ℕ} (A : Isob k) (ρ : Rep D k n)
def mat (z : D.Z) : LocalLanglandsTheory.Mat n := if h : z ∈ (Gal k).comap D.gal then (ρ ⟨z, h⟩).val else 0
structure IsParameter : Prop where
  unitary : AutomorphicTensorProduct.Unit A
  finite (p x hP) : ∃ (r : ℕ) (a : Fin r → IrrF (ptP k inferInstance (D.prime p x) hP)) (d : Fin r → ℕ) (τ : ∀ i, WW k (D.prime p x) →* LocalLanglandsTheory.Mat (d i)),
    finiteParameter (ptP k inferInstance (D.prime p x) hP) A = Finset.univ.val.map (fun i => (a i, (0 : ℝ))) ∧ (∀ i, Irred (τ i) ∧ ch (τ i) = (a i).1.1) ∧
    Iso (fun g : WW k (D.prime p x) × SU2 => mat ρ (D.loc p x g.1 g.2)) fun g => blockDiagonal' fun i => τ i g.1 ⊗ₖ TotallyRealAndCMFunctoriality.symPowerMatrix (a i).2 g.2.val
  complex (x) : ∃ (r : ℕ) (a : Fin r → ℤ × ℂ), BaseChangeAndInduction.pE A (D.emb (inc k) x) = Finset.univ.val.map a ∧
    Iso (fun u => mat ρ (x⁻¹ * D.ι u * x)) fun u : ℂˣ => diagonal fun i => chC (a i).1 (a i).2 u
  real (x) (w : RP k) : D.emb (inc k) x = w.1.embedding → ∃ (r s : ℕ) (a : Fin r → Bool × ℝ) (b : Fin s → ℕ+ × ℝ),
    realParameter A w = Finset.univ.val.map (fun i => (.inl (a i), (0 : ℝ))) + Finset.univ.val.map (fun i => (.inr (b i), (0 : ℝ))) ∧
    Iso (fun g : Option ℂˣ => mat ρ (x⁻¹ * g.elim D.j D.ι * x)) fun g => fromBlocks (diagonal fun i => realWeilUnitaryCharacter (a i) g) 0 0 (blockDiagonal fun i => realInducedRep (b i) g)
end

def LocalMaps : Prop := (∀ p x, (D.prime p x).IsMaximal ∧ ∃ l : WW k (D.prime p x) × SU2 →* Grp D k, ContinuousOn l {g | (g.1 : GQ) ∈ LocalInertiaGroup k (D.prime p x)} ∧
    ∀ g, l g = D.loc p x g.1 g.2 ∧ D.gal (l g) = g.1) ∧ (∀ P : Ideal (𝓞 Qb), P.IsMaximal → ∃ p x, D.prime p x = P) ∧ (∀ τ, ∃ x, D.emb (inc k) x = τ) ∧
  ∀ x, (∀ u, D.gal (x⁻¹ * D.ι u * x) = 1) ∧ (D.gal (x⁻¹ * D.j * x) ∈ Gal k ↔ ComplexEmbedding.IsReal (D.emb (inc k) x))

structure Bijection (n : ℕ) : Prop where
  sums : ∃ e : {A : Isob k // AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = n} ≃ Classes D k n, ∀ A ρ, e A = Quot.mk _ ρ ↔ IsParameter A.1 ρ
  cuspidal (hn : 0 < n) : ∃ e : {π : Cusp k (Fin n) // π.Unitary} ≃ {c : Classes D k n // ∀ ρ, c = Quot.mk _ ρ → Irred ((Submonoid.subtype _).comp ρ.toMonoidHom)},
    ∀ π ρ, (e π).1 = Quot.mk _ ρ ↔ IsParameter {cf π.1 hn} ρ
  rank (A) (ρ : Rep D k n) : IsParameter A ρ → AutomorphicTensorProduct.rank A = n
  classes (ρ ρ' : Rep D k n) : ((Quot.mk _ ρ : Classes D k n) = Quot.mk _ ρ' ↔ ∃ a : U n, ∀ z, ρ' z = a * ρ z * a⁻¹) ∧
    ((Quot.mk _ ρ : Classes D k n) = Quot.mk _ ρ' ↔ Iso (mat ρ) (mat ρ'))
  characters (A) (ρ : Rep D k n) : (IsParameter A ρ ↔ AutomorphicTensorProduct.Unit A ∧ Compatible A D (mat ρ)) ∧ (IsParameter A ρ ↔ IsAttachedParameter A D (mat ρ))

def Operations : Prop := ∀ (n m l : ℕ) (A B Y : Isob k) (ρ : Rep D k n) (τ : Rep D k m) (r : Rep D k l), IsParameter A ρ → IsParameter B τ → IsParameter Y r →
  (Y = A + B ↔ Iso (mat r) fun z => fromBlocks (mat ρ z) 0 0 (mat τ z)) ∧ (Y = dualI A ↔ Iso (mat r) fun z => (mat ρ z⁻¹)ᵀ) ∧
  (AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Y ↔ Iso (mat r) fun z => mat ρ z ⊗ₖ mat τ z) ∧ AutomorphicTensorProduct.Unit (A + B) ∧ AutomorphicTensorProduct.Unit (dualI A) ∧ ∃! Z, AutomorphicTensorProduct.Unit Z ∧ AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Z

def Extensions : Prop := ∀ (K : Fld) [NumberField K] (h : k ≤ K), (Nonempty (Fintype (Emb k K)) ∧ ∃ y : Emb k K → D.Z, ∀ t, D.gal (y t) = t.out) ∧
  ∀ (n m : ℕ) (A : Isob k) (B : Isob K) (ρ : Rep D k n) (τ : Rep D K m), IsParameter A ρ → IsParameter B τ →
    (IsBaseChange h A B ↔ Iso (fun z : Grp D K => mat τ z) fun z => mat ρ z) ∧ ∀ [Fintype (Emb k K)] (y : Emb k K → D.Z), (∀ t, D.gal (y t) = t.out) →
      (IsInduction h B A ↔ Iso (mat ρ) fun z => of fun a b : Emb k K × Fin m => mat τ ((y a.1)⁻¹ * z * y b.1) a.2 b.2)

def Conjugates : Prop := ∀ (K : Fld) [NumberField K] (σ : k ≃+* K), (∃ x, ∀ a, (σ a : Qb) = D.gal x a) ∧ ∀ x, (∀ a, (σ a : Qb) = D.gal x a) →
  ∀ (n : ℕ) (hn : 0 < n) π π' (ρ : Rep D k n) (τ : Rep D K n), IsParameter {cf π hn} ρ → IsParameter {cf π' hn} τ →
    (IsConj σ π π' ↔ Iso (mat τ) fun z => mat ρ (x⁻¹ * z * x))

def Galois : Prop := ∀ (n : ℕ) (A : Isob k) (ρ : Rep D k n), IsParameter A ρ →
  (∀ (m : ℕ) (r : Gal k →* LocalLanglandsTheory.Mat m) (h : IsArtin r), Artin.Corresponds h A ↔ Iso (fun z : Grp D k => mat ρ z) fun z => r ⟨D.gal z, z.2⟩) ∧
  (Artin.IsArtinType A ↔ (Set.range ρ).Finite) ∧ (Artin.IsArtinType A ↔ ∀ x u, mat ρ (x⁻¹ * D.ι u * x) = 1) ∧
  (Artin.IsArtinType A ↔ ∃ r : Gal k →* LocalLanglandsTheory.Mat n, IsArtin r ∧ ∀ z : Grp D k, mat ρ z = r ⟨D.gal z, z.2⟩)

def Characters : Prop := ∃ e : {χ : Hecke k // BaseChangeAndInduction.UH χ} ≃ Rep D k 1, ∀ χ, IsParameter {cf χ.1.cusp one_pos} (e χ) ∧
  (∀ η ξ, ξ.1.χ = χ.1.χ * η.1.χ ↔ ∀ z, e ξ z = e χ z * e η z) ∧
  (∀ p x hP (σ : WW k (D.prime p x)) c, (mat (e χ) (D.loc p x σ c)).det = χ.1.loc _ (weilReciprocityMap (ptP k inferInstance (D.prime p x) hP) σ)) ∧
  ∀ (n : ℕ) (ρ : Rep D k n), (∀ A Y (r : Rep D k n), IsParameter A ρ → IsParameter Y r → (Y = twI χ.1 A ↔ Iso (mat r) fun z => (mat (e χ) z).det • mat ρ z)) ∧
    ∀ π : CF k, IsParameter {π} ρ → (π.f.IsCC χ.1 ↔ ∀ z, (ρ z).val.det = (e χ z).val.det)

def TwoGroups (D' : Datum) : Prop := ∀ (n m : ℕ) (A A' : Isob k) (ρ : Rep D k n) (ρ' : Rep D' k m), IsParameter A ρ → IsParameter A' ρ' →
  (A = A' ↔ ∀ᶠ v in cofinite, ∃ a, D.Unr (inc k) (mat ρ) v a ∧ D'.Unr (inc k) (mat ρ') v a) ∧ (A = A' → ∀ x x',
    (∀ p, D.prime p x = D'.prime p x' → Iso (fun g : WW k (D.prime p x) × SU2 => mat ρ (D.loc p x g.1 g.2)) fun g => mat ρ' (D'.loc p x' g.1 g.2)) ∧
    (D.emb (inc k) x = D'.emb (inc k) x' → Iso (fun g : Option ℂˣ => mat ρ (x⁻¹ * g.elim D.j D.ι * x)) fun g => mat ρ' (x'⁻¹ * g.elim D'.j D'.ι * x')))

structure OverField : Prop where
  localMaps : LocalMaps D k
  bijection (n) : Bijection D k n
  operations : Operations D k
  extensions : Extensions D k
  conjugates : Conjugates D k
  galois : Galois D k
  characters : Characters D k
  twoGroups (D' : Datum) : D'.IsLanglands → TwoGroups D k D'

end MainClauses.ArithmeticGeometry.Param

def MainClauses.ArithmeticGeometry.GlobalCorrespondence : Prop := MainClauses.ArithmeticGeometry.Words ∧ LocalLanglandsTheory.LanglandsGroup ∧
  ∀ D : LocalLanglandsTheory.Datum, D.IsLanglands → ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], MainClauses.ArithmeticGeometry.Param.OverField D k
