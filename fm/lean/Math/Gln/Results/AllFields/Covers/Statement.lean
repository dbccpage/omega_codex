import Gln.Results.Clauses.GaloisRepresentations.Covers.EveryPlaceStatement
import Gln.Results.Clauses.AutomorphicForms.AbstractNumberField.Statement
import Gln.Results.Clauses.GaloisRepresentations.IsobaricSums.Defs

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical Kronecker

noncomputable section
namespace MainClauses.ArithmeticGeometry.AllSums
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob dualI twI cf satI)
open Transfer (Grp IsBaseChange IsInduction)
open MainClauses.ArithmeticGeometry.Param (Iso realWeilUnitaryCharacter realInducedRep IsWeilDeligneOf)

def realWeilModulus (y : ℝ) (w : Option ℂˣ) : ℂ := w.elim 1 fun u => chC 0 y u

section
variable (D : Datum) (k : Fld) [NumberField k]
abbrev Rep (n : ℕ) : Type := Grp D k →ₜ* GL (Fin n) ℂ
def Classes (n : ℕ) : Type := Quot fun ρ ρ' : {ρ : Rep D k n // IsSemisimple ρ.toMonoidHom} => ∃ a, ∀ z, ρ'.1 z = a * ρ.1 z * a⁻¹

section
variable {D k} {n : ℕ} (A : Isob k) (ρ : Rep D k n)
def mat (z : D.Z) : LocalLanglandsTheory.Mat n := if h : z ∈ (Gal k).comap D.gal then (ρ ⟨z, h⟩).val else 0
structure IsParameter : Prop where
  semisimple : IsSemisimple ρ.toMonoidHom
  finite (p x hP) : ∃ (r : ℕ) (a : Fin r → IrrF (ptP k inferInstance (D.prime p x) hP) × ℝ) (d : Fin r → ℕ) (τ : ∀ i, WW k (D.prime p x) →* LocalLanglandsTheory.Mat (d i)),
    finiteParameter (ptP k inferInstance (D.prime p x) hP) A = Finset.univ.val.map a ∧ (∀ i, Irred (τ i) ∧ ch (τ i) = (a i).1.1.1) ∧
    Iso (fun g : WW k (D.prime p x) × SU2 => mat ρ (D.loc p x g.1 g.2)) fun g => blockDiagonal' fun i => (nrm k (D.prime p x) (a i).2 g.1 • τ i g.1) ⊗ₖ TotallyRealAndCMFunctoriality.symPowerMatrix (a i).1.2 g.2.val
  complex (x) : ∃ (r : ℕ) (a : Fin r → ℤ × ℂ), BaseChangeAndInduction.pE A (D.emb (inc k) x) = Finset.univ.val.map a ∧
    Iso (fun u => mat ρ (x⁻¹ * D.ι u * x)) fun u : ℂˣ => diagonal fun i => chC (a i).1 (a i).2 u
  real (x) (w : RP k) : D.emb (inc k) x = w.1.embedding → ∃ (r s : ℕ) (a : Fin r → (Bool × ℝ) × ℝ) (b : Fin s → (ℕ+ × ℝ) × ℝ),
    realParameter A w = Finset.univ.val.map (fun i => (.inl (a i).1, (a i).2)) + Finset.univ.val.map (fun i => (.inr (b i).1, (b i).2)) ∧
    Iso (fun g : Option ℂˣ => mat ρ (x⁻¹ * g.elim D.j D.ι * x))
      fun g => fromBlocks (diagonal fun i => realWeilModulus (a i).2 g * realWeilUnitaryCharacter (a i).1 g) 0 0 (blockDiagonal fun i => realWeilModulus (b i).2 g • realInducedRep (b i).1 g)
end

structure Bijection (n : ℕ) : Prop where
  sums : ∃ e : {A : Isob k // AutomorphicTensorProduct.rank A = n} ≃ Classes D k n, ∀ A ρ, e A = Quot.mk _ ρ ↔ IsParameter A.1 ρ.1
  rank (A) (ρ : Rep D k n) : IsParameter A ρ → AutomorphicTensorProduct.rank A = n
  cuspidal (ρ : Rep D k n) : IsIrreducible ρ.toMonoidHom ↔ ∃ π : CF k, IsParameter {π} ρ
  classes (ρ ρ') : ((Quot.mk _ ρ : Classes D k n) = Quot.mk _ ρ' ↔ ∃ a, ∀ z, ρ'.1 z = a * ρ.1 z * a⁻¹) ∧
    ((Quot.mk _ ρ : Classes D k n) = Quot.mk _ ρ' ↔ Iso (mat ρ.1) (mat ρ'.1))
  frobenius (A) (ρ : Rep D k n) : IsParameter A ρ ↔ IsSemisimple ρ.toMonoidHom ∧ ∀ᶠ v in cofinite, D.Unr (inc k) (mat ρ) v (satI A v)
  unitary (A) (ρ : Rep D k n) : (∀ r : Param.Rep D k n, Iso (mat ρ) (Param.mat r) → (IsParameter A ρ ↔ Param.IsParameter A r)) ∧
    (IsParameter A ρ → (AutomorphicTensorProduct.Unit A ↔ ∃ r : Param.Rep D k n, Iso (mat ρ) (Param.mat r)))
  weilDeligne (A) (ρ : Rep D k n) (p x hP) : IsParameter A ρ →
    (∃ V : WeilDeligneRep₂ k (D.prime p x) ℂ n, IsWeilDeligneOf (ptP k inferInstance (D.prime p x) hP) (fun g => mat ρ (D.loc p x g.1 g.2)) V) ∧ ∀ V : WeilDeligneRep₂ k (D.prime p x) ℂ n,
      IsWeilDeligneOf (ptP k inferInstance (D.prime p x) hP) (fun g => mat ρ (D.loc p x g.1 g.2)) V ↔ V.IsFrobeniusSemisimple ∧ V.par = finiteParameter (ptP k inferInstance (D.prime p x) hP) A

def Operations : Prop := ∀ (n m l : ℕ) (A B Y : Isob k) (ρ : Rep D k n) (τ : Rep D k m) (r : Rep D k l), IsParameter A ρ → IsParameter B τ → IsParameter Y r →
  (Y = A + B ↔ Iso (mat r) fun z => fromBlocks (mat ρ z) 0 0 (mat τ z)) ∧ (Y = dualI A ↔ Iso (mat r) fun z => (mat ρ z⁻¹)ᵀ) ∧
  (AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Y ↔ Iso (mat r) fun z => mat ρ z ⊗ₖ mat τ z) ∧ ∃! Z, AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Z

def Extensions : Prop := ∀ (K : Fld) [NumberField K] (h : k ≤ K) (n m : ℕ) (A : Isob k) (B : Isob K) (ρ : Rep D k n) (τ : Rep D K m), IsParameter A ρ → IsParameter B τ →
  (IsBaseChange h A B ↔ Iso (fun z : Grp D K => mat τ z) fun z => mat ρ z) ∧ ∀ [Fintype (Emb k K)] (y : Emb k K → D.Z), (∀ t, D.gal (y t) = t.out) →
    (IsInduction h B A ↔ Iso (mat ρ) fun z => of fun a b : Emb k K × Fin m => mat τ ((y a.1)⁻¹ * z * y b.1) a.2 b.2)

def Conjugates : Prop := ∀ (K : Fld) [NumberField K] (σ : k ≃+* K) (x : D.Z), (∀ a, (σ a : Qb) = D.gal x a) →
  ∀ (n : ℕ) (hn : 0 < n) π π' (ρ : Rep D k n) (τ : Rep D K n), IsParameter {cf π hn} ρ → IsParameter {cf π' hn} τ →
    (IsConj σ π π' ↔ Iso (mat τ) fun z => mat ρ (x⁻¹ * z * x))

def Characters : Prop := ∃ e : Hecke k ≃ Rep D k 1, ∀ χ, IsParameter {cf χ.cusp one_pos} (e χ) ∧
  (∀ η ξ, ξ.χ = χ.χ * η.χ ↔ ∀ z, e ξ z = e χ z * e η z) ∧
  (∀ p x hP (σ : WW k (D.prime p x)) c, (mat (e χ) (D.loc p x σ c)).det = χ.loc _ (weilReciprocityMap (ptP k inferInstance (D.prime p x) hP) σ)) ∧
  ∀ (n : ℕ) (ρ : Rep D k n), (∀ A Y (r : Rep D k n), IsParameter A ρ → IsParameter Y r → (Y = twI χ A ↔ Iso (mat r) fun z => (mat (e χ) z).det • mat ρ z)) ∧
    ∀ π : CF k, IsParameter {π} ρ → (π.f.IsCC χ ↔ ∀ z, (ρ z).val.det = (e χ z).val.det)

structure OverField : Prop where
  bijection (n) : Bijection D k n
  operations : Operations D k
  extensions : Extensions D k
  conjugates : Conjugates D k
  characters : Characters D k
end

section
variable (rec : LocalCorrespondence.Rec) (D : Datum) {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F)

variable {D} in
def Globalises {n : ℕ} (ρ : Rep D k n) (ψ : AutomorphicRepresentation.Fam F n) : Prop := ∃ A, Model.Has σ ψ A ∧ IsParameter A ρ

structure Families (n : ℕ) : Prop where
  group (z) : z ∈ (Gal k).comap D.gal ↔ D.H ((inc k).comp σ.symm.toRingHom) z
  isobaric (ψ : AutomorphicRepresentation.Fam F n) : Model.Isobaric rec ψ .univ ↔ ∃ ρ : Rep D k n, Globalises σ ρ ψ
  semisimple (ρ : Rep D k n) : IsSemisimple ρ.toMonoidHom ↔ ∃ ψ, Globalises σ ρ ψ
  pairs (ρ : Rep D k n) (ψ) : Globalises σ ρ ψ → (∀ ρ', Globalises σ ρ' ψ ↔ ∃ a, ∀ z, ρ' z = a * ρ z * a⁻¹) ∧ (∀ ψ', Globalises σ ρ ψ' ↔ ψ.Iso ψ') ∧
    (IsIrreducible ρ.toMonoidHom ↔ ∃ π : AutomorphicRepresentation.Rep F n, π.Cuspidal ∧ π.Rec rec ψ) ∧ (Model.Isobaric rec ψ {0} ↔ ∃ r : Param.Rep D k n, Iso (mat ρ) (Param.mat r))
end

section
open GaussianFoundations LanglandsGroupTheory
variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} (D : Datum) (f : D.Z ≃ₜ* Z) {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F)
  (Λ : Labels N F) (y : D.Z)

def HasEigenvalues {n : ℕ} (ρ : Λ.group →ₜ* GL (Fin n) ℂ) (α : RamanujanSelberg.Pl F → Multiset ℂ) : Prop := ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → (ρ u).val.charpoly.roots = α v
variable {Λ} in
def IsDual {n : ℕ} (A : Isob k) (ρ : Λ.group →ₜ* GL (Fin n) ℂ) : Prop :=
  ∃ r : Rep D k n, IsParameter A r ∧ ∀ (z : Grp D k) (u : Λ.group), u = f (y * z * y⁻¹) → (r z).val = (ρ u⁻¹).valᵀ

structure Composite : Prop where
  sum (n) (ρ : Λ.group →ₜ* GL (Fin n) ℂ) : IsSemisimple ρ.toMonoidHom → ∃! A : Isob k, IsDual D f y A ρ
  representation (A : Isob k) : ∃ ρ : Λ.group →ₜ* GL (Fin (AutomorphicTensorProduct.rank A)) ℂ, ∀ ρ', IsDual D f y A ρ' ↔ ∃ a, ∀ u, ρ' u = a * ρ u * a⁻¹
  cuspidal (n) (A : Isob k) (ρ : Λ.group →ₜ* GL (Fin n) ℂ) : IsDual D f y A ρ → AutomorphicTensorProduct.rank A = n ∧ (A.card = 1 ↔ IsIrreducible ρ.toMonoidHom) ∧
    (AutomorphicTensorProduct.Unit A ↔ ∃ a : GL (Fin n) ℂ, ∀ u, (a * ρ u * a⁻¹).val ∈ unitaryGroup (Fin n) ℂ)
  eigenvalues (n A) (ρ : Λ.group →ₜ* GL (Fin n) ℂ) : IsDual D f y A ρ ↔ IsSemisimple ρ.toMonoidHom ∧ HasEigenvalues Λ ρ (CoverRepresentations.CoverEveryPlace.satake σ A)

variable {Λ} in
def Matches {n : ℕ} (π : AutomorphicRepresentation.Rep F n) (ρ : Λ.group →ₜ* GL (Fin n) ℂ) : Prop := ∃ α, π.HasSatakeFamily α ∧ HasEigenvalues Λ ρ α

def CuspForms (n : ℕ) : Prop := (∀ᶠ v in cofinite, ∃ u, Λ.IsFrob v u) ∧
  (∀ π : AutomorphicRepresentation.Rep F n, π.Cuspidal → ∃ ρ : Λ.group →ₜ* GL (Fin n) ℂ, IsIrreducible ρ.toMonoidHom ∧
    (∀ ρ', IsSemisimple ρ'.toMonoidHom ∧ Matches π ρ' ↔ ∃ a, ∀ u, ρ' u = a * ρ u * a⁻¹) ∧ (π.Unitary ↔ ∃ a : GL (Fin n) ℂ, ∀ u, (a * ρ u * a⁻¹).val ∈ unitaryGroup (Fin n) ℂ)) ∧
  ∀ ρ : Λ.group →ₜ* GL (Fin n) ℂ, IsIrreducible ρ.toMonoidHom → ∃! π : AutomorphicRepresentation.Rep F n, π.Cuspidal ∧ Matches π ρ
end

def Groups : Prop := (∃ D : Datum, D.IsLanglands ∧ GeneralLinearForms.Langlands.Compact D) ∧
  (∀ (F : Type) [Field F] [NumberField F] (e : F →+* Qb), ∃ (k : Fld) (_ : NumberField k) (σ : k ≃+* F), (inc k).comp σ.symm.toRingHom = e) ∧
  ∀ D : Datum, D.IsLanglands → GeneralLinearForms.Langlands.Compact D → ∀ (k : Fld) [NumberField k], OverField D k ∧
    ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] (σ : k ≃+* F) (n : ℕ), Families rec D σ n

open GaussianFoundations LanglandsGroupTheory in
def Covers : Prop := (∀ (F : Type) [Field F] [NumberField F], ∀ n ≥ 1, ∀ x : ℝ, ∃ π : AutomorphicRepresentation.Rep F n, π.Cuspidal ∧ π.HasCentralExponent₃ x) ∧
  ∀ (L : Lin) [World L] (Θ : Integers.Theta L) (Z : Flow) (N : Integers.Cover Θ Z) (F : Type) [Field F] [NumberField F] (Λ : Labels N F),
    (∀ [Integers.Large L], Equipped L → IsAbsolute N → ∀ n, CuspForms Λ n) ∧
    ∀ (D : Datum) (f : D.Z ≃ₜ* Z), D.IsLanglands → GeneralLinearForms.Langlands.Compact D → GeneralLinearForms.Langlands.Cover.Everywhere N D f → ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) y i,
      CoverRepresentations.CoverEveryPlace.Composite D f σ Λ y i → Composite D f σ Λ y

end MainClauses.ArithmeticGeometry.AllSums
