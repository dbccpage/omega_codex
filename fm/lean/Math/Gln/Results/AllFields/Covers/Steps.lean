import Gln.Results.AllFields.Covers.Statement
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.BrauerNesbitt
import Gln.Results.Clauses.AutomorphicForms.Functoriality.Statement

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical Kronecker

noncomputable section
namespace MainClauses.ArithmeticGeometry.AllSums
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI)
open Transfer (Grp)
open MainClauses.ArithmeticGeometry.Param (Iso IsUnitaryRepOnSubgroup IsWeilDeligneOf)

def Polar {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι] (S : Subgroup G) (pos : G → ℝ) (F : G → Matrix ι ι ℂ) : Prop :=
  ∃ (x : ι → ℝ) (U : G → Matrix ι ι ℂ), IsUnitaryRepOnSubgroup S U ∧ (∀ g a b, x a ≠ x b → U g a b = 0) ∧ Iso F fun g => of fun a b => exp (x a * pos g : ℝ) * U g a b

def Additive {G : Type} [Group G] (pos : G → ℝ) : Prop := ∀ g h, pos (g * h) = pos g + pos h

def blocks {D : Datum} {k : Fld} [NumberField k] {s : ℕ} {d : Fin s → ℕ} (pos : D.Z → ℝ) (x : Fin s → ℝ) (r : ∀ i, Param.Rep D k (d i)) (z : D.Z) :
    Matrix (Σ i, Fin (d i)) (Σ i, Fin (d i)) ℂ := blockDiagonal' fun i => exp (x i * pos z : ℝ) • Param.mat (r i) z

structure IsPos (D : Datum) (pos : D.Z → ℝ) : Prop where
  add : Additive pos
  cont : Continuous pos
  finite (k : Fld) [NumberField k] (p x c) (y : ℂ) : ∀ σ ∈ WW k (D.prime p x), exp (y * pos (D.loc p x σ c)) = nrm k (D.prime p x) y σ
  frobenius (k : Fld) [NumberField k] (v p x σ c) (m : ℤ) : D.Weil (inc k) v p x σ m → pos (D.loc p x σ c) = m * Real.log (RamanujanSelberg.q v)
  real (x) (y : ℝ) (g : Option ℂˣ) : exp (y * pos (x⁻¹ * g.elim D.j D.ι * x) : ℝ) = realWeilModulus y g
  decompose (k : Fld) [NumberField k] (n) (ρ : Rep D k n) : IsSemisimple ρ.toMonoidHom → ∃ (s : ℕ) (d : Fin s → ℕ) (x : Fin s → ℝ) (r : ∀ i, Param.Rep D k (d i)),
    (∀ i, Irred ((Submonoid.subtype _).comp (r i).toMonoidHom)) ∧ (IsIrreducible ρ.toMonoidHom ↔ s = 1) ∧ Iso (mat ρ) (blocks pos x r)
  assemble (k : Fld) [NumberField k] (n s) (d : Fin s → ℕ) (x : Fin s → ℝ) (r : ∀ i, Param.Rep D k (d i)) : ∑ i, d i = n → ∃ ρ : Rep D k n, Iso (mat ρ) (blocks pos x r)

def St_pos : Prop := ∀ D, Base D → GeneralLinearForms.Langlands.Compact D → ∃ pos, IsPos D pos

section
variable (G ι κ : Type) [Group G] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (S : Subgroup G) (pos : G → ℝ) (F : G → Matrix ι ι ℂ)
structure PolarLaws : Prop where
  iso (F' : G → Matrix κ κ ℂ) : Polar S pos F' → (Iso F F' ↔ ∀ g ∈ S, (F g).trace = (F' g).trace)
  congr (F' : G → Matrix κ κ ℂ) : Iso F' F → Polar S pos F'
  semisimple (n) (ρ : S →* GL (Fin n) ℂ) : Iso (fun g : S => (ρ g).val) (fun g => F g) → IsSemisimple ρ
  matrix (g) : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsSemisimple (F g)
  sum (F' : G → Matrix κ κ ℂ) : Polar S pos F' → Polar S pos fun g => fromBlocks (F g) 0 0 (F' g)
  tensor (F' : G → Matrix κ κ ℂ) : Polar S pos F' → Polar S pos fun g => F g ⊗ₖ F' g
  twist (F' : G → LocalLanglandsTheory.Mat 1) : Polar S pos F' → Polar S pos fun g => (F' g).det • F g
  dual : Polar S pos fun g => (F g⁻¹)ᵀ
  restrict (S' : Subgroup G) : S' ≤ S → Polar ⊤ (fun g : S' => pos g) fun g => F g
  conj (S' : Subgroup G) (x) : (∀ g, g ∈ S' ↔ x⁻¹ * g * x ∈ S) → Polar S' pos fun g => F (x⁻¹ * g * x)
  induced (S' : Subgroup G) (y : κ → G) : S ≤ S' → (∀ t, y t ∈ S') → (∀ g ∈ S', ∃! t, g * y t ∈ S) →
    Polar S' pos fun g => of fun a b : κ × ι => F ((y a.1)⁻¹ * g * y b.1) a.2 b.2
end

def St_polar : Prop := (∀ (G ι κ : Type) [Group G] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (S : Subgroup G) (pos : G → ℝ) (F : G → Matrix ι ι ℂ),
    Additive pos → Polar S pos F → PolarLaws G ι κ S pos F) ∧
  ∀ (D : Datum) (k : Fld) [NumberField k] (s) (d : Fin s → ℕ) (pos : D.Z → ℝ) (x) (r : ∀ i, Param.Rep D k (d i)), Polar ((Gal k).comap D.gal) pos (blocks pos x r)

def St_local : Prop := ∀ D pos, IsPos D pos → ∀ (k : Fld) [NumberField k] (n s) (d : Fin s → ℕ) (x : Fin s → ℝ) (r : ∀ i, Param.Rep D k (d i)) (f : Fin s → Isob k) (ρ : Rep D k n),
  (∀ i, Param.IsParameter (f i) (r i)) → IsSemisimple ρ.toMonoidHom → Iso (mat ρ) (blocks pos x r) → IsParameter (∑ i, (f i).map (normTwist (x i))) ρ
def St_character : Prop := ∀ (D : Datum) (k : Fld) [NumberField k] (n A) (ρ : Rep D k n), IsParameter A ρ → ∀ p x c, (D.prime p x).IsMaximal →
  ∀ σ ∈ WW k (D.prime p x), (mat ρ (D.loc p x σ c)).trace = FunctorialOperations.characterAt A (D.prime p x) σ c
def St_weilDeligne : Prop := ∀ (D : Datum) (k : Fld) [NumberField k] (n A) (ρ : Rep D k n) p x hP, IsParameter A ρ → (∀ z, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsSemisimple (mat ρ z)) →
  (∃ V : WeilDeligneRep₂ k (D.prime p x) ℂ n, IsWeilDeligneOf (ptP k inferInstance (D.prime p x) hP) (fun g => mat ρ (D.loc p x g.1 g.2)) V) ∧ ∀ V : WeilDeligneRep₂ k (D.prime p x) ℂ n,
    IsWeilDeligneOf (ptP k inferInstance (D.prime p x) hP) (fun g => mat ρ (D.loc p x g.1 g.2)) V ↔ V.IsFrobeniusSemisimple ∧ V.par = finiteParameter (ptP k inferInstance (D.prime p x) hP) A

structure IsCharacter (D : Datum) (pos : D.Z → ℝ) (k : Fld) [NumberField k] (χ : Isob k →+ (D.Z → ℂ)) : Prop where
  inj : Function.Injective χ
  off (A z) : z ∉ (Gal k).comap D.gal → χ A z = 0
  twist (A) (x : ℝ) (z) : χ (A.map (normTwist x)) z = exp (x * pos z : ℝ) * χ A z
  unitary (n A) (r : Param.Rep D k n) : Param.IsParameter A r → ∀ z, χ A z = (Param.mat r z).trace
  iff (n A) (ρ : Rep D k n) : IsParameter A ρ ↔ IsSemisimple ρ.toMonoidHom ∧ ∀ z, χ A z = (mat ρ z).trace
  polar (n) (ρ : Rep D k n) : IsSemisimple ρ.toMonoidHom → Polar ((Gal k).comap D.gal) pos (mat ρ)

def St_core : Prop := St_polar → St_local → St_character → St_weilDeligne → ∀ D pos, D.IsLanglands → IsPos D pos → ∀ (k : Fld) [NumberField k],
  (∃ χ, IsCharacter D pos k χ) ∧ ∀ n, Bijection D k n
def Given (D : Datum) (pos : D.Z → ℝ) : Prop := St_polar ∧ St_character ∧ D.IsLanglands ∧ IsPos D pos ∧ ∀ (k : Fld) [NumberField k], (∃ χ, IsCharacter D pos k χ) ∧ ∀ n, Bijection D k n
def St_operations : Prop := ∀ D pos, Given D pos → ∀ (k : Fld) [NumberField k], Operations D k ∧ Extensions D k
def St_characters : Prop := ∀ D pos, Given D pos → ∀ (k : Fld) [NumberField k], Operations D k → Conjugates D k ∧ Characters D k
def St_families : Prop := (∀ (F : Type) [Field F] [NumberField F] (e : F →+* Qb), ∃ (k : Fld) (_ : NumberField k) (σ : k ≃+* F), (inc k).comp σ.symm.toRingHom = e) ∧
  ∀ D pos, Given D pos → ∀ (k : Fld) [NumberField k] a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] (σ : k ≃+* F) (n : ℕ), Families rec D σ n
def St_covers : Prop := (∀ D : Datum, D.IsLanglands → GeneralLinearForms.Langlands.Compact D → ∃ pos, Given D pos) → Covers

end MainClauses.ArithmeticGeometry.AllSums
