import Gln.GaussianModel.Ramanujan.BaseChange.HeckePolynomials
import Gln.GaussianModel.Ramanujan.BaseChange.HermitianMatrices
import Gln.GaussianModel.Ramanujan.Automorphic.Completions
import Gln.GaussianModel.Ramanujan.Automorphic.BoundedForms.Convolution

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E}

def Slow (s : ℕ → ℝ≥0∞) : Prop := ∀ r : ℝ≥0, 1 < r → ∃ C : ℝ≥0, ∀ k, s k ≤ C * r ^ k

abbrev Loc (v : Place E) := v.adicCompletion E

instance (priority := high) instMeasurableSpaceAdicCompletionRingOfIntegers_gaussianModel : MeasurableSpace (v.adicCompletion E) := borel _
instance (priority := high) instBorelSpaceAdicCompletionRingOfIntegers_gaussianModel : BorelSpace (v.adicCompletion E) := ⟨rfl⟩

instance (priority := high) instMeasureSpaceAdicCompletionRingOfIntegers : MeasureSpace (v.adicCompletion E) :=
  ⟨.addHaarMeasure ⟨⟨_, isCompact_integers v⟩, 0, mem_interior_iff_mem_nhds.2 ((Valued.isOpen_valuationSubring _).mem_nhds (zero_mem _))⟩⟩

def adeleClassCharacter (a : E) : AddChar (Adele E) ℂ := Circle.coeHom.compAddChar (psi.mulShift (algebraMap E _ a))

theorem adeleClassCharacter_apply (a : E) (x) : adeleClassCharacter a x = psi (algebraMap E (Adele E) a * x) := rfl

def localAdditiveCharacter₂ (a : E) (v : Place E) : AddChar (Loc v) ℂ := (adeleClassCharacter a).compAddMonoidHom (adeleAt v).toAddMonoidHom

theorem waveAt_apply (a : E) (x) : localAdditiveCharacter₂ a v x = adeleClassCharacter a (adeleAt v x) := rfl

def SelfDual (ψ : AddChar (Loc v) ℂ) : Prop := ∀ x, (∀ u, ‖u‖ ≤ 1 → ψ (u * x) = 1) ↔ ‖x‖ ≤ 1

structure IsStep {X : Type} [TopologicalSpace X] (f : X → ℂ) : Prop where
  constant : IsLocallyConstant f
  compact : HasCompactSupport f

def OnCell (f : GL (Fin n) (Loc v) → ℂ) : Prop := ∀ x, f x ≠ 0 → Regular (x.1.submatrix Fin.rev id)

open Classical in
def sign (c x : Loc v) : ℂ := if (∃ r, r * r = c + r) ∨ ∃ y : Loc v, ‖x‖ = ‖y‖ ^ 2 then 1 else -1

variable (n E) in
def region : Set (GA n E) := Classical.epsilon fun D => MeasurableSet D ∧ ∀ g, ∃! γ, global γ * g ∈ D

variable (n E) in
def vol : Measure (GA n E) := Measure.haar.restrict (region n E)

variable (n E) in
def boundedDeterminantSet₂ (T : ℝ) : Set (GA n E) := {g | |pos (g.det : Class E)| ≤ T}

def whittaker (a : E) (φ : GA n E → ℂ) (g : GA n E) : ℂ := ∫ y, φ (upper y * g) * adeleClassCharacter a (-simple y) ∂cell E (Above n)

variable (n E) in
def unipotents : Subgroup (GL (Fin n) E) := .closure (.range upper)

def series {M : Type} [AddCommMonoid M] [TopologicalSpace M] (F : GA n E → M) (g : GA n E) : M :=
  ∑' γ : GL (Fin n) E ⧸ unipotents n E, F (global γ.out⁻¹ * g)

structure IsSeed (a : E) (F : GA n E → ℂ) : Prop where
  measurable : Measurable F
  left (y g) : F (upper y * g) = adeleClassCharacter a (simple y) * F g
  slab : ∃ T, F.support ⊆ boundedDeterminantSet₂ n E T
  bounded : ∃ C : ℝ≥0, ∀ g, series (‖F ·‖ₑ) g ≤ C

structure IsCompactSeed (a : E) (F : GA n E → ℂ) : Prop where
  continuous : Continuous F
  left (y g) : F (upper y * g) = adeleClassCharacter a (simple y) * F g
  compact : ∃ C, IsCompact C ∧ ∀ g, F g ≠ 0 → ∃ y, upper y * g ∈ C
  unramified : ∀ᶠ p in cofinite, IsUnramified p F

structure IsTest (f : GA n E → ℂ) : Prop where
  continuous : Continuous f
  compact : HasCompactSupport f
  unramified : ∀ᶠ p in cofinite, IsUnramified p f

def seed (a : E) (f : GA n E → ℂ) (g : GA n E) : ℂ := ∫ y : Above n → Adele E, f (upper y * g) * adeleClassCharacter a (-simple y)

def poincare (a : E) (f : GA n E → ℂ) : GA n E → ℂ := series (seed a f)

variable (v) in
structure IsBasic (f : GA n E → ℂ) : Prop where
  unramified : IsUnramified v f
  mem (g) : f g ≠ 0 → comp v g ∈ maximalCompact n v

def graft (f' : GL (Fin n) (Loc v) → ℂ) (f : GA n E → ℂ) (g : GA n E) : ℂ := f' (comp v g) * f (g * (matrixAt v (comp v g))⁻¹)

variable (n v)

def RamanujanAt : Prop := ∀ (φ : GA n E → ℂ) (α : Fin n → ℂ), IsCuspForm φ → HasSatake v φ α → ∀ i, ‖α i‖ = 1

def Tempered : Prop := ∀ (a : E) (F : GA n E → ℂ), a ≠ 0 → IsSeed a F → IsUnramified v F → ∀ (d : ℕ) (h : Hecke n) (m : ℤ), Small d h →
  eLpNorm (hecke v h m (series F)) 2 (vol n E) ≤ eLpNorm (series F) 2 (vol n E)

def SlowConstant : Prop := ∀ (a : E) (F : GA n E → ℂ), a ≠ 0 → IsCompactSeed a F → IsUnramified v F →
  ∀ (m : ℕ) (h : Hecke n), Small (n * m) h → ∀ j, 0 < j → j < n → ∃ V ∈ 𝓝 (1 : GA n E),
    Slow fun k => ∫⁻ g in V, ‖∫ x, hecke v (h ^ k) (m * k) (series F) (unipotent j x * g) ∂box n E‖ₑ ∂.haar

def SlowKuznetsov : Prop := ∀ (a : E) (S : Finset (Place E)), a ≠ 0 → v ∉ S → (∀ p ∉ S, SelfDual (localAdditiveCharacter₂ a p)) → ∃ u ∉ S, u ≠ v ∧
  ∀ (f : GA n E → ℂ) (f' : GL (Fin n) (Loc u) → ℂ), IsTest f → (∀ p ∉ S, IsBasic p f) → IsStep f' → OnCell f' →
  ∀ (m : ℕ) (h : Hecke n), Small (n * m) h → ∀ V ∈ 𝓝 (1 : GA n E), ∃ ν : Measure (GA n E × GA n E), IsProbabilityMeasure ν ∧
    (∀ᵐ g ∂ν, g.1 ∈ V ∧ g.2 ∈ V ∧ ∀ p ∉ S, comp p g.1 = 1 ∧ comp p g.2 = 1) ∧
    Slow fun k => ‖∫ g, whittaker a (hecke v (square h ^ k) (2 * m * k) (poincare a fun x => graft f' f (g.1 * x))) g.2 ∂ν‖ₑ

end RamanujanBound.Change
