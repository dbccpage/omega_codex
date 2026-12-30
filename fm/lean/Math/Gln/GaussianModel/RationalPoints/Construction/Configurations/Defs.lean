import Gln.GaussianModel.RationalPoints.Construction.Configurations.Determinant
import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.InvariantForms
import Gln.GaussianModel.RationalPoints.ProfileCalculus.Defs
import Mathlib.Algebra.Algebra.Unitization

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finset Zeros.Spectrum
open Zeros (Spectrum)
open Rules (mass comass)
open scoped RealInnerProductSpace
variable {Z : Flow} {S : Spectrum Z} {I : Type*}

structure WeightedConfiguration (S : Spectrum Z) (I : Type*) where
  w : I → ℝ
  ψ : I → I → Z → ℝ
  adj (i j) : Z.adj (ψ i j) = ψ j i
  self (i) : ψ i i = 0

namespace WeightedConfiguration
variable (g : WeightedConfiguration S I) (s : Finset I)

structure Spare (δ : I → ℝ) : Prop where
  divisor : ∀ i ∈ s, ∀ j ∈ s, S.Divisor (g.ψ i j)
  margin : ∃ m : I → I → ℝ, (∀ i ∈ s, ∀ j ∈ s, S.Margin (g.ψ i j) (m i j) (m j i)) ∧ ∀ i ∈ s, ∑ j ∈ s, (mass (g.ψ i j) + m i j) + δ i < g.w i

abbrev Room : Prop := g.Spare s 0

def extend (x : I → Z → ℝ) (a : ℝ) : WeightedConfiguration S (Option I) where
  w := Option.elim' (a + ∑ i ∈ s, comass (x i)) fun i => g.w i + mass (x i)
  ψ := Option.elim' (Option.elim' 0 fun i => Z.adj (x i)) fun i => Option.elim' (x i) (g.ψ i)
  adj := by rintro (_ | i) (_ | j) <;> simp [g.adj, Rules.adj_adj]
  self := by rintro (_ | i) <;> simp [g.self]

variable (S) in
def trace : Zeros.ThetaDivisorTraces.Trace (Unitization ℝ S.N) where
  t := ⟨⟨fun x => x.fst + N.τ x.snd, fun _ _ => by simp; ring⟩, fun _ _ => by simp; ring⟩
  one := by simp
  comm x y := by simp [N.τ_comm x.snd]; ring

theorem trace_apply (x) : (trace S).t x = x.fst + N.τ x.snd := rfl
@[simp] theorem trace_inr (x : S.N) : (trace S).t x = N.τ x := by simp [trace_apply]

def outer (x v : I → S.N) (i j : I) : Unitization ℝ S.N := (x i * star (v j) : S.N)

variable [DecidableEq I]

theorem det_mem_forms {s : Finset I} {i} (m : i ∈ s) (M) :
    (fun x => DeterminantCycleExpansion.det (trace S) s (Function.update M i (outer x x i))) ∈ forms (I → S.N) := by
  convert (Form.ofBil (E := I → S.N) (LinearMap.mk₂ ℝ (fun x v => ∑ j ∈ s, (trace S).t (outer x v i j * DeterminantCycleExpansion.cof (trace S) s M j i)) ?_ ?_ ?_ ?_) ?_).mem
  · exact DeterminantCycleExpansion.det_update _ m ..
  all_goals intros; simp [outer, -Unitization.inr_mul, add_mul, mul_add, sum_add_distrib, mul_sum, smul_mul_assoc, mul_smul_comm]

def mat (i j : I) : Unitization ℝ S.N := if i = j then (g.w i - ∑ k ∈ s, mass (g.ψ i k)) • 1 else S.classOf (g.ψ i j)

def rank : ℝ := DeterminantCycleExpansion.det (trace S) s (g.mat s)

def degree : Form (I → S.N) := ⟨fun x => -DeterminantCycleExpansion.der (trace S) s (g.mat s) (outer x x), by
  convert neg_mem (sum_mem fun i m => det_mem_forms (s := s) m (g.mat s)); simp [DeterminantCycleExpansion.der]⟩

def chern : Form (I → S.N) := (g.rank s)⁻¹ • g.degree s

def chi (x : I → S.N) : Form (I → S.N) := ⟨fun v => DeterminantCycleExpansion.der₂ (trace S) s (g.mat s) (outer x x) (outer v v), by
  convert sum_mem (t := s) fun i _ => sum_mem (t := s.erase i) fun j m => det_mem_forms (mem_of_mem_erase m) (Function.update (g.mat s) i (outer x x i))
  simp only [DeterminantCycleExpansion.der₂, Finset.sum_apply]⟩

def mixed (x v : I → S.N) : S.N := -∑ j ∈ s, ∑ i ∈ s, ((star (x j) : S.N) * DeterminantCycleExpansion.cof (trace S) s (g.mat s) j i * (v i : S.N) : Unitization ℝ S.N).snd

def kappa (x v : I → S.N) : S.N := (g.rank s)⁻¹ • g.mixed s x v

def error (x v : I → S.N) : ℝ := g.chi s x v / g.rank s - (g.chern s x * g.chern s v - ‖g.kappa s x v‖ ^ 2)

section
omit [DecidableEq I]
variable {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} (F : I → Axis c) (s : Finset I)

def states (ψ : I → I → Z → ℝ) : L.Sub Unit := s.inf fun j => s.inf fun i => (F j).Γ ((F i).K (ψ i j))

def ambient (w : I → ℝ) (x : I → Z → ℝ) : L.Sub Unit := s.inf fun i => (F i).K (x i) ⊓ (F i).T (w i + mass (x i))

def along (g : WeightedConfiguration S I) (F : I → Axis c) (s : Finset I) (x : I → Z → ℝ) : L.Sub Unit := states F s g.ψ ⊓ ambient F s g.w x

structure Fits [c.Spectral] (w : I → ℝ) (x : I → Z → ℝ) : Prop where
  disjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (F i).sites (F j).sites
  divisor : ∀ i ∈ s, c.spectrum.Divisor (x i)
  le : ∀ i ∈ s, w i + mass (x i) ≤ (F i).width

end

def spread (V : Submodule ℝ S.N) : ℝ :=
  |Classical.epsilon fun C => ∀ f, S.FinTest f → S.classOf f ∈ V → ∀ δ > 0, S.Margin f δ (C * ‖S.classOf f‖ ^ 2 / δ)|

variable (S) in
structure Bond where
  ψ : Z → ℝ
  divisor : S.Divisor ψ
  adj : Z.adj ψ = ψ
  small : ∃ m, S.Margin ψ m m ∧ mass ψ + m < 1 / 2
  large : 3 / 4 < (1 - mass ψ) ^ 2 - ‖S.classOf ψ‖ ^ 2

variable (I) in
structure Matching where
  p : I → I
  invol (i) : p (p i) = i
  w : I → ℝ
  pos (i) : 0 < w i
  one (i) : p i ≠ i → w i = 1

def Matching.Closed (m : Matching I) (s : Finset I) : Prop := ∀ i ∈ s, m.p i ∈ s

def Matching.size (m : Matching I) (x : I → S.N) (i : I) : ℝ := (‖x i‖ ^ 2 + ‖x (m.p i)‖ ^ 2) / m.w i

namespace Bond
variable (b : Bond S)

def a : ℝ := 1 - mass b.ψ
def cls : S.N := S.classOf b.ψ
def rank : ℝ := b.a ^ 2 - ‖b.cls‖ ^ 2

def gas (m : Matching I) : WeightedConfiguration S I where
  w := m.w
  ψ i j := if j = m.p i ∧ i ≠ j then b.ψ else 0
  adj i j := by have := m.invol; split_ifs <;> first | exact b.adj | (ext; simp [Flow.adj]; done) | grind
  self := by simp

end Bond
end WeightedConfiguration
end GaussianFoundations.Points.Construction
