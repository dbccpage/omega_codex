import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Packing
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.MatrixAsOperator
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (toMap)

structure Chart (n : ℕ) where
  [datum : SteinbergRankThree.Datum]
  K : Lin
  [tensor : Tensor K]
  [valued : ValuedField K]
  Y : Fibre n K
  scale : Fin 2 → ℝ
  swap : Equiv.Perm (Fin 2)
  scale_pos (k) : 0 < scale k

attribute [instance] Chart.tensor Chart.valued

variable {n : ℕ} [NeZero n] {ι a b : Type} [Fintype a] [Fintype b]

namespace Chart
variable (C : Chart n)

abbrev Pt := letI := C.datum; C.Y.Pt
abbrev Fun := C.Pt → Bop C.K
abbrev sites := letI := C.datum; C.Y.sites
abbrev mean : Weight C.Pt := letI := C.datum; C.Y.gauss.mean

def div (w : Fin 2 → ℝ) := letI := C.datum; Divisor.std n fun k => C.scale k * w (C.swap k)

def IsForm (w : Fin 2 → ℝ) (f : C.Fun) : Prop := letI := C.datum; C.Y.Integral (C.div w) f ∧ Off C.sites f

def length (θ : ℝ) (f : Matrix a b C.Fun) : ℝ := C.mean fun y => len ((toMap (f.map (· y))).act (ball 0) ⊓ ball (-1)) (ball θ)

def image (θ : ℝ) (v w : Fin 2 → ℝ) (f : Matrix a b C.Fun) : ℝ := letI := C.datum
  len ((Lin.Map.matrix fun i j => C.Y.act (C.div v) (C.div w) (f i j)).act (ball 0)) (ball θ) / rk (C.Y.frame (C.div 1))

def size (θ : ℝ) (f : C.Fun) : ℝ := C.mean fun y => lenIn (-1) θ (f y)

def Narrow (θ η : ℝ) (f : C.Fun) : Prop := C.IsForm (fun _ => η) f ∧ θ - η ≤ C.size θ f

end Chart

variable (C : ι → Chart n)

abbrev Tuple := ∀ p, (C p).Fun

variable {C} in
def Tuple.Above (f : Tuple C) (t : ℝ) : Prop := ∀ p y, (f p y).lattice ≤ ball t

variable {C} in
def Tuple.HasValuesOnCountablePart (f : Tuple C) (S : Set Site) : Prop := ∃ U ⊆ S, U.Countable ∧ ∀ p y, (f p y).On U

structure Rational where
  Near : ℝ → Tuple C → Prop
  mono {ε δ f} : Near ε f → ε ≤ δ → Near δ f
  add {ε δ f g} : Near ε f → Near δ g → Near (ε + δ) (f + g)
  mul {ε δ f g} : Near ε f → Near δ g → Near (ε + δ) (f * g)
  perm {ε f} (g : Equiv.Perm Site) : Near ε f → Near ε (g • f)
  size_le {ε f} : Near ε f → f.Above 0 → ∀ p q, ∀ θ ≥ 1, (C p).size θ (f p) ≤ (C q).size θ (f q) + θ * ε
  F : Lin
  [tensor : Tensor F]
  [valued : ValuedField F]
  emb (p) : SitedFieldEmbedding F (C p).K
  scales (p) : IsScalingEmbedding (emb p) 1
  flip (J : Type) [Finite J] : ∀ ε > 0, ∃ ε' > 0, ∀ (f : J → Tuple C) (g : Equiv.Perm Site), (∀ j, Near ε' (f j) ∧ (f j).HasValuesOnCountablePart .univ) →
    ∃ Θ : F.Sub (Unit ⊕ Unit), Hall.Unimodular Θ ∧ IsPacking Θ ∧
      ∀ j p, ((C p).mean fun y => dist (turn (emb p Θ) (Bop.val (f j p y)).graph) (Bop.val (g • f j p y)).graph) ≤ ε
  const {f : Tuple C} (c : F.Sub (Unit ⊕ Unit)) : (∀ p y, (Bop.val (f p y)).graph = emb p c) → ∀ ε > 0, Near ε f
  inverse : ∀ θ > 0, ∀ ε > 0, ∃ ε' > 0, ∀ f, Near ε' f → f.Above 0 → f.HasValuesOnCountablePart .univ → (∀ p, θ - ε' ≤ (C p).size θ (f p)) →
    ∃ g, Near ε g ∧ g.Above (-ε) ∧ g.HasValuesOnCountablePart .univ ∧ ∀ p, (C p).size θ (g p * f p - 1) ≤ ε

attribute [instance] Rational.tensor Rational.valued
variable {C}

def Rational.Reaches (Q : Rational C) (θ η ε : ℝ) (w : Fin 2 → ℝ) (N : ℕ) (q F : Tuple C) (a a' : ℝ) : Prop :=
  ∃ h s c : Fin N → Tuple C, (∀ i, Q.Near η (h i) ∧ (h i).Above (-η) ∧ (h i).HasValuesOnCountablePart .univ) ∧ ∀ p,
    (∀ i, (C p).Narrow θ η (c i p) ∧ (C p).IsForm (w + fun _ => ε) (s i p) ∧ (C p).size θ (s i p - q p * h i p * c i p) ≤ η) ∧
    (C p).length θ (.of fun (_ : Unit) i => F p * h i p) ≤ a * θ ∧
    ∀ u r v, (C p).IsForm (fun _ => a') u ∧ θ - a' * θ ≤ (C p).size θ u → (C p).IsForm v r → (C p).length θ !![F p * u; r] ≤ (C p).size θ r + a' * θ →
      θ * (∏ k, w k) ^ (n - 1) ≤ (C p).image θ w (w + v) !![r] + (C p).image θ (fun _ => ε) (w + fun _ => 2 * ε) (.of fun (_ : Unit) i => s i p) + a * θ

def Rational.SpansAt (Q : Rational C) (θ : ℝ) (w : Fin 2 → ℝ) (a a' : ℝ) : Prop :=
  ∃ᶠ ε : ℝ in nhdsWithin 0 (.Ioi 0), ∃ N, ∃ᶠ η : ℝ in nhdsWithin 0 (.Ioi 0), ∃ η' > 0,
    ∀ (F : Tuple C) (S : Set Site), S.Countable → Q.Near η' F → F.Above 0 → F.HasValuesOnCountablePart S → (∀ p, F.HasValuesOnCountablePart (C p).sitesᶜ) →
      ∃ q : Tuple C, q.Above (-η) ∧ q.HasValuesOnCountablePart Sᶜ ∧ (∀ p, θ - η ≤ (C p).size θ (q p)) ∧ Q.Reaches θ η ε w N q F a a' ∧ Q.Reaches θ η ε w N q 0 ε 0

def Rational.Spans (Q : Rational C) : Prop := ∀ w : Fin 2 → ℝ, (∀ k, 0 < w k) → ∀ a > 0, ∃ a' > 0, ∀ θ ≥ 1, Q.SpansAt θ w a a'

end SteinbergForms.Canonical
