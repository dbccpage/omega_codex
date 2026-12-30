import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.HammingSubspaces
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Centres
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.Lemmas
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.Defs

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Multi
variable {A A' : Multi} {n : ℕ}

def Multi.point (A : Multi) (j : Fin n) : Centre (A.ground j) ((A.gen n).ground j) :=
  ⟨(A.diag _).ground j, (Fun.value A.k j).toPartialFieldEmb _, fun X => Fun.value_const j X⟩

structure Origins (A : Multi) where
  of (j : ℕ) : Origin (A.ground j)

namespace Origins
variable (O : Origins A) (u : ℕ → ℕ) (s : Finset (Fin n)) (B : Ball)

abbrev map (g : A.Hom A') : Origins A' := ⟨fun j => (O.of j).map (g.ground j)⟩

def Small : Prop := ∀ j, (O.of j).Small B

def vanishing (E : Multiset Member) (j : Fin n) : SubsystemClass (MultiSurfaceFunctions n (A.gen n).k) :=
  (Fun.value (A.gen n).k j).subsystemMap ((A.point j).vanishing ((O.of j).prod E))

def ham (m : ℕ) : SubsystemClass (MultiSurfaceFunctions n (A.gen n).k) := among (m • s.val.map (O.vanishing B.members)) ⌈B.radius * m⌉₊

variable [NeZero n]

def whole : NS (A.scaled u n) := ∑ j ∈ s, A.pullback u j ((A.S j).cls ((O.of j).prod B.members))

def ball : NS ((A.gen n).scaled u n) := divisor _ fun i => O.ham s B (u i)

def mass : ℝ := -Cyc.deg ((A.gen n).scaled u n) (O.ball u s B ^ (2 * s.card) * ∏ j ∈ sᶜ, (A.gen n).pt u j) / (2 * s.card).factorial

end Origins
end RankTwoForms.Hybrid
