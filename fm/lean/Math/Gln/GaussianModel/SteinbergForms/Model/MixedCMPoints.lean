import Gln.GaussianModel.SteinbergForms.Model.GeneratorLabels
import Gln.GaussianModel.SteinbergForms.Theta.Adic.Family
import Gln.GaussianModel.SteinbergForms.Deformation.Defs

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Motives Maass RankTwoForms SteinbergRankThree.Half Theta CM Deform
open SteinbergRankThree (AdicField)

variable [Datum] {σ : Scale} (K : Lin) [Tensor K]

def CM.adicFamily [Complete K] [SteinbergRankThree.AdicAction σ K] (num : Qbar →+* Cl) (s : Set Abelian.Col) (g : (Full D)ˣ) (B : GL (Fin n) Qbar) (t : ℝ) : Family K D :=
  (((polarised s g B).scale t).adic K num).comap (torsion g)

variable [ValuedField K] [AdicField σ K] (num : Qbar →+* Cl)

abbrev Model.special (g h : (Full D)ˣ) (r : Width) : Family K D := adicFamily K num {column} (g * (Model.label h r).1) 1 (Model.label h r).2

def HasDeformations (z : Hs₂) (t : (Full D)ˣ) : Prop := ∀ (α : Type) [Fintype α] (site : α → D), (∃ k, ∀ a, addrLevel ^ k • site a ∈ lattice 1) → ∀ R > (0 : ℝ),
  ∃ c, ∀ h, Model.Plain h → modulus h = 1 → ∃ B : Bounds, B.C ≤ c ∧ ∀ w ∈ Set.Icc R⁻¹ R, ∀ ν : α → ℝ, (∀ a, |ν a| ≤ R) → ∀ r : Width, r.Pos → r 0 ≤ r 1 →
    ∃ X : Deformation (Option α) K 6 B r, (∀ g u : G, G.toGc u ∈ realFactor.rotations → X.fibre (g * u) = X.fibre g) ∧
      ∀ g : NormOneGroup D FullAdeleRing, g.1 ∈ fits {column} → (X.fibre (Full.toG g) 1 z).Computes ((Model.special K num (t * g.1) h r w).comap fun a => (site a, ν a))

end SteinbergForms
