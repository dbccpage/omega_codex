import Gln.GaussianModel.RationalPoints.Construction.Peeling.SectionDegrees
import Gln.GaussianModel.RationalPoints.Construction.Configurations.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finset Lin.Sub Filter Topology
variable {L : Lin} [World L] {ι I : Type} [Finite ι]

structure Regular.Tame (A : L.Sub Unit) (X : L.Sub ι) : Prop where
  bdl : Bdl X
  ge : ∃ K, SlopesGe 0 ⊥ X K
  le : ∃ K, SlopesLe 0 X (A.pow ι) K

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z}

variable (c) in
def Regular.fresh : Filter (Axis c) := (cocountable : Filter Site).smallSets.comap Axis.sites

namespace Vars
variable [c.Spectral] (V : Vars c)

structure Exact (Y : L.Sub ι) (χ : (Axis c → c.spectrum.N) → (Axis c → c.spectrum.N) → ℝ) : Prop where
  sh : V.SubsheafClass Y
  le : Y ≤ V.amb.pow ι
  tame (x) : Regular.Tame (V.ev (V.lift x) V.amb) (V.ev (V.lift x) Y)
  sections {x D} (d : V.Lifts x D) : ∀ᶠ w in atTop, ∀ᶠ F in Regular.fresh c, ∀ (n : d.fits.wide.New F w) v,
    n.vars.Fin (Function.update v F 0) (F.Γ (V.ev D Y) ⊓ (F.T w).pow ι) ∧ n.q (V.ev D Y) v 0 = (w - V.ν D) * V.deg v Y + χ x v

def euler (Y : L.Sub ι) : (Axis c → c.spectrum.N) → (Axis c → c.spectrum.N) → ℝ := Classical.epsilon (V.Exact Y)

structure Presents (s : Finset I) (F : I → Axis c) (g : WeightedConfiguration c.spectrum I) (G : L.Sub Unit) : Prop where
  axes : V.axes = s.image F
  inj : Set.InjOn F s
  w : ∀ i ∈ s, V.w (F i) = g.w i
  room : g.Room s
  eq : G = WeightedConfiguration.states F s g.ψ ⊓ V.amb

def IsGas (G : L.Sub Unit) : Prop := ∃ (I : Type) (s : Finset I) (F : I → Axis c) (g : WeightedConfiguration c.spectrum I), V.Presents s F g G

variable (ι) in
structure RegularDirectSum where
  σ : Type
  [fintype : Fintype σ]
  C : σ → L.Sub ι
  G : σ → L.Sub Unit
  coef (a) : V.Coef (C a)
  gas (a) : V.IsGas (G a)
  direct : ∑ a, rk (C a) = rk (univ.sup C)

attribute [instance] RegularDirectSum.fintype

variable {V} in
def RegularDirectSum.sum (p : V.RegularDirectSum ι) (s : Finset p.σ) : L.Sub ι := s.sup fun a => p.C a ⊓ (p.G a).pow ι

def Regular (Y Y' : L.Sub ι) : Prop := ∃ (p : V.RegularDirectSum ι) (s t : Finset p.σ), s ⊆ t ∧ Y = p.sum s ∧ Y' = p.sum t

end Vars
end GaussianFoundations.Points.Construction
