import Gln.GaussianModel.RationalPoints.Isotropic.Labels
import Gln.GaussianModel.RationalPoints.Isotropic.PointPairings
import Gln.GaussianModel.RationalPoints.Isotropic.UltrafilterField
import Gln.GaussianModel.RationalPoints.Duality.Defs
import Gln.GaussianModel.RationalPoints.ProfileCalculus.Defs

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Galois Filter Topology Zeros
variable {k : Type} [Field k] [Ground k] {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Module k L'.M] [Scalars k L'] {Z : Flow}
  (c : Curve L Z) {I n : Type} {𝒰 : Ultrafilter I} {d : ℕ}

structure IsIsotropic (Λ : CopyLimit 𝒰 L L') (P : Point k L') (G : Labels L' d) (π : Z → Matrix n n ℂ) : Prop where
  rational : Λ.K c (P line)
  taut : P.Taut
  on : On (G.sites {(true, 0)}) (P line)
  neutral (a b) : (entry G.g a b).In ((Λ.cls fun _ => c.Alg) ⊓ Neutral)
  strict (a b) : (entry G.g (false, a) (false, b)).In (Λ.C c)
  preserves : G.g.Inv (P line)
  pairing {B B' p} {u u' : Label L' Prop} : Disjoint B B' → G.Takes p (true, 0) (true, 1) → G.Window (Λ.C c) 0 B u → G.Window (Λ.C c) 1 B' u' →
    ∃ f : Matrix n n ℂ →ₗ[ℝ] ℂ, f (π 1) = ∫ x, x ∂(entry G.g (true, 0) (true, 1)).lawOn (u {x | x} ⊓ u' {x | x}) ∧
      ∀ {z : I → Z} {ζ} (t : Tendsto z 𝒰 (𝓝 ζ)), ((P.window u).push (Λ.tr c t).toPHom).pairing ((P.copy p).window u') = √(Z.exp ζ) * f (π ζ)

variable (k) [Module k L.M] [Scalars k L]

def HasIsotropic (d : ℕ) (π : Z → Matrix n n ℂ) : Prop :=
  ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (L' : Lin) (_ : World L') (_ : Module k L'.M) (_ : Scalars k L')
    (Λ : CopyLimit 𝒰 L L') (_ : Λ.KeepsScalars k) (P : Point k L') (G : Labels L' d), IsIsotropic c Λ P G π

open Classical in
def Theorem12_4 [c.Spectral] : Prop := (∀ χ t, ∃ n : ℕ, c.spectrum.m χ t = n) →
  ∀ χ t, c.spectrum.m χ t ≠ 0 → ∃ (σ : URep Z) (s : ℝ), σ.Irreducible ∧
  (σ.char = χ ∧ s = t ∨ star σ.char = χ ∧ -s = t) ∧ ∃ (e : Matrix σ.ι σ.ι ℂ) (d : ℕ), IsStarProjection e ∧ e ≠ 0 ∧
    e ∈ Submodule.span ℝ (Set.range (UnitaryFlowRepresentation.twist σ s)) ∧ (if star σ.char = σ.char ∧ s = 0 then 1 else 2) * c.spectrum.m σ.char s * e.trace.re ≤ d ∧
      HasIsotropic k c d fun z => e * UnitaryFlowRepresentation.twist σ s z * e

end GaussianFoundations.Points.Isotropic
