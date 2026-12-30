import Gln.GaussianModel.Foundations.Moduli.Germ.Defs
import Gln.GaussianModel.Foundations.Moduli.Germ.Limit
import Gln.GaussianModel.Foundations.Moduli.Regular.Defs

noncomputable section
namespace GaussianFoundations.Moduli.Germ
open Filter Topology Set Rules GaussianFoundations.Flow
variable {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) (ℓ : ℝ) {I : Type} (𝒰 : Ultrafilter I) (Ω : I → Lin) [∀ n, Tensor (Ω n)]

def θ (z h : ℝ) (σ : line) : ℝ := (Icc z (z + h)).indicator (fun ξ => Real.exp (-ξ)) (line.pos σ)

structure Admissible (z₁ z₂ a : ℝ) (ψ : line → ℝ) : Prop where
  fin : c.square.Fin ψ
  continuous : Continuous ψ
  near {σ} : ψ σ ≠ 0 → |line.pos σ - (z₁ - z₂)| ≤ ℓ / 3
  order : Real.exp z₁ * ψ (line.real (z₁ - z₂)) = a

structure Germs where
  point (n : I) : c.Valued (Ω n)
  leg : I → Fin 4 → Rules.Factor c.square
  z : Fin 4 → ℝ
  h : I → Fin 4 → ℝ
  pos : 0 < ℓ
  regular (n) : c.IsRegular (point n)
  free (n) : c.Free ℓ (point n)
  isLeg (n i) : c.IsLeg (leg n i)
  disjoint (n) {i j} : i ≠ j → Disjoint (leg n i).sites (leg n j).sites
  h_pos (n i) : 0 < h n i
  shrinks (i) : Tendsto (h · i) 𝒰 (𝓝 0)
  wide (W : (Fin 4 → ℝ) → ℝ) (i) : ∀ᶠ n in 𝒰, W (h n) ≤ (leg n i).width

namespace Germs
variable {c ℓ 𝒰 Ω} (g : Germs c ℓ 𝒰 Ω)

def x (i : Fin 4) (a : ℝ) (n : I) : (Ω n).Sub Unit := g.point n ((g.leg n i).K (max a 0 • θ (g.z i) (g.h n i)))

def D (i j : Fin 4) (ψ : line → ℝ) (n : I) : (Ω n).Sub Unit := g.point n ((g.leg n j).Γ ((g.leg n i).K ψ))

def floor (R : Fin 4 → ℝ) (n : I) : (Ω n).Sub Unit := Finset.univ.sup fun i => g.x i (R i) n

end Germs

class FormFamily : Prop where
  admissible {ℓ : ℝ} (z₁ z₂ : ℝ) : 0 < ℓ → ∃ ψ, Admissible c ℓ z₁ z₂ 1 ψ
  out {ℓ N : ℝ} {I : Type} {𝒰 : Ultrafilter I} {Ω : I → Lin} [∀ n, Tensor (Ω n)] (g : Germs c ℓ 𝒰 Ω) (χ : Fin 4 → Fin 4 → line → ℝ) :
    0 < N → (∀ j i, j < i → Admissible c ℓ (g.z j) (g.z i) 1 (χ j i)) →
    ∃ (α : Type) (_ : Lattice α) (_ : BoundedOrder α) (_ : RankLattice α) (_ : CompleteSpace α) (Λ : Limit 𝒰 (g.floor (side N)) α) (lies e : _),
      IsFamily N lies e ∧ (∀ i a, e i i a = Λ.lim (g.x i a)) ∧ (∀ i j a, j < i → e i j a = Λ.lim (g.D j i (max a 0 • χ j i)))

end GaussianFoundations.Moduli.Germ
