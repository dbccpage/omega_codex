import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.EulerProduct.Order

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Euler

open NumberField GaussianFoundations.Ideles ComplexConjugate
open MeasureTheory hiding integral
open Statement (Eigenform)

variable [Datum]

open Classical in
def dirichlet (v : Place E) (χ : Char (v.adicCompletion E)) (a : v.adicCompletion E) : ℂ :=
  if depth v χ = 0 then 1 else if h : ‖a‖ = 1 then χ (.mk0 a fun z => by simp [z] at h) else 0

def outside (f : Eigenform E D) (χ : Global) : AdelicAlgebra → ℂ :=
  Set.indicator (order f) fun x => ∏ᶠ (v) (_ : v ∉ f.S), dirichlet v ((Local.prime v).comp χ) (ev v (reducedNorm₂ x))

def product (f : Eigenform E D) (χ : Global) (s : ℂ) : ℂ :=
  ∏' v : {v // v ∉ f.S}, ∏ i, (1 - f.α v i * value χ v * (pnorm v.1 : ℂ) ^ (-s))⁻¹

def Inside (f : Eigenform E D) (Φ : AdelicAlgebra → ℂ) : Prop := ∀ v h x m, Φ (x + emb (f.ι v h) m) = Φ x

def Reduces (f : Eigenform E D) (c : ℂ) (H : AdelicAlgebraˣ → ℂ) : Prop := Integrable H → ∫ g, H g = c * ∫ g in core f, H g

class HasEuler : Prop where
  hasProd (f : Eigenform E D) (χ) {s : ℂ} : 5 < s.re →
    HasProd (fun v : {v // v ∉ f.S} => ∏ i, (1 - f.α v i * value χ v * (pnorm v.1 : ℂ) ^ (-s))⁻¹) (product f χ s)
  ne_zero (f χ) {s : ℂ} : 5 < s.re → product f χ s ≠ 0
  direct {f Φ} (χ) {s : ℂ} (x y : AdelicAlgebraˣ) : 5 < s.re → Inside f Φ → (∀ v h, mat (f.ι v h) y = 1) → Reduces f (product f χ s)
    fun g => Φ g * conj (outside f χ g) * (f.φ (x * g * y : AdelicAlgebraˣ) * χ (det g)) * (size g : ℂ) ^ (s + 1)
  dual {f Φ} (χ) {s : ℂ} (x y : AdelicAlgebraˣ) : 5 < s.re → Inside f Φ → (∀ v h, mat (f.ι v h) y = 1) → Reduces f (conj (product f χ (conj s)))
    fun g => Φ g * outside f χ g * (f.φ (x * g⁻¹ * y : AdelicAlgebraˣ) * χ (det g⁻¹)) * (size g : ℂ) ^ (s + 1)

end SteinbergRankThree.Analysis.Standard.Euler
