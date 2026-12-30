import Gln.GaussianModel.MaassForms.Modular.Surface.Defs
import Gln.GaussianModel.MaassForms.Line.Defs
import Gln.GaussianModel.MaassForms.RichFields.DirectIntegral

noncomputable section
namespace Maass.Modular
open GaussianFoundations GaussianFoundations.Galois Adelic Lamination Line Descent Filter Topology MeasureTheory
open scoped MatrixGroups

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Lin} [Tensor k]

variable (ℓ) in
def dilation (t : ℝ) : GL (Fin 2) (𝔸 ℓ) := realGL (.scalar _ (.mk0 _ (Real.exp_ne_zero (t / 2))))

variable (k) in
structure Marks where
  J : Type
  [finite : Fintype J]
  shape : J → Shape
  mark : J → k.Sub Unit
  fits (j) : Fits 1 1 (shape j)
  disjoint : Pairwise fun j j' => ∀ u, shape j u = 0 ∨ shape j' u = 0
  mass_le : ∑ j, ∫ u, shape j u ≤ 1

attribute [instance] Marks.finite

abbrev Marks.problem (M : Marks k) (g : GL (Fin 2) (𝔸 ℓ)) : Problem k (Shift ℓ) (Plane ℓ) :=
  .range fun j => (modulus g • pull g (Shape.div ℓ (M.shape j)), M.mark j)

variable (k) in
structure Design extends Marks k where
  window : Shape
  window_nonneg (u) : 0 ≤ window u
  integral_window : ∫ u, window u = 1
  unmarked (u) : window u ≠ 0 → 2 ≤ ‖u‖
  label : Label k ((Fin 2 → ℝ) × ℝ)
  law_eq : label.law = (volume.withDensity fun u => .ofReal (window u)).prod (volume.restrict (.Ioo 0 1))
  apart : ∃ R : Set Site, label.In (On R) ∧ ∀ j, On Rᶜ (mark j)

variable [Complete k]

def Design.In (𝒟 : Design k) (F : SubField k) : Prop := (∀ j, F (𝒟.mark j)) ∧ 𝒟.label.In F.toClass

def Design.value (𝒟 : Design k) (Λ : Curve k (Shift ℓ) (Plane ℓ)) (g : GL (Fin 2) (𝔸 ℓ)) : k.Sub Unit :=
  𝒟.label.integral fun p => step Λ (𝒟.problem g) p.2 (g⁻¹ • realAddr ℓ p.1)

def Unstable (Λ : Curve k (Shift ℓ) (Plane ℓ)) (F : SubField k) : Prop := ∃ c > 0, ∀ δ > 0, ∀ K : Set SL(2, ℝ), IsCompact K → ∃ M : Marks k,
  (∀ j, F (M.mark j)) ∧ (∀ Y, rk Y / 2 - ∑ j, (∫ u, M.shape j u) * exc Y (M.mark j) ≤ δ) ∧ ∀ r ∈ K, c ≤ count Λ (M.problem (realGL r)) (1 / 2)

class Algebraic : Prop where
  out {ℓ : ℕ} [Fact ℓ.Prime] {k : Lin} [Tensor k] [Complete k] [IsRich k] {Z : InvariantVertexPoints ℓ} {C : Curve k (𝔾 ℓ) Z.Pt} {I : Type} {z : I → Z} {Λ c}
    (𝒟 : Design k) : HasSurface C z Λ c → 0 < c → (∀ i, Multiplies (Λ i)) → ∃ (b h : ℝ) (m : ℝ → Modulus (𝔾 ℓ)), (∀ t ≥ 0, m t = m 0) ∧
      ∀ t O A, (∀ x ∈ O, ∃ i, ∃ g : AdelicGLRationalDet ℓ, x = pt (cls g) (z i) ∧ A x = 𝒟.value (Λ i) (dilation ℓ t * g)) → HasSections C O A b (h * Real.exp t) (m t)

class Nonconstant : Prop where
  out {ℓ : ℕ} [Fact ℓ.Prime] {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] {F : Quadratic ℓ E}
    {k : Lin} [Tensor k] [Complete k] [IsRich k] {𝒜 : Adic σ E k} {m} {Z : InvariantVertexPoints ℓ} {C : Curve k (𝔾 ℓ) Z.Pt} {I : Type} {z : I → Z} {Λ c i}
    {K : SubField k} : HasSurface C z Λ c → 0 < c → IsLine F 𝒜 m (Λ i) → Multiplies (Λ i) → K.Rich → Unstable (Λ i) K →
    Tendsto (fun r => pt (real r) (z i)) (cocompact _) (far (𝔾 ℓ) Z.Pt) →
      ∃ 𝒟 : Design k, 𝒟.In K ∧ ∀ Y, ¬Tendsto (fun r : SL(2, ℝ) => 𝒟.value (Λ i) (realGL r)) (cocompact _) (𝓝 Y)

end Maass.Modular
