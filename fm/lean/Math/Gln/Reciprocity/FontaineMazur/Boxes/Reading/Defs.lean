import Gln.Reciprocity.FontaineMazur.Boxes.CoefficientField
import Gln.Reciprocity.FontaineMazur.Traces.Information

noncomputable section

open Filter CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory

variable {Ω A D : Type} [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] [Finite D] [Nonempty D]
  {B : Boxes.Base}

def Boxes.Fills (t : ℕ) (ξ : Ω → B.Torus) : Prop :=
  ∀ a : B.Torus, B.ϖ ^ t • a = 0 → ∃ σ : Equiv.Perm Ω, ∀ x, ξ (σ x) = ξ x + a

namespace Traces.Points

variable (P : Points)

variable (A D) in
theorem isConeEmbedding_inl : IsConeEmbedding fun x : P.Point A => P.sum x (0 : P.Point D) :=
  ⟨fun _ _ => by simp⟩

def proj (x : P.Point (A × D)) : P.Point A := (P.isConeEmbedding_inl A D).nearest x

class Descends : Prop where
  proj_sum : ∀ {A D A' D' : Type} [Finite A] [Nonempty A] [Finite D] [Nonempty D] [Finite A']
    [Nonempty A'] [Finite D'] [Nonempty D'] (x : P.Point (A × D)) (y : P.Point (A' × D')),
    P.proj (P.relabel (Equiv.prodProdProdComm A D A' D') (P.sum x y)) = P.sum (P.proj x) (P.proj y)

def shiftedReading (t n : ℕ) (ξ : Ω → B.Torus) : P.Point Ω :=
  P.proj (P.info fun x : Ω × B.Digits n => (B.round t (ξ x.1 + B.read n .id x.2), x.2))

irreducible_def reading (t : ℕ) (ξ : Ω → B.Torus) : P.Point Ω :=
  limUnder atTop fun n => P.shiftedReading t n ξ

def IsTame (Λ : ℝ) (x : P.Point Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ (D : Type) (_ : Finite D) (_ : Nonempty D) (y : P.Point (Ω × D)) (a : ℝ≥0),
    P.IsMark y ∧ a * ‖y‖ ≤ Λ / ε ∧ dist x (a • P.proj y) ≤ ε

end Traces.Points

class Traces.Model.HasReadings (M : Traces.Model) : Prop extends M.Descends where
  height_proj : ∀ {A D : Type} [Finite A] [Nonempty A] [Finite D] [Nonempty D] {x : M.Point (A × D)},
    M.HeightLE x 0 → M.HeightLE (M.proj x) 0
  isClosed_constants : ∀ (Ω : Type) [Finite Ω] [Nonempty Ω], IsClosed {x : M.Point Ω | M.HeightLE x 0}

end FontaineMazurTheory
