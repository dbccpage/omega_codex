import Gln.GaussianModel.AbcAndZeta.Foundations.Filtration.BusemannPairing
import Gln.ForMathlib.CatZeroCone.Embedding
import Gln.ForMathlib.Entropy.Uniform

noncomputable section

open Finset Real CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Traces

structure Points where
  Point : ∀ (Ω : Type) [Finite Ω] [Nonempty Ω], Type
  [cone : ∀ (Ω : Type) [Finite Ω] [Nonempty Ω], CatZeroCone (Point Ω)]
  relabel : ∀ {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B],
    A ≃ B → Point A → Point B
  relabel_relabel : ∀ {A B C : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite C]
    [Nonempty C] (e : A ≃ B) (e' : B ≃ C) x, relabel e' (relabel e x) = relabel (e.trans e') x
  inner_relabel : ∀ {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] (e : A ≃ B) x y,
    ⟪relabel e x, relabel e y⟫ = ⟪x, y⟫
  sum : ∀ {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B],
    Point A → Point B → Point (A × B)
  relabel_prodCongr : ∀ {A A' B B' : Type} [Finite A] [Nonempty A] [Finite A'] [Nonempty A']
    [Finite B] [Nonempty B] [Finite B'] [Nonempty B'] (e : A ≃ A') (e' : B ≃ B') x y,
    relabel (e.prodCongr e') (sum x y) = sum (relabel e x) (relabel e' y)
  relabel_prodAssoc : ∀ {A B C : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite C]
    [Nonempty C] x y z, relabel (.prodAssoc A B C) (sum (sum x y) z) = sum x (sum y z)
  relabel_prodComm : ∀ {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] x y,
    relabel (.prodComm A B) (sum x y) = sum y x
  inner_sum : ∀ {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] (x y : Point A)
    (x' y' : Point B), ⟪sum x x', sum y y'⟫ = ⟪x, y⟫ + ⟪x', y'⟫
  whole : ∀ (Ω : Type) [Finite Ω] [Nonempty Ω], Point Ω
  neg : ∀ (Ω : Type) [Finite Ω] [Nonempty Ω], Point Ω
  isOpposite : ∀ (Ω : Type) [Finite Ω] [Nonempty Ω], IsOpposite (whole Ω) (neg Ω)
  splits : ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] (x : Point Ω), Splits (whole Ω) (neg Ω) x
  norm_whole_sq : ∀ (Ω : Type) [Finite Ω] [Nonempty Ω], ‖whole Ω‖ ^ 2 = log (Nat.card Ω)
  relabel_whole : ∀ {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] (e : A ≃ B),
    relabel e (whole A) = whole B
  sum_whole : ∀ (A B : Type) [Finite A] [Nonempty A] [Finite B] [Nonempty B],
    sum (whole A) (whole B) = whole (A × B)
  carries : ∀ {A B A' B' : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype A']
    [Nonempty A'] [Fintype B'] [Nonempty B'] (e : A × B ≃ A' × B') (c : A × B → ℕ),
    (∀ x y, c x = c y → (x.1 = y.1 ↔ (e x).1 = (e y).1)) →
    dist (relabel e (sum (whole A) 0)) (sum (whole A') 0) ≤ 2 * √(univ.entropy c)

attribute [instance] Points.cone

variable {Ω A B : Type} [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] [Finite B] [Nonempty B]

namespace Points

variable (P : Points)

theorem isConeEmbedding_relabel (e : A ≃ B) : IsConeEmbedding (P.relabel e) := ⟨P.inner_relabel e⟩

theorem relabel_smul (e : A ≃ B) (a : ℝ≥0) (x : P.Point A) :
    P.relabel e (a • x) = a • P.relabel e x := (P.isConeEmbedding_relabel e).map_smul a x

theorem smul_sum (a : ℝ≥0) (x : P.Point A) (y : P.Point B) :
    a • P.sum x y = P.sum (a • x) (a • y) := by
  refine eq_of_norm_sq_add_norm_sq_le_two_mul_inner (le_of_eq ?_)
  simp only [← EuclideanCone.inner_self, CatZeroCone.inner_smul_left,
    EuclideanCone.inner_smul_right, P.inner_sum]
  ring

def IsMark (x : P.Point Ω) : Prop :=
  ∃ (A B : Type) (_ : Finite A) (_ : Nonempty A) (_ : Finite B) (_ : Nonempty B) (e : A × B ≃ Ω),
    x = P.relabel e (P.sum (P.whole A) 0) ∨ x = P.relabel e (P.sum (P.neg A) 0)

structure Pairing where
  onSample : ∀ (Ω : Type) [Finite Ω] [Nonempty Ω], BusemannPairing (P.Point Ω) 1
  relabel' : ∀ {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] (e : A ≃ B) y x,
    (onSample B).pair (P.relabel e y) (P.relabel e x) = (onSample A).pair y x
  sum' : ∀ {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] (y x : P.Point A)
    (y' x' : P.Point B), (onSample (A × B)).pair (P.sum y y') (P.sum x x') =
      (onSample A).pair y x + (onSample B).pair y' x'

def innerPairing : P.Pairing where
  onSample _ _ _ := .ofPoint 0
  relabel' e y x := by simp [BusemannPairing.ofPoint, P.inner_relabel]
  sum' y x y' x' := by simp [BusemannPairing.ofPoint, P.inner_sum]

namespace Pairing

variable {P} (β : P.Pairing)

def pair (y x : P.Point Ω) : ℝ := (β.onSample Ω).pair y x

def dis (x x' : P.Point Ω) : ℝ := √(‖x‖ ^ 2 + ‖x'‖ ^ 2 - 2 * β.pair x x')

def scale (δ : ℝ) (h : 0 < δ) : P.Pairing where
  onSample Ω _ _ := (β.onSample Ω).scale δ.toNNReal (inv_nonneg.2 h.le) (by simp [h.le, h.ne'])
  relabel' e y x := by simp only [BusemannPairing.scale, ← P.relabel_smul, β.relabel']
  sum' y x y' x' := by simp only [BusemannPairing.scale, P.smul_sum, β.sum', mul_add]

end Pairing

end Points

structure Model extends Points where
  Place : ℕ → Type
  [fintypePlace : ∀ p, Fintype (Place p)]
  [nonemptyPlace : ∀ p, Nonempty (Place p)]
  pairing : ∀ {p}, Place p → toPoints.Pairing
  pair_smul_le : ∀ {p}, p.Prime → ∀ (v : Place p) {Ω : Type} [Finite Ω] [Nonempty Ω] (y x : Point Ω)
    {a : ℝ≥0}, 1 ≤ a → (pairing v).pair y (a • x) ≤ a * (pairing v).pair y x
  HeightLE : ∀ {Ω : Type} [Finite Ω] [Nonempty Ω], Point Ω → ℝ → Prop
  height_nonneg : ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {x : Point Ω} {c}, HeightLE x c → 0 ≤ c
  height_mono : ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {x : Point Ω} {c c'},
    HeightLE x c → c ≤ c' → HeightLE x c'
  height_smul : ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {x : Point Ω} {c},
    HeightLE x c → ∀ a : ℝ≥0, HeightLE (a • x) (a * c)
  height_coneAdd : ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {x y : Point Ω} {c c'},
    HeightLE x c → HeightLE y c' → HeightLE (x ∔ y) (c + c')
  height_relabel : ∀ {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] {x : Point A} {c},
    HeightLE x c → ∀ e : A ≃ B, HeightLE (relabel e x) c
  height_sum : ∀ {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] {x : Point A}
    {y : Point B} {c c'}, HeightLE x c → HeightLE y c' → HeightLE (sum x y) (c + c')
  height_whole : ∀ (Ω : Type) [Finite Ω] [Nonempty Ω], HeightLE (whole Ω) 0
  height_neg : ∀ (Ω : Type) [Finite Ω] [Nonempty Ω], HeightLE (neg Ω) 0
  gradient : ∀ {Ω : Type} [Finite Ω] [Nonempty Ω], Finset ℕ → (∀ p, Place p → Point Ω) → Point Ω
  le_inner_gradient : ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {s : Finset ℕ}, (∀ p ∈ s, p.Prime) →
    ∀ (z : ∀ p, Place p → Point Ω) {y c}, HeightLE y c →
    ∑ p ∈ s, log p * 𝔼 v, (pairing v).pair y (z p v) ≤ ⟪y, gradient s z⟫ + c
  height_gradient : ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {s : Finset ℕ}, (∀ p ∈ s, p.Prime) →
    ∀ z : ∀ p, Place p → Point Ω, HeightLE (gradient s z)
      (∑ p ∈ s, log p * 𝔼 v, (pairing v).pair (gradient s z) (z p v) - ‖gradient s z‖ ^ 2)
  gradient_sum : ∀ {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] {s : Finset ℕ},
    (∀ p ∈ s, p.Prime) → ∀ (z : ∀ p, Place p → Point A) (z' : ∀ p, Place p → Point B),
    gradient s (fun p v => sum (z p v) (z' p v)) = sum (gradient s z) (gradient s z')

attribute [instance] Model.fintypePlace Model.nonemptyPlace

def window (w X : ℝ) : Finset ℕ := (Ico ⌈X⌉₊ ⌈exp w * X⌉₊).filter Nat.Prime

theorem mem_window {w X : ℝ} {p : ℕ} : p ∈ window w X ↔ p.Prime ∧ X ≤ p ∧ p < exp w * X := by
  simp [window, Nat.lt_ceil, and_comm]

def weight (s : Finset ℕ) : ℝ := ∑ p ∈ s, log p / p

namespace Model

variable (M : Model)

def atDepth {p : ℕ} (v : M.Place p) (δ : ℝ) : M.Pairing :=
  if h : p.Prime ∧ 0 < δ then (M.pairing v).scale δ h.2 else M.innerPairing

theorem atDepth_pair {p : ℕ} (hp : p.Prime) (v : M.Place p) {δ : ℝ} (h : 0 < δ) (y x : M.Point Ω) :
    (M.atDepth v δ).pair y x = (M.pairing v).pair y (δ.toNNReal • x) / δ := by
  rw [atDepth, dif_pos ⟨hp, h⟩, div_eq_inv_mul]
  rfl

def integral (s : Finset ℕ) (f : ∀ p, M.Place p → ℝ) : ℝ := ∑ p ∈ s, log p / p * 𝔼 v, f p v

def barycentre (z : ∀ p, M.Place p → M.Point Ω) (w b X : ℝ) : M.Point Ω :=
  (b * X)⁻¹.toNNReal • M.gradient (window w X) fun p v => (b * X / p).toNNReal • z p v

def eta (σ : ∀ p, M.Place p → Equiv.Perm Ω) (x : M.Point Ω) (w b X : ℝ) : M.Point Ω :=
  M.barycentre (fun p v => M.relabel (σ p v) x) w b X

structure HasFibres (C first : ℕ) (γ : ℝ) (σ : ∀ p, M.Place p → Equiv.Perm Ω) (x : M.Point Ω) :
    Prop where
  exists_fibre : ∀ {Λ w b ν : ℝ}, γ ≤ Λ → Λ⁻¹ ≤ w → w ≤ 1 → 0 < b → 0 < ν →
    ∃ (h : M.Point Ω) (exceptions : Finset ℕ), M.HeightLE h (b * Λ ^ C * (1 + ν) * ‖x‖ ^ 2) ∧
      ∑ p ∈ exceptions, log p ≤ Λ ^ C * (1 + ν⁻¹) ∧
      ∀ p : ℕ, p.Prime → first ≤ p → p ∉ exceptions → ∀ j : ℕ, 1 ≤ j →
        𝔼 v, (M.atDepth v (b * ν / (γ + log Λ) ^ C)).dis (M.eta σ x w b (p ^ j * ν))
          (M.relabel (σ p v ^ j) h) ≤ ‖x‖ / Λ
  of_large : ∀ {Λ w b ν : ℝ}, γ ≤ Λ → Λ⁻¹ ≤ w → w ≤ 1 → 0 < b → Λ ^ C ≤ ν →
    ∀ p : ℕ, p.Prime → first ≤ p → ∀ j : ℕ, 1 ≤ j →
      𝔼 v, (M.atDepth v (b * ν / (γ + log Λ) ^ C)).dis (M.eta σ x w b (p ^ j * ν))
        (M.relabel (σ p v ^ j) (M.eta σ x w b ν)) ≤ ‖x‖ / Λ

end Model

end FontaineMazurTheory.Traces
