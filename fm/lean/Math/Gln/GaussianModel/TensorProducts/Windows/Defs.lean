import Gln.GaussianModel.TensorProducts.FibreProductData

noncomputable section
namespace GaussianTensorProducts.Window
open Grand Grand.𝔸 MeasureTheory
open FormsAsCovers.Tube (points enter)
open FormsAsCovers.Graph (IsProgression)
open scoped RealInnerProductSpace

variable {n : ℕ} (c : Chain n) (x top ε : ℝ) (j : ℕ) (t : Fin n → Fin n → 𝔸)

def after (φ : Test (Fin n) ℝ) : ℝ := c.G φ - c.before 1 x φ

structure Over : Prop where
  whole : FormsAsCovers.Boundary.Bars.Whole c
  odd : c.zp 2 = 0
  out : ∃ (q : ℕ) (τ : ℝ → ℝ) (σ : ℝ), q.Prime ∧ 0 < c.zp q ∧ 0 < c.mirror.zp q ∧ IsProgression τ (Real.log q) (c.zp q) (c.mirror.zp q) ∧ Obeys c τ ∧
    |σ| ≤ 1 / 2 ∧ top ≤ τ σ

structure IsCut : Prop where
  atomic {s : ℝ} : s < x → s ∈ c.times 1
  clean {s : ℝ} {v} : s < x → v ∈ points c s → (∀ i, |v i| ≤ 3 / 5) → v = 0
  dirty : x ∈ c.times 1 → ∃ v ∈ points c x, v ≠ 0 ∧ ∀ i, |v i| ≤ 2 / 3

structure IsNear (i : Fin n) (u : Fin n → 𝔸) : Prop where
  int : finite u ∈ lattice (Fin n) 1
  low : ∀ k < i, |real u k| ≤ 2
  high : ∀ k ≥ i, |real u k - if k = i then 1 else 0| ≤ ε
  residue : ∀ k ≥ i, (finite u k - if k = i then 1 else 0) ∈ multiples 2

def Patch : Prop := ∀ i : Fin n, i < j → IsNear ε i (t i) ∧ ∃ s < x, t i ∈ c.group 1 s

def span : AddSubgroup (Euc (Fin n)) := .closure ((real <| t ·) '' {i | i < j})

def theta (φ : Test (Fin n) ℝ) : ℝ := ∑' v : span j t, φ (vec v 0)

def opens (u : Fin n → 𝔸) : ℝ := x - enter c (real u)

variable (n) in
structure Data where
  ε : ℝ
  alive : ℕ → Test (Fin n) ℝ
  unborn : ℕ → Test (Fin n) ℝ
  probe : ℕ → ℝ → Euc (Fin n) → Test (Fin n) ℝ
  closes : Chain n → ℝ → ℕ → (Fin n → Fin n → 𝔸) → Fin n → ℝ

def Data.depth (K : Data n) (j : ℕ) : ℝ :=
  if j < n then max (min (K.depth (j + 1)) (after c x (K.alive j)) - min (K.depth (j + 1)) (after c x (K.unborn j))) 0 else top
termination_by n - j

structure Data.Deep (K : Data n) : Prop where
  legs : Over c top
  cut : IsCut c x
  patch : Patch c x ε j t
  rank : j ≤ n
  nonneg : 0 ≤ ε
  small : ε ≤ K.ε
  pos : 0 < K.depth c x top j

variable (n) in
structure AdmissibleWindowData extends K : Data n where
  ε_pos : 0 < K.ε
  meanZeroTest_spec (k : ℕ) : (K.alive k).level ∣ 2 ∧ ∫ u, K.alive k u = 0 ∧ ∀ ξ, 0 ≤ Test.mirror (K.alive k) ξ
  unborn_spec (k : ℕ) : (K.unborn k).level ∣ 2 ∧ ∫ u, K.unborn k u = 0 ∧ ∀ ξ, 0 ≤ Test.mirror (K.unborn k) ξ
  windowTest_spec (j : ℕ) {W : ℝ} (ξ : Euc (Fin n)) : 2 ≤ W → (K.probe j W ξ).level ∣ 1 ∧ ∀ η, 0 ≤ Test.mirror (K.probe j W ξ) η
  integral_testFunction {j : ℕ} {W : ℝ} {ξ : Euc (Fin n)} {i : Fin n} : 2 ≤ W → i.1 < j → 1 / 2 ≤ |ξ i| → ∫ u, K.probe j W ξ u = 0
  gauge_windowTest_le (k : ℕ) : ∃ C : ℕ, ∀ j (W : ℝ) ξ, 2 ≤ W → ‖ξ‖ ≤ W → (K.probe j W ξ).gauge k ≤ W ^ C
  windowTest_decay (k : ℕ) : ∃ C, ∀ j (W : ℝ) ξ u (i : Fin n), 2 ≤ W → (1 + ‖real u‖ + if j ≤ i.1 then W * |real u i| else 0) ^ k * |K.probe j W ξ u| ≤ C
  simple : ∀ {c x top ε j t}, K.Deep c x top ε j t → x ∈ c.times 1 ∧ ∀ r, c.Atomic r
  mem_span : ∀ {c x top ε j t s v}, K.Deep c x top ε j t → s < x → v ∈ points c s → ε * ‖v‖ ≤ K.ε → (∀ i : Fin n, j ≤ i → |v i| ≤ 1 / 2) → v ∈ span j t
  closes_nonneg : ∀ c x j t i, 0 ≤ K.closes c x j t i
  exists_closes : ∀ {c x top ε j t}, K.Deep c x top ε j t → ∃ i : Fin n, i < j ∧ K.closes c x j t i = 0
  twice : ∀ {c x top ε j t} {i : Fin n}, K.Deep c x top ε j t → i < j → opens c x (t i) + K.closes c x j t i < K.depth c x top j →
    ∃ k : Fin n, k < j ∧ k ≠ i ∧ opens c x (t k) + K.closes c x j t k ≤ opens c x (t i) + K.closes c x j t i
  half (k : ℕ) : ∃ C, ∀ {c x top ε j t} {W : ℝ} {ξ} {i : Fin n}, K.Deep c x top ε j t → 2 ≤ W → ε * W ^ 2 ≤ K.ε → i < j →
    (∀ l : Fin n, l < j → |⟪ξ, real (t l)⟫ - if l = i then 1 else 0| ≤ K.ε) → letI θ := theta j t (K.probe j W ξ); 1 ≤ θ ∧
      ∀ D ∈ Set.Icc 0 (K.depth c x top j), |min (θ * D) (after c x (K.probe j W ξ)) - θ * min D (K.closes c x j t i)| ≤ C / W ^ k * D
  descend : ∃ k C, ∀ {c x top ε j t} {φ : Test (Fin n) ℝ} {N : ℕ}, K.Deep c x top ε (j + 1) t → φ.level ∣ N →
    (∀ ξ, Test.mirror φ ξ ≠ 0 → ∃ m : ℤ, ¬(c.leg : ℤ) ∣ m ∧ ∀ l : Fin n, l ≤ j → |N * ⟪real ξ, real (t l)⟫ - if l = j then (m : ℝ) else 0| < 1) →
      min (K.depth c x top (j + 1)) |after c x φ| ≤ C * (1 + φ.gauge k) * K.depth c x top j

variable {c x top j} (K : Data n)

theorem Data.depth_of_le (h : n ≤ j) : K.depth c x top j = top := by rw [depth]; simp [h.not_gt]

theorem Data.depth_of_lt (h : j < n) : K.depth c x top j =
    max (min (K.depth c x top (j + 1)) (after c x (K.alive j)) - min (K.depth c x top (j + 1)) (after c x (K.unborn j))) 0 := by rw [depth]; simp only [h, ite_true]

theorem Data.depth_nonneg (h : 0 ≤ top) : 0 ≤ K.depth c x top j := by rw [depth]; split <;> simp [h]

end GaussianTensorProducts.Window
