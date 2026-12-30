import Gln.GaussianModel.SteinbergForms.Lifting.GradedModules
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Algebra.Operations

noncomputable section

namespace SteinbergForms.Lifting
open Finset
open scoped NNReal NNRat

abbrev Weight := Fin 2 → ℚ≥0

abbrev Exp (n : ℕ) := Fin 2 → Fin n → ℚ≥0

abbrev Val (n : ℕ) := {v : Fin 2 → Fin n → ℝ≥0 // ∀ k, ∃ i, v k i = 0}

namespace Exp

variable {n : ℕ}

def deg (e : Exp n) : Weight := fun k => ∑ i, e k i

def order {ι : Type} (P : ι → Exp n) (v : Val n) : ℝ≥0 := ⨅ j, ∑ k, ∑ i, P j k i * v.1 k i

def term (q : ℕ) (i : Fin n) : Exp n := ![Pi.single i q, Pi.single i 1]

end Exp

open Exp in
structure Scheme (n : ℕ) where
  B : Type
  [ring : Ring B]
  [algebra : Algebra ℚ B]
  form : Weight → (Val n → ℝ≥0) → Submodule ℚ B
  form_anti (w) : Antitone (form w)
  mul_mem {w w' φ φ' s s'} : s ∈ form w φ → s' ∈ form w' φ' → s * s' ∈ form (w + w') (φ + φ')
  mono : Exp n → B
  mono_zero : mono 0 = 1
  mono_add (e e') : mono (e + e') = mono e * mono e'
  mono_comm (e s) : Commute (mono e) s
  mono_mem (e) : mono e ∈ form e.deg (order fun _ : Unit => e)
  generates {N M : ℕ} (P : Fin (N + 1) → Exp n) (Q : Fin (M + 1) → Exp n) {d w : Weight} : (∀ j, (P j).deg = d) → (∀ j k, (Q j).deg k < w k) →
    ∀ s ∈ form (w + (N + 2) • d) (order Q + (N + 2) • order P),
      ∃ t : Fin (N + 1) → B, (∀ j, t j ∈ form (w + (N + 1) • d) (order Q + (N + 1) • order P)) ∧ s = ∑ j, mono (P j) * t j

namespace Scheme
open Exp

attribute [instance] ring algebra

variable {n : ℕ} (Y : Scheme n)

abbrev sec (w : Weight) : Submodule ℚ Y.B := Y.form w 0

theorem form_le (w φ) : Y.form w φ ≤ Y.sec w := Y.form_anti w zero_le

theorem mono_sec (e : Exp n) : Y.mono e ∈ Y.sec e.deg := Y.form_le _ _ (Y.mono_mem e)

abbrev forms : Forms Weight where
  B := Y.B
  sec := Y.sec
  one_mem := by convert Y.mono_sec 0; exacts [by ext; simp [deg], Y.mono_zero.symm]
  mul_mem h k := by simpa using Y.mul_mem h k

structure Cut (q : ℕ) where
  ϖ : Y.B
  ϖ_mem : ϖ ∈ Y.sec 0
  ϖ_comm (s) : Commute ϖ s
  ideal : Bool → ℚ≥0 → Weight → Submodule ℚ Y.B
  ideal_zero (p w) : ideal p 0 w = Y.sec w
  ideal_anti (p w) : Antitone (ideal p · w)
  mul_mem {p t t' w w' s s'} : s ∈ ideal p t w → s' ∈ ideal p t' w' → s * s' ∈ ideal p (t + t') (w + w')
  cover {p w w' s s'} : s ∈ ideal p 1 w → s' ∈ ideal (!p) 1 w' → ∃ r ∈ Y.sec (w + w'), s * s' = ϖ * r
  incidence : ∃ N : ℕ, ∀ ε > 0, ∃ δ : ℚ≥0, 0 < δ ∧ δ < ε ∧ ∀ i, ∃ c : Fin n → Y.B,
    (∀ k, c k ∈ Y.form ((N * δ) • (term q i).deg) (order fun j => (N * δ) • term q j)) ∧
      Y.mono (((N + 1) * δ) • term q i) - ∑ k ∈ {i}ᶜ, Y.mono (δ • term q k) * c k ∈ ⨆ p, ideal p (q * (N + 1) * δ) (((N + 1) * δ) • (term q i).deg)

def weight : (Fin 2 → ℕ) →+ Weight := (Nat.castAddMonoidHom ℚ≥0).compLeft _

@[simp] theorem weight_apply (a k) : weight a k = a k := rfl

def coord (k : Fin 2) (i : Fin n) : Exp n := Pi.single k (Pi.single i 1)

theorem deg_coord (k) (i : Fin n) : (coord k i).deg = weight (Pi.single k 1) := by
  funext l; by_cases h : l = k <;> simp [deg, coord, h]

theorem order_coord (k) : order (coord (n := n) k) = 0 := by
  funext v; obtain ⟨i, h⟩ := v.2 k
  refine nonpos_iff_eq_zero.1 (ciInf_le_of_le' i (sum_eq_zero fun l _ => sum_eq_zero fun j _ => ?_).le)
  by_cases l = k <;> by_cases j = i <;> simp_all [coord]

theorem generates_coord [NeZero n] (k) {w : Weight} (h : ∀ l, n < w l) (s) (m : s ∈ Y.sec (w + weight (Pi.single k 1))) :
    ∃ t : Fin n → Y.B, (∀ i, t i ∈ Y.sec w) ∧ s = ∑ i, Y.mono (coord k i) * t i := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  have lt l : ((N + 1) • weight (Pi.single k 1)) l < w l := lt_of_le_of_lt (by by_cases l = k <;> simp [*]) (h l)
  obtain ⟨u, rfl⟩ := exists_add_of_le (Pi.le_def.2 fun l => (lt l).le)
  have z : order (fun _ : Fin 1 => (0 : Exp (N + 1))) = 0 := by ext; simp [order]
  have := Y.generates (coord k) (fun _ : Fin 1 => 0) (w := u) (deg_coord k) (fun _ l => by simpa [deg] using lt l) s
  simp only [z, order_coord, smul_zero, add_zero, add_comm u] at this
  exact this (by rwa [succ_nsmul _ (N + 1), add_right_comm])

variable [NeZero n]

abbrev nets : Nets (Fin 2) n where
  B := Y.B
  sec a := Y.sec (weight a)
  one_mem := by simpa using Y.forms.one_mem
  mul_mem h k := by simpa using Y.forms.mul_mem h k
  x k i := Y.mono (coord k i)
  x_mem k i := deg_coord k i ▸ Y.mono_sec _
  x_comm _ _ := Y.mono_comm _
  generates k h s m := Y.generates_coord k (w := weight _) (fun l => Nat.cast_lt.2 (h l)) s (by simpa using m)

variable {Y} {q : ℕ} (γ : Y.Cut q)

omit [NeZero n] in
theorem Cut.isIdeal (p t) : Y.forms.IsIdeal (γ.ideal p t) where
  le w := (γ.ideal_anti p w zero_le).trans (γ.ideal_zero p w).le
  mul_left h k := by simpa using γ.mul_mem ((γ.ideal_zero p _).ge h) k
  mul_right h k := by simpa using γ.mul_mem h ((γ.ideal_zero p _).ge k)

abbrev Cut.parts : Y.nets.Parts where
  ϖ := γ.ϖ
  ϖ_mem := by simpa using γ.ϖ_mem
  ϖ_comm := γ.ϖ_comm
  ideal p a := γ.ideal p 1 (weight a)
  isIdeal p := ⟨fun _ => (γ.isIdeal p 1).le _, fun h k => by simpa using (γ.isIdeal p 1).mul_left h k,
    fun h k => by simpa using (γ.isIdeal p 1).mul_right h k⟩
  cover h k := by simpa using γ.cover h k

end Scheme

def slope (n k a : ℕ) : ℝ := k.factorial * (Lagrange.basis (range n) Nat.cast a).coeff k

def beta (n q : ℕ) : ((Fin 2 → ℕ) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ k ∈ range n, ∑ a ∈ range n, ∑ b ∈ range n, ((-q) ^ k * slope n k a * slope n (n - 1 - k) b) • LinearMap.proj ![a, b]

end SteinbergForms.Lifting
