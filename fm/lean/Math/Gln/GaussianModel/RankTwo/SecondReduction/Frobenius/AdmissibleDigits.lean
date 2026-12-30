import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.Matrices

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open GaussianFoundations Maass Planes Filter Polynomial Topology
open Fintype (card)

variable {τ : Scale} {α β γ : τ → Type} {m n c v : τ → ℕ} {Q : Width τ} {s t : ℝ}

class Small (α : τ → Type) [∀ i, Fintype (α i)] : Prop where
  poly : τ.Poly fun i => card (α i)

instance : Small fun i => Fin (Q i) := ⟨by simpa using Q.poly⟩

instance [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] [a : Small α] [b : Small β] : Small fun i => α i × β i := ⟨by simpa using a.1.mul b.1⟩

theorem small_fin : Short n → Small fun i => Fin (n i) | ⟨C, h⟩ => ⟨((Scale.Poly.const C).mul .N).mono (by simpa using h)⟩

theorem eventually_lt (h : Q.Ratio m s) (k : Q.Ratio n t) (l : s < t) : ∀ᶠ i in τ.𝒰, m i < n i :=
  (h.eventually_lt k l).mono fun i h => mod_cast (div_lt_div_iff_of_pos_right (Q.cast_pos i)).1 h

theorem len_le (l : t ≤ 1) (i) : Q.len t i ≤ Q i := Nat.floor_le_of_le (mul_le_of_le_one_left (by simp) l)

def Digits (x : ∀ i, α i → β i → Fld) : Prop := Adic.Admissible fun i => Matrix.of (x i)

namespace Digits
variable {x y : ∀ i, α i → β i → Fld}

theorem zero : Digits fun i (_ : α i) (_ : β i) => 0 := Adic.Admissible.zero

theorem one : Digits fun i (_ : α i) (_ : β i) => 1 := Adic.Admissible.of_zero_one (by simp)

theorem mul (h : Digits x) (k : Digits y) : Digits fun i u v => x i u v * y i u v :=
  (h.kronecker k).of_entries (.of_forall fun _ u v => .inr ⟨(u, u), (v, v), rfl⟩)

theorem ite {p : ∀ i, α i → β i → Prop} [∀ i u v, Decidable (p i u v)] (h : Digits x) : Digits fun i u v => if p i u v then x i u v else 0 :=
  h.of_entries (.of_forall fun i u v => (em (p i u v)).symm.imp (by simp +contextual) fun h => ⟨u, v, by simp [h]⟩)

theorem int {x : ∀ i, α i → β i → ℤ} {b : ℕ} (p : 0 < b) (h : Short n) (l : ∀ᶠ i in τ.𝒰, ∀ u v, |x i u v| ≤ b ^ n i) : Digits fun i u v => x i u v := by
  obtain ⟨C, h⟩ := h
  refine (Adic.Below.of_isIntegral (C := C * Real.log b) ((h.and l).mono fun i h u v => ⟨isIntegral_algebraMap (x := x i u v), ?_⟩)).admissible
  rw [eq_intCast, NumberField.house_intCast, mul_right_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (mod_cast p)]
  exact_mod_cast (h.2 u v).trans (pow_le_pow_right₀ (mod_cast p) h.1)

theorem pow (a : Fld) {e : ∀ i, α i → β i → ℕ} (h : Short n) (l : ∀ i u v, e i u v ≤ n i) : Digits fun i u v => a ^ e i u v := by
  obtain ⟨C, h⟩ := h
  obtain ⟨D, p, k⟩ := Adic.exists_abs_le a
  refine ⟨(C : ℝ) • D, h.mono fun i h w u v => ?_⟩
  have : 0 ≤ D w := p w
  dsimp only [Matrix.of_apply]
  have := w.abs_nonneg a
  grw [show w.abs (a ^ e i u v) = w.abs a ^ e i u v by cases w <;> simp [Spot.abs, NumberField.house_pow, pow_right_comm _ (e i u v)], k, ← Real.exp_nat_mul, l, h]
  simp [mul_right_comm]

theorem shiftedLagrangePoly {v c d : ∀ i, α i → β i → ℕ} {x : ∀ i, α i → β i → ℤ} (h : Short n)
    (l : ∀ᶠ i in τ.𝒰, ∀ a b, (x i a b - v i a b).natAbs + 3 * c i a b ≤ n i) : Digits fun i a b => shiftedLagrangePoly (v i a b) (c i a b) (d i a b) (x i a b) :=
  int two_pos h <| l.mono fun i l a b => by
    rw [Frobenius.shiftedLagrangePoly]; split_ifs
    exacts [(abs_lagrangeBasis_le ..).trans (pow_le_pow_right₀ (by simp) (l a b)), by simp]

theorem lag {c d : ∀ i, α i → β i → ℕ} {x : ∀ i, α i → β i → ℤ} (h : Short n) (l : ∀ᶠ i in τ.𝒰, ∀ a b, (x i a b).natAbs + 3 * c i a b ≤ n i) :
    Digits fun i a b => lag (c i a b) (d i a b) (x i a b) := by simpa using shiftedLagrangePoly (v := 0) (d := d) (x := x) (c := c) h (by simpa using l)

theorem subst (a : Fld) (h : Short n) : Adic.Admissible fun i => subst (n i) a := by
  simpa [Digits, Frobenius.subst] using (int (x := fun i (k l : Fin (n i)) => l.1.choose k) two_pos h (.of_forall fun i k l =>
    mod_cast (l.1.choose_le_two_pow k).trans (Nat.pow_le_pow_right two_pos l.2.le))).mul (pow a (e := fun _ k l => l.1 - k.1) h (by omega))

theorem cut : Adic.Admissible fun i => cut (n i) (c i) := one.ite.ite

theorem proj (h : Short n) (l : ∀ᶠ i in τ.𝒰, v i + c i ≤ n i) : Adic.Admissible fun i => proj (n i) (n i) (v i) (c i) :=
  shiftedLagrangePoly (h.mul 4) (l.mono (by omega))

end Digits
end RankTwoForms.Integers.Frobenius
