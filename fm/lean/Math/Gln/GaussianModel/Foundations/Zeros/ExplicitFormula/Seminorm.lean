import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.Mollifiers

noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set
variable {Z : Flow} {𝓔 : Energy Z} {A B C : Z → ℝ} {r s : ℝ}

theorem le_of_small {f : ℝ → ℝ} (c : Continuous f) (h : ∀ ε > 0, r ≤ f ε) : r ≤ f 0 :=
  ge_of_tendsto (c.continuousWithinAt (s := Ioi 0)) (eventually_nhdsWithin_of_forall h)

def IsSeminormBound (𝓔 : Energy Z) (f : Z → ℝ) (r : ℝ) : Prop := ∃ A B, 𝓔.Tame A ∧ 𝓔.Tame B ∧ f = A - B ∧ √(𝓔.E A) + √(𝓔.E B) ≤ r

namespace IsSeminormBound

theorem of_tame (a : 𝓔.Tame A) (l : √(𝓔.E A) ≤ r) : IsSeminormBound 𝓔 A r := ⟨A, 0, a, .zero, by simpa⟩

variable (h : IsSeminormBound 𝓔 A r)
include h

theorem isBdd : IsBdd A := have ⟨_, _, a, b, e, _⟩ := h; e ▸ (bdd a).sub (bdd b)
theorem nonneg : 0 ≤ r := have ⟨_, _, _, _, _, l⟩ := h; le_trans (by positivity) l
theorem mono (k : r ≤ s) : IsSeminormBound 𝓔 A s := have ⟨_, _, a, b, e, l⟩ := h; ⟨_, _, a, b, e, l.trans k⟩
theorem neg : IsSeminormBound 𝓔 (-A) r := have ⟨_, _, a, b, e, l⟩ := h; ⟨_, _, b, a, by simp [e], by linarith⟩

theorem add (k : IsSeminormBound 𝓔 B s) : IsSeminormBound 𝓔 (A + B) (r + s) := by
  obtain ⟨_, _, a, b, rfl, _⟩ := h
  obtain ⟨_, _, c, d, rfl, _⟩ := k
  exact ⟨_, _, a.add c, b.add d, by abel, by linarith [(𝓔.add a.1 c.1).2, (𝓔.add b.1 d.1).2]⟩

theorem sub (k : IsSeminormBound 𝓔 B s) : IsSeminormBound 𝓔 (A - B) (r + s) := h.add k.neg

theorem conv_of (c : IsBdd C) (p : 0 ≤ s) (k : ∀ {A}, 𝓔.Tame A → IsSeminormBound 𝓔 (conv A C) (s * √(𝓔.E A))) : IsSeminormBound 𝓔 (conv A C) (s * r) := by
  obtain ⟨_, _, a, b, rfl, _⟩ := h
  rw [sub_conv (bdd a) (bdd b) c]; exact ((k a).sub (k b)).mono (by nlinarith)

protected theorem conv (k : IsSeminormBound 𝓔 B s) : IsSeminormBound 𝓔 (conv A B) (s * r) := h.conv_of k.isBdd k.nonneg fun {A} a => by
  have t {B} (b : 𝓔.Tame B) : IsSeminormBound 𝓔 (conv A B) (√(𝓔.E A) * √(𝓔.E B)) :=
    .of_tame (smooth a.1 (bdd b) b.nonneg).1 ((Real.sqrt_le_sqrt (𝓔.conv a.1 a.2 b.1 b.2).2).trans_eq (Real.sqrt_mul (𝓔.nonneg a.1) _))
  obtain ⟨_, _, c, d, rfl, _⟩ := k
  rw [conv_sub (bdd a) (bdd c) (bdd d)]; exact ((t c).sub (t d)).mono (by nlinarith [Real.sqrt_nonneg (𝓔.E A)])

theorem conv_bdd (b : IsBdd B) : IsSeminormBound 𝓔 (conv A B) (halfMass B * r) := h.conv_of b (halfMass_nonneg B) fun {A} a => by
  have p : IsBdd B⁺ := b.sup .zero
  have n : IsBdd B⁻ := b.neg.sup .zero
  have := ((smooth a.1 p (posPart_nonneg B)).elim of_tame).sub ((smooth a.1 n (negPart_nonneg B)).elim of_tame)
  rw [← conv_sub (bdd a) p n, posPart_sub_negPart, ← add_mul, halfMass_eq (posPart_nonneg B), halfMass_eq (negPart_nonneg B),
    ← integral_add (p.continuous_mul continuous_half).integrable (n.continuous_mul continuous_half).integrable] at this
  simpa [← mul_add, halfMass, half, posPart_add_negPart] using this

end IsSeminormBound

theorem le_conv (a : 𝓔.Tame A) (b : IsBdd B) : IsSeminormBound 𝓔 (conv A B) (halfMass B * √(𝓔.E A)) := (IsSeminormBound.of_tame a le_rfl).conv_bdd b

def N (𝓔 : Energy Z) (A B : Z → ℝ) : ℝ := sInf {r | IsSeminormBound 𝓔 (conv A B) r}

theorem N_nonneg : 0 ≤ N 𝓔 A B := Real.sInf_nonneg fun _ => IsSeminormBound.nonneg
theorem IsSeminormBound.N_le (h : IsSeminormBound 𝓔 (conv A B) r) : N 𝓔 A B ≤ r := csInf_le ⟨0, fun _ => IsSeminormBound.nonneg⟩ h
@[simp] theorem N_neg : N 𝓔 A (-B) = N 𝓔 A B := congrArg sInf (Set.ext fun _ => ⟨fun h => by simpa using IsSeminormBound.neg h, fun h => by simpa using IsSeminormBound.neg h⟩)

variable (a : 𝓔.Tame A) (b : IsBdd B)
include a b

theorem le_N (l : N 𝓔 A B < r) : IsSeminormBound 𝓔 (conv A B) r := have ⟨_, h, l⟩ := exists_lt_of_csInf_lt (s := {r | IsSeminormBound 𝓔 (conv A B) r}) ⟨_, le_conv a b⟩ l; IsSeminormBound.mono h l.le

theorem N_add (c : IsBdd C) : N 𝓔 A (B + C) ≤ N 𝓔 A B + N 𝓔 A C := le_of_forall_pos_le_add fun ε p =>
  (conv_add (bdd a) b c ▸ (le_N a b (lt_add_of_pos_right _ (half_pos p))).add (le_N a c (lt_add_of_pos_right _ (half_pos p)))).N_le.trans (by linarith)

theorem N_conv (c : IsBdd C) (h : ∀ {f s}, IsSeminormBound 𝓔 f s → IsSeminormBound 𝓔 (conv f C) (r * s)) : N 𝓔 A (conv B C) ≤ r * N 𝓔 A B := by
  simpa using le_of_small (f := fun ε => r * (N 𝓔 A B + ε)) (by fun_prop) fun ε p =>
    (conv_assoc (bdd a) b c ▸ h (le_N a b (lt_add_of_pos_right _ p))).N_le

end GaussianFoundations.Zeros.Formula
