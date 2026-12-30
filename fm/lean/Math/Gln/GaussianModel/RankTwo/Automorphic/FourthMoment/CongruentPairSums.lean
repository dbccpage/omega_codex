import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Defs

noncomputable section
namespace Automorphic.Fourth.Sums
open NumberField Finset ComplexConjugate Module
open Complex (I)
open Real (exp log)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {a : Ideal (𝓞 F) → ℂ} {𝔞 𝔠 𝔮 : Ideal (𝓞 F)} {g : ℝ → ℂ} {A : ℕ} (r : Resolution a 𝔞 A)

theorem one_le_archSize (ψ : Hecke F) (t) : 1 ≤ archSize ψ t :=
  prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun v _ => one_le_pow₀ <| by
    rw [add_assoc]; exact le_add_of_le_of_nonneg one_le_two (by positivity)

theorem size_pos (ξ : Point F) : 0 < size ξ := by unfold size; positivity

theorem sum_triples (X : ℝ) (f : _ → ℝ) : ∑ 𝔮 ∈ ideals F X, ∑ x ∈ triples 𝔮, f x =
    ∑ x ∈ ideals F X ×ˢ ideals F X, ∑ 𝔠 ∈ ideals F (X / (x.1.absNorm * x.2.absNorm)), f (x, 𝔠) := by
  have key {𝔡 𝔨 𝔠 : Ideal (𝓞 F)} : 𝔡 * 𝔨 * 𝔠 ∈ ideals F X ↔
      (𝔡 ∈ ideals F X ∧ 𝔨 ∈ ideals F X) ∧ 𝔠 ∈ ideals F (X / (𝔡.absNorm * 𝔨.absNorm)) := by
    simp only [mem_ideals, ne_eq, Ideal.mul_eq_bot, not_or, map_mul, Nat.cast_mul]
    constructor
    · rintro ⟨⟨⟨d, k⟩, c⟩, h⟩
      have p := one_le_absNorm d; have q := one_le_absNorm k; have s := one_le_absNorm c
      have := (le_mul_of_one_le_right (by positivity) s).trans h
      exact ⟨⟨⟨d, by nlinarith⟩, k, by nlinarith⟩, c, (le_div_iff₀' (by positivity)).2 h⟩
    · exact fun ⟨⟨⟨d, _⟩, k, _⟩, c, h⟩ => ⟨⟨⟨d, k⟩, c⟩, (le_div_iff₀' (mul_pos (absNorm_pos d) (absNorm_pos k))).1 h⟩
  rw [sum_sigma', sum_sigma']
  have mem {𝔮 x} : 𝔮 ∈ ideals F X ∧ x ∈ triples 𝔮 ↔ 𝔮 ∈ ideals F X ∧ x.1.1 * x.1.2 * x.2 = 𝔮 :=
    and_congr_right fun h => mem_triples (mem_ideals.1 h).1
  refine sum_nbij' (fun x => ⟨x.2.1, x.2.2⟩) (fun x => ⟨x.1.1 * x.1.2 * x.2, x.1, x.2⟩) ?_ ?_ ?_ (fun _ _ => rfl) fun _ _ => rfl <;>
    simp only [mem_sigma, mem, mem_product, ← key]
  · exact fun x h => h.2 ▸ h.1
  · simp
  · exact fun x h => by rw [h.2]

def linear (g : ℝ → ℂ) (x 𝔠 χ) (ξ : Point F) (y : ℝ) := ∑' ν, r.θ x 𝔠 χ ν * packet a 𝔞 g y ξ ν

def weight (x : (Ideal (𝓞 F) × Ideal (𝓞 F)) × Ideal (𝓞 F)) : ℝ := r.w x.1 * x.1.1.absNorm ^ 2 * x.1.2.absNorm / totient x.2

theorem weight_nonneg (x) : 0 ≤ weight r x := by have := r.nonneg x.1; unfold weight; positivity

theorem sum_le_total {s : Finset _} {f : _ → ℝ} {M : ℝ} (p : 0 ≤ M) (h : ∀ x ∈ s, f x ≤ r.w x * M) : ∑ x ∈ s, f x ≤ (∑' x, r.w x) * M := by
  grw [sum_le_sum h, ← sum_mul, r.summable.sum_le_tsum s fun x _ => r.nonneg x]

variable (k : HasCompactSupport g)
include k

variable (a 𝔞) in
theorem packet_support (y : ℝ) : ∃ s : Finset (𝓞 F), ∀ ξ, ∀ ν ∉ s, packet a 𝔞 g y ξ ν = 0 := by
  obtain ⟨s, h⟩ := exists_support a 𝔞 (k.comp_homeomorph (.subRight y))
  refine ⟨s, fun ξ ν n => not_not.1 fun z => n ?_⟩
  simp only [packet, mul_eq_zero, not_or] at z
  exact h ν z.1.1.1 z.1.2

theorem pair_eq (n : 𝔮 ≠ ⊥) (y ξ ξ') : pair (𝔞 * 𝔮) (packet a 𝔞 g y ξ) (packet a 𝔞 g y ξ') =
    ∑ x ∈ triples 𝔮, weight r x * ∑ χ ∈ chars x.2, linear r g x.1 x.2 χ ξ y * conj (linear r g x.1 x.2 χ ξ' y) := by
  obtain ⟨s, h⟩ := packet_support a 𝔞 k y
  have e (x 𝔠 χ ξ) : linear r g x 𝔠 χ ξ y = ∑ ν ∈ s, r.θ x 𝔠 χ ν * packet a 𝔞 g y ξ ν := tsum_eq_sum fun ν n => by simp [h _ ν n]
  rw [pair, tsum_eq_sum (s := s) fun ν n => by simp [h _ ν n]]
  simp only [e, map_sum, sum_mul_sum]
  simp only [mul_sum, sum_comm (s := chars _) (t := s), sum_comm (s := triples _) (t := s)]
  refine sum_congr rfl fun μ _ => ?_
  rw [tsum_eq_sum (s := s) fun ν n => by simp [h _ ν n]]
  refine sum_congr rfl fun ν _ => ?_
  by_cases m : spread a 𝔞 μ = 0
  · simp [packet, m]
  by_cases z : spread a 𝔞 ν = 0
  · simp [packet, z]
  rw [← boole_mul, r.eq 𝔮 n μ (of_spread_ne_zero m).2.1 ν (of_spread_ne_zero z).2.1 (of_spread_ne_zero m).1 (of_spread_ne_zero z).1]
  simp only [mul_sum, sum_mul, map_mul, weight]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def model (a : Ideal (𝓞 F) → ℂ) (g : ℝ → ℂ) (ψ : Hecke F) (ℓ y : ℝ) : ℂ :=
  Complex.exp ((-(drift ψ * y) : ℝ) * I) * exp (-y) * hsum a ψ fun x => g (x + ℓ - y)

theorem linear_le {x χ} (d : x.1 ≠ ⊥) (n : x.2 ≠ ⊥) (m : χ ∈ chars 𝔠) (ξ) {ι : Type} (s : Finset ι) (c : ι → ℂ) (y : ι → ℝ) :
    ∃ ψ : Hecke F, (ψ.Primitive ∧ ψ.𝔪 = 𝔠 ∧ ψ.fin = χ ∧ drift ψ = pitch ξ) ∧ ∃ ℓ ≥ log (Ideal.absNorm (x : _ × _).1),
      ‖∑ i ∈ s, c i * linear r g x 𝔠 χ ξ (y i)‖ * (1 + archSize ψ 0 / size ξ) ^ A ≤ ‖∑ i ∈ s, c i * model a g ψ ℓ (y i)‖ := by
  have sub (y : ℝ) : HasCompactSupport fun x => g (x - y) := k.comp_homeomorph (.subRight y)
  obtain ⟨ψ, h, ℓ, l, le⟩ := r.le x d n 𝔠 χ m ξ (∑ i ∈ s, fun u => c i * Complex.exp ((-(pitch ξ * y i) : ℝ) * I) * exp (-y i) * g (u - y i))
    (sum_induction _ HasCompactSupport (fun _ _ => .add) .zero fun i _ => (sub _).mul_left)
  refine ⟨ψ, h, ℓ, l, ?_⟩
  convert le using 2
  · have e (y ν) : plane ξ (logs y ν) = plane ξ (logs 0 ν) * Complex.exp ((-(pitch ξ * y) : ℝ) * I) := by
      rw [plane, plane, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, pitch, sum_div, sum_mul, ← sub_eq_add_neg, ← sum_sub_distrib]
      congr! 4 with v
      simp only [logs, mul_sub, Complex.sub_re, Complex.re_mul_ofReal]; ring
    simp only [linear, ← tsum_mul_left, Finset.sum_apply, mul_sum]
    rw [← Summable.tsum_finsetSum fun i _ => (packet_support a 𝔞 k (y i)).elim fun s h => summable_of_ne_finset_zero (s := s) fun ν n => by simp [h _ ν n]]
    exact congrArg _ (tsum_congr fun ν => sum_congr rfl fun i _ => by rw [packet, e]; ring)
  · simp only [model, hsum, ← tsum_mul_left, Finset.sum_apply, mul_sum, h.2.2.2]
    rw [← Summable.tsum_finsetSum fun i _ => ?_]
    · exact tsum_congr fun ν => sum_congr rfl fun i _ => by ring
    obtain ⟨X, h⟩ := exists_ideals (F := F) ((sub (y i)).comp_homeomorph (.addRight ℓ))
    refine summable_of_ne_finset_zero (s := ideals F X) fun 𝔫 n => not_not.1 fun z => n (h 𝔫 (by rintro rfl; simp at z) ?_)
    simp only [mul_eq_zero, not_or] at z
    exact z.2.2.2

end Automorphic.Fourth.Sums
