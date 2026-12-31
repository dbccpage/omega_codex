import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.StandardCharacter

noncomputable section
namespace Automorphic.Shimura
open NumberField GaussianFoundations.Ideles RankTwoForms.Statement Tate ComplexConjugate
open scoped Classical Matrix
variable {F : Type} [Field F] [NumberField F] {v : Place F} {n : ℕ} {x y : v.adicCompletion F}

def digits (v : Place F) (n : ℕ) : Finset (v.adicCompletion F) :=
  have := Ideal.finiteQuotientOfFreeOfNeBot (v.asIdeal ^ (2 * n)) (pow_ne_zero _ v.ne_bot)
  (Set.finite_range fun i : 𝓞 F ⧸ v.asIdeal ^ (2 * n) => algebraMap F _ (i.out : 𝓞 F)).toFinset

namespace Local

theorem add_le {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x + y‖ ≤ r := (IsUltrametricDist.norm_add_le_max ..).trans (max_le a b)
theorem sub_le {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := (norm_sub_le_max ..).trans (max_le a b)

theorem norm_eq_of_near (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne

def unif (v : Place F) : (v.adicCompletion F)ˣ := fin v (primeIdele v)

@[simp] theorem norm_unif : ‖(unif v).1‖ = (pnorm v : ℝ)⁻¹ := norm_ev_primeIdele v
theorem atFin_unif : atFin v (unif v) = primeIdele v := by rw [unif, primeIdele, fin_self]

theorem le_one_of_lt (h : ‖x‖ < pnorm v) : ‖x‖ ≤ 1 := by
  have := norm_lt_one_iff (y := (unif v).1 * x)
  rw [norm_mul, norm_unif, inv_mul_lt_one₀ (pnorm_pos v), mul_le_iff_le_one_right (inv_pos.2 (pnorm_pos v))] at this
  exact this.1 h

theorem out_sep {i j : 𝓞 F ⧸ v.asIdeal ^ n}
    (h : ‖algebraMap F (v.adicCompletion F) (i.out : 𝓞 F) - algebraMap F _ (j.out : 𝓞 F)‖ ≤ (pnorm v : ℝ)⁻¹ ^ n) : i = j := by
  simpa using Ideal.Quotient.eq.2 ((norm_le_pow_iff v (i.out - j.out) n).1 (by simpa using h))

theorem digit_le (m : x ∈ digits v n) : ‖x‖ ≤ 1 := by
  obtain ⟨i, rfl⟩ := (Set.Finite.mem_toFinset _).1 m
  exact norm_int_le ..

theorem digit_sep (a : x ∈ digits v n) (b : y ∈ digits v n) (h : ‖x - y‖ ≤ (pnorm v : ℝ)⁻¹ ^ (2 * n)) : x = y := by
  obtain ⟨i, rfl⟩ := (Set.Finite.mem_toFinset _).1 a
  obtain ⟨j, rfl⟩ := (Set.Finite.mem_toFinset _).1 b
  rw [out_sep h]

theorem exists_digit (n) (h : ‖x‖ ≤ 1) : ∃ y ∈ digits v n, ‖x - y‖ ≤ (pnorm v : ℝ)⁻¹ ^ (2 * n) := by
  obtain ⟨a, l⟩ := exists_int_near v h (pow_pos (inv_pos.2 (pnorm_pos v)) (2 * n))
  refine ⟨_, (Set.Finite.mem_toFinset _).2 ⟨Ideal.Quotient.mk _ a, rfl⟩, ?_⟩
  simpa using add_le l.le ((norm_le_pow_iff v _ (2 * n)).2 (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk _ a)).symm))

end Local

theorem card_digits (v : Place F) (n) : (digits v n).card = pnorm v ^ (2 * n) := by
  rw [digits, ← Set.ncard_eq_toFinset_card _ _, Set.ncard_range_of_injective, ← map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact fun i j e => Local.out_sep (by rw [sub_eq_zero.2 e, norm_zero]; positivity)

namespace Local

theorem sum_eq_digits {ι : Type} {s : Finset ι} {σ : ι → v.adicCompletion F} {f : v.adicCompletion F → ℂ} (c : s.card = (digits v n).card)
    (l : ∀ i ∈ s, ‖σ i‖ ≤ 1) (sep : ∀ i ∈ s, ∀ j ∈ s, ‖σ i - σ j‖ ≤ (pnorm v : ℝ)⁻¹ ^ (2 * n) → i = j)
    (p : ∀ x y, ‖x - y‖ ≤ (pnorm v : ℝ)⁻¹ ^ (2 * n) → f x = f y) : ∑ i ∈ s, f (σ i) = ∑ x ∈ digits v n, f x := by
  choose τ m e using fun i m => exists_digit n (l i m)
  have inj (i a j b) (h : τ i a = τ j b) := sep i a j b (by simpa only [h, sub_sub_sub_cancel_right] using sub_le (e i a) (e j b))
  refine Finset.sum_bij τ m inj (fun x a => ?_) fun i a => p _ _ (e i a)
  obtain ⟨i, a, e⟩ := Finset.surj_on_of_inj_on_of_card_le τ m (fun i j a b => inj i a j b) c.ge x a
  exact ⟨i, a, e.symm⟩

def char (v : Place F) : AddChar (v.adicCompletion F) ℂ where
  toFun x := psi (adeleAt v x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [adeleAt_add, AddChar.map_add_eq_mul]

theorem char_apply (x) : char v x = psi (adeleAt v x) := rfl
theorem char_eq_one (h : ‖x‖ ≤ 1) : char v x = 1 := by simp [char_apply, psi_adeleAt h]

theorem char_congr (h : ‖x - y‖ ≤ 1) : char v x = char v y := by
  simpa [char_eq_one h] using (char v).map_add_eq_mul (x - y) y

theorem le_of_char (u : ‖ev v (different F).1‖ = 1) (h : ∀ y, ‖y‖ ≤ 1 → char v (y * x) = 1) : ‖x‖ ≤ 1 := by
  simpa [u] using psi_local_iff.1 fun y l => Circle.coe_eq_one.1 (h y l)

theorem sum_char (u : ‖ev v (different F).1‖ = 1) (l : (pnorm v : ℝ)⁻¹ ^ (2 * n) * ‖x‖ ≤ 1) :
    ∑ y ∈ digits v n, char v (y * x) = if ‖x‖ ≤ 1 then ((digits v n).card : ℂ) else 0 := by
  split_ifs with h
  · rw [Finset.sum_congr rfl fun y m => char_eq_one (by grw [norm_mul, h, digit_le m, one_mul])]; simp
  contrapose h
  refine le_of_char u fun z b => mul_left_cancel₀ h ?_
  simp only [mul_one, Finset.sum_mul, ← AddChar.map_add_eq_mul, ← add_mul]
  exact sum_eq_digits (σ := (· + z)) (f := fun y => char v (y * x)) rfl (fun _ m => add_le (digit_le m) b)
    (fun _ a _ b h => digit_sep a b (by simpa using h)) fun _ _ h => char_congr (by grw [← sub_mul, norm_mul, h, l])

end Automorphic.Shimura.Local
