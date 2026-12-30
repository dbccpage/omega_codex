import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.Poles.NearlyLinearHeights
import Gln.Reciprocity.FontaineMazur.Traces.Integrality.PowerSums

noncomputable section

open Real Finset Filter NumberField FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Growth
open scoped Nat

namespace FontaineMazurTheory.DeRham.Integral.Poles

theorem isIntegral_mul_sum_pow {K κ : Type} [CommRing K] {m : K} {α : κ → K} {J : ℕ} (hm : IsIntegral ℤ m)
    (pos : 0 < J) (h : ∀ i, IsIntegral ℤ (m * α i ^ J)) (s : Finset κ) :
    ∀ e ≤ J, IsIntegral ℤ (m ^ #s * (∑ i ∈ s, α i) ^ e) := by
  have single (i e) (le : e ≤ J) : IsIntegral ℤ (m * α i ^ e) := .of_pow pos <| by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    convert (hm.pow k).mul ((h i).pow e) using 1; ring
  induction s using Finset.cons_induction with
  | empty => exact fun e _ => by simpa using (isIntegral_zero (R := ℤ) (B := K)).pow e
  | cons i s _ ih =>
    intro e le
    rw [sum_cons, card_cons, add_pow, mul_sum]
    refine .sum _ fun k hk => ?_
    convert ((single i k ((mem_range_succ_iff.1 hk).trans le)).mul (ih (e - k) (by omega))).nsmul (e.choose k) using 1
    rw [nsmul_eq_mul]; ring

variable {E : Type} [Field E] [NumberField E]

theorem exists_trace_mul_eq {ℓ : ℕ} [Fact ℓ.Prime] (ι : 𝓞 E →+* ℤ_[ℓ]) (r : ℕ) : ∃ C : ℝ,
    ∀ {A : Matrix (Fin r) (Fin r) ℤ_[ℓ]} {D : 𝓞 E} {J : ℕ} {u h : ℝ}, 1 ≤ u → C * u < J → IsQuotient ι A.trace h h →
      (∀ k < r, ∃ h, IsQuotient ι ((A ^ (J * (k + 1))).trace * ι D ^ (k + 1)) u h) → ∃ y, A.trace * ι D = ι y := by
  have k0 := degree_pos E
  refine ⟨degree E * (r * (log r ! + r * degree E)) / log 2, fun {A D J u _} one large ⟨w, y, ne, eq, _⟩ h => ?_⟩
  have J0 : 0 < J := Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) large)
  choose d pos le b hb using fun k : Fin r => (h k k.2).choose_spec.exists_nat
  obtain ⟨α, -, trace⟩ := exists_eigenvalues A
  have integral (y : 𝓞 E) : IsIntegral ℤ (toBar ℓ (ι y)) :=
    (RingOfIntegers.isIntegral y).map ((toBar ℓ).comp ι).toIntAlgHom
  obtain ⟨m, hm⟩ : ∃ m, m = r ! * ∏ k, d k := ⟨_, rfl⟩
  have d0 : 0 < ∏ k, d k := prod_pos fun k _ => pos k
  have m0 : 0 < m := by rw [hm]; positivity
  have roots := Integers.isIntegral_of_sums (α := fun i => m * toBar ℓ (ι D) * α i ^ J) fun k hk => by
    rw [Fintype.card_fin] at hk ⊢
    obtain ⟨e, he⟩ := dvd_prod_of_mem d (mem_univ ⟨k, hk⟩)
    refine (congrArg (IsIntegral ℤ) (?_ : _ = _)).mpr (integral (m ^ k * e * b ⟨k, hk⟩))
    rw [div_eq_iff (mod_cast r.factorial_ne_zero)]
    simp only [mul_pow, ← mul_sum, ← pow_mul, ← trace, map_mul, map_pow, map_natCast, ← hb]
    rw [hm, he]; push_cast; ring
  have sum := isIntegral_mul_sum_pow (α := fun i => α i * toBar ℓ (ι D)) (integral m) J0 (fun i => by
    obtain ⟨J, rfl⟩ := Nat.exists_eq_succ_of_ne_zero J0.ne'
    refine (congrArg (IsIntegral ℤ) (?_ : _ = _)).mpr (IsIntegral.mul (roots i) ((integral D).pow J))
    simp only [map_natCast, Nat.succ_eq_add_one]; ring) univ J le_rfl
  obtain ⟨z, hz⟩ : w ∣ y * D := by
    refine dvd_of_pow_dvd (d := m ^ r) (J := J) ne (by positivity)
      (dvd_of_isIntegral ((toBar ℓ).comp ι) sum (pow_ne_zero _ ne) ?_) ?_
    · have := trace 1
      simp only [pow_one] at this
      simp [← sum_mul, ← this, ← eq]; ring
    have small : log m ≤ (log r ! + r * degree E) * u := by
      rw [hm, Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_prod,
        log_prod fun k _ => mod_cast (pos k).ne']
      grw [sum_le_sum fun k _ => le k]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith [log_natCast_nonneg r !]
    rify
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at large
    grw [← log_lt_log_iff (by positivity) (by positivity), log_pow, log_pow, log_pow, ← degree, small]
    linarith
  exact ⟨z, mul_left_cancel₀ (map_ne ι ne) (by rw [← map_mul, ← hz, map_mul, ← eq]; ring)⟩

variable {R : Rep} (ι : 𝓞 E →+* ℤ_[R.ℓ])

def FewPoles : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ᶠ s : ℝ in atTop, ∃ D : 𝓞 E, D ≠ 0 ∧ ∀ q j, R.Good q → 1 ≤ j → (j : ℕ) * log q ≤ s →
    ∃ y, R.trace q j * ι D = ι y ∧ HouseLE y (s ^ N)

variable {ι}

theorem EveryPower.fewPoles {δ : ℝ} (h : EveryPower ι (1 + δ / 2) δ) (hδ : 0 < δ) (δ1 : δ ≤ 1)
    (heights : Heights ι R.Good R.trace 2) : FewPoles ι := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', heights⟩ := heights
  obtain ⟨B, powers⟩ := exists_trace_mul_eq ι R.r
  obtain ⟨N, hN⟩ := exists_nat_ge (4 / δ)
  rw [div_le_iff₀ hδ] at hN
  have two : 2 ≤ N := by rify; nlinarith [N.cast_nonneg (α := ℝ)]
  refine ⟨N * 2 + 1, by omega, ?_⟩
  filter_upwards [(tendsto_pow_atTop (n := N) (by omega)).eventually
    (h.and ((tendsto_rpow_atTop hδ).eventually_ge_atTop (R.r ^ (1 + δ / 2)))), eventually_ge_atTop 1,
    eventually_ge_atTop (B + 1), eventually_ge_atTop (C + C' + degree E * C')]
    with s ⟨⟨D, ne, hD, h⟩, rank⟩ one large large'
  have square : s ^ 2 ≤ s ^ N := pow_le_pow_right₀ one two
  have saving : s ^ 2 ≤ (s ^ N) ^ (δ / 2) := by
    rw [← rpow_natCast_mul (by positivity), ← rpow_two]; gcongr; linarith
  rw [pow_succ, pow_mul]
  generalize s ^ N = x at *
  have sx : s ≤ x := by nlinarith
  have x1 : 1 ≤ x := by linarith
  have x0 : 0 < x := by linarith
  refine ⟨D, ne, fun q j good j1 le => ?_⟩
  have pos : 0 < j * log q := mul_pos (mod_cast j1) (log_pos (mod_cast good.1.one_lt))
  obtain ⟨J, upper, lower⟩ : ∃ J : ℕ, J * (j * log q) ≤ x ∧ x < (J + 1) * (j * log q) :=
    ⟨_, (le_div_iff₀ pos).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one _)⟩
  have u1 : 1 ≤ x / s ^ 2 := (one_le_div (by positivity)).2 square
  have quotient := heights q j x good x1 (le.trans sx)
  obtain ⟨y, eq⟩ := powers (A := R.ρ (R.frob q ^ j)) (D := D) (J := J) u1 (by
      have : (B + 1) * (x / s ^ 2) < J + 1 := by grw [large]; grw [le] at lower; field_simp; linarith
      linarith) quotient fun k hk => by
    rw [← map_pow, ← pow_mul]
    refine ⟨_, (h (k + 1) q _ _ k.succ_pos (le_trans (by gcongr; exact hk) rank) good
      (by linarith [le_sqrt_of_sq_le square]) upper (by push_cast; ring)).mono ?_ le_rfl⟩
    grw [saving, ← rpow_sub x0, show 1 + δ / 2 - δ = 1 - δ / 2 by ring, rpow_sub x0, rpow_one]
  refine ⟨y, eq, (quotient.houseLE eq hD).mono ?_⟩
  grw [show 1 + δ / 2 ≤ 2 by linarith, rpow_two, ← large']
  linarith

end FontaineMazurTheory.DeRham.Integral.Poles
