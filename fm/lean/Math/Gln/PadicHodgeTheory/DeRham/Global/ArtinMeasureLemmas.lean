import Mathlib

noncomputable section

open MeasureTheory Filter Function
open Real (exp log)

namespace GlobalDeRham.Mass

theorem exists_part {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Countable ι] {D : Set α} {B : ι → Set α}
    {Q : α → Prop} (hD : MeasurableSet D) (hB : ∀ i, MeasurableSet (B i)) (ne : μ D ≠ 0)
    (cover : ∀ᵐ v ∂μ, v ∈ D → Q v ∧ ∃ i, v ∈ B i) :
    ∃ i V, MeasurableSet V ∧ μ V ≠ 0 ∧ ∀ v ∈ V, v ∈ D ∧ v ∈ B i ∧ Q v := by
  obtain ⟨Z, sub, hZ, zero⟩ := exists_measurable_superset_of_null (ae_iff.1 cover)
  have good (v) (hv : v ∉ Z) : v ∈ D → Q v ∧ ∃ i, v ∈ B i := not_not.1 fun h => hv (sub h)
  by_contra none
  refine ne (measure_mono_null (t := Z ∪ ⋃ i, (D ∩ B i) \ Z) (fun v hv => ?_)
    (measure_union_null zero (measure_iUnion_null fun i => ?_)))
  · by_cases mem : v ∈ Z
    · exact .inl mem
    obtain ⟨i, hi⟩ := (good v mem hv).2
    exact .inr (Set.mem_iUnion.2 ⟨i, ⟨hv, hi⟩, mem⟩)
  · by_contra pos
    exact none ⟨i, _, (hD.inter (hB i)).diff hZ, pos, fun v hv => ⟨hv.1.1, hv.1.2, (good v hv.2 hv.1.1).1⟩⟩

theorem exists_coset {X K : Type*} [MeasurableSpace X] [Group K] {κ : Measure X} (f : X → K) {D : X → Prop}
    (one : κ {x | D x} = 1) (J : Subgroup K) (ne : J.index ≠ 0) {a : ℝ} (le : J.index * a ≤ 1) :
    ∃ c : K ⧸ J, ENNReal.ofReal a ≤ κ {x | D x ∧ f x * c.out ∈ J} := by
  have : J.FiniteIndex := ⟨ne⟩
  have := Fintype.ofFinite (K ⧸ J)
  by_contra! none
  have sub : {x | D x} ⊆ ⋃ c : K ⧸ J, {x | D x ∧ f x * c.out ∈ J} := fun x hx =>
    Set.mem_iUnion.2 ⟨((f x)⁻¹ : K), hx, by
      simpa using QuotientGroup.eq.1 (QuotientGroup.out_eq' (((f x)⁻¹ : K) : K ⧸ J)).symm⟩
  have h := ((measure_mono (μ := κ) sub).trans (measure_iUnion_fintype_le _ _)).trans_lt
    (ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => none c)
  rw [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card] at h
  exact h.not_ge (ENNReal.ofReal_le_one.2 le)

theorem dvd_sub_pow {R : Type*} [CommRing R] {p m : ℕ} (hp : p.Prime) {x y : R} (h : x ^ p ^ m = y ^ p ^ m) :
    (p : R) ∣ (x - y) ^ p ^ m := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (x - y) y m
  rw [sub_add_cancel, h] at hr
  exact ⟨-((x - y) * y * r), by linear_combination -hr⟩

theorem exp_log_sub {q p : ℕ} (hq : 0 < q) (l : ℝ) {a : ℝ} (pos : 0 < a) :
    exp (log (exp l * a) - (l + p * log q)) = a / q ^ p := by
  have : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity)]
  field_simp

theorem source_le {q p m : ℕ} (hq : 0 < q) (l : ℝ) :
    exp (log (exp l * (q ^ p * (q : ℝ)⁻¹ ^ m)) - (l + p * log q)) ≤ 1 / (q ^ m : ℕ) := by
  have : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [exp_log_sub hq l (by positivity)]
  apply le_of_eq
  push_cast
  rw [inv_pow]
  field_simp

theorem target_le {q p n k C : ℕ} (hq : 0 < q) (hk : 1 ≤ k) (l : ℝ) :
    exp (log (exp l * ((q : ℝ)⁻¹ ^ n / k ^ C)) - (l + p * log q)) ≤ 1 / (q ^ p : ℕ) := by
  have : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq
  have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  rw [exp_log_sub hq l (by positivity)]
  push_cast
  gcongr
  refine div_le_one_of_le₀ ((pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ‹_›)).trans (one_le_pow₀ ‹_›)) (by positivity)

theorem le_of_exp_le {q m : ℕ} (hq : 0 < q) {x y : ℝ} (h : exp (x - y) ≤ 1 / (q ^ m : ℕ)) : x ≤ y :=
  sub_nonpos.1 (Real.exp_le_one_iff.1 (h.trans (div_le_one_of_le₀ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ hq)) (by positivity))))

theorem loss_bound {q n k C : ℕ} (hq : 0 < q) (hk : 1 ≤ k) (big : (k : ℝ) ^ (C + 2) * q ≤ q ^ k) (l : ℝ) :
    (q : ℝ) ^ (k - 1) * q / (q ^ (n + 2 * k - 1) : ℕ) * exp l ≤ (k : ℝ)⁻¹ ^ 2 * (exp l * ((q : ℝ)⁻¹ ^ n / k ^ C)) := by
  have : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have := Real.exp_pos l
  rw [show n + 2 * k - 1 = n + k + (k - 1) by omega]
  push_cast
  rw [pow_add, pow_add, inv_pow, inv_pow]
  rw [pow_add] at big
  field_simp
  linarith

theorem loss_value {q k : ℕ} (hk : 1 ≤ k) : 2 * (k : ℝ)⁻¹ * log (q ^ k : ℕ) ≤ 2 * log q := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  apply le_of_eq
  push_cast [Real.log_pow]
  field_simp

theorem eventually_big {q : ℕ} (hq : 1 < q) (C : ℕ) : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (C + 2) * q ≤ q ^ k := by
  have one : (1 : ℝ) < q := Nat.one_lt_cast.2 hq
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt (C + 2) one).eventually_le_const
    (show (0 : ℝ) < (q : ℝ)⁻¹ by positivity)] with k h
  rwa [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)] at h

theorem mass_le {q n k : ℕ} (hq : 0 < q) : (q : ℝ)⁻¹ ^ n ≤ q ^ (n + 2 * k) * (q : ℝ)⁻¹ ^ (2 * k) := by
  have : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq
  rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, mul_one]
  exact (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ‹_›)).trans (one_le_pow₀ ‹_›)

theorem index_mul_le {q n i : ℕ} (hq : 0 < q) (le : i ≤ q ^ n) : i * (q : ℝ)⁻¹ ^ n ≤ 1 := by
  have : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [inv_pow, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ (by exact_mod_cast le) (by positivity)

theorem not_small {q : ℕ} (hq : 1 < q) {k : ℕ → ℕ} (hk : ∀ i, 1 ≤ k i)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, log (Nat.card (ZMod (q ^ k i))) ≤ ε * (k i : ℝ)) : False := by
  have pos : 0 < log q := Real.log_pos (Nat.one_lt_cast.2 hq)
  obtain ⟨i, hi⟩ := (h _ (half_pos pos)).exists
  have : (0 : ℝ) < k i := Nat.cast_pos.2 (hk i)
  rw [Nat.card_zmod, Nat.cast_pow, Real.log_pow] at hi
  nlinarith

theorem eventually_bound (q : ℕ) : ∀ᶠ k : ℕ in atTop,
    (2 ^ 20 * ((Fintype.card Unit + Fintype.card (Fin 2)) * k * q + 1) : ℝ) ≤ k ^ 2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ), tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (2 ^ 20 * ((Fintype.card Unit + Fintype.card (Fin 2)) * q + 1) : ℝ)] with k one large
  have : (0 : ℝ) ≤ k := by positivity
  linear_combination (k : ℝ) * large + 2 ^ 20 * one

open NumberField in
theorem exists_roots (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {q : ℕ} (hq : 0 < q) (m : ℕ) :
    ∃ ζ σ : 𝓞 Ω, IsPrimitiveRoot ζ (q ^ (m + 1)) ∧ σ ^ q ^ m = q := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (q ^ (m + 1))
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (q : Ω) (NeZero.pos (q ^ m))
  have int : IsIntegral ℤ s := IsIntegral.of_pow (NeZero.pos (q ^ m)) (by rw [hs]; exact isIntegral_natCast q)
  exact ⟨_, ⟨s, int⟩, hζ.toInteger_isPrimitiveRoot, RingOfIntegers.ext hs⟩

end GlobalDeRham.Mass
