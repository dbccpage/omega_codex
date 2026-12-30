import Gln.Reciprocity.AllWeights.RigidGeometry.BoundedFunctions.WeierstrassPreparation

noncomputable section

open PowerSeries WithZero

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p


structure IsOrder (c : 𝕂) (v : Valuation (Bounded p) ℤᵐ⁰) : Prop where
  le_one : ∀ f, v f ≤ 1
  eq_zero : ∀ f, v f = 0 → f = 0
  self : v ⟨X - C c, isBounded_X_sub c⟩ = exp (-1 : ℤ)
  lt_one : ∀ f, v f < 1 ↔ (⟨X - C c, isBounded_X_sub c⟩ : Bounded p) ∣ f

namespace Order

abbrev lin (c : 𝕂) : Bounded p := ⟨X - C c, isBounded_X_sub c⟩

theorem val_algebraMap (u : 𝕂) : (algebraMap 𝕂 (Bounded p) u).val = C u := rfl

theorem val_prod (Z : Multiset 𝕂) : (Z.map lin).prod.val = (Z.map fun c => (X - C c : 𝕂⟦X⟧)).prod := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons a Z ih => simp [ih]

theorem lin_ne_zero (c : 𝕂) : lin c ≠ 0 := by
  intro h
  have h1 : (X - C c : 𝕂⟦X⟧) = 0 := congrArg Subtype.val h
  have h2 := congrArg (coeff 1) h1
  simp [coeff_C] at h2

theorem not_isUnit_lin {c : 𝕂} (h : ‖c‖ < 1) : ¬ IsUnit (lin c) := by
  intro hu
  obtain ⟨g, hg⟩ := hu.exists_right_inv
  obtain ⟨B, hB⟩ := g.property.2
  have h1 : (X - C c : 𝕂⟦X⟧) * g.val = 1 := congrArg Subtype.val hg
  rw [sub_mul] at h1
  have key : ∀ n : ℕ, c ^ (n + 1) * coeff n g.val = -1 := by
    intro n
    induction n with
    | zero =>
      have h2 := congrArg (coeff 0) h1
      rw [map_sub, coeff_zero_X_mul, coeff_C_mul, coeff_zero_one] at h2
      linear_combination -h2
    | succ n ih =>
      have h2 := congrArg (coeff (n + 1)) h1
      rw [map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_one, if_neg (Nat.succ_ne_zero n)] at h2
      linear_combination ih - c ^ (n + 1) * h2
  have le : ∀ n : ℕ, 1 ≤ ‖c‖ ^ (n + 1) * B := by
    intro n
    have h2 := congrArg norm (key n)
    rw [norm_mul, norm_pow, norm_neg, norm_one] at h2
    rw [← h2]
    exact mul_le_mul_of_nonneg_left (hB n) (by positivity)
  have lim : Filter.Tendsto (fun n : ℕ => ‖c‖ ^ (n + 1) * B) Filter.atTop (nhds (0 * B)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c) h).comp (Filter.tendsto_add_atTop_nat 1)).mul_const B
  have := ge_of_tendsto' lim le
  norm_num at this

theorem isUnit_algebraMap {u : 𝕂} (h : u ≠ 0) : IsUnit (algebraMap 𝕂 (Bounded p) u) :=
  (IsUnit.mk0 u h).map _

theorem lin_sub (c d : 𝕂) : lin c - lin d = algebraMap 𝕂 (Bounded p) (d - c) := by
  apply Subtype.ext
  change (X - C c : 𝕂⟦X⟧) - (X - C d) = C (d - c)
  rw [map_sub]; ring

theorem isCoprime_lin {c d : 𝕂} (h : c ≠ d) : IsCoprime (lin c) (lin d) := by
  obtain ⟨e, he⟩ := (isUnit_algebraMap (sub_ne_zero.mpr h.symm)).exists_left_inv
  exact ⟨e, -e, by rw [← he, ← lin_sub]; ring⟩

theorem isUnit_of_principal {w : Bounded p} (h : IsPrincipalUnit w.val) : IsUnit w := by
  obtain ⟨w', hw', e⟩ := h.exists_inv
  exact IsUnit.of_mul_eq_one ⟨w', hw'.1⟩ (Subtype.ext e)

theorem factors {f : Bounded p} (ne : f ≠ 0) : ∃ (u : 𝕂) (Z : Multiset 𝕂) (w : Bounded p),
    u ≠ 0 ∧ (∀ c ∈ Z, ‖c‖ < 1) ∧ IsPrincipalUnit w.val ∧
      f = algebraMap 𝕂 (Bounded p) u * (Z.map lin).prod * w := by
  obtain ⟨u, Z, w, hu, hZ, hw, e⟩ :=
    IsBounded.exists_factors (f := f.val) f.property (fun h => ne (Subtype.ext h))
  refine ⟨u, Z, ⟨w, hw.1⟩, hu, hZ, hw, Subtype.ext ?_⟩
  rw [e, ← val_prod]; rfl

theorem prod_eq_pow_mul (c : 𝕂) (Z : Multiset 𝕂) :
    ∃ (n : ℕ) (g : Bounded p), IsCoprime (lin c) g ∧ (Z.map lin).prod = lin c ^ n * g := by
  induction Z using Multiset.induction_on with
  | empty => exact ⟨0, 1, isCoprime_one_right, by simp⟩
  | cons a Z ih =>
    obtain ⟨n, g, hg, e⟩ := ih
    rw [Multiset.map_cons, Multiset.prod_cons, e]
    by_cases h : c = a
    · subst h
      exact ⟨n + 1, g, hg, by ring⟩
    · exact ⟨n, lin a * g, (isCoprime_lin h).mul_right hg, by ring⟩

theorem isCoprime_of_isUnit (a : Bounded p) {b : Bounded p} (h : IsUnit b) : IsCoprime a b := by
  obtain ⟨e, he⟩ := h.exists_left_inv
  exact ⟨0, e, by rw [← he]; ring⟩

theorem eq_pow_mul (c : 𝕂) {f : Bounded p} (ne : f ≠ 0) :
    ∃ (n : ℕ) (g : Bounded p), IsCoprime (lin c) g ∧ f = lin c ^ n * g := by
  obtain ⟨u, Z, w, hu, -, hw, e⟩ := factors ne
  obtain ⟨n, g, hg, e'⟩ := prod_eq_pow_mul c Z
  refine ⟨n, algebraMap 𝕂 (Bounded p) u * g * w, ?_, by rw [e, e']; ring⟩
  exact ((isCoprime_of_isUnit _ (isUnit_algebraMap hu)).mul_right hg).mul_right
    (isCoprime_of_isUnit _ (isUnit_of_principal hw))

theorem prime_lin {c : 𝕂} (h : ‖c‖ < 1) : Prime (lin c) := by
  refine ⟨lin_ne_zero c, not_isUnit_lin h, fun a b hab => ?_⟩
  by_cases ha : a = 0
  · left; simp [ha]
  obtain ⟨n, g, hg, e⟩ := eq_pow_mul c ha
  cases n with
  | zero =>
    right
    rw [pow_zero, one_mul] at e
    exact hg.dvd_of_dvd_mul_left (e ▸ hab)
  | succ n => left; exact ⟨lin c ^ n * g, by rw [e]; ring⟩

theorem finite_lin {c : 𝕂} (h : ‖c‖ < 1) {f : Bounded p} (ne : f ≠ 0) : FiniteMultiplicity (lin c) f := by
  obtain ⟨n, g, hg, e⟩ := eq_pow_mul c ne
  refine ⟨n, fun hd => not_isUnit_lin h ?_⟩
  rw [e, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero n (lin_ne_zero c))] at hd
  exact hg.isUnit_of_dvd hd

open Classical in
def ord {c : 𝕂} (h : ‖c‖ < 1) : Valuation (Bounded p) ℤᵐ⁰ where
  toFun f := if f = 0 then 0 else exp (-(multiplicity (lin c) f : ℤ))
  map_zero' := if_pos rfl
  map_one' := by
    rw [if_neg one_ne_zero, multiplicity_eq_zero_of_not_dvd (prime_lin h).not_dvd_one]
    simp
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    have hab := mul_ne_zero ha hb
    rw [if_neg ha, if_neg hb, if_neg hab, multiplicity_mul (prime_lin h) (finite_lin h hab), ← exp_add]
    congr 1
    push_cast
    ring
  map_add_le_max' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    by_cases hab : a + b = 0
    · simp [hab]
    have hm := min_le_emultiplicity_add (p := lin c) (a := a) (b := b)
    rw [(finite_lin h ha).emultiplicity_eq_multiplicity, (finite_lin h hb).emultiplicity_eq_multiplicity,
      (finite_lin h hab).emultiplicity_eq_multiplicity, min_le_iff, Nat.cast_le, Nat.cast_le] at hm
    simp only [if_neg ha, if_neg hb, if_neg hab, le_max_iff, exp_le_exp]
    omega

theorem ord_of_ne {c : 𝕂} (h : ‖c‖ < 1) {f : Bounded p} (ne : f ≠ 0) :
    ord h f = exp (-(multiplicity (lin c) f : ℤ)) := if_neg ne

theorem apply_of_isCoprime {c : 𝕂} {v} (h : IsOrder c v) {f : Bounded p} (hf : IsCoprime (lin c) f) : v f = 1 := by
  by_contra ne
  have h1 := (h.lt_one 1).mpr (hf.isUnit_of_dvd ((h.lt_one f).mp (lt_of_le_of_ne (h.le_one f) ne))).dvd
  simp at h1

theorem apply_of_isUnit {c : 𝕂} {v} (h : IsOrder c v) {f : Bounded p} (hf : IsUnit f) : v f = 1 :=
  apply_of_isCoprime h (isCoprime_of_isUnit _ hf)

open Classical in
theorem apply_prod {c : 𝕂} {v} (h : IsOrder c v) (Z : Multiset 𝕂) :
    v (Z.map lin).prod = exp (-(Z.count c : ℤ)) := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons a Z ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ih]
    by_cases e : c = a
    · subst e
      rw [h.self, Multiset.count_cons_self, ← exp_add]
      congr 1
      push_cast
      ring
    · rw [apply_of_isCoprime h (isCoprime_lin e), Multiset.count_cons_of_ne e, one_mul]

open Classical in
theorem apply_factors {c : 𝕂} {v} (h : IsOrder c v) {u : 𝕂} (hu : u ≠ 0) (Z : Multiset 𝕂) {w : Bounded p}
    (hw : IsUnit w) : v (algebraMap 𝕂 (Bounded p) u * (Z.map lin).prod * w) = exp (-(Z.count c : ℤ)) := by
  rw [map_mul, map_mul, apply_of_isUnit h (isUnit_algebraMap hu), apply_of_isUnit h hw, apply_prod h, one_mul, mul_one]

end Order

theorem exists_isOrder {c : 𝕂} (h : ‖c‖ < 1) : ∃ v, IsOrder c v := by
  refine ⟨Order.ord h, fun f => ?_, fun f hf => ?_, ?_, fun f => ?_⟩
  · by_cases e : f = 0
    · simp [e]
    · rw [Order.ord_of_ne h e, ← exp_zero, exp_le_exp]
      omega
  · by_contra e
    rw [Order.ord_of_ne h e] at hf
    exact exp_ne_zero hf
  · rw [Order.ord_of_ne h (Order.lin_ne_zero c), multiplicity_self (Order.finite_lin h (Order.lin_ne_zero c))]
    rfl
  · by_cases e : f = 0
    · simp [e]
    · rw [Order.ord_of_ne h e, ← exp_zero, exp_lt_exp, ← multiplicity_ne_zero (Order.finite_lin h e)]
      change _ ↔ multiplicity (Order.lin c) f ≠ 0
      omega

theorem IsOrder.map {c : 𝕂} {v} (h : IsOrder c v) {g : Gal(𝕂/ℚ_[p])} (fixes : g c = c) {f f' : Bounded p}
    (eq : f'.val = PowerSeries.map (g : 𝕂 →+* 𝕂) f.val) : v f' = v f := by
  classical
  by_cases e : f = 0
  · have e' : f' = 0 := Subtype.ext (by rw [eq, e]; simp)
    rw [e, e']
  obtain ⟨u, Z, w, hu, -, hw, ef⟩ := Order.factors e
  obtain ⟨w', hw', ew⟩ := hw.exists_inv
  let W : Bounded p := ⟨PowerSeries.map (g : 𝕂 →+* 𝕂) w.val, hw.1.map g⟩
  have unit : IsUnit W := by
    refine IsUnit.of_mul_eq_one ⟨PowerSeries.map (g : 𝕂 →+* 𝕂) w', hw'.1.map g⟩ (Subtype.ext ?_)
    change PowerSeries.map (g : 𝕂 →+* 𝕂) w.val * PowerSeries.map (g : 𝕂 →+* 𝕂) w' = 1
    rw [← map_mul, ew, map_one]
  have ef' : f' = algebraMap 𝕂 (Bounded p) (g u) * ((Z.map g).map Order.lin).prod * W := by
    apply Subtype.ext
    rw [eq, ef]
    change PowerSeries.map (g : 𝕂 →+* 𝕂) (C u * (Z.map Order.lin).prod.val * w.val) =
      C (g u) * ((Z.map g).map Order.lin).prod.val * PowerSeries.map (g : 𝕂 →+* 𝕂) w.val
    rw [Order.val_prod, Order.val_prod, map_mul, map_mul, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    simp
  rw [ef', ef, Order.apply_factors h ((map_ne_zero g).mpr hu) _ unit,
    Order.apply_factors h hu _ (Order.isUnit_of_principal hw)]
  have count := Multiset.count_map_eq_count' g Z g.injective c
  rw [fixes] at count
  rw [count]

theorem exists_pow_eq_of_dvd {v : {c : 𝕂 // ‖c‖ < 1} → Valuation (Bounded p) ℤᵐ⁰} (h : ∀ c, IsOrder c.val (v c))
    {ℓ : ℕ} (prime : ℓ.Prime) (ne : ℓ ≠ p) {f : Bounded p} (dvd : ∀ c, (ℓ : ℤ) ∣ log (v c f)) : ∃ f' : Bounded p, f' ^ ℓ = f := by
  classical
  by_cases e : f = 0
  · exact ⟨0, by rw [e, zero_pow prime.ne_zero]⟩
  obtain ⟨u, Z, w, hu, hZ, hw, ef⟩ := Order.factors e
  obtain ⟨w', hw', ew⟩ := hw.exists_root prime ne
  obtain ⟨u', eu⟩ := IsAlgClosed.exists_pow_nat_eq u prime.pos
  obtain ⟨Z', eZ⟩ : ∃ Z', Z = ℓ • Z' := by
    refine Multiset.exists_smul_of_dvd_count Z fun c hc => ?_
    have hd := dvd ⟨c, hZ c hc⟩
    rw [ef, Order.apply_factors (h _) hu _ (Order.isUnit_of_principal hw), log_exp, dvd_neg] at hd
    exact_mod_cast hd
  let W : Bounded p := ⟨w', hw'.1⟩
  have eW : W ^ ℓ = w := Subtype.ext (by rw [← ew]; simp [W])
  refine ⟨algebraMap 𝕂 (Bounded p) u' * (Z'.map Order.lin).prod * W, ?_⟩
  rw [ef, mul_pow, mul_pow, eW, ← map_pow, eu, eZ, Multiset.map_nsmul, Multiset.prod_nsmul]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
