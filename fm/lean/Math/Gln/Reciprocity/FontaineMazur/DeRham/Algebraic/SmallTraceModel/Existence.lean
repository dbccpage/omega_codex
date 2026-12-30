import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.SmallTraceModel.OrderOfRoot

open Set Filter

namespace FontaineMazurTheory.DeRham.Algebraic

open _root_.Size Stage FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Size

theorem Stage.Free.exists_stage {R : Rep} {σ : GrowthScale} {d ω s u M D q₀ j₀ : ℕ} {t : Fin (d + 1) → ℤ_[R.ℓ]}
    {G : Set ℤ_[R.ℓ]} {F : ℕ → Matrix (Fin R.r) (Fin R.r) ℤ_[R.ℓ]} (free : Free t (σ (s + 200)) (σ u))
    (independent : AlgebraicIndependent ℤ t) (large : d + ω + R.r + R.ℓ + q₀ + j₀ + 3 ≤ σ.dim 0) (su : s + 200 ≤ u)
    (hM : σ (u + 1) ≤ 2 ^ M) (size : M * (D + 2 * M + 1) ≤ σ 0)
    (near : ∀ a ∈ boundedFractions (σ 0) G, ∃ b ∈ smallRoots (σ s) (range t), (R.ℓ : ℤ_[R.ℓ]) ^ σ (u + 1) ∣ a - b)
    (trace : ∀ q j, (F q ^ j).trace = R.trace q j)
    (entries : ∀ q, R.Good q → q ≤ 2 ^ M → ∀ i k, F q i k ∈ boundedFractions D G)
    (inverse : ∀ q, R.Good q → q ≤ 2 ^ M → (R.ρ (R.frob q)⁻¹).trace ∈ boundedFractions D G)
    (good : R.Good q₀) (hj : 1 ≤ j₀) (pole : (R.ℓ : ℤ_[R.ℓ]) ^ σ u ∣ t 0 * (1 + R.ℓ * R.trace q₀ j₀) - 1) :
    ∃ s : Stage R d ω, s.θ (.X 0) * (1 + R.ℓ * (s.frob q₀ ^ j₀).trace) = 1 := by
  have dim {a} (k) (h : a ≤ σ.dim 0) : a ≤ σ.dim k := h.trans (σ.dim_mono k.zero_le)
  have le {a} (k) (h : a ≤ σ.dim 0) : a ≤ σ k := (dim k h).trans (σ.dim_le_size k)
  have pow k : σ k ^ ω ≤ σ (k + 1) := σ.pow_le_size_succ_of_le_dim le_rfl (dim k (by omega))
  have hr : R.r ≤ σ s := le _ (by omega)
  have hd : d + 1 ≤ σ s := le _ (by omega)
  obtain ⟨g, hg, generates⟩ := (free.mono (σ.mono (by omega)) (σ.mono u.le_succ)).exists_generator
    ((σ.mono (by omega)).trans hM) fun a ha => near a (boundedFractions_mono size le_rfl ha)
  obtain ⟨γ, hγ, growth, contains⟩ := exists_integral_multiple hg
  choose! star root close mem using generates
  have fraction a ha : star a ∈ boundedFractions (σ (s + 73)) (insert γ (range t)) :=
    fraction_of_mem_adjoin independent (dim _ (by rw [Fintype.card_fin]; omega)) hγ
      (mem_smallRoots_of_le (root a ha) (by omega)) (contains (mem a ha))
  obtain ⟨O, hθ, card, basis, holds⟩ := exists_freeOrder independent (le _ (by omega)) hγ growth
  have isFraction {y a j} (ne : y ≠ 0) (hy : y ∈ smallPolyValues (σ (s + 95) * j) (range t))
      (ha : y * a ∈ smallPolyValues (σ (s + 95) * j) (insert γ (range t))) : O.IsFraction a (σ (s + 100) * j) := by
    obtain ⟨P, size, rfl⟩ := mem_smallPolyValues_range.1 hy
    refine ⟨P, ne_zero_of_map ne, bounded_of_size (size.mono (Nat.mul_le_mul_right _ (σ.mono (by omega)))),
      hθ P ▸ holds ha ?_⟩
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by small)
  have zero {x} (hx : x ∈ smallPolyValues (σ (s + 189)) (insert γ (range t))) :=
    free.root_eq_zero (root_of_value (mem_smallRoots_of_le hγ (by omega)) hx)
  have powers {q j} (hq : R.Good q) (le : q ≤ 2 ^ M) (hj : 1 ≤ j) : ∃ y ≠ 0, y ∈ smallPolyValues (σ (s + 95) * j) (range t) ∧
      y * ((F q).map star ^ j).trace ∈ smallPolyValues (σ (s + 95) * j) (insert γ (range t)) := by
    obtain ⟨y, hy, ne, h⟩ := exists_denominator (κ := Fin R.r × Fin R.r) (by rw [Fintype.card_prod, Fintype.card_fin]; small)
      (mem_smallRoots_of_le hγ (by omega)) fun i => fraction _ (entries q hq le i.1 i.2)
    refine ⟨y ^ j, pow_ne_zero _ ne, ?_, ?_⟩
    · rw [mul_comm]; exact pow_mem_smallPolyValues_mul (mem_smallPolyValues_of_le hy (by omega)) j
    have := trace_pow_mem (M := y • (F q).map star) (fun i k => h (i, k)) hj
    rw [smul_pow, Matrix.trace_smul] at this
    exact smallPolyValues_mono (Nat.mul_le_mul_right _ (by small)) le_rfl this
  have congruent {q} (hq : R.Good q) (le : q ≤ 2 ^ M) j :
      (R.ℓ : ℤ_[R.ℓ]) ^ σ (u + 1) ∣ R.trace q j - ((F q).map star ^ j).trace :=
    trace q j ▸ dvd_trace_pow_sub (fun i k => close _ (entries q hq le i k)) j
  have hL := (pow u).trans hM
  refine ⟨{ O with
    S := σ (s + 100), L := σ u, large := le _ (by omega), pow_le := (pow _).trans (σ.mono (by omega))
    le_pow := hL.trans (Nat.pow_le_pow_right two_pos
      (((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans size).trans (σ.mono (by omega))))
    card_le := card.trans (σ.mono (by omega))
    holds_mul i j := holds (mul_mem_smallPolyValues (basis i) (basis j)) (by small)
    free hx := zero ?_
    frob q := (F q).map star
    isFraction hq le hj := let ⟨_, ne, hy, h⟩ := powers hq (le.trans hL) hj; isFraction ne hy h
    near hq le _ := (pow_dvd_pow _ (pow u)).trans (congruent hq (le.trans hL) _)
    inverse {q} hq le := ?_ }, ?_⟩
  · refine smallPolyValues_mono ?_ le_rfl (value_of_holds (hx.mono (pow _) (pow _))
      (fun i => .inr ⟨i, ((hθ _).trans (MvPolynomial.aeval_X t i)).symm⟩) basis)
    change Fintype.card (Fin (d + 1)) * _ + _ + _ + Fintype.card O.ι ≤ _
    rw [Fintype.card_fin]; small
  · have ha := inverse q hq (le.trans hL)
    obtain ⟨y, hy, ne, h⟩ := exists_denominator (κ := Unit) (σ.one_le _) (mem_smallRoots_of_le hγ (by omega))
      fun _ => fraction _ ha
    refine ⟨_, ?_, (pow_dvd_pow _ (pow u)).trans (close _ ha)⟩
    rw [← mul_one (σ (s + 100))]
    refine isFraction ne ?_ ?_ <;> rw [mul_one]
    exacts [mem_smallPolyValues_of_le hy (by omega), mem_smallPolyValues_of_le (h ()) (by omega)]
  have hq : q₀ ≤ 2 ^ M := (le _ (by omega)).trans hM
  obtain ⟨y, ne, hy, h⟩ := powers good hq hj
  have dvd := (pow_dvd_pow _ (σ.mono u.le_succ)).trans (congruent good hq j₀)
  change O.θ _ * (1 + _ * ((F q₀).map star ^ j₀).trace) = 1
  generalize ((F q₀).map star ^ j₀).trace = b at h dvd
  have bound : σ (s + 95) * j₀ ≤ σ (s + 96) := σ.mul_le le_rfl (le _ (by omega))
  replace hy := smallPolyValues_mono bound (subset_insert γ _) hy
  replace h := smallPolyValues_mono bound le_rfl h
  have ht : t 0 ∈ smallPolyValues (σ s) (insert γ (range t)) := mem_smallPolyValues_of_mem (.inr ⟨0, rfl⟩)
  have hℓ : (R.ℓ : ℤ_[R.ℓ]) ∈ smallPolyValues (σ s) (insert γ (range t)) := natCast_mem_smallPolyValues (le _ (by omega))
  have := zero (x := t 0 * (y + R.ℓ * (y * b)) - y) (by small)
    (by convert (pole.sub (dvd.mul_left (t 0 * R.ℓ))).mul_left y using 1; ring)
  rw [hθ, MvPolynomial.aeval_X]
  exact mul_left_cancel₀ ne (by linear_combination this)

theorem exists_stage {R : Rep} {O : Size.Order ℤ_[R.ℓ]} {C : ℕ} (sizes : ∀ x, R.SizesLE O x ((x + 2) ^ C))
    {q j : ℕ} (good : R.Good q) (hj : 1 ≤ j) (h : Transcendental ℤ (R.trace q j)) :
    ∃ d, ∃ᶠ ω in atTop, ∃ s : Stage R d ω, s.θ (.X 0) * (1 + R.ℓ * (s.frob q ^ j).trace) = 1 := by
  set k := Fintype.card (O.σ ⊕ O.ι)
  suffices ∀ ω, ∃ d : Fin k, ∃ s : Stage R d ω, s.θ (.X 0) * (1 + R.ℓ * (s.frob q ^ j).trace) = 1 from
    let ⟨d, h⟩ := frequently_exists.1 (Frequently.of_forall (f := atTop) this); ⟨d, h⟩
  intro ω
  have traces := trace_polylog sizes
  have unit p : IsUnit (1 + R.ℓ * R.trace p j) := by
    simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (R.ℓ * -R.trace p j) (mul_mem_nonunits_left PadicInt.p_nonunit)
  choose τ hτ using fun p => (unit p).exists_right_inv
  obtain ⟨f, -, hf⟩ : τ ∈ polylog (range (generators O)) := polylog_of_mul (fun p => (unit p).ne_zero)
    (add_mem (one_mem _) (mul_mem (natCast_mem _ R.ℓ) (traces j))) (by convert one_mem (polylog (R := R) _); exact funext hτ)
  have transcendental : Transcendental ℤ (τ q) := fun alg => h <| by
    have := IsAlgebraic.of_mul (z := 1 + R.ℓ * R.trace q j) (mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul_eq_one (hτ q)))
      alg (by rw [mul_comm, hτ]; exact isAlgebraic_one)
    exact .of_mul (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 R.prime.out.ne_zero)) (isAlgebraic_nat R.ℓ)
      (by simpa using this.sub isAlgebraic_one)
  obtain ⟨F, trace, entries⟩ := exists_companion traces
  obtain ⟨c, entries, inverse⟩ := ((eventually_all.2 fun i => eventually_all.2 fun k => eventually_fraction (entries i k)).and
    (eventually_fraction (inverse_polylog traces))).exists
  obtain ⟨σ, large⟩ : ∃ σ : GrowthScale, k + ω + R.r + R.ℓ + q + j + 3 ≤ σ 0 := ⟨_, GrowthScale.le_slowest 0 _ 0⟩
  set B := σ (400 * (k + 1))
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 <| IsModerate.eventually_le_two_pow
    (f := fun y => (y + 1) * B * (((y + 1) * B + 2) ^ c + 2 * ((y + 1) * B) + 1)) (by moderate)
  obtain ⟨x, hx, free⟩ := frequently_atTop.1 (frequently_free transcendental σ (200 * (k + 1))) (2 ^ y₀ + f q)
  have base := le_pow_size σ x 0
  have := Nat.two_pow_pos y₀
  obtain ⟨d, hd, t, s, u, su, hu, independent, dvd, free, near⟩ := exists_maximal_free (σ := σ.pow x)
    (show k ≤ σ 0 by omega) (boundedFractions_mono (by omega) le_rfl (hf q q good q.lt_two_pow_self.le)) free
  refine ⟨⟨d, hd⟩, free.exists_stage independent (show _ ≤ σ 0 by omega) su ?_
    ((hy₀ (Nat.log 2 (x + 2)) (Nat.le_log_of_pow_le one_lt_two (by omega))).trans
      ((Nat.pow_log_le_self 2 (by omega)).trans base)) near trace (fun p hp le i k => entries i k _ p hp le)
    (inverse _) good hj ?_⟩
  · rw [pow_mul]
    exact ((σ.pow x).mono hu).trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two _).le _)
  · convert dvd.mul_left (-(1 + R.ℓ * R.trace q j)) using 1
    linear_combination hτ q

end FontaineMazurTheory.DeRham.Algebraic
