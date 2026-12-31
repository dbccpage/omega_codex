import Gln.Reciprocity.FontaineMazur.Character.Means.Multiplicity

noncomputable section

open Filter Topology Finset Module FontaineMazurTheory.Primes
open scoped ComplexConjugate

namespace FontaineMazurTheory.Character

variable {Ω ι : Type} [Field Ω] [CharZero Ω] {ℓ : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ}

theorem isArithmetic_trivial (mem : ℓ ∈ bad) : IsArithmetic bad ⊤ 0 (1 : Gal(Ω/ℚ) → PadicAlgCl ℓ) := by
  refine ⟨⟨mem, isOpen_univ, le_top, isTrace_monoidHom 1, continuous_const, fun _ _ _ => rfl, fun _ i _ α hα => ?_⟩,
    ⊥, inferInstance, fun _ _ => one_mem _⟩
  rw [eigenvalues_eq (Z := {1}) (by simp), Multiset.mem_singleton] at hα
  simpa [hα] using isPure_natCast (ℓ := ℓ) 1

theorem isArithmetic_prod {w : ι → ℕ} {τ : ι → Gal(Ω/ℚ) → PadicAlgCl ℓ} (mem : ℓ ∈ bad)
    (h : ∀ i, IsArithmetic bad ⊤ (w i) (τ i)) (s : Finset ι) : IsArithmetic bad ⊤ (∑ i ∈ s, w i) (∏ i ∈ s, τ i) := by
  induction s using Finset.cons_induction with
  | empty => exact isArithmetic_trivial mem
  | cons i s _ ih => rw [sum_cons, prod_cons]; exact (h i).mul ih

theorem IsPureTrace.norm_div_le {H : Subgroup Gal(Ω/ℚ)} {p w r : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {φ : Gal(Ω/ℚ)}
    (h : IsPureTrace bad H w τ) (σ : PadicAlgCl ℓ →+* ℂ) (hφ : IsGoodFrobenius bad p φ) (rank : τ 1 = r) :
    ‖σ (τ φ) / (√p : ℝ) ^ w‖ ≤ r := by
  rw [norm_div]
  exact div_le_of_le_mul₀ (norm_nonneg _) r.cast_nonneg (by simpa [rank, abs_of_nonneg] using h.norm_le σ hφ 1)

theorem norm_sub_sq_le_of_norm_sum [Fintype ι] {z : ι → ℂ} {r : ι → ℝ} (le : ∀ i, ‖z i‖ ≤ r i) {η : ℝ}
    (large : 1 + ∑ i, r i - η ≤ ‖1 + ∑ i, z i‖) (i : ι) : ‖z i - r i‖ ^ 2 ≤ 2 * r i * (r i + 1) * η := by
  classical
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i), ← add_assoc, ← add_assoc] at large
  have h := large.trans (norm_add_le_of_le le_rfl (norm_sum_le_of_le _ fun i _ => le i))
  have h₀ := (norm_nonneg _).trans (le i)
  have h₁ : 1 + r i - ‖1 + z i‖ ≤ η := by linarith
  have e : ‖z i - r i‖ ^ 2 = (r i + 1) * (‖z i‖ ^ 2 + r i) - r i * ‖1 + z i‖ ^ 2 := by
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  grw [e, le i, ← h₁]
  nlinarith [mul_nonneg h₀ (sq_nonneg (1 + r i - ‖1 + z i‖))]

variable [IsGalois ℚ Ω]

theorem IsPureTrace.weight_unique {w w' : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} (h : IsPureTrace bad ⊤ w τ)
    (h' : IsPureTrace bad ⊤ w' τ) (ne : τ 1 ≠ 0) : w = w' := by
  obtain ⟨p, hp, good⟩ := Nat.infinite_setOf_prime.exists_notMem_finset bad
  obtain ⟨σ⟩ := nonempty_complexEmbedding (ℓ := ℓ)
  obtain ⟨α, mem⟩ : ∃ α, α ∈ eigenvalues τ (frob Ω p ^ 1) := by
    refine Multiset.exists_mem_of_ne_zero fun e => ne ?_
    rw [← pow_zero (frob Ω p ^ 1), h.isTrace.apply_pow trivial, e, Multiset.map_zero, Multiset.sum_zero]
  have := ((h.pure (good_frob good hp) 1 trivial α mem).norm_sq σ).symm.trans
    ((h'.pure (good_frob good hp) 1 trivial α mem).norm_sq σ)
  simpa using Nat.pow_right_injective (Nat.Prime.two_le hp) (Nat.cast_injective this)

variable [IsAlgClosed Ω]

section Moments

variable [Fintype ι] {w : ι → ℕ} {τ : ι → Gal(Ω/ℚ) → PadicAlgCl ℓ} {R : ℕ}
  (h : ∀ i, IsArithmetic bad ⊤ (w i) (τ i)) (σ : PadicAlgCl ℓ →+* ℂ) (rank : ∑ i, τ i 1 = R)

include h rank

theorem exists_meanSquare_of_irreducible (irr : ∀ i, IsIrreducibleTrace ⊤ (τ i)) :
    ∃ m : ℕ, HasMean (fun p => ‖∑ i, normalTrace σ (w i) (τ i) p‖ ^ 2) m ∧
      R ^ 2 ≤ finrank (PadicAlgCl ℓ) (translates (∑ i, τ i)) ^ 3 * m := by
  have (i j : ι) : ∃ m : ℕ, (τ j = τ i → m = 1) ∧
      HasMean (fun p => normalTrace σ (w i) (τ i) p * conj (normalTrace σ (w j) (τ j) p)) m := by
    by_cases e : τ j = τ i
    · rw [(h j).weight_unique (e ▸ (h i).1) (irr j).one_ne_zero, e]
      exact ⟨1, by simpa using (h i).hasMean_mul_conj_self (irr i) σ⟩
    · simpa [e] using (h i).exists_hasMean_mul_conj (h j) σ
  choose m one mean using this
  refine ⟨∑ i, ∑ j, m i j, ?_, (sq_rank_le_card_pairs irr rank).trans ?_⟩
  · simpa only [← Complex.mul_conj', map_sum, sum_mul_sum, Nat.cast_sum] using
      HasMean.sum (fun i => .sum (mean i) univ) univ
  · simp only [card_filter]
    gcongr with i _ j
    split_ifs with e
    exacts [(one i j e).ge, Nat.zero_le _]

theorem exists_meanSquare : ∃ m : ℕ, HasMean (fun p => ‖∑ i, normalTrace σ (w i) (τ i) p‖ ^ 2) m ∧
    R ^ 2 ≤ finrank (PadicAlgCl ℓ) (translates (∑ i, τ i)) ^ 3 * m := by
  choose n θ irr eq using fun i => (h i).isTrace.exists_eq_sum
  obtain ⟨m, mean, le⟩ := exists_meanSquare_of_irreducible (R := R)
    (fun i : Σ i, Fin (n i) => (h i.1).of_isSummand (irr i.1 i.2).2) σ
    (by simpa [eq, Fintype.sum_sigma] using rank) fun i => (irr i.1 i.2).1
  refine ⟨m, by simpa only [eq, normalTrace_sum, Fintype.sum_sigma] using mean, ?_⟩
  rwa [show ∑ i, τ i = ∑ i : Σ i, Fin (n i), θ i.1 i.2 by simp only [eq, Fintype.sum_sigma]]

theorem exists_large_moment (mem : ℓ ∈ bad) {t : ℝ} (h₀ : 0 < t) (lt : t < R) :
    ∃ n m : ℕ, HasMean (fun p => ‖∑ i, normalTrace σ (w i) (τ i) p‖ ^ n) m ∧ t ^ n < m := by
  have := (sum_induction (s := univ) τ (IsTrace ⊤) (fun _ _ => IsTrace.add) isTrace_zero fun i _ => (h i).isTrace).finiteDimensional
  obtain ⟨s, growth⟩ := exists_finrank_translates_pow_le (∑ i, τ i)
  have hq : 1 < (R / t) ^ 2 := one_lt_pow₀ ((one_lt_div h₀).2 lt) two_ne_zero
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ((n + 1 : ℝ) ^ s) ^ 3 < ((R / t) ^ 2) ^ n := by
    generalize (R / t) ^ 2 = q at hq
    obtain ⟨n, hn⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt (s * 3) hq).comp
      (tendsto_add_atTop_nat 1)).eventually_lt_const (u := 1 / q) (by positivity)).exists
    rw [Function.comp, pow_succ, ← div_div, div_lt_div_iff_of_pos_right (by positivity), div_lt_one (by positivity)] at hn
    exact ⟨n, by simpa [pow_mul] using hn⟩
  obtain ⟨m, mean, le⟩ := exists_meanSquare (R := R ^ n) (fun e : Fin n → ι => isArithmetic_prod mem (fun j => h (e j)) univ) σ
    (by simp [← rank, Fintype.sum_pow])
  rw [← Fintype.sum_pow] at le
  refine ⟨n * 2, m, mean.congr ∅ fun p _ _ => ?_, ?_⟩
  · rw [pow_mul, ← Complex.ofReal_pow _ n, ← norm_pow, Fintype.sum_pow]
    simp [normalTrace, prod_pow_eq_pow_sum]
  · grw [growth n] at le
    rw [← pow_mul' _ n, div_pow, lt_div_iff₀ (by positivity), pow_mul (R : ℝ)] at hn
    exact lt_of_mul_lt_mul_left (hn.trans_le (mod_cast le)) (by positivity)

end Moments

variable [Finite ι] {H : ι → Subgroup Gal(Ω/ℚ)} {w : ι → ℕ} {τ : ι → Gal(Ω/ℚ) → PadicAlgCl ℓ}

theorem exists_minorant (mem : ℓ ∈ bad) (h : ∀ a, IsArithmetic bad (H a) (w a) (τ a)) (σ : PadicAlgCl ℓ →+* ℂ)
    {ε : ℝ} (hε : 0 < ε) : ∃ (u : ℕ → ℝ) (m : ℝ), 0 < m ∧ HasMean (fun p => u p) m ∧ ∀ p φ, IsGoodFrobenius bad p φ →
      u p ≤ 1 ∧ (0 < u p → ∀ a, ‖σ (τ a φ) / (√p : ℝ) ^ w a - σ (τ a 1)‖ ≤ ε) := by
  let := Fintype.ofFinite ι
  have fin (a) := (h a).finiteIndex
  choose r rank _ using fun a => (h a).isTrace.exists_rank
  choose d x hx using fun a => exists_isTransversal (le_top (a := H a))
  have ind_eq (a) := (hx a).ind_eq (h a).isTrace.conj
  obtain ⟨η, ⟨η0, η1⟩, small⟩ : ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∀ a, 2 * r a * (r a + 1) * η ≤ ε ^ 2 :=
    (Eventually.and (Ioo_mem_nhdsGT one_pos) (nhdsWithin_le_nhds (eventually_all.2 fun a =>
      ((continuous_const_mul _).tendsto' 0 0 (mul_zero _)).eventually_le_const (by positivity)))).exists
  set R : ℕ := 1 + ∑ i : Σ a, Fin (d a), r i.1 with hR
  have R1 : (1 : ℝ) ≤ R := mod_cast Nat.le_add_right ..
  obtain ⟨n, m, mean, lt⟩ := exists_large_moment (bad := bad) (ι := Option ι) (w := (Option.elim · 0 w)) (R := R) (t := R - η)
    (τ := (Option.elim · 1 fun a => ind (H a) (τ a))) (Option.rec (isArithmetic_trivial mem) fun a => (h a).induce) σ
    (by simp [hR, ind_eq, rank, Fintype.sum_sigma]) mem (by linarith) (by linarith)
  let F (p) := 1 + ∑ a, normalTrace σ (w a) (ind (H a) (τ a)) p
  refine ⟨fun p => (‖F p‖ ^ n - (R - η) ^ n) / R ^ n, (m - (R - η) ^ n) / R ^ n, div_pos (sub_pos.2 lt) (by positivity),
    ?_, fun p φ hφ => ?_⟩
  · simpa [F, normalTrace, div_eq_mul_inv, sub_eq_add_neg] using (mean.add (.const (-(R - η) ^ n))).mul_const ((R : ℂ) ^ n)⁻¹
  let z (i : Σ a, Fin (d a)) := σ (τ i.1 ((x i.1 i.2)⁻¹ * φ * x i.1 i.2)) / (√p : ℝ) ^ w i.1
  have bound (i) : ‖z i‖ ≤ r i.1 :=
    (h i.1).norm_div_le σ ⟨hφ.prime, hφ.good, by simpa using hφ.isFrobenius.conj (x i.1 i.2)⁻¹⟩ (rank _)
  have eq : F p = 1 + ∑ i, z i := by
    simp only [F, z, fun a => (h a).induce.normalTrace_eq σ hφ, ind_eq, map_sum, sum_div, Fintype.sum_sigma]
  have cast : (R : ℝ) = 1 + ∑ i : Σ a, Fin (d a), (r i.1 : ℝ) := mod_cast hR
  refine ⟨div_le_one_of_le₀ ((sub_le_self _ (pow_nonneg (by linarith) n)).trans ?_) (by positivity), fun pos a => ?_⟩
  · gcongr
    rw [eq, cast]
    exact norm_add_le_of_le norm_one.le (norm_sum_le_of_le _ fun i _ => bound i)
  have large := lt_of_pow_lt_pow_left₀ n (norm_nonneg _) (sub_pos.1 ((div_pos_iff_of_pos_right (by positivity)).1 pos))
  rw [eq, cast] at large
  obtain ⟨i, hi, -⟩ := (hx a).existsUnique 1 trivial
  simpa [z, rank, (h a).isTrace.conj (x a i) (by simpa using hi)] using
    le_of_sq_le_sq ((norm_sub_sq_le_of_norm_sum bound large.le ⟨a, i⟩).trans (small a)) hε.le

open Classical in
theorem exists_share (h : ∀ a, IsArithmetic bad (H a) (w a) (τ a)) (σ : PadicAlgCl ℓ →+* ℂ) {U : Set Gal(Ω/ℚ)}
    (hU : U ∈ 𝓝 1) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ c > 1, ∀ᶠ X : ℝ in atTop, δ * Real.log c ≤
      ∑ p ∈ Primes.between X (c * X) with ∀ φ, Primes.IsFrobenius p φ →
        φ ∈ U ∧ ∀ a, ‖σ (τ a φ) / (√(p : ℕ) : ℝ) ^ w a - σ (τ a 1)‖ ≤ ε, Real.log p / p := by
  obtain ⟨N, isOpen, sub⟩ : ∃ N : Subgroup Gal(Ω/ℚ), IsOpen (N : Set Gal(Ω/ℚ)) ∧ (N : Set _) ⊆ U :=
    let ⟨E, _, sub⟩ := (krullTopology_mem_nhds_one_iff ℚ Ω U).1 hU
    ⟨_, E.fixingSubgroup_isOpen, sub⟩
  obtain ⟨bad', inertia, le⟩ := ((eventually_inertiaOutside_le isOpen).and (eventually_ge_atTop (insert ℓ bad))).exists
  obtain ⟨mem, le⟩ := insert_subset_iff.1 le
  obtain ⟨u, m, pos, mean, near⟩ := exists_minorant (ι := Option ι) (H := (Option.elim · N H)) (w := (Option.elim · 0 w))
    (τ := (Option.elim · (res N 1) τ)) mem
    (Option.rec ((isArithmetic_trivial mem).restrict le_top isOpen inertia) fun a => (h a).mono le) σ (lt_min hε one_half_pos)
  refine ⟨m / 4, by positivity, fun c => mean.share pos bad' fun p good hp => ?_⟩
  split_ifs with no
  · exact (near p _ (good_frob good hp)).1
  refine not_lt.1 fun pos => no fun φ hφ => ?_
  have := (near p φ ⟨hp, good, hφ⟩).2 pos
  refine ⟨sub (by_contra fun out : φ ∉ N => ?_), fun a => (this (some a)).trans (min_le_left ..)⟩
  have := this none
  norm_num [res_of_notMem out, res_of_mem N.one_mem] at this

end FontaineMazurTheory.Character
