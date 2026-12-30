import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Defs

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology Set Function
open scoped NNReal

variable {σ : Scale} {s t : ℝ} {m n : σ → ℕ} {α : Type*}

theorem exists_dvd_tendsto {X : σ → ℝ} (h : Tendsto X σ.𝒰 atTop) (t : ℝ) :
    ∃ n : σ → ℤ, Tendsto (fun i => n i / X i) σ.𝒰 (𝓝 t) ∧ ∀ m : ℕ+, ∀ᶠ i in σ.𝒰, (m : ℤ) ∣ n i := by
  obtain ⟨m, a, b⟩ := σ.exists_slow (P := fun m i => m.factorial * m ≤ X i) fun _ => h.eventually_ge_atTop _
  refine ⟨fun i => (m i).factorial * ⌊t * X i / (m i).factorial⌋, ?_, fun k => (a.eventually_ge_atTop k).mono fun i l =>
    (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial k.2 l)).mul_right _⟩
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (by simp) ?_ ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp a))
  filter_upwards [b, a.eventually_gt_atTop 0, h.eventually_gt_atTop 0] with i b p q
  have F : (0 : ℝ) < (m i).factorial := by positivity
  have x := (le_div_iff₀' F).1 (Int.floor_le (t * X i / (m i).factorial))
  have y := (div_lt_iff₀' F).1 (Int.lt_floor_add_one (t * X i / (m i).factorial))
  refine le_trans (b := (m i).factorial / X i) ?_ ((div_le_div_iff₀ q (mod_cast p)).2 (by rwa [one_mul]))
  rw [div_sub' q.ne', norm_div, Real.norm_of_nonneg q.le]; gcongr
  push_cast; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem exists_divisible (t : ℝ) : ∃ q : σ → ℚ, Tendsto (fun i => (q i / σ.N i : ℝ)) σ.𝒰 (𝓝 t) ∧ (∀ c : ℚ, ∀ᶠ i in σ.𝒰, ∃ k : ℤ, c * q i = k) ∧
    (t = 1 → ∀ i, IsSquare (q i)) := by
  have key {n : σ → ℤ} (h : ∀ m : ℕ+, ∀ᶠ i in σ.𝒰, (m : ℤ) ∣ n i) (c : ℚ) : ∀ᶠ i in σ.𝒰, ∃ k : ℤ, c * n i = k :=
    (h ⟨_, c.den_pos⟩).mono fun i ⟨k, e⟩ => ⟨c.num * k, by simp [e, ← mul_assoc]⟩
  by_cases h : t = 1
  · obtain ⟨n, a, b⟩ := exists_dvd_tendsto (Real.tendsto_sqrt_atTop.comp σ.tendsto_cast) 1
    exact ⟨fun i => (n i * n i : ℤ), by simpa [h, div_mul_div_comm] using a.mul a, key fun m => (b m).mono fun _ h => h.mul_right _, by simp⟩
  · obtain ⟨n, a, b⟩ := exists_dvd_tendsto σ.tendsto_cast t
    exact ⟨fun i => n i, by simpa using a, key b, by simp [h]⟩

theorem exists_isExponent : ∃ n : ℝ → σ → ℕ, IsExponent n := by
  choose q a b c using exists_divisible (σ := σ)
  have I : LinearIndepOn ℚ id ({1} : Set ℝ) := by simp
  let B := Module.Basis.extend I
  obtain ⟨L, e⟩ : ∃ L : ℝ →ₗ[ℚ] σ → ℚ, ∀ x, L (B x) = q (B x) := ⟨_, B.constr_basis ℚ _⟩
  have h (t) : Tendsto (fun i => (L t i / σ.N i : ℝ)) σ.𝒰 (𝓝 t) ∧ ∀ c : ℚ, ∀ᶠ i in σ.𝒰, ∃ k : ℤ, c * L t i = k := by
    induction B.mem_span t using Submodule.span_induction with
    | mem _ m => obtain ⟨x, rfl⟩ := m; rw [e]; exact ⟨a _, b _⟩
    | zero => exact ⟨by simp, fun _ => .of_forall fun _ => ⟨0, by simp⟩⟩
    | add x y _ _ u v => exact ⟨by simpa [add_div] using u.1.add v.1, fun c => ((u.2 c).and (v.2 c)).mono fun i ⟨⟨k, u⟩, l, v⟩ =>
        ⟨k + l, by simp [mul_add, u, v]⟩⟩
    | smul r x _ u => rw [map_smul]; exact ⟨by simpa [mul_div_assoc, Rat.smul_def] using u.1.const_mul (r : ℝ), fun c => by simpa [mul_assoc] using u.2 (c * r)⟩
  have k {t} (p : 0 ≤ t) : ∀ᶠ i in σ.𝒰, (⌊L (t ⊔ 0) i⌋₊ : ℚ) = L t i := by
    obtain rfl | p := p.eq_or_lt
    · simp
    filter_upwards [(h t).1.eventually_const_lt p, (h t).2 1] with i l ⟨k, e⟩
    rw [one_mul] at e
    rw [e, div_pos_iff_of_pos_right (mod_cast σ.N_pos i)] at l
    lift k to ℕ using mod_cast l.le
    simp [p.le, e]
  refine ⟨fun t i => ⌊L (t ⊔ 0) i⌋₊, fun h => by ext; simp [h], fun p => (h _).1.congr' ((k p).mono fun i e => by simp [← e]), fun a b => ?_,
    fun t m p => ?_, ?_⟩
  · filter_upwards [k a, k b, k (add_nonneg a b)] with i a b c
    rw [← Nat.cast_inj (R := ℚ), Nat.cast_add, a, b, c]; simp
  · filter_upwards [k (le_max_right t 0), (h (t ⊔ 0)).2 (m : ℚ)⁻¹] with i a ⟨k, e⟩
    rw [inv_mul_eq_iff_eq_mul₀ (mod_cast p), ← a, sup_right_idem] at e
    exact Int.natCast_dvd_natCast.1 ⟨k, mod_cast e⟩
  · have := e ⟨1, I.subset_extend _ rfl⟩
    simp only [B, Module.Basis.coe_extend] at this
    exact (k zero_le_one).mono fun i e => by rw [← Rat.isSquare_natCast_iff, e, this]; exact c 1 rfl i

theorem isExponent_exponent : IsExponent (expo (σ := σ)) := by rw [expo]; exact Classical.epsilon_spec exists_isExponent

theorem exponent_eq_zero_of_nonpos (h : t ≤ 0) (i : σ) : expo t i = 0 := congrFun (isExponent_exponent.of_nonpos h) i

@[simp] theorem scaledExponent_zero (i : σ) : expo 0 i = 0 := exponent_eq_zero_of_nonpos le_rfl i

theorem tendsto_exponent_div (h : 0 ≤ t) : Tendsto (fun i : σ => (expo t i / σ.N i : ℝ)) σ.𝒰 (𝓝 t) := isExponent_exponent.tendsto h

theorem scaledExponent_add (a : 0 ≤ s) (b : 0 ≤ t) : ∀ᶠ i : σ in σ.𝒰, expo (s + t) i = expo s i + expo t i := isExponent_exponent.add a b

theorem eventually_dvd_exponent (t) {m : ℕ} (h : m ≠ 0) : ∀ᶠ i : σ in σ.𝒰, m ∣ expo t i := isExponent_exponent.dvd t h

theorem eventually_isSquare_exponent_one : ∀ᶠ i : σ in σ.𝒰, IsSquare (expo 1 i) := isExponent_exponent.square

theorem scaledExponent_sum {S : Finset α} {t : α → ℝ} (h : ∀ a ∈ S, 0 ≤ t a) : ∀ᶠ i : σ in σ.𝒰, expo (∑ a ∈ S, t a) i = ∑ a ∈ S, expo (t a) i := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a S _ k =>
    rw [Finset.forall_mem_cons] at h
    filter_upwards [k h.2, scaledExponent_add h.1 (Finset.sum_nonneg h.2)] with i a b; simp only [Finset.sum_cons, a, b]

theorem eventually_exponent_nat_mul (m : ℕ) (t : ℝ) : ∀ᶠ i : σ in σ.𝒰, expo (m * t) i = m * expo t i := by
  obtain h | h := le_total t 0
  · simp [exponent_eq_zero_of_nonpos h, exponent_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos m.cast_nonneg h)]
  · simpa using scaledExponent_sum (σ := σ) (S := .range m) fun _ _ => h

theorem eventually_exponent_eq_add_sub (a : 0 ≤ s) (b : s ≤ t) : ∀ᶠ i : σ in σ.𝒰, expo t i = expo s i + expo (t - s) i := by simpa using scaledExponent_add (σ := σ) a (sub_nonneg.2 b)

theorem scaledExponent_mono (h : s ≤ t) : ∀ᶠ i : σ in σ.𝒰, expo s i ≤ expo t i := by
  obtain p | p := le_total s 0
  · simp [exponent_eq_zero_of_nonpos p]
  · exact (eventually_exponent_eq_add_sub p h).mono fun _ _ => by omega

theorem eventually_exponent_lt_mul (p : 0 < t) (h : s < t) : ∀ᶠ i : σ in σ.𝒰, expo s i < t * σ.N i := by
  obtain q | q := le_total s 0
  · simp [exponent_eq_zero_of_nonpos q, p, σ.N_pos]
  · exact ((tendsto_exponent_div q).eventually_lt_const h).mono fun i => (div_lt_iff₀ (mod_cast σ.N_pos i)).1

theorem eventually_mul_lt_exponent (h : s < t) : ∀ᶠ i : σ in σ.𝒰, s * σ.N i < expo t i := by
  obtain q | q := le_total t 0
  · exact .of_forall fun i => (mul_neg_of_neg_of_pos (h.trans_le q) (mod_cast σ.N_pos i)).trans_le (Nat.cast_nonneg _)
  · exact ((tendsto_exponent_div q).eventually_const_lt h).mono fun i => (lt_div_iff₀ (mod_cast σ.N_pos i)).1

theorem eventually_exponent_lt_of_lt_one (h : t < 1) : ∀ᶠ i : σ in σ.𝒰, expo t i < σ.N i := by simpa using eventually_exponent_lt_mul (σ := σ) one_pos h

theorem tendsto_exponent_atTop (h : 0 < t) : Tendsto (expo (σ := σ) t) σ.𝒰 atTop :=
  (tendsto_natCast_atTop_iff (R := ℝ)).1 (tendsto_atTop_mono' _ ((eventually_mul_lt_exponent (half_lt_self h)).mono fun _ => le_of_lt) (σ.tendsto_cast.const_mul_atTop (half_pos h)))

theorem scaledExponent_pos (h : 0 < t) : ∀ᶠ i : σ in σ.𝒰, 0 < expo t i := (tendsto_exponent_atTop h).eventually_gt_atTop 0

theorem eventually_exponent_add_le (p : 0 < t) (h : s < t) (m : ℕ) : ∀ᶠ i : σ in σ.𝒰, expo s i + m ≤ expo t i := by
  obtain q | q := le_total s 0
  · simpa [exponent_eq_zero_of_nonpos q] using (tendsto_exponent_atTop (σ := σ) p).eventually_ge_atTop m
  · filter_upwards [eventually_exponent_eq_add_sub q h.le, (tendsto_exponent_atTop (sub_pos.2 h)).eventually_ge_atTop m]; omega

namespace IsCount

theorem mono (h : IsCount n) (l : ∀ᶠ i : σ in σ.𝒰, m i ≤ n i) : IsCount m := h.imp fun _ h => (l.and h).mono fun _ h => h.1.trans h.2

theorem of_le (h : ∀ᶠ i : σ in σ.𝒰, n i ≤ t * σ.N i) : IsCount n := ⟨⌈t⌉₊, h.mono fun i h => by rify; grw [h, ← Nat.le_ceil]⟩

theorem of_tendsto (h : Tendsto (fun i => (n i / σ.N i : ℝ)) σ.𝒰 (𝓝 t)) : IsCount n :=
  of_le ((h.eventually_le_const (lt_add_one t)).mono fun i => (div_le_iff₀ (mod_cast σ.N_pos i)).1)

protected theorem N : IsCount σ.N := ⟨1, by simp⟩

protected theorem expo (t) : IsCount (expo (σ := σ) t) := (of_tendsto (tendsto_exponent_div (abs_nonneg t))).mono (scaledExponent_mono (le_abs_self t))

protected theorem const (c : ℕ) : IsCount fun _ : σ => c := ⟨c, .of_forall fun i => Nat.le_mul_of_pos_right _ (σ.N_pos i)⟩

protected theorem add (a : IsCount m) (b : IsCount n) : IsCount fun i => m i + n i :=
  let ⟨c, a⟩ := a; let ⟨d, b⟩ := b; ⟨c + d, by filter_upwards [a, b] with i a b; linarith⟩

protected theorem sub (a : IsCount m) : IsCount fun i => m i - n i := a.mono (by simp)

protected theorem div (a : IsCount m) : IsCount fun i => m i / n i := a.mono (.of_forall fun _ => Nat.div_le_self ..)

theorem const_mul (a : IsCount n) (c : ℕ) : IsCount fun i => c * n i := let ⟨d, a⟩ := a; ⟨c * d, a.mono fun i a => by dsimp only; grw [a, mul_assoc]⟩

theorem mul_const (a : IsCount n) (c : ℕ) : IsCount fun i => n i * c := by simpa only [mul_comm] using a.const_mul c

protected theorem floor (t : ℝ) : IsCount fun i : σ => ⌊t * σ.N i⌋₊ := ⟨⌈t⌉₊, .of_forall fun i => Nat.floor_le_of_le (by push_cast; grw [← Nat.le_ceil])⟩

protected theorem ceil (t : ℝ) : IsCount fun i : σ => ⌈t * σ.N i⌉₊ := ⟨⌈t⌉₊, .of_forall fun i => Nat.ceil_le.2 (by push_cast; grw [← Nat.le_ceil])⟩

end IsCount

syntax "ordinary" : tactic

macro "ordinary_by " ts:term,+ : tactic => `(tactic| first $[| (with_reducible apply $ts) <;> ordinary]*)

macro_rules | `(tactic| ordinary) => `(tactic| first
  | (with_reducible intro _); ordinary
  | (with_reducible solve_by_elim (maxDepth := 2) -exfalso -symm)
  | (simp only [Pi.mul_def, Pi.add_def, Pi.sub_def, Pi.neg_def, Pi.div_def, Pi.inv_def, Pi.pow_def, Pi.sup_def, Pi.inf_def, Pi.one_def,
      Pi.zero_def, Pi.smul_def, smul_eq_mul, Function.comp_def, Finset.sum_fn, Finset.prod_fn]); ordinary)

macro_rules | `(tactic| ordinary) => `(tactic| ordinary_by IsCount.expo, IsCount.N, IsCount.const, IsCount.add, IsCount.sub, IsCount.div,
  IsCount.const_mul, IsCount.mul_const, IsCount.floor, IsCount.ceil)

variable [Datum] {i : σ} {c : ℝ≥0}

@[simp] theorem size_pos (t) (i : σ) : 0 < size t i := NNReal.rpow_pos ell_pos

@[simp] theorem size_ne_zero (t) (i : σ) : size t i ≠ 0 := (size_pos t i).ne'

@[simp] theorem size_zero (i : σ) : size 0 i = 1 := by simp [size]

theorem size_add (s t) (i : σ) : size (s + t) i = size s i * size t i := by simp only [size, add_mul, NNReal.rpow_add ell_pos.ne']

theorem size_sum (S : Finset α) (t : α → ℝ) (i : σ) : size (∑ a ∈ S, t a) i = ∏ a ∈ S, size (t a) i := by
  induction S using Finset.cons_induction <;> simp [size_add, *]

theorem size_neg (t) (i : σ) : size (-t) i = (size t i)⁻¹ := by simp [size, NNReal.rpow_neg]

theorem size_sub (s t) (i : σ) : size (s - t) i = size s i / size t i := by rw [sub_eq_add_neg, size_add, size_neg, div_eq_mul_inv]

theorem size_rpow (t) (i : σ) (r : ℝ) : size t i ^ r = size (r * t) i := by rw [size, size, ← NNReal.rpow_mul, mul_rotate r]

theorem size_pow (t) (i : σ) (n : ℕ) : size t i ^ n = size (n * t) i := by simp [← size_rpow]

theorem coe_size (t) (i : σ) : (size t i : ℝ) = (ℓ : ℝ) ^ (t * σ.N i) := by simp [size]

theorem size_eq_exp (t) (i : σ) : (size t i : ℝ) = Real.exp (Real.log ℓ * t * σ.N i) := by rw [coe_size, Real.rpow_def_of_pos (mod_cast ell_pos), mul_assoc]

theorem size_natCast (n : ℕ) (i : σ) : size n i = (ℓ : ℝ≥0) ^ (n * σ.N i) := by simp [size, ← NNReal.rpow_natCast]

theorem size_intCast (n : ℤ) (i : σ) : size n i = (ℓ : ℝ≥0) ^ (n * σ.N i) := by simp [size, ← NNReal.rpow_intCast]

@[simp] theorem size_le_size : size s i ≤ size t i ↔ s ≤ t := by
  rw [← NNReal.coe_le_coe, coe_size, coe_size, Real.rpow_le_rpow_left_iff (mod_cast one_lt_ell)]; simp [σ.N_pos]

@[simp] theorem size_lt_size : size s i < size t i ↔ s < t := lt_iff_lt_of_le_iff_le size_le_size

@[gcongr] theorem size_mono (h : s ≤ t) : size s i ≤ size t i := size_le_size.2 h

@[simp] theorem one_le_size : 1 ≤ size t i ↔ 0 ≤ t := by rw [← size_zero i, size_le_size]

@[simp] theorem size_le_one : size t i ≤ 1 ↔ t ≤ 0 := by rw [← size_zero i, size_le_size]

theorem poly_le_size (h : σ.Poly n) (p : 0 < t) : ∀ᶠ i : σ in σ.𝒰, n i ≤ size t i := by
  simpa [← NNReal.coe_le_coe, size_eq_exp] using h.le_exp (mul_pos (Real.log_pos (x := ℓ) (mod_cast one_lt_ell)) p)

theorem const_le_size (c : ℝ≥0) (p : 0 < t) : ∀ᶠ i : σ in σ.𝒰, c ≤ size t i := (poly_le_size (.const ⌈c⌉₊) p).mono fun _ => (Nat.le_ceil c).trans

theorem size_le_const (p : 0 < c) (h : t < 0) : ∀ᶠ i : σ in σ.𝒰, size t i ≤ c :=
  (const_le_size c⁻¹ (neg_pos.2 h)).mono fun i h => by rwa [size_neg, inv_le_inv₀ p (size_pos ..)] at h

theorem mul_size_le (c : ℝ≥0) (h : s < t) : ∀ᶠ i : σ in σ.𝒰, c * size s i ≤ size t i :=
  (const_le_size c (sub_pos.2 h)).mono fun i h => by rwa [size_sub, le_div_iff₀ (size_pos ..)] at h

theorem pow_exponent_le_size (p : 0 < t) (h : s < t) : ∀ᶠ i : σ in σ.𝒰, (ℓ : ℝ≥0) ^ expo s i ≤ size t i :=
  (eventually_exponent_lt_mul p h).mono fun _ h => (NNReal.rpow_natCast ..).ge.trans (NNReal.rpow_le_rpow_of_exponent_le one_lt_ell.le h.le)

theorem size_le_pow_exponent (h : s < t) : ∀ᶠ i : σ in σ.𝒰, size s i ≤ (ℓ : ℝ≥0) ^ expo t i :=
  (eventually_mul_lt_exponent h).mono fun _ h => (NNReal.rpow_le_rpow_of_exponent_le one_lt_ell.le h.le).trans_eq (NNReal.rpow_natCast ..)

theorem inv_pow_exponent_le_size (h : -s < t) : ∀ᶠ i : σ in σ.𝒰, (ℓ : ℝ≥0)⁻¹ ^ expo s i ≤ size t i :=
  (size_le_pow_exponent (neg_lt.1 h)).mono fun i h => by rw [inv_pow]; exact inv_le_of_inv_le₀ (size_pos ..) (size_neg t i ▸ h)

theorem size_le_inv_pow_exponent (p : s < 0) (h : s < -t) : ∀ᶠ i : σ in σ.𝒰, size s i ≤ (ℓ : ℝ≥0)⁻¹ ^ expo t i :=
  (pow_exponent_le_size (neg_pos.2 p) (lt_neg.1 h)).mono fun i h => by rw [inv_pow]; exact le_inv_of_le_inv₀ (pow_pos ell_pos _) (size_neg s i ▸ h)

theorem IsCount.pow_le_size (h : IsCount n) (c : ℝ≥0) : ∃ t, ∀ᶠ i : σ in σ.𝒰, c ^ n i ≤ size t i := by
  obtain ⟨⟨d, h⟩, k, l⟩ := And.intro h (pow_unbounded_of_one_lt c one_lt_ell)
  exact ⟨(k * d : ℕ), h.mono fun i h => by grw [size_natCast, l.le, ← pow_mul, mul_assoc, h]; exact one_lt_ell.le⟩

theorem IsCount.size_le_pow (h : IsCount n) (p : 0 < c) : ∃ t, ∀ᶠ i : σ in σ.𝒰, size t i ≤ c ^ n i :=
  let ⟨t, h⟩ := h.pow_le_size c⁻¹; ⟨-t, h.mono fun i h => size_neg t i ▸ inv_le_of_inv_le₀ (pow_pos p _) (inv_pow c _ ▸ h)⟩

theorem exists_pow_exponent_le_size_mul (c : ℝ≥0) : ∃ C > 0, ∀ t > 0, ∀ᶠ i : σ in σ.𝒰, c ^ expo t i ≤ size (C * t) i := by
  obtain ⟨k, l⟩ := pow_unbounded_of_one_lt c one_lt_ell
  refine ⟨k + 1, by positivity, fun t p => ?_⟩
  filter_upwards [eventually_exponent_nat_mul k t, pow_exponent_le_size (s := k * t) (t := (k + 1) * t) (by positivity) (by linarith)] with i a b
  grw [l.le, ← pow_mul, ← a, b]

theorem eventually_pow_exponent_le_size (h : c < 1) (s) : ∀ᶠ t in atTop, ∀ᶠ i : σ in σ.𝒰, c ^ expo t i ≤ size s i := by
  obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one (inv_pos.2 ell_pos) h
  filter_upwards [eventually_ge_atTop (k * (1 - s))] with t p
  filter_upwards [eventually_exponent_nat_mul k (1 - s), scaledExponent_mono p, inv_pow_exponent_le_size (s := 1 - s) (t := s) (by linarith)] with i a b d
  grw [pow_le_pow_right_of_le_one' h.le b, a, pow_mul, l.le, d]

end SteinbergRankThree.Lam
