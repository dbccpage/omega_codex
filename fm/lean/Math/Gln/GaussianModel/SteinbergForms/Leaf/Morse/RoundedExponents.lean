import Gln.GaussianModel.SteinbergForms.Leaf.Morse.OrdinaryCohomologyLength
namespace SteinbergForms.Leaf.Morse
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Real
open scoped NNReal
variable [SteinbergRankThree.Datum] {n : ℕ} {Y S : Set (Pt n)} {W : Finset (Block Y)} {s : Stage} {u : Pt n → ℝ≥0} {I J : Type} [Fintype I] [Fintype J]

theorem exists_rat (x : Cl) : ∃ q : ℚ, log ‖x‖ = q * log ℓ := by
  rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow]
  generalize (minpoly ℚ_[ℓ] x).coeff 0 = c, (minpoly ℚ_[ℓ] x).natDegree = d
  obtain rfl | o := eq_or_ne c 0; · exact ⟨0, by by_cases h : d = 0 <;> simp [h]⟩
  exact ⟨-c.valuation / d, by rw [log_rpow (norm_pos_iff.2 o), Padic.norm_eq_zpow_neg_valuation o, log_zpow]; push_cast; ring⟩

theorem exists_relation {v : I → Pt n → ℝ≥0} (rat : ∀ z ∈ S, ∀ i, ∃ x : Cl, ‖x‖₊ = v i z) {β : I → ℝ} {c} (h : ∀ z ∈ S, ∑ i, β i * log (v i z) = c) :
    ∃ C, ∀ N : ℝ, ∃ κ ∈ relations S v, ∀ i, |N * β i - κ i| ≤ C := by
  classical
  choose! q hq using fun z m i => show ∃ q : ℚ, log (v i z) = q * log ℓ from let ⟨x, e⟩ := rat z m i; e ▸ exists_rat x
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  have o : log ℓ ≠ 0 := (log_pos (mod_cast SteinbergRankThree.Half.one_lt_ell)).ne'
  have key (l) : ∃ t : ℝ, ∃ κ ∈ relations S v, ∀ i, B.repr (β i) l • B l = t * κ i := by
    obtain ⟨d, k⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun i => B.repr (β i) l
    choose κ k using k
    have k (i) : (κ i : ℝ) = d.1 * B.repr (β i) l := by simpa using congr(($(k i) : ℝ))
    refine ⟨B l / d.1, κ, ⟨d.1 * B.coord l (c / log ℓ) * log ℓ, fun z m => ?_⟩, fun i => ?_⟩
    · rw [show c / log ℓ = ∑ i, q z i • β i by simp only [← h z m, Finset.sum_div, hq z m, Rat.smul_def]; congr! 1; field_simp]
      simp only [map_sum, map_smul, Rat.cast_sum, Finset.mul_sum, Finset.sum_mul, k, hq z m]; congr! 1; simp; ring
    have : (d.1 : ℝ) ≠ 0 := by simp
    rw [k, Rat.smul_def]; field_simp
  choose t κ m e using key
  let T := Finset.univ.biUnion fun i => (B.repr (β i)).support
  obtain ⟨C, le⟩ := Finite.exists_le fun i => ∑ l ∈ T, |(κ l i : ℝ)|
  refine ⟨C, fun N => ⟨∑ l ∈ T, ⌊N * t l⌋ • κ l, sum_mem fun l _ => zsmul_mem (m l) _, fun i => le_trans ?_ (le i)⟩⟩
  rw [← B.linearCombination_repr (β i), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (s := T) _
    (Finset.subset_biUnion_of_mem (fun i => (B.repr (β i)).support) (Finset.mem_univ i)) _ (by simp), Finset.sum_apply, Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [e, Pi.smul_apply, smul_eq_mul, Int.cast_mul, ← mul_assoc, ← sub_mul, abs_mul, Int.self_sub_floor, Int.abs_fract]
  exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le

theorem Liftable.mono {d e : W → ℤ} {r t} (h : Liftable s d e r) (l : r ≤ t) : Liftable s d e t := fun Λ M w a b c => (h Λ M w a b c).imp_right (·.trans l)

variable [NeZero n] {ρ : Fin 4 → Pt n → ℝ≥0} {f : Fin 4 → Finset (Pt n → ℂ_[ℓ])}

theorem Bump.exists_real (B : Bump u ρ f) {τ : J → Pt n → ℝ≥0} (hτ : ∀ j, Vertical (τ j)) (bdd : Bounded S) (sub : {z | 1 < u z} ⊆ S) (R : ℝ) :
    ∃ Y, Affinoid Y ∧ S ⊆ Y ∧ ∃ W : Finset (Block Y), ∀ᶠ s in atTop, ∃ C : ℝ, ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ (a : Fin 4 → ℝ) (e b : J → ℝ) (w : Pt n → ℝ≥0),
      (∀ k, a k ∈ Set.Icc 0 R) → (∀ j, |e j| ≤ δ) → ∀ c > 0,
      (∀ z, 1 < u z → w z = c * ρ 0 z ^ a 0 * ρ 1 z ^ a 1 * ρ 2 z ^ a 2 * (ρ 0 z / ρ 3 z) ^ a 3 * ∏ j, τ j z ^ e j) → (w = fun z => ∏ j, τ j z ^ b j) →
      ∀ q > 1, ∀ᶠ N : ℕ in atTop, ∃ d d' : W → ℤ, Liftable s d d' (C * δ ^ 2 * N ^ (2 * n)) ∧
        ∀ z ∈ Y, (w z / q) ^ N < wt d z ∧ wt d z ≤ (q * w z) ^ N ∧ wt d' z ≤ (q * (w z / u z ^ δ)) ^ N := by
  obtain ⟨Y, aff, l, W, U, D, hU, hD, h⟩ := B.exists_model hτ bdd sub
  obtain ⟨r, hr⟩ := exists_nat_ge (max R 3)
  rw [max_le_iff] at hr
  refine ⟨Y, aff, l, W, h.mono fun s ⟨C, h⟩ => ⟨C * 9 * r ^ (2 * n - 2), fun δ ⟨pos, one⟩ a e b w ha he c hc loc glob q hq => ?_⟩⟩
  have vpos (z m i) : 0 < family ρ τ i z := (wt_pos m).trans_eq (hD z m i)
  have prod {z} (m : z ∈ Y) (x : Fin 4 ⊕ J → ℝ) : ((∏ i, family ρ τ i z ^ x i : ℝ≥0) : ℝ) = exp (∑ i, x i * log (family ρ τ i z)) := by
    simp only [NNReal.coe_prod, NNReal.coe_rpow, rpow_def_of_pos (NNReal.coe_pos.2 (vpos z m _)), exp_sum, mul_comm]
  have hw {z} (m : z ∈ Y) : w z = exp (∑ i, Sum.elim (0 : Fin 4 → ℝ) b i * log (family ρ τ i z)) := by rw [← prod m, glob]; simp [family]
  obtain ⟨E, rel⟩ := exists_relation (S := {z | 1 < u z}) (v := family ρ τ) (β := fun i => Sum.elim (0 : Fin 4 → ℝ) b i - Sum.elim a e i) (c := log c)
    (fun z m i => ⟨triv (D i) ⟨z, l (sub m)⟩, (nnnorm_triv _).trans (hD z (l (sub m)) i)⟩) fun z m => by
      have : w z = c * ∏ i, family ρ τ i z ^ Sum.elim a e i := by simp [loc z m, family, Fin.prod_univ_four, mul_assoc]
      replace := congr(log $this)
      rw [NNReal.coe_mul, prod (l (sub m)), hw (l (sub m)), log_mul (by positivity) (exp_ne_zero _), log_exp, log_exp] at this
      simp only [sub_mul, Finset.sum_sub_distrib, this]; ring
  have bound (i) : ∃ C, ∀ z ∈ Y, |log (family ρ τ i z)| ≤ C := by
    obtain ⟨⟨c, p, x⟩, C, -, y⟩ := And.intro (le_wt (D i)) (wt_le (D i))
    exact ⟨_, fun z m => hD z m i ▸ abs_le_max_abs_abs (log_le_log (x := c) p (x z m)) (log_le_log (y := C) (wt_pos m) (y z m))⟩
  choose F hF using bound
  have big {x : ℝ} (p : 0 < x) (C : ℝ) := (tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_gt_atTop C
  filter_upwards [big pos 1, big pos (E + 2), big (log_pos (x := q) hq) (∑ i, F i)] with N N₁ N₂ N₃
  obtain ⟨m, m₁, m₂⟩ : ∃ m : ℕ, 2 * (N * δ) ≤ m ∧ m ≤ 3 * (N * δ) := ⟨_, Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (a := 2 * (N * δ)) (by linarith)]⟩
  obtain ⟨κ, hκ, near⟩ := rel N
  refine ⟨_, _, (h (r * N) m (Sum.elim (⌊N * a ·⌋₊) 0) (⌊N * Sum.elim (0 : Fin 4 → ℝ) b ·⌋) (by rify; linarith) (by rify; grw [m₂, one, mul_one, hr.2]) ?_ (fun _ => rfl) κ hκ ?_).mono ?_,
    fun z i => ?_⟩
  · rintro (k | j)
    exacts [Nat.floor_le_of_le (by grw [(ha k).2, hr.1]; simp [mul_comm]), Nat.zero_le _]
  · intro i
    have := abs_le.1 (near i)
    rify; rw [abs_le]
    obtain k | j := i <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Int.floor_zero, Int.cast_zero, Nat.cast_zero] at this ⊢
    · constructor <;> linarith [Nat.floor_le (mul_nonneg N.cast_nonneg (ha k).1), Nat.lt_floor_add_one (N * a k)]
    · constructor <;> linarith [Int.floor_le (N * b j), Int.lt_floor_add_one (N * b j), (abs_le.1 (he j)).imp (mul_le_mul_of_nonneg_left · N.cast_nonneg)
        (mul_le_mul_of_nonneg_left · N.cast_nonneg)]
  · push_cast; grw [m₂]; rw [← pow_sub_mul_pow (N : ℝ) (show 2 ≤ 2 * n by linarith [B.two]), mul_pow (r : ℝ)]; exact le_of_eq (by ring)
  generalize hd : ∑ i, ⌊N * Sum.elim (0 : Fin 4 → ℝ) b i⌋ • D i = d
  have close : |N * log (w z) - log (wt d z)| < N * log q := by
    rw [← hd, log_wt i, hw i, log_exp, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)).trans_lt N₃
    grw [hD z i, ← mul_assoc, ← sub_mul, abs_mul, Int.self_sub_floor, Int.abs_fract, (Int.fract_lt_one _).le, one_mul, hF j z i]
  have wpos : (0 : ℝ) < w z := hw i ▸ exp_pos _
  have qpos : (0 : ℝ) < q := one_pos.trans (show (1 : ℝ) < q from hq)
  have dpos : (0 : ℝ) < wt d z := wt_pos i
  rw [abs_lt] at close
  have le : wt d z ≤ (q * w z) ^ N := by
    rify; rw [← log_le_log_iff dpos (by positivity), log_pow, log_mul qpos.ne' wpos.ne']; linarith
  refine ⟨by rify; rw [← log_lt_log_iff (by positivity) dpos, log_pow, log_div wpos.ne' qpos.ne']; linarith, le, ?_⟩
  have pow (m : ℕ) : wt (m • U) z = u z ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, wt_add i, ih, hU z i, pow_succ]
  rw [← mul_div_assoc, div_pow, le_div_iff₀ (pow_pos (NNReal.rpow_pos (one_pos.trans_le (B.one z))) _)]
  grw [← le, show wt d z = wt (d - m • U) z * u z ^ m by rw [← pow, ← wt_add i, sub_add_cancel], ← NNReal.rpow_mul_natCast, ← NNReal.rpow_natCast]
  exact mul_le_mul' le_rfl (NNReal.rpow_le_rpow_of_exponent_le (B.one z) (by linarith))

end SteinbergForms.Leaf.Morse
