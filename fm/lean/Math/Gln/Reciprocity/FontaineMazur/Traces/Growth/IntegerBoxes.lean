import Gln.Reciprocity.FontaineMazur.Traces.Growth.DigitSets
import Gln.Reciprocity.FontaineMazur.Traces.Readings.Boxes
import Gln.Reciprocity.FontaineMazur.Traces.Boxes.ShearOrder

noncomputable section

open Real Filter NumberField PadicInt CatZeroCone EuclideanCone
open scoped Pointwise RealInnerProductSpace BigOperators Finset

namespace FontaineMazurTheory.Traces.Growth

variable {R : Rep} {E : Type} [Field E] [NumberField E] (ι : 𝓞 E →+* ℤ_[R.ℓ]) (ex : Set ℕ)

def Bounded (n β : ℝ) : Prop :=
  ∀ p, R.Good p → p ∉ ex → log p ≤ n → ∃ a, ι a = R.trace p 1 ∧ HouseLE a β

open Classical in
def lostWeight (x : ℝ) : ℝ := weight {p ∈ window 2 (exp x) | p ∈ ex}

structure IsModerate : Prop where
  rare : ∃ c > 0, ∀ᶠ x in atTop, lostWeight ex x ≤ exp (-(c * x))
  bounded : ∀ A > 0, ∀ᶠ Λ in atTop, Bounded ι ex (A * log Λ) Λ

structure System (K L s : ℝ) where
  n : ℕ
  γ : ℝ
  θ : ℝ
  M : R.Level (R.level n) γ
  B : ℝ → ℝ → M.Point (R.Sample n)
  nonneg : 0 ≤ θ
  pos : 0 < ‖M.whole (R.Sample n)‖
  small : θ * ‖M.whole (R.Sample n)‖ ^ 2 ≤ s
  isBox : ∀ {x D}, 0 ≤ x → D ∈ Set.Icc 0 L → M.IsBox θ (B x D)
  mass : ∀ {x D D'}, 0 ≤ x → D ∈ Set.Icc 0 L → D' ∈ Set.Icc 0 L →
    ⟪B x D, M.whole _⟫ - ⟪B x D', M.whole _⟫ ≤ R.dim * degree E * (D - D') + s
  below_smul : ∀ {x D D' a}, 0 ≤ x → D ∈ Set.Icc 0 L → D' ∈ Set.Icc 0 L → HouseLE a (D' - D + K) →
    M.Below θ (toZModPow n (ι a) • ·) (B x D) (B x D')
  below : ∀ {x x' D D'}, 0 ≤ x → x ≤ x' → 0 ≤ D → D ≤ D' → D' ≤ L →
    Bounded ι ex (x' - x) (D' - D + K) → M.Below θ id (B x D) (B x' D')
  nearFraction : ∀ {q D D' u} (j : ℕ), R.Good q → D ∈ Set.Icc 0 L → D' ∈ Set.Icc 0 L →
    u ∈ Set.Icc 0 (L / 4) → M.rel (B 0 D) (B (j * log q) D') ≤ u →
    NearFraction ι (R.trace q j) L (u + s) (D' - D + 2 * u + s)
  congruent : ∀ {x d q} (D) (j : ℕ), 0 ≤ x → R.Good q → d ≤ x →
    𝔼 v, (M.atDepth v (exp d)).dis (B (x + j * log q) D) (M.relabel (R.left n (M.φ q v ^ j)) (B x D)) ≤
      θ * ‖M.whole (R.Sample n)‖
  general : ∀ {x x'} (D D'), 0 ≤ x → x ≤ x' → ∃ exceptions : Finset ℕ, #exceptions ≤ exp (x' - x + s) ∧
    ∀ {q d} (j : ℕ), R.Good q → q ∉ exceptions → x ≤ d → M.rel (B x D) (B x' D') ≤
      𝔼 v : M.Place q, (M.atDepth v (exp d)).rel (B (x + j * log q) D) (B (x' + j * log q) D') + s

variable {ι ex} {C L D D' Y K s : ℝ}

theorem Bounded.mono {n n' β β' : ℝ} (h : Bounded ι ex n β) (hn : n' ≤ n) (hβ : β ≤ β') :
    Bounded ι ex n' β' := fun p good out le =>
  (h p good out (le.trans hn)).imp fun _ ha => ⟨ha.1, ha.2.mono hβ⟩

theorem System.s_nonneg (S : System ι ex K L s) : 0 ≤ s :=
  (mul_nonneg S.nonneg (sq_nonneg _)).trans S.small

theorem DigitSets.fits (T : DigitSets ι C L) {x : ℝ} (hD : D ∈ Set.Icc 0 L) (hD' : D' ∈ Set.Icc 0 L)
    (le : D ≤ D') (hY : 0 ≤ Y) (hC : 0 ≤ C) (first : R.first ≤ exp x)
    (bounded : Bounded ι ex (x + 2) (D' - D + Y)) (rare : lostWeight ex x * (T.n * log R.ℓ) ≤ 1) :
    R.Fits (12 * (degree E * Y + C) + 1) (T.S D) (T.S D') (exp x) := by
  have := degree_pos E
  refine ⟨T.k_anti hD hD' le, le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right
    (Rep.weight_window_two_le (exp_pos x)) (by positivity)) rare)⟩
  simp only [lostWeight, weight, Finset.sum_mul, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨prime, ge, lt⟩ := mem_window.1 hp
  split_ifs with mem
  · grw [Digits.carry_le_logCardTops, Digits.logCardTops_le]
    exact le_add_of_nonneg_left (by positivity)
  · obtain ⟨a, eq, ha⟩ := bounded p ⟨prime, mod_cast first.trans ge⟩ mem
      ((log_le_iff_le_exp (mod_cast prime.pos)).2 (by rw [exp_add]; linarith))
    grw [← eq, T.carry_le D hD D' hD' hY ha]
    simp

theorem DigitSets.nonempty_system (T : DigitSets ι C L) {γ θ e x₁ : ℝ} {M : R.Level (R.level T.n) γ} {B}
    (h : R.AreBoxes M θ e (exp x₁) B) (hθ : 0 ≤ θ) (hY : 0 ≤ Y) (hC : 0 ≤ C) (hK : K ≤ Y) (two : 2 ≤ x₁)
    (first : R.first ≤ exp x₁) (large : (R.copyLevel + 1) * step E R.ℓ ≤ L)
    (bounded : Bounded ι ex (3 * x₁) Y) (rare : ∀ x ≥ x₁, lostWeight ex x * (T.n * log R.ℓ) ≤ 1)
    (he : 12 * (degree E * Y + C) + 1 ≤ e) (x₁_le : 2 * x₁ ≤ s) (s_le : s ≤ L)
    (small : 5 * (θ * ‖M.whole (R.Sample T.n)‖ ^ 2) + C + R.dim * degree E * step E R.ℓ ≤ s) :
    Nonempty (System ι ex K L s) := by
  have k_pos := degree_pos E
  have a_pos := step_pos E R.ℓ
  have : 0 ≤ θ * ‖M.whole (R.Sample T.n)‖ ^ 2 := by positivity
  have : 0 ≤ R.dim * degree E * step E R.ℓ := by positivity
  have high {x : ℝ} (hx : 0 ≤ x) : exp x₁ ≤ exp (x₁ + x) := exp_le_exp.2 (by linarith)
  have power {q : ℕ} (good : R.Good q) (j : ℕ) (x : ℝ) :
      exp (x₁ + (x + j * log q)) = q ^ j * exp (x₁ + x) := by
    rw [← add_assoc, exp_add, exp_nat_mul, exp_log (mod_cast good.1.pos), mul_comm]
  have depth (x : ℝ) : exp (x₁ + x) / exp x₁ = exp x := by rw [← exp_sub, add_sub_cancel_left]
  have carry {D D' a} (hD : D ∈ Set.Icc 0 L) (hD' : D' ∈ Set.Icc 0 L) (ha : HouseLE a (D' - D + Y)) :
      (T.S D).carry (toZModPow T.n (ι a) • (T.S D').diff) ≤ e :=
    (T.carry_le D hD D' hD' hY ha).trans (by linarith [mul_nonneg k_pos.le hY])
  have fits {x D D'} (hx : x₁ ≤ x) (hD : D ∈ Set.Icc 0 L) (hD' : D' ∈ Set.Icc 0 L) (le : D ≤ D')
      (bounded : Bounded ι ex (x + 2) (D' - D + Y)) : R.Fits e (T.S D) (T.S D') (exp x) :=
    (T.fits hD hD' le hY hC (first.trans (exp_le_exp.2 hx)) bounded (rare x hx)).mono he
  have admissible {D} (hD : D ∈ Set.Icc 0 L) : R.Admissible e (exp x₁) (T.S D) := by
    refine ⟨?_, ?_, by simpa using carry hD hD (houseLE_one (by linarith)), fun {Q} ge le => ?_⟩
    · exact (Nat.cast_le (α := ℝ)).1 (le_of_mul_le_mul_right (by linarith [T.lt_k D hD, hD.2]) a_pos)
    · exact (Nat.cast_le (α := ℝ)).1
        (le_of_mul_le_mul_right (by push_cast; linarith [T.k_le D hD, T.le_n, hD.1]) a_pos)
    obtain ⟨x, rfl⟩ : ∃ x, exp x = Q := ⟨_, exp_log ((exp_pos _).trans_le ge)⟩
    rw [sq, ← exp_add, exp_le_exp] at le
    exact fits (exp_le_exp.1 ge) hD hD le_rfl (bounded.mono (by linarith) (by linarith))
  refine ⟨{
    n := T.n, γ, θ := 5 * θ, M, B := fun x D => B (T.S D) (exp (x₁ + x))
    nonneg := by positivity, small := by linarith
    isBox := fun hx hD => (h.isBox (admissible hD) (high hx)).mono (by linarith)
    below_smul := fun hx hD hD' ha =>
      (h.below (high hx) (carry hD hD' (ha.mono (by linarith)))).mono (by linarith)
    pos := ?pos, mass := ?mass, below := ?below, nearFraction := ?near, congruent := ?congruent
    general := ?general }⟩
  case pos =>
    refine lt_of_pow_lt_pow_left₀ 2 (EuclideanCone.norm_nonneg _) ?_
    refine lt_of_lt_of_le ?_ (R.le_norm_whole_sq M.toPoints T.n)
    rw [log_eq_mul_step E R.ℓ, mul_left_comm, zero_pow two_ne_zero]
    exact mul_pos k_pos (by linarith [T.le_n])
  case mass =>
    intro x D D' hx hD hD'
    have h₁ := le_of_abs_le (h.mass (admissible hD) (high hx))
    have h₂ := neg_le_of_abs_le (h.mass (admissible hD') (high hx))
    rw [Digits.logCardTops, log_eq_mul_step E R.ℓ] at h₁ h₂
    linarith [mul_le_mul_of_nonneg_left (add_le_add (T.lt_k D hD).le (T.k_le D' hD'))
      (show 0 ≤ R.dim * degree E by positivity)]
  case below =>
    intro x x' D D' hx hx' ge le le' bounded
    have hD : D ∈ Set.Icc 0 L := ⟨ge, le.trans le'⟩
    have hD' : D' ∈ Set.Icc 0 L := ⟨ge.trans le, le'⟩
    obtain ⟨y, hy, y_le, le_y, below⟩ : ∃ y, 0 ≤ y ∧ y ≤ x' ∧ x' ≤ 2 * x₁ + y ∧
        M.Below θ id (B (T.S D) (exp (x₁ + x))) (B (T.S D') (exp (x₁ + y))) := by
      obtain short | long := le_total (x' - x - 2) x₁
      · refine ⟨x, hx, hx', by linarith, ?_⟩
        convert h.below (high hx) (carry hD hD' (houseLE_one (by linarith)))
        simp
      · refine ⟨x' - 2 - x₁, by linarith, by linarith, by linarith, ?_⟩
        convert h.below_of_fits (admissible hD) (admissible hD') (high hx) (exp_le_exp.2 long)
          (fits long hD hD' le (bounded.mono (by linarith) (by linarith))) using 2
        rw [← exp_add, ← exp_sub]
        ring_nf
    have := h.dist_le (one_le_exp (by linarith)) (admissible hD') 2 (X' := exp (x₁ + x')) (high hy)
      (exp_le_exp.2 (by linarith)) (by rw [sq, ← exp_add, ← exp_add, exp_le_exp]; linarith)
    exact (below.of_dist_le (θ' := 2 * θ) (by simpa [mul_assoc] using this)).mono (by linarith)
  case near =>
    intro q D D' u j good hD hD' hu le
    rw [← zero_add (j * log q), power good, add_zero] at le
    exact (T.nearFraction D hD D' hD' (u + θ * ‖M.whole (R.Sample T.n)‖ ^ 2)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ _
      ((h.spread_le j (admissible hD) (admissible hD') good).trans (by linarith))).mono (by linarith)
      (by linarith)
  case congruent =>
    intro x d q D j hx good le
    rw [power good]
    exact (h.congruent _ j (high hx) good (exp_pos d) (by rwa [depth, exp_le_exp])).trans
      (mul_le_mul_of_nonneg_right (by linarith) (EuclideanCone.norm_nonneg _))
  case general =>
    intro x x' D D' hx le
    obtain ⟨e, card, he⟩ := h.general (T.S D) (T.S D') (high hx) (one_le_exp (sub_nonneg.2 le))
    rw [← exp_add, show x' - x + (x₁ + x) = x₁ + x' by ring] at he
    refine ⟨e, card.trans (by rw [sq, ← exp_add, ← exp_add, exp_le_exp]; linarith), ?_⟩
    intro q d j good out ge
    rw [power good, power good]
    exact (he (δ := exp d) j good out (by rwa [depth, exp_le_exp])).trans (by linarith)

private theorem IsModerate.exists_system_pow (h : IsModerate ι ex) (K : ℝ) :
    ∃ N : ℕ, ∀ᶠ Λ : ℝ in atTop, Nonempty (System ι ex K (Λ ^ (N + 2)) (Λ ^ (N + 1))) := by
  obtain ⟨C, -, boxes⟩ := R.exists_areBoxes
  obtain ⟨C₁, level⟩ := R.exists_level
  obtain ⟨C₀, hC₀, digits⟩ := exists_digitSets ι
  obtain ⟨c, c_pos, rare⟩ := h.rare
  obtain ⟨A, A_pos, A_ge, A_ge'⟩ : ∃ A : ℝ, 0 < A ∧ ((2 * C + 5) * C : ℕ) ≤ A ∧ (2 * C + 3 : ℕ) ≤ c * A :=
    ((eventually_gt_atTop 0).and ((eventually_ge_atTop _).and
      ((tendsto_id.const_mul_atTop c_pos).eventually_ge_atTop _))).exists
  have k_pos := degree_pos E
  have a_pos := step_pos E R.ℓ
  have start : Tendsto (fun Λ => A * log Λ) atTop atTop := tendsto_log_atTop.const_mul_atTop A_pos
  have size : Tendsto (fun Λ : ℝ => Λ ^ (2 * C + 2)) atTop atTop := tendsto_pow_atTop (by omega)
  refine ⟨2 * C, ?_⟩
  filter_upwards [size.eventually digits, size.eventually_ge_atTop ((R.copyLevel + 1) * step E R.ℓ),
    start.eventually (eventually_forall_ge_atTop.2 rare), start.eventually_ge_atTop 2,
    (tendsto_exp_atTop.comp start).eventually_ge_atTop (R.first : ℝ), h.bounded (3 * A) (by positivity),
    (isLittleO_log_id_atTop.const_mul_left (2 * A)).eventuallyLE, eventually_ge_atTop 2,
    eventually_ge_atTop K, eventually_ge_atTop (11 * degree E),
    eventually_ge_atTop (22 * C₁ / step E R.ℓ),
    eventually_ge_atTop ((12 * (degree E + C₀) + 1) * step E R.ℓ),
    eventually_ge_atTop (55 * R.dim * degree E + (C₀ + R.dim * degree E * step E R.ℓ))]
    with Λ ⟨T⟩ large rare two first bounded log_le hΛ hK h₁ h₂ h₃ h₄
  have one : 1 ≤ Λ := by linarith
  have pow_le {m : ℕ} {x : ℝ} (le : m ≤ x) : Λ ^ m ≤ exp (x * log Λ) := by
    grw [← mul_le_mul_of_nonneg_right le (log_nonneg one), exp_nat_mul, exp_log (by linarith)]
  have log_level : T.n * log R.ℓ ≤ 11 * degree E * Λ ^ (2 * C + 2) := by
    rw [log_eq_mul_step E R.ℓ]
    linarith [mul_le_mul_of_nonneg_left T.n_le k_pos.le]
  have he : 12 * (degree E * Λ + C₀) + 1 ≤ T.n / (Λ ^ 2) ^ C := by
    have : 12 * (degree E * Λ + C₀) + 1 ≤ (12 * (degree E + C₀) + 1) * Λ := by nlinarith
    grw [this, le_div_iff₀ (by positivity), ← mul_le_mul_iff_left₀ a_pos, ← T.le_n, ← pow_mul, pow_add]
    linarith [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ Λ * Λ ^ (2 * C) by positivity),
      show 0 ≤ Λ ^ (2 * C) * Λ ^ 2 by positivity]
  have le_n : (Λ ^ 2) ^ C ≤ T.n :=
    (one_le_div (by positivity)).1 ((le_add_of_nonneg_left (by positivity)).trans he)
  obtain ⟨M⟩ := level T.n
  obtain ⟨B, hB⟩ := boxes (X₁ := exp (A * log Λ)) (M.mono inf_le_left) (by nlinarith) le_n (by
    grw [← pow_le A_ge, pow_mul]
    gcongr ?_ ^ _
    calc _ ≤ C₁ * (T.n + T.n) * Λ ^ 2 := by gcongr; exact (one_le_pow₀ (one_le_pow₀ one)).trans le_n
      _ ≤ 22 * C₁ / step E R.ℓ * Λ ^ (2 * C + 4) := by
        grw [(le_div_iff₀ a_pos).2 T.n_le]
        exact le_of_eq (by ring)
      _ ≤ _ := by grw [h₂, ← pow_succ'])
  refine T.nonempty_system hB (by positivity) (by linarith) hC₀ hK two first large
    (bounded.mono (by linarith) le_rfl) (fun x hx => ?_) he ?_ (pow_le_pow_right₀ one (by omega)) ?_
  · grw [rare x hx, log_level, h₁, ← pow_succ', pow_le A_ge', ← exp_add, exp_le_one_iff]
    linarith [mul_le_mul_of_nonneg_left hx c_pos.le]
  · rw [id, norm_of_nonneg (by linarith), norm_of_nonneg (by linarith), mul_assoc] at log_le
    exact log_le.trans (le_self_pow₀ one (by omega))
  · grw [R.norm_whole_sq_le, log_level, pow_succ Λ (2 * C)]
    have : (Λ ^ 2)⁻¹ * (R.dim * (11 * degree E * Λ ^ (2 * C + 2))) =
        11 * R.dim * degree E * Λ ^ (2 * C) := by
      rw [pow_add]
      field_simp
    linarith [mul_le_mul_of_nonneg_left h₄ (show 0 ≤ Λ ^ (2 * C) by positivity),
      le_mul_of_one_le_left (show 0 ≤ C₀ + R.dim * degree E * step E R.ℓ by positivity)
        (one_le_pow₀ (n := 2 * C) one)]

theorem IsModerate.exists_system (h : IsModerate ι ex) (K : ℝ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ L : ℝ in atTop, Nonempty (System ι ex K L (L ^ c)) := by
  obtain ⟨N, hN⟩ := h.exists_system_pow K
  refine ⟨((N + 2 : ℕ) : ℝ)⁻¹ * (N + 1 : ℕ), ⟨by positivity, ?_⟩, ?_⟩
  · exact (inv_mul_lt_one₀ (by positivity)).2 (by simp)
  filter_upwards [(tendsto_rpow_atTop (y := ((N + 2 : ℕ) : ℝ)⁻¹) (by positivity)).eventually hN,
    eventually_ge_atTop 0] with L S nonneg
  rwa [rpow_inv_natCast_pow nonneg (by omega), ← rpow_mul_natCast nonneg] at S

end FontaineMazurTheory.Traces.Growth
