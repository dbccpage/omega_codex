import Gln.Reciprocity.FontaineMazur.Traces.Poles.Defs
import Gln.Reciprocity.FontaineMazur.Traces.Poles.ShiftModuloPrime
import Gln.Reciprocity.FontaineMazur.Traces.Hashing
import Gln.Reciprocity.FontaineMazur.Traces.Readings.BarycentreTrace

noncomputable section

open Finset Real Filter PadicInt CatZeroCone EuclideanCone
open scoped RealInnerProductSpace BigOperators Pointwise

namespace FontaineMazurTheory.Traces

namespace Poles

theorem eventually_exists_near {ℓ : ℕ} (hℓ : ℓ.Prime) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ C : ℕ in atTop,
    ∀ (P : Points) {V A G : Type} [Fintype V] [Nonempty V] [Fintype A] [Nonempty A] [AddCommGroup G]
      [DecidableEq G] {i j : ℕ} (Z : V → G) (z : A → G) {t : ℝ}, Nat.card V = ℓ ^ i → Nat.card A = ℓ ^ j →
      C ≤ t → collision z ≤ exp (t / C - t) → (IsUniform fun x : V × A => Z x.1 + z x.2) →
      (logRange fun x : V × A => Z x.1 + z x.2) ≤ t → ∃ U : V × A → ℕ, IsIndependent Prod.fst U ∧
        dist (P.info fun x : V × A => Z x.1 + z x.2) (P.info U) ≤ ε * √t := by
  obtain ⟨Λ, one_le, large⟩ := exists_ge_ge 1 (6 / ε ^ 2)
  have pos : 0 < Λ := by linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop Λ,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2 * Λ + 4 + log ℓ) * Λ)]
    with C hC hC' P V A G _ _ _ _ _ _ i j Z z t hV hA ht rare uniform le
  have nonneg : 0 ≤ t := by linarith
  have dvd := uniform.card_range_dvd
  rw [Nat.card_prod, hV, hA, ← pow_add, Nat.dvd_prime_pow hℓ] at dvd
  obtain ⟨k, -, values⟩ := dvd
  refine (P.exists_isIndependent_fst (c := t - t / C) hℓ.one_lt uniform values hA one_le
    (expect_le univ_nonempty fun v _ => ?_)).imp fun U h => ⟨h.1, le_of_sq_le_sq (h.2.trans ?_) (by positivity)⟩
  · rw [neg_sub]
    refine le_of_eq_of_le (expect_congr rfl fun a _ => expect_congr rfl fun a' _ => ?_) rare
    simp [eq_comm]
  · have rest := (le_div_iff₀ pos).2 (hC'.trans ht)
    grw [Hash.error, le, mul_pow, sq_sqrt nonneg, ← (div_le_comm₀ (by positivity) pos).1 large, ← hC]
    simp only [div_eq_mul_inv] at rest ⊢
    linarith

theorem eventually_depth_le {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε) (C₀ : ℕ) : ∀ᶠ C : ℕ in atTop,
    ∀ {Λ : ℝ}, C ≤ Λ → (γ + log Λ) ^ C₀ * (1 + log Λ) ≤ ε * log Λ ^ C := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max 2 (max γ ε⁻¹)),
    eventually_gt_atTop (2 * C₀ + 2)] with C large hC Λ hΛ
  replace large := large.trans (log_le_log (mod_cast Nat.zero_lt_of_lt hC) hΛ)
  simp only [max_le_iff] at large
  obtain ⟨two, hγ', hε'⟩ := large
  generalize log Λ = l at *
  calc _ ≤ (l ^ 2) ^ C₀ * l ^ 2 := by gcongr <;> nlinarith
    _ = ε * (l ^ (2 * C₀ + 2) * ε⁻¹) := by field
    _ ≤ ε * l ^ (2 * C₀ + 2 + 1) := by grw [hε', ← pow_succ]
    _ ≤ _ := by gcongr <;> first | omega | linarith

theorem isReading_info_reading {R : Rep} {n : ℕ} {γ : ℝ} (M : R.Level (R.level n) γ) (S : Digits R.ℓ n) :
    IsTranslatedTopReading M S (M.info (R.reading S R.base 1)) := fun g =>
  ⟨fun i => R.base i * (R.copy g)⁻¹, R.isUniform_sampleReading S ((mul_left_injective _).comp R.base_injective) g, by
    rw [R.relabel_right_info_reading, mul_one]
    rfl⟩

end Poles

open Poles

theorem Rep.eventually_inner_le (R : Rep) {γ ε : ℝ} (hγ : 2 ≤ γ) (hε : 0 < ε) : ∀ᶠ C : ℕ in atTop,
    ∀ (D : R.HiddenShifts C) (M : R.Level (R.level D.n) γ) {x : M.Point (R.Sample D.n)} {b : ℝ},
      IsTranslatedTopReading M D.S x → 0 < b →
      ⟪M.eta (fun p v => R.right D.n (M.φ p v)) x 1 b (D.Λ₀ ^ C), M.info fun v => D.S.top (R.read D.n 1 1 v)⟫ ≤
        (4 * Nat.card R.Index ^ 2 + 16 * Nat.card R.Index + 10) * ε * D.S.logCardTops := by
  filter_upwards [eventually_exists_near R.prime.out hε,
    eventually_depth_le (zero_le_two.trans hγ) (pow_pos hε 2) R.C₀, eventually_ge_atTop R.C₀,
    eventually_ge_atTop R.copyLevel, tendsto_natCast_atTop_atTop.eventually_ge_atTop γ,
    tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const hε] with C near depth hC₀ deep hC small D M x b hx hb
  have hN : (1 : ℝ) ≤ #D.primes := mod_cast D.nonempty.card_pos
  have hCΛ : C ≤ D.Λ₀ := by nlinarith [D.card_le]
  have hNΛ : #D.primes ≤ D.Λ₀ := by nlinarith [D.card_le]
  have hΛ : 1 < D.Λ₀ := by linarith
  have hlog := log_pos hΛ
  have hν : 0 < D.Λ₀ ^ C := by positivity
  have ht := D.S.logCardTops_nonneg
  have root := mul_self_sqrt ht
  have norm := hx.norm_le
  choose s light unseen using D.unseen
  choose τ hτ mean using fun p : D.primes => hx.exists_unseen (deep.trans (D.le_k.trans D.S.le))
    (hC.trans hCΛ) hb (pow_le_pow_right₀ hΛ.le hC₀) hε p 1 (D.good p p.2) D.zero_mem (unseen p)
  let Z (v) := D.S.top (R.read D.n 1 1 v)
  let z (p : D.primes) (a) := D.S.top (toZModPow D.n (R.trace p 1) * D.u p a)
  have hZ : IsUniform Z := R.isUniform_top_read D.S 1 1
  have absorbs : Absorbs Z z := fun p a => ⟨_, hτ p (Classical.arbitrary _) a⟩
  obtain ⟨i, -, card⟩ := R.card_sample D.n
  obtain ⟨U, independent, close⟩ := near M.toPoints (j := D.e * #D.primes) Z _ card (by simp [pow_mul])
    D.le_logCardTops D.collision_le (absorbs.isIndependent hZ univ isUniform_id).left
    ((logRange_le_log_ncard (Set.toFinite (D.S.primePowerIdeal₂ : Set (ZMod (R.ℓ ^ D.n)))) fun _ =>
      add_mem (D.S.top_mem _) (sum_mem fun _ _ => D.S.top_mem _)).trans D.S.log_card_highDigitSet.le)
  have blind := hx.inner_nonpos hb hν independent
  have centre := M.isBarycentre_eta (fun p v => R.right D.n (M.φ p v)) x 1 hb hν
  have four := Window.weight_le_four le_rfl hν
  have nonneg := Window.weight_nonneg (window 1 (D.Λ₀ ^ C))
  generalize M.eta _ x 1 b _ = h at centre blind mean ⊢
  generalize Nat.card R.Index = k at norm mean ⊢
  have short : ‖h‖ ≤ 4 * (k * √D.S.logCardTops) :=
    (centre.norm_le fun _ _ _ => (M.norm_relabel ..).trans_le norm).trans (by gcongr)
  have height : M.HeightLE h (b * D.Λ₀ ^ C * (4 * k ^ 2 * D.S.logCardTops)) :=
    M.height_mono (centre.heightLE fun _ _ _ => (M.norm_relabel ..).trans_le norm) (by
      grw [four]
      exact le_of_eq (by linear_combination b * D.Λ₀ ^ C * 4 * k ^ 2 * root))
  have last : ⟪M.sum h 0, M.info (shifted Z z univ)⟫ ≤ 4 * k * ε * D.S.logCardTops := by
    have := (inner_sub_inner_le (M.sum h 0) (M.info (shifted Z z univ)) (M.info U)).trans
      (mul_le_mul ((M.norm_sum_zero h).trans_le short) close dist_nonneg (by positivity))
    linear_combination this + blind + 4 * k * ε * root
  have each (p : D.primes) : 8 * (k + 1) * D.S.carry D.K +
      (weight (s p) + D.Λ₀⁻¹) * (√(log (Nat.card (ZMod (R.ℓ ^ D.e)))) * ‖x‖) +
      ε * log (Nat.card (ZMod (R.ℓ ^ D.e))) / 2 ≤ (12 * k + 10) * ε * D.S.logCardTops / #D.primes := by
    rw [Nat.card_zmod, Nat.cast_pow, log_pow, le_div_iff₀ (by linarith)]
    have seeds := D.seeds_le
    have h₁ : #D.primes * D.S.carry D.K ≤ ε * D.S.logCardTops := by grw [D.carry_le, ← small, one_div_mul_eq_div]
    have h₂ : #D.primes * D.Λ₀⁻¹ ≤ 1 / C := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith [D.card_le]
    have h₃ : √(D.e * log R.ℓ) ≤ 2 * √D.S.logCardTops := sqrt_le_iff.2 ⟨by positivity, by
      linarith [le_mul_of_one_le_left (show 0 ≤ D.e * log R.ℓ by positivity) hN]⟩
    have h₄ := mul_le_mul (add_le_add ((light p).trans small) (h₂.trans small))
      (mul_le_mul h₃ norm (EuclideanCone.norm_nonneg _) (by positivity))
      (mul_nonneg (sqrt_nonneg _) (EuclideanCone.norm_nonneg _)) (by positivity)
    linear_combination 8 * (k + 1) * h₁ + h₄ + ε / 2 * seeds + 4 * k * ε * root + ε / 2 * ht
  have main := inner_le_inner_shifted M.toModel (z := z) hZ height (by positivity) (pow_pos hlog C)
    (fun p hp => ⟨(D.good p hp).1, D.large p hp⟩) τ hτ fun p => (neg_le_neg (each p)).trans (mean p)
  have cost : b * D.Λ₀ ^ C * (4 * k ^ 2 * D.S.logCardTops) /
      (ε * (b * D.Λ₀ ^ C / (γ + log D.Λ₀) ^ R.C₀) * log D.Λ₀ ^ C) * (1 + log #D.primes) ≤
      4 * k ^ 2 * ε * D.S.logCardTops :=
    calc _ = 4 * k ^ 2 * D.S.logCardTops / (ε * log D.Λ₀ ^ C) * ((γ + log D.Λ₀) ^ R.C₀ * (1 + log #D.primes)) := by
          field_simp
      _ ≤ 4 * k ^ 2 * D.S.logCardTops / (ε * log D.Λ₀ ^ C) * (ε ^ 2 * log D.Λ₀ ^ C) := by grw [hNΛ, depth hCΛ]
      _ = _ := by field_simp
  rw [mul_div_cancel₀ _ (by positivity)] at main
  linear_combination main + cost + last

theorem Rep.eventually_isEmpty_hiddenShifts (R : Rep) (bounded : R.BoundedConductor) :
    ∀ᶠ C in atTop, IsEmpty (R.HiddenShifts C) := by
  obtain ⟨γ, models⟩ := bounded
  obtain ⟨c, one_le, sees⟩ := R.exists_scale γ
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt one_pos
    (c * (4 * Nat.card R.Index ^ 2 + 16 * Nat.card R.Index + 10) : ℝ)
  filter_upwards [R.eventually_inner_le (models 0).some.two_le hε, eventually_ge_atTop c] with C blind hC
  refine ⟨fun D => ?_⟩
  obtain ⟨M⟩ := models D.n
  have hc : (1 : ℝ) ≤ c := mod_cast one_le
  have hC' : (c : ℝ) ≤ C := mod_cast hC
  have hΛ : c ≤ D.Λ₀ :=
    hC'.trans ((le_mul_of_one_le_right C.cast_nonneg (mod_cast D.nonempty.card_pos)).trans D.card_le)
  have hν : c ≤ D.Λ₀ ^ C := hΛ.trans (le_self_pow₀ (hc.trans hΛ) (by omega))
  have pos : 0 < D.S.logCardTops := by linarith [D.le_logCardTops]
  have share : D.S.logCardTops / C ≤ D.S.logCardTops / c := by gcongr
  obtain ⟨b, hb, seen⟩ := sees M D.S (hC.trans D.le_k) (hC'.trans D.le_logCardTops) D.level_le hν D.pow_le
    (D.carry_one.trans share) fun p hp le =>
      (D.carry_trace p hp (le.trans (pow_le_pow_right₀ (by linarith [D.pow_le]) hC))).trans share
  have := seen 1
  grw [EuclideanCone.inner_comm, blind D M (isReading_info_reading M D.S) hb] at this
  linarith [mul_lt_mul_of_pos_right small pos]

end FontaineMazurTheory.Traces
