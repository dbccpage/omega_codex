import Gln.Reciprocity.FontaineMazur.Local.Transport.BoxGroups

noncomputable section

open NumberField Real Filter FontaineMazurTheory.Boxes FontaineMazurTheory.Fine FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Local.Transport

variable {B : Base} {α : B.Adic} {Δ H D : Radii B} {s ε m m' R gap : ℝ} {𝒟 : Set (Radii B)}

def HasMargin (m : ℝ) (D : Radii B) : Prop := m < degree D ∧ degree D + m < B.unit

theorem HasMargin.mono (h : HasMargin m D) (le : m' ≤ m) : HasMargin m' D := ⟨le.trans_lt h.1, by linarith [h.2]⟩

theorem HasMargin.fits (h : HasMargin m D) (le : 0 ≤ m) : Fits D := ⟨le.trans_lt h.1, by linarith [h.2]⟩

theorem HasMargin.fits_add (h : HasMargin (R * ε) D) (pos : 0 < ε) (le : |degree Δ| ≤ R) : Fits (D + ε • Δ) := by
  obtain ⟨a, b⟩ := abs_le.1 le
  constructor <;> simp only [map_add, map_smul, smul_eq_mul] <;> nlinarith [h.1, h.2]

structure IsLadder (σ : Shrinking α Δ H) (s gap ε : ℝ) (𝒟 : Set (Radii B)) : Prop where
  pos : 0 < ε
  finite : 𝒟.Finite
  fits : ∀ D ∈ 𝒟, Fits D
  fits_add : ∀ D ∈ 𝒟, Fits (D + ε • Δ)
  room : ∀ D ∈ 𝒟, σ.room * ε * B.unit + degree D ≤ B.unit
  rungs : ∃ (D : Radii B) (n : ℕ), s * (B.unit - n * ε * degree H) < gap * B.unit ∧
    ∀ i ≤ n, D + (i * ε) • H ∈ 𝒟 ∧ D + (i * ε) • H + (σ.room * ε) • logs B.ϖ ∈ 𝒟

theorem Shrinking.exists_isLadder (σ : Shrinking α Δ H) (s R : ℝ) (pos : 0 < gap) :
    ∃ ε 𝒟, IsLadder σ s gap ε 𝒟 ∧ ε < 1 ∧ ∀ D ∈ 𝒟, HasMargin (R * ε) D := by
  have unit := B.unit_pos
  have deg := σ.degree_pos
  obtain ⟨Q, q₀, q₁, q₂, q₃⟩ := ((eventually_gt_atTop B.unit).and <| (eventually_ge_atTop R).and <|
    (eventually_ge_atTop |degree Δ|).and (eventually_ge_atTop (σ.room * B.unit))).exists
  have Q0 := unit.trans q₀
  obtain ⟨n, hn⟩ := exists_lt_nsmul (mul_pos pos deg) (s * (5 * Q))
  obtain ⟨ε, ε0, hε⟩ : ∃ ε, 0 < ε ∧ ε * (n * degree H + 5 * Q) = B.unit :=
    ⟨_, by positivity, div_mul_cancel₀ B.unit (by positivity)⟩
  obtain ⟨D, hD⟩ : ∃ D : Radii B, degree D = 2 * Q * ε := ⟨(2 * Q * ε / B.unit) • logs B.ϖ, by simp [unit.ne']⟩
  let 𝒟 := Set.image2 (fun i c : ℕ => D + (i * ε) • H + (c * ε) • logs B.ϖ) (.Iic n) (.Iic σ.room)
  have Qε := mul_pos Q0 ε0
  have margin : ∀ D ∈ 𝒟, HasMargin (Q * ε) D := by
    rintro _ ⟨i, hi : i ≤ n, c, hc : c ≤ _, rfl⟩
    have : 0 ≤ i * ε * degree H + c * ε * B.unit := by positivity
    have : i * ε * degree H + c * ε * B.unit ≤ n * ε * degree H + σ.room * ε * B.unit := by gcongr
    constructor <;> simp only [map_add, map_smul, smul_eq_mul, degree_logs_ϖ, hD] <;> nlinarith
  refine ⟨ε, 𝒟, ⟨ε0, .image2 _ (Set.finite_Iic _) (Set.finite_Iic _), fun D h => (margin D h).fits Qε.le,
    fun D h => (margin D h).fits_add ε0 q₂, fun D h => by nlinarith [(margin D h).2], D, n, ?_,
    fun i hi => ⟨⟨i, hi, 0, by simp⟩, i, hi, _, le_refl σ.room, rfl⟩⟩, ?_, fun D h => (margin D h).mono (by gcongr)⟩
  · rw [← hε]
    rw [nsmul_eq_mul] at hn
    nlinarith [mul_pos pos Qε]
  · have : 0 ≤ ε * (n * degree H) := by positivity
    nlinarith

structure SmallValues (α : B.Adic) (m : ℕ) where
  b : ℕ
  coeff : ℕ → Fin b → ℤ
  order : ℕ → ℕ
  small : ∀ k i, |(coeff k i : ℝ)| ≤ exp (k * ((m : ℝ)⁻¹ ^ 2 * log 2))
  pow_dvd : ∀ k, B.gen ^ order k ∣ ∑ i, coeff k i * α ^ i.1
  dvd_pow : ∀ k, ∑ i, coeff k i * α ^ i.1 ∣ B.gen ^ (order k + 1)
  frequently : ∃ᶠ k in atTop, k = m * order k

theorem nonempty_smallValues (h : Transcendental ℤ α) {m : ℕ} (pos : 0 < m) : Nonempty (SmallValues α m) := by
  obtain ⟨b, hb⟩ := exists_small_value h m
  let p (k T : ℕ) (c : Fin (b + 1) → ℤ) := (∀ i, |(c i : ℝ)| ≤ exp (k * ((m : ℝ)⁻¹ ^ 2 * log 2))) ∧
    B.gen ^ T ∣ ∑ i, c i * α ^ i.1 ∧ ∑ i, c i * α ^ i.1 ∣ B.gen ^ (T + 1)
  have (k : ℕ) : ∃ T c, p k T c ∧ ((∃ T c, p k T c ∧ k = m * T) → k = m * T) := by
    by_cases e : ∃ T c, p k T c ∧ k = m * T
    · obtain ⟨T, c, h, e⟩ := e; exact ⟨T, c, h, fun _ => e⟩
    · refine ⟨0, Pi.single 0 1, ⟨fun i => le_trans ?_ (one_le_exp (by positivity)), by simp, ?_⟩, (e · |>.elim)⟩
      · by_cases e : i = 0 <;> simp [e]
      · simp [Pi.single_apply]
  choose T c hp best using this
  refine ⟨_, c, T, (hp · |>.1), (hp · |>.2.1), (hp · |>.2.2), frequently_atTop.2 fun n => ?_⟩
  obtain ⟨t, le, c, small, dvd⟩ := hb (n + 1) n.succ_pos
  refine ⟨m * t, by nlinarith, best _ ⟨t, Fin.snoc c 0, ⟨Fin.lastCases (by simp; positivity) fun i => ?_,
    by simpa [Fin.sum_univ_castSucc] using dvd⟩, rfl⟩⟩
  calc _ ≤ (2 : ℝ) ^ (n + 1) := by rw [Fin.snoc_castSucc]; exact_mod_cast small i
    _ = exp ((m * (m * (n + 1)) : ℕ) * ((m : ℝ)⁻¹ ^ 2 * log 2)) := by
      rw [← exp_log (x := 2 ^ _) (by positivity), log_pow]; congr 1; push_cast; field_simp
    _ ≤ _ := by gcongr

theorem fits_smul {t : ℝ} (pos : 0 < t) (lt : t < 1) : Fits (t • logs B.ϖ) := by
  simp [Fits, B.unit_pos, pos, lt]

namespace BoxSystem

variable {S : Scale ℕ} {P : ℕ → Points} {β : ∀ k, (P k).Pairing} {E : Elements S β} {A : ℕ → Type}
  [∀ k, AddCommGroup (A k)] [∀ k, Module B.Adic (A k)] [S.Moderate A] (𝔅 : BoxSystem B E A s)
  (pos : 0 < E.value fun k => k) (L : AddSubgroup (E.El A)) [E.IsDef L]

include pos

theorem dim_lt_of_ladder {σ : Shrinking α Δ H} (ladder : IsLadder σ s gap ε 𝒟) {j : ℕ → ℕ} (rate : HasRate S j ε)
    {b : ℝ} (nonneg : 0 ≤ b) (stable : ∀ (c : ℕ → B.Adic), ∀ x ∈ L, c • x ∈ L) (good : ∀ D ∈ 𝒟, 𝔅.Good D)
    (step : ∀ D ∈ 𝒟, ∃ Y, E.IsDef Y ∧ Y ≤ L ⊓ 𝔅.box D ∧ (∀ y ∈ Y, (fun k => α ^ j k) • y ∈ 𝔅.box (D + ε • Δ)) ∧
      E.dim (L ⊓ 𝔅.box D) ≤ E.dim Y + len E (b * (ε * degree H))) : E.dim L < len E ((b + gap) * B.unit) := by
  obtain ⟨D, n, long, mem⟩ := ladder.rungs
  have first : Fits D := by simpa using ladder.fits _ (mem 0 n.zero_le).1
  have last := ladder.fits _ (mem n le_rfl).1
  have key : ∀ i ≤ n, E.dim (L ⊓ 𝔅.box (D + (i * ε) • H)) ≤ len E (s * degree D + i * (b * (ε * degree H))) := by
    intro i
    induction i with
    | zero => simpa [← 𝔅.dim_box first] using E.dim_mono (inf_le_right (a := L) (b := 𝔅.box D))
    | succ i ih =>
      intro le
      obtain ⟨m₀, m₃⟩ := mem i (by omega)
      have m₁ := (mem _ le).1
      simp only [Nat.cast_succ, add_mul, one_mul, add_smul, ← add_assoc] at m₁ ⊢
      obtain ⟨Y, _, sub, moved, dim⟩ := step _ m₁
      have := 𝔅.dim_le_of_shrinking σ rate (ladder.fits _ m₀) (ladder.fits _ m₁) (ladder.fits_add _ m₁)
        (ladder.fits _ m₃) (ladder.room _ m₁) (good _ m₁) (good _ m₃) L Y stable sub moved
      rw [len_add]
      linarith [ih (by omega)]
  refine ((𝔅.dim_le_dim_inf last L).trans (add_le_add (key n le_rfl) le_rfl)).trans_lt ?_
  rw [← len_add]
  have := last.2
  simp only [map_add, map_smul, smul_eq_mul] at this ⊢
  exact len_lt E pos (by nlinarith [first.1])

theorem dim_lt_of_smallValues {m : ℕ} (v : SmallValues α m) (two : 2 < m) (large : 2 * s < m)
    (rate : HasRate S v.order (m : ℝ)⁻¹) (good : 𝔅.Good ((1 - (m : ℝ)⁻¹) • logs B.ϖ))
    (stable : ∀ y ∈ L ⊓ 𝔅.box ((1 - 2 * (m : ℝ)⁻¹) • logs B.ϖ),
      (fun _ : ℕ => α) • y ∈ L ⊓ 𝔅.box ((1 - 2 * (m : ℝ)⁻¹) • logs B.ϖ)) : E.dim L < len E B.unit := by
  have small := v.small
  have one : m * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have t0 : 0 < (m : ℝ)⁻¹ := by positivity
  generalize (m : ℝ)⁻¹ = t at *
  have t1 : 2 * t < 1 := by nlinarith [show (2 : ℝ) < m by exact_mod_cast two]
  have bound {i : ℕ} (h : i ≤ m) : i * t ^ 2 ≤ t :=
    (show _ ≤ m * t ^ 2 by gcongr).trans (by rw [sq, ← mul_assoc, one, one_mul])
  have fits {i : ℕ} (h : i ≤ m) : Fits ((1 - 2 * t + i * t ^ 2) • logs B.ϖ) :=
    fits_smul (add_pos_of_pos_of_nonneg (by linarith) (by positivity)) (by linarith [bound h])
  suffices zero : L ⊓ 𝔅.box ((1 - 2 * t) • logs B.ϖ) = ⊥ by
    have := 𝔅.dim_le_dim_inf (fits_smul (t := 1 - 2 * t) (by linarith) (by linarith)) L
    rw [zero, E.dim_bot, zero_add] at this
    have lt : 2 * s * t < 1 := by nlinarith
    exact this.trans_lt (len_lt E pos (by simp; nlinarith [B.unit_pos]))
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun y hy => ?_
  set a : ℕ → B.Adic := fun _ => α with ha
  set f : ℕ → B.Adic := fun k => ∑ i, v.coeff k i * α ^ i.1 with hf
  have grow : ∀ i ≤ m, ∀ n : ℕ, (f ^ i * a ^ n) • y ∈ 𝔅.box ((1 - 2 * t + i * t ^ 2) • logs B.ϖ) := by
    intro i
    induction i with
    | zero =>
      have (n : ℕ) : a ^ n • y ∈ L ⊓ 𝔅.box ((1 - 2 * t) • logs B.ϖ) := by
        induction n with
        | zero => simpa using hy
        | succ n ih => rw [pow_succ', mul_smul]; exact stable _ ih
      simpa using fun n => (this n).2
    | succ i ih =>
      intro le n
      have : f ^ (i + 1) * a ^ n = ∑ l, (fun k => algebraMap (𝓞 B.E) _ (v.coeff k l)) * (f ^ i * a ^ (l.1 + n)) := by
        ext k
        rw [pow_succ', mul_assoc, Pi.mul_apply, Finset.sum_apply]
        exact (Finset.sum_mul ..).trans (Finset.sum_congr rfl fun l _ => by simp [ha]; ring)
      rw [this, Finset.sum_smul]
      refine sum_mem fun l _ => ?_
      rw [mul_smul]
      refine 𝔅.smul_mem (T := fun _ => t ^ 2 * log 2) (fits (i := i) (by omega)) (fits le) ⟨_, S.small_const 0, fun k w => ?_⟩
        (fun w => ?_) (ih (by omega) _)
      · rw [← B.norm_emb_apply]; simpa using small k l
      · simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_succ]
        nlinarith [log_two_le_logs w, sq_nonneg t]
  have back : ∀ i ≤ m, f ^ i • y = 0 → y = 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro le zero
      have le : i ≤ m := by omega
      rw [pow_succ', mul_smul] at zero
      refine ih le (good rate.succ (by simp; linarith) _ ?_ (smul_eq_zero_of_dvd E v.dvd_pow zero))
      refine 𝔅.mono (fits le) (fits_smul (by linarith) (by linarith)) (fun w => ?_) (by simpa using grow i le 0)
      exact mul_le_mul_of_nonneg_right (by linarith [bound le]) (logs_ϖ_pos w).le
  refine back m le_rfl (smul_eq_zero_of_dvd E (fun k => ?_) (𝔅.pow_smul_eq_zero (one ▸ rate.const_mul m) y))
  rw [pow_mul']
  exact pow_dvd_pow_of_dvd (v.pow_dvd k) m

end BoxSystem

end FontaineMazurTheory.Local.Transport
