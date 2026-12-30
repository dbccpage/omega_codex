import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.Box.EnergyGrowth
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Coherence
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Staircase

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Box
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] {ℓ N n : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (B : Frame M) {δ : Z → Controls ℓ → ℝ} {K e ε h : ℝ}

structure Tight (N n : ℕ) (δ : Z → Controls ℓ → ℝ) (K e : ℝ) : Prop where
  pos : 0 < N
  slack : N + M.slack ≤ n
  shift : T.IsShift c M δ
  upper : energy T (T.main c B N n δ) ≤ M.s + e
  lower (A : Style M Z) : A.Fits K N → (∀ ζ x, A.shift ζ x = ↑(δ ζ x)) → 2 * (∫ ζ, A.strength ζ) - M.s - e ≤ energy T (A.marks c N n T.galois)

variable {T c B} in
theorem Tight.mono (h : Tight T c B N n δ K e) (l : e ≤ ε) : Tight T c B N n δ K ε :=
  { h with upper := by grw [h.upper, l], lower := fun A f s => by grw [← h.lower A f s, l] }

variable {T c B} in
theorem Tight.abs_le (h : Tight T c B N n δ B.top e) : |energy T (T.main c B N n δ) - M.s| ≤ e := by
  have := h.lower _ (B.fits_shifted T.galois h.shift.real h.pos) fun _ _ => zero_add _
  rw [T.marks_shifted, show ∫ ζ, (B.shifted T.galois h.shift.real).strength ζ = _ from B.integral_strength T.surjective] at this
  exact _root_.abs_le.2 ⟨by linarith, by linarith [h.upper]⟩

theorem levels {Q : ℕ → Prop} (h : ∀ᶠ n in atTop, Q n) : ∀ᶠ N in atTop, ∀ n ≥ 10 * N, Q n :=
  (eventually_forall_ge_atTop.2 h).mono fun _ h n _ => h n (by omega)

theorem eventually_small (C : ℝ) (p : 0 < e) : ∀ᶠ N : ℕ in atTop, C / √N ≤ e :=
  ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C).eventually_le_const p

variable [Averaging L] [Values T]

theorem energy_le : ∃ C, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ δ, RealShift δ → energy T (T.main c B N n δ) ≤ M.s + C / √N := by
  obtain ⟨a, stair⟩ := c.exists_stair B.independent
  refine ⟨2 * √M.s * (c.C * M.s) + (c.C * M.s) ^ 2, (eventually_gt_atTop (a + M.slack)).mono fun N big n ten δ h => ?_⟩
  have p : 0 < N := by omega
  have l : N + M.slack ≤ n := by omega
  obtain ⟨K, k⟩ := h.finitary
  obtain ⟨ϱ, y, s, near⟩ := stair N p n (by omega) K
  have lim := T.sq_narrow_remote c (B.shifted T.galois h) p l 0
  simp only [Tower.atLevel, Tower.narrow, T.marks_shifted] at lim
  refine (le_of_tendsto_of_tendsto' lim (((tendsto_finsetSum .univ fun i _ => (T.total_remote ((B.confined _).indicator (B.measurableSet_cell T.galois i))).pow 2).sqrt.add
    ((T.total_remote (B.confined T.galois)).const_mul (c.C / √N))).pow 2) fun z => pow_le_pow_left₀ (Flag.norm_nonneg _)
    (T.avg_bessel (T.bddFlags_natural c p l h 0) (B.confined T.galois) 0 z (B.strength_nonneg _) (T.neutral_natural c N n δ 0) s (B.measurableSet_cell T.galois)
      (fun _ => B.mem_cell) fun i ζ m => ?_) 2).trans ?_
  · obtain ⟨e, q⟩ := B.near i _ m.2
    rw [mul_inv_cancel_left] at q; rw [Tower.natural, q]; exact near i e _ fun _ _ e => congrArg _ (k ζ e)
  · have : 1 ≤ √N := one_le_sqrt.2 (mod_cast p)
    simp only [B.integral_cell T.surjective, B.integral_strength T.surjective]
    simp [add_sq, add_assoc, div_mul_eq_mul_div, div_pow, add_div, mul_div_assoc']
    gcongr; nlinarith [mul_self_sqrt N.cast_nonneg]

theorem le_energy {A : Style M Z} (p : 0 < N) (l : N + M.slack ≤ n) (h : ∀ z, High n (Z.pos z) → T.load A z / √M.s - e ≤ ‖T.narrow c N n A 0 z‖) :
    2 * (∫ ζ, A.strength ζ) - M.s - 2 * √M.s * e ≤ T.atLevel c A N n := by
  refine le_of_tendsto_of_tendsto ((((T.total_remote A.narrow.confined).const_mul 2).sub_const _).sub_const _) (T.sq_narrow_remote c A p l 0)
    ((tendsto_pos_remote.eventually_ge_atTop _).mono fun z (k : High n _) => ?_)
  have := s_pos M
  have : T.total A.strength z ≤ _ := (div_le_iff₀ (by positivity)).1 (sub_le_iff_le_add.1 (h z k))
  linarith [sq_nonneg (‖T.narrow c N n A 0 z‖ - √M.s), sq_sqrt M.s.cast_nonneg]

theorem weak_tight [WeakBound T c M] (K K' : ℝ) (p : 0 < e) : ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, n ≤ K' * N → Tight T c B N n 0 K e := by
  obtain ⟨C, upper⟩ := energy_le T c B
  obtain ⟨d, d0, small⟩ := exists_pos_mul_lt p (2 * √M.s)
  filter_upwards [upper, eventually_small C p, eventually_gt_atTop M.slack, WeakBound.out (T := T) (c := c) (M := M) K K' d d0] with N upper l big lower n ten k
  exact ⟨by omega, by omega, T.isShift_zero c M, by grw [upper n ten 0 .zero, l], fun A f s =>
    le_trans (by linarith) (le_energy T c (by omega) (by omega) (lower n ten k A f (funext₂ s) 0))⟩

theorem tight [Ladder T c M] (K : ℝ) : ∃ C, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ δ, T.IsShift c M δ → Tight T c B N n δ K (C / √N) := by
  obtain ⟨C, upper⟩ := energy_le T c B
  obtain ⟨C', lower⟩ := Ladder.le_norm (T := T) (c := c) (M := M) K
  obtain ⟨ε, tiny, near⟩ := T.abs_atLevel_sub_coh c M K
  use max C (2 * √M.s * C' + 2)
  filter_upwards [upper, lower, eventually_gt_atTop M.slack, levels near, levels (tiny 1)] with N upper lower big near tiny n ten δ h
  have p : 0 < N := by omega
  refine ⟨p, by omega, h, by grw [upper n ten δ h.real, ← le_max_left], fun A f s => ?_⟩
  have f' := f.mono le_rfl (show N ≤ n by omega)
  have a := le_energy T c p (by omega) (lower n ten A.unshift (f.congr rfl) rfl 0)
  have b := le_of_abs_le (near n ten N p ten A.unshift (f'.congr rfl))
  have d := neg_le_of_abs_le (near n ten N p ten A f')
  have e : ε n ≤ (√N)⁻¹ := (le_of_abs_le (tiny n ten)).trans (by gcongr; exact sqrt_le_iff.2 ⟨by simp, by norm_cast; nlinarith⟩)
  rw [Tower.coh_shifted p (δ := fun _ => δ) (h.finitary.imp fun _ h _ => h) h.slides (Style.shifted_unshift s)] at d
  grw [← le_max_right]; change _ ≤ T.atLevel c A N n
  simp only [div_eq_mul_inv, Style.unshift_strength] at a ⊢; linarith

theorem contains_of_tight (p : 0 < h) (q : 0 < ε) : ∃ K, ∃ e > 0, ∀ {N n δ}, Tight T c B N n δ K e → ∀ i t, ∀ ξ ∉ Ioo (-3 / 2) 0,
    |ξ| + 1 ≤ (N : ℝ) ^ (1 / 20 : ℝ) → Contains T (T.main c B N n δ) (T.natural c M N n δ i) h t ξ ε := by
  obtain ⟨k, k0, hk⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (h / 2)).eventually_lt_const q)).exists
  obtain ⟨e, e0, small⟩ := exists_pos_mul_lt (sub_pos.2 hk) (k / h)
  refine ⟨B.top + (h + 2), e, e0, fun {N n δ} ⟨N0, l, s, upper, lower⟩ i t ξ free near => ?_⟩
  have off (z) (m : z ∈ unitBand Z ξ) : Z.pos z⁻¹ ∉ Ioo 0 (1 / 2) := by simp only [unitBand, mem_preimage, Z.pos_inv] at m ⊢; clear * - m free; grind
  refine contains_of_rise (e := e) (T.isMarking_main c B N0 l s.real) (T.ae_continuousAt_main c B N0 l s) (T.bddFlags_natural c N0 l s.real i)
    (T.norm_natural_le c N n δ i) (T.neutral_natural c N n δ i) p (fun z m => Tower.main_eq_zero (off z m)) k0 (by rw [mul_div_left_comm]; linarith) (fun E sub m => ?_) t
  have le (ζ) : extra E h ζ ≤ h := indicator_le_self' (fun _ _ => p.le) _
  have mem {ζ} (n : extra E h ζ ≠ 0) : ξ ≤ -Z.pos ζ ∧ -Z.pos ζ < ξ + 1 := Z.pos_inv ζ ▸ sub (mem_of_indicator_ne_zero n)
  have abs {ζ} (n : extra E h ζ ≠ 0) : |Z.pos ζ| ≤ |ξ| + 1 := by have := mem n; clear * - this; grind
  let A : Style M Z := (Style.ofStrength (extra E h) i (confined_extra sub m h).1.1 (extra_nonneg p)
    ⟨max h (|ξ| + 1), fun ζ => ⟨le_max_of_le_left (le ζ), fun n => le_max_of_le_right (abs n)⟩⟩).addShift (fun _ => δ) fun _ => s.real
  have f : A.Fits (h + 2) N := ⟨fun ζ => (le ζ).trans (by simp), fun n => (abs n).trans near, {-ξ - 1, -ξ},
    le_add_of_nonneg_of_le p.le (mod_cast Finset.card_le_two), fun ζ n => by have := mem n; simp [unitBand]; clear * - this; grind⟩
  have d (ζ) : (B.shifted T.galois s.real).strength ζ = 0 ∨ A.strength ζ = 0 := by
    by_contra! n; exact off _ (sub (mem_of_indicator_ne_zero (s := E) (f := fun _ => h) (a := ζ⁻¹) n.2)) ((inv_inv ζ).symm ▸ B.pos_mem n.1)
  have eq : ((B.shifted T.galois s.real).join A).marks c N n T.galois = fun ζ => T.main c B N n δ ζ + extra E h ζ • T.natural c M N n δ i ζ := by
    ext1 ζ; rw [Style.marks_join _ _ _ _ d, T.marks_shifted]; simp [A, Style.marks, Tower.natural]
  have := lower _ ((B.fits_shifted T.galois s.real N0).join f) fun ζ x => by rw [(Style.join_apply ..).2.2]; split_ifs <;> exact zero_add _
  rw [eq, Style.join_strength d, show ∫ ζ, ((B.shifted T.galois s.real).strength + A.strength) ζ = (∫ ζ, B.strength T.galois ζ) + ∫ ζ, extra E h ζ from
    integral_add (B.confined _).integrable_volume (confined_extra sub m h).integrable_volume, B.integral_strength T.surjective, integral_extra m] at this
  exact ⟨eq ▸ Style.exists_isMarking _ c N0 l (map_continuous _), by linarith⟩

end GaussianFoundations.SlidingFunctions.Box
