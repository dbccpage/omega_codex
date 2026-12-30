import Gln.GaussianModel.Foundations.SlidingFunctions.Box.FarBands

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Box
open Integers (placesOver)
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (B : Frame M)

theorem Box.between (K : ℝ) {a : ℝ} (p : 0 ≤ a) : ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, n ≤ K * N →
    log n ^ 3 ≤ log n ^ 4 - a ∧ log n ^ 4 - a + 1 ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
  filter_upwards [near_levels 4 (a := 1 / 20) (by simp) 2 K, levels (eventually_log_ge (a + 1))] with N near big n ten l
  have := big n ten
  have one (k) : 1 ≤ log n ^ (k : ℕ) := one_le_pow₀ (by linarith)
  exact ⟨by nlinarith [one 3], by linarith [near n ten l, one 4]⟩

variable [Averaging L] [Values T]

theorem weakBox [WeakBound T c M] : WeakBox T c B where
  out K ε p := by
    obtain ⟨A, e, e0, thin⟩ := thin_contains T c B p
    filter_upwards [levels thin, weak_tight T c B A K e0, between K le_rfl] with N thin tight pos n ten l
    simpa using thin n ten ten (tight n ten l) (isPlain_zero n) 0 0 _ (pos n ten l).1 (pos n ten l).2

variable [Ladder T c M]

theorem Box.eventually_tight (K : ℝ) {e} (p : 0 < e) : ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ δ, T.IsShift c M δ → Tight T c B N n δ K e :=
  (tight T c B K).elim fun C h => h.mp ((eventually_small C p).mono fun _ l h n ten δ s => (h n ten δ s).mono l)

theorem Box.contains {h ε : ℝ} (p : 0 < h) (q : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ δ, T.IsShift c M δ → ∀ i t, ∀ ξ ∉ Ioo (-3 / 2) 0,
    |ξ| + 1 ≤ (N : ℝ) ^ (1 / 20 : ℝ) → Contains T (T.main c B N n δ) (T.natural c M N n δ i) h t ξ ε :=
  let ⟨K, _, e, h⟩ := contains_of_tight T c B p q; (eventually_tight T c B K e).mono fun _ t n ten δ s => h (t n ten δ s)

theorem box_theorem : Box T c B where
  coh := (tight T c B B.top).imp fun C h => h.mono fun N h δ s A a b d => by
    have e (n) : A.marks c N n T.galois = T.main c B N n δ := by ext1; simp [Style.marks, a, b, funext (d _), Tower.main, Tower.natural]
    refine le_of_tendsto ((T.tendsto_atLevel c A (h _ le_rfl δ s).pos).sub_const _).abs ((eventually_ge_atTop (10 * N)).mono fun n l => ?_)
    simp only [Tower.atLevel, Tower.narrow, e]; exact (h n l δ s).abs_le
  responds h p ε q := by
    filter_upwards [contains T c B p q, eventually_log_pow 0 (a := 1 / 20) (by simp) 3] with N h big n ten δ s t
    exact h n ten δ s 0 t (-2) (by norm_num) (le_trans (by norm_num) big)
  prime K p k i g h h0 ε e := by
    replace e : 0 < ε / 5 := by positivity
    have p0 := Integers.log_prime_pos p
    obtain ⟨A, d, d0, thin⟩ := thin_contains T c B e
    obtain ⟨C, -, far⟩ := far_box T c B
    filter_upwards [levels thin, eventually_tight T c B A d0, between K le_rfl, between K (a := k * log p) (by positivity), far, eventually_small C e,
      ((tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_div_atTop C).eventually_le_const e,
      far_gap T c B K (h := h * exp (k * log p) / (ε / 5 * log p)) (by positivity) e] with N thin tight pos low far a (b : C / √√N ≤ _) gap n ten l δ s plain
    replace tight := tight n ten δ s
    have m := T.marked_main c B tight.pos tight.slack s.real
    have y := T.bddFlags_natural c tight.pos tight.slack s.real i
    have r := mean_response_box_bound T m y (T.norm_natural_le c N n δ i) h0 e p k (log n ^ 4 - k * log p)
    grw [thin n ten ten tight plain i 0 _ (low n ten l).1 (low n ten l).2, gap n ten l δ s plain 0 _ (low n ten l).1 p g k, sub_add_cancel] at r
    replace far := far n ten δ s plain (log n ^ 4) (by simpa using (pos n ten l).1) 0
    let f (z v) := max (1 - response v (h * Z.exp z * D.ord p v) (T.natural c M N n δ i (T.θ (p, v) ^ k * z⁻¹)) (T.box c B N n δ 0 z)) 0
    have F : BddReal fun x : Z × _ => f x.1 x.2 := by fun_prop
    have H := T.bddReal_height_avg m 0
    have G : BddReal fun z => |‖T.box c B N n δ 0 z‖ ^ 2 - M.s| := by fun_prop
    refine le_trans (le_of_eq ?_) ((ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (unitBand Z (log n ^ 4)))
      ((H.add G).add (F.integral (μ := placesOver D p))).integrable (.of_forall fun z => by simp only [Pi.zero_apply, f]; positivity)).ge.trans ?_)
    · congr 1; ext z
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (abs_nonneg _),
        ofReal_integral_eq_lintegral_ofReal (f := f z) (F.comp (measurable_prodMk_left (x := z))).integrable (.of_forall fun _ => le_max_right ..),
        ENNReal.ofReal_div_of_pos (exp_pos _), ENNReal.ofReal_toReal (T.height_avg_ne_top m 0 z)]
      simp [f, Flow.exp]
    · gcongr; rw [mean_add (H.add G) F.integral, mean_add H G]; linarith [far.1, far.2]
  defect h h0 ε e := by
    obtain ⟨C, C0, point⟩ := gap_le_mean T c B
    obtain ⟨x, x0, small⟩ := exists_between (show 0 < min 1 (ε / 5 / C / 3) by positivity)
    rw [lt_min_iff] at small
    filter_upwards [far_gap T c B 10 h0 (mul_pos x0 x0), eventually_gt_atTop M.slack, levels <| (climb T c B 1 e).and <| high_far.and <|
      (eventually_high (eventually_ge_atTop (-4 * log x))).and <| ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const h0).and (eventually_cast_ge h)]
      with N mean l big n ten t z P a b
    obtain ⟨climb, far, tiny, m⟩ := big _ le_rfl
    suffices _ by simpa [gap] using climb N (by omega) le_rfl h (by rwa [pow_one]) t this n ten z P a b
    refine fun z high p g => (point N (by omega) _ (by omega) h h0 t z p 1 x ⟨x0, small.1.le⟩).trans ?_
    grw [mean _ le_rfl (by simp) 0 (T.isShift_zero c M) (isPlain_zero _) t _ (far _ high) p g 1,
      (le_log_iff_exp_le x0).1 (show -Z.pos z / 4 ≤ _ by linarith [tiny _ high]), mul_self_div_self, ← le_div_iff₀' C0]
    linarith

end GaussianFoundations.SlidingFunctions
