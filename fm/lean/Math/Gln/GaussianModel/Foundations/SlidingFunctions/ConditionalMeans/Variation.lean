import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Bounded

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Means
open Filter Topology MeasureTheory Set
variable {X Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

theorem exists_argmin {G : Finset ℝ} (n : G.Nonempty) {r : ℝ → S → ℝ} (m : ∀ s, Measurable (r s)) :
    ∃ σ : S → ℝ, Measurable σ ∧ Measurable (fun z => r (σ z) z) ∧ ∀ z, σ z ∈ G ∧ ∀ s ∈ G, r (σ z) z ≤ r s z := by
  induction n using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨fun _ => a, measurable_const, m a, by simp⟩
  | cons a G _ _ ih =>
    obtain ⟨σ, h, k, l⟩ := ih
    refine ⟨fun z => if r a z ≤ r (σ z) z then a else σ z, .ite (measurableSet_le (m a) k) measurable_const h, ?_, fun z => ?_⟩
    · convert (m a).min k using 2; grind
    · have := l z; grind

variable (l : Filter X) (μ : X → Measure Ω) (ζ : X → Ω → S) (ν : Measure S)

def DependsAsymptoticallyOnParameter (f : X → Ω → ℝ) : Prop := ∀ δ > 0, ∃ r, BddReal r ∧ ∀ᶠ x in l, ∫ ω, |f x ω - r (ζ x ω)| ∂μ x ≤ δ

structure Spreads : Prop where
  measurable (x) : Measurable (ζ x)
  tendsto (g : S → ℝ) (h : BddReal g := by fun_prop) : Tendsto (fun x => ∫ ω, g (ζ x ω) ∂μ x) l (𝓝 (∫ s, g s ∂ν))
  cut : ∀ δ > 0, ∃ (k : S → ℤ) (I : Finset ℤ), Measurable k ∧ (∀ s, k s ∈ I) ∧ ∀ j, ν.real (k ⁻¹' {j}) ≤ δ

structure Energy (Λ : ℝ → ℝ) where
  spreads : Spreads l μ ζ ν
  val : (S → ℝ) → X → ℝ
  lim : (S → ℝ) → ℝ
  resp : (S → ℝ) → X → Ω → ℝ → ℝ
  tendsto {τ} : Measurable τ → Tendsto (val τ) l (𝓝 (lim τ))
  bdd (τ x) (σ : S → ℝ) (h : Measurable σ := by fun_prop) : BddReal fun ω => resp τ x ω (σ (ζ x ω))
  nonneg (η) : 0 ≤ Λ η
  modulus {τ η} : Measurable τ → 0 < η → ∀ᶠ x in l, ∀ ω s t, resp τ x ω s - resp τ x ω t ≤ η + Λ η * (s - t) ^ 2
  C : ℝ
  rise {τ σ U} (x) : Measurable τ → Measurable σ → MeasurableSet U → σ.support ⊆ U →
    val (τ + σ) x - val τ x - ∫ ω, resp τ x ω (τ (ζ x ω) + σ (ζ x ω)) - resp τ x ω (τ (ζ x ω)) ∂μ x ∈
      Icc 0 ((C * ∫ ω, U.indicator 1 (ζ x ω) ∂μ x) ^ 2)
  settles {τ σ : S → ℝ} : Measurable τ → Measurable σ → DependsAsymptoticallyOnParameter l μ ζ fun x ω => resp τ x ω (σ (ζ x ω))

variable {l μ ζ ν} [∀ x, IsFiniteMeasure (μ x)] [IsFiniteMeasure ν] {Λ : ℝ → ℝ} {τ σ φ : S → ℝ} {δ η K e : ℝ}

namespace Energy
variable (E : Energy l μ ζ ν Λ)

def change (a : ℝ) (τ σ : S → ℝ) (x : X) (ω : Ω) (s : ℝ) : ℝ :=
  E.resp τ x ω (τ (ζ x ω) + s) - E.resp τ x ω (τ (ζ x ω)) + a * (2 * σ (ζ x ω) * s + s ^ 2)

omit [∀ x, IsFiniteMeasure (μ x)] [IsFiniteMeasure ν] in
theorem bdd_change (a) (h : Measurable τ) (k : BddReal σ) (x) {s : S → ℝ} (b : BddReal s) : BddReal fun ω => E.change a τ σ x ω (s (ζ x ω)) := by
  have := E.spreads.1 x
  exact ((E.bdd τ x _ (h.add b.1)).sub (E.bdd τ x τ)).add (by fun_prop)

omit [IsFiniteMeasure ν] in
theorem integral_change (a) (h : Measurable τ) (k : BddReal σ) (x) {s : S → ℝ} (b : BddReal s) : ∫ ω, E.change a τ σ x ω (s (ζ x ω)) ∂μ x =
    (∫ ω, E.resp τ x ω (τ (ζ x ω) + s (ζ x ω)) - E.resp τ x ω (τ (ζ x ω)) ∂μ x) + a * ∫ ω, 2 * σ (ζ x ω) * s (ζ x ω) + s (ζ x ω) ^ 2 ∂μ x := by
  have := E.spreads.1 x
  rw [← integral_const_mul]
  exact integral_add ((E.bdd τ x _ (h.add b.1)).sub (E.bdd τ x τ)).integrable (BddReal.integrable (by fun_prop))

theorem near_minimum_variation_ge (a) (d : 0 < δ) : ∃ δ' > 0, ∀ τ σ, Measurable τ → BddReal σ →
    (∀ s, BddReal s → -δ' < E.lim (τ + s) - E.lim τ + a * ∫ z, 2 * σ z * s z + s z ^ 2 ∂ν) →
      ∀ s, BddReal s → ∀ᶠ x in l, -(2 * δ) ≤ ∫ ω, E.change a τ σ x ω (s (ζ x ω)) ∂μ x := by
  obtain ⟨ρ, p, hρ⟩ := exists_pos_mul_lt d (E.C ^ 2 * ν.real univ)
  obtain ⟨k, I, mk, mem, small⟩ := E.spreads.cut ρ p
  obtain ⟨δ', p', hδ⟩ := exists_pos_mul_lt d I.card
  refine ⟨δ', p', fun τ σ h b min s bs => ?_⟩
  have u (j) : MeasurableSet (k ⁻¹' {j}) := mk (.singleton j)
  have bj (j) := bs.indicator (u j)
  have t (j) := (((E.tendsto (h.add (bj j).1)).sub (E.tendsto h)).add ((E.spreads.tendsto _
    ((((BddReal.const 2).mul b).mul (bj j)).add ((bj j).pow 2))).const_mul a)).eventually_const_lt (min _ (bj j))
  have sq : ∑ j ∈ I, (E.C * ∫ z, (k ⁻¹' {j}).indicator 1 z ∂ν) ^ 2 < δ := by
    refine lt_of_le_of_lt ?_ hρ
    rw [show univ = k ⁻¹' I from (eq_univ_of_forall mem).symm, ← sum_measureReal_preimage_singleton I fun j _ => u j, Finset.mul_sum, Finset.sum_mul]
    gcongr 1 with j
    grw [integral_indicator_one (u j), ← small j]
    linarith
  filter_upwards [I.eventually_all.2 fun j _ => t j, (tendsto_finsetSum I fun j _ =>
    ((E.spreads.tendsto ((k ⁻¹' {j}).indicator 1) ((BddReal.const 1).indicator (u j))).const_mul E.C).pow 2).eventually_lt_const sq] with x t sq
  have : ∫ ω, E.change a τ σ x ω (s (ζ x ω)) ∂μ x = ∑ j ∈ I, ∫ ω, E.change a τ σ x ω ((k ⁻¹' {j}).indicator s (ζ x ω)) ∂μ x := by
    rw [← integral_finsetSum _ fun j _ => (E.bdd_change a h b x (bj j)).integrable]
    congr with ω
    rw [Finset.sum_eq_single_of_mem _ (mem (ζ x ω)) fun j _ n => by simp [n.symm, change]]
    simp
  have le (j) (m : j ∈ I) : -δ' - (E.C * ∫ ω, (k ⁻¹' {j}).indicator 1 (ζ x ω) ∂μ x) ^ 2 ≤
      ∫ ω, E.change a τ σ x ω ((k ⁻¹' {j}).indicator s (ζ x ω)) ∂μ x := by
    linarith! [E.integral_change a h b x (bj j), t j m, (E.rise x h (bj j).1 (u j) support_indicator_subset).2]
  replace le := Finset.sum_le_sum le
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at le
  linarith

omit [IsFiniteMeasure ν] in
theorem exists_best (a) (h : Measurable τ) (b : BddReal σ) (K₀ : 0 ≤ K) (d : 0 < δ) : ∃ s, BddReal s ∧ ∀ᶠ x in l, ∀ ψ : S → ℝ, Measurable ψ →
    (∀ z, |ψ z| ≤ K) → ∫ ω, E.change a τ σ x ω (s (ζ x ω)) ∂μ x ≤ (∫ ω, E.change a τ σ x ω (ψ (ζ x ω)) ∂μ x) + δ := by
  obtain ⟨η, p, hη⟩ := exists_pos_mul_lt d (2 * ν.real univ + 2)
  obtain ⟨B, hB⟩ := b.2
  obtain ⟨ρ, pρ, hρ⟩ := Metric.eventually_nhds_iff.1 ((Continuous.tendsto' (f := fun t : ℝ => Λ η * t ^ 2 + |a| * (2 * B + K + K) * |t|)
    (by fun_prop) 0 0 (by simp)).eventually_lt_const p)
  obtain ⟨G, sub, cover⟩ := (isCompact_Icc (a := -K) (b := K)).elim_nhds_subcover _ fun s _ => Metric.ball_mem_nhds s pρ
  have net (t) (m : |t| ≤ K) : ∃ s ∈ G, dist t s < ρ := by simpa using cover (abs_le.1 m)
  obtain ⟨ε, pε, hε⟩ := exists_pos_mul_lt p G.card
  choose r br t using fun s => E.settles h (h.add_const s) ε pε
  have mσ := b.1
  obtain ⟨s, ms, -, best⟩ := exists_argmin (r := fun s z => r s z + a * (2 * σ z * s + s ^ 2)) ((net 0 (by simpa)).imp fun _ => And.left)
    fun s => (br s).1.add (by fun_prop)
  have bs : BddReal s := ⟨ms, K, fun z => abs_le.2 (sub _ (best z).1)⟩
  refine ⟨s, bs, ?_⟩
  filter_upwards [G.eventually_all.2 fun s _ => t s, E.modulus h p,
    (E.spreads.tendsto fun _ => 2 * η).eventually_lt_const (u := δ - 2 * η) (by simp; linarith)] with x t mod mass ψ mψ le
  let err (s ω) := |E.resp τ x ω (τ (ζ x ω) + s) - r s (ζ x ω)|
  have ie (s) : Integrable (err s) (μ x) := ((E.bdd τ x (τ · + s)).sub ((br s).comp (E.spreads.1 x))).abs.integrable
  have i := (E.bdd_change a h b x bs).integrable (μ := μ x)
  have i' := (E.bdd_change a h b x ⟨mψ, K, le⟩).integrable (μ := μ x)
  have is := (integrable_finsetSum G fun s _ => ie s).const_mul 2
  have : ∫ ω, E.change a τ σ x ω (s (ζ x ω)) - E.change a τ σ x ω (ψ (ζ x ω)) ∂μ x ≤ ∫ ω, 2 * ∑ s ∈ G, err s ω + 2 * η ∂μ x := by
    refine integral_mono (i.sub i') (is.add (integrable_const _)) fun ω => ?_
    obtain ⟨q, m, close⟩ := net _ (le (ζ x ω))
    have one (s) (m : s ∈ G) := abs_le.1 (Finset.single_le_sum (f := (err · ω)) (fun _ _ => abs_nonneg _) m)
    have : |a * (2 * σ (ζ x ω) + q + ψ (ζ x ω)) * (ψ (ζ x ω) - q)| ≤ |a| * (2 * B + K + K) * |ψ (ζ x ω) - q| := by
      grw [abs_mul, abs_mul, abs_add_three, abs_mul, abs_two, hB, le, abs_le.2 (sub q m)]
    simp only [change]
    linarith [one q m, one _ (best (ζ x ω)).1, (best (ζ x ω)).2 q m, mod ω (τ (ζ x ω) + q) (τ (ζ x ω) + ψ (ζ x ω)), abs_le.1 this,
      @hρ (ψ (ζ x ω) - q) (by simpa [Real.dist_eq] using close)]
  rw [integral_sub i i', integral_add is (integrable_const _), integral_const_mul, integral_finsetSum G fun s _ => ie s] at this
  linarith [(G.sum_le_card_nsmul (fun s => ∫ ω, err s ω ∂μ x) ε t).trans_eq (nsmul_eq_mul ..)]

def least (η : ℝ) (τ : S → ℝ) : ℝ := ⨅ σ : {σ : S → ℝ // BddReal σ}, E.lim (τ + σ) + Λ η * ∫ z, σ.1 z ^ 2 ∂ν

instance : Nonempty {σ : S → ℝ // BddReal σ} := ⟨0, .const 0⟩

variable [l.NeBot] (p : 0 < η)
include p

theorem lim_le (h : Measurable τ) (b : BddReal σ) : E.lim τ - ν.real univ * η ≤ E.lim (τ + σ) + Λ η * ∫ z, σ z ^ 2 ∂ν := by
  have : ∫ z, -(η + Λ η * σ z ^ 2) ∂ν ≤ E.lim (τ + σ) - E.lim τ := by
    refine le_of_tendsto_of_tendsto (E.spreads.tendsto _ (by fun_prop)) ((E.tendsto (h.add b.1)).sub (E.tendsto h)) ((E.modulus h p).mono fun x m => ?_)
    have := E.spreads.1 x
    refine le_trans (integral_mono (BddReal.integrable (by fun_prop)) ((E.bdd τ x _ (h.add b.1)).sub (E.bdd τ x τ)).integrable fun ω => ?_)
      (sub_nonneg.1 (E.rise x h b.1 .univ (subset_univ _)).1)
    linarith! [m ω (τ (ζ x ω)) (τ (ζ x ω) + σ (ζ x ω))]
  rw [integral_neg, integral_add (integrable_const _) ((b.pow 2).integrable.const_mul _), integral_const_mul, integral_const, smul_eq_mul] at this
  linarith

theorem least_le (h : Measurable τ) (b : BddReal σ) : E.least η τ ≤ E.lim (τ + σ) + Λ η * ∫ z, σ z ^ 2 ∂ν :=
  ciInf_le ⟨_, forall_mem_range.2 fun σ => E.lim_le p h σ.2⟩ (⟨σ, b⟩ : {σ : S → ℝ // BddReal σ})

theorem least_add_le {ψ : X → S → ℝ} (h : Measurable τ) (K₀ : 0 ≤ K) (mψ : ∀ x, Measurable (ψ x)) (bψ : ∀ x z, |ψ x z| ≤ K) (bφ : BddReal φ)
    (mean : ∀ g, BddReal g → Tendsto (fun x => ∫ ω, g (ζ x ω) * ψ x (ζ x ω) ∂μ x) l (𝓝 (∫ z, g z * φ z ∂ν)))
    (push : ∀ τ, Measurable τ → ∀ᶠ x in l, ∫ ω, E.resp τ x ω (τ (ζ x ω) + ψ x (ζ x ω)) - E.resp τ x ω (τ (ζ x ω)) ∂μ x ≤ e) :
    E.least η (τ + φ) ≤ E.least η τ + e + Λ η * (ν.real univ * K ^ 2 + ∫ z, φ z ^ 2 ∂ν) := by
  refine le_of_forall_pos_le_add fun δ d => ?_
  have d : 0 < δ / 4 := by positivity
  obtain ⟨δ', d', H⟩ := E.near_minimum_variation_ge (Λ η) d
  obtain ⟨⟨σ, b⟩, min⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (E.least η τ) (lt_min d d'))
  have h' : Measurable (τ + σ) := h.add b.1
  have sq {s} (bs : BddReal s) : ∫ z, (σ + s) z ^ 2 ∂ν = ∫ z, σ z ^ 2 ∂ν + ∫ z, 2 * σ z * s z + s z ^ 2 ∂ν := by
    simp only [Pi.add_apply, add_sq, add_assoc]
    exact integral_add (b.pow 2).integrable (BddReal.integrable (by fun_prop))
  obtain ⟨s, bs, best⟩ := E.exists_best (Λ η) h' b K₀ d
  replace H := H _ σ h' b (fun s bs => by
    have := E.least_le p (σ := σ + s) h (b.add bs)
    rw [sq bs, ← add_assoc] at this
    linarith [min_le_right (δ / 4) δ']) s bs
  have key : -(3 * (δ / 4)) - e ≤ Λ η * (∫ z, 2 * σ z * φ z ∂ν + ∫ _, K ^ 2 ∂ν) := by
    refine ge_of_tendsto (((mean (2 * σ ·) (by fun_prop)).add (E.spreads.tendsto fun _ => K ^ 2)).const_mul _) ?_
    filter_upwards [H, best, push _ h'] with x H best push
    have := E.spreads.1 x
    have bx : BddReal (ψ x) := ⟨mψ x, K, bψ x⟩
    have le : ∫ ω, 2 * σ (ζ x ω) * ψ x (ζ x ω) + ψ x (ζ x ω) ^ 2 ∂μ x ≤ ∫ ω, 2 * σ (ζ x ω) * ψ x (ζ x ω) ∂μ x + ∫ _, K ^ 2 ∂μ x := by
      rw [integral_add (BddReal.integrable (by fun_prop)) (BddReal.integrable (by fun_prop)), add_le_add_iff_left]
      exact integral_mono (BddReal.integrable (by fun_prop)) (integrable_const _) fun ω => sq_le_sq.2 ((bψ x _).trans (le_abs_self K))
    linarith [best _ (mψ x) (bψ x), E.integral_change (Λ η) h' b x bx, mul_le_mul_of_nonneg_left le (E.nonneg η)]
  have := E.least_le p (τ := τ + φ) (σ := σ + -φ) (h.add bφ.1) (b.add bφ.neg)
  rw [sq (s := -φ) bφ.neg, show τ + φ + (σ + -φ) = τ + σ by abel] at this
  simp only [Pi.neg_apply, neg_sq, mul_neg] at this
  rw [integral_add (BddReal.integrable (by fun_prop)) (bφ.pow 2).integrable, integral_neg] at this
  rw [integral_const, smul_eq_mul] at key
  linarith [min_le_left (δ / 4) δ']

theorem lim_mean_le {ψ : X → S → ℝ} {J : ℕ} (J₀ : 0 < J) (K₀ : 0 ≤ K) (mψ : ∀ x, Measurable (ψ x))
    (bψ : ∀ᶠ x in l, ∀ᵐ ω ∂μ x, |ψ x (ζ x ω)| ≤ K) (bφ : BddReal φ)
    (mean : ∀ g, BddReal g → Tendsto (fun x => ∫ ω, g (ζ x ω) * ψ x (ζ x ω) ∂μ x) l (𝓝 (∫ z, g z * φ z ∂ν)))
    (push : ∀ τ, Measurable τ → ∀ᶠ x in l, E.val (τ + (ψ x · / J)) x - E.val τ x ≤ e) :
    E.lim φ ≤ E.lim 0 + ν.real univ * η + J * e + Λ η * (ν.real univ * K ^ 2 + ∫ z, φ z ^ 2 ∂ν) / J := by
  let ψ' (x z) := max (-K) (min K (ψ x z)) / J
  have eq : ∀ᶠ x in l, ∀ᵐ ω ∂μ x, ψ x (ζ x ω) / J = ψ' x (ζ x ω) := bψ.mono fun x h => h.mono fun ω h => by simp [ψ', abs_le.1 h]
  have m := bφ.1
  have step (j : ℕ) := E.least_add_le p (τ := fun z => j * (φ z / J)) (ψ := ψ') (K := K / J) (e := e) (by fun_prop) (by positivity) (by fun_prop)
    (fun x z => by simp only [ψ', abs_div, Nat.abs_cast]; gcongr; grind) (bφ.div_const J)
    (fun g b => by
      simp only [← mul_div_assoc, integral_div]
      refine ((mean g b).div_const J).congr' (eq.mono fun x h => (integral_div ..).symm.trans (integral_congr_ae (h.mono fun ω h => ?_)))
      simp only [mul_div_assoc, h])
    fun τ h => by
      filter_upwards [eq, push τ h] with x eq push
      refine le_of_eq_of_le (integral_congr_ae (eq.mono fun ω h => ?_)) ((sub_nonneg.1 (E.rise x h ((mψ x).div_const J) .univ (subset_univ _)).1).trans push)
      simp only [h]
  have sum := Finset.sum_le_sum (s := .range J) fun j _ => sub_le_iff_le_add'.2 ((step j).trans_eq (add_assoc ..))
  have tel := Finset.sum_range_sub (fun j : ℕ => E.least η fun z => j * (φ z / J)) J
  have n : (J : ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_succ, add_one_mul, mul_div_cancel₀ _ n, Nat.cast_zero, zero_mul] at tel
  simp only [Pi.add_def, tel, Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow, integral_div] at sum
  have h₀ : E.least η (fun _ => 0) ≤ E.lim 0 := by simpa using! E.least_le p (τ := 0) (σ := 0) measurable_const (.const 0)
  have h₁ : _ ≤ E.least η φ := le_ciInf fun σ => E.lim_le p m σ.2
  refine le_of_sub_nonneg (le_trans ?_ (le_of_eq (?_ : E.lim 0 + ν.real univ * η - E.lim φ +
    J * (e + Λ η * (ν.real univ * (K ^ 2 / J ^ 2) + (∫ z, φ z ^ 2 ∂ν) / J ^ 2)) = _)))
  · linarith
  · field_simp; ring

end GaussianFoundations.SlidingFunctions.Means.Energy
