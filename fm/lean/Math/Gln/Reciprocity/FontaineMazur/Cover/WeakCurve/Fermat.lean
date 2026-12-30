import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Chart
import Gln.Reciprocity.FontaineMazur.Primes.Main

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E : Bundle Λ} {d : ℝ} {S : (Pt K → ℝ) → E.Sub} {L D D' : Pt K → ℝ} {c : ℝ → ℝ}
  {p q : ℕ} {j : ℤ} {a : ℝ}

namespace Dominates

omit [SheetGroup K]

variable {φ : Pt K} {δ : ℝ} (h : Dominates φ δ D D')
include h

theorem mono (le : a ≤ δ) : Dominates φ a D D' := fun x hx => le_trans (by gcongr) (h x hx)

protected theorem right (k : Pt K) : Dominates φ δ (right k D) (right k D') := fun x hx => by
  have pos := k.frequency_pos₂
  have := mul_le_mul_of_nonneg_left (h (x * k) (by simpa [pos] using hx)) pos.le
  rw [← mul_assoc, Pt.frequency_mul _ k, Pt.frequency_mul _ k, ← min_mul_of_nonneg _ _ pos.le] at this
  exact le_of_eq_of_le (by rw [right_apply]; field_simp) this

theorem smul (pos : 0 < a) : Dominates φ (a * δ) (a • D) (a • D') := fun x hx => by
  simpa only [Pi.smul_apply, smul_eq_mul, mul_add, mul_div_assoc] using
    mul_le_mul_of_nonneg_left (h x (by simpa [pos] using hx)) pos.le

protected theorem left (u : ℝ) : Dominates φ (exp u * δ) (left (.central u) D) (left (.central u) D') := by
  simpa [right_central, exp_neg] using (h.right (.central (-u))).smul (exp_pos u)

end Dominates

theorem FrobeniusLaw.integrable_weighted (law : FrobeniusLaw K) (p : ℕ) {f : K → ℝ} (hf : Continuous f) :
    Integrable f (law.weighted p) := hf.integrable_of_hasCompactSupport (.of_compactSpace f)

namespace Places

variable (V)

theorem above_nonneg (p : ℕ) {A : Set K} (hA : MeasurableSet A) : 0 ≤ V.above p A := (V.chart p).indicator_nonneg (f := 1) (integrable_const 1) zero_le_one hA

theorem above_univ (hp : law.Good p) : V.above p univ = P p := by rw [above, indicator_univ, V.chart_one hp]

theorem chart_of_not_good (hp : ¬law.Good p) (f : K → ℝ) : V.chart p f = 0 := by
  rw [← (V.chart p).map_zero]
  apply (V.chart p).congr_ae <;> simp [FrobeniusLaw.weighted, law.measure_eq_zero hp, EventuallyEq]

theorem chart_const (hp : law.Good p) (a : ℝ) : (V.chart p fun _ => a) = a • P p := by
  simpa [V.chart_one hp] using (V.chart p).fun_const_mul (f := 1) a (integrable_const 1)

theorem above_le (p : ℕ) {A : Set K} (hA : MeasurableSet A) : V.above p A ≤ P p := by
  by_cases hp : law.Good p
  · exact V.chart_one hp ▸ (V.chart p).indicator_le (f := 1) (integrable_const 1) zero_le_one hA
  · exact (V.chart_of_not_good hp _).trans_le (P.nonneg p)

theorem chart_mem {I : Set Λ} (hI : Depth.IsClosedIdeal I) {f : K → ℝ} (hf : Integrable f (law.weighted p))
    (mem : ∀ a > (0 : ℝ), ∀ A, MeasurableSet A → (∀ g ∈ A, a < f g) → a • V.above p A ∈ I) : V.chart p f ∈ I :=
  (V.chart p).mem_of_const (U := fun _ : Unit => univ) hI (by simp) hf (by simp) fun _ a pos A _ hA fin lt =>
    (V.chart p).indicator_const hA fin a ▸ mem a pos A hA lt

theorem chart_inf_eq_zero {f : K → ℝ} (hf : Integrable f (law.weighted p)) (h0 : 0 ≤ f) {δ : Λ} (h : P p ⊓ δ = 0) :
    V.chart p f ⊓ δ = 0 := by
  let := AddCommGroup.toDistribLattice Λ
  refine le_antisymm (V.chart_mem (I := {η | η ⊓ δ ≤ 0}) ⟨isClosed_le (by fun_prop) continuous_const, inf_le_left,
    fun a ha b hb => (inf_sup_right a b δ).trans_le (sup_le ha hb), fun _ _ le ha => (inf_le_inf_right δ le).trans ha⟩
    hf fun a pos A hA _ => ?_) (le_inf ((V.chart p).nonneg hf h0) (Depth.nonneg_right h))
  exact (inf_le_inf (smul_le_smul_of_nonneg_left (V.above_le p hA) pos.le) (one_smul ℝ δ).ge).trans_eq
    (Depth.smul_inf_smul_eq_zero h pos.le zero_le_one)

theorem apart_chart {s : Finset ℕ} {f : ℕ → K → ℝ} (hf : ∀ p ∈ s, Integrable (f p) (law.weighted p))
    (h0 : ∀ p ∈ s, 0 ≤ f p) : Depth.Apart s fun p => V.chart p (f p) := ⟨fun p hp => (V.chart p).nonneg (hf p hp) (h0 p hp), fun p hp q hq ne => V.chart_inf_eq_zero (hf p hp) (h0 p hp) <|
    (inf_comm ..).trans (V.chart_inf_eq_zero (hf q hq) (h0 q hq) (P.disjoint ne.symm))⟩

end Places

namespace IsPrecurve

variable (h : IsPrecurve V d S) (hL : IsDivisor L) (hD : IsDivisor D) (hD' : IsDivisor D')
  (adm : Admissible d (L + D')) (hj : j ≠ 0)
include h hL hD hD' adm hj

theorem red_le_chart {f : K → ℝ} (hf : Integrable f (law.weighted p))
    (dom : law.Good p → ∀ g, 0 < f g → Dominates (Pt.frob p g ^ j) (f g) D D') :
    (S (L + D)).red (V.chart p f) ≤ (S (L + D')).red (V.chart p f) := by
  by_cases hp : law.Good p
  · exact V.chart_mem (Bundle.Sub.isClosedIdeal_red_le _ _) hf fun a pos A hA lt =>
      h.fermat hp hj pos hA hL hD hD' adm fun g hg => (dom hp g (pos.trans (lt g hg))).mono (lt g hg).le
  · simp [V.chart_of_not_good hp]

theorem red_le_sum_chart {s : Finset ℕ} {f : ℕ → K → ℝ} (hf : ∀ p ∈ s, Integrable (f p) (law.weighted p))
    (h0 : ∀ p ∈ s, 0 ≤ f p) (dom : ∀ p ∈ s, law.Good p → ∀ g, 0 < f p g → Dominates (Pt.frob p g ^ j) (f p g) D D') :
    (S (L + D)).red (∑ p ∈ s, V.chart p (f p)) ≤ (S (L + D')).red (∑ p ∈ s, V.chart p (f p)) := Bundle.Sub.red_le_depth_sum (V.apart_chart hf h0) fun p hp => h.red_le_chart hL hD hD' adm hj (hf p hp) (dom p hp)

theorem red_le_finsum_chart {f : ℕ → K → ℝ} (hf : ∀ p, Integrable (f p) (law.weighted p)) (h0 : ∀ p, 0 ≤ f p)
    (dom : ∀ p, law.Good p → ∀ g, 0 < f p g → Dominates (Pt.frob p g ^ j) (f p g) D D') :
    (S (L + D)).red (∑ᶠ p, V.chart p (f p)) ≤ (S (L + D')).red (∑ᶠ p, V.chart p (f p)) := by
  classical
  rw [finsum_def]
  split_ifs
  · exact h.red_le_sum_chart hL hD hD' adm hj (fun p _ => hf p) (fun p _ => h0 p) fun p _ => dom p
  · simp

end IsPrecurve

variable (V) in
structure Touches (c : ℝ → ℝ) (u θ : ℝ) (N : ℕ) (δ : Λ) : Prop where
  nonneg : 0 ≤ δ
  apart : ∀ p < N, δ ⊓ P p = 0
  red_le_translate : ∀ {E : Bundle Λ} {d} {S : (Pt K → ℝ) → E.Sub}, IsPrecurve V d S → ∀ v {L ψ}, IsDivisor L →
    IsDivisor ψ → (∀ x, ψ x ≤ θ) → LivesNear (u + v) θ ψ → Admissible d (L + ψ) →
    (S (L + base (translate v c))).red (exp v • δ) ≤ (S (L + ψ)).red (exp v • δ)

theorem Touches.red_le {u θ : ℝ} {N : ℕ} {δ : Λ} (t : Touches V c u θ N δ) (h : IsPrecurve V d S) (hL : IsDivisor L)
    (hD : IsDivisor D) (le : ∀ x, D x ≤ θ) (near : LivesNear u θ D) (adm : Admissible d (L + D)) :
    (S (L + base c)).red δ ≤ (S (L + D)).red δ := by
  simpa using t.red_le_translate h 0 hL hD le (by simpa) adm

variable (V)

theorem exists_below_with_room {w : ℝ → ℝ} (hw : Continuous w) (hc : Continuous c) (h0 : 0 ≤ c) (lt : a < ∫ u, w u * c u) :
    ∃ b : ℝ → ℝ, Continuous b ∧ 0 ≤ b ∧ (a < ∫ u, w u * b u) ∧
      ∃ θ > 0, ∀ u s, 0 < b u → |s| ≤ θ → θ + exp θ * b u ≤ c (u + s) := by
  by_cases int : Integrable fun u => w u * c u
  swap
  · exact ⟨0, continuous_const, le_rfl, by simpa [integral_undef int] using lt, 1, one_pos, by simp⟩
  let b (n u : ℝ) := max (min (c u - exp (-n)) (n - |u|)) 0
  have lim : Tendsto (fun n => ∫ u, w u * b n u) atTop (𝓝 (∫ u, w u * c u)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun n => Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun n => .of_forall fun u => ?_)
      int.norm (.of_forall fun u => .const_mul _ ?_)
    · rw [norm_mul, norm_mul, norm_of_nonneg (h0 u), norm_of_nonneg (le_max_right _ 0)]
      exact mul_le_mul_of_nonneg_left (max_le (min_le_of_left_le (sub_le_self _ (exp_pos _).le)) (h0 u)) (norm_nonneg _)
    · have := (tendsto_exp_neg_atTop_nhds_zero.const_sub (c u)).max (tendsto_const_nhds (x := 0))
      rw [sub_zero, max_eq_left (show 0 ≤ c u from h0 u)] at this
      refine this.congr' ((eventually_ge_atTop (c u + |u|)).mono fun n hn => ?_)
      exact congrArg (max · 0) (min_eq_left (by linarith [exp_pos (-n)])).symm
  obtain ⟨n, hn⟩ := (lim.eventually_const_lt lt).exists
  have : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ u ∈ Icc (-n) n, z.1 + exp z.1 * (c u - exp (-n)) < c (u + z.2) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u _ =>
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [exp_pos])
  obtain ⟨θ, pos, room⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 this
  refine ⟨b n, by fun_prop, fun _ => le_max_right _ _, hn, θ, pos, fun u s hu hs => ?_⟩
  have : exp (-n) < c u ∧ |u| < n := by simpa [b] using hu
  grw [show b n u ≤ c u - exp (-n) from max_le (min_le_left _ _) (by linarith)]
  exact (@room (θ, s) (by simpa [abs_of_pos pos]) u (abs_le.1 this.2.le)).le

theorem exists_touches {b : ℝ → ℝ} {θ : ℝ} (hc : BaseCurve.IsDivisor c) (h0 : 0 ≤ b) (hj : j ≠ 0)
    (room : ∀ u s, 0 < b u → |s| ≤ θ → θ + exp θ * b u ≤ c (u + s)) (N : ℕ) : ∀ᶠ X in atTop, ∀ Y u, ∃ δ,
      size δ = ∑ p ∈ Primes.between (exp X) Y, exp (u + min 0 (j * log p)) * b (u + j * log p) * log p ∧
      Touches V c u θ N δ := by
  obtain ⟨M, large⟩ := ((eventually_ge_atTop N).and (Nat.cofinite_eq_atTop ▸ law.bad.eventually_cofinite_notMem)).exists_forall_of_atTop
  filter_upwards [tendsto_exp_atTop.eventually_ge_atTop M] with X hX Y u
  have mem : ∀ p ∈ Primes.between (exp X) Y, p.Prime ∧ N ≤ p ∧ p ∉ law.bad := fun p hp =>
    (Primes.mem_between.1 hp).imp_right fun h => large p (mod_cast hX.trans h.1)
  have nonneg (p : ℕ) : 0 ≤ exp (u + min 0 (j * log p)) * b (u + j * log p) := mul_nonneg (exp_pos _).le (h0 _)
  have apart := (P.apart (Primes.between (exp X) Y)).smul fun p _ => nonneg p
  refine ⟨_, P.size_sum_smul (fun p hp => (mem p hp).1) _, apart.sum_nonneg, fun q hq => ?_,
    fun h v L ψ hL hψ le near adm => ?_⟩
  · refine (inf_comm ..).trans (Depth.inf_sum_eq_zero (P.nonneg q) fun p hp => ?_)
    simpa using Depth.smul_inf_smul_eq_zero (P.disjoint (hq.trans_le (mem p hp).2.1).ne) zero_le_one (nonneg p)
  rw [Finset.smul_sum]
  refine Bundle.Sub.red_le_depth_sum (apart.smul fun _ _ => (exp_pos v).le) fun p hp => ?_
  rw [smul_smul, ← V.chart_const ⟨(mem p hp).1, (mem p hp).2.2⟩]
  refine h.red_le_chart hL (hc.translate v).base hψ adm hj (integrable_const _) fun _ g pos x hx => ?_
  have pos : 0 < b (u + j * log p) := by simpa [exp_pos] using pos
  have near := near x hx.ne'
  refine le_trans (add_le_add (le x) ?_) ((room _ _ pos near).trans_eq (congrArg c (by simp; ring)))
  rw [Pt.freq, Pt.freq, ← exp_monotone.map_min, ← mul_assoc, mul_div_right_comm, ← exp_add, ← exp_sub]
  gcongr
  simp only [Pt.mul_u, Pt.zpow_u, Pt.frob_u]
  grind

theorem exists_touches_atTop (hc : Continuous c) (int : Integrable c) (h0 : 0 ≤ c) (lt : a < Weil.deg c) :
    ∃ θ > 0, ∀ N, ∀ᶠ u in atTop, ∃ δ, a * exp u ≤ size δ ∧ Touches V c u θ N δ := by
  obtain ⟨b, hb, b0, lt, θ, pos, room⟩ := exists_below_with_room (w := 1) (a := a) continuous_const hc h0 (by simpa)
  obtain ⟨R, -, sum⟩ := Primes.hasDensity_one.eventually_exists_sum_deg (.inr hb) b0 (c := a) (by simpa [Weil.deg] using lt)
  refine ⟨θ, pos, fun N => ?_⟩
  filter_upwards [sum, (tendsto_atTop_add_const_right _ (-R) tendsto_id).eventually
    (exists_touches V (j := -1) ⟨h0, int⟩ b0 (by simp) room N)] with u sum touch
  refine (touch (exp (u + R)) u).imp fun δ => .imp_left fun e => ?_
  grw [e, sum, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun p hp => ?_).le
  have : (0 : ℝ) < p := mod_cast (Primes.mem_between.1 hp).1.pos
  simp [log_natCast_nonneg, ← sub_eq_add_neg, exp_sub, exp_log this]; ring

theorem exists_touches_atBot (hc : Continuous c) (int : Integrable c) (h0 : 0 ≤ c) (lt : a < Weil.wt c) :
    ∃ θ > 0, ∀ N, ∀ᶠ u in atBot, ∃ δ, a ≤ size δ ∧ Touches V c u θ N δ := by
  obtain ⟨b, hb, b0, lt, θ, pos, room⟩ := exists_below_with_room continuous_exp hc h0 lt
  obtain ⟨R, -, sum⟩ := Primes.hasDensity_one.eventually_exists_sum_wt (.inr hb) b0 (c := a) (by simpa)
  refine ⟨θ, pos, fun N => ?_⟩
  filter_upwards [sum, (tendsto_atTop_add_const_right _ (-R) tendsto_neg_atBot_atTop).eventually
    (exists_touches V ⟨h0, int⟩ b0 one_ne_zero room N)] with u sum touch
  refine (touch (exp (-u + R)) u).imp fun δ => .imp_left fun e => ?_
  grw [e, sum]
  exact (Finset.sum_congr rfl fun p _ => by simp [log_natCast_nonneg, mul_comm]).le

end FontaineMazurTheory.Cover
