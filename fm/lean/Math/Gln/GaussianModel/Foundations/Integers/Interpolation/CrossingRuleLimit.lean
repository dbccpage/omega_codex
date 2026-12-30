import Gln.GaussianModel.Foundations.Integers.Basic
import Gln.GaussianModel.Foundations.Integers.LocalDistance
import Gln.GaussianModel.Foundations.Integers.PrimeIntervals
import Gln.GaussianModel.Foundations.CodesAndCurves.RichnessLimit
import Gln.GaussianModel.Foundations.CodesAndCurves.PurePlaces
import Gln.GaussianModel.Foundations.Limit.Extensions
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Primes

noncomputable section
namespace GaussianFoundations.Integers.Interpolation
open Filter Topology MeasureTheory Places Probe Set
variable {L L₁ L' : Lin} [World L] [World L₁] [World L'] {V : L.Div} {h : ℝ}

def common (h : ℝ) (V : L.Div) (X Y : L.Sub Unit) : ℝ := (ddeg V * (rk X + rk Y) - lenDist (h • V) X Y / h) / 2

theorem common_sum {α : Type} (D : PrimeDivisors L α) (o : 0 ≤ h) {w : α → ℝ} (p : ∀ a, 0 ≤ w a) (s : Finset α) (X Y) :
    common h (∑ a ∈ s, w a • D.div a) X Y = ∑ a ∈ s, common h (w a • D.div a) X Y := by
  simp only [common, lenDist, Finset.smul_sum, smul_smul, map_sum, map_smul, D.divisorDegree_div, smul_eq_mul, mul_one]
  simp only [Reduction.mul_distAt_primes D fun a _ => mul_nonneg o (p a), ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]

def windowDiv (D : PrimeDivisors L Nat.Primes) (ℓ P : ℝ) : L.Div := ∑ p ∈ primesIn ℓ P, (Real.log p / p) • D.div p

theorem sum_primes_nonneg (D : PrimeDivisors L Nat.Primes) (s : Finset Nat.Primes) : 0 ≤ ∑ p ∈ s, (Real.log p / p) • D.div p :=
  Finset.sum_nonneg fun p _ => smul_nonneg (weight_pos p).le (D.div_nonneg p)

theorem exists_div_le {𝒰} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L₁) {D ℓ} {P : ℕ → ℝ} {V : ℕ → L.Div} (p : ∀ n, 0 ≤ V n)
    (l : ∀ n, V n ≤ windowDiv D ℓ (P n)) : ∃ V' ≥ 0, ∀ n, Λ.term n V' = V n := by
  obtain ⟨V', e⟩ := Λ.exists_div V (C := Real.log 4 * Real.exp ℓ) (.of_forall fun n => by
    rw [abs_of_nonneg (p n), div_one]
    exact (divisor_degree_mono (l n)).trans (by simpa [windowDiv, D.divisorDegree_div] using sum_primesIn_le ℓ (P n)))
  exact ⟨V', Λ.div_nonneg_iff.2 fun n => e n ▸ p n, e⟩

variable [Sheaves L] [Places L] [Sheaves L'] [Places L']

theorem common_eq (o : 0 < h) (p : 0 ≤ V) (X Y) : common h V X Y = ∫ v, order V v * ((rk X + rk Y - locDist v (h * order V v) X Y) / 2) := by
  simp only [← mul_div_assoc, integral_div, mul_sub]
  rw [integral_sub ((integrable_order V).mul_const _) (integrable_locDist X Y (integrable_order V) ((measurable_order V).const_mul h)),
    integral_locDist_mul X Y p o, integral_mul_const, integral_order p]
  simp [common, lenDist, mul_assoc, o.ne']

theorem locDist_le_rk (v a) (X Y : L.Sub Unit) : 0 ≤ (rk X + rk Y - locDist v a X Y) / 2 := by
  linarith [locDist_le v a X Y, dist_eq_excess_add_excess X Y, excess_le_rk₂ X Y, excess_le_rk₂ Y X]

theorem common_le (o : 0 < h) (p : 0 ≤ V) {X Y} {f : L.Place → ℝ} (i : Integrable fun v => order V v * f v) (l : ∀ v, rk (val v X ⊓ val v Y) ≤ f v) :
    common h V X Y ≤ ∫ v, order V v * f v := by
  rw [common_eq o p]
  refine integral_mono_of_nonneg (.of_forall fun v => mul_nonneg (order_nonneg ..) (locDist_le_rk ..)) i
    (.of_forall fun v => mul_le_mul_of_nonneg_left ?_ (order_nonneg ..))
  have := le_locDist v (h * order V v) X Y
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq] at this
  linarith [l v]

theorem le_common (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes) (o : 0 < h) {X Y} {S : Set L.Place} {a : ℝ} (pos : 0 ≤ a)
    (l : ∀ v ∈ S, a ≤ (rk X + rk Y - thickDist D (p, v) h X Y) / 2) :
    a * (Real.log p / p * (placesOver D p).real S) ≤ common h ((Real.log p / p) • D.div p) X Y := by
  have w := weight_pos p
  simp only [thickDist, ← mul_assoc] at l
  generalize Real.log p / p = t at *
  have : common h (t • D.div p) X Y = t * common (h * t) (D.div p) X Y := by simp only [common, smul_smul, map_smul, smul_eq_mul]; field_simp
  rw [this, mul_left_comm, common_eq (mul_pos o w) (D.div_nonneg p), ← integral_placesOver]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (measureReal_mono l) pos).trans
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun v => locDist_le_rk ..) (((integrable_const _).sub ?_).div_const _) a)) w.le
  exact .of_mem_Icc 0 (dist X Y) (measurable_locDist X Y measurable_id ((measurable_order _).const_mul _)).aemeasurable
    (.of_forall fun v => ⟨locDist_nonneg .., locDist_le ..⟩)

variable {D : PrimeDivisors L Nat.Primes} {θ : Classes D .line} {A : Flow.line → L.Sub Unit} {r c : ℝ}

theorem exists_cells_common (code : θ.IsCode A) (rank : ∀ z, rk (A z) = r) (pos : 0 < r)
    (heavy : ∀ᶠ P in atTop, c ≤ (window D θ.length P).real θ.given) {a : ℝ} (l : a < r * c) :
    ∃ h > 0, ∃ (s : Finset (Metric.closedBall (1 : Flow.line) |θ.length|)) (V : _ → ℝ → L.Div),
      (∀ τ P, V τ P ∈ Icc 0 (windowDiv D θ.length P)) ∧ (∀ P, ∑ τ ∈ s, V τ P = windowDiv D θ.length P) ∧
      ∀ᶠ P in atTop, a ≤ ∑ τ ∈ s, common h (V τ P) (A 1) (A (τ.1 * Flow.line.real (-P))) := by
  classical
  obtain ⟨ε, e, small, l⟩ : ∃ ε > 0, ε < r ∧ a < (r - ε) * (c - ε) :=
    ((eventually_lt_nhds pos).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  obtain ⟨h, o, cross⟩ := code.crosses ε e
  obtain ⟨δ, d, cont⟩ := Metric.uniformContinuous_iff.1 code.uniformContinuous ε e
  obtain ⟨s, cover⟩ := (isCompact_closedBall (1 : Flow.line) |θ.length|).elim_nhds_subcover' (fun z _ => Metric.ball z δ) fun z _ => Metric.ball_mem_nhds z d
  have : Nonempty (Metric.closedBall (1 : Flow.line) |θ.length|) := ⟨1, by simp⟩
  have cell P p (m : p ∈ primesIn θ.length P) : ∃ τ ∈ s, dist (Flow.line.real (P - Real.log p)) τ.1 < δ := by
    simp only [mem_primesIn, mem_Ico] at m
    obtain ⟨τ, m, l⟩ := mem_iUnion₂.1 (@cover (Flow.line.real (P - Real.log p)) (by simp [Flow.line.dist_eq]; grind))
    exact ⟨τ, m, l⟩
  choose! q mem near using cell
  refine ⟨h, o, s, fun τ P => ∑ p ∈ primesIn θ.length P with q P p = τ, (Real.log p / p) • D.div p, fun τ P => ⟨sum_primes_nonneg _ _,
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun p _ _ => by simpa using sum_primes_nonneg D {p}⟩,
    fun P => Finset.sum_fiberwise_of_maps_to (mem P) _, ?_⟩
  filter_upwards [heavy, cross 1] with P heavy cross
  simp only [Flow.exp_one, mul_one, one_mul] at cross
  set B := {x ∈ θ.given | ε < thickDist D x h (A 1) (A (θ.cls x)⁻¹)}
  have good : c - ε ≤ (window D θ.length P).real (θ.given \ B) :=
    (sub_le_sub heavy (ENNReal.toReal_le_of_le_ofReal e.le cross)).trans (le_measureReal_sdiff ..)
  refine (l.le.trans (mul_le_mul_of_nonneg_left good (sub_pos.2 small).le)).trans ?_
  rw [measureReal_def, window_apply, ENNReal.toReal_sum fun _ _ => by finiteness, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (mem P)]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [common_sum D o.le fun p => (weight_pos p).le]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨m, rfl⟩ := Finset.mem_filter.1 hp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (weight_pos p).le]
  refine le_common D p o (sub_pos.2 small).le fun v k => ?_
  have h1 := not_lt.1 fun l => k.2 ⟨k.1, l⟩
  have h2 := @cont (θ.cls (p, v))⁻¹ (q P p * Flow.line.real (-P)) (lt_of_eq_of_lt (by simp [Flow.line.dist_eq, θ.pos_cls]; ring_nf) (near P p m))
  have h3 := locDist_le_add v (h * (Real.log p / p * order (D.div p) v)) (A 1) (A (q P p * Flow.line.real (-P))) (A 1) (A (θ.cls (p, v))⁻¹)
  rw [dist_self, dist_comm] at h3
  simp only [rank, thickDist] at h1 ⊢
  linarith

theorem mean_le (code : θ.IsCode A) (rank : ∀ z, rk (A z) = r) (pos : 0 < r) (heavy : ∀ᶠ P in atTop, c ≤ (window D θ.length P).real θ.given)
    {𝒰} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L₁) (φ : Ext L₁ L') {P : ℕ → ℝ} (far : Tendsto P 𝒰 atTop) {V X} {Y : Flow.line → _}
    (hV : ∀ n, Λ.term n V = windowDiv D θ.length (P n)) (hX : Λ.To (fun _ => A 1) X) (hY : ∀ σ, Λ.To (fun n => A (σ * Flow.line.real (-P n))) (Y σ))
    {f : L'.Place → ℝ} (m : Measurable f) (b : ∀ v, |f v| ≤ 1)
    (l : ∀ v, ∀ σ ∈ Metric.closedBall 1 |θ.length|, rk (val v (φ X) ⊓ val v (φ (Y σ))) ≤ f v) : r * c ≤ ∫ v, order (φ.div V) v * f v := by
  refine le_of_forall_lt_imp_le_of_dense fun a lt => ?_
  obtain ⟨h, o, s, W, mem, sum, large⟩ := exists_cells_common code rank pos heavy lt
  choose U p e using fun τ => exists_div_le Λ (fun n => (mem τ (P n)).1) fun n => (mem τ (P n)).2
  obtain rfl : V = ∑ τ ∈ s, U τ := Λ.div_ext (by simp [hV, e, sum])
  have i (V : L'.Div) := (integrable_order V).mul_bdd m.aestronglyMeasurable (.of_forall b)
  rw [map_sum, integral_congr_ae (g := fun v => ∑ τ ∈ s, order (φ.div (U τ)) v * f v)
    ((ae_order_sum s fun τ => φ.div_nonneg (p τ)).mono fun v e => by simp only [e, Finset.sum_mul]), integral_finsetSum _ fun _ _ => i _]
  refine le_trans (b := ∑ τ ∈ s, common h (U τ) X (Y τ)) (ge_of_tendsto (tendsto_finsetSum _ fun τ _ => ?_) (far.eventually large))
    (Finset.sum_le_sum fun τ _ => ?_)
  · simpa [common, e] using (((Λ.tendsto_divisorDegree (U τ)).mul (hX.tendsto_rk.add (hY τ).tendsto_rk)).sub
      ((tendsto_lenDist Λ hX (hY τ) (smul_nonneg o.le (p τ))).div_const h)).div_const 2
  · simpa only [common, lenDist, ← map_smul φ.div, φ.divisorDegree_div, φ.distAt_eq, φ.rk_eq] using common_le o (φ.div_nonneg (p τ)) (i _) (l · τ τ.2)

end GaussianFoundations.Integers.Interpolation
