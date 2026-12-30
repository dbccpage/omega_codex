import Gln.GaussianModel.Foundations.Flag.Tails
import Gln.GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions
import Gln.GaussianModel.MaassForms.Variety.Hull.Mixture
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Counting.RandomVariables

namespace Maass.Varieties.Printed.Counting
open GaussianFoundations GaussianFoundations.Galois Lin.Sub MeasureTheory Filter Topology Set Hulls
noncomputable section

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {X Y K : Sys Ω} {N A C : Ω.Sub Unit} {Λ : ℝ}

open Classical in
@[irreducible] def law (k : SubField Ω) (X : Sys Ω) : Measure ℝ :=
  if h : ∃ μ, IsMult μ ∧ ∀ Λ, 0 ≤ Λ → ∫ x, min x Λ ∂μ = X.raw k Λ then h.choose else 0

instance : IsMult (law k X) := by unfold law; split_ifs with h; exacts [h.choose_spec.1, inferInstance]

def mean (k : SubField Ω) (X : Sys Ω) (f : ℝ → ℝ) : ℝ := (∫ x, f x ∂law k X) / X.rank

def prob (k : SubField Ω) (X : Sys Ω) (s : Set ℝ) : ℝ := (law k X).real s / X.rank

theorem law_eq {μ : Measure ℝ} [IsMult μ] (h : ∀ Λ, 0 ≤ Λ → ∫ x, min x Λ ∂μ = X.raw k Λ) : law k X = μ := by
  have e : ∃ μ, IsMult μ ∧ ∀ Λ, 0 ≤ Λ → ∫ x, min x Λ ∂μ = X.raw k Λ := ⟨μ, ‹_›, h⟩
  refine ext_of_min _ _ fun Λ l => ?_
  rw [law, dite_eq_left e, h Λ (by positivity), e.choose_spec.2 Λ (by positivity)]

variable [Complete Ω]

theorem tendsto_minimiser (n : k N) (l : 0 < Λ) (A : Ω.Sub Unit) : Tendsto (minimiser k · N A) (𝓝[<] Λ) (𝓝 (minimiser k Λ N A)) := by
  let Y := ⨅ t : Ioo 0 Λ, minimiser k t N A
  have m := Ioo_mem_nhdsLT l
  have t : Tendsto (minimiser k · N A) (𝓝[<] Λ) (𝓝 Y) := tendsto_iInf_of_eventually
    (fun t => mem_of_superset (Ioo_mem_nhdsLT t.2.2) fun _ h => minimiser_mono n n t.2.1.le h.1.le le_rfl le_rfl)
    (mem_of_superset m fun t h => iInf_le (fun t : Ioo 0 Λ => minimiser k t N A) ⟨t, h⟩)
  have c : Continuous fun p : ℝ × Ω.Sub Unit => exc N p.2 + p.1 * exc p.2 A := by fun_prop
  have y : IsMinimiser k Λ N A Y := isMinimiser_of_le n l.le (k.iInf_mem fun t => (isMinimiser n t.2.1.le A).mem)
    (le_of_tendsto t (mem_of_superset m fun t h => (isMinimiser n h.1.le A).le))
    (le_of_tendsto ((c.tendsto (Λ, Y)).comp ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds t))
      (mem_of_superset m fun t h => (isMinimiser n h.1.le A).eq.ge.trans (unnormalisedHull_mono h.1.le h.2.le le_rfl le_rfl)))
  rwa [← y.le_minimiser.antisymm (le_iInf fun t => minimiser_mono n n t.2.1.le t.2.2.le le_rfl le_rfl)]

theorem law_spec (n : k N) (A : Ω.Sub Unit) : (∀ Λ, 0 ≤ Λ → ∫ x, min x Λ ∂law k (sys N A) = rawHull k Λ N A) ∧
    ∀ Λ, 0 ≤ Λ → (law k (sys N A)).real (Ici Λ) = exc (minimiser k Λ N A) A := by
  let f (t : ℝ) := exc (minimiser k (max t 0) N A) A
  have e {t} (l : 0 ≤ t) : f t = exc (minimiser k t N A) A := by simp [f, l]
  have low {t} (l : t ≤ 1) : f t = exc N A := by simp only [f]; rw [minimiser_of_le_one n (by simp) (by simpa)]
  have bot : Tendsto f atBot (𝓝 (exc N A)) := tendsto_const_nhds.congr' ((eventually_le_atBot 1).mono fun _ l => (low l).symm)
  obtain ⟨μ, _, h⟩ := GaussianFoundations.Flag.exists_tail (F := f) (fun a b l => excess_mono₃ (minimiser_mono n n (by simp) (by gcongr) le_rfl le_rfl) le_rfl)
    (fun t => by
      obtain l | l := le_or_gt t 0
      · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s (h : s ≤ t) => (low (by linarith)).trans (low (by linarith)).symm)
      refine continuousWithinAt_Iio_iff_Iic.1 ?_
      rw [ContinuousWithinAt, e l.le]
      exact (((by fun_prop : Continuous (exc · A)).tendsto _).comp (tendsto_minimiser n l A)).congr'
        (mem_of_superset (Ioo_mem_nhdsLT l) fun s h => (e h.1.le).symm))
    (squeeze_zero' (.of_forall fun _ => exc_nonneg ..) ((eventually_gt_atTop 0).mono fun t l => (le_div_iff₀' l).2
      (e l.le ▸ (isMinimiser n l.le A).mul_share_le.trans (unnormalisedHull_le_rk l.le))) (tendsto_const_nhds.div_atTop tendsto_id)) bot
  have mass : μ.real univ = exc N A := tendsto_nhds_unique
    (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Ici_atBot μ)).congr h) bot
  have one : ∀ᵐ x ∂μ, 1 ≤ x := (measureReal_eq_zero_iff (s := (Ici 1)ᶜ)).1 (by rw [measureReal_compl measurableSet_Ici, mass, h, low le_rfl, sub_self])
  have i {Λ : ℝ} (l : 0 ≤ Λ) : Integrable (fun x => min x Λ) μ := .of_bound (by fun_prop) Λ (one.mono fun x h => by rw [Real.norm_eq_abs]; grind)
  have g {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) : ∫ x, min x b ∂μ ≤ ∫ x, min x a ∂μ + f a * (b - a) := by
    have j := (integrable_const (μ := μ) (b - a)).indicator (measurableSet_Ici (a := a))
    rw [← h, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ici, ← integral_add (i p) j]
    exact integral_mono (i q) ((i p).add j) fun x => by simp only [indicator, mem_Ici]; grind
  have g' {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) : rawHull k b N A ≤ rawHull k a N A + (b - a) * f a := e p ▸ (isMinimiser n p A).tangent q
  have hull (Λ) (l : 0 ≤ Λ) : ∫ x, min x Λ ∂μ = rawHull k Λ N A := by
    have z : ∫ x, min x 0 ∂μ = 0 := integral_eq_zero_of_ae (one.mono fun x h => min_eq_right (by positivity))
    have a := HarderNarasimhanLattice.le_of_increments (f := fun t => ∫ x, min x t ∂μ - rawHull k t N A) (m := fun t => -f t) l
      fun a b p q _ => by linarith [g p (p.trans q), g' (p.trans q) p]
    have b := HarderNarasimhanLattice.le_of_increments (f := fun t => rawHull k t N A - ∫ x, min x t ∂μ) (m := fun t => -f t) l
      fun a b p q _ => by linarith [g' p (p.trans q), g (p.trans q) p]
    linarith [unnormalisedHull_zero (A := A) n]
  have : IsMult μ := by
    refine { one_le := one, integrable := ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (one.mono fun _ => zero_le_one.trans)).2 ?_⟩ }
    refine (le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (f := fun (n : ℕ) x => ENNReal.ofReal (min x n)) (by fun_prop)
      (.of_forall fun x a b l => by dsimp only; gcongr) (.of_forall fun x => tendsto_const_nhds.congr'
        ((tendsto_natCast_atTop_atTop.eventually_ge_atTop x).mono fun n h => by simp only [min_eq_left h]))) fun m => ?_).trans_lt
      (ENNReal.ofReal_lt_top (r := rk N))
    rw [← ofReal_integral_eq_lintegral_ofReal (i m.cast_nonneg) (one.mono fun x h => by dsimp; positivity), hull _ m.cast_nonneg]
    exact ENNReal.ofReal_le_ofReal (unnormalisedHull_le_rk m.cast_nonneg)
  rw [law_eq (μ := μ) (by simpa using hull)]
  exact ⟨hull, fun _ l => (h _).trans (e l)⟩

theorem integral_min_law (x : k X.source) (l : 0 ≤ Λ) : ∫ x, min x Λ ∂law k X = X.raw k Λ := by
  simpa [Sys.raw] using (law_spec x X.kernel).1 Λ l

theorem hull_eq_mean (x : k X.source) (l : 0 ≤ Λ) : X.hull k Λ = mean k X (min · Λ) := by rw [mean, integral_min_law x l, Sys.hull_eq_div]

theorem law_univ (x : k X.source) : (law k X).real univ = X.rank := by
  simpa [integral_min_of_le_one, Sys.raw, unnormalisedHull_of_le_one x, Sys.rank] using integral_min_law x zero_le_one

theorem law_Ici (n : k N) (l : 0 ≤ Λ) (A : Ω.Sub Unit) : (law k (sys N A)).real (Ici Λ) = exc (minimiser k Λ N A) A := (law_spec n A).2 Λ l

theorem lemma_14_2_1 (n : k N) (l : 0 ≤ Λ) (A : Ω.Sub Unit) : exc (minimiser k Λ N A) A / exc N A = prob k (sys N A) (Ici Λ) := by
  rw [prob, law_Ici n l, Sys.rank_sys]

theorem law_Iio (x : k X.source) (Λ : ℝ) : (law k X).real (Iio Λ) = X.rank - (law k X).real (Ici Λ) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, law_univ x]

def Above (k : SubField Ω) (Λ : ℝ) (X : Sys Ω) : Prop := ∀ᵐ x ∂law k X, Λ ≤ x

theorem above_iff (x : k X.source) (l : 0 ≤ Λ) : Above k Λ X ↔ Λ * X.rank ≤ X.raw k Λ := by
  rw [(Sys.raw_le_mul_rank x l).ge_iff_eq, ← integral_min_law x l, ← law_univ x, mul_comm, ← smul_eq_mul, ← integral_const,
    integral_eq_iff_of_ae_le (by fun_prop) (by fun_prop) (.of_forall fun _ => min_le_right ..)]
  simp [Above, EventuallyEq]

theorem above_minimiser {A'} (h : IsMinimiser k Λ N A C) (a : A ≤ A') : Above k Λ (sys C A') :=
  (above_iff (by simpa using h.mem) h.nonneg).2 (by simp [h.unnormalisedHull_self h.nonneg le_rfl a])

theorem Above.le_minimiser (h : Above k Λ (sys C A)) (c : k C) (n : k N) (le : C ≤ N) (l : 0 ≤ Λ) : C ≤ minimiser k Λ N A :=
  le_sup_left.trans ((isMinimiser n l A).sup (isMinimiser_self c l (by simpa using (above_iff (by simpa) l).1 h)) le_rfl le le_rfl).le_minimiser

theorem law_Ici_le (s : K.IsSub k X) (x : k X.source) (l : 0 ≤ Λ) : (law k K).real (Ici Λ) ≤ (law k X).real (Ici Λ) := by
  obtain ⟨C, N, A, c, le, rfl, rfl⟩ := s
  rw [Sys.source_mem_sys] at x
  have m := isMinimiser c l A
  rw [law_Ici c l, law_Ici x l]
  exact excess_mono₃ ((above_minimiser m le_rfl).le_minimiser m.mem x (m.le.trans le) l) le_rfl

theorem lemma_14_2_3 (s : K.IsSub k X) (x : k X.source) (l : 0 ≤ Λ) (p : 0 < K.rank) : K.rank / X.rank * prob k K (Ici Λ) ≤ prob k X (Ici Λ) := by
  rw [prob, mul_comm, div_mul_div_cancel₀ p.ne']
  exact div_le_div_of_nonneg_right (law_Ici_le s x l) X.rank_nonneg

theorem law_eq_sum {α : Type*} {s : Finset α} {Y : α → Sys Ω} {c : α → ℝ} (y : ∀ a ∈ s, k (Y a).source) (p : ∀ a ∈ s, 0 ≤ c a)
    (h : ∀ Λ, 0 ≤ Λ → X.raw k Λ = ∑ a ∈ s, c a * (Y a).raw k Λ) : law k X = ∑ a ∈ s, ENNReal.ofReal (c a) • law k (Y a) := by
  refine law_eq fun Λ l => ?_
  rw [h Λ l, integral_finsetSum_measure fun _ _ => integrable_min ..]
  exact Finset.sum_congr rfl fun a m => by simp [integral_min_law (y a m) l, p a m]

theorem law_mul_const (r : k.Rich) (x : k X.source) (c : k C) : law k (X * sys C ⊥) = ENNReal.ofReal (rk C) • law k X := by
  simpa using law_eq_sum (X := X * sys C ⊥) (s := {()}) (fun _ _ => x) (fun _ _ => rk_nonneg C) fun Λ l => by
    simp [Sys.unnormalizedHull_mul_const (Y := sys C ⊥) r x (by simpa) (by simp) l, mul_comm]

theorem law_mix {α : Type*} [Fintype α] {Y : α → Sys Ω} {p : α → ℝ} (h : X.IsMix k p Y) (r : k.Rich) (y : ∀ a, k (Y a).source) (z : 0 < X.rank) :
    law k X = ∑ a, ENNReal.ofReal (X.rank * p a / (Y a).rank) • law k (Y a) :=
  law_eq_sum (fun a _ => y a) (fun a _ => div_nonneg (mul_nonneg z.le (h.nonneg z a)) (Y a).rank_nonneg) fun Λ l => by
    have := h.hull r y z l
    simp only [Sys.hull_eq_div, div_eq_iff z.ne', Finset.sum_mul] at this
    exact this.trans (Finset.sum_congr rfl fun _ _ => by ring)

theorem H4 (r : k.Rich) (s : k.Swaps F) (x : X.Over k F) (y : Y.Over k F) (l : 0 ≤ Λ) : X.hull k Λ ≤ (X * Y).hull k Λ := by
  simpa using ((Sys.incl_mul r s X y).covers r x (x.mul y)).hull_le l

theorem Above.mul (h : Above k Λ X) (r : k.Rich) (x : k X.source) (y : k Y.source) (l : 0 ≤ Λ) : Above k Λ (X * Y) := by
  rw [above_iff (Sys.source_mem_mul x y) l, Sys.rank_mul, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ((above_iff x l).1 h) Y.rank_nonneg).trans (Sys.unnormalizedHull_le_mul r x y l)

theorem prob_le_mul (r : k.Rich) (x : k X.source) (y : Y.Over k F) (l : 0 ≤ Λ) : prob k X (Ici Λ) ≤ prob k (X * Y) (Ici Λ) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have n : k N := by simpa using x
  have m := isMinimiser n l A
  have s := Sys.isSub_sys m.mem m.le A
  have a := law_Ici_le (s.mul_right y.1) (Sys.source_mem_mul x y.1) l
  rw [measureReal_congr (s := Ici Λ) (t := univ) (eventuallyEqSet_univ.2 ((above_minimiser m le_rfl).mul r s.source y.1 l)), law_univ (s.mul_right y.1).source,
    Sys.rank_mul, Sys.rank_sys] at a
  rw [prob, prob, law_Ici n l, Sys.rank_mul, ← mul_div_mul_right _ _ y.3.ne']
  exact div_le_div_of_nonneg_right a (mul_nonneg (Sys.rank_nonneg _) y.3.le)

end
end Maass.Varieties.Printed.Counting
