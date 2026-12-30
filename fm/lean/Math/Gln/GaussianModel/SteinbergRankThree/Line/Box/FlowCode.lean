import Gln.GaussianModel.SteinbergRankThree.Line.Box.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.Flow.Congruence
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Main

noncomputable section
namespace SteinbergRankThree.Line.Flowing
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Maass.Legs Maass.Legs.Flowing Maass.Legs.Box Finset Filter Topology MeasureTheory Reduction
open GaussianFoundations.Ideles (Place pnorm flow)
open Maass.Legs.Square (selecting measurableSet_selecting hecke_weight eventually_union)
open Motives.Fields (IsFrob isFrob_pnorm)
open scoped Classical

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] (𝓦 : Wide τ F L) (u : Dial L) {X : Marked F L} {ε : ℝ}

theorem exists_congruent (z : X 0 = ⊤) (o : ∀ b, On u.sitesᶜ (X b)) (e : 0 < ε) : ∃ h > 0, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔭, IsFrob p 𝔭 1 → ∀ s > 0,
    distAt ((h * s * Real.log (pnorm 𝔭)) • 𝓦.div (some 𝔭)) (value 𝓦.toMatrices u X (p * s) 0) (value 𝓦.toMatrices u X s 0) ≤ ε := by
  have H := ExactLines.out 𝓦
  obtain ⟨k, small, k0⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (20 : ℝ)).eventually_le_const e).and (eventually_gt_atTop 0)).exists
  obtain ⟨w, w0, hw⟩ : ∃ w > 0, (3 * (k * (2 * #X.support + 3)) + 4) * (#X.support + 1) = w := ⟨_, by positivity, rfl⟩
  refine ⟨1 / (k * w), by positivity, ((range k).eventually_all.2 fun i _ =>
    eventually_steps H z (mul_one 1) (mul_pos k0 w0) (i * (w * #X.support)) (k * (2 * #X.support + 3))).mono fun p h prime 𝔭 frob s s0 => ?_⟩
  have p0 := prime.pos
  have t : 0 < 1 / (k * w) * s * Real.log (pnorm 𝔭) := mul_pos (by positivity) (Real.log_pos (Ideles.one_lt_pnorm' 𝔭))
  refine (distAt_le_of_steps (g := 1) H z u o (.smul ⟨𝓦.div_nonneg _, 𝓦.divisorDegree_div _ ▸ 𝓦.unit_pos⟩ t) s0 (by positivity) k0 fun i m => ?_).trans small
  obtain n | n := (#X.support).eq_zero_or_pos
  · rw [n, show step 𝓦.toMatrices (conj 1 X) s 0 _ = ⊥ from sSup_eq_bot.2 fun _ ⟨T, _, _, l, _⟩ => (T.width_pos.not_ge (by simpa using l)).elim]
    grw [excess_le_rk₂, (red _).rk_eq]; simp
  replace h := h i m prime 𝔭 frob (1 / (k * w) * s) (by positivity)
  rw [show (k * w : ℕ) * (1 / (k * w) * s) = s by push_cast; field, ← le_div_iff₀' (by positivity)] at h
  refine (excess_mono₃ ((red _).mono (monotone_step _ _ _ (le_of_eq ?_))) ((red _).mono (monotone_step _ _ _ ?_))).trans (h.trans_eq (by push_cast; field))
  · push_cast; field
  grw [show (3 * (k * (2 * #X.support + 3) : ℕ) + 4 : ℝ) * (#X.support + 1) ≤ w * #X.support from mod_cast hw.trans_le (Nat.le_mul_of_pos_right _ n)]
  apply le_of_eq; push_cast; field

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (Z : Flow)

def classes {div : Place F → L.Div} (h : Factors D div) : Classes D Z where
  given := ⋃ 𝔭, selecting D div 𝔭
  cls x := Z.real (Real.log x.1)
  measurableSet := have := countable_place (F := F); .iUnion measurableSet_selecting
  measurable := (Measurable.of_discrete (f := fun p : Nat.Primes => Z.real (Real.log p))).comp measurable_fst
  pos_cls _ := Z.pos_real _
  length := 2 * 1
  heavy := (hecke_weight h one_pos).imp fun c => And.imp_right fun w => by
    obtain ⟨t, -, w⟩ := (atTop_basis.comap _).eventually_iff.1 w
    filter_upwards [eventually_ge_atTop t] with P l
    have := @w ((flow F).real (P + 1)) (by simp; linarith)
    rw [Flow.pos_real, add_sub_cancel_right] at this
    exact this.trans (measure_mono fun x ⟨𝔭, o, _⟩ => Set.mem_iUnion.2 ⟨𝔭, o⟩)

theorem isCode_value (h : Factors D fun 𝔭 => 𝓦.div (some 𝔭)) (z : X 0 = ⊤) (o : ∀ b, On u.sitesᶜ (X b)) :
    (classes Z h).IsCode fun y => value 𝓦.toMatrices u X (Z.exp y) 0 where
  uniformContinuous := (LipschitzWith.of_dist_le_mul (K := 2) fun s t =>
    ((ExactLines.out 𝓦).dist_value_log u (Z.pos s).exp_pos (Z.pos t).exp_pos z o).trans (by simpa using Z.abs_pos_sub_le s t)).uniformContinuous
  cheap _ e := (Legs.Flowing.exists_bdl_near_value_ht_le (ExactLines.out 𝓦) z u o e).imp fun _ k y => k _ (Z.pos y).exp_pos
  crosses ε e := by
    have n : (0 : ℝ) < Module.finrank ℚ F := mod_cast Module.finrank_pos
    obtain ⟨η, pos, lt⟩ := exists_pos_mul_lt e (Real.log 4 * Real.exp (2 * 1))
    obtain ⟨t, pt, k⟩ := exists_congruent 𝓦 u z o (ε := η / Module.finrank ℚ F * ε) (by positivity)
    replace k := (Nat.Primes.coe_nat_injective.tendsto_cofinite.mono_right Nat.cofinite_eq_atTop.le).eventually k
    refine ⟨t, pt, fun y => (eventually_primesIn ((eventually_union h).and k) (2 * 1)).mono fun P k => ?_⟩
    refine (window_le (c := .ofReal η) fun p m => ?_).trans (by rw [← ENNReal.ofReal_mul' pos.le]; exact ENNReal.ofReal_le_ofReal lt.le)
    have p0 := prime_pos p
    have y0 : 0 < Z.exp y := Real.exp_pos _
    refine (measure_mono ?_).trans ((k p m).1 (fun 𝔭 => {v | pnorm 𝔭 = p ∧ Selects D (fun 𝔭 => 𝓦.div (some 𝔭)) p v 𝔭 ∧
      ε ≤ thickDist D (p, v) (t * Z.exp y) (value 𝓦.toMatrices u X (Z.exp y) 0) (value 𝓦.toMatrices u X (Z.exp y / p) 0)}) η fun 𝔭 _ => ?_)
    · rintro v ⟨g, d⟩
      obtain ⟨𝔭, s⟩ := Set.mem_iUnion.1 g
      exact Set.mem_biUnion s.2.mem ⟨s.1, s.2, by simpa [classes, Flow.exp, ← sub_eq_add_neg, Real.exp_sub, Real.exp_log p0] using d.le⟩
    by_cases deg : pnorm 𝔭 = p
    swap; · simp [deg]
    refine (measure_mono fun v => And.right).trans ((h.markov_thickDist _ _ (by positivity) e p 𝔭).trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ e).2 ?_)))
    simpa only [mul_div_cancel₀ _ p0.ne', ← mul_div_assoc t] using (k p m).2 p.2 𝔭 (deg ▸ isFrob_pnorm 𝔭) (Z.exp y / p) (by positivity)

instance : HasFlows where
  out {τ F _ _ L _ _ _ _} Θ 𝓦 u ι X c h := by
    by_cases fac : Factors Θ.primes fun 𝔭 => 𝓦.div (some 𝔭)
    swap; · exact .of_forall fun _ _ t => (fac t.factors).elim
    have code i := isCode_value 𝓦 u (flow F) fac (h i).1 (h i).2
    have large : ∀ Y ∈ Set.range X, ∀ᶠ N in covers Θ, fieldOf (fun y => value 𝓦.toMatrices u Y ((flow F).exp y) 0) ≤ N.2.field :=
      Set.forall_mem_range.2 fun i => eventually_fieldOf_le (code i)
    filter_upwards [(eventually_countable_ball c).2 large] with N le A t
    have mem i := (fieldOf_le.1 (le _ ⟨i, rfl⟩)).2
    refine ⟨fun i s p => by simpa [Flow.exp, Real.exp_log p] using mem i ((flow F).real (Real.log s)), fun z m i s p => ?_⟩
    obtain ⟨w, pos, e⟩ := t.code (code i) (mem i) (.of_forall (Set.subset_iUnion _)) z m
    simpa [Flow.exp, Real.exp_add, Real.exp_log p, pos, mul_comm] using e ((flow F).real (Real.log s))

end SteinbergRankThree.Line.Flowing
