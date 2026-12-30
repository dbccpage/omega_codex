import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.Hecke.Equidistribution
import Gln.GaussianModel.Foundations.Ideles.Main
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.PlacesOverPrimes

noncomputable section
namespace Maass.Legs.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place pnorm primeClass flow toFlow)

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {D : PrimeDivisors L Nat.Primes} {div : Place F → L.Div} {A : Cl F → L.Sub Unit} {r ε : ℝ}

structure IsThetaCode (div : Place F → L.Div) (A : Cl F → L.Sub Unit) : Prop where
  near : ∀ ε > 0, ∃ O ∈ 𝓝 (1 : Cl F), ∀ c, ∀ u ∈ O, dist (A (c * u)) (A c) ≤ ε
  cheap : ∀ ε > 0, ∃ C, ∀ c, ∃ X, Bdl X ∧ dist X (A c) ≤ ε ∧ ht X ≤ C * Real.exp (Ideles.pos c)
  congruent : ∀ ε > 0, ∃ h > 0, ∀ᶠ 𝔭 in cofinite, ∀ (c) (j : ℕ),
    distAt ((h * Real.exp (Ideles.pos c) * Real.log (pnorm 𝔭)) • div 𝔭) (A (c * primeClass 𝔭 ^ j)) (A c) ≤ ε

theorem IsThetaCode.uniformContinuous (a : IsThetaCode div A) : UniformContinuous fun z => A ((toFlow F).symm z) :=
  Metric.uniformContinuous_iff.2 fun ε e => by
    obtain ⟨O, o, h⟩ := a.near _ (half_pos e)
    obtain ⟨δ, p, s⟩ := Metric.mem_nhds_iff.1 (show (toFlow F).symm ⁻¹' O ∈ 𝓝 (1 : flow F) from (map_continuous (toFlow F).symm).tendsto' 1 1 (map_one _) o)
    refine ⟨δ, p, fun {x y} d => lt_of_le_of_lt ?_ (half_lt_self e)⟩
    simpa using h ((toFlow F).symm y) ((toFlow F).symm (y⁻¹ * x)) (@s (y⁻¹ * x) (by rwa [Metric.mem_ball, ← dist_mul_left y, mul_inv_cancel_left, mul_one]))

theorem IsThetaCode.continuous (a : IsThetaCode div A) : Continuous A := a.uniformContinuous.continuous.comp (map_continuous (toFlow F))

theorem hecke_sum (p : 0 < r) : ∃ c > 0, ∀ᶠ z in comap (flow F).pos atTop, ∃ T : Finset (Ideles.DegOne F),
    (∀ v ∈ T, dist (toFlow F (primeClass v.1)) z < r) ∧ c ≤ ∑ v ∈ T, Real.log (pnorm v.1) / pnorm v.1 := by
  classical
  obtain ⟨f, one, zero, k, bd⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : flow F)))
    (Metric.isOpen_ball (x := 1) (ε := r)).isClosed_compl (by simpa using p)
  have I : 0 < ∫ u, f u := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero k (fun u => (bd u).1) (x := 1) (by simp [one rfl])
  refine ⟨_, half_pos I, ((HeckeCharacters₂.tendsto_flow (Ideles.onto F) f f.continuous k).eventually_const_lt (half_lt_self I)).mono fun z big => ?_⟩
  by_contra! h
  refine big.not_ge (tsum_le_of_sum_le' (half_pos I).le fun T => le_trans ?_
    (h (T.filter fun v => dist (toFlow F (primeClass v.1)) z < r) fun _ m => (Finset.mem_filter.1 m).2).le)
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with d
  · exact mul_le_of_le_one_right (weight_pos ⟨_, v.2⟩).le (bd _).2
  · rw [zero (by rwa [Set.mem_compl_iff, Metric.mem_ball, ← dist_mul_right _ _ z, inv_mul_cancel_right, one_mul, Ideles.onto_map]), Pi.zero_apply, mul_zero]

variable [Sheaves L] [Places L]

variable (D div) in
def selecting (𝔭 : Place F) : Set (PrimePlace L) := {x | pnorm 𝔭 = x.1 ∧ Selects D div x.1 x.2 𝔭}

theorem measurableSet_selecting (𝔭) : MeasurableSet (selecting D div 𝔭) :=
  measurableSet_setOfPred.2 <| measurable_from_prod_countable_right fun p =>
    (measurable_const (a := pnorm 𝔭 = p.1)).and (measurableSet_setOfPred.1 (measurableSet_selects (D := D) (div := div) (p := p) (𝔭 := 𝔭)))

variable (h : Factors D div)
include h

theorem hecke_weight (p : 0 < r) : ∃ c > 0, ∀ᶠ z in comap (flow F).pos atTop,
    c ≤ window D (2 * r) ((flow F).pos z - r) {x | ∃ 𝔭, x ∈ selecting D div 𝔭 ∧ dist (toFlow F (primeClass 𝔭)) z < r} := by
  have n : (0 : ℝ) < Module.finrank ℚ F := mod_cast Module.finrank_pos
  obtain ⟨c, pos, big⟩ := hecke_sum (F := F) p
  refine ⟨_, ENNReal.ofReal_pos.2 (div_pos pos n), ?_⟩
  filter_upwards [big, (tendsto_atTop_add_const_right _ (-r) tendsto_comap).eventually (eventually_primesIn h.placesOver_selects (2 * r))] with z ⟨T, d, big⟩ mass
  refine le_trans ?_ (measure_mono (s := ⋃ v ∈ T, selecting D div v.1) (Set.iUnion₂_subset fun v m x o => ⟨v.1, o, d v m⟩))
  rw [measure_biUnion_finset (fun v _ w _ ne => Set.disjoint_left.2 fun x a b => ne (Subtype.ext (a.2.unique b.2))) fun v _ => measurableSet_selecting _]
  refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right big n.le)).trans ?_
  rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun v _ => by positivity]
  refine Finset.sum_le_sum fun v i => ?_
  obtain ⟨q, e⟩ : ∃ q : Nat.Primes, pnorm v.1 = q := ⟨⟨_, v.2⟩, rfl⟩
  have m : q ∈ primesIn (2 * r) ((flow F).pos z - r) := by
    have := abs_lt.1 (((flow F).abs_pos_sub_le ..).trans_lt (d v i))
    rw [Ideles.pos_toFlow, Ideles.pos_primeClass, e] at this
    exact mem_primesIn.2 ⟨by linarith, by linarith⟩
  rw [window_apply]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) m)
  rw [show {w | (q, w) ∈ selecting D div v.1} = {w | Selects D div q w v.1} from Set.ext fun _ => and_iff_right e, mass q m v.1 (mem_primesAbove_of_eq e),
    ← ENNReal.ofReal_mul (weight_pos q).le, e, Real.logb_self_eq_one (mod_cast q.2.one_lt), mul_one_div]

theorem hecke {Q : PrimePlace L → Prop} (q : ∀ᶠ x in most D, Q x) (p : 0 < r) :
    ∀ᶠ z in comap (flow F).pos atTop, ∃ x 𝔭, Q x ∧ x ∈ selecting D div 𝔭 ∧ dist (toFlow F (primeClass 𝔭)) z < r := by
  obtain ⟨c, pos, w⟩ := hecke_weight h p
  filter_upwards [w, (tendsto_atTop_add_const_right _ (-r) tendsto_comap).eventually ((most_iff.2 q (2 * r)).eventually_lt_const pos)] with z a b
  contrapose! b
  exact a.trans (measure_mono fun x ⟨𝔭, o, d⟩ k => (b x 𝔭 k o).not_gt d)

theorem eventually_union : ∀ᶠ p in cofinite, ∀ (S : Place F → Set L.Place) (a : ℝ), (∀ 𝔭 ∈ primesAbove F p, placesOver D p (S 𝔭) ≤ .ofReal (a / Module.finrank ℚ F)) →
    placesOver D p (⋃ 𝔭 ∈ primesAbove F p, S 𝔭) ≤ .ofReal a := h.sum_logb.mono fun p e S a k => by
  have n : (0 : ℝ) < Module.finrank ℚ F := mod_cast Module.finrank_pos
  have c : (primesAbove F p).card ≤ Module.finrank ℚ F := by
    simpa using (Finset.card_nsmul_le_sum _ _ _ fun 𝔭 m => (logb_pnorm_mem (p := p) (𝔭 := 𝔭) m).1).trans e.le
  grw [measure_biUnion_finset_le, Finset.sum_le_card_nsmul _ _ _ k, nsmul_eq_mul, c, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n.le, mul_div_cancel₀ _ n.ne']

theorem IsThetaCode.likely (a : IsThetaCode div A) (c) (e : 0 < ε) :
    ∀ᶠ x in likely D, ∀ 𝔭, Selects D div x.1 x.2 𝔭 → dist (val x.2 (A (c * primeClass 𝔭))) (val x.2 (A c)) < ε := by
  have n : (0 : ℝ) < Module.finrank ℚ F := mod_cast Module.finrank_pos
  refine likely_iff.2 (ENNReal.tendsto_nhds_zero.2 fun b pb => ?_)
  obtain ⟨η, -, pos, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 pb
  replace pos := ENNReal.ofReal_pos.1 pos
  obtain ⟨t, pt, k⟩ := a.congruent (η / Module.finrank ℚ F * ε) (by positivity)
  filter_upwards [eventually_union h, eventually_primesAbove.2 k] with p u k
  refine (measure_mono fun v m => ?_).trans ((u _ η fun 𝔭 m => (h.markov_val _ _ (by positivity) e p 𝔭).trans
    (ENNReal.ofReal_le_ofReal ((div_le_iff₀ e).2 (k 𝔭 m c 1)))).trans lt.le)
  simp only [Set.mem_ofPred_eq, not_forall, not_lt] at m
  obtain ⟨𝔭, s, d⟩ := m
  exact Set.mem_biUnion s.mem ⟨s, by simpa using d⟩

theorem exists_classes : ∃ θ : Classes D (flow F), (∀ 𝔭, ∀ x ∈ selecting D div 𝔭, x ∈ θ.given ∧ θ.cls x = toFlow F (primeClass 𝔭)) ∧
    ∀ A, IsThetaCode div A → θ.IsCode fun z => A ((toFlow F).symm z) := by
  classical
  have := countable_place (F := F)
  have n : (0 : ℝ) < Module.finrank ℚ F := mod_cast Module.finrank_pos
  obtain ⟨c, pc, w⟩ := hecke_weight h one_pos
  have : Nonempty (Place F) := ((hecke h (Q := fun _ => True) (by simp) one_pos).filter_mono
    (tendsto_comap_iff.2 (by simpa [Function.comp_def] using! tendsto_id) : Tendsto (flow F).real atTop _)).exists.elim fun _ ⟨_, 𝔭, _⟩ => ⟨𝔭⟩
  obtain ⟨f, mf, ef⟩ := exists_measurable_piecewise (selecting D div) measurableSet_selecting (fun 𝔭 _ => toFlow F (primeClass 𝔭)) (fun _ => measurable_const)
    fun _ _ ne _ m => (ne (m.1.2.unique m.2.2)).elim
  have m := MeasurableSet.iUnion (measurableSet_selecting (D := D) (div := div))
  let cls := (⋃ 𝔭, selecting D div 𝔭).piecewise f fun x => (flow F).real (Real.log x.1)
  have eq 𝔭 x (o : x ∈ selecting D div 𝔭) : cls x = toFlow F (primeClass 𝔭) := (ite_eq_left (Set.mem_iUnion.2 ⟨𝔭, o⟩)).trans (ef 𝔭 o)
  refine ⟨⟨_, cls, m, mf.piecewise m (measurable_from_prod_countable_right fun p => measurable_const (a := (flow F).real (Real.log p.1))), fun x => ?_, 2 * 1, c, pc, ?_⟩,
    fun 𝔭 x o => ⟨Set.mem_iUnion.2 ⟨𝔭, o⟩, eq 𝔭 x o⟩, fun A a => ⟨a.uniformContinuous, fun ε e => (a.cheap ε e).imp fun C k z => k _, fun ε e => ?_⟩⟩
  · by_cases k : x ∈ ⋃ 𝔭, selecting D div 𝔭
    · obtain ⟨𝔭, o⟩ := Set.mem_iUnion.1 k; simp [eq 𝔭 x o, ← o.1]
    · simp only [cls, Set.piecewise_eq_of_notMem _ _ _ k, Flow.pos_real]
  · obtain ⟨t, -, w⟩ := (atTop_basis.comap _).eventually_iff.1 w
    filter_upwards [eventually_ge_atTop t] with P l
    have := @w ((flow F).real (P + 1)) (by simp; linarith)
    rw [Flow.pos_real, add_sub_cancel_right] at this
    exact this.trans (measure_mono fun x ⟨𝔭, o, _⟩ => Set.mem_iUnion.2 ⟨𝔭, o⟩)
  obtain ⟨η, pos, lt⟩ := exists_pos_mul_lt e (Real.log 4 * Real.exp (2 * 1))
  obtain ⟨t, pt, k⟩ := a.congruent (η / Module.finrank ℚ F * ε) (by positivity)
  refine ⟨t, pt, (toFlow F).surjective.forall.2 fun z => (eventually_primesIn ((eventually_union h).and (eventually_primesAbove.2 k)) (2 * 1)).mono fun P k => ?_⟩
  refine (window_le (c := .ofReal η) fun p m => ?_).trans (by rw [← ENNReal.ofReal_mul' pos.le]; exact ENNReal.ofReal_le_ofReal lt.le)
  refine (measure_mono ?_).trans ((k p m).1 (fun 𝔭 => {v | pnorm 𝔭 = p ∧ Selects D div p v 𝔭 ∧
    ε ≤ thickDist D (p, v) (t * Real.exp (Ideles.pos z)) (A z) (A (z * (primeClass 𝔭)⁻¹))}) η fun 𝔭 above => ?_)
  · rintro v ⟨g, d⟩
    obtain ⟨𝔭, o⟩ := Set.mem_iUnion.1 g
    simp only [eq 𝔭 _ o] at d
    exact Set.mem_biUnion o.2.mem ⟨o.1, o.2, d.le⟩
  by_cases deg : pnorm 𝔭 = p
  swap; · simp [deg]
  refine (measure_mono fun v => And.right).trans ((h.markov_thickDist _ _ (by positivity) e p 𝔭).trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ e).2 ?_)))
  simpa [deg, Real.exp_add, Real.exp_neg, Real.exp_log (prime_pos p), div_eq_mul_inv, mul_assoc] using (k p m).2 𝔭 above (z * (primeClass 𝔭)⁻¹) 1

end Maass.Legs.Square
