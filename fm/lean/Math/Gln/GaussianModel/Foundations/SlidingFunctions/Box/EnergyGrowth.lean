import Gln.GaussianModel.Foundations.SlidingFunctions.Box.FlagOfValues

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Box
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : Tower D Z} {m y : Z → L.SubspaceFlag}
  {B K a e h t ξ ξ₀ ε η : ℝ} {E : Set Z}

def extra (E : Set Z) (h : ℝ) (ζ : Z) : ℝ := E.indicator (fun _ => h) ζ⁻¹

theorem extra_nonneg (p : 0 < h) (ζ) : 0 ≤ extra E h ζ := indicator_nonneg (fun _ _ => p.le) _

theorem confined_extra (s : E ⊆ unitBand Z ξ) (k : MeasurableSet E) (h) : Confined (extra E h) :=
  ⟨((BddReal.const h).indicator k).comp measurable_inv, |ξ| + 1, fun ζ n => by have := s (mem_of_indicator_ne_zero n); simp [unitBand] at this; grind⟩

theorem integral_extra (k : MeasurableSet E) (h) : ∫ ζ, extra E h ζ = volume.real E * h :=
  (integral_inv_eq_self ..).trans (integral_indicator_const _ k)

variable [Averaging L]

theorem tendsto_sq_total {f : Z → ℝ} (k : Confined f) : Tendsto (fun ξ => ∫ z in unitBand Z ξ, T.total f z ^ 2) atTop (𝓝 ((∫ ζ, f ζ) ^ 2)) := by
  obtain ⟨B, b⟩ := (show BddReal fun z => T.total f z + ∫ ζ, f ζ from .add (by fun_prop) (.const _)).2
  have := (T.tendsto_mean_total k).const_mul B
  generalize ∫ ζ, f ζ = a at *
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun ξ => ?_) (mul_zero B ▸ this))
  rw [← integral_const_mul]
  simpa using (abs_mean_sub (μ := volume.restrict (unitBand Z ξ)) (f := (T.total f · ^ 2)) (by fun_prop) (a ^ 2)).trans
    (mean_mono (g := fun z => B * |T.total f z - a|) (.of_forall fun z => by grw [sq_sub_sq, abs_mul, b]))

theorem mean_rise (M : Marked m) (Y : BddFlags y) (n : ∀ ζ, ‖y ζ‖ ≤ 1) (p : 0 < h) (s : E ⊆ unitBand Z a) (k : MeasurableSet E) (f : ∀ z ∈ E, m z⁻¹ = 0) (t ξ) :
    ∫ z in unitBand Z ξ, ‖T.avg (fun ζ => m ζ + extra E h ζ • y ζ) t z‖ ^ 2 ≤ (∫ z in unitBand Z ξ, ‖T.avg m t z‖ ^ 2) +
      2 * (h * ∫ z in E, ∫ ω, reply T m h t (y z⁻¹) z ω ∂window D 1 (ξ - Z.pos z)) + ∫ z in unitBand Z ξ, T.total (extra E h) z ^ 2 := by
  have c := confined_extra s k h
  have M' := c.marked Y
  have M'' := M.add M'
  have i := (BddReal.const h).indicator k
  let G (z ω) := E.indicator (fun _ => h) z * reply T m h t (y z⁻¹) z ω
  have b : BddReal fun x : Z × _ => G x.1 x.2 := (i.comp measurable_fst).mul (by fun_prop)
  have e (w) : T.resp (fun ζ => extra E h ζ • y ζ) t w (T.avg m t w) = ∫ ω, G (w * (T.θ ω)⁻¹) ω ∂weights D := by
    refine integral_congr_ae (((ae_weights (P := fun ω => 0 < D.ord ω.1 ω.2)).2 (ae_ord_pos D)).mono fun ω o => ?_)
    dsimp only; rw [rampPairing_smul_left _ _ _ (thick_pos o one_pos _) (extra_nonneg p _)]
    simp only [G, extra, reply, mul_inv_rev, inv_inv, inv_mul_cancel_right, Z.pos_mul, Z.pos_inv, T.pos_θ, PrimeDivisors.thick]
    unfold indicator; split_ifs <;> ring_nf
  have r : BddReal fun w => T.resp (fun ζ => extra E h ζ • y ζ) t w (T.avg m t w) := by
    refine .of_le (g := fun w => T.total (fun ζ => ‖extra E h ζ • y ζ‖) w * ‖T.avg m t w‖) (by fun_prop) ?_ fun w => ?_
    · simp only [e]; exact ((b.comp (g := fun x : Z × PrimePlace L => (x.1 * (T.θ x.2)⁻¹, x.2)) (by fun_prop)).1.stronglyMeasurable.integral_prod_right').measurable
    · rw [← T.total_mul_const]; exact norm_integral_le_of_norm_le (G := ℝ) ((T.integrable_total M'.norm w).mul_const _) (.of_forall fun _ => abs_rampPairing_le ..)
  refine (mean_mono (g := fun w => ‖T.avg m t w‖ ^ 2 + 2 * T.resp (fun ζ => extra E h ζ • y ζ) t w (T.avg m t w) + T.total (extra E h) w ^ 2)
    (.of_forall fun w => ?_)).trans_eq ?_
  · linarith [(T.avg_further M M' t w fun ζ => (em (ζ⁻¹ ∈ E)).imp (inv_inv ζ ▸ f _ ·) (by simp +contextual [extra])).2,
      pow_le_pow_left₀ (T.total_nonneg (fun _ => Flag.norm_nonneg _) w) (T.total_mono M'.norm c (fun ζ => by
        rw [Flag.norm_smul _ (extra_nonneg p _)]; exact mul_le_of_le_one_right (extra_nonneg p _) (n ζ)) w) 2]
  · linear; congr 3
    rw [funext e, fubini T.toFrobenius b (a := a) (fun z n _ => by simp [G, mt (@s z) n]), ← integral_const_mul, ← inter_eq_right.2 s, ← setIntegral_indicator k]
    congr 1; ext z; by_cases m : z ∈ E <;> simp [G, m, integral_const_mul]

theorem contains_of_rise [Values T] {k : ℕ} (M : IsMarking B ξ₀ m) (c : ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) (Y : BddFlags y) (n : ∀ ζ, ‖y ζ‖ ≤ 1)
    (o : ∀ ζ, (y ζ).In (Neutral ·)) (p : 0 < h) (f : ∀ z ∈ unitBand Z ξ, m z⁻¹ = 0) (k0 : 0 < k) (small : k * (e / h) + h / 2 / k < ε)
    (rise : ∀ E ⊆ unitBand Z ξ, MeasurableSet E → let m' (ζ) := m ζ + extra E h ζ • y ζ
      (∃ B ξ, IsMarking B ξ m') ∧ energy T m + 2 * (volume.real E * h - e) ≤ energy T m') (t) : Contains T m y h t ξ ε := by
  have := M.marked
  choose V v using fun z => exists_value (T := T) M c (o z⁻¹) p t z
  have b : BddReal fun x : Z × _ => reply T m h t (y x.1⁻¹) x.1 x.2 := by fun_prop
  have lim {φ : ℝ → ℝ} (l : LipschitzWith 1 φ) (z) : Tendsto (fun P => ∫ ω, φ (reply T m h t (y z⁻¹) z ω) ∂window D 1 P) atTop (𝓝 (φ (V z))) := by
    refine (one_mul (φ (V z)) ▸ (tendsto_mass D).mul_const (φ (V z)) :).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun P => ?_) (v z))
    have := (b.comp (measurable_prodMk_left (x := z))).map φ l.continuous
    rw [dist_comm]
    exact (abs_mean_sub this _).trans (mean_mono (.of_forall fun _ => (l.dist_le_mul _ _).trans_eq (one_mul _)) (this.sub (.const _)).abs)
  have b' := b.comp (g := fun x : (ℝ × Z) × PrimePlace L => (x.1.2, x.2)) (by fun_prop)
  have bd {P} (k : Measurable P) := bddReal_window (D := D) (G := fun (x : ℝ × Z) => reply T m h t (y x.2⁻¹) x.2) b' k
  have hV : BddReal V := ⟨measurable_of_tendsto_metrizable' atTop (fun P => (bd measurable_fst).1.comp (measurable_prodMk_left (x := P))) (tendsto_pi_nhds.2 (lim .id)),
    (bd measurable_fst).2.imp fun _ l z => le_of_tendsto' (lim .id z).abs fun P => l (P, z)⟩
  refine (tendsto_mean (F := fun P z => ∫ ω, max (1 - reply T m h t (y z⁻¹) z ω) 0 ∂window D 1 P) (bddReal_window (by fun_prop) measurable_fst)
    (lim (φ := fun x => max (1 - x) 0) ((IsometryEquiv.subLeft (1 : ℝ)).isometry.lipschitzWith.max_const 0))).eventually_le_const
    ((worst_share (f := (1 - V ·)) (by fun_prop) k0 (by positivity) fun E s k => ?_).trans_lt small)
  obtain ⟨⟨_, _, M'⟩, l⟩ := rise E s k
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_of_le _ (Measure.restrict_mono s le_rfl)
  have := le_of_tendsto_of_tendsto' (tendsto_energy' M' t) (((tendsto_energy' M t).add (((tendsto_mean (μ := volume.restrict E) (f := V)
    (F := fun ξ z => ∫ ω, reply T m h t (y z⁻¹) z ω ∂window D 1 (ξ - Z.pos z)) (bd (by fun_prop))
    fun z => (lim .id z).comp (tendsto_atTop_add_const_right _ _ tendsto_id)).const_mul h).const_mul 2)).add (tendsto_sq_total (confined_extra s k h)))
    (mean_rise M.marked Y n p s k (fun z m => f z (s m)) t)
  rw [integral_extra k] at this; linear; rw [measureReal_restrict_apply_univ]; field_simp; linarith

theorem Contains.pair (c : Contains T m y 1 t ξ ε) (M : Marked m) (Y : BddFlags y) (n : ∀ ζ, ‖y ζ‖ ≤ 1) (o : ∀ ζ, (y ζ).In (Neutral ·)) (p : 0 < h)
    (k : ∀ z, ‖T.avg m t z‖ ≤ K) (thin : ∀ᶠ p in cofinite, ∫ z in unitBand Z ξ,
      ∫ v, rampDist v (D.thick h (Z.pos z - t) (p, v)) (T.avg m t z) (T.avg m t (z * T.θ (p, v))) ∂placesOver D p ≤ η) :
    ∫ z in unitBand Z ξ, max (1 - pair (T.avg m t z) (y z⁻¹)) 0 ≤ ε + η + h / 2 * K ^ 2 := by
  refine le_of_forall_pos_le_add fun e e0 => ?_
  obtain ⟨H, hH⟩ := (T.bddReal_height_avg M t).2
  let f (ω) := ∫ z in unitBand Z ξ, max (1 - reply T m 1 t (y z⁻¹) z ω) 0
  suffices ∀ᶠ p in cofinite, ∫ v, -f (p, v) ∂placesOver D p ≤ η + h / 2 * K ^ 2 + e - ∫ z in unitBand Z ξ, max (1 - Flag.pair (T.avg m t z) (y z⁻¹)) 0 by
    have := ge_of_tendsto (b := -ε) ((tendsto_mass D).mul_const _) ((Integers.eventually_primesIn this 1).mp (c.mono fun P c l =>
      le_trans (by rwa [integral_neg, neg_le_neg_iff, ← mean_swap (by fun_prop)]) (window_le (f := (-f ·)) (by fun_prop) l)))
    linarith
  filter_upwards [thin, (Integers.tendsto_log_prime.const_div_atTop (2 * H / h)).eventually_le_const (pow_pos e0 2)] with q thin large
  have q0 := Integers.log_prime_pos q
  rw [integral_neg, ← mean_swap (by fun_prop)]
  suffices ∀ z, max (1 - Flag.pair (T.avg m t z) (y z⁻¹)) 0 ≤ (∫ v, max (1 - reply T m 1 t (y z⁻¹) z (q, v)) 0 ∂placesOver D q) +
      (∫ v, rampDist v (D.thick h (Z.pos z - t) (q, v)) (T.avg m t z) (T.avg m t (z * T.θ (q, v))) ∂placesOver D q) + (h / 2 * K ^ 2 + e) by
    replace := mean_mono (μ := volume.restrict (unitBand Z ξ)) (.of_forall this)
    linear at this; linarith
  intro z
  have typical := integral_rampPairing_le_pair D q (Δ := h * log q * exp (Z.pos z - t)) (by positivity) (T.height_avg_ne_top M t z)
    (z := y z⁻¹) (by simp [height_eq_zero.2 (o _)])
  rw [height_eq_zero.2 (o _), ENNReal.toReal_zero, zero_div, add_zero,
    show ∀ x, 2 * x / (h * log q * exp (Z.pos z - t)) = 2 * (x / exp (Z.pos z - t)) / h / log q by intro; field_simp] at typical
  grw [n, le_of_abs_le (hH z), large, sqrt_sq e0.le] at typical
  have := mean_mono (μ := placesOver D q) (f := fun _ => max (1 - Flag.pair (T.avg m t z) (y z⁻¹)) 0 + Flag.pair (T.avg m t z) (y z⁻¹) - h / 2 * K ^ 2)
    (g := fun v => max (1 - reply T m 1 t (y z⁻¹) z (q, v)) 0 + rampDist v (D.thick h (Z.pos z - t) (q, v)) (T.avg m t z) (T.avg m t (z * T.θ (q, v))) +
      response v (D.thick h (Z.pos z - t) (q, v)) (T.avg m t z) (y z⁻¹)) <| (ae_ord_pos D q).mono fun v v0 => by
    have a := rampPairing_exchange v (y z⁻¹) (T.avg m t (z * T.θ (q, v))) (thick_pos (ω := (q, v)) v0 one_pos (Z.pos z - t)) p
    have b := abs_rampPairing_sub_left v (D.thick h (Z.pos z - t) (q, v)) (T.avg m t z) (T.avg m t (z * T.θ (q, v))) (y z⁻¹) |>.trans
      (mul_le_of_le_one_right (rampDist_nonneg ..) (n _)) |> neg_le_of_abs_le
    have := Flag.norm_nonneg (T.avg m t (z * T.θ (q, v)))
    grw [k, show h * D.thick 1 (Z.pos z - t) (q, v) = D.thick h (Z.pos z - t) (q, v) by unfold PrimeDivisors.thick; ring] at a
    rcases max_choice (1 - Flag.pair (T.avg m t z) (y z⁻¹)) 0 with x | x <;>
      linarith [le_max_left (1 - reply T m 1 t (y z⁻¹) z (q, v)) 0, le_max_right (1 - reply T m 1 t (y z⁻¹) z (q, v)) 0,
        pair_le_rampPairing v (D.thick h (Z.pos z - t) (q, v)) (T.avg m t z) (y z⁻¹), mul_nonneg p.le (sq_nonneg K),
        rampDist_nonneg v (D.thick h (Z.pos z - t) (q, v)) (T.avg m t z) (T.avg m t (z * T.θ (q, v)))]
  linear at this; simp only [PrimeDivisors.thick] at this ⊢; linarith

end GaussianFoundations.SlidingFunctions.Box
