import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Measurable
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Limits
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Basic

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Filter Topology Real
open Motives.Averages (gain)
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}

theorem dist_le {w s m m'} (h : Loaded w s m) (k : BddFlags m') : dist (average D w s m) (average D w s m') ≤ ∫ ω, dist (m ω) (m' ω) ∂loads D w := by
  simp only [RampLaws.dist_eq_excess]
  rw [integral_add (bddReal_excess h.marks k (.const 0)).integrable (bddReal_excess k h.marks (.const 0)).integrable]
  simpa using add_le_add (excess_le D h k (.const 0)) (excess_le D (h.of_marks k) h.marks (.const 0))

theorem frobenius (T : Frobenius D Z) : T.Calculus where
  avg_eq h t z := avg_eq T h t z
  sqMeasurable_avg := sqMeasurable_avg T
  avg_smul := avg_smul T
  d2_avg_le := d2_avg_le T
  d2_avg_move := d2_avg_move T
  lintegral_avg_le := lintegral_avg_le T
  momentLE_avg := momentLE_avg T
  avg_levels_mem_Icc := avg_levels_mem_Icc T
  norm_avg_le := norm_avg_le T
  lipschitz_avg := lipschitz_avg T
  mean_avg h t z := (exists_sees T h.norm .zero z).elim fun w s => by rw [s.avg h, s.total _, mean_eq D (s.loaded h.1 t)]
  bundle_avg h t z τ := (exists_sees T h.norm .zero z).elim fun w s => by rw [s.avg h]; exact (isSteps D (s.loaded h.1 t) τ).1
  avg_aut h t z τ := (exists_sees T h.norm .zero z).elim fun w s => by
    rw [s.avg h, s.avg (h.aut τ)]
    exact map_eq D (s.loaded h.1 t) (Aut.isEmb τ).toIsSpec (MulAction.surjective τ) (fun _ => Aut.bundle_smul_iff₂ τ) (fun _ => Aut.ht_smul τ) fun v a => rampPairing_aut v a τ
  avg_perm h t z g := (exists_sees T h.norm .zero z).elim fun w s => by
    rw [s.avg h, s.avg (h.map (Map.isEmb_ofEmb (perm g)).d2_le (by simp)), perm_eq D (s.loaded h.1 t)]
  on_avg h t z o := (exists_sees T h.norm .zero z).elim fun w s => by rw [s.avg h]; exact on_of D (s.loaded h.1 t) fun _ => o _
  avg_flat h t z c k i e := (exists_sees T h.norm .zero z).elim fun w s => by
    rw [s.avg h]; exact flat D (s.loaded h.1 t) c (fun _ => k _) i fun x j => by rw [e x j, s.total _]
  dist_avg_le h k t z := (exists_sees T h.norm k.norm z).elim fun w s => by rw [s.avg h, s.avg k, s.total _]; exact dist_le (s.loaded h.1 t) (by fun_prop)
  height_avg_le h t z := (exists_sees T h.norm .zero z).elim fun w s => by rw [s.avg h, s.total _]; exact height_le D (s.loaded h.1 t)
  le_pair_avg h t z := (exists_sees T h.norm .zero z).elim fun w s => by rw [s.avg h, s.total _]; exact le_pair D (s.loaded h.1 t)
  resp_le h t z := (exists_sees T h.norm .zero z).elim fun w s => by rw [s.avg h, s.resp _]; exact gain_le D (s.loaded h.1 t)
  resp_avg h t z := (exists_sees T h.norm .zero z).elim fun w s => by rw [s.avg h, s.resp _]; exact (gain_average D (s.loaded h.1 t)).2
  avg_rise {m m'} h k t z := (exists_sees T h.norm k.norm z).elim fun w s => by
    rw [s.avg h, s.avg k, s.resp m, s.resp m', s.total _]
    exact ⟨le_rise D (s.loaded h.1 t) (by fun_prop), (rise_le D (s.loaded h.1 t) (by fun_prop)).trans (sub_le_self _ (sq_nonneg _))⟩
  d2_avg_unit_sq {m t t'} h z l := (exists_sees T h.norm .zero z).elim fun w s => by
    rw [s.avg h, s.avg h, d2_sq, Flag.pair_comm]
    obtain ⟨f, e⟩ := gain_average D (s.loaded h.1 t)
    have a := e.ge.trans <| le_trans (integral_mono_ae (integrable_gain D (s.loaded h.1 t) _) (integrable_gain D (s.loaded h.1 t') _) <|
      ae_loads.2 fun p n => (ae_ord_pos D p).mono fun v o => rampPairing_anti _ _ _ (by unfold markOrder; positivity) (by unfold markOrder; gcongr))
        (gain_le D (s.loaded h.1 t') f)
    rw [show ∀ x, x / exp (Z.pos z - t') = exp (t' - t) * (x / exp (Z.pos z - t)) from fun x => by simp only [exp_sub]; field_simp] at a
    linarith
  avg_bessel {ι _ m κ ϱ y U δ} h k t z p n o u cover near := (exists_sees T k .zero z).elim fun w s => by
    have θ : Measurable fun ω => T.θ ω * z⁻¹ := by fun_prop
    obtain ⟨f, e⟩ := gain_average D (s.loaded (k.marked h).1 t)
    have a := gain_le_bessel D (s.loaded h t) (k.1.comp θ) (fun _ => p _) (fun _ => n _) o (fun i => θ (u i)) (fun _ => cover _) (fun i _ => near i _) f
    have j (i) : ∫ ω in (fun ω => T.θ ω * z⁻¹) ⁻¹' U i, κ (T.θ ω * z⁻¹) ∂loads D w = T.total ((U i).indicator κ) z := by
      rw [s.total _, ← integral_indicator (θ (u i))]; rfl
    rw [e, ← s.avg (k.marked h), ← s.total κ] at a
    simp only [j] at a
    have : 0 ≤ δ * T.total κ z := T.total_const_mul z δ ▸ T.total_nonneg (fun ζ => by
      by_cases x : κ ζ = 0; simp [x]; exact (cover ζ x).elim fun i m => mul_nonneg ((d2_nonneg ..).trans (near i ζ m)) (p ζ)) z
    nlinarith [sqrt_nonneg (∑ i, T.total ((U i).indicator κ) z ^ 2)]
  d2_avg_add_le {m κ R} h k t z p n l := (exists_sees T h.norm k z).elim fun w s => by
    rw [s.avg h, s.avg (h.add (k.marked (.const R))), s.total _]
    exact d2_add_smul_le D (s.loaded h.1 t) n (fun _ => l _) (by fun_prop) (fun _ => p _) rfl
  avg_unmarked h t z n l u := (exists_sees T h.norm .zero z).elim fun w s => by rw [s.avg h]; exact unmarked_le D (s.loaded h.1 t) n (fun _ => l _) u

theorem tower (T : Tower D Z) : T.Calculus where
  tendsto_total := tendsto_total T
  tendsto_mean_total := tendsto_mean_total T
  avg_add_apart {m m' S} h k t z o o' := by
    obtain ⟨w, s⟩ := exists_sees T.1 h.norm k.norm z
    have θ : Measurable fun ω => T.θ ω * z⁻¹ := by fun_prop
    obtain ⟨g, a⟩ := exists_samples h.1 (loads D w) θ
    obtain ⟨g', b⟩ := exists_samples k.1 (loads D w) θ
    have M (g : SimpleFunc Z Z) : IsMarks D fun ω => g (T.θ ω * z⁻¹) :=
      ⟨fun _ => g.finite_range.subset (range_subset_iff.2 fun _ => mem_range_self _), fun p U => T.isPart p (measurable_mul_const z⁻¹ (g.measurableSet_preimage U))⟩
    have A (n) := h.1.comp (g n).measurable
    have B (n) := k.1.comp (g' n).measurable
    rw [s.avg h, s.avg k, s.avg (h.add k)]
    refine Converges.unique (.of_le (by simpa only [add_zero] using a.add b) (.of_forall fun n => ?_))
      ((Converges.of_le a (.of_forall fun n => d2_le D (s.loaded (A n) t) (h.1.comp θ))).add (.of_le b (.of_forall fun n => d2_le D (s.loaded (B n) t) (k.1.comp θ))))
    have i := (((A n).d2 h.1).comp θ).integrable (μ := loads D w)
    have j := (((B n).d2 k.1).comp θ).integrable (μ := loads D w)
    rw [← average_add_apart ⟨s.nonneg, exp_pos _, (M _).map m⟩ ((M _).map m') (fun _ => o _) fun _ => o' _, ← integral_add i j]
    exact (d2_le D (s.loaded ((A n).add (B n)) t) (by fun_prop)).trans (integral_mono_of_nonneg (.of_forall (by simp)) (i.add j) (.of_forall fun _ => d2_add_add_le ..))
  continuous_avg {m} h c ε p := by
    obtain ⟨B, b⟩ := h.bounded
    obtain ⟨ξ, s⟩ := h.support
    obtain ⟨C, l⟩ := (T.bddReal_total h.norm measurable_id').bounded
    have u : Tendsto (fun x : Z × Z => |Z.pos x.2|) (comap Z.pos atTop ×ˢ 𝓝 1) (𝓝 0) := (Z.continuous_pos.abs.tendsto' 1 0 (by simp)).comp tendsto_snd
    have t := T.tendsto_total_of_continuously (l := comap Z.pos atTop ×ˢ 𝓝 1) (f := fun (x : Z × Z) ζ => d2 (m ζ) (m (ζ * x.2))) (z := Prod.fst) (g := 0) (ξ := ξ + 1)
      (tendsto_comap.comp tendsto_fst) (fun _ => (h.d2 (h.translate _)).measurable)
      (fun _ _ => (abs_of_nonneg (d2_nonneg ..)).trans_le ((d2_le_norm_add ..).trans (add_le_add (b _) (b _))))
      ((u.eventually_le_const one_pos).mono fun x l ζ n => by have := s ζ; have := s (ζ * x.2); have := Z.pos_mul ζ x.2; rw [Ne, d2_eq_zero] at n; grind)
      (c.mono fun ζ c => by simpa using (c.tendsto.comp tendsto_snd).dist (c.tendsto.comp (f := fun x : (Z × Z) × Z => x.2 * x.1.2)
        (x := (comap Z.pos atTop ×ˢ 𝓝 1) ×ˢ 𝓝 ζ) ((tendsto_snd.mul (tendsto_snd.comp tendsto_fst)).mono_right (by rw [mul_one]))))
    obtain ⟨P, e, Q, q, k⟩ := eventually_prod_iff.1 ((t.add ((u.const_mul 2).mul_const C)).eventually_le_const (u := ε) (by simpa))
    obtain ⟨δ, d, q⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 q
    refine ⟨δ, d, e.mono fun z e t z' n => (d2_avg_move T.1 h h ..).trans (le_trans ?_ (k e (@q (z * z'⁻¹) (by simpa using (dist_mul_right z z' z'⁻¹).trans_le n))))⟩
    grw [le_of_abs_le (l z)]; simp [Frobenius.total, mul_assoc, ← sub_eq_add_neg]

instance : Averaging L := ⟨fun v a _ _ => response_add_pair_le_response_add v a, fun D => ⟨fun h => d2_le D h, dist_le, fun h => gain_le_bessel D h⟩, frobenius, tower⟩

end GaussianFoundations.SlidingFunctions.Averages
