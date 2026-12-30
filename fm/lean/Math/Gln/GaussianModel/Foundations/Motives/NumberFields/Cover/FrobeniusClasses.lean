import Gln.GaussianModel.Foundations.Motives.NumberFields.Defs
import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia
import Gln.GaussianModel.Foundations.Integers.Periods
import Gln.GaussianModel.Foundations.CodesAndCurves.PurePlaces

noncomputable section
namespace GaussianFoundations.Motives.Fields
open NumberField Filter Topology MeasureTheory Places Integers
variable {L : Lin} [World L] [Sheaves L] [Places L]

section
variable {D : PrimeDivisors L Nat.Primes} {Z : Flow} (θ : Classes D Z) (B : Z → L.Sub Unit)

def Sharp : Prop := ∀ ε > 0, ∃ h > 0, ∀ z, ∀ᶠ p in cofinite,
  placesOver D p {v | ε ≤ thickDist D (p, v) (h * Z.exp z) (B z) (B (z * (θ.cls (p, v))⁻¹))} ≤ .ofReal ε

variable {θ B}

theorem Sharp.crosses (s : Sharp θ B) : θ.Crosses B := fun ε e => by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (Real.log 4 * Real.exp θ.length)
  obtain ⟨h, h0, k⟩ := s _ (lt_min d e)
  refine ⟨h, h0, fun z => (eventually_primesIn (k z) θ.length).mono fun P k =>
    (window_le (c := .ofReal (min δ ε)) fun p m => le_trans (measure_mono fun v m => ?_) (k p m)).trans ?_⟩
  · simp only [Set.mem_ofPred] at m ⊢; exact (min_le_right δ ε).trans m.2.le
  grw [min_le_left, ← ENNReal.ofReal_mul (by positivity), l]

theorem Sharp.tendsto (s : Sharp θ B) :
    Tendsto (fun x : PrimePlace L => dist (val x.2 (B 1)) (val x.2 (B (θ.cls x)⁻¹))) (likely D) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε e => likely_iff.2 (ENNReal.tendsto_nhds_zero.2 fun η p => ?_)
  obtain ⟨δ, -, d, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 p
  obtain ⟨h, -, k⟩ := s _ (lt_min (ENNReal.ofReal_pos.1 d) e)
  refine (k 1).mono fun p k => ((measure_mono fun v m => ?_).trans k).trans (by grw [min_le_left, l])
  rw [Set.mem_ofPred, not_lt, Real.dist_0_eq_abs, abs_dist] at m
  exact (min_le_right δ ε).trans (m.trans (le_locDist v _ (B 1) _ |>.trans_eq (by rw [one_mul, thickDist])))

end

namespace Splitting
variable (S : Splitting L)

theorem ae_exists {n} {p : Nat.Primes} {s : Finset (Ideles.Place (layer n))} (h : ∀ 𝔭, 𝔭 ∈ s ↔ (p.1 : 𝓞 (layer n)) ∈ 𝔭.asIdeal) :
    ∀ᵐ v ∂placesOver S.toPrimeDivisors p, ∃ 𝔭 : s, order (S.div p) v = order (S.part n 𝔭) v := by
  have a := (placesOver_ac S.toPrimeDivisors p).ae_le
  filter_upwards [ae_order_pos _ p, a (Probe.ae_order_sum s (S.part_nonneg n)), a (order_smul (L := L) (V := 0) le_rfl le_rfl),
    a (ae_all_iff.2 fun x : s × s => order_inf (S.part_nonneg n x.1) (S.part_nonneg n x.2))] with v pos sum zero inf
  rw [S.sum_part s h] at sum
  obtain ⟨𝔭, m, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (sum ▸ pos.ne')
  refine ⟨⟨𝔭, m⟩, sum.trans (Finset.sum_eq_single_of_mem _ m fun 𝔮 k d => ?_)⟩
  have := inf (⟨𝔮, k⟩, ⟨𝔭, m⟩)
  rw [smul_zero, zero_mul] at zero
  rw [S.part_inf d, zero] at this; grind

structure Selects (θ : Classes S.toPrimeDivisors (.prod GalQ)) : Prop where
  full : θ.Full
  isFrobenius (x) : IsFrobenius x.1 (Flow.snd GalQ (θ.cls x))
  above (n) : ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver S.toPrimeDivisors p,
    ∃ 𝔭, IsFrob p 𝔭 (GalQ.res (layer n) (Flow.snd GalQ (θ.cls (p, v)))) ∧ order (S.div p) v ≤ order (S.part n 𝔭) v

theorem exists_selects [PrimeNumbers] : ∃ θ, S.Selects θ := by
  have ex (p : Nat.Primes) : ∃ c : L.Place → Flow.prod GalQ, Measurable c ∧
      (∀ v, (Flow.prod GalQ).pos (c v) = Real.log p ∧ IsFrobenius p (Flow.snd GalQ (c v))) ∧ ∀ n ≤ p.1, ∀ᵐ v ∂placesOver S.toPrimeDivisors p,
        ∃ 𝔭, IsFrob p 𝔭 (GalQ.res (layer n) (Flow.snd GalQ (c v))) ∧ order (S.div p) v ≤ order (S.part n 𝔭) v := by
    obtain ⟨s, hs⟩ := (Ideal.finite_factors (I := .span {(p.1 : 𝓞 (layer p))}) (by simpa using p.2.ne_zero)).exists_finset
    simp only [Set.mem_ofPred, Ideal.dvd_span_singleton] at hs
    have (P : s → Prop) : ∃ σ, IsFrobenius p σ ∧ ((∃ 𝔓, P 𝔓) → ∃ 𝔓, P 𝔓 ∧ ∀ n ≤ p.1, ∃ 𝔭, IsFrob p 𝔭 (GalQ.res (layer n) σ) ∧ S.part p 𝔓 ≤ S.part n 𝔭) := by
      obtain ⟨𝔓, h⟩ | h := em (∃ 𝔓, P 𝔓); swap; exact (exists_isFrobenius p.2).imp fun _ f => ⟨f, (h · |>.elim)⟩
      obtain ⟨𝔔, i, ⟨e⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 Qbar) 𝔓.1.asIdeal
      have m : (p.1 : 𝓞 Qbar) ∈ 𝔔 := by simpa [e] using (hs _).1 𝔓.2
      obtain ⟨σ, f⟩ := Arithmetic.exists_frobenius_at p.2 m
      refine ⟨σ, ⟨𝔔, i, m, f⟩, fun _ => ⟨𝔓, h, fun n l => ?_⟩⟩
      have k : (p.1 : 𝓞 (layer n)) ∈ 𝔔.under _ := by simpa
      exact ⟨⟨𝔔.under _, inferInstance, fun z => p.2.ne_zero (by simpa using z.le k)⟩, ⟨k, fun x => by simpa [GalQ.res_smul] using f _⟩,
        S.part_le l (by rw [e]; rfl)⟩
    choose σ f above using this
    refine ⟨(fun P => (Flow.prod GalQ).real (Real.log p) * Flow.inr GalQ (σ P)) ∘ fun v 𝔓 => order (S.div p) v = order (S.part p 𝔓) v,
      (measurable_of_countable _).comp (Measurable.of_eval fun _ => (measurable_order _).eq (measurable_order _)), by simp [f], fun n l => ?_⟩
    have mono : ∀ᵐ v : L.Place, ∀ P, (∃ 𝔓, P 𝔓) → ∃ (𝔓 : s) (𝔭 : _), P 𝔓 ∧ IsFrob p 𝔭 (GalQ.res (layer n) (σ P)) ∧ order (S.part p 𝔓) v ≤ order (S.part n 𝔭) v :=
      ae_all_iff.2 fun P => eventually_imp_distrib_left.2 fun h => by
        obtain ⟨𝔓, h, k⟩ := above P h
        obtain ⟨𝔭, f, le⟩ := k n l
        exact (order_inf (S.part_nonneg p 𝔓) (S.part_nonneg n 𝔭)).mono fun v e => ⟨𝔓, 𝔭, h, f, by simpa [le] using e⟩
    filter_upwards [S.ae_exists hs, (placesOver_ac _ p).ae_le mono] with v h k
    obtain ⟨𝔓, 𝔭, e, f, le⟩ := k _ h
    exact ⟨𝔭, by simpa using f, e.trans_le le⟩
  choose c m h above using ex
  exact ⟨⟨.univ, fun x => c x.1 x.2, .univ, measurable_from_prod_countable_right m, fun _ => (h ..).1, 1, exists_pos_eventually_le_window_univ _ one_pos⟩,
    most_iff.2 (by simp), fun _ => (h ..).2, fun n => (eventually_primes_iff.2 ((eventually_ge_atTop n).mono fun _ l _ => l)).mono (above · n)⟩

variable {S} {θ : Classes S.toPrimeDivisors (.prod GalQ)} {n : ℕ} {A : ℝ → Gal(layer n/ℚ) → L.Sub Unit}

variable (A) in
def inflate (z : Flow.prod GalQ) : L.Sub Unit := A ((Flow.prod GalQ).pos z) (GalQ.res (layer n) (Flow.snd GalQ z))

omit [Sheaves L] [Places L] in
theorem uniformContinuous_inflate (a : IsFieldCode (S.part n) A) : UniformContinuous (inflate A) := by
  have : ∀ᶠ x : Flow.prod GalQ × _ in uniformity _, GalQ.res (layer n) (Flow.snd GalQ (x.1⁻¹ * x.2)) = 1 := by
    rw [uniformity_eq_comap_inv_mul_nhds_one]
    exact ⟨_, ((layer n).fixingSubgroup_isOpen.preimage (map_continuous (Flow.snd GalQ))).mem_nhds (by simp), fun _ => (GalQ.res_eq_one _).2⟩
  refine fun U u => mem_map.2 ?_
  filter_upwards [this, eventually_all.2 fun g => ((a.uniformContinuous g).comp (Flow.prod GalQ).lipschitz_pos.uniformContinuous).eventually_mem u] with x e h
  simp only [map_mul, map_inv, inv_mul_eq_one] at e
  simpa [inflate, e] using h _

theorem Selects.sharp (s : S.Selects θ) (a : IsFieldCode (S.part n) A) : Sharp θ (inflate A) := fun ε e => by
  classical
  obtain ⟨h, h0, k⟩ := a.congruent (ε * ε / Fintype.card Gal(layer n/ℚ)) (by positivity)
  refine ⟨h, h0, fun z => ?_⟩
  filter_upwards [k, s.above n] with p k above
  obtain ⟨T, hT⟩ := (Ideal.finite_factors (I := .span {(p.1 : 𝓞 (layer n))}) (by simpa using p.2.ne_zero)).exists_finset
  simp only [Set.mem_ofPred, Ideal.dvd_span_singleton] at hT
  have t0 := mul_pos (mul_pos h0 (Flow.exp_pos _ z)) (weight_pos p)
  simp only [thickDist, ← mul_assoc]
  generalize et : h * Flow.exp _ z * (Real.log p / p) = t at *
  have c := (uniformContinuous_inflate a).continuous
  refine (placesOver_lt_le (.of_bound (measurable_locDist' (X := fun _ => inflate A z) (Y := fun u => inflate A (z * u⁻¹)) continuous_const (by fun_prop)
    measurable_id ((measurable_order _).const_mul _) (θ.measurable.comp measurable_prodMk_left)).aestronglyMeasurable _
      (.of_forall fun v => (Real.norm_of_nonneg (locDist_nonneg ..)).trans_le (locDist_le_card ..))) (fun _ => locDist_nonneg ..) e).trans ?_
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ e).2 ?_)
  let Y F := A (Flow.pos _ z - Real.log p) (GalQ.res (layer n) (Flow.snd GalQ z) * F⁻¹)
  let f (x : _ × _) v := order (S.part n x.1) v * locDist v (t * order (S.part n x.1) v) (inflate A z) (Y x.2)
  have i x : Integrable (f x) := integrable_locDist _ _ (integrable_order _) ((measurable_order _).const_mul _)
  have f0 x v : 0 ≤ f x v := mul_nonneg (order_nonneg ..) (locDist_nonneg ..)
  rw [integral_placesOver]
  refine (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (order_nonneg ..) (locDist_nonneg ..))
    (integrable_finsetSum {x ∈ T ×ˢ .univ | IsFrob p x.1 x.2} fun x _ => i x) ?_).trans ?_
  · filter_upwards [(ae_withDensity_iff (measurable_order _).ennreal_ofReal).1 above] with v above
    obtain z | pos := (order_nonneg (S.div p) v).eq_or_lt
    · simpa [← z] using Finset.sum_nonneg fun x _ => f0 x v
    obtain ⟨𝔭, F, le⟩ := above (by simpa)
    refine le_trans ?_ (Finset.single_le_sum (a := (𝔭, _)) (fun x _ => f0 x v) (Finset.mem_filter.2 ⟨by simpa [hT] using F.mem, F⟩))
    refine mul_le_mul le ((monotone_locDist _ _ _ (mul_le_mul_of_nonneg_left le t0.le)).trans_eq ?_) (locDist_nonneg ..) (order_nonneg ..)
    simp [inflate, Y, θ.pos_cls, sub_eq_add_neg]
  rw [integral_finsetSum _ fun x _ => i x, Finset.sum_filter]
  refine (Finset.sum_le_sum (g := fun x => ddeg (S.part n x.1) * (ε * ε / Fintype.card Gal(layer n/ℚ))) fun x _ => ?_).trans_eq ?_
  · have := S.divisorDegree_part_pos n x.1
    split_ifs with F; swap; positivity
    rw [integral_locDist_mul _ _ (S.part_nonneg _ _) t0]; gcongr
    convert k _ _ F (Flow.pos _ z - Real.log p) (GalQ.res (layer n) (Flow.snd GalQ z) * x.2⁻¹) using 2
    · rw [← et, Real.exp_sub, Real.exp_log (prime_pos p), Flow.exp]; ring_nf
    · simp [inflate]
  · rw [Finset.sum_product_right]; simp [← Finset.sum_mul, ← map_sum, S.sum_part T hT, S.divisorDegree_div, field]

theorem Selects.isCode (s : S.Selects θ) (a : IsFieldCode (S.part n) A) : θ.IsCode (inflate A) :=
  ⟨uniformContinuous_inflate a, FiniteHeight.auxCondition_of_finiteHeight (a.ht_le.imp fun _ h _ => h _ _), (s.sharp a).crosses⟩

end Splitting
end GaussianFoundations.Motives.Fields
