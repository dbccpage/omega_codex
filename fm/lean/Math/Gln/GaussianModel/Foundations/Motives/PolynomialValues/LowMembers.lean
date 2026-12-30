import Gln.GaussianModel.Foundations.Motives.PolynomialValues.ThinProfiles
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.AverageSteps

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set Values Metric
open Integers (placesOver PrimePlace)
open Rules (IsOpenProfile mass comass)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {w : ℕ} {U : Set Z} {h r η δ : ℝ}

def primeWeightsAtThickness (h : ℝ) (P : Finset Nat.Primes) : Nat.Primes →₀ ℝ := .indicator P fun p _ => h * (Real.log p / p)

namespace Values
variable {P : Finset Nat.Primes}

theorem primeWeightsAtThickness_of_mem {p} (m : p ∈ P) : primeWeightsAtThickness h P p = h * (Real.log p / p) := Finsupp.indicator_of_mem m _

theorem primeWeightsAtThickness_mem (q : 0 ≤ h) (p : Nat.Primes) : primeWeightsAtThickness h P p ∈ Icc 0 (h * (Real.log p / p)) := by
  have : 0 ≤ h * (Real.log p / p) := by positivity
  by_cases m : p ∈ P
  exacts [by simpa [primeWeightsAtThickness_of_mem m], by simpa [primeWeightsAtThickness, Finsupp.indicator_of_notMem m]]

theorem support_primeWeightsAtThickness : (primeWeightsAtThickness h P).support ⊆ P := Finsupp.support_indicator_subset ..

theorem degree_primeWeightsAtThickness : (primeWeightsAtThickness h P).degree = h * ∑ p ∈ P, Real.log p / p := by
  rw [Finset.mul_sum, ← Finset.sum_congr rfl fun _ => primeWeightsAtThickness_of_mem]
  exact Finset.sum_subset support_primeWeightsAtThickness (by simp)

theorem integral_loss_le {f : PrimePlace L → ℝ} (q : 0 < h) (n : ∀ ω, 0 ≤ f ω) (i : ∀ p, Integrable (fun v => f (p, v) / h) (placesOver D p))
    (s : ∀ ω, 0 < f ω → ω.1 ∈ P) (P' : Finset Nat.Primes) :
    ∫ ω, (1 - f ω / h) ∂loads D (primeWeightsAtThickness h P) ≤ (primeWeightsAtThickness h P).degree - ∑ p ∈ P', Real.log p / p * ∫ v, f (p, v) ∂placesOver D p := by
  have nn p := (primeWeightsAtThickness_mem (P := P) q.le p).1
  replace i : Integrable (f · / h) (loads D (primeWeightsAtThickness h P)) := integrable_loads.2 fun p _ => i p
  rw [integral_sub (integrable_const _) i, integral_const, loads_real_univ nn, smul_eq_mul, mul_one, integral_loads nn support_primeWeightsAtThickness i]
  refine sub_le_sub_left (le_of_le_of_eq (sum_le_hasSum (L := .unconditional _) _ (fun p _ => mul_nonneg (by positivity) (integral_nonneg fun _ => n _))
    (hasSum_sum_of_ne_finset_zero (s := P) fun p m => mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v =>
      le_antisymm (not_lt.1 fun a => m (s (p, v) a)) (n _))))) (Finset.sum_congr rfl fun p m => ?_)) _
  rw [primeWeightsAtThickness_of_mem m, integral_div, mul_comm h, mul_assoc, mul_div_cancel₀ _ q.ne']

end Values

namespace Curve
variable (C : Curve D Z)

theorem exists_fill (o : IsOpen U) (b : Bornology.IsBounded U) (q : 0 < h) (hr : 0 < r) (p : 0 < η) : ∃ (n : ℕ) (ψ : Fin n → Z → ℝ) (c : Fin n → Z),
    C.Profiles ψ ∧ ∑ i, mass (ψ i) ∈ Icc (volume.real U * h - η) (volume.real U * h) ∧ ∀ i z, 0 < ψ i z → ψ i z ≤ h ∧ z ∈ U ∧ dist z (c i) < r := by
  choose ρ hρ null using fun z : Z => exists_null_frontier_thickening volume {z} hr
  simp only [thickening_singleton] at null
  obtain ⟨T, -, fin, cover⟩ := b.isCompact_closure.elim_finite_subcover_image (b := univ) (c := fun z => ball z (ρ z)) (fun _ _ => isOpen_ball)
    fun z _ => mem_biUnion (mem_univ z) (mem_ball_self (hρ z).1)
  obtain ⟨n, c, rfl⟩ := fin.fin_embedding
  let V (i : Fin n) := U ∩ ball (c i) (ρ (c i)) ∩ ⋂ j ∈ Iio i, (closure (ball (c j) (ρ (c j))))ᶜ
  have oV i : IsOpen (V i) := (o.inter isOpen_ball).inter ((toFinite _).isOpen_biInter fun _ _ => isClosed_closure.isOpen_compl)
  have dis : Pairwise (Function.onFun Disjoint V) := (pairwise_disjoint_on _).2 fun i j l => disjoint_left.2 fun z a b =>
    mem_iInter₂.1 b.2 i l (subset_closure a.1.2)
  have vol : ∑ i, volume.real (V i) = volume.real U := by
    rw [← measureReal_iUnion_fintype dis (fun i => (oV i).measurableSet) fun i => (b.subset fun _ m => m.1.1).measure_lt_top.ne]
    refine measureReal_congr ((ae_all_iff.2 fun i => compl_mem_ae_iff.2 (null (c i))).mono fun z f => propext
      ⟨fun m => (mem_iUnion.1 m).elim fun _ m => m.1.1, fun m => ?_⟩)
    obtain ⟨i, k, min⟩ := wellFounded_lt.has_min {i | z ∈ ball (c i) (ρ (c i))} (by simpa [Set.Nonempty] using cover (subset_closure m))
    exact mem_iUnion.2 ⟨i, ⟨m, k⟩, mem_iInter₂.2 fun j l a => f j ⟨a, fun b => min j (interior_subset b :) l⟩⟩
  obtain ⟨B, bound⟩ := b.isCompact_closure.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  have pV i : IsOpenProfile (constIndicatorProfile h (V i)) := Local.isOpenProfile_constIndicatorProfile_Icc q.le (oV i) fun z m => abs_le.1 (bound z (subset_closure m.1.1))
  have mV : ∑ i, mass (constIndicatorProfile h (V i)) = volume.real U * h := by
    simp only [mass, constIndicatorProfile, integral_indicator_const _ (oV _).measurableSet, ← vol, Finset.sum_mul, smul_eq_mul]
  obtain ⟨e, e0, le⟩ := exists_pos_mul_lt p n
  choose ψ a f m using fun i => C.exists_within (pV i) e0
  have mem {i z} (p : 0 < ψ i z) : z ∈ V i := mem_of_indicator_ne_zero (p.trans_le ((a i).le (pV i) z)).ne'
  refine ⟨n, ψ, c, ⟨fun i => (a i).isOpen, f, fun p p' => dis.eq (not_disjoint_iff.2 ⟨_, mem p, mem p'⟩)⟩,
    ⟨le_trans ?_ (Finset.sum_le_sum fun i _ => (m i).le), mV ▸ Finset.sum_le_sum fun i _ => Rules.mass_mono (a i).1 (pV i).profile ((a i).le (pV i))⟩,
    fun i z p => ⟨((a i).le (pV i) z).trans (indicator_of_mem (mem p) _).le, (mem p).1.1, lt_trans (mem p).1.2 (hρ _).2⟩⟩
  rw [Finset.sum_sub_distrib, mV, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; linarith

structure IsAsymptoticallyHeightZero₂ (x : Z → L.SubspaceFlag) : Prop where
  uniformContinuous : UniformContinuous x
  low (z) : ∀ η > 0, ∀ᶠ t in atTop, ∃ m, C.IsMark 1 m ∧ dist m (x (z * Z.real (-t))) ≤ η ∧ ∀ τ, Bdl (m τ) ∧ ht (m τ) ≤ η

structure Matches (x : Z → L.SubspaceFlag) (z : Z) (l : Nat.Primes →₀ ℝ) (s η : ℝ) (m : PrimePlace L → L.SubspaceFlag) : Prop where
  marks : IsMarks D m
  isMark (ω) : C.IsMark 1 (m ω)
  near : ∃ e, Integrable e (loads D l) ∧ ∫ ω, e ω ∂loads D l ≤ η ∧
    ∀ᵐ ω ∂loads D l, rampDist₁ ω.2 (markOrder D l s ω) (x (z * (C.frob ω)⁻¹)) (m ω) ≤ e ω

variable {C} [Averages L] {x : Z → L.SubspaceFlag}

theorem IsAsymptoticallyHeightZero₂.exists_background (F : C.IsAsymptoticallyHeightZero₂ x) (o : IsOpen U) (b : Bornology.IsBounded U) (q : 0 < h) (p : 0 < δ) (wide : 2 * (volume.real U * h) < w) :
    ∃ κ > 0, ∀ H > 0, ∀ T : Finset Z, ∀ᶠ t in atTop, ∃ S : Background C w, S.cost ≤ H ∧ S.top ∈ Icc (volume.real U * h - δ ^ 2 * w) (volume.real U * h) ∧
      ∀ (ι : Type) [Fintype ι] (α : ι → Z → ℝ) (z : ι → Z) (ξ P m), C.IsLocalizedTestProfile ξ (δ ^ 2) α → (∀ g, z g ∈ T) → (∀ g y, α g y ≤ κ) →
        (∀ g y, 0 < α g y → dist (y * (z g)⁻¹) 1 ≤ κ) → (∀ g ω, z g * (C.frob ω)⁻¹ * Z.real t ∈ U → ω.1 ∈ P) →
        (primeWeightsAtThickness h P).degree ≤ volume.real U * h + δ ^ 2 * w / 8 → (∀ g, C.Matches x (z g) (primeWeightsAtThickness h P) (Real.exp ξ) (δ ^ 2 * w / 2) (m g)) →
          S.Sees ξ δ α (primeWeightsAtThickness h P) m := by
  have hw : (0 : ℝ) < w := lt_of_le_of_lt (by positivity) wide
  have e8 : 0 < δ ^ 2 * w / 8 := by positivity
  have e16 : 0 < δ ^ 2 / 16 := by positivity
  obtain ⟨r, r0, uc⟩ := Metric.uniformContinuous_iff.1 F.1 _ e16
  obtain ⟨n, ψ, c, pr, ms, sup⟩ := C.exists_fill o b q r0 e8
  obtain ⟨f, pf, cf, mf, κ, κ0, inner⟩ := pr.exists_inner e8
  have at1 {u i} (k : ∀ z, dist z 1 ≤ κ → f u + κ ≤ ψ i (z * u⁻¹)) : f u < ψ i u⁻¹ := by simpa using (lt_add_of_pos_right _ κ0).trans_le (k 1 (by simpa using κ0.le))
  have fh u : f u / h ≤ 1 := (div_le_one q).2 <| (le_or_gt (f u) 0).elim (·.trans q.le) fun p =>
    (inner u p).elim fun i k => (at1 k).le.trans (sup i _ (p.trans (at1 k))).1
  refine ⟨min κ (δ ^ 2 * h), by positivity, fun H hH T => ?_⟩
  let cost (a b : ℝ) := ∑ i, 2 * 1 * (w * (a * comass (ψ i)) + 2 * 1 * (a * (C.energy (ψ i)).toReal) + mass (ψ i) * b) / w
  obtain ⟨η, lt, η0, η1⟩ := ((((by fun_prop : Continuous (cost 0)).tendsto 0).eventually_lt_const (u := H) (by simpa [cost])).filter_mono nhdsWithin_le_nhds
    |>.and (Ioc_mem_nhdsGT e16)).exists
  obtain ⟨G, good⟩ := ((eventually_cofinite.1 C.eventually_good).image fun p : Nat.Primes => Real.log p).bddAbove
  obtain ⟨B, bound⟩ := b.isCompact_closure.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  filter_upwards [T.eventually_all.2 fun z _ => eventually_gt_atTop (G + B - Z.pos z),
    (((by fun_prop : Continuous (cost · η)).tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero).eventually_le_const lt,
    eventually_all.2 fun i => F.2 (c i) η η0, T.eventually_all.2 fun z _ =>
      C.eventually_primes (pf.shift z) (cf.comp (continuous_mul_const _)) (mf.trans_eq (Rules.mass_shift z).symm)] with t late lc mk primes
  choose mk isMark near low using mk
  refine ⟨⟨Fin n, 1, fun i => Z.shift (Z.real (-t)) (ψ i), mk, η, one_pos, ⟨fun i => (pr.1 i).shift _, fun i => by
    have := pr.2 i; rw [C.energy_shift (pr.1 i)]; finiteness, pr.3⟩, isMark, low, by simp only [Rules.mass_shift]; linarith [ms.2]⟩, ?_, ?_, ?_⟩
  · simpa only [Background.cost, Rules.mass_shift, Rules.comass_shift, C.energy_shift (pr.1 _), Z.exp_real, ENNReal.toReal_ofReal_mul _ _ (Real.exp_pos _).le] using! lc
  · simp only [Background.top, Rules.mass_shift, one_mul]; exact ⟨by linarith [ms.1], ms.2⟩
  intro ι _ α z ξ P m probe mT thin small all deg mt
  have nn p := (primeWeightsAtThickness_mem (P := P) q.le p).1
  have dw : (primeWeightsAtThickness h P).degree ≤ w := by nlinarith [probe.small]
  let loss g (ω : PrimePlace L) := 1 - Z.shift (z g) f (Z.real (-t) * C.frob ω) / h
  have iF g p := (C.integrable_frob (pf.shift (z g)) (cf.comp (continuous_mul_const _)) (Z.real (-t)) p).div_const h
  have iL g : Integrable (loss g) (loads D (primeWeightsAtThickness h P)) := (integrable_const _).sub (integrable_loads.2 fun p _ => iF g p)
  have sL g : ∫ ω, loss g ω ∂loads D (primeWeightsAtThickness h P) ≤ (primeWeightsAtThickness h P).degree - (∑ i, mass (ψ i) - δ ^ 2 * w / 8) := by
    obtain ⟨P', -, le⟩ := primes _ (mT g)
    refine (integral_loss_le (f := fun ω => Z.shift (z g) f (Z.real (-t) * C.frob ω)) q (fun _ => pf.1 _) (iF g) (fun ω a => all g ω ?_) P').trans
      (sub_le_sub_left le _)
    obtain ⟨i, k⟩ := inner _ a
    simpa [Z.real_neg, mul_assoc] using (sup i _ (a.trans (at1 k))).2.1
  have : Nonempty ι := by by_contra! n; simpa using probe.mass_pos
  refine ⟨p, probe, fun g => ⟨nn, Real.exp_pos _, (mt g).1⟩, fun g => (mt g).2, ?_, fun g y => ?_, fun g => ?_⟩
  · have := (integral_nonneg fun _ => sub_nonneg.2 (fh _)).trans (sL this.some)
    simp only [Background.top, Rules.mass_shift, one_mul, abs_le]; constructor <;> linarith [ms.1]
  · grw [(thin g y).trans (min_le_right ..), Finset.sum_le_sum_of_subset_of_nonneg (support_primeWeightsAtThickness (h := h) (P := P)) fun _ _ _ => by positivity, mul_assoc,
      ← degree_primeWeightsAtThickness, dw]
  obtain ⟨e, ie, le, ae⟩ := (mt g).3
  refine ⟨fun ω => loss g ω + e ω + δ ^ 2 / 8, ((iL g).add ie).add (integrable_const _), ?_, ?_⟩
  · rw [integral_add (by exact (iL g).add ie) (integrable_const _), integral_add (iL g) ie, integral_const, loads_real_univ nn, smul_eq_mul, one_mul]
    linarith [sL g, ms.1, mul_le_mul_of_nonneg_left dw (sq_nonneg δ)]
  filter_upwards [ae] with ω d lt
  have e0 := (rampDist₁_nonneg ..).trans d
  have l0 : 0 ≤ loss g ω := sub_nonneg.2 (fh _)
  have a : 0 < Z.shift (z g) f (Z.real (-t) * C.frob ω) := (div_pos_iff_of_pos_right q).1 (by dsimp only [loss] at lt; linarith)
  obtain ⟨i, k⟩ := inner _ a
  obtain ⟨-, mU, nr⟩ := sup i _ (a.trans (at1 k))
  refine ⟨by_contra fun n => ?_, i, ?_, fun y n => ?_⟩
  · have := le_of_abs_le (bound _ (subset_closure mU))
    simp only [Z.pos_inv, Z.pos_mul, Z.pos_real, C.pos_frob] at this
    linarith [good ⟨_, n, rfl⟩, late _ (mT g)]
  · rw [← dist_mul_right _ _ (Z.real (-t)), dist_comm, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_right] at nr
    grw [rampDist₁_triangle _ _ _ (x (z g * (C.frob ω)⁻¹)), d, rampDist₁_le_dist, dist_triangle _ (x (c i * Z.real (-t))), uc nr]
    linarith [near i]
  · have k := k _ ((small g y n).trans (min_le_left ..))
    rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right, ← mul_assoc] at k
    refine (mul_le_mul_of_nonneg_left (primeWeightsAtThickness_mem q.le _).2 (sub_pos.2 lt).le).trans ?_
    rw [← mul_assoc, mul_comm]; gcongr
    exact ((le_div_iff₀ q).1 (by dsimp only [loss, Flow.shift]; linarith)).trans ((le_add_of_nonneg_right κ0.le).trans k)

end Curve
end GaussianFoundations.Motives
