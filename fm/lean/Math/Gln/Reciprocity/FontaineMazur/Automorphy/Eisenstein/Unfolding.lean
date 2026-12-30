import Gln.Reciprocity.FontaineMazur.Automorphy.Eisenstein.Euler
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Automorphy.ReductionTheory.IntegralMatrices

noncomputable section

open Filter Topology MeasureTheory FontaineMazurTheory.Automorphy.Hecke
open Real (log)
open LocalHarmonicAnalysis.FlathNumberField (φK)
open AutomorphicRepresentationsGL (dK)
open scoped Classical

set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 100000

namespace FontaineMazurTheory.Automorphy.Eisenstein

variable {K : Type} [Field K] [NumberField K] {n k l N : ℕ} {g y : G K (k + l)} {m : G K k × G K l} {F : G K k × G K l → ℂ}

def Tame (μ : ℝ) (g : G K n) : Prop := SlopesLE μ g ∧ SlopesGE (-μ) g

theorem Tame.mono {μ ν : ℝ} {g : G K n} (h : Tame μ g) (le : μ ≤ ν) : Tame ν g :=
  ⟨h.1.mono le, SlopesLE.mono h.2 (by simpa)⟩

theorem Tame.rat_mul {μ : ℝ} {g : G K n} (h : Tame μ g) (γ) : Tame μ (rat K γ * g) :=
  ⟨h.1.rat_mul γ, by rw [SlopesGE, map_mul, dual_rat]; exact SlopesLE.rat_mul h.2 _⟩

theorem tame_upper_mul {g : G K n} (h : g ∈ ball K n N) (le : n ≤ N) (x) : Tame (3 * dK K * log N) (upper x * g) :=
  let ⟨x', e⟩ := mem_unipotent_iff_exists.1 (inv_mem (upper_mem x))
  slopes_of_upper_mul_mem_ball (x := x') (by rwa [e, inv_mul_cancel_left]) le

theorem Lies.slopesLE {μ : ℝ} {P : ℕ} (h : Lies N g m) (hN : 2 ≤ N) (hP : k + l + 2 ≤ P) (h₁ : SlopesLE μ m.1) (h₂ : SlopesLE μ m.2) :
    SlopesLE (μ + 3 * dK K * log P) g := by
  obtain ⟨p, c, hp, hc, rfl⟩ := h
  obtain ⟨x, rfl⟩ := hp.exists_eq
  exact ((isExtension_dual_radical_mul_levi x m).slopesLE h₂ h₁).mul_ball (near_subset_ball hN (by omega) hc.1) (by omega)

variable (K k l) in
abbrev Flag := GL (Fin (k + l)) K ⧸ parabolic K (k + l) k

def eis (N : ℕ) (F : G K k × G K l → ℂ) (g : G K (k + l)) : ℂ := ∑' γ : Flag K k l, sec N F (rat K (dual γ.out⁻¹) * g)

structure IsDatum (N : ℕ) (F : G K k × G K l → ℂ) : Prop where
  continuous : Continuous F
  level : OfLevel₂ N F
  automorphic : ∀ γ δ m, F ((rat K γ, rat K δ) * m) = F m

omit [NumberField K] in
private theorem mk_dual_eq {γ δ : GL (Fin (k + l)) K} :
    (QuotientGroup.mk (dual γ⁻¹) : Flag K k l) = QuotientGroup.mk (dual δ⁻¹) ↔ b₁₂ (δ * γ⁻¹) = 0 := by
  rw [QuotientGroup.eq, ← map_inv, ← map_mul, ← mul_inv_rev, mem_parabolic, val_dual, inv_inv]
  refine ⟨fun h => Matrix.ext fun i j => h (Fin.natAdd k j) (Fin.castAdd l i) i.2 (Nat.le_add_right ..), fun h i j => ?_⟩
  cases i using Fin.addCases <;> cases j using Fin.addCases <;> intro a b
  case right.left i j => exact congrFun₂ h j i
  all_goals simp only [Fin.val_castAdd, Fin.val_natAdd] at a b; omega

private theorem IsDatum.term (hF : IsDatum N F) (γ : GL (Fin (k + l)) K) (g) :
    sec N F (rat K (dual (QuotientGroup.mk (dual γ⁻¹) : Flag K k l).out⁻¹) * g) = sec N F (rat K γ * g) := by
  generalize e : dual (QuotientGroup.mk (dual γ⁻¹) : Flag K k l).out⁻¹ = δ
  obtain ⟨m, h⟩ := exists_hasLevi ((mk_dual_eq (γ := γ) (δ := δ)).1 (by simp [← e]))
  rw [← inv_mul_cancel_right δ γ, map_mul, mul_assoc,
    sec_mul hF.level (show HasLevi (rat K _) (rat K m.1, rat K m.2) from h.map _)]
  simp only [hF.automorphic]

theorem IsDatum.isAutomorphic (hF : IsDatum N F) : IsAutomorphic (eis N F) := fun δ g => by
  refine (tsum_congr fun γ => ?_).trans ((MulAction.toPerm (dual δ⁻¹)).tsum_eq _)
  rw [← mul_assoc, ← map_mul, ← hF.term, MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out]
  simp

theorem ofLevel_eis (F : G K k × G K l → ℂ) : OfLevel N (eis N F) := fun κ a b g => by
  simp only [eis, ← mul_assoc, ofLevel_sec F κ a b]

theorem IsDatum.measurable (hF : IsDatum N F) (hN : 0 < N) : Measurable (eis N F) :=
  have : Countable (Flag K k l) := Quotient.countable
  .tsum fun _ => (measurable_sec hN hF.level hF.1).comp (continuous_const_mul _).measurable

theorem exists_of_eis_ne_zero (h : eis N F g ≠ 0) : ∃ m, F m ≠ 0 ∧ degree g = degree m.1 + degree m.2 := by
  obtain ⟨γ, ne⟩ := not_forall.1 fun k => h ((tsum_congr k).trans tsum_zero)
  obtain ⟨m, h, ne⟩ := exists_of_sec_ne_zero ne
  exact ⟨m, ne, by simpa only [degree_mul, degree_rat, zero_add] using h.degree_eq⟩

variable (K k l) in
theorem exists_summable_and_norm_eisenstein_le (c : ℕ) : ∃ C : ℕ, ∀ᶠ P : ℕ in divisible, ∀ N ≥ 2, ∀ F : G K k × G K l → ℂ,
    (∀ m, F m ≠ 0 → degree m.2 ≤ c * log P) → ∀ g, Tame (c * log P) g →
    (Summable fun γ : Flag K k l => sec N F (rat K (dual γ.out⁻¹) * g)) ∧
      ∀ M, (∀ γ, ‖sec N F (rat K γ * g)‖ ≤ M) → ‖eis N F g‖ ≤ P ^ C * M := by
  obtain ⟨C, count⟩ := count_sublattices K k l c
  refine ⟨C, ?_⟩
  filter_upwards [count, eventually_dvd (N₀ := (k + l + 1) * 2) (by omega), eventually_ge_nat 1] with P count dvd pos N hN F hF g hg
  obtain ⟨s, card, mem⟩ := count (dual g) (slopesLE_dual.2 hg.2) (slopesGE_dual.2 (by simpa using hg.1))
  have zero : ∀ γ ∉ s, sec N F (rat K (dual γ.out⁻¹) * g) = 0 := fun γ => not_imp_comm.1 fun ne => by
    obtain ⟨m, ⟨p, c, hp, hc, e⟩, ne⟩ := exists_of_sec_ne_zero ne
    obtain ⟨x, rfl⟩ := hp.exists_eq
    refine γ.out_eq' ▸ mem γ.out x (dual m.1, dual m.2) _ (ball_mono dvd pos
      (dual_mem_ball (near_subset_ball hN le_rfl hc.1) (Nat.le_succ _))) ?_ (by simpa using hF m ne)
    simpa only [map_mul, dual_rat, dual_dual, dual_levi] using congrArg dual e
  refine ⟨summable_of_ne_finset_zero zero, fun M le => ?_⟩
  rw [eis, tsum_eq_sum zero]
  refine (norm_sum_le_of_le _ fun _ _ => le _).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (mod_cast card) ((norm_nonneg _).trans (le 1))

variable {A : ℝ × ℝ → ℂ} {β : Place K → Fin k → ℂ} {τ : Place K → Fin l → ℂ} {φ₁ : G K k → ℂ} {φ₂ : G K l → ℂ}

private theorem norm_eisenstein_le_of_section_bound (hN : 2 ≤ N) (hA : IsWeight A) (φ₁ φ₂) (g : G K (k + l)) : ∃ C : ℝ, ∀ x,
    (Summable fun γ : Flag K k l => sec N (product φ₁ φ₂ A) (rat K (dual γ.out⁻¹) * (upper x * g))) ∧
      ∀ M, (∀ γ, ‖sec N (product φ₁ φ₂ A) (rat K γ * (upper x * g))‖ ≤ M) → ‖eis N (product φ₁ φ₂ A) (upper x * g)‖ ≤ C * M := by
  obtain ⟨D, hD⟩ := hA.2.bddAbove_image continuous_snd.continuousOn
  obtain ⟨C, h⟩ := exists_summable_and_norm_eisenstein_le K k l (3 * dK K + 1)
  obtain ⟨P, h, mem, le, large⟩ := (h.and ((eventually_mem_ball g).and ((eventually_ge_nat (k + l)).and (eventually_ge (Real.exp D))))).exists
  have := Real.log_natCast_nonneg P
  refine ⟨_, fun x => h N hN _ (fun m ne => (hD ⟨_, subset_tsupport _ (weight_ne_zero ne), rfl⟩).trans ?_) _
    ((tame_upper_mul mem le x).mono (by push_cast; linarith))⟩
  exact ((Real.le_log_iff_exp_le ((Real.exp_pos D).trans_le large)).2 large).trans (le_mul_of_one_le_left this (by simp))

theorem IsDatum.eis_eq (hF : IsDatum N F) (hN : 20 ≤ N) (hg : g ∈ unipotent (k + l) (Adele K)) (hy : y ∈ near K (k + l) N) :
    eis N F (g * y) = ∑' q : Fin k → Fin l → K, sec N F (rat K (shear q) * (g * y)) := by
  have inj : Function.Injective fun q : Fin k → Fin l → K => (QuotientGroup.mk (dual (shear q)⁻¹) : Flag K k l) := fun q q' e => by
    have := mk_dual_eq.1 e.symm
    rw [← shear_neg, ← shear_add, b₁₂_shear] at this
    exact add_neg_eq_zero.1 (Matrix.of.injective this)
  refine (inj.tsum_eq fun γ ne => ?_).symm.trans (tsum_congr fun q => hF.term _ _)
  obtain ⟨m, h, -⟩ := exists_of_sec_ne_zero ne
  obtain ⟨q, _, hq⟩ := exists_hasLevi_mul_shear (h.isUnit hN hg hy)
  exact ⟨-q, ((mk_dual_eq (δ := dual γ.out⁻¹)).2 (by rw [shear_neg, inv_inv]; exact hq.2)).trans (by simp)⟩

private theorem triangular {R X : Type} [Ring R] [AddCommGroup X] [Module R X] [MeasurableSpace X] [MeasurableAdd₂ X]
    {μ : Measure X} [SigmaFinite μ] {φ : X → X} (smul : ∀ r : R, Measurable fun x : X => r • x)
    (hφ : ∀ c, MeasurePreserving (fun t => φ (t + c)) μ μ) (c : Fin n → Fin n → R) (ρ : Fin n → ℕ)
    (hc : ∀ i j, ρ i ≤ ρ j → c i j = if i = j then 1 else 0) :
    MeasurePreserving (fun (x : Fin n → X) i => φ (∑ j, c i j • x j)) (.pi fun _ => μ) (.pi fun _ => μ) := by
  have meas : Measurable φ := by simpa using (hφ 0).1
  have eq (i j) (x : Fin n → X) (t) : ∑ a, c i a • Function.update x j t a = c i j • t + ∑ a ∈ .univ \ {j}, c i a • x a := by
    simp only [Function.apply_update fun a (y : X) => c i a • y, Finset.sum_update_of_mem (Finset.mem_univ j)]
  refine measurePreserving_triangular ρ (CompatibilityTheory.measurable_pi_lambda _ fun i => meas.comp
    (Finset.measurable_sum _ fun j _ => (smul _).comp (measurable_pi_apply j))) (fun i j ne le x t => ?_) fun i x => ?_
  · conv_rhs => rw [← Function.update_eq_self j x]
    simp only [eq, hc i j le, if_neg ne, zero_smul]
  · simpa only [eq, hc i i le_rfl, if_true, one_smul] using hφ _

private theorem conjBy_right {R : Type} [CommRing R] (b : GL (Fin l) R) (u : Fin k → Fin l → R) (i j) :
    conjBy (1, b) u i j = ∑ a, (b⁻¹).val a j • u i a := by
  rw [← Matrix.of_apply (conjBy _ u), of_conjBy, Units.val_one, Matrix.one_mul, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem conjBy_left {R : Type} [CommRing R] (m : GL (Fin k) R × GL (Fin l) R) (u : Fin k → Fin l → R) (i) :
    conjBy m u i = ∑ a, m.1.val i a • conjBy (1, m.2) u a := by
  ext j
  rw [← Matrix.of_apply (conjBy m u), show Matrix.of (conjBy m u) = m.1.val * Matrix.of (conjBy (1, m.2) u) by
    simp [of_conjBy, Matrix.mul_assoc]]
  simp [Matrix.mul_apply]

private theorem keep_right {μ : Measure (Adele K)} [SigmaFinite μ] {φ : Adele K → Adele K}
    (hφ : ∀ c, MeasurePreserving (fun t => φ (t + c)) μ μ) {b : G K l} (hb : b ∈ unipotent l (Adele K)) :
    MeasurePreserving (fun u i j => φ (conjBy ((1 : G K k), b) u i j)) (.pi fun _ => .pi fun _ => μ) (.pi fun _ => .pi fun _ => μ) := by
  convert measurePreserving_pi _ _ fun _ : Fin k => triangular (fun r => (continuous_const_mul r).measurable) hφ
    (fun i j => (b⁻¹).val j i) Fin.val fun i j le => (unipotent_iff_entries.1 (inv_mem hb) j i le).trans (if_congr eq_comm rfl rfl)
    using 1
  funext u i j
  exact congrArg φ (conjBy_right b u i j)

private theorem keep_conjBy (u₁ : m.1 ∈ unipotent k (Adele K)) (u₂ : m.2 ∈ unipotent l (Adele K)) :
    MeasurePreserving (conjBy m) (radicalMeasure K k l) (radicalMeasure K k l) := by
  have := (isTorus_vector K l).sigmaFinite
  have := (isTorus_vector K l).invariant
  have left := triangular (φ := id) (fun r : Adele K => (continuous_const_smul r).measurable)
    (measurePreserving_add_right (.pi fun _ : Fin l => adeleMeasure K)) (fun i j => m.1.val i j) (fun i => i.rev.val)
    fun i j le => unipotent_iff_entries.1 u₁ i j (Fin.rev_le_rev.1 le)
  unfold radicalMeasure
  convert left.comp (keep_right (φ := id) (measurePreserving_add_right (adeleMeasure K)) u₂) using 1
  exact funext₂ (conjBy_left m)

variable (K) in
private theorem exists_reduction : ∃ q : Adele K → K,
    ∀ c, MeasurePreserving (fun t => φK K (q (t + c)) + (t + c)) (torusMeasure K) (torusMeasure K) := by
  obtain ⟨D, hD, e, uniq, -⟩ := (isTorus_adele K).domain
  have := (isTorus_adele K).countable
  choose q mem uniq using uniq
  have meas : Measurable fun x => φK K (q x) + x := fun S hS => by
    convert MeasurableSet.iUnion fun a : K => (hS.inter hD).preimage (measurable_const_add (φK K a)) using 1
    exact Set.ext fun x => ⟨fun h => Set.mem_iUnion.2 ⟨q x, h, mem x⟩, fun h => by
      obtain ⟨a, h, h'⟩ := Set.mem_iUnion.1 h
      rwa [uniq x a h'] at h⟩
  refine ⟨q, fun c => ⟨meas.comp (measurable_add_const c), ?_⟩⟩
  have meas' : Measurable fun t => φK K (q (t + c)) + (t + c) := meas.comp (measurable_add_const c)
  refine Measure.ext fun S hS => (measureReal_eq_measureReal_iff).1 ?_
  rw [← integral_indicator_one hS, ← integral_indicator_one hS,
    integral_map meas'.aemeasurable (measurable_one.indicator hS).aestronglyMeasurable,
    (isTorus_adele K).integral_add (f := fun x => S.indicator (1 : Adele K → ℝ) (φK K (q x) + x)) fun a x => by
      rw [← uniq x (q (φK K a + x) + a) (by simpa only [map_add, add_assoc] using mem _), map_add, add_assoc], e]
  exact setIntegral_congr_fun hD fun x hx => by simp [← uniq x 0 (by simpa)]

private theorem integral_periods (u₁ : m.1 ∈ unipotent k (Adele K)) (u₂ : m.2 ∈ unipotent l (Adele K))
    {H : (Fin k → Fin l → Adele K) → ℂ} (meas : Measurable H) (int : Integrable (fun u => H (conjBy m u)) (radicalMeasure K k l)) :
    ∫ x, ∑' q : Fin k → Fin l → K, H ((fun i j => φK K (q i j)) + conjBy (1, m.2) x) ∂.pi (fun _ => vectorMeasure K l) =
      ∫ u, H (conjBy m u) ∂radicalMeasure K k l := by
  have T := (isTorus_vector K l).pi (Fin k)
  have := T.countable
  obtain ⟨r, hr⟩ := exists_reduction K
  have keep := keep_conjBy u₁ u₂
  have keep' := keep_right (k := k) (φ := fun x => φK K (r x) + x) hr u₂
  rw [← integral_map keep.aemeasurable meas.aestronglyMeasurable, keep.map_eq]
  refine Eq.trans ?_ (T.integral_tsum ((keep.integrable_comp meas.aestronglyMeasurable).1 int))
  conv_rhs => rw [← keep'.map_eq]
  have meas' : Measurable fun x => ∑' q : Fin k → Fin l → K, H ((fun i j => φK K (q i j)) + x) :=
    .tsum fun _ => meas.comp (measurable_const_add _)
  rw [integral_map keep'.aemeasurable meas'.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun x => ((Equiv.addRight fun i j => r (conjBy (1, m.2) x i j)).tsum_eq _).symm.trans ?_)
  exact tsum_congr fun q => congrArg H (funext₂ fun i j => by simp [add_assoc])

private theorem keep_halves {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (fun x : Fin (k + l) → X => (fun i => x (Fin.castAdd l i), fun i => x (Fin.natAdd k i)))
      (.pi fun _ => μ) (.prod (.pi fun _ => μ) (.pi fun _ => μ)) :=
  (measurePreserving_sumPiEquivProdPi fun _ => μ).comp (measurePreserving_piCongrLeft (fun _ => μ) finSumFinEquiv).symm

private theorem keep_blocks {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : Fin (k + l) → Fin (k + l) → X => ((fun i j => x (Fin.natAdd k i) (Fin.natAdd k j),
      fun i j => x (Fin.castAdd l i) (Fin.castAdd l j)), fun i j => x (Fin.castAdd l i) (Fin.natAdd k j)))
      (.pi fun _ => .pi fun _ => μ)
      (.prod (.prod (.pi fun _ => .pi fun _ => μ) (.pi fun _ => .pi fun _ => μ)) (.pi fun _ => .pi fun _ => μ)) := by
  have row := keep_halves (k := k) (l := l) μ
  have top := (measurePreserving_arrowProdEquivProdArrow _ _ (Fin k) _ _).comp (measurePreserving_pi _ _ fun _ : Fin k => row)
  have bottom := measurePreserving_pi _ _ fun _ : Fin l => measurePreserving_snd.comp row
  exact (measurePreserving_prodAssoc _ _ _).symm.comp (Measure.measurePreserving_swap.comp ((top.prod bottom).comp (keep_halves _)))

structure IsVector (N : ℕ) (β : Place K → Fin n → ℂ) (φ : G K n → ℂ) : Prop extends IsForm N β φ where
  bounded : ∃ M, ∀ g, ‖φ g‖ ≤ M
  level : OfLevel N φ
  ne_zero : ∀ v, ¬Divides v N → ∀ i, β v i ≠ 0

theorem IsVector.isModel {β : Place K → Fin n → ℂ} {φ : G K n → ℂ} (h : IsVector N β φ) : IsModel N β (whittaker φ) := by
  have level : OfLevel N (whittaker φ) := fun κ a b g => by simp only [← whittaker_mul_right, h.level κ a b]
  refine ⟨continuous_whittaker h.continuous, h.bounded.imp fun M le g => norm_whittaker_le fun _ => le _, level, h.ne_zero,
    fun v hv => ⟨level.isSpherical v hv, fun ϖ hϖ i hi g => ?_⟩, fun u hu g => ?_⟩
  · simp only [← whittaker_const_mul, ← (h.eigen v hv).eq ϖ hϖ i hi, heckeAt, finsum_mem_eq_finite_toFinset_sum _ (finite_orbit' _),
      ← whittaker_mul_right]
    exact (whittaker_sum _ (fun _ _ => h.continuous.comp (continuous_mul_const _)) g).symm
  · obtain ⟨x, rfl⟩ := mem_unipotent_iff_exists.1 hu
    rw [h.automorphic.fixedBy.whittaker_upper h.continuous, superSum_upper, mul_comm, ← mul_assoc, psi_mul_conj, one_mul]

variable (h₁ : IsVector N β φ₁) (h₂ : IsVector N τ φ₂)
include h₁ h₂

theorem isDatum_product (hA : IsWeight A) : IsDatum N (product φ₁ φ₂ A) :=
  ⟨continuous_product h₁.continuous h₂.continuous hA.1, ofLevel_product h₁.level h₂.level A,
    fun γ δ m => by simp [product, degrees, h₁.automorphic γ, h₂.automorphic δ]⟩

theorem whittaker_eis (hN : IsLarge K l N) (hy : y ∈ near K (k + l) N) (one : ∀ v, component v y = 1) (hA : IsWeight A) :
    whittaker (eis N (product φ₁ φ₂ A)) y = ∫ u, integrand N (product (whittaker φ₁) (whittaker φ₂) A) y u ∂radicalMeasure K k l := by
  have hF := isDatum_product h₁ h₂ hA
  have large := hN.le
  obtain ⟨M, hM⟩ := hA.bounded (N := N) h₁.bounded h₂.bounded
  obtain ⟨C, hC⟩ := norm_eisenstein_le_of_section_bound (N := N) (by omega) hA φ₁ φ₂ y
  obtain ⟨T, compact, sub⟩ := exists_compact_support hN hy one hA
  let f (g : G K (k + l)) := sec N (product φ₁ φ₂ A) (g * y) * psi K (superSum g.val)
  let Φ (g : G K (k + l)) := eis N (product φ₁ φ₂ A) (g * y) * psi K (superSum g.val)
  have char := (continuous_psi.comp (continuous_superSum_val (K := K) (n := k + l))).measurable
  have mf : Measurable f := ((measurable_sec (by omega) hF.level hF.1).comp (continuous_mul_const y).measurable).mul char
  have mΦ : Measurable Φ := ((hF.measurable (by omega)).comp (continuous_mul_const y).measurable).mul char
  have bound (g) : ‖f g‖ ≤ M * 1 := norm_mul_le_of_le (hM _) (norm_psi _).le
  have cl : Continuous (levi : G K k × G K l → _) := Continuous.of_coeHom_comp
    (((Units.continuous_val.comp continuous_fst).matrix_fromBlocks continuous_const continuous_const
      (Units.continuous_val.comp continuous_snd)).matrix_submatrix _ _)
  have supp {x x' u} (ne : f (levi (upper x, upper x') * shear u) ≠ 0) : u ∈ T := by
    replace ne := left_ne_zero_of_mul ne
    rw [mul_assoc, sec_mul hF.level (hasLevi_levi _)] at ne
    obtain ⟨m, h, ne⟩ := exists_of_sec_ne_zero ne
    exact sub u m h (by simpa [degrees] using weight_ne_zero ne)
  let Z := ((Fin l → Fin l → Adele K) × (Fin k → Fin k → Adele K)) × (Fin k → Fin l → Adele K)
  have c₁ : Continuous fun z : Z => upper z.1.2 := continuous_upper.comp continuous_fst.snd
  have c₂ : Continuous fun z : Z => upper z.1.1 := continuous_upper.comp continuous_fst.fst
  have c₃ : Continuous fun z : Z => shear z.2 := continuous_shear.comp continuous_snd
  have keep := keep_blocks (k := k) (l := l) (torusMeasure K)
  have meas : Measurable fun z : Z => Φ (levi (1, upper z.1.1) * shear z.2 * levi (upper z.1.2, 1)) :=
    mΦ.comp (((cl.comp (continuous_const.prodMk c₂)).mul c₃).mul (cl.comp (c₁.prodMk continuous_const))).measurable
  have split := integral_map keep.aemeasurable meas.aestronglyMeasurable
  rw [keep.map_eq, integral_prod _ (.of_bound meas.aestronglyMeasurable (C * M * 1) (.of_forall fun z => by
    obtain ⟨x, e⟩ := mem_unipotent_iff_exists.1 (mul_mem (mul_mem (levi_mem (m := (1, upper z.1.1)) (one_mem _) (upper_mem _))
      (shear_mem z.2)) (levi_mem (m := (upper z.1.2, 1)) (upper_mem _) (one_mem _)))
    rw [← e]
    exact norm_mul_le_of_le ((hC x).2 M fun _ => hM _) (norm_psi _).le))] at split
  have swap := integral_integral_swap (μ := (matrixMeasure K l).prod (matrixMeasure K k)) (ν := radicalMeasure K k l)
    (f := fun x u => f (levi (upper x.2, upper x.1) * shear u)) (integrable_of_support (s := Set.univ ×ˢ T)
      (mf.comp ((cl.comp (c₁.prodMk c₂)).mul c₃).measurable) (fun _ => bound _) (fun _ ne => ⟨trivial, supp ne⟩)
      (by rw [Measure.prod_prod, measure_univ, one_mul]; exact compact.measure_ne_top))
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans (split.symm.trans ((integral_congr_ae (.of_forall fun x => ?_)).trans
    (swap.trans (integral_congr_ae (.of_forall fun u => ?_)))))
  · exact Eq.trans (by simp only [Φ, superSum_upper]) (congrArg Φ (upper_eq_shear_mul x))
  · have h := integral_periods (m := (upper x.2, upper x.1)) (upper_mem _) (upper_mem _)
      (H := fun u => f (shear u * levi (upper x.2, upper x.1))) (mf.comp (continuous_shear.mul_const _).measurable)
    simp only [← levi_mul_shear] at h
    refine (integral_congr_ae (.of_forall fun w => ?_)).trans (h (integrable_of_support
      (mf.comp (continuous_shear.const_mul _).measurable) (fun _ => bound _) (fun _ => supp) compact.measure_ne_top))
    simp only [levi_mul_shear, shear_add, mul_assoc, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one]
    have mem := mul_mem (shear_mem (conjBy (1, upper x.1) w)) (levi_mem (m := (upper x.2, upper x.1)) (upper_mem _) (upper_mem _))
    generalize shear (conjBy (1, upper x.1) w) * levi (upper x.2, upper x.1) = g at mem
    simp only [Φ, f, hF.eis_eq (by omega) mem hy, ← tsum_mul_right]
    refine tsum_congr fun q => ?_
    rw [superSum_mul (shear_mem _) mem, AddChar.map_add_eq_mul, ← show rat K (shear q) = _ from map_shear _ q, psi_superSum_rat,
      one_mul, mul_assoc]
  · simp only [f, integrand, mul_assoc, sec_mul hF.level (hasLevi_levi _)]
    unfold sec
    split_ifs with h
    swap; · simp
    generalize h.choose = m
    conv_rhs => rw [product, mul_comm (whittaker φ₁ _), whittaker, whittaker, ← integral_prod_mul, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [superSum_mul (levi_mem (m := (upper x.2, upper x.1)) (upper_mem _) (upper_mem _)) (shear_mem u), superSum_levi,
      superSum_upper, AddChar.map_add_eq_mul, product, degrees, Prod.fst_mul, Prod.snd_mul, degree_mul, degree_upper, zero_add, corner]
    ring

def total (N : ℕ) (a : Place K → Fin n → ℂ) (β : Place K → Fin k → ℂ) (τ : Place K → Fin l → ℂ) (X : ℝ) (A : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  spread X (inverse N β τ) (-1, 1) (spread X (coefficient (tensor (off N a) β)) (1, 0) (spread X (coefficient (tensor (off N a) τ)) (0, 1) A))

theorem whittaker_raise_eis {a : Place K → Fin n → ℂ} {X : ℝ} (ha : IsUnitary a) (hN : IsLarge K l N) (hy : y ∈ near K (k + l) N)
    (one : ∀ v, component v y = 1) (hA : IsWeight A) (pos : 0 ≤ X) (sum : ∀ s, A s ≠ 0 → s.1 + s.2 ≤ degree y + X)
    (snd : ∀ s, A s ≠ 0 → s.2 + 1 ≤ X) : whittaker (raise (off N a) (eis N (product φ₁ φ₂ A))) y =
      ∫ u in piece k l N 0, integrand N (product (whittaker φ₁) (whittaker φ₂) (total N a β τ X A)) y u ∂radicalMeasure K k l := by
  rw [total, ← integral_integrand hN hy one h₁.isModel h₂.isModel ((hA.spread ..).spread ..) fun s ne => by
    obtain ⟨t, -, ne⟩ := exists_of_spread_ne_zero ne
    obtain ⟨t', pos, ne⟩ := exists_of_spread_ne_zero ne
    have := snd _ ne
    simp at this; linarith, ← whittaker_eis h₁ h₂ hN hy one ((hA.spread ..).spread ..)]
  refine integral_congr_ae (.of_forall fun x => congrArg (· * _) ?_)
  have deg : DegreeLE (degree y + X) (eis N (product φ₁ φ₂ A)) := fun g ne =>
    let ⟨m, ne, e⟩ := exists_of_eis_ne_zero ne
    e.trans_le (sum _ (weight_ne_zero ne))
  have series (g) : HasSum (fun γ : Flag K k l => sec N (product φ₁ φ₂ A) (rat K (dual γ.out⁻¹) * g)) (eis N (product φ₁ φ₂ A) g) :=
    Summable.hasSum (by simpa only [upper_zero, one_mul] using ((norm_eisenstein_le_of_section_bound (N := N) (by linarith [hN.le]) hA φ₁ φ₂ g).choose_spec 0).1)
  rw [raise_eq_act (x := X) deg _ (by simp), ← (hasSum_act _ series _).tsum_eq]
  refine tsum_congr fun γ => ?_
  rw [← raise_sec (omits_off N a) (norm_off_le (fun v i => (ha v i).le) N) h₁.level h₂.level h₁.eigen h₂.eigen sum pos (by simp),
    raise_left, raise_eq_act (D := degree y + X) (x := X) (fun g ne => by simpa using degreeLE_sec sum _ ne) _ (by simp)]

end FontaineMazurTheory.Automorphy.Eisenstein
