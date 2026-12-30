import Gln.PadicHodgeTheory.PeriodRings.FirstGapBounds
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.PadicHodgeTheory.PeriodRings.LogarithmEigenvectors

open WittVector NNReal Filter Topology
noncomputable section
namespace PeriodRingTheory

theorem cauchySeq_of_le {A : Type} [SeminormedAddCommGroup A] {f : ℕ → A} {e : ℕ → ℝ≥0} {c : ℝ≥0}
    (h : Tendsto e atTop (𝓝 0)) (hf : ∀ k l, ‖f k - f l‖₊ ≤ c * (e k + e l)) : CauchySeq f := by
  refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun q => (dist_eq_norm ..).trans_le (NNReal.coe_le_coe.2 (hf q.1 q.2))) ?_)
  rw [← prod_atTop_atTop_eq]
  simpa using NNReal.tendsto_coe.2 (((h.comp tendsto_fst).add (h.comp tendsto_snd)).const_mul c)

variable {p : ℕ} [Fact p.Prime] {O K : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "R" => AlgClosureIntegers O K
local notation "C" => CompletedAlgebraicClosure O K
local notation "B" => BB p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K)
local notation "Q" => PeriodFractionField p O K

variable {U : Subgroup (GalK K)} {ϖ : PreTilt (AlgClosureIntegers O K) p}
  {E : Polynomial (Ainf p (AlgClosureIntegers O K))} (hK : IsKummer U ϖ E)

local notation "H" => Hin O U
local notation "H∞" => KummerTowerSubgroup U ϖ

def PositiveTeichmullerRootSum (ϖ : PreTilt R p) (n : ℕ) (b : ℤ →₀ K0 p O K) : B :=
  b.sum fun i x => if 0 < i then x * ιb p R C (teichmuller p (rt n ϖ)) ^ i.toNat else 0

theorem YY_map_sub (n : ℕ) (b b' : ℤ →₀ K0 p O K) : PositiveTeichmullerRootSum ϖ n (b - b') = PositiveTeichmullerRootSum ϖ n b - PositiveTeichmullerRootSum ϖ n b' :=
  Finsupp.sum_sub_index fun i x y => by split_ifs <;> simp [sub_mul]

theorem smul_positiveTeichmullerRootSum {g : GalK K} (hg : g ∈ H∞) (n : ℕ) (b : ℤ →₀ K0 p O K) :
    g • PositiveTeichmullerRootSum ϖ n b = PositiveTeichmullerRootSum ϖ n b := by
  rw [PositiveTeichmullerRootSum, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [smul_mul', smul_pow', smul_K0 hg.1.2 (b i).2, smul_Pol hg (teichmuller_root_mem_iSup_Pol ϖ n)]
  · exact smul_zero g

theorem teichmuller_tiltRoot_add_pow (x : PreTilt R p) (n k : ℕ) :
    ιb p R C (teichmuller p (rt (n + k) x)) ^ p ^ k = ιb p R C (teichmuller p (rt n x)) := by
  rw [← map_pow, ← map_pow, ← map_pow,
    show rt (n + k) (x ^ p ^ k) = rt n (rt k x ^ p ^ k) by simp [rt, pow_add], tiltRoot_pow₃]

theorem exists_level_up (η : PreTilt R p) (n k : ℕ) (b : ℤ →₀ K0 p O K) : ∃ b' : ℤ →₀ K0 p O K,
    dX ϖ η (n + k) b' = dX ϖ η n b ∧ PositiveTeichmullerRootSum ϖ (n + k) b' = PositiveTeichmullerRootSum ϖ n b ∧ ∀ i, b' (p ^ k * i) = b i := by
  have h0 : (0 : ℤ) < p ^ k := pow_pos (Int.natCast_pos.2 (Fact.out : p.Prime).pos) k
  have hi : Function.Injective fun i : ℤ => p ^ k * i := mul_right_injective₀ h0.ne'
  have ht (x : PreTilt R p) (i : ℤ) : tz x (n + k) (p ^ k * i) = tz x n i := by
    rw [tz, tz, ← teichmuller_tiltRoot_add_pow x n k, map_pow, ← zpow_natCast, ← zpow_mul, Nat.cast_pow]
  refine ⟨b.mapDomain _, ?_, ?_, Finsupp.mapDomain_apply_of_injective hi b⟩
  · rw [dX, dX, Finsupp.sum_mapDomain_index_inj hi]
    simp [term, ht, h0.ne']
  · rw [PositiveTeichmullerRootSum, PositiveTeichmullerRootSum, Finsupp.sum_mapDomain_index_inj hi]
    refine Finsupp.sum_congr fun i _ => if_ctx_congr (by simp [h0]) (fun h => ?_) fun _ => rfl
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
    rw [← teichmuller_tiltRoot_add_pow ϖ n k, ← pow_mul]
    norm_cast

theorem YY_map_add (n : ℕ) (b b' : ℤ →₀ K0 p O K) : PositiveTeichmullerRootSum ϖ n (b + b') = PositiveTeichmullerRootSum ϖ n b + PositiveTeichmullerRootSum ϖ n b' :=
  Finsupp.sum_add_index' (by simp) fun i x y => by split_ifs <;> simp [add_mul]

theorem fractionFieldFrobenius_term {η : PreTilt R p} (h1 : sharp p R C η = 1) (n : ℕ) (i : ℤ) :
    fractionFieldFrobenius (term ϖ η (n + 1) i) = algebraMap B Q (if i = 0 then p else 1) * term ϖ η n i := by
  have hη : ‖sharp p R C (η - 1)‖ < 1 := by
    have : ‖sharp p R C _ - _‖ ≤ _ := norm_sharp_add_sub' (η - 1) 1
    rw [sub_add_cancel, h1, map_one, sub_add_cancel_right, norm_neg] at this
    exact this.trans_lt (IsC.norm_p R)
  have e : fr (lg p R C η) = p * lg p R C η := by simpa [Eig, pB] using eigenvector_teichmullerLog hη
  rw [term, term]
  split_ifs
  · rw [fractionFieldFrobenius_algebraMap, e, map_mul]
  · rw [map_mul, map_sub, map_one, map_one, fractionFieldFrobenius_teichmuller_zpow, fractionFieldFrobenius_teichmuller_zpow, one_mul]

theorem frobenius_teichmuller_tiltRoot (x : PreTilt R p) (n : ℕ) : (fr : B →+* B)
    (ιb p R C (teichmuller p (rt (n + 1) x))) = ιb p R C (teichmuller p (rt n x)) := by
  rw [fr_ιB, ← tiltRoot_succ_pow₂ n x, frobenius_eq_map_frobenius, WittVector.map_teichmuller,
    frobenius_def]

theorem dX_single_eq_mul_term (η : PreTilt R p) (n : ℕ) (i : ℤ) (x : K0 p O K) :
    dX ϖ η n (.single i x) = algebraMap B Q x * term ϖ η n i :=
  Finsupp.sum_single_index (by simp)

theorem YY_single_eq_ite (n : ℕ) (i : ℤ) (x : K0 p O K) : PositiveTeichmullerRootSum ϖ n (.single i x) =
    if 0 < i then x * ιb p R C (teichmuller p (rt n ϖ)) ^ i.toNat else 0 :=
  Finsupp.sum_single_index (by simp)

theorem fractionFieldFrobenius_coboundary_single {η : PreTilt R p} (h1 : sharp p R C η = 1) (n : ℕ) {i : ℤ} {x y : K0 p O K}
    (hy : (y : B) = fr (x : B) * if i = 0 then (p : B) else 1) :
    fractionFieldFrobenius (dX ϖ η (n + 1) (.single i x)) = dX ϖ η n (.single i y) := by
  rw [dX_single_eq_mul_term, dX_single_eq_mul_term, map_mul, fractionFieldFrobenius_algebraMap, fractionFieldFrobenius_term h1, ← mul_assoc, ← map_mul]
  exact congrArg (algebraMap B Q · * _) hy.symm

theorem frobenius_positiveTeichmullerRootSum_single (n : ℕ) {i : ℤ} {x y : K0 p O K}
    (hy : (y : B) = fr (x : B) * if i = 0 then (p : B) else 1) :
    fr (PositiveTeichmullerRootSum ϖ (n + 1) (.single i x)) = PositiveTeichmullerRootSum ϖ n (.single i y) := by
  rw [YY_single_eq_ite, YY_single_eq_ite]
  split_ifs with h
  · rw [if_neg h.ne', mul_one] at hy
    rw [map_mul, map_pow, frobenius_teichmuller_tiltRoot, ← hy]
  · rw [map_zero]

theorem exists_fr_coeff {η : PreTilt R p} (h1 : sharp p R C η = 1) (n : ℕ) (b : ℤ →₀ K0 p O K) :
    ∃ b' : ℤ →₀ K0 p O K, fractionFieldFrobenius (dX ϖ η (n + 1) b) = dX ϖ η n b' ∧ fr (PositiveTeichmullerRootSum ϖ (n + 1) b) = PositiveTeichmullerRootSum ϖ n b' ∧
      ∀ i, (b' i : B) = fr (b i : B) * if i = 0 then (p : B) else 1 := by
  induction b using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp [dX, PositiveTeichmullerRootSum]⟩
  | add f g hf hg =>
    obtain ⟨f', hf, hf', hf''⟩ := hf
    obtain ⟨g', hg, hg', hg''⟩ := hg
    simp only [coboundary_eq_linearCombination, map_add] at hf hg ⊢
    exact ⟨f' + g', by rw [hf, hg, map_add], by rw [YY_map_add, YY_map_add, map_add, hf', hg'],
      fun i => by simp only [Finsupp.add_apply, Subring.coe_add, hf'', hg'', map_add, add_mul]⟩
  | single i x =>
    obtain ⟨y, hy⟩ : ∃ y : K0 p O K, (y : B) = fr (x : B) * if i = 0 then (p : B) else 1 :=
      ⟨⟨_, mul_mem (fr_mem_K0 x.2) (by split_ifs <;> simp)⟩, rfl⟩
    refine ⟨.single i y, ?_, ?_, fun j => ?_⟩
    · exact fractionFieldFrobenius_coboundary_single h1 n hy
    · exact frobenius_positiveTeichmullerRootSum_single n hy
    · obtain rfl | h := eq_or_ne i j
      · rw [Finsupp.single_eq_same, Finsupp.single_eq_same, hy]
      · simp [h]

theorem exists_fr_pow_coeff {η : PreTilt R p} (h1 : sharp p R C η = 1) (n k : ℕ)
    (b : ℤ →₀ K0 p O K) : ∃ b' : ℤ →₀ K0 p O K, (fractionFieldFrobenius ^ k) (dX ϖ η (n + k) b) = dX ϖ η n b' ∧
      fr^[k] (PositiveTeichmullerRootSum ϖ (n + k) b) = PositiveTeichmullerRootSum ϖ n b' ∧
      ∀ i, (b' i : B) = (if i = 0 then (p : B) ^ k else 1) * fr^[k] (b i : B) := by
  induction k generalizing b with
  | zero => exact ⟨b, rfl, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨b', e, e', e''⟩ := exists_fr_coeff (ϖ := ϖ) h1 (n + k) b
    obtain ⟨b'', f, f', f''⟩ := ih b'
    refine ⟨b'', ?_, ?_, fun i => ?_⟩
    · rw [pow_succ, RingHom.coe_mul, Function.comp_apply, ← add_assoc, e, f]
    · rw [Function.iterate_succ_apply, ← add_assoc, e', f']
    · rw [f'', e'', Function.iterate_succ_apply]
      split_ifs
      · rw [mul_comm (fr _), ← pow_one (p : B), fr_iterate_p_mul]
        ring
      · rw [mul_one]

theorem exists_frob {η : PreTilt R p} (h1 : sharp p R C η = 1) (h a n : ℕ) (b : ℤ →₀ K0 p O K) :
    ∃ β : ℤ →₀ K0 p O K,
      dX ϖ η (n + h) β = (fractionFieldFrobenius ^ h) (dX ϖ η (n + h) b) - p ^ a * dX ϖ η (n + h) b ∧
      PositiveTeichmullerRootSum ϖ (n + h) β = fr^[h] (PositiveTeichmullerRootSum ϖ (n + h) b) - p ^ a * PositiveTeichmullerRootSum ϖ (n + h) b ∧
      (β 0 : B) = p ^ h * fr^[h] (b 0 : B) - p ^ a * b 0 ∧
      ∀ i ≠ 0, (β (p ^ h * i) : B) = fr^[h] (b i : B) - p ^ a * b (p ^ h * i) := by
  obtain ⟨b', e, e', e''⟩ := exists_fr_pow_coeff (ϖ := ϖ) h1 n h b
  obtain ⟨b'', f, f', f''⟩ := exists_level_up (ϖ := ϖ) η n h b'
  refine ⟨b'' - p ^ a • b, ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [dX_map_sub, f, e, coboundary_eq_linearCombination η _ (_ • _), map_nsmul, ← coboundary_eq_linearCombination]
    simp
  · have (m : ℕ) : PositiveTeichmullerRootSum ϖ (n + h) (m • b) = m * PositiveTeichmullerRootSum ϖ (n + h) b := by
      induction m with
      | zero => simp [PositiveTeichmullerRootSum]
      | succ m ih => simp [succ_nsmul, YY_map_add, ih, add_mul]
    rw [YY_map_sub, f', e', this]
    simp
  · have := f'' 0
    rw [mul_zero] at this
    simp [this, e'']
  · simp [f'', e'', hi]

theorem normAt_frobenius_iterate_K0 {P : ℝ} (hP : 1 ≤ P) (h : ℕ) (y : K0 p O K) :
    nv P (algebraMap B Q (fr^[h] (y : B))) = nv P (algebraMap B Q y) := by
  rw [Function.Semiconj.iterate_right (fun y => (fractionFieldFrobenius_algebraMap y).symm) h (y : B), ← RingHom.coe_pow,
    normAt_fractionFrobenius_pow h hP, normAt_K0_eq_nnnorm hP, normAt_K0_eq_nnnorm (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le)) hP)]

theorem smul_positiveTeichmullerRootSum_sub {τ : GalK K} (hτ : τ ∈ inertia O K) (n : ℕ) (b : ℤ →₀ K0 p O K) :
    algebraMap B Q (τ • PositiveTeichmullerRootSum ϖ n b - PositiveTeichmullerRootSum ϖ n b + b 0 * lg p R C (kummerCocycle₄ ϖ τ)) = dX ϖ (kummerCocycle₄ ϖ τ) n b -
      b.sum fun i y => if i < 0 then algebraMap B Q y * term ϖ (kummerCocycle₄ ϖ τ) n i else 0 := by
  rw [show (b 0 : B) * lg p R C (kummerCocycle₄ ϖ τ) =
      b.sum fun i y => if i = 0 then y * lg p R C (kummerCocycle₄ ϖ τ) else 0 by
    rw [Finsupp.sum_ite_eq']
    split_ifs with h0
    exacts [rfl, by simp [Finsupp.notMem_support_iff.1 h0]]]
  simp only [dX, PositiveTeichmullerRootSum, Finsupp.sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain h0 | rfl | h0 := lt_trichotomy i 0
  · simp [h0, h0.ne, h0.not_gt]
  · simp [term]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0.le
    rw [if_pos h0, if_neg h0.ne', if_neg h0.not_gt, term, if_neg h0.ne', smul_mul', smul_pow',
      smul_K0 hτ (b j).2, smul_ιb, map_teichmuller, MulSemiringAction.toRingHom_apply, smul_tiltRoot,
      smul_eq_kummerCocycle_mul]
    simp only [tz, map_mul, map_sub, map_pow, zpow_natCast, Int.toNat_natCast, add_zero]
    ring

include hK

theorem exists_norm_positiveTeichmullerRootSum_le {η : PreTilt R p} (h1 : sharp p R C η = 1)
    (hη : IsPrimitiveRoot (sharp p R C (rt 1 η)) p) {P : ℝ} (hP : Gap p 0 P) (hi : Irrational P) :
    ∃ c : ℝ≥0, ∀ n b, ‖fr (PositiveTeichmullerRootSum ϖ n b)‖₊ ≤ c * nv P (dX ϖ η n b) ∧
      ‖(b 0 : B)‖₊ ≤ c * nv P (dX ϖ η n b) := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  obtain ⟨c, hc⟩ := exists_gaussNorm_teichmuller_zpow_le hK h1 hη
  have h0 : nv P (term ϖ η 0 0) ≠ 0 := by
    rw [normAt_term_of_generator hK h1 hη hP]
    exact mul_ne_zero (pow_ne_zero _ (rad p R C).2.1.ne') (NNReal.rpow_pos hK.pos_lt.1).ne'
  refine ⟨max c (nv P (term ϖ η 0 0))⁻¹, fun n b => ?_⟩
  have key (i : ℤ) : ‖(b i : B)‖₊ * nv P (term ϖ η n i) ≤ nv P (dX ϖ η n b) := by
    simpa [nv, ← normAt_K0_eq_nnnorm hP.1] using normAt_mul_term_le_normAt_dX_mul hK h1 hη (Nat.zero_le n) hP hP hi b i
  constructor
  · rw [← exists_nrm.choose_spec.1, ← normAt_algebraMap le_rfl, ← fractionFieldFrobenius_algebraMap, normAt_fractionFrobenius le_rfl, mul_one, PositiveTeichmullerRootSum,
      Finsupp.sum, map_sum]
    refine Valuation.map_sum_le _ fun i _ => ?_
    split_ifs with h
    · rw [map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg h.le, map_mul, ← nv, normAt_K0_eq_nnnorm hp]
      refine (mul_le_mul_right (hc P hP n i h) _).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul' (le_max_left ..) (key i)
    · simp
  · exact ((le_inv_mul_iff₀' h0.bot_lt).2 (key 0)).trans (mul_le_mul_left (le_max_right ..) _)

theorem exists_gaussNorm_negative_part_le {h : ℕ} (hh : 0 < h) {a : ℕ} {x : B} {τ : GalK K} (hτ : τ ∈ H)
    (hη : IsPrimitiveRoot (sharp p R C (rt 1 (kummerCocycle₄ ϖ τ))) p) (he : Eig h a x) {P : ℝ}
    (hP : Gap p 0 P) (hi : Irrational P) : ∃ c : ℝ≥0, ∀ n b (ε : ℝ≥0),
      nv P (dX ϖ (kummerCocycle₄ ϖ τ) (n + h) b - algebraMap B Q x) ≤ ε →
      nv (p ^ h * P) (dX ϖ (kummerCocycle₄ ϖ τ) (n + h) b - algebraMap B Q x) ≤ ε →
      nv P (algebraMap B Q (τ • PositiveTeichmullerRootSum ϖ (n + h) b - PositiveTeichmullerRootSum ϖ (n + h) b + b 0 * lg p R C (kummerCocycle₄ ϖ τ) - x)) ≤
        c * ε := by
  have h1 := hK.sharp_kummerCocycle_eq_one_of_mem hτ.1
  have hp : p.Prime := Fact.out
  have hq : (2 : ℤ) ≤ p ^ h := le_trans (by exact_mod_cast hp.two_le)
    (le_self_pow₀ (by exact_mod_cast hp.one_le) hh.ne')
  obtain ⟨c, hc⟩ := exists_gaussNorm_term_le hK h1 hη
  refine ⟨max c 1, fun n b ε h₁ h₂ => ?_⟩
  obtain ⟨β, hβ, -, -, hβ'⟩ := exists_frob (ϖ := ϖ) h1 h a n b
  have hpa : nv P ((p : Q) ^ a) ≤ 1 := by
    rw [nv, map_pow, ← nv, normAt_p_eq_rad hP.1]
    exact pow_le_one' (rad p R C).2.2.le _
  have hβε : nv P (dX ϖ (kummerCocycle₄ ϖ τ) (n + h) β) ≤ ε := by
    have e := he.fractionFieldFrobenius_pow_eigenvector 1
    simp only [mul_one] at e
    rw [hβ, ← sub_sub_sub_cancel_right _ _ (p ^ a * algebraMap B Q x), ← mul_sub, ← e, ← map_sub]
    refine (nq P).map_sub_le ((normAt_fractionFrobenius_pow h hP.1 _).trans_le h₂) ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' hpa).trans h₁
  obtain ⟨N, hN⟩ := b.support.bddBelow
  have key (t : ℕ) : ∀ (m : ℕ) (i : ℤ), i < 0 → p ^ m * i < N + t →
      nv P (algebraMap B Q (b (p ^ m * i))) * nv P (term ϖ (kummerCocycle₄ ϖ τ) (n + h) i) ≤ c * ε := by
    induction t with
    | zero =>
      intro m i _ hm
      rw [Finsupp.notMem_support_iff.1 fun h => (hN h).not_gt (by simpa using hm)]
      simp
    | succ t ih =>
      intro m i hi0 hm
      have hj : (p : ℤ) ^ m * i < 0 :=
        mul_neg_of_pos_of_neg (pow_pos (Int.natCast_pos.2 hp.pos) m) hi0
      have e : (p : ℤ) ^ (h + m) * i = p ^ h * (p ^ m * i) := by ring
      have h3 := ih (h + m) i hi0 (by push_cast at hm; nlinarith)
      have h4 := normAt_mul_term_le_normAt_dX_mul hK h1 hη (n := n + h) zero_le hP hP hi β (p ^ (h + m) * i)
      rw [sub_self, zero_mul, NNReal.rpow_zero, mul_one, nv, map_mul] at h4
      rw [← normAt_frobenius_iterate_K0 hP.1 h, eq_add_of_sub_eq (hβ' _ hj.ne).symm, map_add, ← e]
      refine (mul_le_mul_left ((nq P).map_add _ _) _).trans ?_
      rw [max_mul]
      refine max_le ((mul_le_mul_right (hc P hP _ (h + m) i hi0 (by omega)) _).trans ?_) ?_
      · rw [mul_left_comm]
        exact mul_le_mul_right (h4.trans hβε) c
      · rw [map_mul, map_mul, map_pow, map_natCast]
        exact (mul_le_mul_left (mul_le_of_le_one_left' hpa) _).trans h3
  rw [map_sub, smul_positiveTeichmullerRootSum_sub hτ.2, sub_right_comm]
  refine (nq P).map_sub_le (h₁.trans (le_mul_of_one_le_left' (le_max_right ..)))
    ((nq P).map_sum_le fun i _ => ?_)
  dsimp only
  split_ifs with h0
  · have := key (i - N + 1).toNat 0 i h0 (by simp only [pow_zero]; omega)
    rw [pow_zero, one_mul] at this
    rw [map_mul]
    exact this.trans (mul_le_mul_left (le_max_left ..) _)
  · simp

theorem exists_norm_sub_le {η : PreTilt R p} (h1 : sharp p R C η = 1)
    (hη : IsPrimitiveRoot (sharp p R C (rt 1 η)) p) {P : ℝ} (hP : Gap p 0 P) (hi : Irrational P) :
    ∃ c : ℝ≥0, ∀ n n' b b' x, ‖fr (PositiveTeichmullerRootSum ϖ n b) - fr (PositiveTeichmullerRootSum ϖ n' b')‖₊ ≤
      c * (nv P (dX ϖ η n b - x) + nv P (dX ϖ η n' b' - x)) ∧
      ‖(b 0 : B) - b' 0‖₊ ≤ c * (nv P (dX ϖ η n b - x) + nv P (dX ϖ η n' b' - x)) := by
  obtain ⟨c, hc⟩ := exists_norm_positiveTeichmullerRootSum_le hK h1 hη hP hi
  refine ⟨c, fun n n' b b' x => ?_⟩
  obtain ⟨u, u1, u2, u3⟩ := exists_level_up (ϖ := ϖ) η n n' b
  obtain ⟨v, v1, v2, v3⟩ := exists_level_up (ϖ := ϖ) η n' n b'
  have h2 := hc (n + n') (u - v)
  rw [add_comm] at v1 v2
  rw [YY_map_sub, dX_map_sub, u1, u2, v1, v2, map_sub, ← sub_sub_sub_cancel_right (dX _ _ _ _) _ x] at h2
  have h3 := mul_le_mul_right (((nq P).map_sub (dX ϖ η n b - x) (dX ϖ η n' b' - x)).trans
    (max_le_add_of_nonneg zero_le zero_le)) c
  rw [← u3, ← v3, mul_zero, mul_zero]
  exact ⟨h2.1.trans h3, h2.2.trans h3⟩

theorem exists_limits {η : PreTilt R p} (h1 : sharp p R C η = 1)
    (hη : IsPrimitiveRoot (sharp p R C (rt 1 η)) p) {P : ℝ} (hP : Gap p 0 P) (hi : Irrational P)
    {n : ℕ → ℕ} {b : ℕ → ℤ →₀ K0 p O K} {x : Q}
    (h : Tendsto (fun k => nv P (dX ϖ η (n k) (b k) - x)) atTop (𝓝 0)) :
    ∃ y, ∃ α ∈ K0 p O K, Tendsto (fun k => fr (PositiveTeichmullerRootSum ϖ (n k) (b k))) atTop (𝓝 y) ∧
      Tendsto (fun k => (b k 0 : B)) atTop (𝓝 α) := by
  obtain ⟨c, hc⟩ := exists_norm_sub_le hK h1 hη hP hi
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le
    (f := fun k => fr (PositiveTeichmullerRootSum ϖ (n k) (b k))) h fun k l => (hc (n k) (n l) (b k) (b l) x).1)
  obtain ⟨α, hα⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le
    (f := fun k => (b k 0 : B)) h fun k l => (hc (n k) (n l) (b k) (b l) x).2)
  exact ⟨y, α, isClosed_K0.mem_of_tendsto hα (.of_forall fun k => (b k 0).2), hy, hα⟩

omit hK in
theorem Eig.normAt_fractionFrobenius_pow_sub_le {h a : ℕ} {c : B} (he : Eig h a c) {P : ℝ} (hP : 1 ≤ P) {x : Q} {ε : ℝ≥0}
    (b1 : nv P (x - algebraMap B Q c) ≤ ε) (b2 : nv (p ^ h * P) (x - algebraMap B Q c) ≤ ε) :
    nv P ((fractionFieldFrobenius ^ h) x - (p : Q) ^ a * x) ≤ ε := by
  have e := he.fractionFieldFrobenius_pow_eigenvector 1
  rw [mul_one, mul_one] at e
  rw [← sub_sub_sub_cancel_right _ _ ((p : Q) ^ a * algebraMap B Q c), ← mul_sub]
  nth_rw 1 [← e]
  rw [← map_sub]
  refine Valuation.map_sub_le _ ((normAt_fractionFrobenius_pow h hP _).trans_le b2) ?_
  rw [map_mul, map_pow, ← nv, normAt_p_eq_rad hP]
  exact (mul_le_of_le_one_left' (pow_le_one' (rad p R C).2.2.le _)).trans b1

omit hK in
theorem exists_of_fr_eq {h a : ℕ} (hh : 0 < h) {c y α l : B} {τ : GalK K} (he : Eig h a c)
    (hl : Eig 1 1 l) (ey : fr^[h] y - p ^ a * y = 0) (eα : p ^ h * fr^[h] α - p ^ a * α = 0)
    (main : τ • y - y + fr (α * l - c) = 0) :
    ∃ y' : B, Eig h a y' ∧ (∀ g : GalK K, g • y = y → g • y' = y') ∧ c = τ • y' - y' + α * l := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hh.ne'
  obtain ⟨F, hF⟩ : ∃ F : B →+* B, ⇑F = fr^[h] := ⟨fr ^ h, RingHom.coe_pow _ _⟩
  have Fs (g : GalK K) (x : B) : F (g • x) = g • F x :=
    hF ▸ (Function.Semiconj.iterate_right (f := (g • ·)) (fun x => (fr_smul g x).symm) h x).symm
  obtain ⟨u, hu, hu'⟩ : ∃ u : B, p ^ a * u = 1 ∧ ∀ f : B →+* B, f u = u :=
    ⟨((pB p _ _ ^ a)⁻¹ : (B)ˣ), by simpa [pB] using (pB p _ _ ^ a : (B)ˣ).mul_inv,
      fun f => map_inv_p_pow a⟩
  have su (g : GalK K) : g • (u * F y) = u * F (g • y) := by
    rw [smul_mul', Fs]
    exact congrArg (· * _) (hu' (MulSemiringAction.toRingHom _ B g))
  have e1 (x : B) : fr^[h + 1] x = F (fr x) := by rw [hF, Function.iterate_succ_apply]
  refine ⟨u * F y, eig_nat.2 ?_, fun g hg => by rw [su, hg], ?_⟩
  · have e := congrArg F (sub_eq_zero.1 ey)
    rw [hF, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, ← hF, map_mul,
      map_pow, map_natCast] at e
    rw [iterate_map_mul, e, Function.iterate_fixed (hu' fr), mul_left_comm]
  · have e := congrArg F main
    have el := eig_nat.1 (Eig.of_one hl (h + 1))
    rw [map_add, map_sub, ← e1, iterate_map_sub, iterate_map_mul, eig_nat.1 he, map_zero] at e
    rw [el] at e
    rw [su]
    linear_combination (-u) * e + u * l * eα + (α * l - c) * hu

theorem exists_splitting_of_coboundary_near {h : ℕ} (hh : 0 < h) {a : ℤ} (ha : 0 < a) {c : B} {τ : GalK K}
    (hτ : τ ∈ H) (hη : IsPrimitiveRoot (sharp p R C (rt 1 (kummerCocycle₄ ϖ τ))) p) (he : Eig h a c)
    (H1 : ∀ ε : ℝ≥0, 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∃ b : ℤ →₀ K0 p O K, ∀ P, 1 ≤ P →
      P ≤ (p : ℝ) ^ (h + 1) → nv P (dX ϖ (kummerCocycle₄ ϖ τ) n b - algebraMap B Q c) ≤ ε) :
    ∃ y α : B, Eig h a y ∧ α ∈ K0 p O K ∧ Eig h (a - h) α ∧ (∀ g ∈ H∞, g • y = y) ∧
      c = τ • y - y + α * lg p R C (kummerCocycle₄ ϖ τ) := by
  lift a to ℕ using ha.le
  have h1 := hK.sharp_kummerCocycle_eq_one_of_mem hτ.1
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hph : (1 : ℝ) ≤ p ^ h := one_le_pow₀ (by linarith)
  obtain ⟨P, hi, h1P, hP'⟩ := exists_irrational_btwn (by norm_num : (1 : ℝ) < 3 / 2)
  have hP : Gap p 0 P := ⟨h1P.le, by simp; nlinarith, by simpa⟩
  obtain ⟨ε, -, ε0, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  choose n hn using fun k => H1 (ε k) (ε0 k)
  choose b hb using fun k => hn k (n k + h) (Nat.le_add_right _ _)
  have b1 k := hb k P h1P.le (by rw [pow_succ]; nlinarith)
  have b2 k := hb k (p ^ h * P) (by nlinarith) (by rw [pow_succ]; gcongr; linarith)
  have lim {f : ℕ → ℝ≥0} {c : ℝ≥0} (hf : ∀ k, f k ≤ c * ε k) : Tendsto f atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hε.const_mul c)
      (fun _ => zero_le) hf
  obtain ⟨y, α, hα, ly, lα⟩ := exists_limits hK h1 hη hP hi (n := fun k => n k + h)
    (lim (c := 1) fun k => (b1 k).trans_eq (one_mul _).symm)
  obtain ⟨c₁, hc₁⟩ := exists_norm_positiveTeichmullerRootSum_le hK h1 hη hP hi
  obtain ⟨c₂, hc₂⟩ := exists_gaussNorm_negative_part_le hK hh hτ hη he hP hi
  choose β hβ hβY hβ0 _ using fun k => exists_frob (ϖ := ϖ) h1 h a (n k) (b k)
  have nβ k : nv P (dX ϖ (kummerCocycle₄ ϖ τ) (n k + h) (β k)) ≤ ε k :=
    hβ k ▸ he.normAt_fractionFrobenius_pow_sub_le h1P.le (b1 k) (b2 k)
  have zero {f : ℕ → B} {x : B} (hf : Tendsto f atTop (𝓝 x)) (h : ∀ k, ‖f k‖₊ ≤ c₁ * ε k) : x = 0 :=
    nnnorm_eq_zero.1 (tendsto_nhds_unique hf.nnnorm (lim h))
  have cf : Continuous (fr^[h] : B → B) := continuous_fr.iterate h
  have ey : fr^[h] y - p ^ a * y = 0 := zero (((cf.tendsto y).comp ly).sub (ly.const_mul _)) fun k =>
    le_trans (le_of_eq (by
      rw [hβY, map_sub, map_mul, map_pow, map_natCast, ← Function.iterate_succ_apply' fr]
      rfl)) ((hc₁ _ (β k)).1.trans (mul_le_mul_right (nβ k) _))
  have eα : p ^ h * fr^[h] α - p ^ a * α = 0 :=
    zero ((((cf.tendsto α).comp lα).const_mul _).sub (lα.const_mul _)) fun k =>
      le_trans (le_of_eq (by rw [hβ0]; rfl)) ((hc₁ _ (β k)).2.trans (mul_le_mul_right (nβ k) _))
  have fix (g) (hg : g ∈ H∞) : g • y = y := tendsto_nhds_unique
    (((continuous_const_smul_tiltCompletion g).tendsto y).comp ly) (ly.congr fun k => by
      rw [Function.comp_apply, ← fr_smul, smul_positiveTeichmullerRootSum hg])
  have main : τ • y - y + fr (α * lg p R C (kummerCocycle₄ ϖ τ) - c) = 0 := by
    have l := ((((continuous_const_smul_tiltCompletion τ).tendsto y).comp ly).sub ly).add
      ((continuous_fr.tendsto _).comp ((lα.mul_const (lg p R C (kummerCocycle₄ ϖ τ))).sub_const c))
    refine nnnorm_eq_zero.1 (tendsto_nhds_unique l.nnnorm (lim (c := c₂) fun k => ?_))
    refine le_trans (le_of_eq ?_) ((normAt_algebraMap_anti h1P.le (by linarith : P ≤ p * 1) _).trans
      (hc₂ _ _ _ (b1 k) (b2 k)))
    rw [← normAt_fractionFrobenius le_rfl, fractionFieldFrobenius_algebraMap, normAt_algebraMap le_rfl, exists_nrm.choose_spec.1, add_sub_assoc, map_add,
      map_sub, fr_smul]
    rfl
  obtain ⟨y', e1, e2, e3⟩ := exists_of_fr_eq hh he (eigenvector_teichmullerLog (norm_sharp_sub_one h1)) ey eα main
  exact ⟨y', α, e1, hα, eig_iff.2 (sub_eq_zero.1 eα), fun g hg => e2 g (fix g hg), e3⟩

end PeriodRingTheory
