import Gln.PadicHodgeTheory.PeriodRings.InterpolationCongruence

open WittVector NNReal Filter Topology Matrix
noncomputable section
namespace PeriodRingTheory

section Real

theorem lt_of_logConvex {G : ℝ → ℝ≥0} (hG : ∀ P P' s, 1 ≤ P → 1 ≤ P' → 0 ≤ s → s ≤ 1 →
    G (s * P + (1 - s) * P') ≤ G P ^ s * G P' ^ (1 - s)) {a b c : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hbc : b < c) (h : G a < G b) : G b < G c := by
  by_contra! h'
  have hca : 0 < c - a := by linarith
  have hs : 0 < (c - b) / (c - a) := div_pos (by linarith) hca
  have hs1 : (c - b) / (c - a) ≤ 1 := (div_le_one hca).2 (by linarith)
  have key := hG a c _ ha (by linarith) hs.le hs1
  have e : (c - b) / (c - a) * a + (1 - (c - b) / (c - a)) * c = b := by
    field_simp
    ring
  have hb : 0 < G b := pos_of_gt h
  rw [e] at key
  generalize (c - b) / (c - a) = s at *
  refine key.not_gt ?_
  calc _ ≤ G a ^ s * G b ^ (1 - s) := by gcongr
    _ < G b ^ s * G b ^ (1 - s) :=
      mul_lt_mul_of_pos_right (NNReal.rpow_lt_rpow h hs) (NNReal.rpow_pos hb)
    _ = G b := by simp [← NNReal.rpow_add hb.ne']

theorem two_gap_real {w : ℝ≥0} (h0 : 0 < w) (h1 : w ≤ 1) {x c y z : ℝ → ℝ≥0} {δ : ℝ → ℝ}
    {l Λ d δ' P₂ P₃ P₄ P : ℝ} {M₀ M₁ : ℝ≥0}
    (hx : ∀ P, c P < x P → y P = x P) (hc : ∀ P, x P ≤ c P → y P ≤ c P)
    (hy : ∀ P, 1 ≤ P → y P = z P * w ^ (δ P - P * Λ))
    (hz : ∀ P P', 1 ≤ P → P ≤ P' → z P' ≤ z P)
    (hz' : ∀ P P' s, 1 ≤ P → 1 ≤ P' → 0 ≤ s → s ≤ 1 →
      z (s * P + (1 - s) * P') ≤ z P ^ s * z P' ^ (1 - s))
    (h12 : 1 < P₂) (h2 : P₂ < P) (h3 : P < P₃) (h34 : P₃ < P₄)
    (e1 : δ 1 = d) (e2 : δ P₂ = P₂ * d) (e3 : δ P₃ = δ') (e4 : δ P₄ = δ')
    (L1 : x P₂ ≠ 0 → x 1 < x P₂ * w ^ ((1 - P₂) * (d - l)))
    (L2 : x P₄ ≤ x P₃ * w ^ ((P₄ - P₃) * -l))
    (c1 : c 1 ≤ M₀) (c2 : c P₂ ≤ M₀) (c3 : c P₃ ≤ M₁) (c4 : c P₄ ≤ M₁)
    (hd : 0 ≤ d) (hΛ : 0 ≤ Λ) (hl : 0 ≤ l) :
    y P ≤ max (M₀ * w ^ (δ P - P₂ * d - P * Λ)) (M₁ * w ^ (δ P - δ' + (P₃ - P) * l)) := by
  have hP : 1 ≤ P := by linarith
  have add (a : ℝ≥0) (s t : ℝ) : a * w ^ s * w ^ t = a * w ^ (s + t) := by
    rw [mul_assoc, NNReal.rpow_add h0.ne']
  have anti {s t : ℝ} (h : t ≤ s) : w ^ s ≤ w ^ t := NNReal.rpow_le_rpow_of_exponent_ge h0 h1 h
  have A (P₀ : ℝ) (h : 1 ≤ P₀) (h' : P₀ ≤ P) (hδ : δ P₀ ≤ P₂ * d) (hxc : x P₀ ≤ c P₀)
      (hM : c P₀ ≤ M₀) : y P ≤ M₀ * w ^ (δ P - P₂ * d - P * Λ) :=
    calc y P ≤ z P₀ * w ^ (δ P - P * Λ) := by
          rw [hy P hP]
          gcongr
          exact hz _ _ h h'
      _ = y P₀ * w ^ (δ P - P * Λ - (δ P₀ - P₀ * Λ)) := by rw [hy P₀ h, add, add_sub_cancel]
      _ ≤ _ := mul_le_mul' ((hc _ hxc).trans hM) (anti (by nlinarith))
  by_cases! a1 : x 1 ≤ c 1
  · exact le_max_of_le_left (A 1 le_rfl hP (by nlinarith) a1 c1)
  by_cases! a2 : x P₂ ≤ c P₂
  · exact le_max_of_le_left (A P₂ h12.le h2.le e2.le a2 c2)
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ≥0, ∀ P, G P = z P * w ^ (P * (l - Λ)) := ⟨_, fun _ => rfl⟩
  have hGy (P : ℝ) (hP : 1 ≤ P) : G P = y P * w ^ (P * l - δ P) := by
    rw [hG, hy P hP, add]
    ring_nf
  have conv (P P' s) (hP : 1 ≤ P) (hP' : 1 ≤ P') (hs : 0 ≤ s) (hs' : s ≤ 1) :
      G (s * P + (1 - s) * P') ≤ G P ^ s * G P' ^ (1 - s) := by
    rw [hG, hG, hG, NNReal.mul_rpow, NNReal.mul_rpow, mul_mul_mul_comm, ← NNReal.rpow_mul,
      ← NNReal.rpow_mul, ← NNReal.rpow_add h0.ne']
    exact mul_le_mul' (hz' P P' s hP hP' hs hs') (anti (le_of_eq (by ring)))
  have g12 : G 1 < G P₂ := by
    rw [hGy 1 le_rfl, hGy P₂ h12.le, hx _ a1, hx _ a2, e1, e2]
    refine (mul_lt_mul_of_pos_right (L1 (pos_of_gt a2).ne') (NNReal.rpow_pos h0)).trans_eq ?_
    rw [add]
    ring_nf
  have g2 := lt_of_logConvex conv le_rfl h12 h2 g12
  have g3 := lt_of_logConvex conv h12.le h2 h3 g2
  have g4 := lt_of_logConvex conv hP h3 h34 g3
  have A' (P₀ : ℝ) (h : P₃ ≤ P₀) (hδ : δ P₀ = δ') (hg : G P ≤ G P₀) (hxc : x P₀ ≤ c P₀)
      (hM : c P₀ ≤ M₁) : y P ≤ M₁ * w ^ (δ P - δ' + (P₃ - P) * l) :=
    calc y P = G P * w ^ (δ P - P * l) := by simp [hGy P hP, add]
      _ ≤ G P₀ * w ^ (δ P - P * l) := by gcongr
      _ ≤ _ := by
        rw [hGy P₀ (by linarith), add]
        exact mul_le_mul' ((hc _ hxc).trans hM) (anti (by nlinarith))
  by_cases! a3 : x P₃ ≤ c P₃
  · exact le_max_of_le_right (A' P₃ le_rfl e3 g3.le a3 c3)
  by_cases! a4 : x P₄ ≤ c P₄
  · exact le_max_of_le_right (A' P₄ h34.le e4 (g3.trans g4).le a4 c4)
  refine absurd g4 (not_lt.2 ?_)
  rw [hGy P₃ (by linarith), hGy P₄ (by linarith), hx _ a3, hx _ a4, e3, e4]
  refine (mul_le_mul_left L2 _).trans_eq ?_
  rw [add]
  ring_nf

theorem exists_sub_vanish {k ι : Type} [CommRing k] (hk : IsField k) {N : ℕ}
    {I : Fin N → (ι →₀ k)} (hI : LinearIndependent k I) (s : Finset ι) (hs : s.card ≤ N)
    (h : ∀ a : Fin N → k, (∀ i ∈ s, (∑ j, a j • I j) i = 0) → ∑ j, a j • I j = 0) (b : ι →₀ k) :
    ∃ a : Fin N → k, ∀ i ∈ s, (b - ∑ j, a j • I j) i = 0 := by
  letI := hk.toField
  let f : (Fin N → k) →ₗ[k] (s → k) :=
    (LinearMap.pi fun i : s => Finsupp.lapply i.1) ∘ₗ Fintype.linearCombination k I
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a ha => funext <|
    Fintype.linearIndependent_iff.1 hI a (h a fun i hi => congrFun ha ⟨i, hi⟩)
  have hN := LinearMap.finrank_le_finrank_of_injective hf
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hN.antisymm (by simpa using hs))).1 hf fun i => b i
  exact ⟨a, fun i hi => sub_eq_zero.2 (congrFun ha ⟨i, hi⟩).symm⟩

theorem mem_support_sub_sum {k ι κ : Type} [CommRing k] [Fintype κ] {I : κ → (ι →₀ k)} {b : ι →₀ k}
    {a : κ → k} {i : ι} (h : i ∈ (b - ∑ j, a j • I j).support) :
    i ∈ b.support ∨ ∃ j, i ∈ (I j).support := by
  by_contra! h0
  simp_all [Finsupp.finsetSum_apply]

theorem exists_rpow_le {w ε : ℝ≥0} (h0 : 0 < w) (h1 : w < 1) (hε : 0 < ε) (A : ℝ≥0) (s : ℝ) {t : ℝ}
    (ht : 0 < t) : ∀ᶠ n : ℕ in atTop, A * w ^ (s + n * t) ≤ ε := by
  have h := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.rpow_lt_one h1 ht)).const_mul
    (A * w ^ s)
  filter_upwards [h.eventually_le_const (u := ε) (by simpa)] with n hn
  rwa [NNReal.rpow_add h0.ne', mul_comm _ t, NNReal.rpow_mul, NNReal.rpow_natCast, ← mul_assoc]

variable {p : ℕ} [Fact p.Prime]

theorem le_sum_min {l r : ℕ} (h : l ≤ r) {P : ℝ} (hP : 0 ≤ P) (h' : 3 / 2 * (p : ℝ) ^ l ≤ p * P) :
    l * (3 / 2) ≤ ∑ j ∈ Finset.range r, min (P / p ^ j) (3 / 2 : ℝ) := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun _ _ _ => by positivity)
  rw [← nsmul_eq_mul]
  conv_lhs => rw [← Finset.card_range l]
  refine Finset.card_nsmul_le_sum _ _ _ fun j hj => le_min ?_ le_rfl
  have : (p : ℝ) ^ (j + 1) ≤ p ^ l := pow_le_pow_right₀ hp (Finset.mem_range.1 hj)
  rw [le_div_iff₀ (by positivity), ← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < p)]
  rw [pow_succ] at this
  linarith

theorem sum_min_le (r : ℕ) (P : ℝ) :
    ∑ j ∈ Finset.range r, min (P / p ^ j) (3 / 2 : ℝ) ≤ r * (3 / 2) := by
  simpa using Finset.sum_le_card_nsmul (Finset.range r) _ _ fun j _ => min_le_right (P / p ^ j) _

theorem sum_min_eq (r : ℕ) {P : ℝ} (hP : 0 ≤ P) (h : P ≤ 3 / 2) :
    ∑ j ∈ Finset.range r, min (P / p ^ j) (3 / 2 : ℝ) = P * ∑ j ∈ Finset.range r, (p : ℝ)⁻¹ ^ j := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [min_eq_left ((div_le_self hP (one_le_pow₀ hp)).trans h), inv_pow, div_eq_mul_inv]

theorem sum_inv_pow_le (r : ℕ) : ∑ j ∈ Finset.range r, (p : ℝ)⁻¹ ^ j ≤ 2 := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_geometric_two_le r)
  gcongr
  rw [one_div]
  gcongr

end Real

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

theorem normAt_DD_eq_rpow_sum (hK : IsKummer U ϖ E) {P : ℝ} (hP : 1 ≤ P) (m r : ℕ) :
    nv P (algebraMap B Q (DD ϖ E m r)) =
      ‖(p : C)‖₊ ^ (m * ∑ j ∈ Finset.range r, min (P / p ^ j) (3 / 2) : ℝ) := by
  have h0 : ‖(p : C)‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 (norm_pos_iff.1 (norm_p_pos p C))
  rw [DD, map_pow, nv, map_pow, map_prod, map_prod, map_prod, mul_comm, NNReal.rpow_mul,
    NNReal.rpow_natCast]
  congr 1
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, frobenius_symm_iterate, ← nv,
      normAt_root_kerTheta_generator hP hK.ker, NNReal.rpow_add h0]

def fractionFieldFrobenius : Q →+* Q := IsFractionRing.map (j := (fr : B →+* B)) fr_injective

theorem fractionFieldFrobenius_algebraMap (x : B) : fractionFieldFrobenius (algebraMap B Q x) = algebraMap B Q (fr x) := by
  rw [fractionFieldFrobenius, IsFractionRing.map, IsLocalization.map_eq]

theorem normAt_fractionFrobenius {P : ℝ} (hP : 1 ≤ P) (x : Q) : nv P (fractionFieldFrobenius x) = nv (p * P) x := by
  have hp : (1 : ℝ) ≤ p * P := one_le_mul_of_one_le_of_one_le
    (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) hP
  have e (y : B) : nv P (algebraMap B Q (fr y)) = nv (p * P) (algebraMap B Q y) := by
    rw [normAt_algebraMap hP, normAt_algebraMap hp, exists_nrm.choose_spec.2.2.2.2.2.1 P hP]
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := B) x
  rw [map_div₀, fractionFieldFrobenius_algebraMap, fractionFieldFrobenius_algebraMap, nv, nv, map_div₀, map_div₀]
  exact congrArg₂ _ (e a) (e b)

theorem fractionFieldFrobenius_teichmuller_zpow (x : PreTilt R p) (n : ℕ) (i : ℤ) : fractionFieldFrobenius (tz x (n + 1) i) = tz x n i := by
  rw [tz, tz, map_zpow₀, fractionFieldFrobenius_algebraMap, fr_ιB, ← tiltRoot_succ_pow₂ n x, frobenius_eq_map_frobenius,
    WittVector.map_teichmuller, frobenius_def]

theorem exists_fractionFieldFrobenius_coboundary_eq {η : PreTilt R p} (h1 : sharp p R C η = 1) (n : ℕ) (b : ℤ →₀ K0 p O K) :
    ∃ b', fractionFieldFrobenius (dX ϖ η (n + 1) b) = dX ϖ η n b' := by
  have hη : ‖sharp p R C (η - 1)‖ < 1 := by
    have : ‖sharp p R C _ - _‖ ≤ _ := norm_sharp_add_sub' (η - 1) 1
    rw [sub_add_cancel, h1, map_one, sub_add_cancel_right, norm_neg] at this
    exact this.trans_lt (IsC.norm_p R)
  induction b using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp [dX]⟩
  | add f g hf hg =>
    obtain ⟨f', hf⟩ := hf
    obtain ⟨g', hg⟩ := hg
    simp only [coboundary_eq_linearCombination, map_add] at hf hg ⊢
    exact ⟨f' + g', by rw [hf, hg, map_add]⟩
  | single i x =>
    refine ⟨.single i (⟨fr x, fr_mem_K0 x.2⟩ * if i = 0 then p else 1), ?_⟩
    have e : fr (lg p R C η) = p * lg p R C η := by simpa [Eig, pB] using eigenvector_teichmullerLog hη
    rw [dX, dX, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), map_mul,
      fractionFieldFrobenius_algebraMap, term, term]
    split_ifs <;> simp [fractionFieldFrobenius_algebraMap, fractionFieldFrobenius_teichmuller_zpow, e, mul_assoc]

theorem normAt_fractionFrobenius_pow (k : ℕ) {P : ℝ} (hP : 1 ≤ P) (x : Q) :
    nv P ((fractionFieldFrobenius ^ k) x) = nv (p ^ k * P) x := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply, normAt_fractionFrobenius hP, ih
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) hP),
      pow_succ, mul_assoc]

theorem exists_fractionFieldFrobenius_pow_coboundary_eq {η : PreTilt R p} (h1 : sharp p R C η = 1) (n k : ℕ) (b : ℤ →₀ K0 p O K) :
    ∃ b', (fractionFieldFrobenius ^ k) (dX ϖ η (n + k) b) = dX ϖ η n b' := by
  induction k generalizing b with
  | zero => exact ⟨b, rfl⟩
  | succ k ih =>
    obtain ⟨b', h⟩ := exists_fractionFieldFrobenius_coboundary_eq (ϖ := ϖ) h1 (n + k) b
    rw [pow_succ, RingHom.coe_mul, Function.comp_apply, ← add_assoc, h]
    exact ih b'

theorem Eig.fractionFieldFrobenius_pow_eigenvector {h a : ℕ} {x : B} (hx : Eig h a x) (k : ℕ) :
    (fractionFieldFrobenius ^ (h * k)) (algebraMap B Q x) = p ^ (a * k) * algebraMap B Q x := by
  have e : (fractionFieldFrobenius ^ h) (algebraMap B Q x) = p ^ a * algebraMap B Q x := by
    rw [RingHom.coe_pow, ← Function.Semiconj.iterate_right (fun y => (fractionFieldFrobenius_algebraMap y).symm) h x, hx]
    simp [pB]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add_one, pow_add, RingHom.coe_mul, Function.comp_apply, e, map_mul, ih, map_pow,
      map_natCast]
    ring

theorem mul_coboundary_sum {η : PreTilt R p} {n N : ℕ} {I : Fin N → ℤ →₀ K0 p O K} {T : Q} {D : B}
    {z : Fin N → B} (hz : ∀ j, T * dX ϖ η n (I j) = algebraMap B Q (D * z j))
    (a : Fin N → K0 p O K) :
    T * dX ϖ η n (∑ j, a j • I j) = algebraMap B Q (D * ∑ j, a j * z j) := by
  rw [coboundary_eq_linearCombination, map_sum, Finset.mul_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ← coboundary_eq_linearCombination, mul_smul_comm, hz, mul_left_comm, map_mul _ (a j : B)]
  exact Algebra.smul_def (a j : B) _

theorem dX_map_sub (η : PreTilt R p) (n : ℕ) (b b' : ℤ →₀ K0 p O K) :
    dX ϖ η n (b - b') = dX ϖ η n b - dX ϖ η n b' := by rw [coboundary_eq_linearCombination, map_sub, coboundary_eq_linearCombination, coboundary_eq_linearCombination]

theorem Cong.sub_sum {η : PreTilt R p} {n N r Λ : ℕ} {I : Fin N → ℤ →₀ K0 p O K} {D : B}
    {z : Fin N → B} (hz : ∀ j, tz ϖ r Λ * dX ϖ η n (I j) = algebraMap B Q (D * z j))
    {ε : ℝ} {c : Q} {b : ℤ →₀ K0 p O K} (h : Cong ϖ D r Λ ε c (dX ϖ η n b))
    (a : Fin N → K0 p O K) : Cong ϖ D r Λ ε c (dX ϖ η n (b - ∑ j, a j • I j)) := by
  obtain ⟨z₀, y₀, hy₀, h₀⟩ := h
  refine ⟨z₀ - ∑ j, a j * z j, y₀, hy₀, ?_⟩
  rw [dX_map_sub, sub_right_comm, mul_sub, h₀, mul_coboundary_sum hz a, ← map_sub, mul_sub D,
    add_sub_right_comm]

theorem SupportInDegreeWindow.sub_sum {e m r n L N : ℕ} {I : Fin N → ℤ →₀ K0 p O K} {b : ℤ →₀ K0 p O K}
    (hb : SupportInDegreeWindow e m r n L b) (hw : ∀ j, SupportInDegreeWindow e m r n L (I j)) (a : Fin N → K0 p O K) :
    SupportInDegreeWindow e m r n L (b - ∑ j, a j • I j) := fun i hi =>
  (mem_support_sub_sum hi).elim (hb i) fun ⟨j, hj⟩ => hw j i hj

theorem SupportInDegreeWindow.sum {e m r n L N : ℕ} {I : Fin N → ℤ →₀ K0 p O K}
    (hw : ∀ j, SupportInDegreeWindow e m r n L (I j)) (a : Fin N → K0 p O K) : SupportInDegreeWindow e m r n L (∑ j, a j • I j) :=
  fun i hi => SupportInDegreeWindow.sub_sum (b := 0) (fun _ h => absurd h (Finset.notMem_empty _)) hw a i
    (by rwa [zero_sub, Finsupp.support_neg])

theorem exists_sub_vanish_K0 {N : ℕ} {I : Fin N → (ℤ →₀ K0 p O K)}
    (hI : LinearIndependent (K0 p O K) I) (s : Finset ℤ) (hs : s.card ≤ N)
    (h : ∀ a : Fin N → K0 p O K, (∀ i ∈ s, (∑ j, a j • I j) i = 0) → ∑ j, a j • I j = 0)
    (b : ℤ →₀ K0 p O K) : ∃ a : Fin N → K0 p O K, ∀ i ∈ s, (b - ∑ j, a j • I j) i = 0 :=
  exists_sub_vanish isField_K0 hI s hs h b

theorem exists_descend {η : PreTilt R p} (h1 : sharp p R C η = 1) {h a : ℕ} {c : B}
    (hc : Eig h a c) (n k : ℕ) (b : ℤ →₀ K0 p O K) : ∃ b', ∀ P, 1 ≤ P →
      nv P (dX ϖ η n b' - algebraMap B Q c) * (rad p R C).1 ^ (a * k) =
        nv (p ^ (h * k) * P) (dX ϖ η (n + h * k) b - algebraMap B Q c) := by
  obtain ⟨b', hb'⟩ := exists_fractionFieldFrobenius_pow_coboundary_eq (ϖ := ϖ) h1 n (h * k) b
  obtain ⟨u, hu⟩ := isField_K0.mul_inv_cancel (a := (p : K0 p O K) ^ (a * k))
    (pow_ne_zero _ fun h0 => (isUnit_p_gaussCompletion ..).ne_zero (congrArg Subtype.val h0))
  have hu' : (p : Q) ^ (a * k) * algebraMap B Q u = 1 := by
    simpa using congrArg (fun x : K0 p O K => algebraMap B Q x) hu
  refine ⟨u • b', fun P hP => ?_⟩
  have e : (p : Q) ^ (a * k) * (dX ϖ η n (u • b') - algebraMap B Q c) =
      (fractionFieldFrobenius ^ (h * k)) (dX ϖ η (n + h * k) b - algebraMap B Q c) := by
    rw [map_sub, hb', hc.fractionFieldFrobenius_pow_eigenvector, coboundary_eq_linearCombination, map_smul, ← coboundary_eq_linearCombination, mul_sub]
    congr 1
    rw [Subring.smul_def, Algebra.smul_def, ← mul_assoc, hu', one_mul]
  rw [← normAt_fractionFrobenius_pow _ hP, ← e, nv, nv, map_mul, map_pow, ← normAt_p_eq_rad hP, mul_comm]

theorem Eig.gaussNorm_eigenvector_le {h a : ℕ} {c : B} (hc : Eig h a c) (k : ℕ) {P : ℝ} (hP : p ^ (h * k) ≤ P) :
    nv P (algebraMap B Q c) ≤ ‖c‖₊ * (rad p R C).1 ^ (a * k) := by
  refine (normAt_algebraMap_anti (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le)) hP _).trans ?_
  rw [← mul_one (_ ^ _ : ℝ), ← normAt_fractionFrobenius_pow _ le_rfl, hc.fractionFieldFrobenius_pow_eigenvector, nv, map_mul, map_pow, ← nv,
    normAt_p_eq_rad le_rfl, mul_comm]
  exact mul_le_mul_left (PeriodRingTheory.gaussNorm_algebraMap_le_nnnorm le_rfl _) _

local notation "w" => ‖sharp p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K) ϖ‖₊

include hK

theorem IsKummer.pos_lt : 0 < w ∧ w < 1 ∧ 0 < E.natDegree := by
  have h0 := norm_p_pos p C
  have h1 : ‖(p : C)‖ < 1 := IsC.norm_p R
  rw [← hK.norm] at h0 h1
  have he : E.natDegree ≠ 0 := fun h => by simp [h] at h1
  exact ⟨(pow_pos_iff he).1 h0, (pow_lt_one_iff_of_nonneg (norm_nonneg _) he).1 h1,
    Nat.pos_of_ne_zero he⟩

theorem IsKummer.nnnorm_p : ‖(p : C)‖₊ = w ^ (E.natDegree : ℝ) := by
  rw [NNReal.rpow_natCast]
  exact NNReal.eq hK.norm.symm

variable {η : PreTilt (AlgClosureIntegers O K) p} (h1 : sharp p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K) η = 1)
  (hη : IsPrimitiveRoot (sharp p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K) (rt 1 η)) p)

include h1 hη

theorem normAt_mul_term_le_normAt_dX_mul {l n : ℕ} (hn : l ≤ n) {P P' : ℝ} (hP : Gap p l P) (hP' : Gap p l P')
    (hi : Irrational P') (b : ℤ →₀ K0 p O K) (i : ℤ) :
    nv P (algebraMap B Q (b i) * term ϖ η n i) ≤
      nv P' (dX ϖ η n b) * w ^ ((P - P') * (deg p E.natDegree l n i : ℝ)) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_left (normAt_dX_single_le_of_irrational hK h1 hη hn hP' hi b i) _)
  rw [dX, Finsupp.sum_single_index (by simp), nv, nv, map_mul, map_mul, ← nv, ← nv, ← nv, ← nv,
    normAt_K0_eq_nnnorm hP.1, normAt_K0_eq_nnnorm hP'.1, normAt_term_of_generator hK h1 hη hP, normAt_term_of_generator hK h1 hη hP', mul_assoc, mul_assoc,
    ← NNReal.rpow_add hK.pos_lt.1.ne']
  ring_nf

theorem two_gap {m r n L Λ : ℕ} (hn : r ≤ n) {b : ℤ →₀ K0 p O K}
    (hb : ∀ i ∈ b.support, -(L / p ^ r : ℚ) ≤ deg p E.natDegree r n i ∧ deg p E.natDegree 0 n i <
      m * E.natDegree * (∑ j ∈ Finset.range r, (p : ℚ)⁻¹ ^ j) - L / p ^ r)
    {c : Q} {z : B} (hz : tz ϖ r Λ * (dX ϖ η n b - c) = algebraMap B Q (DD ϖ E m r * z))
    {M₀ M₁ : ℝ≥0} (h₀ : ∀ P, 1 ≤ P → P ≤ 3 / 2 → nv P c ≤ M₀) (h₁ : ∀ P, Gap p r P → nv P c ≤ M₁)
    {l : ℕ} (hl : l ≤ r) {P : ℝ} (hP : 3 / 2 ≤ P) (hPl : 3 / 2 * (p : ℝ) ^ l ≤ p * P)
    (hPr : p * P ≤ p ^ r) :
    nv P (dX ϖ η n b - c) ≤ max (M₀ * w ^ (E.natDegree * (m * (l * (3 / 2) - 3)) - Λ : ℝ))
      (M₁ * w ^ (E.natDegree * (m * ((l - r) * (3 / 2))) + L / (2 * p) : ℝ)) := by
  obtain ⟨w0, w1, -⟩ := hK.pos_lt
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hr : (0 : ℝ) < p ^ r := by positivity
  obtain ⟨P₂, i2, h12, h2⟩ := exists_irrational_btwn (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨P₃, i3, h3, h3'⟩ := exists_irrational_btwn
    (div_lt_self (by positivity) (by linarith) : 3 / 2 * (p : ℝ) ^ r / p < 3 / 2 * (p : ℝ) ^ r)
  obtain ⟨P₄, h34, h4⟩ := exists_between h3'
  rw [div_lt_iff₀' (by positivity)] at h3
  have hP3 : P < P₃ := by nlinarith
  have g1 : Gap p 0 1 := ⟨le_rfl, by simp; linarith, by norm_num⟩
  have g2 : Gap p 0 P₂ := ⟨h12.le, by simp; nlinarith, by simpa⟩
  have g3 : Gap p r P₃ := ⟨by linarith, h3, h3'⟩
  have g4 : Gap p r P₄ := ⟨by linarith, by nlinarith, h4⟩
  have top (P : ℝ) (g : Gap p r P) :
      ∑ j ∈ Finset.range r, min (P / p ^ j) (3 / 2 : ℝ) = r * (3 / 2) :=
    (sum_min_le r P).antisymm (le_sum_min le_rfl (by linarith [g.1]) g.2.1.le)
  have hs := sum_inv_pow_le (p := p) r
  have hs0 : 0 ≤ ∑ j ∈ Finset.range r, (p : ℝ)⁻¹ ^ j := by positivity
  refine (two_gap_real (x := fun P => nv P (dX ϖ η n b)) (c := fun P => nv P c)
    (y := fun P => nv P (dX ϖ η n b - c)) (z := fun P => nv P (algebraMap B Q z))
    (δ := fun P => E.natDegree * (m * ∑ j ∈ Finset.range r, min (P / p ^ j) (3 / 2 : ℝ)))
    (l := L / p ^ r) (Λ := Λ / p ^ r)
    (d := m * E.natDegree * ∑ j ∈ Finset.range r, (p : ℝ)⁻¹ ^ j) (P := P) w0 w1.le
    (fun P => Valuation.map_sub_eq_of_lt_left _) (fun P h => Valuation.map_sub_le _ h le_rfl)
    (fun P hP => ?_) (fun P P' hP h => normAt_algebraMap_anti hP h z) (fun P P' s hP hP' hs hs' => ?_) h12
    (by linarith) hP3 h34 ?_ ?_ (by rw [top _ g3]) (by rw [top _ g4]) (fun h => ?_) ?_
    (h₀ 1 le_rfl (by norm_num)) (h₀ _ h12.le h2.le) (h₁ _ g3) (h₁ _ g4) (by positivity)
    (by positivity) (by positivity)).trans (max_le_max ?_ ?_)
  · have e := congrArg (nv P) hz
    rw [map_mul, nv, nv, map_mul, map_mul, ← nv, ← nv, ← nv, ← nv, normAt_tz_eq_rpow hP, normAt_DD_eq_rpow_sum hK hP,
      hK.nnnorm_p, ← NNReal.rpow_mul, Int.cast_natCast] at e
    rw [NNReal.rpow_sub w0.ne', ← mul_div_assoc, eq_div_iff (NNReal.rpow_pos w0).ne', mul_comm, e,
      mul_comm]
  · rw [normAt_algebraMap hP, normAt_algebraMap hP', normAt_algebraMap (by nlinarith)]
    exact exists_nrm.choose_spec.2.2.2.2.2.2.2 P P' s hP hP' hs hs' z
  · rw [sum_min_eq r zero_le_one (by norm_num)]
    ring
  · rw [sum_min_eq r (by linarith) h2.le]
    ring
  · refine Valuation.map_sum_lt _ (mul_ne_zero h (NNReal.rpow_pos w0).ne') fun i hi => ?_
    refine (normAt_mul_term_le_normAt_dX_mul hK h1 hη (Nat.zero_le n) g1 g2 i2 b i).trans_lt
      (mul_lt_mul_of_pos_left (NNReal.rpow_lt_rpow_of_exponent_gt w0 w1 ?_) h.bot_lt)
    refine mul_lt_mul_of_neg_left ?_ (by linarith)
    simpa using (Rat.cast_lt (K := ℝ)).2 (hb i hi).2
  · refine Valuation.map_sum_le _ fun i hi => (normAt_mul_term_le_normAt_dX_mul hK h1 hη hn g4 g3 i3 b i).trans
      (mul_le_mul_right (NNReal.rpow_le_rpow_of_exponent_ge w0 w1.le ?_) _)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    simpa using (Rat.cast_le (K := ℝ)).2 (hb i hi).1
  · refine mul_le_mul_right (NNReal.rpow_le_rpow_of_exponent_ge w0 w1.le ?_) _
    have a1 := le_sum_min hl (by linarith) hPl
    have a2 : P * (Λ / p ^ r) ≤ Λ := by
      rw [mul_div_left_comm]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hr).2 (by nlinarith))
    have a3 : P₂ * ∑ j ∈ Finset.range r, (p : ℝ)⁻¹ ^ j ≤ 3 := by nlinarith
    have a4 : (0 : ℝ) ≤ m * E.natDegree := by positivity
    nlinarith [mul_le_mul_of_nonneg_left a1 a4, mul_le_mul_of_nonneg_left a3 a4]
  · refine mul_le_mul_right (NNReal.rpow_le_rpow_of_exponent_ge w0 w1.le ?_) _
    have a1 := le_sum_min hl (by linarith) hPl
    have a2 : L / (2 * p) ≤ (P₃ - P) * (L / p ^ r) := by
      rw [mul_div_left_comm, div_eq_mul_one_div (L : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ (by positivity) hr]
      nlinarith
    have a4 : (0 : ℝ) ≤ m * E.natDegree := by positivity
    nlinarith [mul_le_mul_of_nonneg_left a1 a4]

theorem eq_zero_of_coboundary_eq_zero {n : ℕ} {b : ℤ →₀ K0 p O K} (h0 : dX ϖ η n b = 0) : b = 0 := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  obtain ⟨P, iP, h1P, hP⟩ := exists_irrational_btwn (by norm_num : (1 : ℝ) < 3 / 2)
  have g : Gap p 0 P := ⟨h1P.le, by simp; nlinarith, by simpa⟩
  ext1 i
  have h2 := normAt_mul_term_le_normAt_dX_mul hK h1 hη (Nat.zero_le n) g g iP b i
  have h3 : nv P (term ϖ η n i) ≠ 0 := by
    rw [normAt_term_of_generator hK h1 hη g]
    exact mul_ne_zero (pow_ne_zero _ (rad p R C).2.1.ne') (NNReal.rpow_pos hK.pos_lt.1).ne'
  rw [h0, nv, nv, map_zero, zero_mul, map_mul, nonpos_iff_eq_zero, mul_eq_zero, ← nv,
    normAt_K0_eq_nnnorm g.1] at h2
  exact Subtype.ext (nnnorm_eq_zero.1 (h2.resolve_right h3))

theorem eq_zero_of_cong {m r n L Λ : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) {b : ℤ →₀ K0 p O K}
    (hb : ∀ i ∈ b.support, -(L / p ^ r : ℚ) ≤ deg p E.natDegree r n i ∧ deg p E.natDegree 0 n i <
      m * E.natDegree * (∑ j ∈ Finset.range r, (p : ℚ)⁻¹ ^ j) - L / p ^ r)
    {z : B} (hz : tz ϖ r Λ * dX ϖ η n b = algebraMap B Q (DD ϖ E m r * z)) : b = 0 := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h0 := two_gap hK h1 hη hn hb (c := 0) (by rwa [sub_zero]) (M₀ := 0) (M₁ := 0)
    (fun _ _ _ => (map_zero _).le) (fun _ _ => (map_zero _).le) (Nat.zero_le r)
    (P := p) (by linarith) (by rw [pow_zero]; nlinarith)
    (by rw [← sq]; exact pow_le_pow_right₀ (by linarith) hr)
  rw [zero_mul, zero_mul, max_self, sub_zero, nonpos_iff_eq_zero] at h0
  exact eq_zero_of_coboundary_eq_zero hK h1 hη ((map_eq_zero _).1 h0)

omit h1 hη

theorem exists_good {τ : GalK K} (hτ : τ ∈ H)
    (hη : IsPrimitiveRoot (sharp p R C (rt 1 (kummerCocycle₄ ϖ τ))) p) {m r n L : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r)
    (hL : L + 2 * E.natDegree ≤ p ^ r) (hn : r ≤ n) {b : ℤ →₀ K0 p O K}
    (hb : SupportInDegreeWindow E.natDegree m r n L b) {ε : ℝ} {c : Q}
    (hc : Cong ϖ (DD ϖ E m r) r (L + 2 * E.natDegree) ε c (dX ϖ (kummerCocycle₄ ϖ τ) n b)) :
    ∃ b : ℤ →₀ K0 p O K, (∀ i ∈ b.support, -(L / p ^ r : ℚ) ≤ deg p E.natDegree r n i ∧
      deg p E.natDegree 0 n i <
        m * E.natDegree * (∑ j ∈ Finset.range r, (p : ℚ)⁻¹ ^ j) - L / p ^ r) ∧
      Cong ϖ (DD ϖ E m r) r (L + 2 * E.natDegree) ε c (dX ϖ (kummerCocycle₄ ϖ τ) n b) := by
  obtain ⟨I, hI, hI'⟩ := exists_invariants hK m r L hm (by omega) hL n hn
  choose hw hcong using hI'
  choose z y hy hz using fun j => hcong j τ hτ
  replace hz j := hz j
  simp only [norm_le_zero_iff.1 (hy _), add_zero, sub_zero] at hz
  obtain ⟨s, hs, hs'⟩ := card_bad (p := p) E.natDegree r n hn
    (m * E.natDegree * (∑ j ∈ Finset.range r, (p : ℚ)⁻¹ ^ j) - L / p ^ r)
  have good (b : ℤ →₀ K0 p O K) (hb : SupportInDegreeWindow E.natDegree m r n L b) (h : ∀ i ∈ s, b i = 0) (i : ℤ)
      (hi : i ∈ b.support) := And.intro (hb i hi).1
    (not_le.1 fun h' => Finsupp.mem_support_iff.1 hi (h i (hs' i (hb i hi).2 h')))
  obtain ⟨a, ha⟩ := exists_sub_vanish_K0 hI s hs (fun a ha => eq_zero_of_cong hK
    (hK.sharp_kummerCocycle_eq_one_of_mem hτ.1) hη hr hn (good _ (SupportInDegreeWindow.sum hw a) ha) (mul_coboundary_sum hz a)) b
  exact ⟨_, good _ (hb.sub_sum hw a) ha, hc.sub_sum hz a⟩

theorem normAt_sub_le_on_annulus {τ : GalK K} (hτ : τ ∈ H)
    (hη : IsPrimitiveRoot (sharp p R C (rt 1 (kummerCocycle₄ ϖ τ))) p) {m r n L l : ℕ} (hm : 2 ≤ m)
    (hl : 1 ≤ l) (hr : l + 1 ≤ r) (hL : L + 2 * E.natDegree ≤ p ^ r) (hn : r ≤ n) {c : B}
    {ρ δ : ℝ≥0} (hρ : ρ ≤ 1) (hδ : δ ≤ ρ)
    (hc : ∀ P : ℝ, p ^ l ≤ P → nv P (algebraMap B Q c) ≤ ‖c‖₊ * ρ) {b : ℤ →₀ K0 p O K}
    (hb : SupportInDegreeWindow E.natDegree m r n L b) (hcong : Cong ϖ (DD ϖ E m r) r (L + 2 * E.natDegree)
      (δ * w ^ (2 * (L + 2 * E.natDegree : ℕ) : ℝ) : ℝ≥0) (algebraMap B Q c) (dX ϖ (kummerCocycle₄ ϖ τ) n b)) :
    ∃ b, ∀ P : ℝ, p ^ l ≤ P → p * P ≤ p ^ r → nv P (dX ϖ (kummerCocycle₄ ϖ τ) n b - algebraMap B Q c) ≤
      max δ (max (max ‖c‖₊ 1 *
          w ^ (E.natDegree * (m * (l * (3 / 2) - 3)) - (L + 2 * E.natDegree : ℕ) : ℝ))
        (max ‖c‖₊ 1 * ρ * w ^ (E.natDegree * (m * ((l - r) * (3 / 2))) + L / (2 * p) : ℝ))) := by
  obtain ⟨w0, w1, -⟩ := hK.pos_lt
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  obtain ⟨b, hb, z, y, hy, hz⟩ := exists_good hK hτ hη hm (by omega) hL hn hb hcong
  generalize L + 2 * E.natDegree = Λ at *
  have hT : tz ϖ r Λ ≠ 0 := fun h0 => by
    have := normAt_tz_eq_rpow le_rfl ϖ r Λ
    rw [h0, nv, map_zero] at this
    exact (NNReal.rpow_pos w0).ne this
  have ny (P : ℝ) (hP : 1 ≤ P) (hP' : P ≤ 2 * p ^ r) :
      nv P (algebraMap B Q y / tz ϖ r Λ) ≤ δ := by
    rw [nv, map_div₀, ← nv, ← nv, normAt_tz_eq_rpow hP, div_le_iff₀ (NNReal.rpow_pos w0)]
    refine ((gaussNorm_algebraMap_le_nnnorm hP y).trans hy).trans (mul_le_mul_right
      (NNReal.rpow_le_rpow_of_exponent_ge w0 w1.le ?_) _)
    rw [Int.cast_natCast, mul_div_left_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).2 hP') (by positivity)
  have hpl : (p : ℝ) ≤ p ^ l := le_self_pow₀ (by linarith) (by omega)
  have hlr : (p : ℝ) ^ l * p ≤ p ^ r := pow_succ (p : ℝ) l ▸ pow_le_pow_right₀ (by linarith) hr
  refine ⟨b, fun P hP hP' => ?_⟩
  rw [← sub_add_cancel (_ - _) (algebraMap B Q y / tz ϖ r Λ), sub_sub, max_comm]
  refine (Valuation.map_add _ _ _).trans (max_le_max ?_ (ny P (by linarith) (by nlinarith)))
  refine two_gap hK (hK.sharp_kummerCocycle_eq_one_of_mem hτ.1) hη hn hb (z := z) ?_ (fun P hP hP' => ?_) (fun P hP => ?_)
    (by omega) (by linarith) (by nlinarith) hP'
  · rw [← sub_sub, mul_sub, hz, mul_div_cancel₀ _ hT, map_add, add_sub_cancel_right]
  · exact (Valuation.map_add _ _ _).trans (max_le_max (gaussNorm_algebraMap_le_nnnorm hP _)
      ((ny P hP (by nlinarith)).trans (hδ.trans hρ)))
  · exact Valuation.map_add_le _
      ((hc P (by nlinarith [hP.2.1])).trans (mul_le_mul_left (le_max_left _ _) _))
      ((ny P hP.1 (by nlinarith [hP.2.2])).trans
        (hδ.trans (le_mul_of_one_le_left' (le_max_right _ _))))

theorem exists_coboundary_near {h : ℕ} (hh : 0 < h) {a : ℤ} (c : GalK K → B)
    {τ : GalK K} (hτ : τ ∈ H) (hη : IsPrimitiveRoot (sharp p R C (rt 1 (kummerCocycle₄ ϖ τ))) p)
    (he : ∀ g ∈ H, Eig h a (c g))
    (hx : ∀ j, ∃ x : DeRhamPeriodRingPlus₂ p R, (∀ g ∈ H∞, deRhamPlusAction p R g x = x) ∧
      ∀ g ∈ H, jB p R C (fr^[j] (c g)) = deRhamPlusAction p R g x - x) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ n₀, ∀ n ≥ n₀, ∃ b : ℤ →₀ K0 p O K, ∀ P, 1 ≤ P → P ≤ (p : ℝ) ^ (h + 1) →
      nv P (dX ϖ (kummerCocycle₄ ϖ τ) n b - algebraMap B Q (c τ)) ≤ ε := by
  obtain ha | ha := lt_or_ge a 0
  · exact ⟨0, fun n _ => ⟨0, fun P _ _ => by simp [dX, (he τ hτ).eq_zero ha]⟩⟩
  lift a to ℕ using ha
  obtain ⟨w0, w1, e0⟩ := hK.pos_lt
  have h1 := hK.sharp_kummerCocycle_eq_one_of_mem hτ.1
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have he0 : (0 : ℝ) < E.natDegree := Nat.cast_pos.2 e0
  have hh1 : (1 : ℝ) ≤ h := Nat.one_le_cast.2 hh
  have ha0 : (0 : ℝ) ≤ a := a.cast_nonneg
  obtain ⟨L, hL⟩ := (exists_rpow_le w0 w1 hε (max ‖c τ‖₊ 1)
    (E.natDegree * ((a + 2) * (-(h + 2) * (3 / 2)))) (t := 1 / (2 * p)) (by positivity)).exists
  obtain ⟨k, hk, hkΛ⟩ := ((exists_rpow_le w0 w1 hε (max ‖c τ‖₊ 1)
    (-(E.natDegree * ((a + 2) * 3)) - (L + 2 * E.natDegree : ℕ))
    (t := E.natDegree * (((a + 2) * h - a) * (3 / 2))) (mul_pos he0 (by nlinarith))).and
    (eventually_ge_atTop (L + 2 * E.natDegree))).exists
  have hρ : (rad p R C).1 ^ (a * k) = w ^ (E.natDegree * (3 / 2) * (a * k : ℕ) : ℝ) := by
    rw [NNReal.rpow_mul, NNReal.rpow_mul, ← hK.nnnorm_p, NNReal.rpow_natCast]
    rfl
  have ρ0 := pow_pos (rad p R C).2.1 (a * k)
  obtain ⟨n₀, hn₀⟩ := exists_cong hK c (a + 2) (h * k + h + 2) L (fun j _ => hx j)
    (ε := (min 1 ε * (rad p R C).1 ^ (a * k) * w ^ (2 * (L + 2 * E.natDegree : ℕ) : ℝ) : ℝ≥0))
    (by positivity)
  refine ⟨max n₀ (h + 2), fun n hn => ?_⟩
  obtain ⟨b₀, -, hw, hc⟩ := hn₀ (n + h * k) (by omega)
  obtain ⟨b, hb⟩ := normAt_sub_le_on_annulus hK hτ hη (l := h * k) (by omega) (Nat.mul_pos hh (by omega))
    (by omega) (hkΛ.trans ((by nlinarith : k ≤ h * k + h + 2).trans
      (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)) (by omega)
    (pow_le_one' (rad p R C).2.2.le _) (mul_le_of_le_one_left' (min_le_left _ _))
    (fun P => (he τ hτ).gaussNorm_eigenvector_le k) hw (hc τ hτ)
  obtain ⟨b', hb'⟩ := exists_descend (ϖ := ϖ) h1 (he τ hτ) n k b
  refine ⟨b', fun P hP hP' => le_of_mul_le_mul_right ((hb' P hP).trans_le ((hb _
    (le_mul_of_one_le_right (by positivity) hP) ?_).trans (max_le ?_ (max_le ?_ ?_)))) ρ0⟩
  · calc _ ≤ p * (p ^ (h * k) * (p : ℝ) ^ (h + 1)) := by gcongr
      _ = _ := by ring
  · exact mul_le_mul_left (min_le_right _ _) _
  · refine le_trans (le_of_eq ?_) (mul_le_mul_left hk _)
    rw [hρ, mul_assoc, ← NNReal.rpow_add w0.ne']
    congr 2
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (mul_le_mul_left hL _)
    rw [mul_right_comm]
    congr 3
    push_cast
    ring
end PeriodRingTheory
