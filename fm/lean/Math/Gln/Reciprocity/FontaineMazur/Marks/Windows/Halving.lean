import Gln.Reciprocity.FontaineMazur.Marks.Windows.RampWeights
import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.PencilLawAtFraction

later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone Finset ParabolicBundle FiltrationCone ModP
  DigitProfile Function DigitHeight Filter Topology
open scoped NNReal RealInnerProductSpace
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
noncomputable section
namespace FontaineMazurTheory.Windows

variable {F δ : Type} [Field F] [Fintype δ] {w : δ → 𝓞 F} {k k' K q : ℕ}

section RampHalving
variable {x y : 𝓞 F}

theorem smallCombinations_mono (h : x ∈ smallCombinations w univ k) (le : k ≤ k') : x ∈ smallCombinations w univ k' :=
  let ⟨n, c, hn, hc, eq⟩ := h
  ⟨n, c, by omega, fun j => (hc j).trans (by omega), eq⟩

theorem smallCombinations_int {n : ℤ} (h : |n| ≤ k) : (n : 𝓞 F) ∈ smallCombinations w univ k := ⟨n, 0, h, by simp, by simp⟩

theorem smallCombinations_add (h : x ∈ smallCombinations w univ k) (h' : y ∈ smallCombinations w univ k') :
    x + y ∈ smallCombinations w univ (k + k') := by
  obtain ⟨n, c, hn, hc, rfl⟩ := h
  obtain ⟨n', c', hn', hc', rfl⟩ := h'
  refine ⟨n + n', c + c', (abs_add_le ..).trans (add_le_add hn hn'),
    fun j => (abs_add_le (c j) _).trans (add_le_add (hc j) (hc' j)), ?_⟩
  simp [add_mul, sum_add_distrib]
  ring

theorem smallCombinations_mul {a : ℤ} (ha : |a| ≤ k') (h : x ∈ smallCombinations w univ k) :
    a * x ∈ smallCombinations w univ (k' * k) := by
  obtain ⟨n, c, hn, hc, rfl⟩ := h
  refine ⟨a * n, fun j => a * c j, by grw [abs_mul, ha, hn, Nat.cast_mul],
    fun j => by grw [abs_mul, ha, hc, Nat.cast_mul], ?_⟩
  simp [mul_add, mul_sum, mul_assoc]

theorem smallCombinations_div (hq : 0 < q) (h : x ∈ smallCombinations w univ (q * q)) :
    ∃ a b, a ∈ smallCombinations w univ q ∧ b ∈ smallCombinations w univ q ∧ x = q * a + b := by
  have pos : (0 : ℤ) < q := mod_cast hq
  have div {n : ℤ} (le : |n| ≤ (q * q : ℕ)) : ∃ a b : ℤ, |a| ≤ q ∧ |b| ≤ q ∧ n = q * a + b := by
    obtain ⟨lo, hi⟩ := abs_le.1 le
    push_cast at lo hi
    refine ⟨n / q, n % q, abs_le.2 ⟨Int.le_ediv_of_mul_le pos (by linarith),
      Int.ediv_le_of_le_mul pos hi⟩, ?_, (Int.mul_ediv_add_emod ..).symm⟩
    rw [abs_of_nonneg (Int.emod_nonneg _ pos.ne')]
    exact (Int.emod_lt_of_pos _ pos).le
  obtain ⟨n, c, hn, hc, rfl⟩ := h
  obtain ⟨a, b, ha, hb, rfl⟩ := div hn
  choose a' b' ha' hb' eq using fun j => div (hc j)
  refine ⟨_, _, ⟨a, a', ha, ha', rfl⟩, ⟨b, b', hb, hb', rfl⟩, ?_⟩
  simp [eq, mul_add, add_mul, mul_sum, mul_assoc, sum_add_distrib]
  ring

end RampHalving

variable [NumberField F] {A : FiltrationCone F} {l : ℝ≥0} {r r' ε D : ℝ} {V X Y : SampleSpace → 𝓞 F}

theorem fullPair_mul (h : FullPair A l X Y) {q : 𝓞 F} (hq : q ≠ 0) :
    FullPair A l (fun o => q * X o) Y := by
  have := h.linearMap (T := Matrix.toLin' (Matrix.diagonal (Sum.elim (fun _ => q) 1))) (by simp [hq])
  unfold FullPair
  convert this using 1
  funext o i
  cases i <;> simp [Matrix.mulVec_diagonal]

theorem far_fibre (h : FullPair A l X Y) (far : HasDominantDenominator (1 : 𝓞 F) q) :
    harderNarasimhanFibre ⟨farMarkedPoint F, farMarkedPoint_injective⟩ (fun v : Option (Fin K) =>
      v.elim (z A l Y) fun v => z A l fun o => X o + -((v : ℕ) + 1) * Y o) (((1 : 𝓞 F) : F) / q : F) =
    z A l Y ∔ (K : ℝ≥0) • z A l fun o => q * X o + Y o := by
  classical
  have ne : (q : F) ≠ 0 := mod_cast far.pos.ne'
  have ne' : (q : 𝓞 F) ≠ 0 := mod_cast far.pos.ne'
  let γ : GL (Fin 2) F := .mkOfDetNeZero !![q, 0; 0, 1] (by simpa using ne)
  let ν : Option (Fin K) ↪ OnePoint F :=
    ⟨(γ • farMarkedPoint F ·), (MulAction.injective γ).comp farMarkedPoint_injective⟩
  let node (i : Fin K) : 𝓞 F := -((i : ℕ) + 1) * q
  have integral (v) : ν v = (v.elim .infty (node ·) : OnePoint (𝓞 F)).map (algebraMap _ F) := by
    cases v <;> simp [ν, γ, node, farMarkedPoint, OnePoint.smul_infty_eq_ite,
      OnePoint.smul_some_eq_ite, mul_comm]
  have moved : γ • ((((1 : 𝓞 F) : F) / q : F) : OnePoint F) = ((1 : 𝓞 F) : F) := by
    simp [γ, OnePoint.smul_some_eq_ite, ne]
  have off : ↑((1 : 𝓞 F) : F) ∉ Set.range ν := fun ⟨v, eq⟩ =>
    far.notMem_range_farMarkedPoint ⟨v, MulAction.injective γ (eq.trans moved.symm)⟩
  have same (v : Fin K) : z A l (fun o => q * X o + node v * Y o) =
      z A l fun o => X o + -((v : ℕ) + 1) * Y o := by
    rw [← z_mul ne' (local_of_full (full_left (fullPair_shear h (-((v : ℕ) + 1)))))]
    exact congrArg _ (funext fun o => by ring)
  rw [harderNarasimhanFibre_mobius ν _ _ γ fun _ => rfl, moved]
  simpa only [Fintype.card_fin, same, one_mul] using fibre_eq (fullPair_mul h ne') integral off

theorem far_law (hK : 2 ≤ K) (far : HasDominantDenominator (1 : 𝓞 F) q) {ω W : A} {x : Fin K → A}
    {g : ℝ} (hg : g ≤ 2 * l) (data : ∀ v : Option _, letI p := v.elim ω x
      ‖p‖ = g ∧ dist p (p.truncate (l * K)) ≤ ε ∧ NearHeightLE r p D)
    (eq : harderNarasimhanFibre ⟨farMarkedPoint F, farMarkedPoint_injective⟩ (·.elim ω x)
      (((1 : 𝓞 F) : F) / q : F) = W) (norm : ‖W‖ ^ 2 = (K ^ 2 + 1) * g ^ 2)
    (hr : (1 + 1 / K) * (r + ε) ≤ r') (hr' : r' ≤ l / K ^ 3) :
    NearHeightLE (K * r') W
      (K * ((1 + 1 / K) * D + (g ^ 2 + 16 * l ^ 2 / K) * Real.log q + 312 * l ^ 2 * K ^ 5)) := by
  intro Λ
  have two : (2 : ℝ) ≤ K := mod_cast hK
  have q_one : (1 : ℝ) ≤ q := mod_cast far.pos
  have log_q := Real.log_nonneg q_one
  have g_nonneg : 0 ≤ g := (data none).1 ▸ EuclideanCone.norm_nonneg _
  have W_nonneg := EuclideanCone.norm_nonneg W
  obtain ⟨G, G_eq⟩ : ∃ G : ℝ≥0, G = 8 * (Real.log q + K) * (2 * K * (l * K)) := ⟨.mk _ (by positivity), rfl⟩
  have law : lipschitzHeight Λ 0 W ≤ (K + 1) * (D + (Λ + G) * r) + (Λ + G) * ((K + 1) * ε) +
      (Real.log q * g * ‖W‖ + K * ((Real.log q + K) * g * ‖W‖) - Real.log q * ‖W‖ ^ 2 +
        72 * ((K + 1) * (l * K)) ^ 2 * K ^ 2) := by
    obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
    have law := lipschitzHeight_farMarkedPoint_le (Λ := Λ) (G := G) (R := l * (n + 1 : ℕ)) far one_pos
      (fun _ => by simpa using isCoprime_one_left) one_pos ω x
    have one : ((1 : ℕ) : ℝ≥0) • ω = ω := by simp
    simp only [one, eq] at law
    replace law := law (fun v => by rw [(data v).1, NNReal.coe_mul, NNReal.coe_natCast]; nlinarith [l.coe_nonneg])
      (by rw [G_eq]; push_cast; rw [Real.log_one, zero_add]; gcongr; linarith [n.cast_nonneg (α := ℝ)])
    have trivial (y) : (A.divisorPairing (1 : ℕ)).pair y ω = 0 := by
      simpa [meanLogAbs_one] using (A.divisorPairing (1 : ℕ)).abs_pair_le y ω
    have hub : (A.divisorPairing (1 * q ^ 1 : ℕ)).pair W ω ≤ Real.log q * g * ‖W‖ :=
      (le_abs_self _).trans <| (BusemannPairing.abs_pair_le ..).trans <| by
        simp [meanLogAbs_natCast, show ‖ω‖ = g from (data none).1]
    have spoke (v : Fin (n + 1)) : (A.divisorPairing (1 + (v + 1 : ℕ) * q)).pair W (x v) ≤
        (Real.log q + (n + 1 : ℕ)) * g * ‖W‖ := by
      refine (le_abs_self _).trans <| (BusemannPairing.abs_pair_le ..).trans ?_
      rw [show ‖x v‖ = g from (data (some v)).1,
        show ((1 + (v + 1 : ℕ) * q : 𝓞 F) : F) = (1 + (v + 1) * q : ℕ) by simp, meanLogAbs_natCast]
      gcongr
      have : ((v : ℕ) : ℝ) ≤ n := mod_cast Nat.lt_succ_iff.1 v.2
      grw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by linarith),
        ← Real.add_one_le_exp]
      push_cast
      nlinarith
    simp only [trivial] at law
    grw [hub, sum_le_sum fun v _ => spoke v, sum_le_sum fun v _ => (data v).2.2 (Λ + G),
      sum_le_sum fun v _ => (data v).2.1] at law
    simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at law
    exact law.trans_eq (by push_cast; ring)
  have radius : (K + 1) * (r + ε) ≤ K * r' := by grw [← hr]; exact le_of_eq (by field)
  have cost : G * (K * r') ≤ 16 * (Real.log q + K) * l ^ 2 := by grw [hr', G_eq]; exact le_of_eq (by field)
  have main : (K + 1) * g * ‖W‖ - ‖W‖ ^ 2 ≤ K * g ^ 2 := by nlinarith [sq_nonneg ((K + 1) * g - ‖W‖)]
  have short : ‖W‖ ≤ 2 * K * g := le_of_sq_le_sq (by rw [norm, mul_pow _ g]; gcongr; nlinarith) (by positivity)
  have pow (i) (le : i ≤ 6) : (l : ℝ) ^ 2 * K ^ i ≤ l ^ 2 * K ^ 6 := by gcongr; linarith
  have second : K ^ 2 * g * ‖W‖ ≤ 8 * (l ^ 2 * K ^ 3) := by grw [short, hg, hg]; exact le_of_eq (by ring)
  rw [show K * ((1 + 1 / K) * D + (g ^ 2 + 16 * l ^ 2 / K) * Real.log q + 312 * l ^ 2 * K ^ 5) =
    (K + 1) * D + (K * g ^ 2 + 16 * l ^ 2) * Real.log q + 312 * l ^ 2 * K ^ 6 by field]
  linarith [mul_le_mul_of_nonneg_left radius (show (0 : ℝ) ≤ Λ + G by positivity),
    mul_le_mul_of_nonneg_left main log_q, pow 1 (by omega), pow 3 (by omega), pow 4 (by omega), pow 5 (by omega)]

variable (A w l k r D) in
def Bound : Prop := ∀ V, (∀ o, V o ∈ smallCombinations w univ k) → Full A l V → NearHeightLE r (z A l V) D

theorem Bound.mono {D'} (h : Bound w k A l r D) (hk : k' ≤ k) (hr : r ≤ r') (hD : D ≤ D') :
    Bound w k' A l r' D' := fun V mem full => (h V (fun o => smallCombinations_mono (mem o) hk) full).mono hr hD

theorem halve (hl : 0 < l) (hK : 2 ≤ K) (hq : 2 ≤ q) (h : Bound w (38 * K * q) A l r D)
    (tails : ∀ V, Full A l V → dist (z A l V) ((z A l V).truncate (l * K)) ≤ ε)
    (hr : (1 + 1 / K) * (r + ε) ≤ r') (hr' : r' ≤ l / K ^ 3) : Bound w (q * q) A l r'
      ((1 + 1 / K) * D + (len l ^ 2 + 16 * l ^ 2 / K) * Real.log q + 312 * l ^ 2 * K ^ 5) := by
  intro V mem full
  have ne : (q : 𝓞 F) ≠ 0 := by simp; omega
  have far : HasDominantDenominator (1 : 𝓞 F) q := ⟨isCoprime_one_left, by omega, by simpa [house]⟩
  choose! a b ha hb eq using fun x (hx : x ∈ smallCombinations w univ (q * q)) => smallCombinations_div far.pos hx
  obtain ⟨S, T, indep, S_le, T_le, first⟩ := exists_fullPair (A := A) hl (local_of_full full) a b
  refine noise_nearHeightLE_of_add_independent (T := fun o => q * S o + T o) full (indep.mono (by simp +contextual [FactorsThrough]) .rfl) ?_
  set X₁ := fun o => (S o : 𝓞 F) + a (V o)
  set Y₁ := fun o => (T o : 𝓞 F) + b (V o)
  let U := concat (vec X₁) (vec Y₁)
  have known {o o'} (e : U o = U o') : X₁ o = X₁ o' ∧ Y₁ o = Y₁ o' := ⟨congrFun e (.inl ()), congrFun e (.inr ())⟩
  obtain ⟨N, fresh, N_le, noise⟩ := noise_exists_independent_bounded_hasFullNorm A Unit first.isLocal
  let X := fun o => (-N o () : ℤ) + X₁ o
  let Y := fun o => q * N o () + Y₁ o
  have both : FullPair A l X Y := by
    have := first.add_of_independent (V' := concat (vec fun o => (-N o () : ℤ)) (vec fun o => q * N o ()))
      (fresh.symm.mono .rfl fun _ _ e => by funext i; cases i <;> simp [e])
    unfold FullPair
    convert this using 1
    funext o i
    cases i <;> exact add_comm ..
  have X_mem (o) : X o ∈ smallCombinations w univ (19 * q) := smallCombinations_mono (smallCombinations_add (smallCombinations_int (k := 9) (by simpa using N_le o ()))
    (smallCombinations_add (smallCombinations_int (k := 9) (S_le o)) (ha _ (mem o)))) (by omega)
  have Y_mem (o) : Y o ∈ smallCombinations w univ (19 * q) := by
    have := smallCombinations_mul (w := w) (Nat.abs_cast q).le (smallCombinations_int (k := 9) (N_le o ()))
    rw [Int.cast_natCast] at this
    exact smallCombinations_mono (smallCombinations_add this (smallCombinations_add (smallCombinations_int (k := 9) (T_le o)) (hb _ (mem o)))) (by omega)
  have sum (o) : q * X o + Y o = q * X₁ o + Y₁ o := by simp only [X, Y]; push_cast; ring
  rw [show (fun o => (q * S o + T o : 𝓞 F)) + V = fun o => q * X o + Y o from funext fun o => by
    simp only [sum, X₁, Y₁, Pi.add_apply]
    linear_combination eq _ (mem o)]
  have top : FullPair A l (fun o => q * X o + Y o) Y := by
    simpa only [one_mul] using fullPair_shear (fullPair_mul both ne) 1
  have law := far_law (ε := ε) (D := D) hK far (len_le hl) (by
      rintro (_ | v)
      · exact ⟨norm_z (full_right both), tails _ (full_right both),
          h _ (fun o => smallCombinations_mono (Y_mem o) (by nlinarith)) (full_right both)⟩
      have own := full_left (fullPair_shear both (-((v : ℕ) + 1)))
      refine ⟨norm_z own, tails _ own, h _ (fun o => ?_) own⟩
      have := smallCombinations_mul (a := -((v : ℕ) + 1)) (k' := K) (abs_le.2 (by omega)) (Y_mem o)
      push_cast at this
      exact smallCombinations_mono (smallCombinations_add (X_mem o) this) (by nlinarith)) (far_fibre both far) (by
      rw [norm_coneAdd_sq, EuclideanCone.inner_smul_right, inner_comm, inner_z top,
        EuclideanCone.norm_smul, norm_z (full_left top), norm_z (full_right top)]
      push_cast
      ring) hr hr'
  have zero : condProj U (z A l Y) = 0 := by
    have own : Full A l fun o => q * N o () := full_mul ne <|
      (noise l hl).of_le_smul fun _ => rampOn_le (by linarith [l.coe_nonneg])
    have : ⟪condProj U (z A l Y), z A l Y⟫ ≤ 0 := own.inner_digitPoint_add_nonpos (V' := vec Y₁) (Z := U)
      (fresh.mono (fun _ _ e => by funext _; simp [e]) .rfl) (fun _ _ e => funext fun _ => (known e).2)
      (dependsOnVar_condProj _ _)
    rw [inner_comm, inner_condProj_self] at this
    simpa using this
  have lies : DependsOnVar (z A l fun o => q * X o + Y o) U :=
    dependsOnVar_digitPoint.mono fun _ _ e => funext fun _ => by simp only [vec, sum, known e]
  replace law := (law.condProj U).smul (K : ℝ≥0)⁻¹
  rw [(lies.nnreal_smul K).condProj_coneAdd (by simp [zero, EuclideanCone.inner_smul_left, inner_z top]), zero,
    zero_coneAdd, inv_smul_smul₀ (by simp; omega)] at law
  simpa only [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_cancel_left₀ (show (K : ℝ) ≠ 0 by simp; omega)] using law

theorem tails_le (hl : 0 < l) (full : Full A l V) {R : ℝ≥0} (hR : (2 : ℝ) ^ 21 ≤ R) :
    dist (z A l V) ((z A l V).truncate (l * R)) ≤ l * (4 * Real.exp (-(R / 8))) :=
  (full.dist_truncate_le (t := R / 8) (NNReal.coe_pos.2 hl) (fun _ => rampOn_le (by linarith [l.coe_nonneg]))
    (by simp; nlinarith [l.coe_nonneg])).trans_eq (by push_cast; ring)

theorem pow_le_exp (hK : 0 < K) (j : ℕ) : (1 + 1 / K : ℝ) ^ j ≤ Real.exp (j / K) := by
  grw [add_comm, Real.add_one_le_exp, ← Real.exp_nat_mul, mul_one_div]

theorem radius_le {j : ℕ} (hK : 6 ≤ K) (hj : j ≤ K) : (1 + 1 / K : ℝ) ^ j * ((j + 1) * (l / K ^ 5)) ≤ l / K ^ 3 := by
  have six : (6 : ℝ) ≤ K := mod_cast hK
  grw [pow_le_exp (by omega), hj, hj, div_self (by positivity), Real.exp_one_lt_three.le, ← mul_assoc,
    show 3 * ((K : ℝ) + 1) ≤ K ^ 2 by nlinarith]
  exact le_of_eq (by field)

variable (A w) in
theorem iterate : ∃ (c : ℝ≥0) (C : ℕ), ∀ᶠ K : ℕ in atTop, ∀ l > 0, ∀ j ≤ K,
    Bound w (38 * K * (38 * K * 2 ^ 2 ^ j)) A l ((1 + 1 / K) ^ j * ((j + 1) * (l / K ^ 5)))
      ((1 + 1 / K) ^ j * ((len l ^ 2 + 16 * l ^ 2 / K) * (2 ^ j * Real.log 2) + (j + 1) * (c * l ^ 2 * K ^ C))) := by
  obtain ⟨c, C, base⟩ := small_height A w univ
  have decay : ∀ᶠ K : ℕ in atTop, (K / 8 : ℝ) ^ 5 * Real.exp (-(K / 8)) < 1 / (4 * 8 ^ 5) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))).eventually_lt_const (by norm_num)
  refine ⟨c + 1072, 5 * C + 5, ?_⟩
  filter_upwards [decay, eventually_ge_atTop (2 ^ 21)] with K decay hK l hl j hj
  have large : (2 : ℝ) ^ 21 ≤ K := mod_cast hK
  have one : (1 : ℝ) ≤ K := by linarith
  have t_one : (1 : ℝ) ≤ 1 + 1 / K := by simp
  induction j with
  | zero =>
    refine Bound.mono (k := K ^ 5) (base _ (Nat.one_le_pow _ _ (by omega)) l hl) ?_ (by simp) ?_
    · calc _ = 2888 * K ^ 2 := by ring
        _ ≤ K ^ 3 * K ^ 2 := by gcongr; exact le_trans (by omega) (Nat.le_self_pow three_ne_zero K)
        _ = _ := by ring
    · simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, Nat.cast_pow, ← pow_mul]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      gcongr <;> simp
  | succ j ih =>
    have pow_one : (1 : ℝ) ≤ (1 + 1 / K) ^ j := one_le_pow₀ t_one
    refine (halve (ε := l / K ^ 5) hl (by omega) (le_mul_of_le_of_one_le (by omega) Nat.one_le_two_pow)
      (ih (by omega)) (fun V full => (tails_le (R := K) hl full large).trans ?_) ?_ (radius_le (by omega) hj)).mono
      (le_of_eq (by ring)) le_rfl ?_
    · rw [← mul_one_div (l : ℝ), NNReal.coe_natCast]
      gcongr
      rw [le_div_iff₀ (by positivity)]
      linarith
    · rw [pow_succ' _ j, mul_assoc]
      gcongr _ * ?_
      push_cast
      nlinarith [show (0 : ℝ) ≤ l / K ^ 5 by positivity]
    set a : ℝ := len l ^ 2 + 16 * l ^ 2 / K
    set E : ℝ := (c + 1072 : ℝ≥0) * l ^ 2 * K ^ (5 * C + 5)
    have a_nonneg : 0 ≤ a := by positivity
    have a_le : a ≤ 20 * l ^ 2 := by
      nlinarith [len_le hl, len_nonneg (l := l), div_le_self (a := 16 * (l : ℝ) ^ 2) (by positivity) one]
    have log_le : Real.log (38 * K * 2 ^ 2 ^ j : ℕ) ≤ 38 * K + 2 ^ j * Real.log 2 := by
      push_cast
      grw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_le_self (x := 38 * K) (by positivity)]
      simp
    have error : a * (38 * K) + 312 * l ^ 2 * K ^ 5 ≤ E := by
      have pow (i) (le : i ≤ 5) : (l : ℝ) ^ 2 * K ^ i ≤ l ^ 2 * K ^ (5 * C + 5) := by gcongr; omega
      grw [a_le]
      simp only [E]
      push_cast
      linarith [pow 1 (by omega), pow 5 le_rfl, show (0 : ℝ) ≤ c * l ^ 2 * K ^ (5 * C + 5) by positivity]
    have gain : a * (2 ^ j * Real.log 2) + E ≤ (1 + 1 / K) ^ (j + 1) * (a * (2 ^ j * Real.log 2) + E) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ t_one)
    grw [log_le]
    push_cast
    generalize (1 + 1 / K : ℝ) = t at gain ⊢
    linear_combination gain + error

variable (A w) in
theorem sharp_height (B : ℕ) (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ l > 0,
    Bound w (B * 2 ^ 2 ^ m) A l (ε * l) ((len l ^ 2 + ε * l ^ 2) * (2 ^ m * Real.log 2)) := by
  obtain ⟨c, C, bound⟩ := iterate w A
  have inv : Tendsto (fun m : ℕ => (1 / m : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  let f (m : ℕ) : ℝ := 16 * (1 / m) ^ 2 + (1 + 1 / m) * (m ^ (2 * C + 1) / 2 ^ m) * (c / Real.log 2)
  have limit := (inv.rexp.mul ((((inv.pow 2).const_mul 16).add (((inv.const_add 1).mul
    (tendsto_pow_const_div_const_pow_of_one_lt (2 * C + 1) one_lt_two)).mul_const (c / Real.log 2))).const_add 4))
  filter_upwards [(tendsto_pow_atTop two_ne_zero).eventually bound, eventually_ge_atTop (B + 6),
    limit.eventually_lt_const (u := 4 + ε) (by simpa), (inv.pow 6).eventually_lt_const (u := ε) (by simpa)]
    with m bound large (small : Real.exp (1 / m) * (4 + f m) < 4 + ε) tiny l hl
  have le_sq : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
  have pos : (0 : ℝ) < m := by simp; omega
  refine (bound l hl m le_sq).mono (by rw [← mul_assoc]; gcongr; nlinarith) ?_ ?_
  · grw [radius_le (by omega) le_sq, ← tiny]
    exact le_of_eq (by push_cast; field)
  grw [pow_le_exp (by omega), show (m / (m ^ 2 : ℕ) : ℝ) = 1 / m by push_cast; field]
  calc _ = Real.exp (1 / m) * (len l ^ 2 + l ^ 2 * f m) * (2 ^ m * Real.log 2) := by
        simp only [f]
        push_cast
        field
    _ ≤ _ := by
        gcongr
        have one : 1 ≤ Real.exp (1 / m) := Real.one_le_exp (by positivity)
        have short : len l ^ 2 ≤ 4 * l ^ 2 := by nlinarith [len_le hl, len_nonneg (l := l)]
        nlinarith [mul_le_mul_of_nonneg_left small.le (sq_nonneg (l : ℝ))]

end FontaineMazurTheory.Windows
