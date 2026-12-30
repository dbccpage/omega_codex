import Gln.Reciprocity.FontaineMazur.Heights.SlopeInequality

open Finset NumberField ParabolicBundle ValuedModule RankModule Filter Topology
open scoped NNReal RealInnerProductSpace House Polynomial PowerSeries
noncomputable section
namespace FontaineMazurTheory.Heights

variable {K : Type} [Field K] [NumberField K]

section Chebyshev
open Polynomial

variable (K) in
def cheb : ℕ → (𝓞 K)[X]
  | 0 => 2
  | 1 => 4 * X + 8
  | j + 2 => (4 * X + 8) * cheb (j + 1) - 4 * X ^ 2 * cheb j

theorem cheb_zero_ne : ∀ j, (cheb K j).coeff 0 ≠ 0
  | 0 => by simp [cheb]
  | 1 => by simp [cheb]
  | j + 2 => by simpa [cheb] using cheb_zero_ne (j + 1)

theorem cheb_degree : ∀ j, (cheb K j).natDegree ≤ j
  | 0 => by simp [cheb]
  | 1 => by rw [cheb]; compute_degree
  | j + 2 => by
    have := cheb_degree j
    have := cheb_degree (j + 1)
    rw [cheb]; compute_degree; omega

theorem cheb_eval {u κ : (𝓞 K)⟦X⟧} (h : (1 - 2 * u) ^ 2 * κ = 8) :
    ∀ j, aeval (u * κ) (cheb K j) = κ ^ j * (1 + (4 * u ^ 2) ^ j)
  | 0 => by simp [cheb, map_ofNat]; norm_num
  | 1 => by simp [cheb, map_ofNat]; linear_combination -h
  | j + 2 => by
    simp [cheb, map_ofNat, cheb_eval h j, cheb_eval h (j + 1)]
    linear_combination -κ ^ (j + 1) * (1 + (4 * u ^ 2) ^ (j + 1)) * h

def adic (K : Type) [Field K] (e : ℕ) : K[X] := X ^ (e % 4) * (X ^ 4 - 1) ^ (e / 4)

theorem adic_monic (e) : (adic K e).IsMonicOfDegree e := by
  have : (X ^ 4 - 1 : K[X]).IsMonicOfDegree 4 := ⟨by compute_degree!, by monicity!⟩
  simpa [Nat.mod_add_div] using! (isMonicOfDegree_X_pow K (e % 4)).mul (this.pow (e / 4))

theorem sum_adic {p : (𝓞 K)[X]} {m i : ℕ} (lt : p.natDegree < m) (hi : i < 4) :
    ∑ e ∈ range (4 * m), ((if e % 4 = i then p.coeff (e / 4) else 0 : 𝓞 K) : K) • adic K e =
      X ^ i * aeval (X ^ 4 - 1) p := by
  rw [aeval_eq_sum_range' lt]
  clear lt
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add, sum_range_add, ih, sum_range_succ _ m, mul_add, sum_eq_single (s := range 4) i]
    · simp [adic, Nat.mod_eq_of_lt hi, show (4 * m + i) / 4 = m by omega]
      rfl
    · intro j hj ne
      rw [if_neg (by simp at hj; omega)]; simp
    · simp [hi]

theorem top_mem {M : RankModule K} {ι κ : Type} [Fintype ι] (D : ParabolicStructure M ι) {a : ι → K}
    (ha : ∀ v, D.markedPoint v = a v) (S : Finset κ) (p : κ → K[X]) (η : κ → M.Carrier) {e : ℕ}
    (deg : ∀ k ∈ S, (p k).natDegree ≤ e)
    (jets : ∀ v (j : ℕ), ∑ k ∈ S, (taylor (a v) (p k)).coeff j • η k ∈
      ((D.weightedFlag v).step (D.jumpBound v - j)).toSubmodule) :
    ∑ k ∈ S, (p k).coeff e • η k ∈
      ((D.harderNarasimhanAt .infty).step (D.totalJumpBound - e)).toSubmodule := by
  refine D.map_evalMatrix_le_step_harderNarasimhanAt (e := e) _ le_rfl (Sub.mem_map.2
    ⟨fun i => ∑ k ∈ S, (p k).coeff i • η k, mem_parabolicSections.2 fun v j _ => ?_, ?_⟩)
  · convert jets v j using 1
    simp only [moduleJet, Matrix.onTuples_apply, smul_sum, smul_smul, ha]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [← sum_smul]
    congr 1
    exact jetMatrix_coe_mulVec (a v) (Nat.lt_succ_of_le (deg k hk)) (.last j)
  · have (u : Unit) (i : Fin (e + 1)) : evalMatrix (A := K) .infty (e + 1) u i = _ :=
      jetMatrix_infty_apply 0 i
    funext u
    simp [Matrix.onTuples_apply, this]

end Chebyshev

section Series
open PowerSeries

theorem size_nat (r : ℝ≥0) (n : ℕ) : SizeLE r (n : (𝓞 K)⟦X⟧) n := by
  simpa using (sizeLE_C (r := r) (n : 𝓞 K)).mono (le_of_eq (b := (n : ℝ))
    (by simpa using! house_intCast (K := K) n))

theorem cheb_size {ϱ τ : ℝ≥0} (lt : 2 * (ϱ : ℝ) < 1) (h : (τ : ℝ) * (1 - 2 * ϱ) ^ 2 = 8) (j) :
    SizeLE (ϱ * τ) (Polynomial.aeval (X : (𝓞 K)⟦X⟧) (cheb K j)) (2 * τ ^ j) := by
  let R (j) := Polynomial.aeval (X : (𝓞 K)⟦X⟧) (cheb K j)
  suffices SizeLE (ϱ * τ) (R j) (2 * τ ^ j) ∧
    SizeLE (ϱ * τ) (R (j + 1) - 2 * X * R j) (2 * τ ^ (j + 1) * (1 - 2 * ϱ)) from this.1
  have two := (size_nat (K := K) (ϱ * τ) 2).mul (sizeLE_X _)
  induction j with
  | zero =>
    refine ⟨by simpa [R, cheb, map_ofNat] using size_nat (K := K) _ 2, ?_⟩
    convert (size_nat (K := K) (ϱ * τ) 8).mono ?_ using 1
    · simp [R, cheb, map_ofNat]; ring
    · have := mul_nonneg τ.coe_nonneg (sub_pos.2 lt).le
      push_cast; nlinarith [ϱ.coe_nonneg]
  | succ j ih =>
    have next : SizeLE (ϱ * τ) (R (j + 1)) (2 * τ ^ (j + 1)) := by
      convert (two.mul ih.1).add ih.2 using 1 <;> push_cast <;> ring
    refine ⟨next, ?_⟩
    convert (two.mul ih.2).add ((size_nat _ 8).mul next) using 1
    · simp [R, cheb, map_ofNat]; ring
    · push_cast; linear_combination 2 * τ ^ (j + 1) * h

theorem exists_disc {ϱ τ : ℝ≥0} (lt : 2 * (ϱ : ℝ) < 1) (h : (τ : ℝ) * (1 - 2 * ϱ) ^ 2 = 8) :
    ∃ (t κ : (𝓞 K)⟦X⟧) (N : ℝ), 1 ≤ N ∧ constantCoeff t ≠ 0 ∧ SizeLE ϱ (1 + X * t) N ∧
      SizeLE ϱ κ τ ∧ (1 - 2 * X) ^ 2 * κ = 8 ∧ (1 + X * t) ^ 4 - 1 = X * κ := by
  obtain ⟨t, eq, size⟩ := PoleDiscs.exists_eq_X_mul_one_add_sq (K := K) (a := 2 * ϱ) (mod_cast lt.le)
  rw [show 2 * ϱ / 2 = ϱ by simp] at size
  have zero : constantCoeff t = 0 := by simpa using congrArg constantCoeff eq
  obtain ⟨f, fsize, feq⟩ := size.exists_inverse zero lt
  obtain ⟨g, gsize, geq⟩ := ((size_nat (K := K) ϱ 2).mul (sizeLE_X _)).exists_inverse (by simp) lt
  have chi : 1 + X * (2 * (1 + t * t) * f) = (1 + t) * f := by linear_combination -feq - 2 * f * eq
  have one : SizeLE ϱ (1 : (𝓞 K)⟦X⟧) 1 := by simpa using size_nat (K := K) ϱ 1
  push_cast at geq
  refine ⟨2 * (1 + t * t) * f, 8 * g ^ 2, _, le_max_left .., ?_,
    chi ▸ ((one.add size).mul fsize).mono (le_max_right ..),
    ((size_nat ϱ 8).mul (gsize.pow 2)).mono ?_, ?_, ?_⟩
  · have : constantCoeff f = 1 := by simpa [zero] using congrArg constantCoeff feq
    simp [zero, this, map_ofNat]
  · have := (sub_pos.2 lt).ne'
    push_cast; rw [← h]; field_simp; rfl
  · linear_combination 8 * ((1 - 2 * X) * g + 1) * geq
  · have sq : ((1 + t) * f) ^ 2 = (1 + 2 * X) * g := by
      linear_combination -((1 + t) * f) ^ 2 * geq + 4 * f ^ 2 * g * eq +
        (1 + 2 * X) * g * ((1 - t) * f + 1) * feq
    rw [chi, show 4 = 2 * 2 from rfl, pow_mul, sq]
    linear_combination ((1 - 2 * X) * g + 1) * geq

theorem exists_jet (v : K) {t V : K⟦X⟧} (ht : constantCoeff t ≠ 0) (hV : constantCoeff V ≠ 0) (i : ℕ) :
    ∃ c : ℕ → K, c i ≠ 0 ∧ ∀ (p : K[X]) g, Polynomial.aeval (C v + X * t) p = V * g →
      coeff i g = ∑ j ∈ range (i + 1), c j * (p.taylor v).coeff j := by
  refine ⟨fun j => coeff i (X ^ j * (V⁻¹ * t ^ j)), by simp [coeff_X_pow_mul', ht, hV], fun p g eq => ?_⟩
  have : g = V⁻¹ * Polynomial.aeval (X * t) (p.taylor v) := by
    simp [Polynomial.taylor_apply, Polynomial.aeval_comp, add_comm _ (C v), eq, ← mul_assoc, hV]
  rw [this]
  induction p.taylor v using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add, hp, hq, sum_add_distrib]
  | monomial n a =>
    rw [show V⁻¹ * Polynomial.aeval (X * t) (.monomial n a) = C a * (X ^ n * (V⁻¹ * t ^ n)) by
      simp; ring]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, mul_ite, mul_zero, sum_ite_eq, coeff_C_mul]
    simp +contextual [coeff_X_pow_mul', mul_comm a]

theorem radius_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ω e : ℕ) :
    logRadius α β ω e ≤ α + α * (e / 4 : ℕ) - β * (e / 4 + (ω - e / 4) : ℕ) := by
  have a : (4 * (e / 4 : ℕ) : ℝ) ≤ e := by norm_cast; omega
  have b : (e : ℝ) ≤ 4 * (e / 4 : ℕ) + 3 := by norm_cast; omega
  rw [logRadius, show e / 4 + (ω - e / 4) = max (e / 4) ω by omega, Nat.cast_max, ← mul_one_add]
  gcongr <;> linarith

variable {G : Type} [Monoid G] {M : RankModule K} {action : M.Action G} {L : GlobalLattices action}
  {𝒟 : M.toValuedModule.SubspaceFamily}

theorem law_aux (d : SubspaceHeight L 𝒟) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (lt : 2 * Real.exp (-α) < 1) (h : Real.exp β * (1 - 2 * Real.exp (-α)) ^ 2 = 8) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ (D : ParabolicStructure M (Fin 4)) (a : Fin 4 → 𝓞 K) (w : M.Filtration) (n s Q : ℕ),
      n = s * Q → (∀ v, D.jumpBound v = n) → (∀ v, a v ^ 4 = 1) → (∀ v, D.markedPoint v = (a v : K)) →
      (∀ v, (D.weightedFlag v).StepsIn (𝒟 Unit)) → w.HasIntegerJumps Q → w.StepsIn (𝒟 Unit) →
      letI y := D.harderNarasimhanAt .infty
      letI x := D.weightedFlag
      d.height y ≤ ∑ v, d.height (x v) + α / 2 * (∑ v, ‖x v‖ ^ 2 - ‖y‖ ^ 2 / 4) +
        β * (2 * s ^ 2 * ‖w‖ ^ 2 - s * ∑ v, ⟪x v, w⟫ + ‖y‖ ^ 2 / 8) +
        5 * ((2 * Q + 1) * (8 * n + 4)) * (4 + Real.log (1 + (2 * Q + 1) * (8 * n + 4) * N)) := by
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ : ℝ≥0, (ϱ : ℝ) = Real.exp (-α) := ⟨⟨_, (Real.exp_pos _).le⟩, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ≥0, (τ : ℝ) = Real.exp β := ⟨⟨_, (Real.exp_pos _).le⟩, rfl⟩
  rw [← hϱ] at lt h
  rw [← hτ] at h
  obtain ⟨t, κ, N, hN, t0, tsize, κsize, κeq, teq⟩ := exists_disc (K := K) lt h
  have cube : 1 ≤ N ^ 3 := one_le_pow₀ hN
  have big : 1 ≤ 2 * N ^ 3 * Real.exp (α + β) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (by positivity))
  refine ⟨_, big, fun D a w n s Q hn bound root marked xin hw win => ?_⟩
  have cauchy {r : ℝ≥0} {f : (𝓞 K)⟦X⟧} {b c : ℝ} (hr : (r : ℝ) = Real.exp c)
      (size : SizeLE r f (2 * N ^ 3 * Real.exp b)) (i : ℕ) {l u : ℝ} (le : b - i * c + l ≤ α + β + u) :
      house ((coeff i f : 𝓞 K) : K) * Real.exp l ≤ 2 * N ^ 3 * Real.exp (α + β) * Real.exp u := by
    have : house ((coeff i f : 𝓞 K) : K) * _ ≤ _ := size.coeff_le i
    rw [hr, ← Real.exp_nat_mul, ← le_div_iff₀ (Real.exp_pos _)] at this
    grw [this, mul_div_assoc, mul_assoc, mul_assoc _ (Real.exp (α + β)), ← Real.exp_sub,
      ← Real.exp_add, ← Real.exp_add, le]
  let ι := Fin (2 * Q + 1) × Fin (8 * n + 4)
  let p (k : ι) : (𝓞 K)[X] := .X ^ (k.2.1 / 4) * cheb K (s * k.1 - k.2.1 / 4)
  let B (k : ι) : K[X] := .X ^ (k.2.1 % 4) * Polynomial.aeval (.X ^ 4 - 1) (p k)
  let row (e : Fin (8 * n + 4)) (k : ι) : 𝓞 K := if e.1 % 4 = k.2.1 % 4 then (p k).coeff (e.1 / 4) else 0
  have total : D.totalJumpBound = 4 * n := by simp [ParabolicStructure.totalJumpBound, bound]
  have hx (v) := bound v ▸ D.hasIntegerJumps v
  refine count d hn hx (total ▸ D.hasIntegerJumps_harderNarasimhanAt _) hw xin win
    (D.mean_harderNarasimhanAt _) big (fun v i ξ => ∑ k, ((B k).taylor (a v : K)).coeff i • ξ k)
    (fun v i c => ?_) row (fun e k => ?_) (fun ξ e jets high => ?_) (fun e k lt => ?_) fun k => ?_
  · let T := C (a v) * (1 + X * t)
    let g (k : ι) := T ^ (k.2.1 % 4) * (X ^ (k.2.1 / 4) *
      κ ^ (k.2.1 / 4 + (s * k.1 - k.2.1 / 4) - s * c)) * (1 + (4 * X ^ 2) ^ (s * k.1 - k.2.1 / 4))
    have level {k : ι} (le : c ≤ k.1) : s * c ≤ k.2.1 / 4 + (s * k.1 - k.2.1 / 4) := by
      have := Nat.mul_le_mul_left s le; omega
    refine ⟨fun k => if c ≤ k.1 then coeff i (g k) else 0, fun k => ?_, fun ξ U low jets => ?_⟩
    · dsimp only
      split_ifs with le
      swap; · simp [house]; positivity
      have first : SizeLE ϱ (T ^ (k.2.1 % 4)) (N ^ 3) :=
        (((PoleDiscs.sizeLE_C_one (root v)).mul tsize).pow _).mono
          (by rw [one_mul]; exact pow_le_pow_right₀ hN (by omega))
      have last (j : ℕ) : SizeLE ϱ (1 + (4 * X ^ 2) ^ j : (𝓞 K)⟦X⟧) 2 := by
        have := (size_nat (K := K) ϱ 1).add ((((size_nat ϱ 4).mul ((sizeLE_X _).pow 2)).mono (b := 1)
          (by push_cast; nlinarith [ϱ.coe_nonneg])).pow j)
        norm_num at this; exact this
      refine cauchy hϱ (b := (k.2.1 / 4 : ℕ) * -α + (k.2.1 / 4 + (s * k.1 - k.2.1 / 4) - s * c : ℕ) * β)
        (((first.mul (((sizeLE_X _).pow _).mul (κsize.pow _))).mul (last _)).mono (le_of_eq ?_)) i ?_
      · rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, hϱ, hτ]; ring
      · grw [radius_le hα hβ, Nat.cast_sub (level le), Nat.cast_mul]; linarith
    let φ : (𝓞 K)⟦X⟧ →+* K⟦X⟧ := PowerSeries.map (algebraMap _ _)
    have φcoeff (j f) : coeff j (φ f) = ((coeff j f : 𝓞 K) : K) := by simp [φ]
    have ne {f} (h : constantCoeff f ≠ 0) : constantCoeff (φ f) ≠ 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, φcoeff]; simpa
    have κ0 : constantCoeff κ = 8 := by simpa [map_ofNat] using congrArg constantCoeff κeq
    obtain ⟨u, unit, hu⟩ := exists_jet (a v : K) (ne (f := C (a v) * t)
      (by simp [t0]; exact fun h => by simpa [h] using root v)) (ne (f := κ ^ (s * c)) (by simp [κ0])) i
    have eq (k : ι) (le : c ≤ k.1) := hu (B k) (φ (g k)) (by
      have T4 : T ^ 4 - 1 = X * κ := by rw [mul_pow, ← map_pow, root, ← teq]; simp
      rw [show C (a v : K) + X * φ (C (a v) * t) = φ T by simp [T, φ]; ring, ← map_mul]
      calc _ = φ (T ^ (k.2.1 % 4) * Polynomial.aeval (T ^ 4 - 1) (p k)) := by
            simp only [B, map_mul]
            congr 1
            · simp
            induction p k using Polynomial.induction_on' with
            | add p q hp hq => simp only [map_add, hp, hq]
            | monomial n a => simp [φ, IsScalarTower.algebraMap_apply (𝓞 K) K K[X]]
        _ = _ := by
            congr 1
            have := pow_mul_pow_sub κ (level le)
            simp only [T4, p, g, map_mul, cheb_eval κeq, map_pow, Polynomial.aeval_X]
            linear_combination -T ^ (k.2.1 % 4) * X ^ (k.2.1 / 4) *
              (1 + (4 * X ^ 2) ^ (s * k.1 - k.2.1 / 4)) * this)
    simp only [← Submodule.Quotient.mk_eq_zero U, ← Submodule.mkQ_apply, map_sum, map_smul] at low jets ⊢
    rw [sum_congr rfl (g := fun k => ∑ j ∈ range (i + 1),
      u j • ((B k).taylor (a v : K)).coeff j • U.mkQ (ξ k)), sum_comm]
    · simp only [← smul_sum]
      rw [sum_range_succ, sum_eq_zero fun j hj => by rw [jets j (mem_range.1 hj), smul_zero],
        zero_add, smul_eq_zero_iff_right unit]
    · intro k _
      split_ifs with le
      · simp only [← φcoeff, eq k le, sum_smul, mul_smul]
      · simp only [low k (not_le.1 le), smul_zero, sum_const_zero]
  · simp only [row]
    split_ifs
    swap; · simp [house]; positivity
    have size := ((sizeLE_X (R := 𝓞 K) (ϱ * τ)).pow (k.2.1 / 4)).mul (cheb_size lt h (s * k.1 - k.2.1 / 4))
    have coe (q : (𝓞 K)[X]) : Polynomial.aeval (X : (𝓞 K)⟦X⟧) q = q := q.eval₂_C_X_eq_coe
    rw [coe, ← Polynomial.coe_X, ← Polynomial.coe_pow, ← Polynomial.coe_mul] at size
    rw [← Polynomial.coeff_coe]
    have hr : ((ϱ * τ : ℝ≥0) : ℝ) = Real.exp (-α + β) := by simp [hϱ, hτ, Real.exp_add]
    refine cauchy hr (b := (k.2.1 / 4 : ℕ) * (-α + β) + (s * k.1 - k.2.1 / 4 : ℕ) * β) (size.mono ?_) _ ?_
    · grw [← cube, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, hr, hτ]; linarith
    · have a : (4 * (e.1 / 4 : ℕ) : ℝ) ≤ e.1 := by norm_cast; omega
      have b : (e.1 : ℝ) ≤ 4 * (e.1 / 4 : ℕ) + 3 := by norm_cast; omega
      grw [radius_le hα hβ, Nat.cast_add]
      linarith [mul_le_mul_of_nonneg_left a hα, mul_le_mul_of_nonneg_left b hβ]
  · have expand (k : ι) : B k = ∑ e, (row e k : K) • adic K e := by
      refine (sum_adic (m := 2 * n + 1) ?_ (Nat.mod_lt _ four_pos)).symm.trans ?_
      · have : s * k.1 ≤ 2 * n := by nlinarith [k.1.2]
        grw [Polynomial.natDegree_mul_le, cheb_degree, Polynomial.natDegree_X_pow]; omega
      · rw [show 4 * (2 * n + 1) = 8 * n + 4 by ring, sum_range]
    have mem := top_mem D marked (Iic e) (adic K ·.1) (fun j => ∑ k, (row j k : K) • ξ k) (e := e)
      (fun j hj => by simpa [(adic_monic _).natDegree_eq] using hj) fun v j => by
        rw [bound]
        obtain lt | ge := lt_or_ge j (2 * n)
        · convert jets v j lt using 1
          rw [sum_subset (subset_univ _) fun i _ hi => by rw [high i (by simpa using hi), smul_zero]]
          simp only [expand, map_sum, map_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul,
            sum_smul, smul_sum, smul_smul, smul_eq_mul]
          rw [sum_comm]; simp only [mul_comm]
        · rify at ge
          rw [(hx v).isBounded.top _ (by linarith)]; simp
    rwa [total, sum_eq_single_of_mem e (by simp), ((Polynomial.isMonicOfDegree_iff _ _).1 (adic_monic _)).2,
      one_smul] at mem
    intro j hj ne
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt, zero_smul]
    rw [(adic_monic _).natDegree_eq]; simp at hj; omega
  · simp [row, p, Polynomial.coeff_X_pow_mul']; omega
  · simpa [row, p, Polynomial.coeff_X_pow_mul'] using cheb_zero_ne _

end Series

open EuclideanCone CatZeroCone EuclideanCone.Ultralimit FastGrowingBounds FiltrationCone

def price {X : Type*} [CatZeroCone X] (α β : ℝ) (x : Fin 4 → X) (y : X) : ℝ :=
  α / 2 * (∑ v, ‖x v‖ ^ 2 - ‖y‖ ^ 2 / 4) + β / 4 * (‖y‖ ^ 2 - ∑ v, ⟪x v, y⟫)

theorem price_fibreHeightExcess_smul {X : Type*} [CatZeroCone X] (α β : ℝ) (x : Fin 4 → X) (y : X) (t : ℝ≥0) :
    price α β (t • x ·) (t • y) = t ^ 2 * price α β x y := by
  simp only [price, Fin.sum_univ_four, inner_smul_smul, EuclideanCone.norm_smul]; ring

theorem error_le (c : ℝ) {N ε : ℝ} (hN : 1 ≤ N) (pos : 0 < ε) : ∀ᶠ s : ℝ in atTop, c * s ^ 3 +
    5 * ((2 * s + 1) * (8 * (s * s) + 4)) * (4 + Real.log (1 + (2 * s + 1) * (8 * (s * s) + 4) * N)) ≤
      ε * s ^ 4 := by
  have small := ((Asymptotics.isLittleO_const_id_atTop (c + 180 * (4 + Real.log (37 * N)))).add
    (Real.isLittleO_log_id_atTop.const_mul_left 540)).bound pos
  filter_upwards [small, eventually_ge_atTop 1] with s small one
  have cube : 1 ≤ s ^ 3 := one_le_pow₀ one
  have a : (2 * s + 1) * (8 * (s * s) + 4) ≤ 36 * s ^ 3 := by nlinarith [mul_le_mul one one zero_le_one (by linarith)]
  have b : 1 + (2 * s + 1) * (8 * (s * s) + 4) * N ≤ 37 * N * s ^ 3 := by grw [a]; nlinarith
  have : 0 ≤ Real.log (37 * N * s ^ 3) := Real.log_nonneg (by nlinarith)
  grw [b, a, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have le := (le_abs_self _).trans small
  rw [id, Real.norm_of_nonneg (by linarith)] at le
  linear_combination s ^ 3 * le

variable {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (lt : 2 * Real.exp (-α) < 1)
  (h : Real.exp β * (1 - 2 * Real.exp (-α)) ^ 2 = 8)
include hα hβ lt h

theorem law_scale (A : AdelicModel K) {ε : ℝ} (pos : 0 < ε) : ∃ C : ℝ,
    ∀ (D : ParabolicStructure A.M (Fin 4)) (a : Fin 4 → 𝓞 K), (∀ v, a v ^ 4 = 1) →
      (∀ v, D.markedPoint v = (a v : K)) → (∀ v, (D.weightedFlag v).StepsIn (A.definableSubspaces Unit)) →
      A.height (D.harderNarasimhanAt .infty) ≤ ∑ v, A.height (D.weightedFlag v) +
        price α β D.weightedFlag (D.harderNarasimhanAt .infty) + ε * D.totalJumpBound ^ 2 + C := by
  obtain ⟨N, hN, law⟩ := law_aux A.degree hα hβ lt h
  obtain ⟨s₀, large⟩ := eventually_atTop.1
    (error_le (8 * β) hN (ε := ε / 8) (by positivity)).natCast_atTop
  refine ⟨ε * (s₀ + 1) ^ 4, fun D a root marked xin => ?_⟩
  set s := D.totalJumpBound.sqrt + (s₀ + 1) with hs
  have s0 : (s : ℝ≥0) ≠ 0 := by positivity
  have total : D.totalJumpBound ≤ s * s := (Nat.lt_succ_sqrt _).le.trans (by gcongr <;> omega)
  have le (v) : D.jumpBound v ≤ s * s := (single_le_sum_of_canonicallyOrdered (mem_univ v)).trans total
  set y := D.harderNarasimhanAt .infty with hy
  let u := (4 * s : ℝ≥0)⁻¹ • y
  have bounded : u.IsBounded (s : ℕ) := by
    convert ((D.hasIntegerJumps_harderNarasimhanAt .infty).mono (S := 4 * (s * s))
      (by omega)).isBounded.smul (4 * s : ℝ≥0)⁻¹ using 1
    push_cast; field_simp
  have uin : u.StepsIn (A.definableSubspaces Unit) :=
    (D.stepsIn_harderNarasimhanAt_of_notMem A.degree.isClosedUnderMatrices A.degree.top_mem xin
      (by simp [marked])).smul A.degree.top_mem (A.degree.isClosedUnderMatrices.bot _) _
  let w := bounded.roundDown
  have jumps : w.HasIntegerJumps s := bounded.hasIntegerJumps_roundAt _
  have near : dist u w ≤ 1 := by simpa using bounded.dist_roundAt_le (b := (↑)) (by simp)
  have main := law (D.withBounds le) a w _ s s rfl (fun _ => rfl) root marked xin jumps fun _ => uin _
  simp only [D.harderNarasimhanAt_withBounds, ← hy, Nat.cast_mul] at main
  have norm {z : A.M.Filtration} {R : ℕ} (b : z.IsBounded R) : ‖z‖ ≤ R := by
    simpa using b.norm_le R.cast_nonneg
  have move {z : A.M.Filtration} {R : ℕ} (b : z.IsBounded R) {p q} (near : dist p q ≤ 1) :
      ⟪z, p⟫ - ⟪z, q⟫ ≤ R := by grw [inner_sub_inner_le, norm b, near, mul_one]
  have first : ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 + 2 * s := by
    rw [dist_comm] at near
    linarith [move bounded near, move jumps.isBounded near, inner_self u, inner_self w, inner_comm u w]
  have second := sum_le_sum (s := univ) fun v _ => move ((D.hasIntegerJumps v).mono (le v)).isBounded near
  have close : 2 * s ^ 2 * ‖w‖ ^ 2 - s * ∑ v, ⟪D.weightedFlag v, w⟫ + ‖y‖ ^ 2 / 8 ≤
      (‖y‖ ^ 2 - ∑ v, ⟪D.weightedFlag v, y⟫) / 4 + 8 * s ^ 3 := by
    rw [show y = (4 * s : ℝ≥0) • u from (smul_inv_smul₀ (by positivity) _).symm]
    simp only [Fin.sum_univ_four, EuclideanCone.inner_smul_right (4 * s : ℝ≥0),
      EuclideanCone.norm_smul (4 * s : ℝ≥0)] at second ⊢
    push_cast at second ⊢
    linear_combination 2 * s ^ 2 * first + (s : ℝ) * second
  have size : s ^ 4 ≤ 8 * (D.totalJumpBound ^ 2 + (s₀ + 1) ^ 4) := by
    grw [hs, add_pow_le zero_le zero_le 4, show D.totalJumpBound.sqrt ^ 4 = (D.totalJumpBound.sqrt ^ 2) ^ 2 by ring,
      Nat.sqrt_le']; rfl
  rify at size
  unfold price
  linear_combination main + β * close + large s (by omega) + ε / 8 * size

theorem height_fibre {X : FiltrationCone K} {I : 𝓞 K} (sq : (I : K) ^ 2 = -1) {x : Fin 4 → X}
    {c : Fin 4 → ℝ} (hx : ∀ v, HeightLE (x v) (c v)) :
    HeightLE (harderNarasimhanFibre (fourthRoots sq) x (0 : K))
      (∑ v, c v + price α β x (harderNarasimhanFibre (fourthRoots sq) x (0 : K))) := by
  classical
  intro Λ
  let Φ (q : Fin 4 → X × ℝ) := harderNarasimhanFibre (fourthRoots sq) (q · |>.1) (0 : K)
  suffices ∀ q ∈ Set.univ.pi fun _ => limitHeightBounds X,
      lipschitzHeight Λ 0 (Φ q) ≤ ∑ v, (q v).2 + price α β (q · |>.1) (Φ q) by
    have limit := le_on_closure this (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by simp only [price, inner_def, norm_def]; fun_prop))
    simpa using limit (x := fun v => (x v, c v)) (mem_closure_pi.2 fun v _ => (hx v).mem_closure)
  intro q hq
  obtain ⟨R, bounded, Rpos⟩ := ((eventually_all.2 fun v =>
    eventually_isBoundedDefinableLimit (hq v trivial)).and (eventually_gt_atTop 0)).exists
  refine le_of_forall_pos_le_add fun ε pos => ?_
  suffices (Φ q, ∑ v, (q v).2 + (price α β (q · |>.1) (Φ q) + ε)) ∈ limitHeightBounds X from
    (lipschitzHeight_le this).trans_eq (by simp [add_assoc])
  have sq' : I ^ 2 = -1 := mod_cast sq
  refine ⟨_, isBoundedDefinableLimit_harderNarasimhanFibre (b := fourthRoots sq') (t := 0)
    (fun v => by fin_cases v <;> rfl) (zero_notMem_range_fourthRoots sq) isCoprime_one_right
    one_ne_zero (by simp) bounded fun D model point ranges => ?_⟩
  obtain ⟨C, le⟩ := law_scale hα hβ lt h X.toAdelicModel (ε := ε / (4 * R) ^ 2) (by positivity)
  refine ⟨fun k => price α β ((dyadicScale k)⁻¹ • (D k).weightedFlag ·)
    ((dyadicScale k)⁻¹ • (D k).harderNarasimhanAt (0 : K)) +
    (ε / (4 * R) ^ 2 * ((D k).totalJumpBound / dyadicScale k : ℝ) ^ 2 + C / dyadicScale k / dyadicScale k), ?_, fun k => ?_⟩
  · have fibres := model.represents_harderNarasimhanAt (0 : K)
    refine .add (.add (.const_mul _ (.sub (tendsto_finsetSum _ fun v _ =>
      (model.represents v).tendsto_norm.pow 2) ((fibres.tendsto_norm.pow 2).div_const 4)))
      (.const_mul _ (.sub (fibres.tendsto_norm.pow 2) (tendsto_finsetSum _ fun v _ =>
        (model.represents v).tendsto_inner fibres)))) ?_
    convert ((ranges.pow 2).const_mul (ε / (4 * R) ^ 2)).add (((tendsto_const_nhds (x := C)).div_atTop
      tendsto_dyadicScale_hyperfilter).div_atTop tendsto_dyadicScale_hyperfilter) using 2
    simp [Rpos.ne']
  · have neg : (-(I : K)) ^ 2 = -1 := by simpa
    have I0 : (I : K) ≠ 0 := fun h => by simp [h] at sq
    have inv : (I : K)⁻¹ = -I := by field_simp; linear_combination sq
    have cover : (RationalMap.mobius (frame (.infty : OnePoint K))).HasFibres (fourthRoots neg)
        (D k).markedPoint id 1 := RationalMap.hasFibres_mobius _ fun v => by
      rw [model.markedPoint_eq]
      fin_cases v <;> simp [fourthRoots, OnePoint.smul_some_eq_ite, frame, I0, inv]
    have same (z : X.M.Filtration) : (ValuedModule.Hom.id X.M.toValuedModule).mapFiltration (M := X.M) (N := X.M) z = z := rfl
    have main := le ((D k).comap (N := X.M) (ValuedModule.Hom.id _) id 1 (fourthRoots neg)) (fourthRoot (-I))
      (fourthRoot_pow_four (by simpa)) (fun v => by fin_cases v <;> rfl)
      (by simpa [ParabolicStructure.comap, same] using (point k).stepsIn)
    rw [(D k).harderNarasimhanAt_comap _ cover] at main
    have zero : RationalMap.mobius (frame (.infty : OnePoint K)) .infty = (0 : K) := by
      simp [RationalMap.mobius, OnePoint.smul_infty_eq_ite, frame]
    rw [zero] at main
    simp [ParabolicStructure.comap, same, RationalMap.mobius, ParabolicStructure.totalJumpBound] at main
    refine main.trans_eq ?_
    have : (dyadicScale k : ℝ) ≠ 0 := by simp [NeZero.ne]
    simp only [price_fibreHeightExcess_smul, ParabolicStructure.totalJumpBound]
    push_cast; field_simp; ring

end FontaineMazurTheory.Heights
