import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FreeMean.AlternatingFunctions

noncomputable section
namespace AutomorphicGLn.Family.Free
open Finset Function Equiv

variable {n : ℕ} {Φ : (Fin n → ℤ) → ℂ} {ν : Fin n → ℤ} {l : ℤ}

def total (Φ : (Fin n → ℤ) → ℂ) : ℂ := ∑' ν, {ν | StrictAnti ν}.indicator Φ ν

theorem summable_of_low (h : ∀ ν, Φ ν ≠ 0 → (∀ i, 0 ≤ ν i) ∧ height ν ≤ l) : Summable Φ := by
  refine summable_of_ne_finset_zero (s := Fintype.piFinset fun _ => Icc 0 (l + ∑ i ∈ range n, (i : ℤ))) fun ν => ?_
  refine not_imp_comm.1 fun z => Fintype.mem_piFinset.2 fun i => ?_
  obtain ⟨h1, h2⟩ := h ν z
  have := single_le_sum (fun i _ => h1 i) (mem_univ i)
  exact mem_Icc.2 ⟨h1 i, by unfold height at h2; omega⟩

theorem tsum_eq_total (sum : Summable Φ) (symm : ∀ (σ : Perm (Fin n)) ν, Φ (ν ∘ σ) = Φ ν)
    (inj : ∀ ν, Φ ν ≠ 0 → Injective ν) : ∑' ν, Φ ν = n.factorial * total Φ := by
  have h (σ : Perm (Fin n)) : HasSum (fun ν : Fin n → ℤ => {ν | StrictAnti ν}.indicator Φ (ν ∘ σ)) (total Φ) :=
    (σ.symm.arrowCongr (.refl ℤ)).hasSum_iff.2 (sum.indicator _).hasSum
  have := (hasSum_sum (s := univ) fun σ _ => h σ).tsum_eq
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at this
  refine (tsum_congr fun ν => ?_).trans this
  by_cases z : Φ ν = 0
  · exact z.trans (sum_eq_zero fun σ _ => by simp [symm, z]).symm
  obtain ⟨σ, h1, h2⟩ := existsUnique_sort (inj ν z)
  rw [Fintype.sum_eq_single σ fun τ ne => Set.indicator_of_notMem (mt (h2 τ) ne) _, Set.indicator_of_mem h1, symm]

theorem total_split {Ψ : (Fin n → ℤ) → (Fin n → ℤ) → ℂ} (low : ∀ ν, Low l (Ψ ν)) (alt : ∀ μ, Alt (Ψ · μ))
    (pos : ∀ ν μ, Ψ ν μ ≠ 0 → ∀ i, 0 ≤ ν i) (j : ℕ) :
    total (fun ν => mulPowerSum j (Ψ · ν) ν) = total fun ν => mulPowerSumAdjoint j (Ψ ν) ν := by
  have s (a) : Summable fun ν => Ψ (ν - Pi.single a (j : ℤ)) ν := summable_of_low fun ν z => ⟨(low _).nonneg z, (low _).le z⟩
  have h1 : HasSum (fun ν => mulPowerSum j (Ψ · ν) ν) _ := hasSum_sum (s := univ) fun a _ => (s a).hasSum
  have h2 : HasSum (fun ν => mulPowerSumAdjoint j (Ψ ν) ν) (∑ a, ∑' ν, Ψ (ν - Pi.single a (j : ℤ)) ν) := hasSum_sum fun a _ => by
    refine ((Equiv.addRight (Pi.single a (j : ℤ))).hasSum_iff.2 (s a).hasSum).congr_fun fun ν => ?_
    simp only [comp_apply, coe_addRight, add_sub_cancel_right, ite_eq_left_iff]
    exact fun h => (not_imp_comm.1 (pos _ _ · a) h).symm
  have e := h1.tsum_eq.trans h2.tsum_eq.symm
  rw [tsum_eq_total h1.summable, tsum_eq_total h2.summable] at e
  · exact mul_left_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero) e
  · intro σ ν
    rw [(low _).alt.mulPowerSumAdjoint_alternating j]
    simp only [mulPowerSumAdjoint, mul_sum, mul_ite, mul_zero, fun μ => show Ψ (ν ∘ σ) μ = _ from alt μ σ ν, ← mul_assoc, sign_mul_sign, one_mul]
  · exact fun ν => ((low ν).alt.mulPowerSumAdjoint_alternating j).injective
  · intro σ ν
    rw [(alt _).mulPowerSum_alternating j]
    simp only [mulPowerSum, mul_sum, fun μ => (low μ).alt σ ν, ← mul_assoc, sign_mul_sign, one_mul]
  · exact fun ν => ((alt ν).mulPowerSum_alternating j).injective

def sgn (ν : Fin n → ℤ) : ℂ := (Matrix.vandermonde (-ν)).det.sign

theorem alt_sgn : Alt (sgn (n := n)) := fun σ ν => by
  have : Matrix.vandermonde (-(ν ∘ σ)) = (Matrix.vandermonde (-ν)).submatrix σ id := rfl
  rw [sgn, this, Matrix.det_permute, sgn]
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]

theorem sgn_eq (ν : Fin n → ℤ) : sgn ν = ∏ i, ∏ j ∈ Ioi i, ((ν i - ν j).sign : ℂ) := by
  let f : ℤ →* ℂ := ⟨⟨fun a => a.sign, by simp⟩, fun a b => by simp⟩
  change f _ = ∏ i, ∏ j ∈ Ioi i, f _
  simp only [Matrix.det_vandermonde, map_prod, Pi.neg_apply, neg_sub_neg]

theorem sgn_of_strictAnti (h : StrictAnti ν) : sgn ν = 1 := by
  rw [sgn_eq]
  refine prod_eq_one fun i _ => prod_eq_one fun j hj => ?_
  simp [Int.sign_eq_one_of_pos (sub_pos.2 (h (mem_Ioi.1 hj)))]

theorem sgn_update (inj : Injective ν) (a : Fin n) (b : ℤ) :
    sgn (update ν a b) = sgn ν * ∏ m, if m = a then 1 else (((b - ν m).sign * (ν a - ν m).sign : ℤ) : ℂ) := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ b, sgn (update ν a b) = c * ∏ m, if m = a then 1 else ((b - ν m).sign : ℂ) := by
    obtain _ | n := n
    · exact a.elim0
    obtain ⟨σ, rfl⟩ : ∃ σ : Perm (Fin (n + 1)), σ 0 = a := ⟨Equiv.swap 0 a, by simp⟩
    refine ⟨(Perm.sign σ : ℤ) * sgn fun i : Fin n => ν (σ i.succ), fun b => ?_⟩
    rw [← one_mul (sgn _), ← sign_mul_sign σ, mul_assoc, ← alt_sgn, sign_mul_sign, ← Equiv.prod_comp σ, mul_assoc]
    congr 1
    simp [sgn_eq, Fin.prod_univ_succ, mul_comm]
  have h := hc (ν a)
  rw [update_eq_self] at h
  rw [hc, h, mul_assoc, ← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun m _ => ?_)
  split_ifs with e
  · simp
  rcases (sub_ne_zero.2 (inj.ne (Ne.symm e))).lt_or_gt with h | h
  · simp [Int.sign_eq_neg_one_of_neg h]
  · simp [Int.sign_eq_one_of_pos h]

theorem sgn_move (inj : Injective ν) (a : Fin n) {j : ℤ} (hj : j ≠ 0) : sgn (ν + Pi.single a j) = sgn ν *
    if ν a + j ∈ univ.image ν then 0 else ∏ m, if min (ν a) (ν a + j) < ν m ∧ ν m < max (ν a) (ν a + j) then -1 else 1 := by
  rw [show ν + Pi.single a j = update ν a (ν a + j) by ext b; by_cases c : b = a <;> simp [c], sgn_update inj]
  congr 1
  split_ifs with h
  · obtain ⟨m, -, hm⟩ := mem_image.1 h
    have : m ≠ a := by rintro rfl; omega
    exact prod_eq_zero (mem_univ m) (by simp [this, hm])
  refine prod_congr rfl fun m _ => ?_
  by_cases e : m = a
  · subst e; rw [ite_eq_left rfl, ite_eq_right (by omega)]
  have h1 := inj.ne e
  have h2 : ν m ≠ ν a + j := fun e => h (mem_image.2 ⟨m, mem_univ _, e⟩)
  have sg (x : ℤ) (h : x ≠ 0) : x.sign = if 0 < x then 1 else -1 := by
    split_ifs with c
    exacts [Int.sign_eq_one_of_pos c, Int.sign_eq_neg_one_of_neg (by omega)]
  rw [ite_eq_right e, sg _ (by omega), sg _ (by omega)]
  split_ifs <;> first | omega | simp

theorem sum_sgn (inj : Injective ν) (pos : ∀ i, 0 ≤ ν i) {j : ℕ} (hj : 0 < j) (h : height ν + j ≤ n) :
    ∑ a, sgn (ν + Pi.single a (j : ℤ)) = (if Odd j then 1 else 0) * sgn ν +
      ∑ a, if j ≤ ν a then sgn (ν - Pi.single a (j : ℤ)) else 0 := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ a, ν a < M := ⟨(∑ a, ν a).toNat + 1, fun a => by
    have := single_le_sum (fun i _ => pos i) (mem_univ a); omega⟩
  let mid (x : ℤ) : ℂ := ∏ m, if x < ν m ∧ ν m < x + j then -1 else 1
  let P (x : ℤ) : ℂ := ∏ m, if x ≤ ν m ∧ ν m < x + j then -1 else 1
  let occ (x : ℤ) : ℂ := if x ∈ univ.image ν then 1 else 0
  have one (x) : ∏ m, (if ν m = x then -1 else 1) = 1 - 2 * occ x := by
    rw [← prod_image (f := fun y => if y = x then (-1 : ℂ) else 1) inj.injOn, prod_ite_eq']
    simp only [occ]; split_ifs <;> norm_num
  have P0 (x) : P x = (1 - 2 * occ x) * mid x := by
    rw [← one, ← prod_mul_distrib]
    exact prod_congr rfl fun m _ => by split_ifs <;> first | omega | simp
  have P1 (x) : P (x + 1) = (1 - 2 * occ (x + j)) * mid x := by
    rw [← one, ← prod_mul_distrib]
    exact prod_congr rfl fun m _ => by split_ifs <;> first | omega | simp
  have conv (i : ℕ) (f : ℤ → ℂ) : ∑ a, (if i ≤ ν a then f (ν a - i) else 0) = ∑ x ∈ range M, occ (x + i) * f x := by
    simp only [occ, ite_mul, one_mul, zero_mul, ← sum_filter]
    refine sum_bij (fun a _ => (ν a - i).toNat) (fun a ha => ?_) (fun a ha b hb e => ?_) (fun x hx => ?_) fun a ha => ?_
    · have := hM a; have := (mem_filter.1 ha).2
      exact mem_filter.2 ⟨mem_range.2 (by omega), mem_image.2 ⟨a, mem_univ _, by omega⟩⟩
    · have := (mem_filter.1 ha).2; have := (mem_filter.1 hb).2; exact inj (by omega)
    · obtain ⟨a, -, e⟩ := mem_image.1 (mem_filter.1 hx).2
      exact ⟨a, mem_filter.2 ⟨mem_univ _, by omega⟩, by omega⟩
    · have := (mem_filter.1 ha).2; congr 1; omega
  have up : ∑ a, sgn (ν + Pi.single a (j : ℤ)) = ∑ x ∈ range M, occ (x + (0 : ℕ)) * (sgn ν * ((1 - occ (x + j)) * mid x)) := by
    rw [← conv 0 fun x => sgn ν * ((1 - occ (x + j)) * mid x)]
    refine sum_congr rfl fun a _ => ?_
    rw [sgn_move inj a (by omega), min_eq_left (by omega), max_eq_right (by omega), Nat.cast_zero, ite_eq_left (pos a), sub_zero]
    simp only [occ, mid]; split_ifs <;> simp
  have down : ∑ a, (if j ≤ ν a then sgn (ν - Pi.single a (j : ℤ)) else 0) =
      ∑ x ∈ range M, occ (x + j) * (sgn ν * ((1 - occ x) * mid x)) := by
    rw [← conv j fun x => sgn ν * ((1 - occ x) * mid x)]
    refine sum_congr rfl fun a _ => if_congr .rfl ?_ rfl
    rw [sub_eq_add_neg ν, ← Pi.single_neg, sgn_move inj a (by omega), min_eq_right (by omega), max_eq_left (by omega),
      ← sub_eq_add_neg]
    simp only [occ, mid]; split_ifs <;> simp
  have PM : P M = 1 := prod_eq_one fun m _ => ite_eq_right (by have := hM m; omega)
  have Pz : P (0 : ℕ) = (-1) ^ j := by
    simp only [P, ← prod_filter, prod_const]
    rw [card_bij (t := Ico 0 (j : ℤ)) (fun a _ => ν a) (by simp) (fun _ _ _ _ e => inj e)]
    · simp
    intro m hm
    have hm := mem_Ico.1 hm
    obtain ⟨a, rfl⟩ := filled inj pos hm.1 (by omega)
    exact ⟨a, by simpa using hm, rfl⟩
  have odd : (if Odd j then 1 else 0) = (∑ x ∈ range M, (P (x + 1 : ℕ) - P x)) / 2 := by
    rw [sum_range_sub fun x : ℕ => P x, PM, Pz]
    split_ifs with o
    · rw [o.neg_one_pow]; norm_num
    · simp [(Nat.not_odd_iff_even.1 o).neg_one_pow]
  rw [up, down, odd, sum_div, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Nat.cast_succ, P1, P0, Nat.cast_zero, add_zero]; ring

theorem Low.total_inert (h : Low l Φ) {j : ℕ} (hj : 0 < j) (hl : l + j ≤ n) :
    total (mulPowerSum j Φ) = (if Odd j then 1 else 0) * total Φ + total (mulPowerSumAdjoint j Φ) := by
  have s (c : (Fin n → ℤ) → ℂ) : Summable fun ν => c ν * Φ ν :=
    summable_of_low fun ν z => ⟨h.nonneg (right_ne_zero_of_mul z), h.le (right_ne_zero_of_mul z)⟩
  have t {Ψ : (Fin n → ℤ) → ℂ} {x} (alt : Alt Ψ) (hs : HasSum (fun ν => sgn ν * Ψ ν) x) : n.factorial * total Ψ = x := by
    rw [← hs.tsum_eq, tsum_eq_total hs.summable]
    · congr 1
      exact tsum_congr fun ν => congrFun (Set.indicator_congr fun ν hν => by simp [sgn_of_strictAnti hν]) ν
    · intro σ ν; rw [alt, alt_sgn, mul_mul_mul_comm, sign_mul_sign, one_mul]
    · exact fun ν z => alt.injective (right_ne_zero_of_mul z)
  have h1 : HasSum (fun ν => sgn ν * mulPowerSum j Φ ν) (∑ a, ∑' ν, sgn (ν + Pi.single a (j : ℤ)) * Φ ν) := by
    simp only [mulPowerSum, mul_sum]
    exact hasSum_sum fun a _ => ((Equiv.subRight (Pi.single a (j : ℤ))).hasSum_iff.2 (s _).hasSum).congr_fun fun ν => by simp
  have h2 : HasSum (fun ν => sgn ν * mulPowerSumAdjoint j Φ ν)
      (∑ a, ∑' ν : Fin n → ℤ, (if j ≤ ν a then sgn (ν - Pi.single a (j : ℤ)) else 0) * Φ ν) := by
    simp only [mulPowerSumAdjoint, mul_sum]
    exact hasSum_sum fun a _ => ((Equiv.addRight (Pi.single a (j : ℤ))).hasSum_iff.2 (s _).hasSum).congr_fun fun ν => by simp
  apply mul_left_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero : (n.factorial : ℂ) ≠ 0)
  rw [mul_add, mul_left_comm, t (h.alt.mulPowerSum_alternating j) h1, t (h.alt.mulPowerSumAdjoint_alternating j) h2, t h.alt (s sgn).hasSum,
    ← Summable.tsum_finsetSum fun _ _ => s _, ← Summable.tsum_finsetSum fun _ _ => s _, ← tsum_mul_left]
  simp only [← sum_mul, ← mul_assoc]
  rw [← (s _).tsum_add (s _)]
  refine tsum_congr fun ν => ?_
  by_cases z : Φ ν = 0
  · simp [z]
  rw [sum_sgn (h.alt.injective z) (h.nonneg z) hj (by have := h.le z; omega), add_mul]

end AutomorphicGLn.Family.Free
