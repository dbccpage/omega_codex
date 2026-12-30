import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.BinomialLogarithm

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

namespace ExpAux

open Filter Topology DeRhamLocal.LogAux

theorem norm_inv_factorial_succ (i : ℕ) : ‖(((i + 1).factorial : ℚ_[p]))⁻¹‖ ≤ (p : ℝ) ^ i := by
  have h1 : ((i + 1).factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast (i + 1).factorial_ne_zero
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation h1, Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact pow_le_pow_right₀ hp (Nat.lt_succ_iff.1 (padicValNat_factorial_lt_of_ne_zero p i.succ_ne_zero))

variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]

variable (p) in
def ex (l : A) : A := ∑' n : ℕ, (n.factorial : ℚ_[p])⁻¹ • l ^ n

omit [NormedAlgebra ℚ_[p] A] in
theorem small {l : A} (h : ‖l‖ ≤ 𝐪 ^ 2) : p * ‖l‖ < 1 := by
  have hp := p_pos (p := p)
  refine lt_of_le_of_lt ?_ (q_lt_one (p := p))
  refine (mul_le_mul_of_nonneg_left h hp.le).trans_eq ?_
  field_simp

variable [NormOneClass A]

theorem norm_term_le (l : A) (n : ℕ) : ‖(n.factorial : ℚ_[p])⁻¹ • l ^ n‖ ≤ (p * ‖l‖) ^ n := by
  rw [norm_smul, mul_pow]
  exact mul_le_mul (AnalyticAux.norm_inv_factorial n) (norm_pow_le _ _) (norm_nonneg _) (by positivity)

theorem norm_term_le' (l : A) (n : ℕ) : ‖((n + 1).factorial : ℚ_[p])⁻¹ • l ^ n‖ ≤ (p * ‖l‖) ^ n := by
  rw [norm_smul, mul_pow]
  exact mul_le_mul (norm_inv_factorial_succ n) (norm_pow_le _ _) (norm_nonneg _) (by positivity)

theorem summable_norm {l : A} (h : ‖l‖ ≤ 𝐪 ^ 2) : Summable fun n : ℕ => ‖(n.factorial : ℚ_[p])⁻¹ • l ^ n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le l)
    (summable_geometric_of_lt_one (by positivity) (small h))

variable [CompleteSpace A]

theorem summable_succ {l : A} (h : ‖l‖ ≤ 𝐪 ^ 2) : Summable fun n : ℕ => ((n + 1).factorial : ℚ_[p])⁻¹ • l ^ n :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) (small h)) (norm_term_le' l)

theorem ex_add {x y : A} (hx : ‖x‖ ≤ 𝐪 ^ 2) (hy : ‖y‖ ≤ 𝐪 ^ 2) : ex p (x + y) = ex p x * ex p y := by
  rw [ex, ex, ex, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm hx) (summable_norm hy)]
  refine tsum_congr fun n => ?_
  rw [(Commute.all x y).add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  have e : kl.1 + kl.2 = n := by simpa using hkl
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul, smul_mul_smul_comm, ← e, Nat.cast_add_choose, e]
  field_simp [n.factorial_ne_zero]

theorem ex_sub_one {l : A} (h : ‖l‖ ≤ 𝐪 ^ 2) :
    ex p l - 1 = l * ∑' n : ℕ, ((n + 1).factorial : ℚ_[p])⁻¹ • l ^ n := by
  rw [ex, (summable_norm h).of_norm.tsum_eq_zero_add, ← (summable_succ h).tsum_mul_left]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_left, mul_smul_comm,
    pow_succ']

variable [IsUltrametricDist A]

theorem norm_ex_sub_one {l : A} (h : ‖l‖ ≤ 𝐪 ^ 2) : ‖ex p l - 1‖ ≤ ‖l‖ := by
  rw [ex_sub_one h, mul_comm]
  refine mul_le (IsUltrametricDist.norm_tsum_le_of_forall_le fun i => (norm_term_le' l i).trans ?_)
  exact pow_le_one₀ (by positivity) (small h).le

theorem norm_ex_sub_two {l : A} (h : ‖l‖ ≤ 𝐪 ^ 2) : ‖ex p l - 1 - l‖ ≤ (p * ‖l‖) ^ 2 := by
  have s := (summable_norm h).of_norm
  rw [ex, s.tsum_eq_zero_add, ((summable_nat_add_iff 1).2 s).tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_left, zero_add,
    Nat.factorial_one, pow_one]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => (norm_term_le l _).trans ?_
  exact pow_le_pow_of_le_one (by positivity) (small h).le (by omega)

theorem ex_nat_mul {l : A} (h : ‖l‖ ≤ 𝐪 ^ 2) (n : ℕ) : ex p (n * l) = ex p l ^ n := by
  induction n with
  | zero =>
    have := norm_ex_sub_one (p := p) (l := (0 : A)) (by simp)
    simpa [sub_eq_zero] using this
  | succ n ih =>
    rw [pow_succ, ← ih, ← ex_add ((mul_le (IsUltrametricDist.norm_natCast_le_one A n)).trans h) h]
    congr 1
    push_cast
    ring

omit [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] in
theorem pow_mul_eq (k : ℕ) (l : A) : ((p ^ k : ℕ) : A) * l = (p : ℚ_[p]) ^ k • l := by
  rw [Algebra.smul_def, map_pow, map_natCast, Nat.cast_pow]

theorem padicLog_padicExp {l : A} (h : ‖l‖ ≤ 𝐪 ^ 2) : padicBanachLog p (ex p l) = l := by
  refine Tendsto.limUnder_eq (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  have t : Tendsto (fun k : ℕ => 𝐪 ^ k * (p * ‖l‖) ^ 2) atTop (𝓝 (0 * (p * ‖l‖) ^ 2)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt_one).mul_const _
  rw [zero_mul] at t
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) t
  have e : logSeq p (ex p l) k - l =
      ((p : ℚ_[p]) ^ k)⁻¹ • (ex p (((p ^ k : ℕ) : A) * l) - 1 - ((p ^ k : ℕ) : A) * l) := by
    rw [logSeq, ex_nat_mul h, pow_mul_eq, smul_sub _ (_ - 1), inv_smul_smul₀ (pow_ne_zero k p_ne)]
  have hp := p_pos (p := p)
  rw [e, norm_smul, norm_inv_pow]
  refine (mul_le_mul_of_nonneg_left
    (norm_ex_sub_two ((mul_le (IsUltrametricDist.norm_natCast_le_one A _)).trans h)) (by positivity)).trans_eq ?_
  rw [pow_mul_eq, norm_smul, norm_pow, Padic.norm_p, inv_pow]
  field_simp

theorem padicExp_padicLog_of_norm_sub_one_le {x : A} (h : ‖x - 1‖ ≤ 𝐪 ^ 2) : ex p (padicBanachLog p x) = x := by
  have hl : ‖padicBanachLog p x‖ ≤ 𝐪 ^ 2 := (norm_padicBanachLog h).trans_le h
  have := norm_padicBanachLog_sub ((norm_ex_sub_one hl).trans hl) h
  rw [padicLog_padicExp hl, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)

theorem hasSum_padicLog_pow_div_factorial {x : A} (h : ‖x - 1‖ ≤ 𝐪 ^ 2) :
    HasSum (fun n : ℕ => (n.factorial : ℚ_[p])⁻¹ • padicBanachLog p x ^ n) x := by
  have := (summable_norm ((norm_padicBanachLog h).trans_le h)).of_norm.hasSum
  rwa [← ex, padicExp_padicLog_of_norm_sub_one_le h] at this

theorem linear_of_bounded {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] (f : ℤ_[p] →+ V) {C : ℝ}
    (bd : ∀ c, ‖f c‖ ≤ C) (c : ℤ_[p]) : f c = (c : ℚ_[p]) • f 1 := by
  have nat : ∀ (n : ℕ) (d : ℤ_[p]), f (n * d) = (n : ℚ_[p]) • f d := fun n d => by
    rw [← nsmul_eq_mul, map_nsmul, Nat.cast_smul_eq_nsmul]
  have t : Tendsto (fun k : ℕ => 𝐪 ^ k * (C + C)) atTop (𝓝 (0 * (C + C))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt_one).mul_const _
  rw [zero_mul] at t
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' t fun k => ?_))
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k c)
  generalize c.appr k = n at hd
  obtain rfl : c = n * 1 + (p ^ k : ℕ) * d := by rw [Nat.cast_pow, ← hd]; ring
  have e : f (n * 1 + (p ^ k : ℕ) * d) - ((n * 1 + (p ^ k : ℕ) * d : ℤ_[p]) : ℚ_[p]) • f 1 =
      (p : ℚ_[p]) ^ k • (f d - (d : ℚ_[p]) • f 1) := by
    rw [map_add, nat, nat]
    push_cast
    module
  rw [e, norm_smul, norm_pow, Padic.norm_p]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (bd d) ?_)) (pow_pos q_pos k).le
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) d.2).trans (bd 1)

theorem exists_exp (a : ℤ_[p] → A) (mul : ∀ c c', a (c + c') = a c * a c') {β : ℝ} (lt : β < 1)
    (near : ∀ c, ‖a c - 1‖ ≤ β) : ∃ (N : A) (δ : ℝ), 0 < δ ∧
      ∀ c : ℤ_[p], ‖c‖ ≤ δ → HasSum (fun n : ℕ => (c : ℚ_[p]) ^ n • (n.factorial : ℚ_[p])⁻¹ • N ^ n) (a c) := by
  obtain ⟨C, hC⟩ := exists_norm_padicLog_le (p := p) (A := A) lt
  obtain ⟨m, hm⟩ := exists_small (p := p) (A := A) lt
  have lin : ∀ c, padicBanachLog p (a c) = (c : ℚ_[p]) • padicBanachLog p (a 1) :=
    linear_of_bounded (AddMonoidHom.mk' (fun c => padicBanachLog p (a c)) fun c c' => by
      rw [mul, padicBanachLog_mul ((near c).trans_lt lt) ((near c').trans_lt lt)]) fun c => hC _ (near c)
  have pow : ∀ (n : ℕ) d, a ((n + 1 : ℕ) * d) = a d ^ (n + 1) := fun n d => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_one_mul, mul, ih, ← pow_succ]
  refine ⟨padicBanachLog p (a 1), (p : ℝ) ^ (-m : ℤ), zpow_pos p_pos _, fun c hc => ?_⟩
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow c m).1 hc)
  have h : ‖a c - 1‖ ≤ 𝐪 ^ 2 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
    rw [hd, ← Nat.cast_pow, hn, pow, ← hn]
    exact hm _ (near d)
  convert hasSum_padicLog_pow_div_factorial h using 2 with n
  rw [lin c, smul_pow, smul_comm]

theorem ultra_end {W : Type} [NormedAddCommGroup W] [NormedSpace ℚ_[p] W] [IsUltrametricDist W] :
    IsUltrametricDist (W →L[ℚ_[p]] W) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun f g => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (IsUltrametricDist.norm_add_le_max (f v) (g v)).trans (max_le ?_ ?_)
  · exact (f.le_opNorm v).trans (by gcongr; exact le_max_left _ _)
  · exact (g.le_opNorm v).trans (by gcongr; exact le_max_right _ _)

theorem series_of_algebra {W : Type} [NormedAddCommGroup W] [NormedSpace ℚ_[p] W] (ev : A →ₗ[ℚ_[p]] W) {r : ℝ}
    (hr : 0 ≤ r) (bd : ∀ x, ‖ev x‖ ≤ r * ‖x‖) (a : ℤ_[p] → A) (mul : ∀ c c', a (c + c') = a c * a c') {β : ℝ}
    (lt : β < 1) (near : ∀ c, ‖a c - 1‖ ≤ β) : ∃ (L : ℕ → W) (C δ : ℝ), 0 < C ∧ 0 < δ ∧ (∀ n, ‖L n‖ ≤ r * C ^ n) ∧
      ∀ c : ℤ_[p], ‖c‖ ≤ δ → HasSum (fun n => (c : ℚ_[p]) ^ n • L n) (ev (a c)) := by
  obtain ⟨N, δ, pos, h⟩ := exists_exp a mul lt near
  refine ⟨fun n => ev ((n.factorial : ℚ_[p])⁻¹ • N ^ n), p * ‖N‖ + 1, δ, by positivity, pos, fun n => ?_,
    fun c hc => ?_⟩
  · refine (bd _).trans (mul_le_mul_of_nonneg_left ((norm_term_le N n).trans ?_) hr)
    gcongr
    linarith
  · have := (h c hc).map ev (AddMonoidHomClass.continuous_of_bound ev r bd)
    convert this using 2 with n
    exact (map_smul ev _ _).symm

end ExpAux

open ExpAux

section
variable {A : Type} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra ℚ_[p] A]

theorem hasSum_pow {x : A} (h : ‖x - 1‖ ≤ 𝐪 ^ 2) (i : ℕ) :
    HasSum (fun n : ℕ => ((i : ℚ_[p]) ^ n / n.factorial) • padicBanachLog p x ^ n) (x ^ i) := by
  have h1 := h.trans_lt LogAux.q_sq_lt_one
  convert hasSum_padicLog_pow_div_factorial (p := p) ((LogAux.pow_sub_one_le h1.le i).trans h) using 2 with n
  rw [padicBanachLog_pow h1, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_pow, smul_smul, div_eq_inv_mul]

theorem exists_root_near {y : A} {k : ℕ} (h : ‖y - 1‖ ≤ 𝐪 ^ (k + 2)) : ∃ w : A, w ^ p ^ k = y ∧ ‖w - 1‖ ≤ 𝐪 := by
  have hp := LogAux.p_pos (p := p)
  have h2 : ‖y - 1‖ ≤ 𝐪 ^ 2 := h.trans (pow_le_pow_of_le_one LogAux.q_pos.le LogAux.q_lt_one.le (by omega))
  have hl : ‖((p : ℚ_[p]) ^ k)⁻¹ • padicBanachLog p y‖ ≤ 𝐪 ^ 2 := by
    rw [norm_smul, LogAux.norm_inv_pow, norm_padicBanachLog h2]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp.ne', one_pow, one_mul]
  refine ⟨ex p (((p : ℚ_[p]) ^ k)⁻¹ • padicBanachLog p y), ?_, ((norm_ex_sub_one hl).trans hl).trans LogAux.q_sq_le⟩
  rw [← ex_nat_mul hl, pow_mul_eq, smul_inv_smul₀ (pow_ne_zero k LogAux.p_ne), padicExp_padicLog_of_norm_sub_one_le h2]

theorem exists_padicLog_mul_eq_sub_one {x : A} (h : ‖x - 1‖ ≤ 𝐪 ^ 2) {S : Subalgebra ℚ_[p] A} (closed : IsClosed (S : Set A)) (mem : x ∈ S) :
    ∃ u ∈ S, padicBanachLog p x * u = x - 1 := by
  have hl : ‖padicBanachLog p x‖ ≤ 𝐪 ^ 2 := (norm_padicBanachLog h).trans_le h
  have ml : padicBanachLog p x ∈ S := closed.mem_of_tendsto (LogAux.tendsto_small h) (Filter.Eventually.of_forall fun k =>
    S.smul_mem (S.sub_mem (S.pow_mem mem _) S.one_mem) _)
  refine ⟨_, ?_, (ex_sub_one hl).symm.trans (by rw [padicExp_padicLog_of_norm_sub_one_le h])⟩
  exact closed.mem_of_tendsto (summable_succ hl).hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun k =>
    S.sum_mem fun n _ => S.smul_mem (S.pow_mem ml _) _)

end

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℚ_[p] W] [IsUltrametricDist W] [CompleteSpace W]

theorem exists_series (a : ℤ_[p] → Module.End ℚ_[p] W) (mul : ∀ c c', a (c + c') = a c * a c') {β : ℝ} (lt : β < 1)
    (near : ∀ c v, ‖a c v - v‖ ≤ β * ‖v‖) (v : W) : ∃ (L : ℕ → W) (C δ : ℝ), 0 < C ∧ 0 < δ ∧ (∀ n, ‖L n‖ ≤ ‖v‖ * C ^ n) ∧
      ∀ c : ℤ_[p], ‖c‖ ≤ δ → HasSum (fun n => (c : ℚ_[p]) ^ n • L n) (a c v) := by
  rcases subsingleton_or_nontrivial W with triv | nontriv
  · refine ⟨0, 1, 1, one_pos, one_pos, fun n => by simp, fun c _ => ?_⟩
    convert hasSum_zero using 1
  obtain ⟨b, hb, nb⟩ : ∃ b : ℤ_[p] → W →L[ℚ_[p]] W, (∀ c w, b c w = a c w) ∧ ∀ c, ‖b c - 1‖ ≤ max β 0 :=
    ⟨fun c => (a c - 1).mkContinuous β (near c) + 1, fun c w => by simp, fun c => by
      rw [add_sub_cancel_right]
      exact LinearMap.mkContinuous_norm_le' _ _⟩
  have mb : ∀ c c', b (c + c') = b c * b c' := fun c c' => by
    ext w
    simp [hb, mul]
  have sub : Set.range b ⊆ (Set.range b).centralizer := by
    rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
    rw [← mb, ← mb, add_comm]
  have := ultra_end (p := p) (W := W)
  let E := Subalgebra.centralizer ℚ_[p] (Set.range b).centralizer
  let : NormedCommRing E := { (inferInstance : NormedRing E) with
    mul_comm := fun x y => Subtype.ext (y.2 x.1 (Set.centralizer_subset sub x.2)) }
  have : NontrivialTopology W := inferInstance
  have : NormOneClass E := ⟨ContinuousLinearMap.norm_id⟩
  have : CompleteSpace E := (Set.isClosed_centralizer (Set.range b).centralizer).completeSpace_coe
  have key := series_of_algebra (A := E) ⟨⟨fun x => x.1 v, fun _ _ => rfl⟩, fun _ _ => rfl⟩ (norm_nonneg v)
    (fun x => (x.1.le_opNorm v).trans_eq (mul_comm _ _))
    (fun c => ⟨b c, Set.subset_centralizer_centralizer (Set.mem_range_self c)⟩)
    (fun c c' => Subtype.ext (mb c c')) (max_lt lt one_pos) nb
  simp only [← hb]
  exact key

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
