import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Dirichlet
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Height

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 Filter Finset MeasureTheory
open Matrix hiding vec
variable {n q : ℕ} [HasField n] [prime : Fact q.Prime] {ι : Fld n →+* ℚ_[q]} {c : Chain n} {μ : Measure (Fin n → 𝔸)} {R ε : ℝ}

theorem twist_widen_bell (z : R ≠ 0) : twist n • widen R (bell n) = widen R (bell n) := by
  classical
  ext x; rw [Test.twist_apply, widen_bell z, widen_bell z]; exact if_congr (finite_twist_mem n) (by simp only [norm_smul, norm_real_twist]) rfl

theorem fmirror_widen_bell (p : 0 < R) : Test.realPartFourierTransform (widen R (bell n)) = R ^ n • widen R⁻¹ (bell n) := by
  rw [Test.fmirror_eq', twist_widen_bell p.ne', mirror_widen p, mirror_bell]

theorem integral_middle_fmirror (c : Chain n) (φ) : ∫ x, Test.realPartFourierTransform φ x ∂middle c.fieldMirror = ∫ x, φ x ∂middle c := by
  rw [fmirror_eq, middle_smul, integral_map_mulVec, Test.fmirror_eq, inv_smul_smul, (isTransform_middle c).eq']

theorem integral_tail_fmirror (c : Chain n) (φ) : ∫ x, Test.realPartFourierTransform φ x ∂tail c.fieldMirror = ∫ x, Test.mirror φ x ∂tail c.mirror := by
  rw [fmirror_eq, tail_smul, integral_map_mulVec, Test.fmirror_eq, inv_smul_smul]

variable (ι) in
def uniformiser : GL (Fin n) 𝔸 := embed ι (GeneralLinearGroup.scalar _ (.mk0 (q : ℚ_[q]) (Nat.cast_ne_zero.2 prime.out.ne_zero)))

theorem absDet_uniformiser : absDet (uniformiser ι) = ((q : ℝ) ^ frank n)⁻¹ := by
  have z : (q : ℚ) ≠ 0 := mod_cast prime.out.ne_zero
  set u := GeneralLinearGroup.det (uniformiser ι) * idele 1 (.mk0 _ (inv_ne_zero (pow_ne_zero (frank n) z))) with d
  have e : u.1 = (1 + (0, 𝔸.single q (q ^ frank n - 1))) * (1, algebraMap ℚ 𝔸f ((q : ℚ) ^ frank n)⁻¹) :=
    congrArg (· * _) ((det_embed ι _).trans (by simp [GeneralLinearGroup.scalar, -map_natCast]))
  have k (p : ℕ) [Fact p.Prime] : ‖ev p u.1.2‖ = 1 := by
    rw [e, Prod.snd_mul, map_mul, Prod.snd_add, map_add, ev_algebraMap]
    obtain rfl | o := eq_or_ne p q
    · rw [ev_single]; simp [prime.out.ne_zero]
    · rw [ev_single_ne o]; simp [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out prime.out).2 o)]
  have := inorm_of_unit (a := u) (mem_Zhat_iff.2 fun p _ => (k p).le) (mem_Zhat_iff.2 fun p _ => by
    have := congrArg (fun x : 𝔸 => ‖ev p x.2‖) u.inv_mul
    simp only [Prod.snd_mul, map_mul, norm_mul, k, mul_one] at this; simp [this])
  rw [e, d, map_mul, inorm_idele] at this
  exact eq_inv_of_mul_eq_one_left (by simpa [absDet] using this)

theorem IsClean.act_eq (h : IsClean ι) (z : R ≠ 0) (A x) :
    ((embed ι A)⁻¹ • widen R (bell n)) x = if ‖A.1 *ᵥ part ι x‖ ≤ 1 then widen R (bell n) (rest ι x) else 0 := by
  rw [Test.act_apply, inv_inv, h.widen_eq z, part_embed, rest_embed]

theorem scalar_mulVec' {κ K : Type} [Fintype κ] [DecidableEq κ] [CommRing K] (a : Kˣ) (y : κ → K) : (GeneralLinearGroup.scalar κ a).1 *ᵥ y = a.1 • y := by
  ext i; exact mulVec_diagonal ..

theorem IsClean.small_eq (h : IsClean ι) (z : R ≠ 0) (x) : (uniformiser ι • widen R (bell n)) x = if ‖part ι x‖ < 1 then widen R (bell n) (rest ι x) else 0 := by
  rw [← inv_inv (uniformiser ι), uniformiser, ← map_inv, h.act_eq z, ← map_inv, scalar_mulVec']
  exact if_congr (by simp [norm_smul, pi_lt_one_iff]) rfl rfl

theorem IsClean.big_eq (h : IsClean ι) (z : R ≠ 0) (x) : ((uniformiser ι)⁻¹ • widen R (bell n)) x = if ‖part ι x‖ ≤ q then widen R (bell n) (rest ι x) else 0 := by
  rw [uniformiser, h.act_eq z, scalar_mulVec']
  exact if_congr (by simp [norm_smul, inv_mul_le_one₀ (q_pos (q := q))]) rfl rfl

theorem Shrinks.integral_le (s : Shrinks ι ε) (h : IsClean ι) (e : 0 < ε) (l : ε ≤ 1) (i : Integrates μ) (f : IsInvariant μ) (g : Grows μ) (p : 0 < R) :
    ∫ x, (uniformiser ι • widen R (bell n)) x ∂μ ≤ 8 * ε * gaussianMass μ R := by
  obtain ⟨b, s⟩ := s
  have P := mul_pos e p
  refine le_trans ?_ ((g P (mul_le_of_le_one_left p.le l)).trans_eq (by field_simp))
  conv_rhs => rw [gaussianMass, ← f b, integral_map_mulVec]
  refine integral_mono (i _) (i _) fun x => ?_
  have pos := (isTheta_bell.widen P).nonneg ((multGL n b).1 *ᵥ x)
  rw [h.small_eq p.ne', Test.act_apply, inv_inv]; split_ifs with k
  swap; · exact pos
  rw [← (h.widen_eq p.ne' x).trans (ite_eq_left_of_eq_true _ _ (eq_true k.le)), widen_bell p.ne']; split_ifs with m
  swap; · exact pos
  rw [widen_bell P.ne', ite_eq_left_of_eq_true _ _ (eq_true ((s x).2 m k)), neg_mul, neg_mul]; gcongr
  simp only [norm_smul, norm_inv, Real.norm_of_nonneg p.le, Real.norm_of_nonneg P.le]
  grw [(s x).1]; exact le_of_eq (by field_simp)

theorem Shrinks.integral_big_le (s : Shrinks ι ε) (h : IsClean ι) (e : 0 < ε) (l : ε ≤ 1) (k : IsProper c) (f : c.IsFixed) (p : 0 < R) :
    ∫ x, ((uniformiser ι)⁻¹ • widen R (bell n)) x ∂middle c ≤ q ^ frank n * (8 * ε * gaussianMass (middle c) R) := by
  have d : inverseTransposeOverField (uniformiser ι)⁻¹ = uniformiser ι := inverseTransposeOverField_embed ι (diagonal_transpose _).symm
  rw [gaussianMass, ← integral_middle_fmirror c, ← integral_middle_fmirror c, Test.fmirror_act, d, fmirror_widen_bell p, map_inv, absDet_uniformiser, inv_inv, smul_comm (uniformiser ι)]
  simp only [Test.smul_apply, smul_eq_mul, integral_const_mul]
  grw [s.integral_le h e l (isTransform_middle _).left (k.isProper_fmirror.invariant_middle f.isFixed_fieldMirror) k.isProper_fmirror.grows_middle (inv_pos.2 p), mul_left_comm (R ^ n)]; rfl

section Family
variable {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ]

structure IsEven (ℓ : I → κ → ℚ_[q]) : Prop where
  norm_le (i) : ‖ℓ i‖ ≤ 1
  card_le {y} : 1 ≤ ‖y‖ → (#{i | ‖ℓ i ⬝ᵥ y‖ < 1} : ℝ) ≤ 2 / q * Fintype.card I

theorem IsEven.neg {ℓ : I → κ → ℚ_[q]} (h : IsEven ℓ) : IsEven fun i => -ℓ i := ⟨by simpa using h.norm_le, fun l => by simpa using h.card_le l⟩

theorem IsEven.card_kept {ξ : I → κ → ℚ_[q]} (h : IsEven ξ) {y} {s : Finset I} (k : ∀ i ∈ s, ‖y‖ ≤ 1 ∧ ‖ξ i ⬝ᵥ y‖ < 1) :
    (#s : ℝ) ≤ ((if ‖y‖ ≤ 1 then 2 / q else 0 : ℝ) + if ‖y‖ < 1 then 1 else 0) * Fintype.card I := by
  by_cases! l : ‖y‖ < 1
  · exact (Nat.cast_le.2 (card_le_univ s)).trans (le_mul_of_one_le_left (by positivity) (by simp [l, l.le]; positivity))
  by_cases o : ‖y‖ ≤ 1
  · simpa [o, l.not_gt] using (Nat.cast_le.2 (card_le_card (s := s) fun i m => by simpa using (k i m).2)).trans (h.card_le l)
  · simp [eq_empty_of_forall_notMem fun i m => o (k i m).1, o, l.not_gt]

theorem IsClean.sum_le (h : IsClean ι) (i : Integrates μ) (p : 0 < R) {s : Finset I} {A : I → GL (Fin (frank n)) ℚ_[q]} {T B : ℝ}
    (k : ∀ᵐ x ∂μ, (#{i ∈ s | ‖(A i).1 *ᵥ part ι x‖ ≤ 1} : ℝ) ≤
      ((if ‖part ι x‖ ≤ 1 then 2 / q else 0 : ℝ) + if ‖part ι x‖ < 1 then 1 else 0) * T + if ‖part ι x‖ ≤ q then B else 0) :
    ∑ i ∈ s, ∫ x, ((embed ι (A i))⁻¹ • widen R (bell n)) x ∂μ ≤
      T * (2 / q * gaussianMass μ R + ∫ x, (uniformiser ι • widen R (bell n)) x ∂μ) + B * ∫ x, ((uniformiser ι)⁻¹ • widen R (bell n)) x ∂μ := by
  have : Blocks.integralOf i (∑ i ∈ s, (embed ι (A i))⁻¹ • widen R (bell n)) ≤
      Blocks.integralOf i (T • ((2 / q : ℝ) • widen R (bell n) + uniformiser ι • widen R (bell n)) + B • (uniformiser ι)⁻¹ • widen R (bell n)) := by
    refine integral_mono_ae (i _) (i _) (k.mono fun x k => ?_)
    simp only [Test.sum_apply, Test.add_apply, Test.smul_apply, smul_eq_mul, h.act_eq p.ne', h.small_eq p.ne', h.big_eq p.ne']
    rw [← sum_filter, sum_const, nsmul_eq_mul, h.widen_eq p.ne' x]
    refine (mul_le_mul_of_nonneg_right k ((isTheta_bell.widen p).nonneg _)).trans_eq ?_
    split_ifs <;> ring
  simp only [map_sum, map_add, map_smul] at this; exact this

theorem IsProper.part_eq_zero (h : IsProper c) (z : c.anomaly q = 0) (s) (A : c.Atomic s) (x) (m : x ∈ c.fwd.stab s) (r : real x = 0) : part ι x = 0 := by
  obtain e | e := eq_or_ne q c.leg
  · simp [h.eq_zero (e ▸ z) A m r]
  have k (j) : ev q (x j).2 = 0 := by
    have := (((continuous_ev q).comp (continuous_apply j)).norm.tendsto _).comp ((c.beginsSharp h.sharp).isLocal A m r)
    simpa [Function.comp_def, Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes prime.out c.leg_prime).2 e)] using this
  ext i; simp [part_apply, k, mulVec, dotProduct]

theorem Shrinks.sum_tail_le (s : Shrinks ι ε) (h : IsClean ι) (e : 0 < ε) (l : ε ≤ 1) (k : IsProper c) (f : c.IsFixed) (z : c.anomaly q = 0)
    {ℓ ξ : I → Fin (frank n) → ℚ_[q]} (a : IsEven ℓ) (b : IsEven ξ) (o : ∀ i, ξ i ⬝ᵥ ℓ i = 0) :
    ∃ bad : Finset I, (#bad : ℝ) ≤ 2 / q * Fintype.card I ∧ ∀ t ⊆ badᶜ, ∀ R > 0,
      ∑ i ∈ t, ∫ x, ((embed ι (shear _ _ (o i)))⁻¹ • widen R (bell n)) x ∂tail c ≤ (2 / q + 16 * ε) * Fintype.card I * gaussianMass (tail c) R := by
  obtain ⟨η, one, v⟩ : ∃ η, ‖η‖ = 1 ∧ ∀ᵐ x ∂tail c, η ⬝ᵥ part ι x = 0 := by
    obtain ⟨η, ne, v⟩ := k.exists_hyperplane ι _ f (k.part_eq_zero z)
    have := (Function.ne_iff.1 ne).nonempty
    obtain ⟨j, max⟩ := Finite.exists_max (‖η ·‖)
    refine ⟨(η j)⁻¹ • η, ?_, k.ae_tail.mono fun x ⟨s, A, m⟩ => by rw [smul_dotProduct, part, v s A x m, smul_zero]⟩
    simp [norm_smul, le_antisymm (norm_le_pi_norm η j) ((pi_norm_le_iff_of_nonempty _).2 max), ne]
  refine ⟨_, a.card_le one.ge, fun t m R p => (h.sum_le (T := Fintype.card I) (B := 0) k.integrates p (v.mono fun x v => ?_)).trans ?_⟩
  · rw [ite_self, add_zero]
    exact b.card_kept fun i w => no_gain (o i) (a.norm_le i) one.le (by simpa using m (mem_filter.1 w).1) v (mem_filter.1 w).2
  grw [s.integral_le h e l k.integrates (k.invariant_tail f) k.grows_tail p]
  have := gaussianMass_nonneg (tail c) p
  linarith [show 0 ≤ ε * Fintype.card I * gaussianMass (tail c) R by positivity]

end Family

variable (n q) in
abbrev Index := (Fin (frank n) → Fin q) × (Fin (frank n) → Fin q)

variable (ι) in
def neighbour (i : Index n q) : GL (Fin n) 𝔸 := embed ι (shear _ _ (wall_ray 0 i.1 i.2))

@[simp] theorem absDet_neighbour (i) : absDet (neighbour ι i) = 1 := absDet_embed ι (det_shear _)

theorem isEven_ray : IsEven fun i : Index n q => ray 0 i.1 := ⟨fun _ => (norm_ray ..).le, fun {y} l => by
  rw [div_mul_eq_mul_div, le_div_iff₀' q_pos]; norm_cast
  rw [← univ_product_univ, filter_product_left fun s => ‖ray 0 s ⬝ᵥ y‖ < 1, card_product, ← mul_assoc]
  grw [card_ray 0 l]; simp; omega⟩

theorem isEven_wall (two : 2 ≤ frank n) : IsEven fun i : Index n q => wall 0 i.1 i.2 := ⟨fun _ => norm_wall .., fun l => by
  rw [div_mul_eq_mul_div, le_div_iff₀' q_pos]; norm_cast
  exact (card_wall 0 (by simpa) l).trans (by simp [sq])⟩

theorem Shrinks.sum_middle_le (s : Shrinks ι ε) (h : IsClean ι) (two : 2 ≤ frank n) (e : 0 < ε) (l : ε ≤ 1) (k : IsProper c) (f : c.IsFixed) (t : Finset (Index n q)) (p : 0 < R) :
    ∑ i ∈ t, ∫ x, ((neighbour ι i)⁻¹ • widen R (bell n)) x ∂middle c ≤ (2 / q + 16 * ε) * Fintype.card (Index n q) * gaussianMass (middle c) R := by
  have i := (isTransform_middle c).left
  refine (h.sum_le (T := Fintype.card (Index n q)) (B := q ^ frank n) i p (ae_of_all _ fun x => ?_)).trans ?_
  · generalize part ι x = y
    by_cases! o : ‖y‖ ≤ 1
    · exact le_add_of_le_of_nonneg ((isEven_wall two).card_kept fun i m => ⟨o, kept _ (norm_ray ..) o (mem_filter.1 m).2⟩) (by positivity)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    split_ifs with b
    · norm_cast; simpa using (card_le_card (filter_subset_filter _ (subset_univ t))).trans (card_new 0 o)
    · rw [filter_false_of_mem fun i _ m => b (of_new 0 o m).2.2]; simp
  grw [s.integral_le h e l i (k.invariant_middle f) k.grows_middle p, s.integral_big_le h e l k f p]
  exact le_of_eq (by simp; ring)

variable (n) in
theorem eventually_sum_le (two : 2 ≤ frank n) {w : ℝ} (pos : 0 < w) : ∀ᶠ q in atTop, ∀ [Fact q.Prime] (ι : Fld n →+* ℚ_[q]) (c : Chain n),
    IsProper c → c.IsFixed → c.anomaly q = 0 → c.mirror.anomaly q = 0 → ∃ bad : Finset (Index n q), #bad ≤ w * Fintype.card (Index n q) ∧ ∀ R > 0,
      ∑ i ∈ badᶜ, divisor (neighbour ι i • c) (widen R (bell n)) ≤ w * Fintype.card (Index n q) * divisor c (widen R (bell n)) := by
  obtain ⟨ε, e, l, m⟩ : ∃ ε > 0, ε ≤ 1 ∧ ε ≤ w / 32 := ⟨min 1 (w / 32), by positivity, by simp, by simp⟩
  filter_upwards [eventually_shrinks n e, eventually_isClean n, (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).eventually_le_const (half_pos pos)] with q s h large _ ι c k f z z'
  have s := s ι; have h := h ι
  have o (i : Index n q) : -ray 0 i.1 ⬝ᵥ wall 0 i.1 i.2 = 0 := by rw [dotProduct_comm]; simp
  obtain ⟨A, a, u⟩ := s.sum_tail_le h e l k f z isEven_ray (isEven_wall two) fun _ => wall_ray ..
  obtain ⟨B, b, v⟩ := s.sum_tail_le h e l k.isProper_fmirror f.isFixed_fieldMirror (by simpa) (isEven_wall two) isEven_ray.neg o
  refine ⟨A ∪ B, by grw [card_union_le, Nat.cast_add, a, b, large]; linarith, fun R p => ?_⟩
  have d (i) : ∫ x, Test.mirror ((neighbour ι i)⁻¹ • widen R (bell n)) x ∂tail c.mirror =
      R ^ n * ∫ x, ((embed ι (shear _ _ (o i)))⁻¹ • widen R⁻¹ (bell n)) x ∂tail c.fieldMirror := by
    have t : inverseTransposeOverField (neighbour ι i)⁻¹ = embed ι (shear _ _ (o i))⁻¹ := inverseTransposeOverField_embed ι (by simp [shear])
    rw [← integral_tail_fmirror, Test.fmirror_act, t, map_inv, map_inv, absDet_neighbour, inv_one, one_smul, fmirror_widen_bell p, smul_comm]; exact integral_const_mul ..
  have e' (g : GL (Fin n) 𝔸) (φ) : divisor (g • c) φ = divisor c (g⁻¹ • φ) := by rw [← divisor_act c g, smul_inv_smul]
  have t : ∫ x, Test.mirror (widen R (bell n)) x ∂tail c.mirror = R ^ n * gaussianMass (tail c.fieldMirror) R⁻¹ := by
    rw [← integral_tail_fmirror, fmirror_widen_bell p]; exact integral_const_mul ..
  have u := u (A ∪ B)ᶜ (compl_subset_compl.2 subset_union_left) R p
  have v := v (A ∪ B)ᶜ (compl_subset_compl.2 subset_union_right) R⁻¹ (inv_pos.2 p)
  have := (isTheta_bell.widen p).divisor_nonneg c
  grw [← show 2 / q + 16 * ε ≤ w by linarith]
  simp only [e']; simp only [divisor, d, t, sum_add_distrib, ← Finset.mul_sum]
  exact (add_le_add (add_le_add u (s.sum_middle_le h two e l k f _ p)) (mul_le_mul_of_nonneg_left v (by positivity))).trans_eq (by simp only [gaussianMass]; ring)

end FormsAsCovers.Blur.Hodge
