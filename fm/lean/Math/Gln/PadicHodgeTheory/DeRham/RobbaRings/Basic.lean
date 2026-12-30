import Gln.PadicHodgeTheory.DeRham.RobbaRings.GaussIrrationalRadiusField

noncomputable section

namespace DeRhamLocal

open WittVector Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable (p) in
def robba : RobbaField p := (nonempty_robbaField p).some

variable (p) in
def rad : ℝ := (robba p).r

variable (p) in
def ExtendedRobbaField : Type := (robba p).B

instance : NontriviallyNormedField (ExtendedRobbaField p) := (robba p).field
instance : CompleteSpace (ExtendedRobbaField p) := (robba p).complete
instance : IsUltrametricDist (ExtendedRobbaField p) := (robba p).ultra
instance : NormedAlgebra ℚ_[p] (ExtendedRobbaField p) := (robba p).algebra
instance : CharZero (ExtendedRobbaField p) := (RingHom.charZero_iff (algebraMap ℚ_[p] (ExtendedRobbaField p)).injective).1 inferInstance

variable (p) in
def ainfToRobbaField : Ainf p →+* ExtendedRobbaField p := (robba p).j

theorem rad_irrational : Irrational (rad p) := (robba p).irrational
theorem inv_lt_rad : 𝐪 < rad p := (robba p).lt
theorem rad_lt_one : rad p < 1 := (robba p).lt_one
theorem jB_zW_eq_algebraMap (c : ℤ_[p]) : ainfToRobbaField p (zW p c) = algebraMap ℚ_[p] (ExtendedRobbaField p) c := (robba p).map_padicInt c
theorem norm_toRobba_le_iff (a : Ainf p) (c : ℝ) :
    ‖ainfToRobbaField p a‖ ≤ c ↔ ∀ n, 𝐪 ^ n * nrm (rt n (a.coeff n)) ^ rad p ≤ c := (robba p).norm_le_iff a c
theorem exists_norm_sub_toRobba_div_le (b : ExtendedRobbaField p) {η : ℝ} (pos : 0 < η) :
    ∃ (a : Ainf p) (k : ℕ), ‖b - ainfToRobbaField p a / ainfToRobbaField p (p * teichmuller p (pF p)) ^ k‖ ≤ η := (robba p).dense b η pos

private theorem q_pos : 0 < 𝐪 := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
private theorem q_lt_one : 𝐪 < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
private theorem rad_pos : 0 < rad p := q_pos.trans inv_lt_rad
private theorem nrm_zero : nrm (0 : Flat p) = 0 := nrm_eq_zero.2 rfl
private theorem nrm_pos {x : Flat p} (h : x ≠ 0) : 0 < nrm x :=
  lt_of_le_of_ne (nrm_nonneg x) fun e => h (nrm_eq_zero.1 e.symm)
private theorem root_zero₄ (x : Flat p) : rt 0 x = x := by simpa using root_pow₂ 0 x
private theorem nrm_rpow_nonneg (x : Flat p) : 0 ≤ nrm x ^ rad p := Real.rpow_nonneg (nrm_nonneg x) _
private theorem nrm_rpow_le_one (x : Flat p) : nrm x ^ rad p ≤ 1 :=
  Real.rpow_le_one (nrm_nonneg x) (nrm_le_one x) rad_pos.le
private theorem term_le (n : ℕ) (x : Flat p) : 𝐪 ^ n * nrm x ^ rad p ≤ 𝐪 ^ n :=
  mul_le_of_le_one_right (pow_pos q_pos n).le (nrm_rpow_le_one x)
private theorem term_le' (n : ℕ) (x : Flat p) : 𝐪 ^ n * nrm x ^ rad p ≤ nrm x ^ rad p :=
  mul_le_of_le_one_left (nrm_rpow_nonneg x) (pow_le_one₀ q_pos.le q_lt_one.le)
private theorem term_le_norm (a : Ainf p) (n : ℕ) : 𝐪 ^ n * nrm (rt n (a.coeff n)) ^ rad p ≤ ‖ainfToRobbaField p a‖ :=
  (norm_toRobba_le_iff a _).1 le_rfl n
private theorem coeff_zero_le (a : Ainf p) : nrm (a.coeff 0) ^ rad p ≤ ‖ainfToRobbaField p a‖ := by
  simpa [root_zero₄] using term_le_norm a 0
private theorem norm_le_max (a : Ainf p) : ‖ainfToRobbaField p a‖ ≤ max (nrm (a.coeff 0) ^ rad p) 𝐪 := by
  rw [norm_toRobba_le_iff]
  rintro (_ | n)
  · simp [root_zero₄]
  · exact (term_le _ _).trans (le_max_of_le_right (pow_le_of_le_one q_pos.le q_lt_one.le n.succ_ne_zero))
private theorem coeff_zero_sub (x y : Flat p) : (teichmuller p x - teichmuller p y).coeff 0 = x - y :=
  map_sub (constantCoeff : Ainf p →+* Flat p) _ _
private theorem dvd_coeff_sub (x y : Flat p) (n : ℕ) : x - y ∣ (teichmuller p x - teichmuller p y).coeff n := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← map_coeff, map_sub, map_teichmuller,
    map_teichmuller, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self (x - y)), sub_self, zero_coeff]
private theorem pFlat_ne_zero₅ : pF p ≠ 0 := fun h => (q_pos (p := p)).ne' (by rw [← tiltNorm_pFlat, h, nrm_zero])
private theorem norm_sum_lt {ι : Type} (s : Finset ι) (f : ι → ExtendedRobbaField p) {c : ℝ} (hc : 0 < c)
    (h : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem norm_p_B : ‖(p : ExtendedRobbaField p)‖ = 𝐪 := by
  rw [← map_natCast (algebraMap ℚ_[p] (ExtendedRobbaField p)), norm_algebraMap', Padic.norm_p]

theorem norm_toRobba_le_one (a : Ainf p) : ‖ainfToRobbaField p a‖ ≤ 1 := (norm_toRobba_le_iff a 1).2 fun n => (term_le' n _).trans (nrm_rpow_le_one _)

theorem norm_toRobba_teichmuller (x : Flat p) : ‖ainfToRobbaField p (teichmuller p x)‖ = nrm x ^ rad p := by
  refine le_antisymm ((norm_toRobba_le_iff _ _).2 ?_) (coeff_zero_le (teichmuller p x))
  rintro (_ | n)
  · simp [root_zero₄]
  · rw [teichmuller_coeff_pos p x _ n.succ_pos, map_zero, nrm_zero, Real.zero_rpow rad_pos.ne', mul_zero]
    exact nrm_rpow_nonneg x

theorem toRobba_injective : Function.Injective (ainfToRobbaField p) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  ext1 n
  by_contra hn
  have h0 : rt n (a.coeff n) ≠ 0 := fun e => hn (by
    rw [← root_pow₂ n (a.coeff n), e, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_coeff])
  have := term_le_norm a n
  rw [ha, norm_zero] at this
  exact this.not_gt (mul_pos (pow_pos q_pos n) (Real.rpow_pos_of_pos (nrm_pos h0) _))

theorem exponent_eq {x y : Flat p} {m n : ℤ} (hx : x ≠ 0)
    (h : ‖(p : ExtendedRobbaField p) ^ m * ainfToRobbaField p (teichmuller p x)‖ = ‖(p : ExtendedRobbaField p) ^ n * ainfToRobbaField p (teichmuller p y)‖) :
    m = n ∧ nrm x = nrm y := by
  rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_p_B, norm_toRobba_teichmuller, norm_toRobba_teichmuller] at h
  have hy : y ≠ 0 := by
    rintro rfl
    rw [nrm_zero, Real.zero_rpow rad_pos.ne', mul_zero] at h
    exact (mul_pos (zpow_pos q_pos m) (Real.rpow_pos_of_pos (nrm_pos hx) _)).ne' h
  obtain ⟨a, ha⟩ : ∃ a : ℚ, nrm x = 𝐪 ^ (a : ℝ) := exists_norm_eq_rpow (norm_pos_iff.1 (nrm_pos hx))
  obtain ⟨b, hb⟩ : ∃ a : ℚ, nrm y = 𝐪 ^ (a : ℝ) := exists_norm_eq_rpow (norm_pos_iff.1 (nrm_pos hy))
  rw [ha, hb, ← Real.rpow_mul q_pos.le, ← Real.rpow_mul q_pos.le, ← Real.rpow_intCast, ← Real.rpow_intCast,
    ← Real.rpow_add q_pos, ← Real.rpow_add q_pos, Real.rpow_right_inj q_pos q_lt_one.ne] at h
  have hab : a = b := by
    by_contra ne
    have : ((a : ℝ) - b) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast ne)
    refine rad_irrational (p := p) ⟨(n - m) / (a - b), ?_⟩
    push_cast
    rw [div_eq_iff this]
    linarith
  subst hab
  exact ⟨by exact_mod_cast add_right_cancel h, ha.trans hb.symm⟩

theorem exists_dominant {a : Ainf p} (h : a ≠ 0) :
    ∃ n, ‖ainfToRobbaField p a - p ^ n * ainfToRobbaField p (teichmuller p (rt n (a.coeff n)))‖ < ‖ainfToRobbaField p a‖ := by
  classical
  have pos : 0 < ‖ainfToRobbaField p a‖ := norm_pos_iff.2 ((map_ne_zero_iff _ toRobba_injective).2 h)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one pos (q_lt_one (p := p))
  obtain ⟨b, hb⟩ := dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff a N
  set T : ℕ → ExtendedRobbaField p := fun n => p ^ n * ainfToRobbaField p (teichmuller p (rt n (a.coeff n))) with hT
  have e : ainfToRobbaField p a = ∑ i ∈ Finset.Iic N, T i + p ^ (N + 1) * ainfToRobbaField p b := by
    rw [sub_eq_iff_eq_add'] at hb
    have := congrArg (ainfToRobbaField p) hb
    rw [map_add, map_sum, map_mul, map_pow, map_natCast] at this
    rw [this]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_natCast, mul_comm, ← iterateFrobeniusEquiv_symm]
    rfl
  have rest : ‖(p : ExtendedRobbaField p) ^ (N + 1) * ainfToRobbaField p b‖ < ‖ainfToRobbaField p a‖ := by
    rw [norm_mul, norm_pow, norm_p_B]
    exact ((mul_le_of_le_one_right (pow_pos q_pos _).le (norm_toRobba_le_one b)).trans
      (pow_le_pow_of_le_one q_pos.le q_lt_one.le N.le_succ)).trans_lt hN
  have le : ∀ i, ‖T i‖ ≤ ‖ainfToRobbaField p a‖ := fun i => by
    simp only [hT]
    rw [norm_mul, norm_pow, norm_p_B, norm_toRobba_teichmuller]
    exact term_le_norm a i
  obtain ⟨n, hn, eq⟩ : ∃ n ∈ Finset.Iic N, ‖T n‖ = ‖ainfToRobbaField p a‖ := by
    by_contra! H
    have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (norm_sum_lt _ T pos fun i hi => (le i).lt_of_ne (H i hi)) rest)
    rw [← e] at this
    exact this.false
  have h0 : rt n (a.coeff n) ≠ 0 := fun z => by
    simp only [hT] at eq
    rw [z, teichmuller_zero, map_zero, mul_zero, norm_zero] at eq
    exact pos.ne eq
  refine ⟨n, ?_⟩
  have e' : ainfToRobbaField p a - T n = ∑ i ∈ (Finset.Iic N).erase n, T i + p ^ (N + 1) * ainfToRobbaField p b := by
    rw [sub_eq_iff_eq_add', ← add_assoc, Finset.add_sum_erase _ _ hn]
    exact e
  change ‖ainfToRobbaField p a - T n‖ < _
  rw [e']
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt (norm_sum_lt _ T pos fun i hi => (le i).lt_of_ne fun H => ?_) rest)
  have := exponent_eq (m := n) (n := i) (y := rt i (a.coeff i)) h0 (by
    rw [zpow_natCast, zpow_natCast]
    exact eq.trans H.symm)
  exact Finset.ne_of_mem_erase hi (Nat.cast_injective this.1).symm

theorem norm_teichmuller_sub_lt_iff {x y : Flat p} :
    ‖ainfToRobbaField p (teichmuller p x) - ainfToRobbaField p (teichmuller p y)‖ < ‖ainfToRobbaField p (teichmuller p x)‖ ↔ nrm (x - y) < nrm x := by
  rw [norm_toRobba_teichmuller, ← map_sub]
  constructor
  · intro h
    have := (coeff_zero_le _).trans_lt h
    rwa [coeff_zero_sub, Real.rpow_lt_rpow_iff (nrm_nonneg _) (nrm_nonneg _) rad_pos] at this
  · intro h
    obtain ⟨z, hz⟩ := flat_dvd_iff.2 h.le
    have hx : 0 < nrm x := (nrm_nonneg _).trans_lt h
    have h1 : nrm z < 1 := by
      rw [hz, nrm_mul] at h
      exact (mul_lt_iff_lt_one_right hx).1 h
    have e : teichmuller p x - teichmuller p y = teichmuller p x * (teichmuller p 1 - teichmuller p (1 - z)) := by
      rw [mul_sub, ← map_mul, ← map_mul, mul_sub, mul_one, ← hz, sub_sub_cancel]
    rw [e, map_mul, norm_mul, norm_toRobba_teichmuller]
    refine mul_lt_of_lt_one_right (Real.rpow_pos_of_pos hx _) ((norm_le_max _).trans_lt (max_lt ?_ q_lt_one))
    rw [coeff_zero_sub, sub_sub_cancel]
    exact Real.rpow_lt_one (nrm_nonneg _) h1 rad_pos

theorem exists_teichmuller_near {η : ℝ} (pos : 0 < η) : ∃ δ > 0, ∀ x y : Flat p, nrm (x - y) ≤ δ →
    ‖ainfToRobbaField p (teichmuller p x) - ainfToRobbaField p (teichmuller p y)‖ ≤ η := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one pos (q_lt_one (p := p))
  have m0 : 0 < min η 1 := lt_min pos one_pos
  set s : ℝ := min η 1 ^ (rad p)⁻¹ with hs
  have s0 : 0 < s := Real.rpow_pos_of_pos m0 _
  have s1 : s ≤ 1 := Real.rpow_le_one m0.le (min_le_right _ _) (inv_pos.2 rad_pos).le
  have sr : s ^ rad p ≤ η := by
    rw [hs, Real.rpow_inv_rpow m0.le rad_pos.ne']
    exact min_le_left _ _
  refine ⟨s ^ p ^ N, pow_pos s0 _, fun x y h => ?_⟩
  rw [← map_sub, norm_toRobba_le_iff]
  intro n
  rcases le_total N n with le | le
  · exact ((term_le _ _).trans (pow_le_pow_of_le_one q_pos.le q_lt_one.le le)).trans hN.le
  · refine (term_le' _ _).trans ((Real.rpow_le_rpow (nrm_nonneg _) ?_ rad_pos.le).trans sr)
    refine le_of_pow_le_pow_left₀ (pow_ne_zero n (Fact.out : p.Prime).ne_zero) s0.le ?_
    rw [← nrm_pow, root_pow₂]
    exact ((flat_dvd_iff.1 (dvd_coeff_sub x y n)).trans h).trans
      (pow_le_pow_of_le_one s0.le s1 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos le))


instance : IsUltrametricDist (ExtendedRobbaField p × ExtendedRobbaField p) := ⟨fun x y z => by
  simp only [Prod.dist_eq]
  exact max_le ((IsUltrametricDist.dist_triangle_max _ y.1 _).trans (max_le_max (le_max_left ..) (le_max_left ..)))
    ((IsUltrametricDist.dist_triangle_max _ y.2 _).trans (max_le_max (le_max_right ..) (le_max_right ..)))⟩


variable (p) in
def jP : Ainf p →+* ExtendedRobbaField p × ExtendedRobbaField p := (ainfToRobbaField p).prod ((ainfToRobbaField p).comp frobenius)

variable (p) in
def IntervalRobbaAlgebra : Subalgebra ℚ_[p] (ExtendedRobbaField p × ExtendedRobbaField p) :=
  (Algebra.adjoin ℚ_[p] (insert (jP p (teichmuller p (pF p)))⁻¹ (Set.range (jP p)))).topologicalClosure

variable (p) in
def ExtendedRobbaInterval : Type := IntervalRobbaAlgebra p

instance : NormedCommRing (ExtendedRobbaInterval p) := inferInstanceAs (NormedCommRing (IntervalRobbaAlgebra p))
instance : NormedAlgebra ℚ_[p] (ExtendedRobbaInterval p) := inferInstanceAs (NormedAlgebra ℚ_[p] (IntervalRobbaAlgebra p))
instance : NormOneClass (ExtendedRobbaInterval p) := ⟨norm_one (α := ExtendedRobbaField p × ExtendedRobbaField p)⟩
instance : IsUltrametricDist (ExtendedRobbaInterval p) := inferInstanceAs (IsUltrametricDist (IntervalRobbaAlgebra p))
instance : CompleteSpace (ExtendedRobbaInterval p) := (Subalgebra.isClosed_topologicalClosure _).completeSpace_coe

variable (p) in
def res : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaField p := (AlgHom.fst ..).comp (IntervalRobbaAlgebra p).val

variable (p) in
def frob : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaField p := (AlgHom.snd ..).comp (IntervalRobbaAlgebra p).val

variable (p) in
def ainfToRobbaInterval : Ainf p →+* ExtendedRobbaInterval p := (jP p).codRestrict (IntervalRobbaAlgebra p) fun a =>
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (.inr ⟨a, rfl⟩))

theorem norm_robbaInterval_eq_max (b : ExtendedRobbaInterval p) : ‖b‖ = max ‖res p b‖ ‖frob p b‖ := rfl
theorem res_toInterval (a : Ainf p) : res p (ainfToRobbaInterval p a) = ainfToRobbaField p a := rfl
theorem frob_toInterval (a : Ainf p) : frob p (ainfToRobbaInterval p a) = ainfToRobbaField p (frobenius a) := rfl
private theorem jP_teichmuller_pFlat_mul_inv : jP p (teichmuller p (pF p)) * (jP p (teichmuller p (pF p)))⁻¹ = 1 := by
  have h : teichmuller p (pF p) ≠ 0 := fun e => pFlat_ne_zero₅ (p := p) (by
    simpa using congrArg (fun a => coeff a 0) e)
  refine Prod.ext (mul_inv_cancel₀ ?_) (mul_inv_cancel₀ ?_)
  · exact (map_ne_zero_iff _ toRobba_injective).2 h
  · exact (map_ne_zero_iff _ toRobba_injective).2
      ((map_ne_zero_iff _ (frobenius_bijective p (Flat p)).1).2 h)
private theorem jP_zW_eq_algebraMap (c : ℤ_[p]) : jP p (zW p c) = algebraMap ℚ_[p] (ExtendedRobbaField p × ExtendedRobbaField p) c :=
  Prod.ext (jB_zW_eq_algebraMap c) ((congrArg (ainfToRobbaField p) (frobenius_padicIntToAinf c)).trans (jB_zW_eq_algebraMap c))
private theorem isUnit_toInterval_teichmuller_pFlat : IsUnit (ainfToRobbaInterval p (teichmuller p (pF p))) :=
  IsUnit.of_mul_eq_one (⟨_, Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (.inl rfl))⟩ : IntervalRobbaAlgebra p)
    (Subtype.ext jP_teichmuller_pFlat_mul_inv)
private theorem isUnit_toInterval_p_mul_teichmuller_pFlat : IsUnit (ainfToRobbaInterval p (p * teichmuller p (pF p))) := by
  rw [map_mul, map_natCast, ← map_natCast (algebraMap ℚ_[p] (ExtendedRobbaInterval p))]
  exact ((IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).map _).mul isUnit_toInterval_teichmuller_pFlat
private theorem exists_of_mem_adjoin {b : ExtendedRobbaField p × ExtendedRobbaField p}
    (h : b ∈ Algebra.adjoin ℚ_[p] (insert (jP p (teichmuller p (pF p)))⁻¹ (Set.range (jP p)))) :
    ∃ (a : Ainf p) (k : ℕ), jP p (p * teichmuller p (pF p)) ^ k * b = jP p a := by
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨a, rfl⟩
    · exact ⟨p, 1, by rw [pow_one, map_mul, mul_assoc, jP_teichmuller_pFlat_mul_inv, mul_one]⟩
    · exact ⟨a, 0, by rw [pow_zero, one_mul]⟩
  | algebraMap c =>
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (x := (‖c‖ + 1)⁻¹) (by positivity) (q_lt_one (p := p))
    have hc : ‖(p : ℚ_[p]) ^ k * c‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Padic.norm_p]
      calc _ ≤ (‖c‖ + 1)⁻¹ * (‖c‖ + 1) :=
            mul_le_mul hk.le (by linarith) (norm_nonneg _) (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    obtain ⟨z, hz⟩ : ∃ z : ℤ_[p], (z : ℚ_[p]) = (p : ℚ_[p]) ^ k * c := ⟨⟨_, hc⟩, rfl⟩
    refine ⟨zW p z * teichmuller p (pF p) ^ k, k, ?_⟩
    rw [map_mul, map_mul, jP_zW_eq_algebraMap, map_pow, map_natCast, hz, map_mul, map_pow, map_natCast]
    ring
  | add x y _ _ hx hy =>
    obtain ⟨a, k, ha⟩ := hx
    obtain ⟨b, l, hb⟩ := hy
    refine ⟨(p * teichmuller p (pF p)) ^ l * a + (p * teichmuller p (pF p)) ^ k * b, k + l, ?_⟩
    generalize (p * teichmuller p (pF p) : Ainf p) = w at ha hb ⊢
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, k, ha⟩ := hx
    obtain ⟨b, l, hb⟩ := hy
    refine ⟨a * b, k + l, ?_⟩
    generalize (p * teichmuller p (pF p) : Ainf p) = w at ha hb ⊢
    rw [map_mul, ← ha, ← hb]
    ring

theorem continuous_res : Continuous (res p) := continuous_fst.comp continuous_subtype_val

theorem continuous_frob : Continuous (frob p) := continuous_snd.comp continuous_subtype_val

theorem denseRange_res : DenseRange (res p) := by
  refine Metric.denseRange_iff.2 fun b η pos => ?_
  obtain ⟨a, k, h⟩ := exists_norm_sub_toRobba_div_le b (half_pos pos)
  obtain ⟨v, hv⟩ := (isUnit_toInterval_p_mul_teichmuller_pFlat (p := p)).exists_right_inv
  have := congrArg (res p) hv
  rw [map_mul, map_one, res_toInterval] at this
  refine ⟨ainfToRobbaInterval p a * v ^ k, ?_⟩
  rw [dist_eq_norm, map_mul, map_pow, res_toInterval, eq_inv_of_mul_eq_one_right this, inv_pow, ← div_eq_mul_inv]
  exact h.trans_lt (half_lt_self pos)

theorem norm_toInterval_le_one (a : Ainf p) : ‖ainfToRobbaInterval p a‖ ≤ 1 := max_le (norm_toRobba_le_one a) (norm_toRobba_le_one (frobenius a))

theorem jI_zW_eq_algebraMap (c : ℤ_[p]) : ainfToRobbaInterval p (zW p c) = algebraMap ℚ_[p] (ExtendedRobbaInterval p) c := Subtype.ext (jP_zW_eq_algebraMap c)

theorem isUnit_toInterval_teichmuller {x : Flat p} (h : x ≠ 0) : IsUnit (ainfToRobbaInterval p (teichmuller p x)) := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (nrm_pos h) (q_lt_one (p := p))
  have : x ∣ pF p ^ k := flat_dvd_iff.2 (by rw [nrm_pow, tiltNorm_pFlat]; exact hk.le)
  have := map_dvd (ainfToRobbaInterval p) (map_dvd (teichmuller p) this)
  rw [map_pow, map_pow] at this
  exact isUnit_of_dvd_unit this (isUnit_toInterval_teichmuller_pFlat.pow k)

theorem exists_fraction_norm_sub_le_robbaInterval (b : ExtendedRobbaInterval p) {η : ℝ} (pos : 0 < η) : ∃ (a : Ainf p) (k : ℕ) (b' : ExtendedRobbaInterval p),
    ainfToRobbaInterval p (p * teichmuller p (pF p)) ^ k * b' = ainfToRobbaInterval p a ∧ ‖b - b'‖ ≤ η := by
  obtain ⟨c, hc, d⟩ := Metric.mem_closure_iff.1 b.2 η pos
  obtain ⟨a, k, e⟩ := exists_of_mem_adjoin hc
  rw [dist_eq_norm] at d
  exact ⟨a, k, (⟨c, Subalgebra.le_topologicalClosure _ hc⟩ : IntervalRobbaAlgebra p), Subtype.ext e, d.le⟩

theorem exists_inv_mem {S : Subring (ExtendedRobbaInterval p)} (closed : IsClosed (S : Set (ExtendedRobbaInterval p))) {u v b : ExtendedRobbaInterval p} (inv : u * v = 1)
    (hv : v ∈ S) (hb : b ∈ S) (h₁ : ‖res p (b - u)‖ < ‖res p u‖) (h₂ : ‖frob p (b - u)‖ < ‖frob p u‖) :
    ∃ c ∈ S, b * c = 1 := by
  have key : ∀ f : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaField p, ‖f (b - u)‖ < ‖f u‖ → ‖f (1 - b * v)‖ < 1 := fun f h => by
    have e : ‖f u‖ * ‖f v‖ = 1 := by rw [← norm_mul, ← map_mul, inv, map_one, norm_one]
    have v0 : 0 < ‖f v‖ := (norm_nonneg _).lt_of_ne' (right_ne_zero_of_mul_eq_one e)
    rw [← inv, ← sub_mul, map_mul, norm_mul, ← neg_sub, map_neg, norm_neg, ← e]
    exact mul_lt_mul_of_pos_right h v0
  have lt : ‖1 - b * v‖ < 1 := by
    rw [norm_robbaInterval_eq_max]
    exact max_lt (key _ h₁) (key _ h₂)
  have mem : 1 - b * v ∈ S := S.sub_mem S.one_mem (S.mul_mem hb hv)
  refine ⟨v * ∑' i : ℕ, (1 - b * v) ^ i, S.mul_mem hv ?_, ?_⟩
  · exact closed.mem_of_tendsto (summable_geometric_of_norm_lt_one lt).hasSum.tendsto_sum_nat
      (.of_forall fun n => S.sum_mem fun i _ => S.pow_mem mem i)
  · have := mul_neg_geom_series _ lt
    rwa [sub_sub_cancel, mul_assoc] at this

theorem norm_toInterval_teichmuller_sub_one_le {x : Flat p} (h : nrm (x - 1) ≤ 𝐪) :
    ‖ainfToRobbaInterval p (teichmuller p x) - 1‖ ≤ 𝐪 ^ rad p := by
  have key : ∀ a : Ainf p, nrm (a.coeff 0) ≤ 𝐪 → ‖ainfToRobbaField p a‖ ≤ 𝐪 ^ rad p := fun a ha =>
    (norm_le_max a).trans (max_le (Real.rpow_le_rpow (nrm_nonneg _) ha rad_pos.le)
      (by simpa using Real.rpow_le_rpow_of_exponent_ge (q_pos (p := p)) q_lt_one.le (rad_lt_one (p := p)).le))
  rw [← map_one (ainfToRobbaInterval p), ← map_sub, ← map_one (teichmuller p), norm_robbaInterval_eq_max, res_toInterval, frob_toInterval]
  refine max_le (key _ (by rwa [coeff_zero_sub])) (key _ ?_)
  rw [coeff_frobenius_charP, coeff_zero_sub, nrm_pow]
  exact (pow_le_of_le_one (nrm_nonneg _) (nrm_le_one _) (Fact.out : p.Prime).ne_zero).trans h


end DeRhamLocal
