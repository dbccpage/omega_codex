import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles.Quadratic

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField IsDedekindDomain MeasureTheory Filter Topology
open RingAux

variable {k : Type} [Field k] [NumberField k]
  {x y : Adele k} {q q' : ℕ} {v w : Place k}
variable [IsImaginaryQuadratic k]

theorem RingAux.span_below_cases (v : Place k) : Ideal.span {(below v : 𝓞 k)} = v.asIdeal ∧ ResidueFieldSize v = below v ^ 2 ∨
    ∃ w : Place k, Ideal.span {(below v : 𝓞 k)} = v.asIdeal * w.asIdeal ∧ ResidueFieldSize v = below v ∧ ResidueFieldSize w = below v := by
  have hp := prime_below v
  obtain ⟨J, hJ⟩ := Ideal.dvd_span_singleton.2 (natCast_mem_iff (v := v).2 dvd_rfl)
  have e : below v ^ 2 = ResidueFieldSize v * Ideal.absNorm J := by
    rw [ResidueFieldSize, ← map_mul, ← hJ, Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 k)), Algebra.norm_algebraMap,
      RingOfIntegers.rank, IsImaginaryQuadratic.degree]
    simp
  obtain ⟨i, hi, h⟩ := (Nat.dvd_prime_pow hp).1 ⟨_, e⟩
  interval_cases i
  · simpa [h] using two_le_placeNorm₃ v
  · rw [pow_one] at h
    have : Ideal.absNorm J = below v := by rw [h, sq] at e; exact (mul_left_cancel₀ hp.ne_zero e).symm
    exact .inr ⟨⟨J, Ideal.isPrime_of_irreducible_absNorm (this ▸ hp), fun h => hp.ne_zero (by simp [← this, h])⟩, hJ, h, this⟩
  · have : Ideal.absNorm J = 1 := by simpa [h, hp.ne_zero] using e.symm
    exact .inl ⟨by rw [hJ, Ideal.absNorm_eq_one_iff.1 this, Ideal.mul_top], h⟩

omit [IsImaginaryQuadratic k] in
theorem RingAux.place_eq_of_le (h : v.asIdeal ≤ w.asIdeal) : w = v :=
  HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top h).symm

theorem eq_or_eq_bar (h : below w = below v) : w = v ∨ w = bar v := by
  have le := (Ideal.span_singleton_le_iff_mem _).2 (natCast_mem_iff (v := w).2 h.dvd)
  rcases span_below_cases v with ⟨e, -⟩ | ⟨u, e, h1, h2⟩
  · exact .inl (place_eq_of_le (e ▸ le))
  · rcases w.isPrime.mul_le.1 (e ▸ le) with le | le <;> obtain rfl := place_eq_of_le le
    exacts [.inl rfl, or_iff_not_imp_left.2 fun ne => (bar_eq ne (h2.trans h1.symm)).symm]

omit [IsImaginaryQuadratic k] in
theorem RingAux.isUnramifiedAt_iff_notMem (v : Place k) : Algebra.IsUnramifiedAt ℤ v.asIdeal ↔ (below v : 𝓞 k) ∉ v.asIdeal ^ 2 := by
  have hp := Nat.prime_iff_prime_int.1 (prime_below v)
  have m := natCast_mem_iff (v := v).2 dvd_rfl
  have : v.asIdeal.LiesOver (.span {(below v : ℤ)}) := (Ideal.liesOver_span_iff v.isPrime.ne_top hp).2 (by simpa)
  rw [← Ideal.ramificationIdx_eq_one_iff, ← Ideal.ramificationIdx'_eq_ramificationIdx (p := .span {(below v : ℤ)}) (q := v.asIdeal)
    (by simpa using hp.ne_zero), ← not_iff_not, not_not, ← Ne, Ideal.ramificationIdx'_ne_one_iff (by simpa [Ideal.map_span])]
  simp [Ideal.map_span]

theorem RingAux.span_below_of_mem_sq (h : (below v : 𝓞 k) ∈ v.asIdeal ^ 2) :
    Ideal.span {(below v : 𝓞 k)} = v.asIdeal ^ 2 ∧ ResidueFieldSize v = below v ∧ ∀ w, below w = below v → w = v := by
  rw [← Ideal.dvd_span_singleton, sq] at h
  rcases span_below_cases v with ⟨e, -⟩ | ⟨u, e, h1, h2⟩ <;> rw [e] at h
  · exact (v.prime.not_dvd_one ((mul_dvd_mul_iff_left v.ne_bot).1 (by rwa [mul_one]))).elim
  · obtain rfl := place_eq_of_le (Ideal.le_of_dvd ((mul_dvd_mul_iff_left v.ne_bot).1 h))
    refine ⟨by rw [e, sq], h1, fun w hw => place_eq_of_le (or_self_iff.1 (w.isPrime.mul_le.1 ?_))⟩
    exact e ▸ (Ideal.span_singleton_le_iff_mem _).2 (natCast_mem_iff.2 hw.dvd)

theorem RingAux.dvd_discr_iff_mem : (below v : ℤ) ∣ discr k ↔ (below v : 𝓞 k) ∈ v.asIdeal ^ 2 := by
  rw [← not_iff_not, not_dvd_discr_iff_forall_mem k (𝓞 k) (Nat.prime_iff_prime_int.1 (prime_below v))]
  refine ⟨fun h => (isUnramifiedAt_iff_notMem v).1 (h _ _ (by simpa using natCast_mem_iff (v := v).2 dvd_rfl)), fun h P hP m => ?_⟩
  rw [Int.cast_natCast] at m
  let w : Place k := ⟨P, hP, (Submodule.ne_bot_iff _).2 ⟨_, m, by simpa using (prime_below v).ne_zero⟩⟩
  have e : below w = below v := (Nat.prime_dvd_prime_iff_eq (prime_below w) (prime_below v)).1 (natCast_mem_iff.1 m)
  exact (isUnramifiedAt_iff_notMem w).2 fun hw => h ((span_below_of_mem_sq hw).2.2 v e.symm ▸ hw)

theorem not_dvd_discr_of_split (h : bar v ≠ v) : ¬(below v : ℤ) ∣ discr k := fun hd =>
  h ((span_below_of_mem_sq (dvd_discr_iff_mem.1 hd)).2.2 _ (below_bar v))

theorem norm_eq_below_of_split (h : bar v ≠ v) : ResidueFieldSize v = below v := by
  rcases span_below_cases v with ⟨e, -⟩ | ⟨u, -, h1, -⟩
  exacts [(h (place_eq_of_le (e ▸ (Ideal.span_singleton_le_iff_mem _).2 (natCast_mem_iff.2 (below_bar v).dvd)))).elim, h1]

theorem RingAux.span_below_of_inert (h : bar v = v) (hd : ¬(below v : ℤ) ∣ discr k) :
    Ideal.span {(below v : 𝓞 k)} = v.asIdeal ∧ ResidueFieldSize v = below v ^ 2 :=
  (span_below_cases v).resolve_right fun ⟨u, e, h1, h2⟩ => by
    obtain rfl : u = v := not_not.1 fun ne => ne ((bar_eq ne (h2.trans h1.symm)).symm.trans h)
    exact hd (dvd_discr_iff_mem.2 (by rw [sq, ← e]; exact Ideal.mem_span_singleton_self _))

theorem norm_eq_below_sq_of_inert (h : bar v = v) (hd : ¬(below v : ℤ) ∣ discr k) : ResidueFieldSize v = below v ^ 2 := (span_below_of_inert h hd).2

theorem norm_eq_below_of_ramified (hd : (below v : ℤ) ∣ discr k) : ResidueFieldSize v = below v := (span_below_of_mem_sq (dvd_discr_iff_mem.1 hd)).2.1

omit [IsImaginaryQuadratic k] in
theorem RingAux.val_natCast_of_mem {l : ℕ} (h : (q : 𝓞 k) ∈ v.asIdeal ^ l) (h' : (q : 𝓞 k) ∉ v.asIdeal ^ (l + 1)) :
    Valued.v ((q : Adele k).2 v) = WithZero.exp (-l : ℤ) := by
  have e := WithZero.exp_log (val_natCast_ne_zero (q := q) (by rintro rfl; simp at h') v)
  rw [← divides_principal_iff, ← natCast_eq_principal, Divides, ← e, WithZero.exp_le_exp] at h h'
  rw [← e, WithZero.exp_inj]; omega

theorem val_below_of_unramified (hd : ¬(below v : ℤ) ∣ discr k) :
    Valued.v ((below v : Adele k).2 v) = WithZero.exp (-1 : ℤ) :=
  val_natCast_of_mem (l := 1) (by rw [pow_one, natCast_mem_iff]) (mt dvd_discr_iff_mem.2 hd)

theorem val_below_of_ramified (hd : (below v : ℤ) ∣ discr k) :
    Valued.v ((below v : Adele k).2 v) = WithZero.exp (-2 : ℤ) :=
  val_natCast_of_mem (dvd_discr_iff_mem.1 hd) fun h => by
    rw [← Ideal.span_singleton_le_iff_mem, (span_below_of_mem_sq (dvd_discr_iff_mem.1 hd)).1] at h
    exact (Ideal.pow_succ_lt_pow v.ne_bot 2).not_ge h

theorem RingAux.exists_real_apply_eq (h : bar v ≠ v) (x : Adele k) : ∃ y ∈ realAdeles k, y.2 v = x.2 v := by
  wlog hx : IsInt x generalizing x
  · obtain ⟨q, hq, h⟩ := exists_isInt_natCast_mul x
    obtain ⟨a, ha, e⟩ := this _ h
    have r : principal k (q : k)⁻¹ ∈ realAdeles k := by simpa using ratCast_mem_realAdeles (k := k) (q : ℚ)⁻¹
    refine ⟨_, mul_mem r ha, ?_⟩
    rw [Prod.snd_mul, fin_mul_apply, e, ← fin_mul_apply, ← Prod.snd_mul, mul_left_comm, ← mul_assoc,
      natCast_mul_principal_inv hq, one_mul]
  have hp : Valued.v (below v : v.adicCompletion k) = _ := val_below_of_unramified (not_dvd_discr_of_split h)
  have p0 : (below v : v.adicCompletion k) ≠ 0 := Valued.v.ne_zero_iff.1 (hp ▸ WithZero.exp_ne_zero)
  have key (l : ℕ) : ∃ (n : ℕ) (b : v.adicCompletion k), Valued.v b ≤ 1 ∧ x.2 v = n + below v ^ l * b := by
    induction l with
    | zero => exact ⟨0, _, hx v, by simp⟩
    | succ l ih =>
      obtain ⟨n, b, hb, e⟩ := ih
      obtain ⟨c, hc⟩ := exists_local_sub_le hb 1
      obtain ⟨m, hm⟩ := Weights.Field.exists_natCast_sub_mem (v := v) (norm_eq_below_of_split h ▸ prime_below v) c
      have : Valued.v (b - m) ≤ WithZero.exp (-1 : ℤ) := by
        simpa using Valued.v.map_add_le hc (divides_principal_iff (v := v) (a := c - m) (l := 1) |>.2 (by simpa))
      exact ⟨n + below v ^ l * m, (b - m) / below v, by rw [map_div₀, hp]; exact div_le_one_of_le₀ this zero_le,
        by rw [e]; push_cast; field_simp; ring⟩
  have c := (isCompact_box (k := k) 0).inter_right isClosed_realAdeles
  have c' : Continuous fun y : Adele k => x.2 v - y.2 v := continuous_const.sub (continuous_compAt v)
  obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := exists_snd_eq (x := 0) (c.image ((continuous_singleAt v).comp c')) fun q hq => by
      obtain ⟨n, b, hb, e⟩ := key (padicValNat (below v) q)
      refine ⟨_, ⟨((0 : ℂ), (n : Adele k).2), ⟨⟨isInt_natCast n, by simp⟩, ofReal_mem_realAdeles 0 (natCast_mem _ n)⟩, rfl⟩, ?_⟩
      rw [zero_sub]
      refine (isMul_singleAt_iff.2 ?_).neg
      rw [val_natCast hq]
      simpa [e] using mul_le_of_le_one_right' (a := Valued.v (below v : v.adicCompletion k) ^ padicValNat (below v) q) hb
  exact ⟨y, hy.2, (sub_eq_zero.1 (by simpa using congr($e v))).symm⟩

theorem exists_realLift (h : bar v ≠ v) : ∃ f : v.adicCompletion k →ₙ+* Adele k, Continuous f ∧
    (∀ a, f a ∈ realAdeles k ∧ (f a).2 v = a) ∧
    ∀ x ∈ realAdeles k, f (x.2 v) = idem {w | under w = below v} * x := by
  let π : realAdeles k →+* v.adicCompletion k := (compAt v).comp (realAdeles k).subtype
  have s : Function.Surjective π := fun a =>
    let ⟨y, hy, e⟩ := exists_real_apply_eq h (singleAt v a); ⟨⟨y, hy⟩, e.trans (by simp)⟩
  have c : Continuous π := (continuous_compAt v).comp continuous_subtype_val
  set ε := idem {w : Option (Place k) | under w = below v} with hε
  have εε : ε * ε = ε := adele_ext (by simp +contextual [hε]) (by simp +contextual [hε])
  let f (a) := ε * (Function.surjInv s a).1
  have key (x) : f (π x) = ε * x.1 := by
    refine adele_ext (by simp [f, hε, under, (prime_below v).ne_zero.symm]) fun w => ?_
    by_cases hw : below w = below v
    · have := real_eq_zero (Function.surjInv s (π x) - x).2 (sub_eq_zero.2 (Function.surjInv_eq s (π x))) hw
      exact congrArg (ε.2 w * ·) (sub_eq_zero.1 this)
    · simp [f, hε, under, hw]
  clear_value f
  refine ⟨⟨⟨f, s.forall₂.2 fun a b => ?_⟩, by simpa using key 0, s.forall₂.2 fun a b => ?_⟩, ?_,
    s.forall.2 fun a => ?_, fun x hx => key ⟨x, hx⟩⟩
  · rw [← map_mul, key, key, key, mul_mul_mul_comm, εε]; rfl
  · change f _ = f _ + f _
    rw [← map_add, key, key, key, ← mul_add]; rfl
  · refine ((π.toAddMonoidHom.isOpenMap_of_sigmaCompact s c).isQuotientMap c s).continuous_iff.2 ?_
    exact (continuous_const.mul continuous_subtype_val).congr fun x => (key x).symm
  · change f _ ∈ _ ∧ (f _).2 v = a.1.2 v
    rw [key]
    exact ⟨mul_mem (idem_mem_realAdeles {below v}) a.2, by simp [hε, under]⟩

variable (k) in
theorem exists_splits (s : Finset ℕ) : ∃ p ∉ s, Splits k p := by
  obtain ⟨n, hn⟩ := exists_nat_gt (emb k (intGen k)).im⁻¹
  set m := (n + s.sup id + (discr k).natAbs).factorial with hm
  have : ¬IsUnit (1 + m * intGen k) := fun h => by
    obtain ⟨b, hb⟩ := h.exists_right_inv
    have h1 := one_le_norm_emb (isInt_principal b) (by rintro h; simp [show b = 0 by simpa using h] at hb)
    have h2 : ‖1 + m * emb k (intGen k)‖ * ‖emb k b‖ = 1 := by simpa using congr(‖emb k ($hb : k)‖)
    have h3 : m * (emb k (intGen k)).im ≤ ‖1 + m * emb k (intGen k)‖ := by simpa using Complex.im_le_norm (1 + m * emb k (intGen k))
    have h4 : n ≤ m := le_trans (by omega) (Nat.self_le_factorial _)
    have h5 := (inv_lt_iff_one_lt_mul₀ (im_intGen_pos k)).1 (hn.trans_le (Nat.cast_le.2 h4))
    nlinarith
  obtain ⟨P, hP, le⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.1 this)
  let v : Place k := ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField k)⟩
  have mem : 1 + m * intGen k ∈ v.asIdeal := le (Ideal.mem_span_singleton_self _)
  have big : n + s.sup id + (discr k).natAbs < below v := not_le.1 fun h => v.isPrime.one_notMem <| by
    simpa [← hm] using v.asIdeal.sub_mem mem (v.asIdeal.mul_mem_right (intGen k) (natCast_mem_iff.2 (Nat.dvd_factorial (prime_below v).pos h)))
  refine ⟨below v, fun h => by have : below v ≤ _ := Finset.le_sup (f := id) h; omega, v, rfl, fun h => ?_⟩
  rw [← (span_below_of_inert h fun h => by
    have := Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero k)) (Int.natCast_dvd.1 h); omega).1, Ideal.mem_span_singleton] at mem
  obtain ⟨b, hb⟩ := mem
  have h0 := (prime_below v).ne_zero
  have := ((isMul_coords_iff h0 (one_mem (realAdeles k)) (natCast_mem _ m)).1 (by
    simpa using (isMul_principal_iff h0 (a := 1 + m * (intGen k : k))).2 ⟨b, by simpa using congr(($hb : k))⟩)).1 v
  exact (val_natCast_lt_one_iff (v := v).2 dvd_rfl).not_ge (by simpa using this)

end AutomorphicGLn.Family
