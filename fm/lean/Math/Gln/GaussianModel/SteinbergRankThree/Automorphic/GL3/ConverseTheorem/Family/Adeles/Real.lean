import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles.Topology

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField IsDedekindDomain MeasureTheory Filter Topology
open RingAux

variable {k : Type} [Field k] [NumberField k]
  {x y : Adele k} {q q' : ℕ} {v w : Place k}

theorem isClosed_realAdeles : IsClosed (realAdeles k : Set (Adele k)) :=
  IsClosed.prod (s₁ := Set.range Complex.ofReal) Complex.isometry_ofReal.isClosedEmbedding.isClosed_range isClosed_closure

instance : LocallyCompactSpace (realAdeles k) := isClosed_realAdeles.locallyCompactSpace

instance : BorelSpace (realAdeles k) := Subtype.borelSpace (realAdeles k : Set (Adele k))

instance : SecondCountableTopology (realAdeles k) :=
  TopologicalSpace.Subtype.secondCountableTopology (realAdeles k : Set (Adele k))

instance isAddHaarMeasure_real : (volume : Measure (realAdeles k)).IsAddHaarMeasure :=
  Classical.epsilon_spec (p := fun μ : Measure (realAdeles k) => μ.IsAddHaarMeasure) ⟨Measure.addHaar, inferInstance⟩

theorem mem_realAdeles_iff : x ∈ realAdeles k ↔ x.1.im = 0 ∧ ∀ q : ℕ, q ≠ 0 → ∃ a : ℚ, IsMul q (x - principal k a) := by
  refine and_congr ⟨fun ⟨r, h⟩ => by rw [← h]; rfl, fun h => ⟨x.1.re, Complex.ext rfl h.symm⟩⟩ ?_
  refine (mem_closure_iff_nhds_basis (fin_nhds_basis x)).trans (forall₂_congr fun q _ => ⟨?_, fun ⟨a, h⟩ => ⟨_, ⟨a, rfl⟩, h⟩⟩)
  rintro ⟨_, ⟨a, rfl⟩, h⟩
  exact ⟨a, h⟩

theorem ratCast_mem_realAdeles (a : ℚ) : principal k a ∈ realAdeles k :=
  mem_realAdeles_iff.2 ⟨by simp, fun _ _ => ⟨a, by simp⟩⟩

theorem ofReal_mem_realAdeles (z : ℝ) (h : x ∈ realAdeles k) : ((z : ℂ), x.2) ∈ realAdeles k := ⟨⟨z, rfl⟩, h.2⟩

theorem realUnit_mem_realAdeles (z : ℝ) (d) : (realUnit k z d).1 ∈ realAdeles k :=
  ofReal_mem_realAdeles (Real.exp z) (ratCast_mem_realAdeles d.1)

theorem RingAux.val_natCast (hq : q ≠ 0) (v : Place k) :
    Valued.v ((q : Adele k).2 v) = Valued.v ((below v : Adele k).2 v) ^ padicValNat (below v) q := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self q (below v)]
  rw [Nat.cast_mul, Prod.snd_mul, fin_mul_apply, map_mul, val_natCast_eq_one_iff.2 (Nat.not_dvd_ordCompl (prime_below v) hq),
    Nat.factorization_def _ (prime_below v)]
  simp

theorem RingAux.val_ratCast {a : ℚ} (h : a ≠ 0) (v : Place k) :
    Valued.v ((principal k a).2 v) = Valued.v ((below v : Adele k).2 v) ^ padicValRat (below v) a := by
  rw [padicValRat, zpow_sub₀ (val_natCast_ne_zero (prime_below v).ne_zero v), zpow_natCast, zpow_natCast, padicValInt,
    ← val_natCast (by simpa), ← val_natCast a.den_ne_zero, ← map_natCast (principal k), ← map_natCast (principal k),
    val_principal, val_principal, val_principal, Rat.cast_def, map_div₀]
  rcases a.num.natAbs_eq with e | e
  · nth_rw 1 [e]; rw [Int.cast_natCast]
  · nth_rw 1 [e]; rw [Int.cast_neg, Int.cast_natCast, Valuation.map_neg]

theorem idem_mem_realAdeles (S : Set ℕ) : idem {v : Option (Place k) | under v ∈ S} ∈ realAdeles k := by
  classical
  refine mem_realAdeles_iff.2 ⟨by rw [idem_fst]; split_ifs <;> rfl, fun q hq => ?_⟩
  obtain ⟨a, ha⟩ := Nat.chineseRemainderOfFinset (fun p => if p ∈ S then 1 else 0) (fun p => p ^ padicValNat p q) q.primeFactors
    (fun p h => pow_ne_zero _ (Nat.prime_of_mem_primeFactors h).ne_zero) fun p h p' h' ne =>
      Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors h) (Nat.prime_of_mem_primeFactors h') ne
  refine ⟨a, fun v => ?_⟩
  have : a ≡ (if below v ∈ S then 1 else 0) [MOD below v ^ padicValNat (below v) q] := by
    by_cases h : below v ∣ q
    · exact ha _ (Nat.mem_primeFactors.2 ⟨prime_below v, h, hq⟩)
    · rw [padicValNat.eq_zero_of_not_dvd h]; exact Nat.modEq_one
  obtain ⟨c, hc⟩ := this.dvd
  have e : (idem {v : Option (Place k) | under v ∈ S} - principal k (a : ℚ)).2 v =
      (below v : Adele k).2 v ^ padicValNat (below v) q * (c : Adele k).2 v := by
    by_cases hv : below v ∈ S <;> simpa [under, hv] using congr((($hc : ℤ) : v.adicCompletion k))
  rw [e, map_mul, map_pow, val_natCast hq]
  exact mul_le_of_le_one_right' (isInt_intCast c v)

theorem exists_int_sub_isMul (h : x ∈ realAdeles k) (hx : IsInt x) (hq : q ≠ 0) : ∃ a : ℤ, IsMul q (x - (a : Adele k)) := by
  obtain ⟨a, ha⟩ := (mem_realAdeles_iff.1 h).2 q hq
  obtain ⟨b, rfl⟩ := (isInt_ratCast_iff (k := k) (a := a)).1 (by simpa using hx.sub ha.isInt)
  exact ⟨b, by simpa using ha⟩

theorem existsUnique_rat (h : x ∈ realAdeles k) :
    ∃! a : ℚ, IsInt (x - principal k a) ∧ x.1.re - a ∈ Set.Ico (0 : ℝ) 1 := by
  obtain ⟨a, ha⟩ := (mem_realAdeles_iff.1 h).2 1 one_ne_zero
  refine ⟨a + ⌊x.1.re - a⌋, ⟨by simpa [sub_sub] using ha.isInt.sub (isInt_intCast ⌊x.1.re - a⌋), ?_⟩, fun b hb => ?_⟩
  · push_cast; rw [← sub_sub]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · obtain ⟨c, hc⟩ := (isInt_ratCast_iff (k := k) (a := b - a)).1 (by simpa using ha.isInt.sub hb.1)
    obtain rfl : b = a + c := by linarith
    have := hb.2
    push_cast at this
    rw [Int.floor_eq_iff (z := c).2 ⟨by linarith [this.1], by linarith [this.2]⟩]

theorem exists_real_ord (h : x ∈ realAdeles k) (hv : x.2 v ≠ 0) :
    ∃ l : ℤ, ∀ w, below w = below v → Valued.v (x.2 w) = Valued.v ((below v : Adele k).2 w) ^ l := by
  obtain ⟨l, hl⟩ := exists_exp_neg_lt (Valued.v.ne_zero_iff.2 hv)
  obtain ⟨a, ha⟩ := (mem_realAdeles_iff.1 h).2 _ (pow_ne_zero l (prime_below v).ne_zero)
  have lt := lt_of_le_of_lt (divides_natCast_of_dvd (v := v) (l := l) dvd_rfl) hl
  have e : Valued.v ((principal k a).2 v) = Valued.v (x.2 v) :=
    Valued.v.map_eq_of_sub_lt (by rw [Valuation.map_sub_swap]; exact (ha v).trans_lt lt)
  have h0 : a ≠ 0 := by rintro rfl; exact hv (by simpa using e.symm)
  have key (w : Place k) (hw : below w = below v) :
      Valued.v (((below v ^ l : ℕ) : Adele k).2 w) < Valued.v ((principal k a).2 w) ↔ padicValRat (below v) a < l := by
    rw [val_ratCast h0, ← hw, ← zpow_lt_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (val_natCast_ne_zero (prime_below w).ne_zero w))
      (val_natCast_lt_one_iff.2 dvd_rfl)]
    simp
  refine ⟨padicValRat (below v) a, fun w hw => ?_⟩
  have e' : Valued.v (x.2 w) = Valued.v ((principal k a).2 w) :=
    Valued.v.map_eq_of_sub_lt ((ha w).trans_lt ((key w hw).2 ((key v rfl).1 (e ▸ lt))))
  rw [e', val_ratCast h0, hw]

theorem real_eq_zero (h : x ∈ realAdeles k) (hv : x.2 v = 0) (hw : below w = below v) : x.2 w = 0 := by
  by_contra ne
  obtain ⟨l, hl⟩ := exists_real_ord h ne
  exact zpow_ne_zero l (val_natCast_ne_zero (prime_below w).ne_zero v) (by rw [← hl v hw.symm, hv, map_zero])

theorem exists_rat_val_eq {t : (Adele k)ˣ} (h : t.1 ∈ realAdeles k) :
    ∃! d : {d : ℚ // 0 < d}, ∀ v, Valued.v (t.1.2 v) = Valued.v ((principal k d.1).2 v) := by
  classical
  refine existsUnique_of_exists_of_unique ?_ fun a b ha hb => Subtype.ext ?_
  · have (p : ℕ) : ∃ l : ℤ, ∀ w : Place k, below w = p → Valued.v (t.1.2 w) = Valued.v ((p : Adele k).2 w) ^ l := by
      by_cases e : ∃ v : Place k, below v = p
      · obtain ⟨v, rfl⟩ := e; exact exists_real_ord h (Valued.v.ne_zero_iff.1 (val_idele_ne_zero t v))
      · exact ⟨0, fun w hw => (e ⟨w, hw⟩).elim⟩
    choose l hl using this
    refine ⟨⟨∏ p ∈ (ideleOrd t).support.image below, (p : ℚ) ^ l p, Finset.prod_pos (Finset.forall_mem_image.2
      fun v _ => zpow_pos (mod_cast (prime_below v).pos) _)⟩, fun v => ?_⟩
    have e (p : ℕ) : v.valuation k p = Valued.v ((p : Adele k).2 v) := by rw [← val_principal, map_natCast]
    rw [val_principal]
    simp only [Rat.cast_prod, Rat.cast_zpow, Rat.cast_natCast, map_prod, map_zpow₀, e]
    rw [Finset.prod_eq_single (below v), hl _ v rfl]
    · refine Finset.forall_mem_image.2 fun w _ ne => ?_
      rw [val_natCast_eq_one_iff.2 (mt (Nat.prime_dvd_prime_iff_eq (prime_below v) (prime_below w)).1 ne.symm), one_zpow]
    · intro hv
      rw [← hl _ v rfl, val_eq_ideleOrd, Finsupp.notMem_support_iff.1 (mt (Finset.mem_image_of_mem _) hv)]; rfl
  · have key (a b : {d : ℚ // 0 < d}) (e : ∀ v, Valued.v ((principal k a.1).2 v) = Valued.v ((principal k b.1).2 v)) : b.1 ≤ a.1 := by
      simp only [val_principal] at e
      obtain ⟨c, hc⟩ := (isInt_ratCast_iff (k := k) (a := a.1 / b.1)).1 fun v => by
        rw [val_principal, Rat.cast_div, map_div₀, e]; exact div_self_le_one _
      have : 0 < c := by have := div_pos a.2 b.2; rw [← hc] at this; exact_mod_cast this
      rw [← one_le_div b.2, ← hc]; exact_mod_cast this
    exact (key b a fun v => (hb v).symm.trans (ha v)).antisymm (key a b fun v => (ha v).symm.trans (hb v))

end AutomorphicGLn.Family
