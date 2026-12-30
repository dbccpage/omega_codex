import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.Systems
import Gln.Reciprocity.FontaineMazur.Automorphy.Defs

open NumberField Filter Topology

namespace FontaineMazurTheory.Automorphy.Completion

open Character Character.Euler Traces.Galois

variable {f g : ℕ → ℝ} {m m' C : ℝ} {F : Type} [Field F] [NumberField F]

private theorem tendsto_log_inv : Tendsto (fun s : ℝ => Real.log (s - 1)⁻¹) (𝓝[>] 1) atTop :=
  Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
    ⟨((continuous_sub_right 1).tendsto' 1 0 (sub_self 1)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ h => by simpa using h⟩))

private theorem summable_primes (h : ∀ p, p.Prime → |f p| ≤ C) {s : ℝ} (hs : 1 < s) : Summable fun p : Nat.Primes => f p * ((p : ℕ) : ℝ) ^ (-s) :=
  ((Nat.Primes.summable_rpow.2 (neg_lt_neg hs)).mul_left C).of_norm_bounded fun p =>
    norm_mul_le_of_le (h p p.2) (Real.norm_of_nonneg (by positivity)).le

private theorem tendsto_iff (h : ∀ p, p.Prime → |f p| ≤ C) {G : ℝ → Nat.Primes → ℝ} {e : Nat.Primes → ℝ} (he : Summable e)
    (near : ∀ s > 1, ∀ p, ‖G s p - f p * ((p : ℕ) : ℝ) ^ (-s)‖ ≤ e p) :
    Tendsto (fun s : ℝ => (∑' p, G s p) / Real.log (s - 1)⁻¹) (𝓝[>] 1) (𝓝 m) ↔ PrimeMean f m := by
  refine Iff.trans (tendsto_iff_of_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_log_inv.const_div_atTop (∑' p, e p)))) ⟨fun t => ⟨⟨C, h⟩, t⟩, (·.2)⟩
  filter_upwards [self_mem_nhdsWithin, tendsto_log_inv.eventually_ge_atTop 0] with s hs pos
  have sum : Summable (G s) := by simpa only [sub_add_cancel] using (he.of_norm_bounded (near s hs)).add (summable_primes h hs)
  rw [dist_eq_norm, ← sub_div, norm_div, Real.norm_of_nonneg pos, ← sum.tsum_sub (summable_primes h hs)]
  exact div_le_div_of_nonneg_right (tsum_of_norm_bounded he.hasSum (near s hs)) pos

theorem exists_bound_of_eventually {X : Type} {f : X → ℝ} (h : ∀ᶠ x in cofinite, f x ≤ C) : ∃ C, ∀ x, f x ≤ C :=
  (isBoundedUnder_of_eventually_le h).bddAbove_range_of_cofinite.imp fun _ k x => k ⟨x, rfl⟩

theorem PrimeMean.add (h : PrimeMean f m) (h' : PrimeMean g m') : PrimeMean (fun p => f p + g p) (m + m') := by
  obtain ⟨⟨C, hC⟩, t⟩ := h
  obtain ⟨⟨C', hC'⟩, t'⟩ := h'
  refine ⟨⟨C + C', fun p hp => by grw [abs_add_le, hC p hp, hC' p hp]⟩, (t.add t').congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)⟩
  simp only [add_mul, (summable_primes hC hs).tsum_add (summable_primes hC' hs), add_div]

theorem PrimeMean.const_mul (h : PrimeMean f m) (c : ℝ) : PrimeMean (fun p => c * f p) (c * m) :=
  ⟨⟨|c| * h.1.choose, fun p hp => by grw [abs_mul, h.1.choose_spec p hp]⟩, by
    simpa only [mul_assoc, tsum_mul_left, mul_div_assoc] using h.2.const_mul c⟩

theorem PrimeMean.sum {ι : Type} (s : Finset ι) {f : ι → ℕ → ℝ} {m : ι → ℝ} (h : ∀ i ∈ s, PrimeMean (f i) (m i)) :
    PrimeMean (fun p => ∑ i ∈ s, f i p) (∑ i ∈ s, m i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨⟨0, by simp⟩, by simp⟩
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.sum_cons] using h.1.add (ih h.2)

theorem PrimeMean.congr (h : PrimeMean f m) (eq : ∀ᶠ p in cofinite, p.Prime → f p = g p) : PrimeMean g m := by
  replace eq := (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually eq).mono fun p k => k p.2
  obtain ⟨C, hC⟩ := exists_bound_of_eventually (f := fun p : Nat.Primes => |g p|)
    (eq.mono fun p e => (congrArg abs e).ge.trans (h.1.choose_spec p p.2))
  refine (tendsto_iff (fun p hp => hC ⟨p, hp⟩) (e := fun p => ‖f p - g p‖)
    (summable_zero.of_norm_bounded_eventually (eq.mono fun p e => by simp [e])) fun s hs p => ?_).1 h.2
  rw [← sub_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((Real.norm_of_nonneg (by positivity)).trans_le (rpow_neg_lt_one p.2 (one_pos.trans hs)).le)

theorem PrimeMean.le (h : PrimeMean f m) (h' : PrimeMean g m') (le : ∀ᶠ p in cofinite, p.Prime → f p ≤ g p) : m ≤ m' := by
  have k := (h'.add (h.const_mul (-1))).congr (g := fun p => |g p - f p|) (le.mono fun p k hp => by
    rw [abs_of_nonneg (sub_nonneg.2 (k hp))]; ring)
  linarith [ge_of_tendsto (b := 0) k.2 ((tendsto_log_inv.eventually_ge_atTop 0).mono fun s hs => by positivity)]

theorem PrimeMean.unique (h : PrimeMean f m) (h' : PrimeMean f m') : m = m' := tendsto_nhds_unique h.2 h'.2

private theorem summable_squares (C : ℝ) : Summable fun p : Nat.Primes => C * ((p : ℕ) : ℝ)⁻¹ ^ 2 := by
  simpa [Real.rpow_neg] using ((Nat.Primes.summable_rpow (r := -2)).2 (by norm_num)).mul_left C

theorem primeMean_of_tendsto {b : ℕ → ℕ → ℂ} {m : ℕ} {L : ℂ} (hb : SumsLE b C) (ne : L ≠ 0)
    (h : Tendsto (fun s : ℝ => (s - 1) ^ m * eulerProduct b s) (𝓝[>] 1) (𝓝 L)) : PrimeMean (fun p => (b p 1).re) m := by
  have C0 := hb.nonneg
  refine (tendsto_iff (G := fun s p => (localLog (b p) p s).re) (fun p hp => (Complex.abs_re_le_norm _).trans (hb p hp 1 one_pos))
    ((summable_squares C).mul_right 2) fun s hs p => ?_).1 ?_
  · have first : term (b p) p s 0 = b p 1 * (((p : ℕ) : ℝ) ^ (-s) : ℝ) := by simp [term, Complex.ofReal_cpow]
    rw [localLog, (summable_term (s := s) p.2 (hb p p.2) (one_pos.trans hs)).tsum_eq_zero_add, first, Complex.add_re,
      Complex.re_mul_ofReal, add_sub_cancel_left]
    refine (Complex.abs_re_le_norm _).trans (tsum_of_norm_bounded (hasSum_geometric_two.mul_left _) fun j =>
      (norm_term_le (s := s) p.2 (hb p p.2) hs.le _).trans ?_)
    rw [Real.rpow_neg_one, pow_succ', ← mul_assoc, sq, ← mul_assoc, one_div]
    gcongr; exact mod_cast p.2.two_le
  refine (zero_add (m : ℝ) ▸ ((h.norm.log (norm_ne_zero_iff.2 ne)).div_atTop tendsto_log_inv).add_const (m : ℝ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, tendsto_log_inv.eventually_ne_atTop 0] with s (hs : 1 < s) ne
  have pos := sub_pos.2 hs
  rw [div_add' _ _ _ ne, norm_mul, eulerProduct_eq, Complex.norm_exp, Complex.re_tsum (summable_localLog (s := s) hb hs), norm_pow,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg pos.le, Real.log_mul (by positivity) (by positivity)]
  simp

theorem primeMean_of_continues {b : ℕ → ℕ → ℂ} {m : ℕ} (hb : SumsLE b C) (h : Continues b m) : PrimeMean (fun p => (b p 1).re) m := by
  obtain ⟨Λ, diff, zeros, eq⟩ := h
  refine primeMean_of_tendsto (L := Λ (1 : ℝ)) hb (fun e => by simpa using zeros _ (by simp) e) (.congr'
    (eventually_nhdsWithin_of_forall fun (s : ℝ) hs => eq s hs) (.mono_left ?_ nhdsWithin_le_nhds))
  exact (diff.continuousOn.continuousAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))).tendsto.comp
    (Complex.continuous_ofReal.tendsto 1)

theorem fieldSums_one (Z : System F) (p : ℕ) : fieldSums Z p 1 = ∑ v ∈ primesAbove F {p} with residueDegree v = 1, (Z v).sum := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : residueDegree v = 1 <;> simp [powerSum, h]

theorem HasOrder.congr {Z Z' : System F} (h : HasOrder Z m) (eq : Z =ᶠ[cofinite] Z') : HasOrder Z' m :=
  PrimeMean.congr h ((eventually_above eq).mono fun _ k _ => by rw [fieldSums_congr k])

private theorem abs_sum_above_le {f : Place F → ℝ} {p : ℕ} (hp : p.Prime) (C0 : 0 ≤ C) (h : ∀ v, v.residueChar = p → |f v| ≤ C) :
    |∑ v ∈ primesAbove F {p}, f v| ≤ Module.finrank ℚ F * C := by
  grw [← sum_residueDegree_le (F := F) hp, Nat.cast_sum, Finset.sum_mul, Finset.abs_sum_le_sum_abs]
  exact Finset.sum_le_sum fun v hv => (h v (mem_primesAbove_singleton.1 hv)).trans (le_mul_of_one_le_left C0 (mod_cast residueDegree_pos v))

theorem hasDirichletMean_iff {f : Place F → ℝ} (h : ∀ᶠ v in cofinite, |f v| ≤ C) :
    HasDirichletMean f m ↔ PrimeMean (fun p => ∑ v ∈ primesAbove F {p} with residueDegree v = 1, f v) m := by
  obtain ⟨C, C0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ v, |f v| ≤ C :=
    let ⟨C, k⟩ := exists_bound_of_eventually h
    ⟨|C|, abs_nonneg C, fun v => (k v).trans (le_abs_self C)⟩
  have q (v : Place F) : RamanujanSelberg.q v = v.residueChar ^ residueDegree v := by rw [RamanujanSelberg.q, ← pow_residueDegree, Nat.cast_pow]
  have le (v : Place F) {s x : ℝ} (h : x ≤ residueDegree v * s) : |f v * RamanujanSelberg.q v ^ (-s)| ≤ C * (v.residueChar : ℝ) ^ (-x) := by
    grw [abs_mul, hC, q, abs_of_nonneg (by positivity), ← Real.rpow_natCast_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (mod_cast v.residueChar_prime.one_le) (by linarith)) C0
  simp only [Finset.sum_filter]
  refine .trans (tendsto_congr' (eventually_nhdsWithin_of_forall fun s (hs : 1 < s) => ?_))
    (tendsto_iff (G := fun s p => ∑ v ∈ primesAbove F {p.1}, f v * RamanujanSelberg.q v ^ (-s))
      (fun p hp => abs_sum_above_le hp C0 fun v _ => by split_ifs <;> simp [hC, C0])
      ((summable_squares C).mul_left (Module.finrank ℚ F : ℝ)) fun s hs p => ?_)
  · let e : (Σ p : Nat.Primes, primesAbove F {p.1}) ≃ Place F := Set.sigmaEquiv (fun p : Nat.Primes => (primesAbove F {p.1} : Set (Place F)))
      fun v => ⟨⟨_, v.residueChar_prime⟩, mem_primesAbove_singleton.2 rfl, fun p h => Subtype.ext (mem_primesAbove_singleton.1 h).symm⟩
    have sum : Summable fun x => |f (e x) * RamanujanSelberg.q (e x) ^ (-s)| := by
      refine (summable_sigma_of_nonneg fun _ => abs_nonneg _).2 ⟨fun _ => .of_finite,
        (((Nat.Primes.summable_rpow.2 (neg_lt_neg hs)).mul_left C).mul_left (Module.finrank ℚ F : ℝ)).of_norm_bounded fun p => ?_⟩
      refine (congrArg norm (Finset.tsum_subtype _ fun v => |f v * RamanujanSelberg.q v ^ (-s)|)).trans_le (abs_sum_above_le p.2 (by positivity) fun v hv => ?_)
      rw [abs_abs, ← hv]
      exact le v (le_mul_of_one_le_left (by linarith) (mod_cast residueDegree_pos v))
    exact congrArg (· / _) ((e.tsum_eq _).symm.trans (sum.of_abs.tsum_sigma.trans
      (tsum_congr fun p => Finset.tsum_subtype _ fun v => f v * RamanujanSelberg.q v ^ (-s))))
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine abs_sum_above_le p.2 (by positivity) fun v hv => ?_
  split_ifs with one
  · rw [q, one, hv, pow_one, sub_self, abs_zero]; positivity
  have : (2 : ℝ) ≤ residueDegree v := by have := residueDegree_pos v; norm_cast; omega
  simpa [hv, Real.rpow_neg] using le v (s := s) (x := 2) (by nlinarith)

theorem hasDirichletMean_iff_hasOrder {Z : System F} {f : Place F → ℝ} (h : ∀ᶠ v in cofinite, |f v| ≤ C) (eq : ∀ v, (Z v).sum = f v) :
    HasDirichletMean f m ↔ HasOrder Z m := by
  simp only [hasDirichletMean_iff h, HasOrder, fieldSums_one, eq, Complex.re_sum, Complex.ofReal_re]

end FontaineMazurTheory.Automorphy.Completion
