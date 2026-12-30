import Mathlib

noncomputable section

open NumberField IsDedekindDomain Filter Topology

namespace FontaineMazurTheory.Character.Adic

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {E : Type} [Field E] (j : E →+* PadicAlgCl ℓ)

theorem norm_integer_le (a : 𝓞 E) : ‖j a‖ ≤ 1 := by
  obtain ⟨P, monic, root⟩ := a.isIntegral_coe
  refine (Valuation.integer.integers (Valued.v : Valuation (PadicAlgCl ℓ) _)).mem_of_integral
    ⟨P.map (Int.castRingHom _), monic.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← map_zero j, ← root, Polynomial.hom_eval₂]
  exact congrArg (Polynomial.eval₂ · _ P) (Subsingleton.elim _ _)

variable (ℓ) in
theorem norm_prime_lt : ‖(ℓ : PadicAlgCl ℓ)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[ℓ] _), PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

def integers : Subring (PadicAlgCl ℓ) := (j.comp (algebraMap (𝓞 E) E)).range.topologicalClosure

theorem isClosed_integers : IsClosed (integers j : Set (PadicAlgCl ℓ)) := isClosed_closure

theorem integer_mem (a : 𝓞 E) : j a ∈ integers j := subset_closure ⟨a, rfl⟩

def toIntegers : 𝓞 E →+* integers j := (j.comp (algebraMap (𝓞 E) E)).codRestrict _ (integer_mem j)

@[simp] theorem coe_toIntegers (a : 𝓞 E) : (toIntegers j a).1 = j a := rfl

variable {j} in
theorem norm_le_one (x : integers j) : ‖x.1‖ ≤ 1 :=
  closure_minimal (t := {x | ‖x‖ ≤ 1}) (Set.forall_mem_range.2 (norm_integer_le j))
    (isClosed_le continuous_norm continuous_const) x.2

variable {j} in
theorem exists_near (x : integers j) {ε : ℝ} (hε : 0 < ε) : ∃ a : 𝓞 E, ‖x.1 - j a‖ < ε := by
  obtain ⟨_, ⟨a, rfl⟩, h⟩ := Metric.mem_closure_iff.1 x.2 ε hε
  exact ⟨a, by rwa [← dist_eq_norm]⟩

variable {j} in
theorem exists_norm_eq (x : integers j) : ∃ a : 𝓞 E, ‖j a‖ = ‖x.1‖ := by
  rcases eq_or_ne x.1 0 with zero | ne
  · exact ⟨0, by simp [zero]⟩
  obtain ⟨a, h⟩ := exists_near x (norm_pos_iff.2 ne)
  rw [sub_eq_add_neg] at h
  exact ⟨a, by simpa using (IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_max_of_lt_left h)).symm⟩

variable [NumberField E]

def prime : HeightOneSpectrum (𝓞 E) where
  asIdeal :=
    { carrier := {a | ‖j a‖ < 1}
      add_mem' {a b} ha hb := by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' c a ha := by simpa using mul_lt_one_of_nonneg_of_lt_one_right (norm_integer_le j c) (norm_nonneg _) ha }
  isPrime := ⟨(Ideal.ne_top_iff_one _).2 (show ¬‖j (1 : 𝓞 E)‖ < 1 by simp), fun {a b} (h : ‖j (a * b : 𝓞 E)‖ < 1) => by
    show ‖j a‖ < 1 ∨ ‖j b‖ < 1
    contrapose! h
    simpa using one_le_mul_of_one_le_of_one_le h.1 h.2⟩
  ne_bot := (Submodule.ne_bot_iff _).2 ⟨ℓ, show ‖j (ℓ : 𝓞 E)‖ < 1 by simpa using norm_prime_lt ℓ,
    Nat.cast_ne_zero.2 hℓ.out.ne_zero⟩

variable {j}

theorem mem_prime {a : 𝓞 E} : a ∈ (prime j).asIdeal ↔ ‖j a‖ < 1 := Iff.rfl

theorem exists_fraction {z : E} (h : ‖j z‖ ≤ 1) : ∃ a b : 𝓞 E, b ∉ (prime j).asIdeal ∧ z * b = a := by
  obtain ⟨a, b, eq | eq⟩ := (prime j).exists_primeCompl_mul_eq_or_mul_eq z
  · exact ⟨a, b, b.2, eq⟩
  refine ⟨b, a, fun lt => b.2 (mem_prime.2 ?_), eq⟩
  rw [RingOfIntegers.coe_eq_algebraMap, ← eq, map_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_right h (norm_nonneg _) lt

theorem apply_mem {z : E} (h : ‖j z‖ ≤ 1) : j z ∈ integers j := by
  obtain ⟨a, b, hb, eq⟩ := exists_fraction h
  obtain ⟨c, x, hx, one⟩ := (prime j).isMaximal.exists_inv hb
  have lim := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (mem_prime.1 hx)).const_sub 1).const_mul (j z)
  rw [sub_zero, mul_one] at lim
  refine mem_closure_of_tendsto lim (.of_forall fun n => ?_)
  obtain ⟨d, hd⟩ := (Dvd.intro_left c (eq_sub_of_add_eq one)).trans (one_sub_dvd_one_sub_pow x n)
  have : ((a * d : 𝓞 E) : E) = z * (1 - x ^ n : 𝓞 E) := by rw [hd]; push_cast; rw [← mul_assoc, eq]
  exact ⟨a * d, (congrArg j this).trans (by simp)⟩

theorem dvd_iff {x y : integers j} : x ∣ y ↔ ‖y.1‖ ≤ ‖x.1‖ := by
  refine ⟨fun ⟨c, eq⟩ => ?_, fun le => ?_⟩
  · rw [eq, Subring.coe_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one c)
  have field (x : integers j) : x.1 ∈ j.fieldRange.topologicalClosure :=
    closure_mono (by rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩) x.2
  have mem := (IsUltrametricDist.isOpen_closedBall (0 : PadicAlgCl ℓ) one_ne_zero).inter_closure (t := Set.range j)
    ⟨by rw [mem_closedBall_zero_iff, norm_div]; exact div_le_one_of_le₀ le (norm_nonneg _), div_mem (field y) (field x)⟩
  refine ⟨⟨y.1 / x.1, closure_minimal ?_ (isClosed_integers j) mem⟩, Subtype.ext ?_⟩
  · rintro _ ⟨le, z, rfl⟩
    exact apply_mem (mem_closedBall_zero_iff.1 le)
  · exact (mul_div_cancel_of_imp' fun zero => by simpa only [zero, norm_zero, norm_le_zero_iff] using le).symm

theorem isUnit_iff {x : integers j} : IsUnit x ↔ ‖x.1‖ = 1 := by
  rw [isUnit_iff_dvd_one, dvd_iff, Subring.coe_one, norm_one, (norm_le_one x).ge_iff_eq]

instance : ValuationRing (integers j) := ValuationRing.iff_dvd_total.2 ⟨fun x y => by simp only [dvd_iff, le_total]⟩

theorem exists_associated (x : integers j) : ∃ a, toIntegers j a ∣ x ∧ x ∣ toIntegers j a :=
  (exists_norm_eq x).imp fun a eq => by simp only [dvd_iff, coe_toIntegers, eq, le_refl, and_self]

instance : IsNoetherianRing (integers j) := by
  refine (isNoetherianRing_iff_ideal_fg _).2 fun I => ?_
  have : (I.comap (toIntegers j)).map (toIntegers j) = I := Ideal.map_comap_le.antisymm fun x hx => by
    obtain ⟨a, h, h'⟩ := exists_associated x
    exact Ideal.mem_of_dvd _ h (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 (I.mem_of_dvd h' hx)))
  rw [← this]
  exact Ideal.FG.map (IsNoetherian.noetherian _) _

instance : IsDiscreteValuationRing (integers j) where
  not_a_field' := (Submodule.ne_bot_iff _).2 ⟨ℓ, by simpa [isUnit_iff] using (norm_prime_lt ℓ).ne,
    Nat.cast_ne_zero.2 hℓ.out.ne_zero⟩

variable (j) in
structure IsGenerator (ϖ : 𝓞 E) : Prop where
  ne_zero : ϖ ≠ 0
  mem : ϖ ∈ (prime j).asIdeal
  isCoprime : ∀ b ∉ (prime j).asIdeal, IsCoprime ϖ b

variable {ϖ : 𝓞 E}

theorem IsGenerator.norm_pos (h : IsGenerator j ϖ) : 0 < ‖j ϖ‖ := by simpa using h.ne_zero

theorem IsGenerator.pow_dvd (h : IsGenerator j ϖ) {n : ℕ} {a : 𝓞 E} (le : ‖j a‖ ≤ ‖j ϖ‖ ^ n) : ϖ ^ n ∣ a := by
  obtain ⟨c, b, hb, eq⟩ := exists_fraction (j := j) (z := a / (ϖ : E) ^ n)
    (by rw [map_div₀, norm_div, map_pow, norm_pow]; exact div_le_one_of_le₀ le (by positivity))
  have : (ϖ : E) ≠ 0 := by simpa using h.ne_zero
  refine (h.isCoprime b hb).pow_left.dvd_of_dvd_mul_right ⟨c, RingOfIntegers.ext ?_⟩
  simp only [map_mul, map_pow, ← eq]
  field_simp

variable (j) in
theorem exists_isGenerator : ∃ ϖ, IsGenerator j ϖ := by
  have mem := mem_nonZeroDivisors_of_ne_zero (prime j).ne_bot
  obtain ⟨n, pos, one⟩ := (isOfFinOrder_of_finite (ClassGroup.mk0 ⟨_, mem⟩)).exists_pow_eq_one
  rw [← map_pow] at one
  obtain ⟨ϖ, eq : _ = Ideal.span {ϖ}⟩ := (ClassGroup.mk0_eq_one_iff (pow_mem mem n)).1 one
  refine ⟨ϖ, fun zero => pow_ne_zero n (prime j).ne_bot (eq.trans (by simpa)),
    Ideal.pow_le_self pos.ne' (eq ▸ Ideal.mem_span_singleton_self ϖ), fun b hb => ?_⟩
  obtain ⟨c, x, hx, one⟩ := (prime j).isMaximal.exists_inv hb
  exact (IsCoprime.pow_left (m := n) (x := x) ⟨1, c, by linear_combination one⟩).of_isCoprime_of_dvd_left
    (Ideal.mem_span_singleton.1 (eq ▸ Ideal.pow_mem_pow hx n))

open Units dirichletUnitTheorem in
variable (E) in
theorem exists_unit_near : ∃ C, ∀ t : InfinitePlace E → ℝ, ∑ w, t w = 0 →
    ∃ u : (𝓞 E)ˣ, ∀ w : InfinitePlace E, |w.mult * Real.log (w u) - t w| ≤ C := by
  classical
  let b := (basisUnitLattice E).ofZLatticeBasis ℝ (unitLattice E)
  refine ⟨∑ _w : {w : InfinitePlace E // w ≠ w₀}, ∑ i, ‖b i‖, fun t zero => ?_⟩
  obtain ⟨u, -, eq⟩ : (ZSpan.floor b fun w => t w).1 ∈ unitLattice E :=
    ((basisUnitLattice E).ofZLatticeBasis_span ℝ).le (ZSpan.floor b _).2
  obtain ⟨u, rfl⟩ := Additive.ofMul.surjective u
  have near (w : {w : InfinitePlace E // w ≠ w₀}) : |w.1.mult * Real.log (w.1 u) - t w| ≤ ∑ i, ‖b i‖ := by
    have := (norm_le_pi_norm _ w).trans (ZSpan.norm_fract_le b fun w => t w)
    rw [ZSpan.fract_apply, ← eq] at this
    rwa [abs_sub_comm]
  refine ⟨u, fun w => ?_⟩
  rcases eq_or_ne w w₀ with rfl | ne
  · have sum : ∑ w : InfinitePlace E, (w.mult * Real.log (w u) - t w) = 0 := by
      rw [Finset.sum_sub_distrib, zero, sum_mult_mul_log, sub_zero]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at sum
    rw [eq_neg_of_add_eq_zero_left sum, abs_neg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => near w)
  · exact (near ⟨w, ne⟩).trans (Finset.single_le_sum (f := fun _ : {w : InfinitePlace E // w ≠ w₀} => ∑ i, ‖b i‖)
      (fun _ _ => by positivity) (Finset.mem_univ ⟨w, ne⟩))

theorem log_card_quotient (ne : ϖ ≠ 0) :
    Real.log (Nat.card (𝓞 E ⧸ Ideal.span {ϖ})) = ∑ w : InfinitePlace E, w.mult * Real.log (w ϖ) := by
  simp only [← Real.log_pow]
  rw [← Real.log_prod fun w _ => by simp [ne], InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int,
    ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton]
  simp

variable (j) in
theorem exists_isGenerator_concentrated (v : InfinitePlace E) {c : ℝ} (hc : c < 1) :
    ∃ ϖ, IsGenerator j ϖ ∧ (∀ w : InfinitePlace E, 2 ≤ w ϖ) ∧
      c * Real.log (Nat.card (𝓞 E ⧸ Ideal.span {ϖ})) < v.mult * Real.log (v ϖ) := by
  classical
  obtain ⟨ϖ, h⟩ := exists_isGenerator j
  obtain ⟨C, hC⟩ := exists_unit_near E
  obtain ⟨L, hL⟩ : ∃ L, ∑ w : InfinitePlace E, w.mult * Real.log (w ϖ) = L := ⟨_, rfl⟩
  have pos : 0 < L := by
    have := Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {ϖ}) (by simpa using h.ne_zero)
    have : Nontrivial (𝓞 E ⧸ Ideal.span {ϖ}) := Ideal.Quotient.nontrivial_iff.2
      (ne_top_of_le_ne_top (prime j).isPrime.ne_top (by simpa using h.mem))
    rw [← hL, ← log_card_quotient h.ne_zero]
    exact Real.log_pos (mod_cast Finite.one_lt_card)
  obtain ⟨A, hA⟩ : ∃ A, ∑ w : InfinitePlace E, (C + w.mult * Real.log 2) = A := ⟨_, rfl⟩
  have top := tendsto_natCast_atTop_atTop.atTop_mul_const pos
  obtain ⟨n, npos, h₁, h₂⟩ := ((eventually_gt_atTop 0).and ((top.eventually_ge_atTop A).and
    ((top.const_mul_atTop (sub_pos.2 hc)).eventually_gt_atTop A))).exists
  obtain ⟨u, hu⟩ := hC (fun w => C + w.mult * Real.log 2 + (if w = v then n * L - A else 0) -
    n * (w.mult * Real.log (w ϖ))) (by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hA, ← Finset.mul_sum, hL]; simp)
  have ne : u * ϖ ^ n ≠ 0 := by simp [h.ne_zero]
  have log (w : InfinitePlace E) : w.mult * Real.log (w (u * ϖ ^ n : 𝓞 E)) =
      w.mult * Real.log (w u) + n * (w.mult * Real.log (w ϖ)) := by
    simp only [map_mul, map_pow]
    rw [Real.log_mul (by simp) (by simp [h.ne_zero]), Real.log_pow]
    ring
  refine ⟨u * ϖ ^ n, ⟨ne, Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ h.mem n npos),
    fun b hb => (isCoprime_mul_unit_left_left u.isUnit _ _).2 (h.isCoprime b hb).pow_left⟩, fun w => ?_, ?_⟩
  · rw [← Real.log_le_log_iff two_pos (InfinitePlace.pos_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 ne)),
      ← mul_le_mul_iff_right₀ (Nat.cast_pos.2 (InfinitePlace.mult_pos (w := w)) : (0 : ℝ) < _), log]
    have := (abs_le.1 (hu w)).1
    split_ifs at this <;> linarith
  · have := (abs_le.1 (hu v)).1
    rw [if_pos rfl] at this
    have : 0 ≤ v.mult * Real.log 2 := by positivity
    simp only [log_card_quotient ne, log, Finset.sum_add_distrib, Units.sum_mult_mul_log, ← Finset.mul_sum, hL]
    linarith

end FontaineMazurTheory.Character.Adic
