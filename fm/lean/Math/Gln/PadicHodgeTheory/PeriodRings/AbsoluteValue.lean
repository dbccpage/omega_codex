import Gln.PadicHodgeTheory.PeriodRings.FontaineTheta

open WittVector
noncomputable section
namespace PeriodRingTheory

variable (p : ℕ) [Fact p.Prime] (O K : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "Ω" => AlgebraicClosure K

open IsDiscreteValuationRing in
def avK : AbsoluteValue K ℝ := (maximalIdeal O).adicAbv (b := 2) one_lt_two

omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [CharZero K] in
theorem discreteAbsoluteValue_le_two_zpow_iff {x : K} {n : ℤ} : avK O K x ≤ 2 ^ n ↔
    (IsDiscreteValuationRing.maximalIdeal O).valuation K x ≤ WithZero.exp n := by
  rw [← (WithZeroMulInt.toNNReal_strictMono one_lt_two).le_iff_le,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, ← NNReal.coe_le_coe]
  exact Iff.rfl

omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [CharZero K] in
theorem discreteAbsoluteValue_le_one_iff {x : K} : avK O K x ≤ 1 ↔ ∃ a, algebraMap O K a = x := by
  rw [← zpow_zero 2, discreteAbsoluteValue_le_two_zpow_iff]
  refine ⟨IsDiscreteValuationRing.exists_lift_of_le_one, ?_⟩
  rintro ⟨a, rfl⟩
  exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ a

omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [CharZero K] in
theorem discreteAbsoluteValue_le_pow_iff {a : O} {n : ℕ} :
    avK O K (algebraMap O K a) ≤ (1 / 2) ^ n ↔ a ∈ IsLocalRing.maximalIdeal O ^ n := by
  rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg, discreteAbsoluteValue_le_two_zpow_iff,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem]
  rfl

omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [CharZero K] in
theorem exists_discreteAbsoluteValue_eq_zpow {x : K} (h : x ≠ 0) : ∃ n : ℤ, avK O K x = 2 ^ n :=
  ⟨_, congrArg NNReal.toReal (WithZeroMulInt.toNNReal_neg_apply two_ne_zero (by simpa using h))⟩

@[instance_reducible]
def discreteNormedField : NontriviallyNormedField K :=
  @NontriviallyNormedField.ofNormNeOne K (avK O K).toNormedField <| by
    obtain ⟨a, ha, h0⟩ := (IsLocalRing.maximalIdeal O).ne_bot_iff.1
      (IsDiscreteValuationRing.not_a_field O)
    refine ⟨algebraMap O K a, by simpa using h0, ne_of_lt ?_⟩
    exact ((discreteAbsoluteValue_le_pow_iff O K (n := 1)).2 (by simpa)).trans_lt (by norm_num)

theorem ultraK : letI := discreteNormedField O K; IsUltrametricDist K :=
  letI := discreteNormedField O K
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (IsDedekindDomain.HeightOneSpectrum.isNonarchimedean_adicAbv _ _)

theorem completeK : letI := discreteNormedField O K; CompleteSpace K := by
  letI := discreteNormedField O K
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2) ^ n)
    (fun n => by positivity) fun u hu => ?_
  have hn : ∀ x : K, ‖x‖ = avK O K x := fun _ => rfl
  simp only [dist_eq_norm, hn] at hu
  choose a ha using fun n => (discreteAbsoluteValue_le_one_iff O K).1 ((hu 0 n 0 n.zero_le le_rfl).le.trans_eq (pow_zero _))
  obtain ⟨l, hl⟩ := IsPrecomplete.prec (I := IsLocalRing.maximalIdeal O) (M := O) inferInstance
    (f := a) fun {m n} h => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← discreteAbsoluteValue_le_pow_iff O K, map_sub, ha, ha,
        sub_sub_sub_cancel_right]
      exact (hu m m n le_rfl h).le
  refine ⟨algebraMap O K l + u 0, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num))
  have := hl n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← discreteAbsoluteValue_le_pow_iff O K, map_sub, ha] at this
  rwa [hn, ← sub_sub, sub_right_comm]

def av : AbsoluteValue Ω ℝ :=
  letI := discreteNormedField O K
  haveI := ultraK O K
  haveI := completeK O K
  letI := spectralNorm.normedField K Ω
  NormedField.toAbsoluteValue Ω

theorem absoluteValue_algebraicClosure_eq (x : Ω) : letI := discreteNormedField O K; av O K x = spectralNorm K Ω x := rfl

theorem absValue_le_one_iff_isIntegral {x : Ω} : av O K x ≤ 1 ↔ IsIntegral O x := by
  letI := discreteNormedField O K
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  rw [absoluteValue_algebraicClosure_eq, spectralNorm, spectralValue_le_one_iff (minpoly.monic hx)]
  constructor
  · intro h
    obtain ⟨f, hf, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap O K) _).2
        fun n => (discreteAbsoluteValue_le_one_iff O K).1 (h n)) (minpoly.monic hx)
    refine ⟨f, hm, ?_⟩
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap K, hf, minpoly.aeval]
  · intro h n
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K h, Polynomial.coeff_map]
    exact (discreteAbsoluteValue_le_one_iff O K).2 ⟨_, rfl⟩

theorem absValue_galois_apply (g : GalK K) (x : Ω) : av O K (g x) = av O K x :=
  letI := discreteNormedField O K
  (spectralNorm_eq_of_equiv g x).symm

def CompletedAlgebraicClosure : Type := (av O K).Completion

instance : NormedField (CompletedAlgebraicClosure O K) := inferInstanceAs (NormedField (av O K).Completion)
instance : CompleteSpace (CompletedAlgebraicClosure O K) := inferInstanceAs (CompleteSpace (av O K).Completion)

def toC : Ω →+* CompletedAlgebraicClosure O K :=
  (UniformSpace.Completion.coeRingHom (α := WithAbs (av O K))).comp
    (WithAbs.equiv (av O K)).symm.toRingHom

theorem norm_toC (x : Ω) : ‖toC O K x‖ = av O K x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs (av O K) x)

theorem denseRange_toCompletion : DenseRange (toC O K) :=
  (UniformSpace.Completion.denseRange_coe (α := WithAbs (av O K))).comp
    (WithAbs.equiv (av O K)).symm.surjective.denseRange (UniformSpace.Completion.continuous_coe _)

instance : Algebra (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K) := ((toC O K).comp (integralClosure O Ω).val).toAlgebra
instance : CharZero (CompletedAlgebraicClosure O K) := (toC O K).charZero_iff (toC O K).injective |>.1 inferInstance

instance : IsUltrametricDist (CompletedAlgebraicClosure O K) := by
  letI := discreteNormedField O K
  haveI := ultraK O K
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  refine (denseRange_toCompletion O K).induction_on₂ (p := fun x y => ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (isClosed_le (by fun_prop) (by fun_prop)) (fun a b => ?_) x y
  simp only [← map_add, norm_toC, absoluteValue_algebraicClosure_eq]
  exact isNonarchimedean_spectralNorm a b

theorem norm_toCompletion_algebraMap (x : K) : ‖toC O K (algebraMap K Ω x)‖ = avK O K x := by
  letI := discreteNormedField O K
  rw [norm_toC, absoluteValue_algebraicClosure_eq]
  exact spectralNorm_extends x

instance : IsAlgClosed (CompletedAlgebraicClosure O K) := by
  obtain ⟨x, hx⟩ := (discreteNormedField O K).non_trivial
  letI : NontriviallyNormedField (CompletedAlgebraicClosure O K) := ⟨⟨_, hx.trans_eq (norm_toCompletion_algebraMap O K x).symm⟩⟩
  letI := (toC O K).toAlgebra
  exact IsAlgClosed.of_denseRange (denseRange_toCompletion O K)

theorem exists_galoisAction_completion : ∃ a : GalK K →* (CompletedAlgebraicClosure O K ≃+* CompletedAlgebraicClosure O K),
    (∀ g x, a g (toC O K x) = toC O K (g x)) ∧ ∀ g c, ‖a g c‖ = ‖c‖ := by
  have iso (g : GalK K) : Isometry (WithAbs.congr (av O K) (av O K) g.toRingEquiv) :=
    AddMonoidHomClass.isometry_of_norm _ fun x => absValue_galois_apply O K g x.ofAbs
  let a (g : GalK K) : CompletedAlgebraicClosure O K ≃+* CompletedAlgebraicClosure O K :=
    UniformSpace.Completion.mapRingEquiv _ (iso g).continuous (iso g⁻¹).continuous
  have hc (g) : Continuous (a g) := UniformSpace.Completion.continuous_map
  have ha (g x) : a g (toC O K x) = toC O K (g x) :=
    UniformSpace.Completion.mapRingHom_coe (iso g).continuous _
  refine ⟨MonoidHom.mk' a fun g h => RingEquiv.ext fun c => ?_, ha, fun g c => ?_⟩
  · refine (denseRange_toCompletion O K).induction_on (p := fun c => a (g * h) c = a g (a h c)) c
      (isClosed_eq (hc _) ((hc _).comp (hc _))) fun x => ?_
    simp only [ha, AlgEquiv.mul_apply]
  · refine (denseRange_toCompletion O K).induction_on (p := fun c => ‖a g c‖ = ‖c‖) c
      (isClosed_eq (hc _).norm continuous_norm) fun x => ?_
    simp only [ha, norm_toC, absValue_galois_apply]

instance : MulSemiringAction (GalK K) (CompletedAlgebraicClosure O K) :=
  MulSemiringAction.compHom _ (exists_galoisAction_completion O K).choose

variable {O K}

theorem smul_toCompletion (g : GalK K) (x : Ω) : g • toC O K x = toC O K (g x) :=
  (exists_galoisAction_completion O K).choose_spec.1 g x

theorem norm_gal (g : GalK K) (c : CompletedAlgebraicClosure O K) : ‖g • c‖ = ‖c‖ := (exists_galoisAction_completion O K).choose_spec.2 g c

theorem norm_toCompletion_le_one_iff {x : Ω} : ‖toC O K x‖ ≤ 1 ↔ IsIntegral O x := by
  rw [norm_toC, absValue_le_one_iff_isIntegral]

theorem norm_sub_le_max {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] (x y : E) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem exists_toCompletion_near (c : CompletedAlgebraicClosure O K) {ε : ℝ} (h : 0 < ε) : ∃ x, ‖c - toC O K x‖ < ε := by
  simpa only [dist_eq_norm] using (denseRange_toCompletion O K).exists_dist_lt c h

theorem exists_algClosureIntegers_near {c : CompletedAlgebraicClosure O K} (hc : ‖c‖ ≤ 1) {ε : ℝ} (h : 0 < ε) :
    ∃ x : AlgClosureIntegers O K, ‖c - toC O K x‖ < ε := by
  obtain ⟨x, hx⟩ := exists_toCompletion_near c (lt_min h one_pos)
  refine ⟨⟨x, norm_toCompletion_le_one_iff.1 ?_⟩, hx.trans_le (min_le_left _ _)⟩
  rw [← sub_sub_cancel c (toC O K x)]
  exact (norm_sub_le_max _ _).trans
    (max_le hc (hx.le.trans (min_le_right _ _)))

theorem algClosureIntegers_dvd {x y : AlgClosureIntegers O K} (h : ‖toC O K x‖ ≤ ‖toC O K y‖) : y ∣ x := by
  by_cases hy : (y : Ω) = 0
  · rw [hy, map_zero, norm_zero, norm_le_zero_iff, map_eq_zero, Subalgebra.coe_eq_zero] at h
    simp [h]
  · refine ⟨⟨x / y, norm_toCompletion_le_one_iff.1 ?_⟩, Subtype.ext (mul_div_cancel₀ _ hy).symm⟩
    rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ h (norm_nonneg _)

theorem isUnit_algClosureIntegers {x : AlgClosureIntegers O K} : IsUnit x ↔ ‖toC O K x‖ = 1 := by
  refine ⟨fun h => ?_, fun h => isUnit_of_dvd_one (algClosureIntegers_dvd (by simp [h]))⟩
  obtain ⟨y, hy⟩ := h.exists_right_inv
  have h1 : ‖toC O K x‖ * ‖toC O K y‖ = 1 := by
    rw [← norm_mul, ← map_mul, ← Subalgebra.coe_mul, hy]
    simp
  nlinarith [norm_toCompletion_le_one_iff.2 x.2, norm_toCompletion_le_one_iff.2 y.2, norm_nonneg (toC O K x),
    norm_nonneg (toC O K y)]

theorem not_isUnit_algClosureIntegers {x : AlgClosureIntegers O K} : ¬ IsUnit x ↔ ‖toC O K x‖ < 1 := by
  rw [isUnit_algClosureIntegers, (norm_toCompletion_le_one_iff.2 x.2).lt_iff_ne]

theorem isC : IsC p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K) where
  norm_p := by simpa using not_isUnit_algClosureIntegers.1 (Fact.out : ¬ IsUnit (p : AlgClosureIntegers O K))
  le_one x := norm_toCompletion_le_one_iff.2 x.2
  dvd _ _ := algClosureIntegers_dvd
  dense _ hc _ := exists_algClosureIntegers_near hc

instance : IsC p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K) := isC p

instance : IsAct (GalK K) (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K) := ⟨fun g x => smul_toCompletion g x, norm_gal⟩

theorem isLocalRing_algClosureIntegers : IsLocalRing (AlgClosureIntegers O K) := by
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  rw [mem_nonunits_iff, not_isUnit_algClosureIntegers] at *
  rw [Subalgebra.coe_add, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)

theorem exists_eq_of_near (L : IntermediateField K Ω) [FiniteDimensional K L] {c : CompletedAlgebraicClosure O K}
    (h : ∀ ε > 0, ∃ y ∈ L, ‖c - toC O K y‖ < ε) : ∃ y ∈ L, c = toC O K y := by
  letI := discreteNormedField O K
  haveI := completeK O K
  letI := ((toC O K).comp (algebraMap K Ω)).toAlgebra
  letI : NormedSpace K (CompletedAlgebraicClosure O K) :=
    ⟨fun a x => ((norm_mul _ x).trans (congrArg (· * ‖x‖) (norm_toCompletion_algebraMap O K a))).le⟩
  let f : Ω →ₐ[K] CompletedAlgebraicClosure O K := { toC O K with commutes' := fun _ => rfl }
  have hL := (LinearMap.range (f.comp L.val).toLinearMap).closed_of_finiteDimensional
  obtain ⟨y, hy⟩ := hL.closure_subset (a := c) (Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨y, hy, hc⟩ := h ε hε
    exact ⟨_, ⟨⟨y, hy⟩, rfl⟩, by rwa [dist_eq_norm]⟩)
  exact ⟨y, y.2, hy.symm⟩

theorem exists_norm_zpow (L : IntermediateField K Ω) [FiniteDimensional K L] :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x ∈ L, x ≠ 0 → ∃ n : ℤ, ‖toC O K x‖ = r ^ n := by
  letI := discreteNormedField O K
  haveI := ultraK O K
  haveI := completeK O K
  have hN : (0 : ℝ) < (Module.finrank K L).factorial := by positivity
  refine ⟨2 ^ (-((Module.finrank K L).factorial : ℝ)⁻¹), by positivity,
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 (inv_pos.2 hN)), fun x hx h0 => ?_⟩
  have hi : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hd := minpoly.natDegree_pos hi
  obtain ⟨n, hn⟩ := exists_discreteAbsoluteValue_eq_zpow O K (minpoly.coeff_zero_ne_zero hi h0)
  have hle : (minpoly K x).natDegree ≤ Module.finrank K L :=
    (congrArg _ (IntermediateField.minpoly_eq (⟨x, hx⟩ : L))).symm.trans_le
      (minpoly.natDegree_le _)
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hd hle
  refine ⟨-(n * m), ?_⟩
  rw [norm_toC, absoluteValue_algebraicClosure_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow]
  change avK O K _ ^ _ = _
  rw [hm] at hN
  rw [hn, hm, ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul two_pos.le,
    ← Real.rpow_mul two_pos.le]
  congr 1
  have hm0 : (m : ℝ) ≠ 0 := fun h => by simp [h] at hN
  push_cast
  field_simp

variable (O K) in
def inertia : Subgroup (GalK K) where
  carrier := {g | ∀ c : CompletedAlgebraicClosure O K, ‖c‖ ≤ 1 → ‖g • c - c‖ < 1}
  one_mem' := by simp
  mul_mem' {g h} hg hh c hc := by
    rw [mul_smul, ← sub_add_sub_cancel _ (h • c)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (hg _ (by rwa [norm_gal])) (hh c hc))
  inv_mem' {g} hg c hc := by
    rw [← norm_gal g, smul_sub, smul_inv_smul, norm_sub_rev]
    exact hg c hc

theorem mem_inertia {g : GalK K} :
    g ∈ inertia O K ↔ ∀ x : AlgClosureIntegers O K, ¬ IsUnit (g • x - x) := by
  have key (x : AlgClosureIntegers O K) : ¬ IsUnit (g • x - x) ↔ ‖g • toC O K x - toC O K x‖ < 1 := by
    rw [not_isUnit_algClosureIntegers, smul_toCompletion, ← map_sub]
    rfl
  simp only [key]
  refine ⟨fun h x => h _ (norm_toCompletion_le_one_iff.2 x.2), fun h c hc => ?_⟩
  obtain ⟨x, hx⟩ := exists_algClosureIntegers_near hc one_pos
  have e : g • c - c = g • (c - toC O K x) - (c - toC O K x) + (g • toC O K x - toC O K x) := by
    rw [smul_sub]
    ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (h x))
  exact (norm_sub_le_max _ _).trans_lt (max_lt (by rwa [norm_gal]) hx)

end PeriodRingTheory
