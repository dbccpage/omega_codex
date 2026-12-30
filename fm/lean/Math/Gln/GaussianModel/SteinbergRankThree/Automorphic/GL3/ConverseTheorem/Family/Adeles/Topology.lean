import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles.Basic

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField IsDedekindDomain MeasureTheory Filter Topology
open RingAux

variable {k : Type} [Field k] [NumberField k]
  {x y : Adele k} {q q' : ℕ} {v w : Place k}

theorem RingAux.local_norm_le_iff {a b : v.adicCompletion k} : ‖a‖ ≤ ‖b‖ ↔ Valued.v a ≤ Valued.v b := by
  rw [FinitePlace.norm_def, FinitePlace.norm_def, NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (e := Ideal.absNorm v.asIdeal) (mod_cast two_le_placeNorm₃ v)).le_iff_le

theorem RingAux.isClopen_val_le (v : Place k) {γ : WithZero (Multiplicative ℤ)} (h : γ ≠ 0) :
    IsClopen {a : v.adicCompletion k | Valued.v a ≤ γ} := by
  obtain ⟨b, rfl⟩ := v.valuedAdicCompletion_surjective k γ
  convert IsUltrametricDist.isClopen_closedBall (0 : v.adicCompletion k) (r := ‖b‖) (by simpa using h) using 1
  ext a
  rw [mem_closedBall_zero_iff]; exact local_norm_le_iff.symm

theorem RingAux.exists_local_sub_le {a : v.adicCompletion k} (h : Valued.v a ≤ 1) (l : ℕ) :
    ∃ b : 𝓞 k, Valued.v (a - (principal k b).2 v) ≤ WithZero.exp (-l : ℤ) := by
  obtain ⟨c, hc⟩ := (v.denseRange_algebraMap k).exists_mem_open
    ((isClopen_val_le v (WithZero.exp_ne_zero (a := (-l : ℤ)))).2.preimage (continuous_sub_left a)) ⟨a, by simp⟩
  replace hc : Valued.v (a - (principal k c).2 v) ≤ WithZero.exp (-l : ℤ) := hc
  have h1 : v.valuation k c ≤ 1 := by
    rw [← val_principal, ← sub_sub_cancel a ((principal k c).2 v)]
    exact Valued.v.map_sub_le h (hc.trans (WithZero.exp_le_exp (b := 0).2 (by omega)))
  obtain ⟨b, hb⟩ := v.exists_valuation_sub_lt_of_integer h1 (.mk0 (WithZero.exp (-l : ℤ)) WithZero.exp_ne_zero)
  rw [← val_principal] at hb
  exact ⟨b, by simpa using Valued.v.map_sub_le hc hb.le⟩

theorem exists_sub_divides (h : Divides v 0 x) (l : ℕ) : ∃ a : 𝓞 k, Divides v l (x - principal k a) :=
  exists_local_sub_le h l

theorem isCompact_localInt (v : Place k) : IsCompact {a : v.adicCompletion k | Valued.v a ≤ 1} := by
  refine TotallyBounded.isCompact_of_isClosed (Metric.totallyBounded_iff.2 fun ε hε => ?_) (isClopen_val_le v one_ne_zero).1
  obtain ⟨c, h0, hc⟩ : ∃ c : v.adicCompletion k, c ≠ 0 ∧ ‖c‖ < ε := by
    have : ‖(unif v).1.2 v‖ < 1 := by
      rw [norm_of_val_eq (val_unif v), zpow_neg_one]; exact inv_lt_one_of_one_lt₀ (mod_cast two_le_placeNorm₃ v)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε this
    exact ⟨_, pow_ne_zero n (Valued.v.ne_zero_iff.1 (val_idele_ne_zero (unif v) v)), by rwa [norm_pow]⟩
  obtain ⟨l, hl⟩ := exists_exp_neg_lt (Valued.v.ne_zero_iff.2 h0)
  have := Ideal.finiteQuotientOfFreeOfNeBot (v.asIdeal ^ l) (pow_ne_zero _ v.ne_bot)
  refine ⟨.range fun b : 𝓞 k ⧸ v.asIdeal ^ l => (principal k (b.out : 𝓞 k)).2 v, Set.finite_range _, fun a ha => ?_⟩
  obtain ⟨b, hb⟩ := exists_local_sub_le ha l
  refine Set.mem_biUnion ⟨Ideal.Quotient.mk _ b, rfl⟩ ?_
  rw [mem_ball_iff_norm]
  refine lt_of_le_of_lt (local_norm_le_iff.2 (le_trans ?_ hl.le)) hc
  simpa using Valued.v.map_sub_le hb
    (divides_principal_iff.2 (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk (v.asIdeal ^ l) b))))

theorem RingAux.continuous_fin_apply (v : Place k) : Continuous fun x : FiniteAdeleRing (𝓞 k) k => x v :=
  RestrictedProduct.continuous_eval v

@[fun_prop] theorem continuous_compAt (v : Place k) : Continuous fun x : Adele k => x.2 v :=
  (continuous_fin_apply v).comp continuous_snd

instance instT2SpaceFiniteAdeleRingRingOfIntegers : T2Space (FiniteAdeleRing (𝓞 k) k) :=
  .of_injective_continuous (f := fun x : FiniteAdeleRing (𝓞 k) k => ⇑x) DFunLike.coe_injective (continuous_pi continuous_fin_apply)

theorem RingAux.isOpenEmbedding_finInt : IsOpenEmbedding (Y := FiniteAdeleRing (𝓞 k) k)
    (RestrictedProduct.structureMap (fun v : Place k => v.adicCompletion k) (fun v => v.adicCompletionIntegers k) cofinite) :=
  RestrictedProduct.isOpenEmbedding_structureMap fun v => (isClopen_val_le v one_ne_zero).2

theorem isCompact_finInt : IsCompact {x : FiniteAdeleRing (𝓞 k) k | ∀ v, Valued.v (x v) ≤ 1} := by
  have (v : Place k) : CompactSpace (v.adicCompletionIntegers k : Set (v.adicCompletion k)) :=
    isCompact_iff_compactSpace.1 (isCompact_localInt v)
  convert isCompact_range (isOpenEmbedding_finInt (k := k)).continuous using 1
  exact Set.ext fun x => ⟨fun h => ⟨fun v => ⟨x v, h v⟩, rfl⟩, by rintro ⟨y, rfl⟩ v; exact (y v).2⟩

theorem isOpen_finInt : IsOpen {x : FiniteAdeleRing (𝓞 k) k | ∀ v, Valued.v (x v) ≤ 1} :=
  RestrictedProduct.isOpen_forall_mem fun v => (isClopen_val_le v one_ne_zero).2

instance instLocallyCompactSpaceFiniteAdeleRingRingOfIntegers : LocallyCompactSpace (FiniteAdeleRing (𝓞 k) k) :=
  isCompact_finInt.locallyCompactSpace_of_mem_nhds_of_addGroup (isOpen_finInt.mem_nhds (x := 0) (isInt_zero (k := k)))

theorem isClopen_isInt : IsClopen {x : Adele k | IsInt x} :=
  IsClopen.preimage ⟨isCompact_finInt.isClosed, isOpen_finInt⟩ continuous_snd

theorem isClopen_isMul (hq : q ≠ 0) : IsClopen {x : Adele k | IsMul q x} := by
  convert (isClopen_isInt (k := k)).preimage (f := (principal k (q : k)⁻¹ * ·)) (by fun_prop) using 1
  ext x
  change IsMul q x ↔ IsInt _
  rw [← isMul_one_iff, ← isMul_natCast_mul_iff (q' := 1) hq, ← mul_assoc, natCast_mul_principal_inv hq, one_mul, mul_one]

theorem isClopen_divides (v : Place k) (l : ℕ) : IsClopen {x : Adele k | Divides v l x} :=
  (isClopen_val_le v WithZero.exp_ne_zero).preimage (continuous_compAt v)

theorem isClopen_val_eq (v : Place k) (l : ℤ) : IsClopen {x : Adele k | Valued.v (x.2 v) = WithZero.exp l} := by
  convert ((isClopen_val_le v (WithZero.exp_ne_zero (a := l))).inter
    (isClopen_val_le v (WithZero.exp_ne_zero (a := l - 1))).compl).preimage (continuous_compAt v) using 1
  ext x
  change Valued.v (x.2 v) = _ ↔ Valued.v (x.2 v) ≤ _ ∧ ¬Valued.v (x.2 v) ≤ _
  by_cases h : Valued.v (x.2 v) = 0
  · rw [h]; exact iff_of_false WithZero.exp_ne_zero.symm fun h => h.2 zero_le
  · rw [← WithZero.exp_log h]; simp only [WithZero.exp_le_exp, WithZero.exp_inj]; omega

theorem isCompact_box (R : ℝ) : IsCompact {x : Adele k | IsInt x ∧ ‖x.1‖ ≤ R} := by
  convert (isCompact_closedBall (0 : ℂ) R).prod (isCompact_finInt (k := k)) using 1
  ext x; simp [IsInt, and_comm]

theorem RingAux.exists_isMul_subset {s : Set (FiniteAdeleRing (𝓞 k) k)} (h : s ∈ 𝓝 0) :
    ∃ q : ℕ, q ≠ 0 ∧ ∀ x : Adele k, IsMul q x → x.2 ∈ s := by
  have c (q : ℕ+) : IsClosed {x : FiniteAdeleRing (𝓞 k) k | IsMul q (0, x)} :=
    (isClopen_isMul (k := k) q.ne_zero).1.preimage (f := Prod.mk (0 : ℂ)) (by fun_prop)
  obtain ⟨q, hq⟩ := exists_subset_nhds_of_isCompact' (U := s) (V := fun q : ℕ+ => {x | IsMul q (0, x)})
    (fun a b => ⟨a * b, fun x h => IsMul.of_dvd h (by simp), fun x h => IsMul.of_dvd h (by simp)⟩)
    (fun q => isCompact_finInt.of_isClosed_subset (c q) fun x h => IsMul.isInt (q := q) (x := (0, x)) h) c <| mem_nhdsSet_iff_forall.2 fun x hx => by
      rwa [show x = 0 from snd_eq_zero_of_isMul (x := (0, x)) fun q hq => Set.mem_iInter.1 hx ⟨q, Nat.pos_of_ne_zero hq⟩]
  exact ⟨q, q.ne_zero, fun x h => hq h⟩

theorem exists_box_subset {s : Set (Adele k)} (h : s ∈ 𝓝 0) :
    ∃ (q : ℕ) (ε : ℝ), q ≠ 0 ∧ 0 < ε ∧ ∀ x : Adele k, IsMul q x → ‖x.1‖ < ε → x ∈ s := by
  obtain ⟨a, ha, b, hb, h⟩ := mem_nhds_prod_iff.1 h
  obtain ⟨q, hq, H⟩ := exists_isMul_subset hb
  obtain ⟨ε, hε, H'⟩ := Metric.mem_nhds_iff.1 ha
  exact ⟨q, ε, hq, hε, fun x h1 h2 => h ⟨H' (by simpa), H x h1⟩⟩

theorem exists_box_superset {s : Set (Adele k)} (h : IsCompact s) :
    ∃ (q : ℕ) (R : ℝ), q ≠ 0 ∧ ∀ x ∈ s, IsInt ((q : Adele k) * x) ∧ ‖x.1‖ ≤ R := by
  obtain ⟨R, hR⟩ := h.exists_bound_of_continuousOn (f := Prod.fst) continuous_fst.continuousOn
  have m (a b : ℕ+) (x : Adele k) (h : IsInt (((b : ℕ) : Adele k) * x)) : IsInt ((((a * b : ℕ+) : ℕ) : Adele k) * x) := by
    simpa [mul_assoc] using (isInt_natCast a).mul h
  obtain ⟨q, hq⟩ := h.elim_directed_cover (fun q : ℕ+ => {x | IsInt (((q : ℕ) : Adele k) * x)})
    (fun q => isClopen_isInt.2.preimage (f := (((q : ℕ) : Adele k) * ·)) (by fun_prop))
    (fun x _ => let ⟨q, hq, h⟩ := exists_isInt_natCast_mul x; Set.mem_iUnion.2 ⟨⟨q, Nat.pos_of_ne_zero hq⟩, h⟩)
    fun a b => ⟨a * b, mul_comm b a ▸ m b a, m a b⟩
  exact ⟨q, R, q.ne_zero, fun x h => ⟨hq h, hR x h⟩⟩

theorem RingAux.singleAt_add (a b : v.adicCompletion k) : singleAt v (a + b) = singleAt v a + singleAt v b :=
  adele_ext (by simp) fun w => by rcases eq_or_ne w v with rfl | h <;> simp [*]

theorem RingAux.isMul_singleAt_iff {a : v.adicCompletion k} : IsMul q (singleAt v a) ↔ Valued.v a ≤ Valued.v ((q : Adele k).2 v) := by
  refine ⟨fun h => by simpa using h v, fun h w => ?_⟩
  rcases eq_or_ne w v with rfl | hw
  · rwa [singleAt_self]
  · simp [hw]

@[fun_prop] theorem continuous_singleAt (v : Place k) : Continuous (singleAt v) := by
  have : Tendsto (singleAt v) (𝓝 0) (𝓝 0) := fun s hs => by
    obtain ⟨q, ε, hq, hε, h⟩ := exists_box_subset hs
    rw [mem_map]
    filter_upwards [(isClopen_val_le v (val_natCast_ne_zero hq v)).2.mem_nhds (x := 0) (by simp)] with a ha
    exact h (singleAt v a) (isMul_singleAt_iff.2 ha) (by simpa)
  exact continuous_of_tendsto_nhds_zero (AddMonoidHom.mk' (singleAt v) singleAt_add) this

theorem continuous_finNorm : Continuous fun t : (Adele k)ˣ => ‖t.1.2‖ := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_)
  have key (a b : (Adele k)ˣ) (h : IsInt (a * b⁻¹).1) : ‖a.1.2‖ ≤ ‖b.1.2‖ := by
    have := h.finNorm_le
    rwa [Units.val_mul, Prod.snd_mul, finNorm_mul, finNorm_inv, mul_inv_le_iff₀ (finNorm_pos b), one_mul] at this
  have o := (isClopen_isInt (k := k)).2.preimage Units.continuous_val
  filter_upwards [(o.preimage (f := (· * t⁻¹)) (by fun_prop)).mem_nhds (x := t) (by simp),
    (o.preimage (f := (t * ·⁻¹)) (by fun_prop)).mem_nhds (x := t) (by simp)] with a h h'
  exact (key _ _ h).antisymm (key _ _ h')

theorem continuous_ideleNorm : Continuous fun t : (Adele k)ˣ => ideleNorm t.1 :=
  (Units.continuous_val.fst.norm.pow 2).mul continuous_finNorm

theorem IsInt.exists_sub_isMul (h : IsInt x) (hq : q ≠ 0) : ∃ a : 𝓞 k, IsMul q (x - principal k a) := by
  choose l hl using fun v : Place k => exists_exp_neg_lt (val_natCast_ne_zero hq v)
  choose b hb using fun v => exists_local_sub_le (h v) (l v)
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := (finite_below_dvd k hq).toFinset)
    (fun v => v.asIdeal) l (fun v _ => v.prime) (fun v _ w _ h e => h (HeightOneSpectrum.ext e)) fun v => b v
  refine ⟨a, fun v => ?_⟩
  by_cases hv : below v ∣ q
  · refine le_trans ?_ (hl v).le
    simpa using Valued.v.map_sub_le (hb v) (divides_principal_iff.2 (ha v (by simpa)))
  · rw [val_natCast_eq_one_iff.2 hv]; exact h.sub (isInt_principal a) v

theorem exists_sub_isMul (hq : q ≠ 0) (x : Adele k) : ∃ a : k, IsMul q (x - principal k a) := by
  obtain ⟨d, hd, h⟩ := exists_isInt_natCast_mul x
  obtain ⟨a, ha⟩ := h.exists_sub_isMul (mul_ne_zero hd hq)
  refine ⟨(d : k)⁻¹ * a, ?_⟩
  rwa [← isMul_natCast_mul_iff hd, mul_sub, map_mul, ← mul_assoc, natCast_mul_principal_inv hd, one_mul]

theorem RingAux.fin_nhds_basis (x : Adele k) : (𝓝 x.2).HasBasis (fun q : ℕ => q ≠ 0) fun q => {y | IsMul q (x - (0, y))} := by
  refine ⟨fun s => ⟨fun h => ?_, fun ⟨q, hq, h⟩ => mem_of_superset ?_ h⟩⟩
  · obtain ⟨q, hq, H⟩ := exists_isMul_subset ((continuous_sub_left x.2).tendsto' 0 x.2 (sub_zero _) h)
    exact ⟨q, hq, fun y hy => by simpa using H _ hy⟩
  · exact ((isClopen_isMul hq).2.preimage (f := fun y => x - (0, y)) (by fun_prop)).mem_nhds fun v => by simp

variable (k) in
theorem countable_field : Countable k := (Module.finBasis ℚ k).equivFun.injective.countable

instance countable_place : Countable (Place k) :=
  Set.countable_univ_iff.1 ((Set.countable_iUnion fun p => (Weights.Field.finite_below k p).countable).mono
    fun v _ => Set.mem_iUnion_of_mem (below v) (by rfl))

instance instSecondCountableTopologyFiniteAdeleRingRingOfIntegers : SecondCountableTopology (FiniteAdeleRing (𝓞 k) k) := by
  have := countable_field k
  refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).secondCountableTopology
    (Set.countable_range fun i : ℕ+ × k => {y : FiniteAdeleRing (𝓞 k) k | IsMul i.1 ((0, y) - principal k i.2)})
  · rintro _ ⟨i, rfl⟩
    exact (isClopen_isMul i.1.ne_zero).2.preimage (f := fun y => (0, y) - principal k i.2) (by fun_prop)
  · intro x s hx hs
    obtain ⟨q, hq, h⟩ := (fin_nhds_basis (0, x)).mem_iff.1 (hs.mem_nhds hx)
    obtain ⟨a, ha⟩ := exists_sub_isMul hq (0, x)
    refine ⟨_, ⟨(⟨q, Nat.pos_of_ne_zero hq⟩, a), rfl⟩, ha, fun y hy => h ?_⟩
    have := ha.sub hy
    rwa [sub_sub_sub_cancel_right] at this

theorem RingAux.volume_fin_spec : (volume : Measure (FiniteAdeleRing (𝓞 k) k)).IsAddHaarMeasure ∧
    volume {x : FiniteAdeleRing (𝓞 k) k | ∀ v, Valued.v (x v) ≤ 1} = 1 :=
  let K : TopologicalSpace.PositiveCompacts (FiniteAdeleRing (𝓞 k) k) :=
    ⟨⟨_, isCompact_finInt⟩, 0, mem_interior_iff_mem_nhds.2 (isOpen_finInt.mem_nhds (isInt_zero (k := k)))⟩
  Classical.epsilon_spec (p := fun μ : Measure (FiniteAdeleRing (𝓞 k) k) => μ.IsAddHaarMeasure ∧ μ {x | ∀ v, Valued.v (x v) ≤ 1} = 1)
    ⟨Measure.addHaarMeasure K, inferInstance, Measure.addHaarMeasure_self⟩

instance instIsAddHaarMeasureFiniteAdeleRingRingOfIntegersVolume : (volume : Measure (FiniteAdeleRing (𝓞 k) k)).IsAddHaarMeasure := volume_fin_spec.1

instance isAddHaarMeasure_adele : (volume : Measure (Adele k)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _

instance RingInst.borelSpace_adele : BorelSpace (Adele k) := inferInstance
instance RingInst.sigmaFinite_adele : SigmaFinite (volume : Measure (Adele k)) := inferInstance
instance RingInst.measurableAdd_adele : MeasurableAdd (Adele k) := inferInstance

theorem volume_finInt : volume {x : FiniteAdeleRing (𝓞 k) k | ∀ v, Valued.v (x v) ≤ 1} = 1 := volume_fin_spec.2

variable (k) in
theorem exists_class_bound : ∃ q : ℕ, q ≠ 0 ∧ ∀ t : (Adele k)ˣ, ∃ a : k, a ≠ 0 ∧
    IsInt (principal k a * t.1) ∧ IsInt ((q : Adele k) * (principal k a⁻¹ * t⁻¹.1)) := by
  choose J hJ using ClassGroup.mk0_surjective (R := 𝓞 k)
  obtain ⟨q, hq, hqJ⟩ : ∃ q : ℕ, q ≠ 0 ∧ ∀ c, (q : 𝓞 k) ∈ (J c).1 :=
    ⟨∏ c, Ideal.absNorm (J c).1, Finset.prod_ne_zero_iff.2 fun c _ => Ideal.absNorm_ne_zero_of_nonZeroDivisors _,
      fun c => Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem _ (Finset.mem_univ c))) (Ideal.absNorm_mem _)⟩
  refine ⟨q, hq, fun t => ?_⟩
  obtain ⟨d, hd, ht⟩ := exists_isInt_natCast_mul t.1
  set u := principal k (d : k)⁻¹ * t⁻¹.1 with hu
  have tu : d * t.1 * u = 1 := by rw [mul_mul_mul_comm, natCast_mul_principal_inv hd]; simp
  let I : Ideal (𝓞 k) :=
    { carrier := {i | IsInt (principal k i * u)}
      zero_mem' := by simp
      add_mem' := fun h h' => by simpa [add_mul] using IsInt.add h h'
      smul_mem' := fun c i h => by simpa [mul_assoc] using (isInt_principal c).mul h }
  obtain ⟨n, hn, hnu⟩ := exists_isInt_natCast_mul u
  have hI : I ∈ nonZeroDivisors (Ideal (𝓞 k)) := mem_nonZeroDivisors_of_ne_zero
    ((Submodule.ne_bot_iff _).2 ⟨n, by rwa [natCast_eq_principal] at hnu, by simpa⟩)
  obtain ⟨b, hb, e⟩ := ClassGroup.mk0_eq_mk0_inv_iff.1 (hJ (ClassGroup.mk0 ⟨I, hI⟩)⁻¹)
  have hb' : (b : k) ≠ 0 := by simpa using hb
  have hbI : b ∈ I := (Ideal.mul_le_inf (e ▸ Ideal.mem_span_singleton_self b)).2
  have key (i) (hi : i ∈ I) : IsInt (principal k (q / b) * principal k i) := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (e ▸ Ideal.mul_mem_mul (hqJ _) hi)
    rw [← map_mul]
    refine isInt_principal_iff.2 ⟨c, ?_⟩
    have : (q : k) * i = b * c := by simpa using congr(($hc : k))
    field_simp; linear_combination -this
  refine ⟨q / b * d, by simp [hq, hd, hb], ?_, ?_⟩
  · obtain ⟨i, hi⟩ := ht.exists_sub_isMul hn
    obtain ⟨y, hy, e⟩ := (isMul_iff_exists hn).1 hi
    have : IsInt (principal k i * u) := by
      convert isInt_one.sub (hnu.mul hy) using 1; linear_combination tu - u * e
    convert (key i this).add ((key n (by rwa [natCast_eq_principal] at hnu)).mul hy) using 1
    rw [← natCast_eq_principal, map_mul, map_natCast]; linear_combination principal k (q / b) * e
  · convert (show IsInt _ from hbI) using 1
    rw [hu, ← mul_assoc, ← mul_assoc, ← map_natCast (principal k), ← map_mul, ← map_mul]
    congr 2; field_simp

end AutomorphicGLn.Family
