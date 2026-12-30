import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField IsDedekindDomain Filter Topology Asymptotics

namespace BPlaces
variable {K : Type} [Field K] [NumberField K]

theorem two_le (v : Place K) : 2 ≤ norm v := by
  have h0 : norm v ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : norm v ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem finite_le (x : ℕ) : {v : Place K | norm v ≤ x}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) x).preimage (f := fun v : Place K => v.asIdeal)
    fun _ _ _ _ h => HeightOneSpectrum.ext h

theorem absNorm_span (p : ℕ) : (Ideal.span {(p : 𝓞 K)}).absNorm = p ^ Module.finrank ℚ K := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]

theorem norm_dvd {v : Place K} {p : ℕ} (h : LiesOver v p) : norm v ∣ p ^ Module.finrank ℚ K := by
  rw [← absNorm_span]
  exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 h)

theorem norm_eq_pow (v : Place K) (p : ℕ) (hp : p.Prime) (h : LiesOver v p) : ∃ f, 0 < f ∧ norm v = p ^ f := by
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp).1 (norm_dvd h)
  refine ⟨f, Nat.pos_of_ne_zero ?_, hf⟩
  rintro rfl
  simpa [hf] using two_le v

theorem dvd_norm {v : Place K} {p : ℕ} (hp : p.Prime) (h : LiesOver v p) : p ∣ norm v := by
  obtain ⟨f, h0, hf⟩ := norm_eq_pow v p hp h
  exact hf ▸ dvd_pow_self p h0.ne'

theorem prime_unique {v : Place K} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : LiesOver v p) (h' : LiesOver v q) : p = q :=
  Nat.prime_eq_prime_of_dvd_pow hp hq ((dvd_norm hp h).trans (norm_dvd h'))

theorem exists_prime (v : Place K) : ∃ p : ℕ, p.Prime ∧ LiesOver v p := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := (Ideal.absNorm_ne_zero_iff _).1 fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  refine ⟨ringChar (𝓞 K ⧸ v.asIdeal), CharP.char_is_prime (𝓞 K ⧸ v.asIdeal) _, ?_⟩
  rw [LiesOver, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero _ _

theorem exists_place {p : ℕ} (hp : p.Prime) : ∃ v : Place K, LiesOver v p := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 K)}) (by
    rw [Ne, ← Ideal.absNorm_eq_one_iff, absNorm_span]
    exact (Nat.one_lt_pow Module.finrank_pos.ne' hp.one_lt).ne')
  have hm := (Ideal.span_singleton_le_iff_mem _).1 hle
  refine ⟨⟨M, hM.isPrime, ?_⟩, hm⟩
  rintro rfl
  exact hp.ne_zero (by simpa using hm)

theorem infinite : Infinite (Place K) := by
  choose v hv using fun p : Nat.Primes => exists_place (K := K) p.2
  exact .of_injective v fun p q h => Subtype.ext (prime_unique p.2 q.2 (hv p) (h ▸ hv q))

theorem finite_over {p : ℕ} (hp : p.Prime) : {v : Place K | LiesOver v p}.Finite :=
  (finite_le (p ^ Module.finrank ℚ K)).subset fun _ h => Nat.le_of_dvd (pow_pos hp.pos _) (norm_dvd h)

theorem card_over {p : ℕ} (hp : p.Prime) (T : Finset (Place K)) (hT : ∀ v ∈ T, LiesOver v p) : T.card ≤ Module.finrank ℚ K := by
  have h : ∏ v ∈ T, v.asIdeal ∣ Ideal.span {(p : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ h => Ideal.isCoprime_of_isMaximal fun e => h (HeightOneSpectrum.ext e))
      fun v hv => Ideal.dvd_span_singleton.2 (hT v hv)
  have h' := map_dvd Ideal.absNorm h
  rw [absNorm_span, map_prod] at h'
  rw [← Nat.pow_dvd_pow_iff_le_right hp.one_lt, ← Finset.prod_const]
  exact (Finset.prod_dvd_prod_of_dvd _ _ fun v hv => dvd_norm hp (hT v hv)).trans h'

theorem good (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (ρ : Rep K ℓ n) : {v | ¬ ρ.IsGood v}.Finite := by
  choose p hp hv using exists_prime (K := K)
  have hB : (({ℓ} ∪ Set.Iic (discr K).natAbs ∪ p '' {v | ¬ IsUnramifiedAt ρ.toHom v}) ∩ {q : ℕ | q.Prime}).Finite :=
    (((Set.finite_singleton _).union (Set.finite_Iic _)).union ((eventually_cofinite.1 ρ.unramified).image p)).inter_of_left _
  refine (hB.biUnion fun q hq => finite_over (K := K) hq.2).subset fun v hbad => Set.mem_biUnion (x := p v) ⟨?_, hp v⟩ (hv v)
  by_contra hn
  refine hbad ⟨p v, hp v, hv v, fun h => hn (.inl (.inl h)), fun h => hn (.inl (.inr ?_)), fun v' h => ?_⟩
  · exact Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 h)
  · by_contra hr
    exact hn (.inr ⟨v', hr, prime_unique (hp v') (hp v) (hv v') h⟩)

theorem tendsto_count : Tendsto (fun x : ℕ => ({v : Place K | norm v ≤ x}.ncard : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.2 fun N => ?_)
  have := infinite (K := K)
  obtain ⟨T, rfl⟩ := Infinite.exists_subset_card_eq (Place K) N
  refine ⟨T.sup norm, fun x hx => ?_⟩
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun v hv => (Finset.le_sup hv).trans hx) (finite_le x)

theorem densityOne_iff (s : Set (Place K)) : DensityOne s ↔
    Tendsto (fun x : ℕ => (({v : Place K | norm v ≤ x} \ s).ncard / {v : Place K | norm v ≤ x}.ncard : ℝ)) atTop (𝓝 0) := by
  have h : ∀ᶠ x : ℕ in atTop, ({v ∈ s | norm v ≤ x}.ncard / {v : Place K | norm v ≤ x}.ncard : ℝ) =
      1 - ({v : Place K | norm v ≤ x} \ s).ncard / {v : Place K | norm v ≤ x}.ncard := by
    filter_upwards [(tendsto_count (K := K)).eventually_gt_atTop 0] with x hx
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hx.ne', ← Nat.cast_add, Nat.cast_inj,
      ← Set.ncard_inter_add_ncard_sdiff_eq_ncard _ s (finite_le x), Set.inter_comm]
    rfl
  rw [DensityOne, tendsto_congr' h]
  exact ⟨fun H => by simpa using H.const_sub 1, fun H => by simpa using H.const_sub 1⟩

theorem densityOne_cofinite {s : Set (Place K)} (h : sᶜ.Finite) : DensityOne s := by
  rw [densityOne_iff]
  refine squeeze_zero (fun _ => by positivity) (fun x => ?_) ((tendsto_count (K := K)).const_div_atTop (sᶜ.ncard : ℝ))
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Set.ncard_le_ncard (fun _ hv => hv.2) h)) (Nat.cast_nonneg _)

theorem densityOne_inter {s t : Set (Place K)} (hs : DensityOne s) (ht : DensityOne t) : DensityOne (s ∩ t) := by
  rw [densityOne_iff] at *
  have h := hs.add ht
  rw [add_zero] at h
  refine squeeze_zero (fun _ => by positivity) (fun x => ?_) h
  rw [← add_div, ← Nat.cast_add, Set.sdiff_inter]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Set.ncard_union_le _ _)) (Nat.cast_nonneg _)

theorem densityOne_mono {s t : Set (Place K)} (h : s ⊆ t) (hs : DensityOne s) : DensityOne t := by
  rw [densityOne_iff] at *
  refine squeeze_zero (fun _ => by positivity) (fun x => ?_) hs
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Set.ncard_le_ncard (fun _ hv => ⟨hv.1, fun m => hv.2 (h m)⟩)
    ((finite_le x).subset fun _ hv => hv.1))) (Nat.cast_nonneg _)

theorem card_high_degree (x : ℝ) (T : Finset (Place K)) (hT : ∀ v ∈ T, ¬ (norm v).Prime ∧ (norm v : ℝ) ≤ x) :
    (T.card : ℝ) ≤ Module.finrank ℚ K * √x := by
  choose p hp hv using exists_prime (K := K)
  have h1 : T.card ≤ Module.finrank ℚ K * (T.image p).card := by
    refine Finset.card_le_mul_card_image _ _ fun q hq => ?_
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hq
    exact card_over (hp w) _ fun v h => (Finset.mem_filter.1 h).2 ▸ hv v
  have h2 : T.image p ⊆ Finset.Ioc 0 ⌊√x⌋₊ := by
    refine Finset.image_subset_iff.2 fun v h => Finset.mem_Ioc.2 ⟨(hp v).pos, Nat.le_floor (Real.le_sqrt_of_sq_le ?_)⟩
    obtain ⟨f, h0, hf⟩ := norm_eq_pow v _ (hp v) (hv v)
    have hf1 : f ≠ 1 := fun e => (hT v h).1 (by rw [hf, e, pow_one]; exact hp v)
    have : p v ^ 2 ≤ norm v := hf ▸ Nat.pow_le_pow_right (hp v).pos (by omega)
    exact le_trans (by exact_mod_cast this) (hT v h).2
  have h3 : ((T.image p).card : ℝ) ≤ √x := (Nat.le_floor_iff (Real.sqrt_nonneg x)).1 (by simpa using Finset.card_le_card h2)
  calc (T.card : ℝ) ≤ Module.finrank ℚ K * (T.image p).card := by exact_mod_cast h1
    _ ≤ _ := by gcongr

open Cardinal in
theorem mk_padic (ℓ : ℕ) [Fact ℓ.Prime] : #ℚ_[ℓ] = 𝔠 := by
  refine le_antisymm ?_ (continuum_le_cardinal_of_nontriviallyNormedField _)
  calc #ℚ_[ℓ] ≤ #(PadicSeq ℓ) := mk_quotient_le
    _ ≤ #(ℕ → ℚ) := mk_subtype_le _
    _ = 𝔠 := by simp

open Cardinal in
theorem mk_padicAlgCl (ℓ : ℕ) [Fact ℓ.Prime] : #(PadicAlgCl ℓ) = 𝔠 := by
  refine le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] _).trans (max_le (mk_padic ℓ).le aleph0_le_continuum)) ?_
  exact (mk_padic ℓ).ge.trans (mk_le_of_injective (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective)

end BPlaces

theorem places : St_places := fun K _ _ =>
  { two_le := BPlaces.two_le
    finite_le := BPlaces.finite_le
    infinite := BPlaces.infinite
    prime := fun v => existsUnique_of_exists_of_unique (BPlaces.exists_prime v) fun _ _ h h' => BPlaces.prime_unique h.1 h'.1 h.2 h'.2
    pow := BPlaces.norm_eq_pow
    finite_over := fun p hp => ⟨BPlaces.finite_over hp, by
      rw [Set.ncard_eq_toFinset_card _ (BPlaces.finite_over hp)]
      exact BPlaces.card_over hp _ fun v hv => by simpa using hv⟩
    cofinite := BPlaces.densityOne_cofinite
    inter := BPlaces.densityOne_inter
    mono := BPlaces.densityOne_mono
    good := BPlaces.good }

theorem embedding : St_embedding := by
  intro ℓ _
  constructor
  · obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := PadicAlgCl ℓ) (L := ℂ)
      (BPlaces.mk_padicAlgCl ℓ ▸ Cardinal.aleph0_lt_continuum) (Cardinal.eq.1 (by rw [BPlaces.mk_padicAlgCl, Cardinal.mk_complex]))
    exact ⟨e.toRingHom⟩
  · intro ι
    let _ := ι.toAlgebra
    let f : PadicAlgCl ℓ →ₐ[ℚ_[ℓ]] ℂ := IsAlgClosed.lift
    exact ⟨f.toRingHom, f.comp_algebraMap⟩

theorem high_degree : St_high_degree := by
  intro K _ _ θ hθ
  refine .of_bound (Module.finrank ℚ K) ?_
  filter_upwards [eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hlog
  have hfin : {v : Place K | ¬ (norm v).Prime ∧ (norm v : ℝ) ≤ x}.Finite :=
    (BPlaces.finite_le ⌊x⌋₊).subset fun v hv => Nat.le_floor hv.2
  rw [finsum_cond_eq_sum_of_cond_iff (t := hfin.toFinset) _ (by simp), Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  calc _ ≤ hfin.toFinset.card • (x ^ θ * Real.log x ^ 2) := by
        refine Finset.sum_le_card_nsmul _ _ _ fun v hv => ?_
        have hle := (hfin.mem_toFinset.1 hv).2
        have hpos : (0 : ℝ) < norm v := Nat.cast_pos.2 (two_pos.trans_le (BPlaces.two_le v))
        exact mul_le_mul (Real.rpow_le_rpow hpos.le hle hθ) ((Real.log_le_log hpos hle).trans (le_self_pow₀ hlog two_ne_zero))
          (Real.log_natCast_nonneg _) (by positivity)
    _ ≤ Module.finrank ℚ K * √x * (x ^ θ * Real.log x ^ 2) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (BPlaces.card_high_degree x _ fun v hv => hfin.mem_toFinset.1 hv) (by positivity)
    _ = _ := by rw [Real.rpow_add hx, Real.sqrt_eq_rpow]; ring

end MainClauses.IntegralRep
