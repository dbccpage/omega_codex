import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Weights.Statement

noncomputable section
namespace Weights.Field
open Weights.Statement NumberField Filter Asymptotics

variable {K : Type} [Field K] [NumberField K]

def below (v : Place K) : ℕ := (ResidueFieldSize v).minFac
def resDegree (v : Place K) : ℕ := Nat.log (below v) (ResidueFieldSize v)

theorem norm_eq_card_residueField (v : Place K) : ResidueFieldSize v = Nat.card (𝓞 K ⧸ v.asIdeal) := rfl

instance finite_residue (v : Place K) : Finite (𝓞 K ⧸ v.asIdeal) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot

theorem below_spec (v : Place K) :
    (below v).Prime ∧ 0 < resDegree v ∧ ResidueFieldSize v = below v ^ resDegree v ∧ (below v : 𝓞 K) ∈ v.asIdeal := by
  let _ := Ideal.Quotient.field v.asIdeal
  have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  obtain ⟨p, hc, n, hp, h⟩ := FiniteField.card' (𝓞 K ⧸ v.asIdeal)
  rw [← Nat.card_eq_fintype_card, ← norm_eq_card_residueField] at h
  have h1 : below v = p := by rw [below, h, hp.pow_minFac n.ne_zero]
  have h2 : resDegree v = n := by rw [resDegree, h1, h, Nat.log_pow hp.one_lt]
  rw [h1, h2]
  exact ⟨hp, n.pos, h, Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_natCast]; exact CharP.cast_eq_zero _ p)⟩

theorem below_prime (v : Place K) : (below v).Prime := (below_spec v).1
theorem resDegree_pos (v : Place K) : 0 < resDegree v := (below_spec v).2.1
theorem placeNorm_eq_below_pow (v : Place K) : ResidueFieldSize v = below v ^ resDegree v := (below_spec v).2.2.1
theorem below_mem (v : Place K) : (below v : 𝓞 K) ∈ v.asIdeal := (below_spec v).2.2.2

theorem below_le (v : Place K) : below v ≤ ResidueFieldSize v :=
  (Nat.le_self_pow (resDegree_pos v).ne' _).trans (placeNorm_eq_below_pow v).ge

theorem two_le_norm_place (v : Place K) : 2 ≤ ResidueFieldSize v := (below_prime v).two_le.trans (below_le v)

theorem dvd_of_mem {R : Type} [CommRing R] {P : Ideal R} (hP : P.IsPrime) {p : ℕ} (hp : p.Prime) (h : (p : R) ∈ P)
    {n : ℤ} (hn : (n : R) ∈ P) : (p : ℤ) ∣ n := by
  by_contra hd
  obtain ⟨a, b, c⟩ := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hd).intCast (R := R)
  exact hP.one_notMem (c ▸ P.add_mem (P.mul_mem_left _ (by simpa using h)) (P.mul_mem_left _ hn))

theorem natCast_mem_iff {p : ℕ} (hp : p.Prime) (v : Place K) : (p : 𝓞 K) ∈ v.asIdeal ↔ below v = p :=
  ⟨fun h => (Nat.prime_dvd_prime_iff_eq (below_prime v) hp).1 <| Int.natCast_dvd_natCast.1 <|
    dvd_of_mem v.isPrime (below_prime v) (below_mem v) (by simpa using h), fun h => h ▸ below_mem v⟩

theorem card_le_finrank {p : ℕ} {s : Finset (Place K)} (h : ∀ v ∈ s, below v = p) :
    s.card ≤ Module.finrank ℚ K := by
  obtain rfl | ⟨v₀, h₀⟩ := s.eq_empty_or_nonempty
  · simp
  have hp : p.Prime := h v₀ h₀ ▸ below_prime v₀
  have h1 : ∏ v ∈ s, v.asIdeal ∣ Ideal.span {(p : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ ne => Ideal.isCoprime_of_isMaximal
      fun e => ne (IsDedekindDomain.HeightOneSpectrum.ext e))
      fun v hv => Ideal.dvd_span_singleton.2 (h v hv ▸ below_mem v)
  have h2 := map_dvd Ideal.absNorm h1
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h2
  refine (Nat.pow_le_pow_iff_right hp.one_lt).1 (le_trans ?_ (Nat.le_of_dvd (pow_pos hp.pos _) h2))
  exact Finset.pow_card_le_prod _ _ _ fun v hv => h v hv ▸ below_le v

variable (K) in
theorem finite_below (p : ℕ) : {v : Place K | below v = p}.Finite := by
  by_contra h
  obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq h (Module.finrank ℚ K + 1)
  have := card_le_finrank (p := p) (s := s) fun v hv => hs hv
  omega

theorem tendsto_below : Tendsto (below (K := K)) cofinite atTop :=
  Nat.cofinite_eq_atTop ▸ Tendsto.cofinite_of_finite_preimage_singleton fun p => finite_below K p

theorem tendsto_placeNorm₂ : Tendsto (ResidueFieldSize (K := K)) cofinite atTop := tendsto_atTop_mono below_le tendsto_below

theorem finite_le {ι : Type} {N : ι → ℕ} (hN : Tendsto N cofinite atTop) (x : ℕ) : {i | N i ≤ x}.Finite := by
  simpa using hN.eventually_gt_atTop x

variable (K) in
theorem finite_placeNorm_le₂ (x : ℕ) : {v : Place K | ResidueFieldSize v ≤ x}.Finite := finite_le tendsto_placeNorm₂ x

variable (K) in
def ofNorm (n : ℕ) : Finset (Place K) := (finite_placeNorm_le₂ K n).toFinset.filter fun v => ResidueFieldSize v = n

@[simp] theorem mem_ofNorm {n : ℕ} {v : Place K} : v ∈ ofNorm K n ↔ ResidueFieldSize v = n := by
  simpa [ofNorm] using le_of_eq

def placeOf {R : Type} [CommRing R] (f : 𝓞 K →+* R) (P : Ideal R) [P.IsPrime] {p : ℕ} (hp : p.Prime)
    (h : (p : R) ∈ P) : Place K :=
  ⟨P.comap f, inferInstance, (Submodule.ne_bot_iff _).2 ⟨p, by simpa using h, Nat.cast_ne_zero.2 hp.ne_zero⟩⟩

theorem below_placeOf {R : Type} [CommRing R] (f : 𝓞 K →+* R) (P : Ideal R) [P.IsPrime] {p : ℕ} (hp : p.Prime)
    (h : (p : R) ∈ P) : below (placeOf f P hp h) = p :=
  (natCast_mem_iff hp _).1 (by simpa [placeOf] using h)

variable (K) in
theorem exists_below {p : ℕ} (hp : p.Prime) : ∃ v : Place K, below v = p := by
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
  obtain ⟨⟨P, hP, h⟩⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  have : (p : 𝓞 K) ∈ P := by simpa using h.1.le (Ideal.mem_span_singleton_self _)
  exact ⟨_, below_placeOf (RingHom.id _) P hp this⟩

instance infinite_place : Infinite (Place K) := by
  refine ⟨fun _ => Nat.infinite_setOfPred_prime ((Set.finite_range (below (K := K))).subset ?_)⟩
  exact fun p hp => exists_below K hp

theorem sum_below_le (s : Finset (Place K)) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ v ∈ s, f (below v) ≤ Module.finrank ℚ K * ∑ p ∈ s.image below, f p := by
  rw [Finset.sum_comp, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (mod_cast card_le_finrank fun v hv => (Finset.mem_filter.1 hv).2) (hf p)

variable (K) in
theorem summable_Nm_rpow_neg {s : ℝ} (hs : 1 < s) : Summable fun v : Place K => (ResidueFieldSize v : ℝ) ^ (-s) := by
  have h := Real.summable_nat_rpow.2 (neg_lt_neg hs)
  refine summable_of_sum_le (c := Module.finrank ℚ K * ∑' n : ℕ, (n : ℝ) ^ (-s)) (fun v => by positivity) fun t => ?_
  refine le_trans (Finset.sum_le_sum fun v _ => ?_)
    ((sum_below_le t (f := fun n => (n : ℝ) ^ (-s)) fun n => by positivity).trans ?_)
  · exact Real.rpow_le_rpow_of_nonpos (mod_cast (below_prime v).pos) (mod_cast below_le v) (by linarith)
  · gcongr
    exact h.sum_le_tsum _ fun n _ => by positivity

theorem exists_natCast_sub_mem {v : Place K} (h : (ResidueFieldSize v).Prime) (x : 𝓞 K) : ∃ n : ℕ, x - n ∈ v.asIdeal := by
  have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have := Fact.mk h
  let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ v.asIdeal) h (by rw [norm_eq_card_residueField, Nat.card_eq_fintype_card])
  obtain ⟨y, hy⟩ := e.surjective (Ideal.Quotient.mk _ x)
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective y
  exact ⟨n, Ideal.Quotient.eq.1 (by rw [← hy, map_natCast, map_natCast])⟩

section
variable {ι : Type} {N : ι → ℕ} {P P' : ι → Prop} [Infinite ι]

theorem tendsto_count (hN : Tendsto N cofinite atTop) :
    Tendsto (fun x : ℕ => ({i | N i ≤ x}.ncard : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.2 fun n => ?_)
  obtain ⟨s, rfl⟩ := Infinite.exists_subset_card_eq ι n
  refine ⟨s.sup N, fun x hx => ?_⟩
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun i hi => (Finset.le_sup hi).trans hx) (finite_le hN x)

theorem densityOne_iff (hN : Tendsto N cofinite atTop) : DensityOne N P ↔
    (fun x : ℕ => ({i | N i ≤ x ∧ ¬ P i}.ncard : ℝ)) =o[atTop] fun x => ({i | N i ≤ x}.ncard : ℝ) := by
  have ne := (tendsto_count hN).eventually_ne_atTop 0
  rw [isLittleO_iff_tendsto' (ne.mono fun x h h' => (h h').elim), DensityOne, ← tendsto_const_sub_iff 1, sub_self]
  refine tendsto_congr' (ne.mono fun x h => ?_)
  have : ({i | N i ≤ x ∧ P i}.ncard + {i | N i ≤ x ∧ ¬ P i}.ncard : ℝ) = {i | N i ≤ x}.ncard :=
    mod_cast Set.ncard_inter_add_ncard_sdiff_eq_ncard _ {i | P i} (finite_le hN x)
  change 1 - ({i | N i ≤ x ∧ P i}.ncard / {i | N i ≤ x}.ncard : ℝ) = _
  field_simp
  linarith
end

theorem densityOne_mono {ι : Type} {N : ι → ℕ} {P P' : ι → Prop} [Infinite ι] (hN : Tendsto N cofinite atTop)
    (h : DensityOne N P) (le : ∀ᶠ i in cofinite, P i → P' i) : DensityOne N P' := by
  rw [densityOne_iff hN] at h ⊢
  have c := (isLittleO_const_id_atTop ({i | ¬ (P i → P' i)}.ncard : ℝ)).comp_tendsto (tendsto_count hN)
  refine (IsBigO.of_norm_le fun x => ?_).trans_isLittleO (h.add c)
  rw [Real.norm_natCast, Function.comp_apply]
  norm_cast
  refine (Set.ncard_le_ncard ?_ (((finite_le hN x).subset fun _ h => h.1).union (eventually_cofinite.1 le))).trans
    (Set.ncard_union_le _ _)
  intro i
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  tauto

theorem densityOne_of_eventually {ι : Type} {N : ι → ℕ} {P : ι → Prop} [Infinite ι] (hN : Tendsto N cofinite atTop)
    (h : ∀ᶠ i in cofinite, P i) : DensityOne N P :=
  densityOne_mono (P := fun _ => True) hN ((densityOne_iff hN).2 (by simp)) (h.mono fun _ h _ => h)

end Weights.Field
