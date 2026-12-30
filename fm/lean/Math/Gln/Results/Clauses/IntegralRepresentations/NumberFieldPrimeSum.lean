import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField IsDedekindDomain Polynomial Filter Topology Matrix Asymptotics
open scoped Classical

namespace NumberFieldPrimeSum

section
variable {K : Type} [Field K] [NumberField K]

theorem liesOver_norm (v : Place K) : LiesOver v (norm v) := Ideal.absNorm_mem v.asIdeal

theorem exists_place (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) : ∃ v : Place K, LiesOver v p := by
  have hne : Ideal.span {(p : 𝓞 K)} ≠ ⊤ := by
    intro h
    have h1 := Ideal.absNorm_eq_one_iff.mpr h
    rw [Ideal.absNorm_span_natCast] at h1
    exact (Nat.one_lt_pow Module.finrank_pos.ne' hp.one_lt).ne' h1
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  have hpm : (p : 𝓞 K) ∈ m := hle (Ideal.mem_span_singleton_self _)
  refine ⟨⟨m, hm.isPrime, ?_⟩, hpm⟩
  rintro rfl
  exact hp.ne_zero (by simpa using hpm)

theorem exists_bound (hP : PlaceFacts K) {S : Set (Place K)} (hS : S.Finite) :
    ∃ N : ℕ, ∀ p ≥ N, p.Prime → ∀ v, LiesOver v p → v ∉ S := by
  obtain ⟨M, hM⟩ := (hS.image (fun v => norm v)).bddAbove
  refine ⟨M + 1, fun p hpM hp v hv hvS => ?_⟩
  obtain ⟨f, hf, hn⟩ := hP.pow v p hp hv
  have h1 : norm v ≤ M := hM ⟨v, hvS, rfl⟩
  have h2 : p ≤ p ^ f := Nat.le_self_pow hf.ne' p
  omega

theorem finite_norm_eq (hP : PlaceFacts K) (p : ℕ) : {v : Place K | norm v = p}.Finite :=
  (hP.finite_le p).subset fun _ hv => le_of_eq hv

def normSum (hP : PlaceFacts K) (a : Place K → ℤ) (p : ℕ) : ℤ := ∑ v ∈ (finite_norm_eq hP p).toFinset, a v

theorem abs_normSum_le (hP : PlaceFacts K) (a : Place K → ℤ) {p : ℕ} (hp : p.Prime) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v, norm v = p → |(a v : ℝ)| ≤ B) : |(normSum hP a p : ℝ)| ≤ Module.finrank ℚ K * B := by
  have hc : (finite_norm_eq hP p).toFinset.card ≤ Module.finrank ℚ K := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_norm_eq hP p)]
    refine le_trans (Set.ncard_le_ncard ?_ (hP.finite_over p hp).1) (hP.finite_over p hp).2
    rintro v rfl
    exact liesOver_norm v
  rw [normSum, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun v hv => h v (by simpa using hv)).trans ?_)
  rw [nsmul_eq_mul]
  gcongr

theorem finsum_norm_le (hP : PlaceFacts K) (Q : Place K → Prop) [DecidablePred Q] (f : Place K → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ᶠ (v) (_ : Q v ∧ (norm v : ℝ) ≤ x), f v = ∑ v ∈ (hP.finite_le ⌊x⌋₊).toFinset, if Q v then f v else 0 := by
  rw [← Finset.sum_filter]
  refine finsum_cond_eq_sum_of_cond_iff f fun _ => ?_
  simp [Nat.le_floor_iff hx, and_comm]

theorem sum_normSum (hP : PlaceFacts K) (a : Place K → ℤ) (N n : ℕ) :
    ∑ p ∈ Finset.Iic n with p.Prime ∧ N ≤ p, normSum hP a p * Real.log p =
      ∑ v ∈ (hP.finite_le n).toFinset, if (norm v).Prime ∧ N ≤ norm v then a v * Real.log (norm v) else 0 := by
  rw [← Finset.sum_filter]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : Place K => norm v) (t := {p ∈ Finset.Iic n | p.Prime ∧ N ≤ p})
    (fun v hv => by simpa using hv)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [normSum, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr ?_ fun v hv => ?_
  · ext v
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    rintro rfl
    simpa using hp
  · rw [show norm v = p by simpa using hv]

theorem const_isBigO (c : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) : (fun _ : ℝ => c) =O[atTop] fun x => x ^ (θ + 1 / 2) * Real.log x ^ 2 := by
  refine IsBigO.of_bound ‖c‖ ?_
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hl
  refine le_mul_of_one_le_right (norm_nonneg _) (le_trans ?_ (Real.le_norm_self _))
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx (by positivity)) (one_le_pow₀ hl)

theorem sum_sub_isBigO (hH : St_high_degree) (hP : PlaceFacts K) (a : Place K → ℤ) (S : Set (Place K)) (N : ℕ) {θ C : ℝ}
    (hθ : 0 ≤ θ) (hC : 0 ≤ C) (hN : ∀ p ≥ N, p.Prime → ∀ v, LiesOver v p → v ∉ S)
    (ha : ∀ v ∉ S, |(a v : ℝ)| ≤ C * (norm v : ℝ) ^ θ) :
    (fun x : ℝ => (∑ᶠ v ∈ {v | v ∉ S ∧ (norm v : ℝ) ≤ x}, a v * Real.log (norm v)) -
      ∑ p ∈ Finset.Iic ⌊x⌋₊ with p.Prime ∧ N ≤ p, normSum hP a p * Real.log p) =O[atTop] fun x => x ^ (θ + 1 / 2) * Real.log x ^ 2 := by
  refine IsBigO.trans ?_ ((const_isBigO (∑ v ∈ (hP.finite_le N).toFinset, |a v * Real.log (norm v)|) hθ).add
    ((hH K θ hθ).const_mul_left C))
  refine IsBigO.of_bound' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  refine le_trans ?_ (Real.le_norm_self _)
  rw [finsum_norm_le hP (fun v => v ∉ S) _ hx, finsum_norm_le hP (fun v => ¬ (norm v).Prime) _ hx, sum_normSum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hsmall : ∑ v ∈ (hP.finite_le ⌊x⌋₊).toFinset, (if norm v ≤ N then |a v * Real.log (norm v)| else 0) ≤
      ∑ v ∈ (hP.finite_le N).toFinset, |a v * Real.log (norm v)| := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => by simpa using (Finset.mem_filter.mp hv).2) fun _ _ _ => abs_nonneg _
  refine le_trans ?_ (add_le_add hsmall le_rfl)
  rw [← Finset.sum_add_distrib]
  refine norm_sum_le_of_le _ fun v _ => ?_
  have hl : 0 ≤ Real.log (norm v) := Real.log_natCast_nonneg _
  have h1 : 0 ≤ if norm v ≤ N then |a v * Real.log (norm v)| else 0 := by positivity
  have h2 : 0 ≤ C * if ¬ (norm v).Prime then (norm v : ℝ) ^ θ * Real.log (norm v) else 0 := by positivity
  by_cases hb : (norm v).Prime ∧ N ≤ norm v
  · rw [ite_eq_left hb, ite_eq_left (hN _ hb.2 hb.1 v (liesOver_norm v)), sub_self, norm_zero]
    exact add_nonneg h1 h2
  rw [ite_eq_right hb, sub_zero]
  by_cases hv : v ∈ S
  · rw [ite_eq_right (not_not.mpr hv), norm_zero]
    exact add_nonneg h1 h2
  rw [ite_eq_left hv, Real.norm_eq_abs]
  by_cases hp : (norm v).Prime
  · rw [ite_eq_left (not_le.mp fun h => hb ⟨hp, h⟩).le]
    exact le_add_of_nonneg_right h2
  · refine le_add_of_nonneg_of_le h1 ?_
    rw [ite_eq_left hp, abs_mul, abs_of_nonneg hl, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha v hv) hl

end

theorem exists_isFrobeniusRat (hF : St_frobenius) (hP : PlaceFacts ℚ) {p : ℕ} (hp : p.Prime) : ∃ σ, IsFrobeniusRat p σ := by
  obtain ⟨v, hv⟩ := exists_place ℚ hp
  have hn : norm v = p := by
    have h : norm v ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)}) :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hv)
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one] at h
    exact (Nat.dvd_prime_two_le hp (hP.two_le v)).mp h
  obtain ⟨⟨𝔓, h𝔓⟩, h, -⟩ := hF ℚ v
  obtain ⟨σ, hσ⟩ := h 𝔓 h𝔓
  refine ⟨σ, 𝔓, h𝔓.1, ?_, fun x => ?_⟩
  · have h1 : (p : 𝓞 ℚ) ∈ v.asIdeal := hv
    rw [h𝔓.2.over] at h1
    simpa using h1
  · rw [← hn]
    exact hσ x

theorem inertQ_conj {p : ℕ} {σ : AbsoluteGaloisRat} (h : IsInertiaRat p σ) (g : AbsoluteGaloisRat) : IsInertiaRat p (g⁻¹ * σ * g) := by
  obtain ⟨𝔓, h1, h2, h3⟩ := h
  refine ⟨𝔓.comap (MulSemiringAction.toRingHom AbsoluteGaloisRat (𝓞 Qbar) g), Ideal.comap_isPrime _ _, ?_, fun x => ?_⟩
  · rwa [Ideal.mem_comap, map_natCast]
  · rw [Ideal.mem_comap, map_sub]
    simpa [mul_smul] using h3 (g • x)

def complexCyclotomic {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ) : AbsoluteGaloisRat →* ℂ :=
  ((ι.comp PadicInt.Coe.ringHom).toMonoidHom.comp (Units.coeHom ℤ_[ℓ])).comp
    ((cyclotomicCharacter Qbar ℓ).comp (MulSemiringAction.toRingAut AbsoluteGaloisRat Qbar))

theorem exists_split (hS : St_series) (hF : St_flag_charpoly) {G k : Type} [Group G] [Field k] {n : ℕ} (ρ : G →* Mat n k) :
    ∃ (r : ℕ) (d : Fin r → ℕ) (U : ∀ i, G →* Mat (d i) k), (∀ i, Irred (U i)) ∧ ∀ g, (ρ g).trace = ∑ i, (U i g).trace := by
  obtain ⟨r, V, d, U, P, Q, h0, h1, h⟩ := hS G k n ρ
  refine ⟨r, d, U, fun i => (h i).1, fun g => (hF k n r (ρ g) V d (fun i => U i g) (fun i => (P i).mulVecLin) h0 h1 fun i => ?_).2⟩
  obtain ⟨-, -, hs, ho, hc, hk⟩ := h i
  exact ⟨hs g, ho, hc g, hk⟩

theorem map_induced {G k k' : Type} [Group G] [Field k] [Field k'] (φ : k →+* k') (H : Subgroup G) (f : H → k) (g : G) :
    φ (induced H f g) = induced H (fun h => φ (f h)) g := by
  refine (φ.toAddMonoidHom.map_finsum_of_injective φ.injective _).trans (finsum_congr fun x => ?_)
  split_ifs <;> simp

end NumberFieldPrimeSum

open NumberFieldPrimeSum in
theorem prime_sum (h₁ : AdicPrimeSum) (h₂ : St_induce) (h₃ : St_reciprocity) (h₄ : St_induced_frobenius) (h₅ : St_high_degree)
    (h₆ : St_sub_facts) (h₇ : St_places) (h₈ : St_frobenius) (h₉ : St_series) (h₁₀ : St_flag_charpoly) : St_prime_sum := by
  intro k _ ℓ r _ R ι θ C a S I _ d T hθ hS ha hT htr
  have hP := h₇ k
  have hopen : IsOpen (k.fixingSubgroup : Set AbsoluteGaloisRat) := k.fixingSubgroup_isOpen
  have : Finite (AbsoluteGaloisRat ⧸ k.fixingSubgroup) := Subgroup.quotient_finite_of_isOpen _ hopen
  have : k.fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, R', hR', hker⟩ := h₂ AbsoluteGaloisRat k.fixingSubgroup ℓ r R hopen
  obtain ⟨m, d', T', hT', hsplit⟩ := exists_split h₉ h₁₀ (ι.mapMatrix.toMonoidHom.comp R'.toMonoidHom)
  have htr' (σ) : ι (R' σ).trace = ∑ j, (T' j σ).trace := (AddMonoidHom.map_trace ι (R' σ)).trans (hsplit σ)
  have hcount : Nat.card {j // ∀ σ, T' j σ = ι (cyclotomicCharacter Qbar ℓ σ.toRingEquiv).1 ^ ⌊θ⌋₊ • 1} =
      Nat.card {i // ∀ σ, T i σ = ι ((ofSub k).cyc ℓ σ) ^ ⌊θ⌋₊ • 1} := by
    refine h₃ AbsoluteGaloisRat I (Fin m) k.fixingSubgroup d d' T T' (complexCyclotomic ι ^ ⌊θ⌋₊) hT hT' fun g => ?_
    rw [← htr', hR', map_induced]
    exact congrArg (fun f => induced k.fixingSubgroup f g) (funext htr)
  obtain ⟨N, hN⟩ := exists_bound hP hS
  have habs (v : Place k) (hv : v ∉ S) : |(a v : ℝ)| ≤ |C| * (norm v : ℝ) ^ θ :=
    (ha v hv).2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hQ := h₁ ℓ n R' ι θ (Module.finrank ℚ k * |C|) (normSum hP a) N (Fin m) d' T' hθ (fun p hpN hp => ?_) hT' htr'
  · rw [hcount] at hQ
    exact ((sum_sub_isBigO h₅ hP a S N hθ (abs_nonneg C) hN habs).add hQ).congr_left fun x => sub_add_sub_cancel _ _ _
  obtain ⟨v, hv⟩ := exists_place k hp
  obtain ⟨q, hq, hvq, -, hunr, hin⟩ := (ha v (hN p hpN hp v hv)).1
  obtain rfl : p = q := (hP.prime v).unique ⟨hp, hv⟩ ⟨hq, hvq⟩
  refine ⟨fun σ hσ => hker σ fun g => ?_, exists_isFrobeniusRat h₈ (h₇ ℚ) hp, fun σ hσ => ?_, ?_⟩
  · have hc := inertQ_conj hσ g
    obtain ⟨w, hw, hi⟩ := ((h₆ k).inertQ (σ := ⟨_, hunr _ hc⟩) hp).mp hc
    exact ⟨hunr _ hc, hin w hw _ hi⟩
  · rw [hR', h₄ k ℚ_[ℓ] p σ _ (fun w => (a w : ℚ_[ℓ])) hp hunr hσ fun w τ hw hτ => (ha w (hN p hpN hp w hw)).2.1 τ hτ,
      finsum_mem_eq_finite_toFinset_sum _ (finite_norm_eq hP p), normSum, Int.cast_sum]
  · rw [mul_assoc]
    refine abs_normSum_le hP a hp (by positivity) fun w hw => ?_
    rw [← hw]
    exact habs w (hN p hpN hp w (hw ▸ liesOver_norm w))

theorem numberFieldArithmeticProperties_of_steps (h₁ : IntegerTracesPurityOverSubfields) (h₂ : St_polynomial_fields) (h₃ : St_prime_sum) (h₄ : St_matches) (h₅ : St_transport) : NumberFieldArithmeticProperties := by
  intro K _ _
  obtain ⟨k, _, hm⟩ := h₄ K
  obtain ⟨hi, hp, -, hr, hc, -⟩ := h₁ k
  exact h₅ _ _ hm ⟨hi, hp, h₂ k, hr, h₃ k, hc⟩

end MainClauses.IntegralRep
