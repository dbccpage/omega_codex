import Gln.GaussianModel.Foundations.Statement.EllipticCurves
import Gln.GaussianModel.Foundations.Motives.EllipticExample.LocalFactors
import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.Hasse

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField IsDedekindDomain HeightOneSpectrum WeierstrassCurve Polynomial IsLocalRing Filter EllipticCurves
open Motives.Series (count card_point count_map count_smul)

theorem local_model {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {E : WeierstrassCurve K} {V : WeierstrassCurve R} {c : VariableChange K} (v : V.map (algebraMap R K) = c • E) (unit : IsUnit V.Δ) :
    (E.minimal R).HasGoodReduction R ∧ count ((E.minimal R).reduction R) = count (V.map (residue R)) := by
  have i : WeierstrassCurve.IsIntegral R (c • E) := ⟨V, v.symm⟩
  obtain ⟨k, hk⟩ : ∃ k : VariableChange K, k • c • E = E.minimal R := ⟨(E.exists_isMinimal R).choose * c⁻¹, by rw [mul_smul, inv_smul_smul]; rfl⟩
  have ker := IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid (A := R) (K := K)
  have one : valuation K (IsDiscreteValuationRing.maximalIdeal R) (c • E).Δ = 1 := ker.ge ⟨V.Δ, unit, by rw [← v, map_Δ V]⟩
  have one' : valuation K (IsDiscreteValuationRing.maximalIdeal R) (E.minimal R).Δ = 1 := by
    have b : k⁻¹ • E.minimal R = c • E := by rw [← hk, inv_smul_smul]
    have mx := (IsMinimal.val_Δ_maximal (R := R) (W := E.minimal R)).2 (j := k⁻¹) (by simpa only [b] using i)
    have l := (valuation_Δ_aux R (E.minimal R)).2
    simp only [b, one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral, one] at mx l
    exact l.antisymm (mx l)
  have vu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (k.u : K) = 1 := by
    rw [← hk, variableChange_Δ, map_mul, one, mul_one, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at one'
    simpa using (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 one'
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := ker.le vu
  obtain ⟨r, hr⟩ := variableChange_integral_of_u_integral (R := R) hk (u := u) hu
  have model : integralModel R (E.minimal R) = r • V := map_injective (IsFractionRing.injective R K) <| by
    dsimp only
    rw [← map_variableChange, v]
    exact (baseChange_integralModel_eq R _).trans (hk.symm.trans (by rw [← hr]; rfl))
  exact ⟨⟨one'⟩, by rw [reduction, model, ← map_variableChange, count_smul]⟩

theorem count_equiv {A B : Type*} [CommRing A] [CommRing B] (W : WeierstrassCurve A) (e : A ≃+* B) : count (W.map e.toRingHom) = count W :=
  (Nat.card_congr <| (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun q => (W.toAffine.map_equation (f := e.toRingHom) e.injective q.1 q.2).symm).symm

variable {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K} {𝔭 : HeightOneSpectrum (𝓞 K)} {W : WeierstrassCurve (𝓞 K)}

theorem isUnit_iff {x : 𝓞 K} : IsUnit (algebraMap _ (𝔭.adicCompletionIntegers K) x) ↔ x ∉ 𝔭.asIdeal := by
  rw [adicCompletionIntegers.isUnit_iff_valued_eq_one, algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation',
    valuation_eq_one_iff_notMem]

theorem isOpen_units : IsOpen {x : 𝔭.adicCompletion K | Valued.v x = 1} :=
  isOpen_iff_mem_nhds.2 fun x (h : _ = _) => by simpa only [h] using Valued.locally_const (x := x) (by simp [h])

variable (𝔭) in
theorem exists_residue : ∃ e : 𝓞 K ⧸ 𝔭.asIdeal ≃+* ResidueField (𝔭.adicCompletionIntegers K),
    e.toRingHom.comp (Ideal.Quotient.mk _) = (residue _).comp (algebraMap _ _) := by
  let f := (residue (𝔭.adicCompletionIntegers K)).comp (algebraMap (𝓞 K) _)
  have ker (x) : f x = 0 ↔ x ∈ 𝔭.asIdeal := not_iff_not.1 ((residue_ne_zero_iff_isUnit _).trans isUnit_iff)
  refine ⟨.ofBijective (Ideal.Quotient.lift _ f fun x => (ker x).2) ⟨RingHom.lift_injective_of_ker_le_ideal _ _ fun x => (ker x).1, fun y => ?_⟩, rfl⟩
  obtain ⟨y, rfl⟩ := residue_surjective y
  have o : IsOpen {x : 𝔭.adicCompletion K | Valued.v x < 1} := by simpa using Valued.isOpen_ball (𝔭.adicCompletion K) 1
  obtain ⟨x, hx : Valued.v ((x : 𝔭.adicCompletion K) - y) < 1⟩ := (𝔭.denseRange_algebraMap K).exists_mem_open
    (o.preimage (continuous_sub_right y.1)) ⟨y, by simp⟩
  obtain ⟨a, ha⟩ := 𝔭.exists_valuation_sub_lt_of_integer (x := x) (by simpa using Valued.v.map_add_le hx.le y.2) 1
  refine ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.eq.2 fun u => (adicCompletionIntegers.isUnit_iff_valued_eq_one.1 u).not_lt ?_⟩
  rw [← valuedAdicCompletion_eq_valuation'] at ha
  refine lt_of_eq_of_lt (congrArg _ ?_) (Valued.v.map_add_lt ha hx)
  change algebraMap K (𝔭.adicCompletion K) a - y = algebraMap K _ (a - x) + (algebraMap K _ x - y)
  rw [map_sub, sub_add_sub_cancel]

variable (𝔭) in
theorem card_residue : Nat.card (ResidueField (𝔭.adicCompletionIntegers K)) = 𝔭.asIdeal.absNorm :=
  (Nat.card_congr (exists_residue 𝔭).choose.toEquiv).symm

variable (𝔭) in
theorem one_lt_norm : 1 < 𝔭.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭

theorem finite_norm_le (x : ℕ) : {𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.asIdeal.absNorm ≤ x}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le x).preimage (f := asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext

local instance instFiniteResidueFieldSubtypeAdicCompletionRingOfIntegersMemValuationSubringAdicCompletionIntegers : Finite (ResidueField (𝔭.adicCompletionIntegers K)) := Nat.finite_of_card_ne_zero (card_residue 𝔭 ▸ (one_lt_norm 𝔭).ne_bot)

theorem of_model (h : IsModel E 𝔭 W) : IsGood E 𝔭 ∧ trace E 𝔭 = 𝔭.asIdeal.absNorm - count (W.map (Ideal.Quotient.mk 𝔭.asIdeal)) := by
  obtain ⟨d, c, h⟩ := h
  obtain ⟨g, n⟩ := local_model (V := W.map (algebraMap _ (𝔭.adicCompletionIntegers K))) (E := E⁄(𝔭.adicCompletion K)) (c := c.map (algebraMap _ _))
    (by rw [WeierstrassCurve.baseChange, map_variableChange, ← h]; rfl) (by rwa [map_Δ, isUnit_iff])
  obtain ⟨e, he⟩ := exists_residue 𝔭
  refine ⟨g, ?_⟩
  rw [trace, card_point _ ((hasGoodReduction_iff_isElliptic_reduction _).1 g).isUnit.ne_zero, n, ← count_equiv _ e, WeierstrassCurve.map_map,
    WeierstrassCurve.map_map, he]
  simp

theorem exists_scale (d : 𝓞 K) (d0 : d ≠ 0) (h : ∀ i, ∃ n : 𝓞 K, ![E.a₁, E.a₂, E.a₃, E.a₄, E.a₆] i * d = n) :
    ∃ W : WeierstrassCurve (𝓞 K), (W.Δ : K) = d ^ 12 * E.Δ ∧ ∃ c : VariableChange K, W⁄K = c • E := by
  choose a ha using h
  let W : WeierstrassCurve (𝓞 K) := ⟨a 0, d * a 1, d ^ 2 * a 2, d ^ 3 * a 3, d ^ 5 * a 4⟩
  let c : VariableChange K := ⟨(Units.mk0 (d : K) (by simpa))⁻¹, 0, 0, 0⟩
  have e : W⁄K = c • E := by ext <;> simp [W, c, WeierstrassCurve.baseChange, variableChange_def, ← ha] <;> ring
  exact ⟨W, by simpa [WeierstrassCurve.baseChange, c, variableChange_Δ] using congrArg Δ e, c, e⟩

theorem exists_near {K L : Type*} [Field K] [Field L] [TopologicalSpace L] [IsTopologicalRing L] {j : K →+* L} (dense : DenseRange j) {O U : Set L}
    (o : IsOpen O) (u : IsOpen U) (u0 : 0 ∉ U) {E : WeierstrassCurve K} {V} {c : VariableChange L} (e : c • E.map j = V)
    (hO : ∀ i, ![V.a₁, V.a₂, V.a₃, V.a₄, V.a₆] i ∈ O) (hU : V.Δ ∈ U) :
    ∃ c : VariableChange K, (∀ i, j (![(c • E).a₁, (c • E).a₂, (c • E).a₃, (c • E).a₄, (c • E).a₆] i) ∈ O) ∧ j (c • E).Δ ∈ U := by
  let F (p : Fin 4 → L) := let V := VariableChange.mk 1 (p 1) (p 2) (p 3) • E.map j
    ![p 0 * V.a₁, p 0 ^ 2 * V.a₂, p 0 ^ 3 * V.a₃, p 0 ^ 4 * V.a₄, p 0 ^ 6 * V.a₆]
  have hF (c : VariableChange L) {V} (e : c • E.map j = V) : F ![c.u⁻¹, c.r, c.s, c.t] = ![V.a₁, V.a₂, V.a₃, V.a₄, V.a₆] := by
    simp [F, ← e, variableChange_def]
  have cF : Continuous F := by simp only [F, variableChange_def]; fun_prop
  obtain ⟨p, hi, hd : j (p 0) ^ 12 * j E.Δ ∈ U⟩ := (DenseRange.piMap fun _ : Fin 4 => dense).exists_mem_open
    (((isOpen_set_pi Set.finite_univ fun _ _ => o).preimage cF).inter (u.preimage (f := fun p => p 0 ^ 12 * j E.Δ) (by fun_prop)))
    ⟨![c.u⁻¹, c.r, c.s, c.t], fun i _ => hF c e ▸ hO i, by simpa [← e, variableChange_Δ] using hU⟩
  let c : VariableChange K := ⟨(Units.mk0 (p 0) fun e => by simp [e, u0] at hd)⁻¹, p 1, p 2, p 3⟩
  refine ⟨c, fun i => ?_, by simpa [c, variableChange_Δ] using hd⟩
  have e := hF (c.map j) (map_variableChange ..)
  rw [show ![_, _, _, _] = Pi.map (fun _ => j) p by ext1 i; fin_cases i <;> simp [c]] at e
  have := hi i trivial
  rw [e] at this
  fin_cases i <;> exact this

theorem exists_model (g : IsGood E 𝔭) : ∃ W, IsModel E 𝔭 W := by
  have u := ((hasGoodReduction_iff_isElliptic_reduction _).1 g).isUnit.ne_zero
  rw [reduction, map_Δ, residue_ne_zero_iff_isUnit, adicCompletionIntegers.isUnit_iff_valued_eq_one] at u
  obtain ⟨c, hi, hd⟩ := exists_near (𝔭.denseRange_algebraMap K) (Valued.isOpen_valuationSubring _) isOpen_units (by simp) (E := E)
    (baseChange_integralModel_eq (𝔭.adicCompletionIntegers K) (minimalAt E 𝔭)).symm (fun i => by fin_cases i <;> exact Subtype.prop _)
    (by rw [WeierstrassCurve.baseChange, map_Δ]; exact u)
  have val (x : K) : Valued.v (algebraMap K (𝔭.adicCompletion K) x) = 𝔭.valuation K x := valuedAdicCompletion_eq_valuation' ..
  have int (i) := (val _).ge.trans (hi i)
  replace hd := (val _).symm.trans hd
  choose n d h using fun i => 𝔭.exists_primeCompl_mul_eq_of_integer _ (int i)
  obtain ⟨W, Δ, c', e⟩ := exists_scale (E := c • E) (∏ i, d i).1 (fun e => (∏ i, d i).2 (e ▸ zero_mem _)) fun i => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    exact ⟨n i * m, by rw [hm]; push_cast; rw [← mul_assoc, h]⟩
  refine ⟨W, (𝔭.valuation_eq_one_iff_notMem (K := K)).1 ?_, c' * c, by rw [e, mul_smul]⟩
  rw [show algebraMap _ K W.Δ = _ from Δ, map_mul, map_pow, 𝔭.valuation_eq_one_iff_notMem.2 (∏ i, d i).2, hd]
  simp

variable (E) in
theorem eventually_good [E.IsElliptic] : ∀ᶠ 𝔭 in cofinite, IsGood E 𝔭 := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) ![E.a₁, E.a₂, E.a₃, E.a₄, E.a₆]
  obtain ⟨W, Δ, h⟩ := exists_scale (E := E) d (by simp) fun i => (hd i).imp fun n e => by rw [mul_comm]; exact e.symm
  have : W.Δ ≠ 0 := fun e => by simp [e, E.isUnit_Δ.ne_zero] at Δ
  filter_upwards [(Ideal.finite_factors (I := .span {W.Δ}) (by simpa)).eventually_cofinite_notMem] with 𝔭 n
  exact (of_model ⟨fun m => n (Ideal.dvd_span_singleton.2 m), h⟩).1

theorem trace_sq_le (g : IsGood E 𝔭) : trace E 𝔭 ^ 2 ≤ 4 * 𝔭.asIdeal.absNorm := by
  have := (hasGoodReduction_iff_isElliptic_reduction _).1 g
  rw [trace, ← card_residue]
  exact hasse _

theorem factor_good (g : IsGood E 𝔭) : factor E 𝔭 = 1 - C (trace E 𝔭) * X + C (𝔭.asIdeal.absNorm : ℤ) * X ^ 2 := by
  rw [trace, ← card_residue]
  exact ite_eq_left g

theorem factor_bad (g : ¬IsGood E 𝔭) : ∃ a : ℤ, |a| ≤ 1 ∧ factor E 𝔭 = 1 - C a * X := by
  rw [show factor E 𝔭 = _ from ite_eq_right g]
  split_ifs
  exacts [⟨1, by simp⟩, ⟨-1, by simp⟩, ⟨0, by simp⟩]

variable {L : Type*} [Field L] [NumberField L] (e : K ≃+* L)

theorem model_map (h : IsModel E 𝔭 W) {𝔮 : HeightOneSpectrum (𝓞 L)} (m : ∀ x, RingOfIntegers.mapRingEquiv e x ∈ 𝔮.asIdeal ↔ x ∈ 𝔭.asIdeal) :
    IsModel (E.map e.toRingHom) 𝔮 (W.map (RingOfIntegers.mapRingEquiv e).toRingHom) :=
  let ⟨d, c, h⟩ := h
  ⟨by simpa [m] using d, c.map e.toRingHom, by rw [map_variableChange, ← h]; rfl⟩

variable (E) in
theorem exists_transport : ∃ t : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 L), ∀ 𝔭, (t 𝔭).asIdeal.absNorm = 𝔭.asIdeal.absNorm ∧
    (∀ p : ℕ, (p : 𝓞 L) ∈ (t 𝔭).asIdeal ↔ (p : 𝓞 K) ∈ 𝔭.asIdeal) ∧
    (IsGood (E.map e.toRingHom) (t 𝔭) ↔ IsGood E 𝔭) ∧ (IsGood E 𝔭 → trace (E.map e.toRingHom) (t 𝔭) = trace E 𝔭) := by
  let o := RingOfIntegers.mapRingEquiv e
  refine ⟨equivOfRingEquiv o, fun 𝔭 => ?_⟩
  have m (x) : o x ∈ (equivOfRingEquiv o 𝔭).asIdeal ↔ x ∈ 𝔭.asIdeal := iff_of_eq (congrArg (· ∈ 𝔭.asIdeal) (o.symm_apply_apply x))
  let q := Ideal.quotientEquiv 𝔭.asIdeal (equivOfRingEquiv o 𝔭).asIdeal o (Ideal.map_comap_of_equiv _).symm
  have n : (equivOfRingEquiv o 𝔭).asIdeal.absNorm = 𝔭.asIdeal.absNorm := (Nat.card_congr q.toEquiv).symm
  refine ⟨n, fun p => by rw [← m, map_natCast], ⟨fun g => ?_, fun g => ?_⟩, fun g => ?_⟩ <;> obtain ⟨W, h⟩ := exists_model g
  · simpa [WeierstrassCurve.map_map] using (of_model (model_map e.symm h (𝔮 := 𝔭) fun _ => .rfl)).1
  · exact (of_model (model_map e h m)).1
  · rw [(of_model (model_map e h m)).2, (of_model h).2, n, ← count_equiv _ q]; rfl

end GaussianFoundations.SlidingFunctions.Elliptic
