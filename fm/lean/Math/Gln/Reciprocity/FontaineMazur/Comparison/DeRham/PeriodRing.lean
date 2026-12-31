import Gln.Reciprocity.FontaineMazur.DeRham.Statement
import Gln.PadicHodgeTheory.PeriodRings.AlgebraicClosureEmbedding

open WittVector Filter Topology
open AdicCompletion (evalₐ)

noncomputable section

namespace FontaineMazurTheory.Checks.DeRhamExamples

section Completion

variable {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}

theorem exists_completion_map (f : A →+* B) (h : I ≤ J.comap f) :
    ∃ g : AdicCompletion I A →+* AdicCompletion J B,
      ∀ n x a, Ideal.Quotient.mk _ a = evalₐ I n x → Ideal.Quotient.mk _ (f a) = evalₐ J n (g x) := by
  let q (n : ℕ) := (Ideal.quotientMap (J ^ n) f
    ((Ideal.pow_right_mono h n).trans (Ideal.le_comap_pow f n))).comp (evalₐ I n).toRingHom
  have hq {m n : ℕ} (hle : m ≤ n) : (Ideal.Quotient.factorPow J hle).comp (q n) = q m :=
    RingHom.ext fun x => by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
      simp [q, ← PeriodRingTheory.factorPow_evalₐ I hle x, ← ha]
  refine ⟨AdicCompletion.liftRingHom J q hq, fun n x a ha => ?_⟩
  rw [AdicCompletion.evalₐ_liftRingHom J q hq]
  simp [q, ← ha]

theorem exists_completion_equiv (f : A ≃+* B) (h : I.map (f : A →+* B) = J) :
    ∃ g : AdicCompletion I A ≃+* AdicCompletion J B, ∀ a, g (algebraMap A _ a) = AdicCompletion.of J B (f a) := by
  obtain ⟨g, hg⟩ := exists_completion_map (f : A →+* B) (Ideal.map_le_iff_le_comap.1 h.le)
  obtain ⟨k, hk⟩ := exists_completion_map (I := J) (J := I) (f.symm : B →+* A)
    (h.ge.trans (Ideal.map_le_iff_le_comap.2 fun x hx => by simpa using hx))
  refine ⟨.ofRingHom g k (RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_)
    (RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_), fun a => AdicCompletion.ext_evalₐ fun n => ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ J n x)
    simpa [ha] using (hg _ _ _ (hk _ _ _ ha)).symm
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
    simpa [ha] using (hk _ _ _ (hg _ _ _ ha)).symm
  · exact (hg n _ a (by simp)).symm.trans (by simp)

end Completion

variable (p : ℕ) [hp : Fact p.Prime]

def SamePeriods {R S : Type} [CommRing R] [CommRing S] [Fact ¬ IsUnit (p : R)] [Fact ¬ IsUnit (p : S)]
    [IsAdicComplete (Ideal.span {(p : S)}) S] (f : R →+* S) : Prop :=
  ∃ τ : PreTilt R p →+* PreTilt S p, Function.Bijective τ ∧
    (∀ n x r, Ideal.Quotient.mk _ r = PreTilt.coeff n x → Ideal.Quotient.mk _ (f r) = PreTilt.coeff n (τ x)) ∧
    ∃ g : PeriodRingTheory.DeRhamPeriodRingPlus₂ p R ≃+* BDeRhamPlus S p, ∀ a, g (PeriodRingTheory.iota p R a) =
      AdicCompletion.of (RingHom.ker (fontaineThetaInvertP S p)) (PeriodRingTheory.AinfP p S)
        (algebraMap _ _ (WittVector.map τ a))

theorem samePeriods_of_dense {R S : Type} [CommRing R] [CommRing S] [Fact ¬ IsUnit (p : R)]
    [Fact ¬ IsUnit (p : S)] [IsAdicComplete (Ideal.span {(p : S)}) S] (f : R →+* S)
    (hdvd : ∀ n x, (p : S) ^ n ∣ f x ↔ (p : R) ^ n ∣ x) (hdense : ∀ y, ∃ x, (p : S) ∣ f x - y) :
    SamePeriods p f := by
  have h0 : Ideal.span {(p : R)} = (Ideal.span {(p : S)}).comap f := by
    ext x; simpa [Ideal.mem_span_singleton] using (hdvd 1 x).symm
  let q : ModP R p ≃+* ModP S p := .ofBijective (Ideal.quotientMap _ f h0.le)
    ⟨Ideal.quotientMap_injective' h0.ge, Ideal.Quotient.mk_surjective.forall.2 fun y =>
      (hdense y).elim fun x hx => ⟨Ideal.Quotient.mk _ x, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 hx)⟩⟩
  let τ : PreTilt R p →+* PreTilt S p := Perfection.map p q.toRingHom
  have hτ : Function.Bijective τ := Function.bijective_iff_has_inverse.2 ⟨Perfection.map p q.symm.toRingHom,
    fun x => Perfection.ext fun n => q.symm_apply_apply _, fun x => Perfection.ext fun n => q.apply_symm_apply _⟩
  have hc (n x r) (h : Ideal.Quotient.mk _ r = PreTilt.coeff n x) :
    Ideal.Quotient.mk _ (f r) = PreTilt.coeff n (τ x) := congrArg q h
  let A : PeriodRingTheory.Ainf p R ≃+* PeriodRingTheory.Ainf p S :=
    .ofBijective (WittVector.map τ) ⟨WittVector.map_injective _ hτ.1, WittVector.map_surjective _ hτ.2⟩
  have h1 : PeriodRingTheory.kerTheta p R = (RingHom.ker (fontaineTheta S p)).comap (A : _ →+* _) := by
    ext a
    have key (n : ℕ) : fontaineThetaModPPow R p n a = 0 ↔
        fontaineTheta S p (WittVector.map τ a) ∈ Ideal.span {(p : S)} ^ (n + 1) := by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (fontaineThetaModPPow R p n a)
      rw [← Ideal.Quotient.eq_zero_iff_mem, mk_pow_fontaineTheta, ← PeriodRingTheory.thetaMod_map f τ hc n a r hr, ← hr]
      simp only [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton, hdvd]
    simp only [PeriodRingTheory.kerTheta, Ideal.mem_iInf, RingHom.mem_ker, key, Ideal.mem_comap]
    change _ ↔ fontaineTheta S p (WittVector.map τ a) = 0
    refine ⟨fun h => IsHausdorff.haus' (I := Ideal.span {(p : S)}) _ fun n => ?_, fun h n => by simp [h]⟩
    simpa [SModEq.zero] using Ideal.pow_le_pow_right n.le_succ (h n)
  have h2 : RingHom.ker (fontaineThetaInvertP S p) =
      (RingHom.ker (fontaineTheta S p)).map (algebraMap _ (PeriodRingTheory.AinfP p S)) := by
    rw [← IsLocalization.ker_map (S := PeriodRingTheory.AinfP p S) (M := .powers (p : PeriodRingTheory.Ainf p S))
      (T := .powers (p : S)) (Localization.Away (p : S)) (fontaineTheta S p) (by simp)]
    rfl
  let L : PeriodRingTheory.AinfP p R ≃+* PeriodRingTheory.AinfP p S := IsLocalization.ringEquivOfRingEquiv
    (M := .powers (p : PeriodRingTheory.Ainf p R)) (T := .powers (p : PeriodRingTheory.Ainf p S)) _ _ A (by simp)
  have hL (a) : L (algebraMap _ _ a) = algebraMap _ _ (A a) := IsLocalization.ringEquivOfRingEquiv_eq _ a
  obtain ⟨g, hg⟩ := exists_completion_equiv (I := PeriodRingTheory.kerThetaP p R)
    (J := RingHom.ker (fontaineThetaInvertP S p)) L (by
      rw [h2, ← Ideal.map_comap_of_surjective (A : PeriodRingTheory.Ainf p R →+* PeriodRingTheory.Ainf p S) A.surjective
        (RingHom.ker (fontaineTheta S p)), ← h1, PeriodRingTheory.kerThetaP, Ideal.map_map, Ideal.map_map]
      exact congrArg (Ideal.map · _) (RingHom.ext hL))
  exact ⟨τ, hτ, hc, g, fun a => (hg _).trans (congrArg _ (hL a))⟩

variable {p}

theorem mem_padicComplexInt {x : ℂ_[p]} : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (x := x)).symm

theorem isIntegral_iff_norm {x : PadicAlgCl p} : IsIntegral ℤ_[p] x ↔ ‖x‖ ≤ 1 := by
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  refine Iff.trans ⟨fun h n => ?_, fun h => ?_⟩ (spectralValue_le_one_iff hm).symm
  · rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] h, Polynomial.coeff_map]
    exact PadicInt.norm_le_one _
  · obtain ⟨q, hq, -, hq'⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap ℤ_[p] ℚ_[p])
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h n⟩, rfl⟩) hm
    refine ⟨q, hq', ?_⟩
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ_[p], hq]
    exact minpoly.aeval ℚ_[p] x

theorem pow_dvd_iff_norm {K T : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [SetLike T K] [SubringClass T K]
    {O : T} (hO : ∀ {x}, x ∈ O ↔ ‖x‖ ≤ 1) (n : ℕ) (x : O) : (p : O) ^ n ∣ x ↔ ‖(x : K)‖ ≤ (p : ℝ)⁻¹ ^ n := by
  have h : ‖(p : K) ^ n‖ = (p : ℝ)⁻¹ ^ n := by
    rw [norm_pow, ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]
  have h0 : (p : K) ^ n ≠ 0 := norm_ne_zero_iff.1 (by simp [h, hp.out.ne_zero])
  rw [← h]
  constructor
  · rintro ⟨y, rfl⟩
    simpa using mul_le_of_le_one_right (norm_nonneg ((p : K) ^ n)) (hO.1 y.2)
  · exact fun hx => ⟨⟨x / p ^ n, hO.2 (by rw [norm_div]; exact div_le_one_of_le₀ hx (norm_nonneg _))⟩,
      Subtype.ext (by simp [mul_div_cancel₀ _ h0])⟩

theorem inv_prime_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)

scoped instance instFactNotIsUnitSubtypePadicComplexMemValuationSubringPadicComplexIntCast : Fact ¬ IsUnit (p : 𝓞_ℂ_[p]) := ⟨fun h => (inv_prime_lt_one (p := p)).not_ge <| by
  simpa using (pow_dvd_iff_norm (p := p) mem_padicComplexInt 1 1).1 (h.pow 1).dvd⟩

scoped instance instIsAdicCompleteSubtypePadicComplexMemValuationSubringPadicComplexIntSpanSingletonSetCast : IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p] := by
  have key (n : ℕ) (x y : 𝓞_ℂ_[p]) : x ≡ y [SMOD (Ideal.span {(p : 𝓞_ℂ_[p])} ^ n • ⊤ : Ideal 𝓞_ℂ_[p])] ↔
      dist (x : ℂ_[p]) y ≤ (p : ℝ)⁻¹ ^ n := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      dist_eq_norm]
    exact pow_dvd_iff_norm mem_padicComplexInt n (x - y)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_prime_lt_one (p := p))
  refine { haus' := fun x h => ?_, prec' := fun f h => ?_ }
  · exact Subtype.ext (dist_le_zero.1 (ge_of_tendsto' hlim fun n => (key _ _ _).1 (h n)))
  · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun n => (f n : ℂ_[p])) _
      (fun n m hle => (key _ _ _).1 (h hle)) hlim)
    exact ⟨⟨y, mem_padicComplexInt.2 (le_of_tendsto' hy.norm fun n => mem_padicComplexInt.1 (f n).2)⟩,
      fun n => (key _ _ _).2 (le_of_tendsto (tendsto_const_nhds.dist hy)
        ((eventually_ge_atTop n).mono fun m hle => (key _ _ _).1 (h hle)))⟩

variable (p)

def toComplexInt : PeriodRingTheory.AlgClosureIntegers ℤ_[p] ℚ_[p] →+* 𝓞_ℂ_[p] :=
  ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (integralClosure ℤ_[p] (PadicAlgCl p)).val.toRingHom).codRestrict _
    fun x => mem_padicComplexInt.2 ((PadicComplex.norm_extends p x.1).trans_le (isIntegral_iff_norm.1 x.2))

theorem samePeriods : SamePeriods p (toComplexInt p) := by
  refine samePeriods_of_dense p _ (fun n x => ?_) fun y => ?_
  · refine (pow_dvd_iff_norm mem_padicComplexInt n _).trans (Iff.trans ?_
      (pow_dvd_iff_norm (O := integralClosure ℤ_[p] (PadicAlgCl p)) isIntegral_iff_norm n x).symm)
    rw [← PadicComplex.norm_extends]; rfl
  · obtain ⟨x, hx⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt (y : ℂ_[p])
      (inv_pos.2 (Nat.cast_pos.2 hp.out.pos))
    rw [dist_eq_norm'] at hx
    have h1 : (x : ℂ_[p]) ∈ 𝓞_ℂ_[p] := by
      simpa using add_mem (mem_padicComplexInt.2 (hx.trans inv_prime_lt_one).le) y.2
    refine ⟨⟨x, isIntegral_iff_norm.2 (PadicComplex.norm_extends p x ▸ mem_padicComplexInt.1 h1)⟩, ?_⟩
    rw [← pow_one (p : 𝓞_ℂ_[p])]
    exact (pow_dvd_iff_norm mem_padicComplexInt 1 _).2 (hx.le.trans (pow_one _).ge)

end FontaineMazurTheory.Checks.DeRhamExamples
