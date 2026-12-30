import Gln.PadicHodgeTheory.PeriodRings.FontaineTheta

open WittVector
noncomputable section
namespace PeriodRingTheory

theorem factorPow_evalₐ {S : Type} [CommRing S] (I : Ideal S) {m n : ℕ} (h : m ≤ n)
    (x : AdicCompletion I S) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  induction x using AdicCompletion.induction_on with
  | _ f => simpa using AdicCompletion.Ideal.mk_eq_mk I h f

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))]
  {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C]

theorem mem_fil {x : DeRhamPeriodRingPlus₂ p R} {m : ℕ} :
    x ∈ fil p R m ↔ AdicCompletion.evalₐ (kerThetaP p R) m x = 0 := Iff.rfl

theorem evalₐ_algebraMap (y : AinfP p R) (m : ℕ) :
    AdicCompletion.evalₐ (kerThetaP p R) m (algebraMap _ (DeRhamPeriodRingPlus₂ p R) y) = Ideal.Quotient.mk _ y :=
  AlgHom.commutes _ y

theorem algebraMap_mem_fil {y : AinfP p R} {m : ℕ} :
    algebraMap _ (DeRhamPeriodRingPlus₂ p R) y ∈ fil p R m ↔ y ∈ kerThetaP p R ^ m := by
  rw [mem_fil, evalₐ_algebraMap, Ideal.Quotient.eq_zero_iff_mem]

theorem exists_approx_Ainf_inv_p (x : DeRhamPeriodRingPlus₂ p R) (m : ℕ) :
    ∃ y : AinfP p R, x - algebraMap _ _ y ∈ fil p R m := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (kerThetaP p R) m x)
  exact ⟨y, by rw [mem_fil, map_sub, evalₐ_algebraMap, hy, sub_self]⟩

theorem isUnit_p_Ainf_inv_p : IsUnit (p : AinfP p R) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := AinfP p R) (p : Ainf p R)

theorem isUnit_p_deRhamPlus : IsUnit (p : DeRhamPeriodRingPlus₂ p R) := by
  simpa using isUnit_p_Ainf_inv_p.map (algebraMap (AinfP p R) (DeRhamPeriodRingPlus₂ p R))

theorem mem_fil_of_pow_mul {x : DeRhamPeriodRingPlus₂ p R} {k m : ℕ} (h : (p : DeRhamPeriodRingPlus₂ p R) ^ k * x ∈ fil p R m) :
    x ∈ fil p R m :=
  (Ideal.unit_mul_mem_iff_mem _ (isUnit_p_deRhamPlus.pow k)).1 h

theorem exists_pow_mul (y : AinfP p R) :
    ∃ k a, (p : AinfP p R) ^ k * y = algebraMap (Ainf p R) _ a := by
  obtain ⟨k, a, h⟩ := IsLocalization.Away.surj (p : Ainf p R) y
  exact ⟨k, a, by simpa [mul_comm] using h⟩

variable (p R C) in
theorem exists_thetaP : ∃ θ : DeRhamPeriodRingPlus₂ p R →+* C, (∀ a, θ (iota p R a) = theta p R C a) ∧
    RingHom.ker θ = fil p R 1 := by
  have hp : (p : C) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  let θ : AinfP p R →+* C := IsLocalization.Away.lift (p : Ainf p R)
    (g := theta p R C) (by simpa using hp)
  have hθ : ∀ a, θ (algebraMap _ _ a) = theta p R C a := IsLocalization.Away.lift_eq _ _
  have hker : RingHom.ker θ = kerThetaP p R ^ 1 := by
    rw [pow_one]
    refine le_antisymm (fun y hy => ?_) (Ideal.map_le_iff_le_comap.2 fun a ha => ?_)
    · obtain ⟨k, a, h⟩ := exists_pow_mul y
      rw [← Ideal.unit_mul_mem_iff_mem _ (isUnit_p_Ainf_inv_p.pow k), h]
      refine Ideal.mem_map_of_mem _ ((mem_kerTheta (C := C)).2 ?_)
      rw [← hθ, ← h, map_mul, RingHom.mem_ker.1 hy, mul_zero]
    · simpa [hθ] using mem_kerTheta.1 ha
  refine ⟨(Ideal.Quotient.lift _ θ fun y hy => RingHom.mem_ker.1 (hker ▸ hy)).comp
    (AdicCompletion.evalₐ (kerThetaP p R) 1), fun a => ?_, ?_⟩
  · rw [iota, RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe, evalₐ_algebraMap]
    exact hθ a
  · ext x
    rw [mem_fil, RingHom.mem_ker, RingHom.comp_apply,
      map_eq_zero_iff _ (RingHom.lift_injective_of_ker_le_ideal _ _ hker.le)]
    rfl

variable (p R C) in
def thetaP : DeRhamPeriodRingPlus₂ p R →+* C := (exists_thetaP p R C).choose

variable (p R C) in
def qC : ℚ_[p] →+* C := (thetaP p R C).comp (qp p R)

@[simp] theorem thetaP_iota (a : Ainf p R) : thetaP p R C (iota p R a) = theta p R C a :=
  (exists_thetaP p R C).choose_spec.1 a

theorem mem_fil_one {x : DeRhamPeriodRingPlus₂ p R} : x ∈ fil p R 1 ↔ thetaP p R C x = 0 := by
  rw [← (exists_thetaP p R C).choose_spec.2]; rfl

theorem thetaP_surjective : Function.Surjective (thetaP p R C) := by
  intro c
  have hp : (p : C) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have lim : Filter.Tendsto (fun k : ℕ => ‖(p : C)‖ ^ k * ‖c‖) Filter.atTop (nhds (0 * ‖c‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (IsC.norm_p R)).mul_const _
  obtain ⟨k, hk⟩ := (lim.eventually_le_const (u := 1) (by simp)).exists
  obtain ⟨x, hx⟩ := exists_sharp (p := p) (R := R) ((p : C) ^ k * c) (by simpa using hk)
  obtain ⟨q, hq⟩ := (isUnit_p_deRhamPlus (p := p) (R := R)).pow k |>.exists_left_inv
  refine ⟨q * iota p R (teichmuller p x), ?_⟩
  have hq' := congrArg (thetaP p R C) hq
  have hx' : theta p R C (teichmuller p x) = p ^ k * c := hx
  simp only [map_mul, map_pow, map_natCast, map_one] at hq'
  rw [map_mul, thetaP_iota, hx', ← mul_assoc, hq', one_mul]

theorem qp_coe_eq_zp (x : ℤ_[p]) : qp p R x = zp p R x := IsLocalization.lift_eq _ x

theorem norm_padicToCompletion_le_one {x : ℚ_[p]} (h : ‖x‖ ≤ 1) : ‖qC p R C x‖ ≤ 1 := by
  have : qp p R x = zp p R ⟨x, h⟩ := qp_coe_eq_zp ⟨x, h⟩
  rw [qC, RingHom.comp_apply, this]
  exact (congrArg _ (thetaP_iota _)).trans_le (norm_theta_le _)

theorem eq_zero_of_mem_fil {x : DeRhamPeriodRingPlus₂ p R} (h : ∀ m, x ∈ fil p R m) : x = 0 :=
  AdicCompletion.ext_evalₐ fun m => by rw [mem_fil.1 (h m), map_zero]

theorem fil_anti : Antitone (fil p R) := fun m n h x hx => by
  rw [mem_fil, ← factorPow_evalₐ _ h, mem_fil.1 hx, map_zero]

theorem exists_fil_lim (x : ℕ → DeRhamPeriodRingPlus₂ p R) (h : ∀ m, x (m + 1) - x m ∈ fil p R m) :
    ∃ y, ∀ m, y - x m ∈ fil p R m := by
  choose y hy using fun m => exists_approx_Ainf_inv_p (x m) m
  have hc : ∀ m, y m ≡ y (m + 1) [SMOD (kerThetaP p R ^ m • ⊤ : Ideal (AinfP p R))] := fun m => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← algebraMap_mem_fil, map_sub]
    convert sub_mem (sub_mem (fil_anti m.le_succ (hy (m + 1))) (hy m)) (h m) using 1
    ring
  refine ⟨AdicCompletion.mk _ _ (AdicCompletion.AdicCauchySequence.mk _ _ y hc), fun m => ?_⟩
  have := hy m
  rw [mem_fil, map_sub, sub_eq_zero, evalₐ_algebraMap] at this
  rw [mem_fil, map_sub, this, AdicCompletion.evalₐ_mk]
  exact sub_self _

theorem exists_iota_approx (x : DeRhamPeriodRingPlus₂ p R) (m : ℕ) :
    ∃ k a, (p : DeRhamPeriodRingPlus₂ p R) ^ k * x - iota p R a ∈ fil p R m := by
  obtain ⟨y, hy⟩ := exists_approx_Ainf_inv_p x m
  obtain ⟨k, a, h⟩ := exists_pow_mul y
  refine ⟨k, a, ?_⟩
  convert Ideal.mul_mem_left _ ((p : DeRhamPeriodRingPlus₂ p R) ^ k) hy using 1
  simp [iota, ← h, mul_sub]

theorem deRhamPlus_hom_ext {f g : DeRhamPeriodRingPlus₂ p R →+* DeRhamPeriodRingPlus₂ p R} (hf : ∀ m, ∀ x ∈ fil p R m, f x ∈ fil p R m)
    (hg : ∀ m, ∀ x ∈ fil p R m, g x ∈ fil p R m) (h : ∀ a, f (iota p R a) = g (iota p R a)) :
    f = g := by
  ext1 x
  refine sub_eq_zero.1 (eq_zero_of_mem_fil fun m => ?_)
  obtain ⟨k, a, ha⟩ := exists_iota_approx x m
  refine mem_fil_of_pow_mul (k := k) ?_
  convert sub_mem (hf m _ ha) (hg m _ ha) using 1
  simp [h, mul_sub]

section
variable (C)
include C

theorem fil_eq_span {ξ : Ainf p R} (h : kerTheta p R = Ideal.span {ξ}) (m : ℕ) :
    fil p R m = Ideal.span {iota p R ξ ^ m} := by
  have hI : kerThetaP p R = Ideal.span {algebraMap _ _ ξ} := by
    rw [kerThetaP, h, Ideal.map_span, Set.image_singleton]
  refine le_antisymm (fun x hx => ?_) ?_
  · have hx' : x ∈ (AdicCompletion.eval (kerThetaP p R) (AinfP p R) m).ker := by
      rw [LinearMap.mem_ker, ← AdicCompletion.factor_evalₐ_eq_eval _ x (by simp), mem_fil.1 hx,
        map_zero]
    rw [← AdicCompletion.pow_smul_top_eq_ker_eval (hI ▸ Submodule.fg_span_singleton _),
      Ideal.smul_top_eq_map] at hx'
    have hm : (kerThetaP p R ^ m).map (algebraMap _ (DeRhamPeriodRingPlus₂ p R)) = Ideal.span {iota p R ξ ^ m} := by
      rw [congrArg (· ^ m) hI, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton,
        map_pow]
      rfl
    exact hm ▸ hx'
  · rw [Ideal.span_singleton_le_iff_mem, iota, RingHom.comp_apply, ← map_pow, algebraMap_mem_fil]
    exact Ideal.pow_mem_pow (hI.ge (Ideal.mem_span_singleton_self _)) m

variable (p R) in
theorem exists_xi : ∃ ξ : Ainf p R, ξ ≠ 0 ∧ kerTheta p R = Ideal.span {ξ} := by
  obtain ⟨ϖ, h⟩ := exists_sharp (p := p) (R := R) (p : C) (IsC.norm_p R).le
  refine ⟨_, fun h0 => ?_, kerTheta_eq_span_sub h⟩
  have h1 := congrArg (·.coeff 0) (sub_eq_zero.1 h0)
  simp only [teichmuller_coeff_zero, coeff_p_zero] at h1
  exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero (h ▸ sharp_eq_zero.2 h1)

theorem fil_eq_pow (m : ℕ) : fil p R m = fil p R 1 ^ m := by
  obtain ⟨ξ, -, h⟩ := exists_xi p R C
  rw [fil_eq_span C h, fil_eq_span C h, pow_one, Ideal.span_singleton_pow]

theorem iota_mem_fil {a : Ainf p R} {m : ℕ} :
    iota p R a ∈ fil p R m ↔ a ∈ kerTheta p R ^ m := by
  rw [iota, RingHom.comp_apply, algebraMap_mem_fil, kerThetaP, ← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (p : Ainf p R))]
  refine ⟨?_, fun h => ⟨1, one_mem _, by simpa using h⟩⟩
  rintro ⟨_, ⟨k, rfl⟩, h⟩
  exact mem_kerTheta_pow_of_mul C h

theorem iota_injective : Function.Injective (iota p R) :=
  (injective_iff_map_eq_zero _).2 fun _ h => eq_zero_of_mem_kerTheta_pow C fun _ =>
    (iota_mem_fil C).1 (h ▸ zero_mem _)

theorem isAdicComplete_fil : IsAdicComplete (fil p R 1) (DeRhamPeriodRingPlus₂ p R) where
  haus' x h := eq_zero_of_mem_fil fun m => by
    simpa [SModEq.zero, ← fil_eq_pow C] using h m
  prec' x h := by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← fil_eq_pow C] at h ⊢
    obtain ⟨y, hy⟩ := exists_fil_lim x fun m => by simpa using neg_mem (h m.le_succ)
    exact ⟨y, fun m => by simpa using neg_mem (hy m)⟩

theorem isUnit_of_not_mem_fil {x : DeRhamPeriodRingPlus₂ p R} (h : x ∉ fil p R 1) : IsUnit x := by
  have := isAdicComplete_fil (p := p) (R := R) C
  rw [mem_fil_one (C := C)] at h
  obtain ⟨y, hy⟩ := thetaP_surjective (p := p) (R := R) (thetaP p R C x)⁻¹
  refine isUnit_of_mul_isUnit_left (y := y) (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ ?_)
  refine IsAdicComplete.le_jacobson_bot (fil p R 1) ((mem_fil_one (C := C)).2 ?_)
  simp [hy, h]

variable (p R) in
theorem exists_uniformizer_deRhamPlus : ∃ ξ : Ainf p R, kerTheta p R = Ideal.span {ξ} ∧
    iota p R ξ ∈ nonZeroDivisors _ ∧
      ∀ x : DeRhamPeriodRingPlus₂ p R, x ≠ 0 → ∃ n, Associated (iota p R ξ ^ n) x := by
  classical
  obtain ⟨ξ, h0, h⟩ := exists_xi p R C
  have := isDomain_tilt (p := p) (R := R) C
  refine ⟨ξ, h, mem_nonZeroDivisors_iff_left.2 fun x hx => eq_zero_of_mem_fil fun m => ?_,
    fun x hx => ?_⟩
  · obtain ⟨k, a, ha⟩ := exists_iota_approx x (m + 1)
    have h1 : iota p R (ξ * a) ∈ fil p R (m + 1) := by
      convert neg_mem (Ideal.mul_mem_left _ (iota p R ξ) ha) using 1
      rw [map_mul]
      linear_combination (p : DeRhamPeriodRingPlus₂ p R) ^ k * hx
    rw [iota_mem_fil C, h, Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_succ',
      mul_dvd_mul_iff_left h0, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← h,
      ← iota_mem_fil C] at h1
    refine mem_fil_of_pow_mul (k := k) ?_
    simpa using add_mem (fil_anti m.le_succ ha) h1
  · have hn : ∃ n, x ∉ fil p R (n + 1) := by
      by_contra! hn
      exact hx (eq_zero_of_mem_fil fun m => fil_anti m.le_succ (hn m))
    have h1 : x ∈ fil p R (Nat.find hn) := by
      rcases h2 : Nat.find hn with _ | n
      · simp [fil_eq_span C h]
      · exact not_not.1 (Nat.find_min hn (by omega))
    have h2 := Nat.find_spec hn
    rw [fil_eq_span C h, Ideal.mem_span_singleton] at h1 h2
    obtain ⟨u, hu⟩ := h1
    have hU : IsUnit u := isUnit_of_not_mem_fil C fun hu1 => h2 (by
      rw [fil_eq_span C h, Ideal.mem_span_singleton, pow_one] at hu1
      rw [pow_succ]
      exact (mul_dvd_mul_left _ hu1).trans hu.symm.dvd)
    exact ⟨_, hU.unit, hu.symm⟩

theorem isDomain_deRhamPlus : IsDomain (DeRhamPeriodRingPlus₂ p R) := by
  obtain ⟨ξ, -, h0, h⟩ := exists_uniformizer_deRhamPlus p R C
  have := (thetaP p R C).domain_nontrivial
  have : NoZeroDivisors (DeRhamPeriodRingPlus₂ p R) := ⟨fun {x y} hxy => by
    refine or_iff_not_imp_left.2 fun hx => ?_
    obtain ⟨n, u, rfl⟩ := h x hx
    exact (mul_mem (pow_mem h0 n) u.isUnit.mem_nonZeroDivisors).1 y hxy⟩
  exact NoZeroDivisors.to_isDomain _

theorem isDiscreteValuationRing_deRhamPlus [IsDomain (DeRhamPeriodRingPlus₂ p R)] : IsDiscreteValuationRing (DeRhamPeriodRingPlus₂ p R) := by
  obtain ⟨ξ, hξ, h0, h⟩ := exists_uniformizer_deRhamPlus p R C
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨iota p R ξ, Prime.irreducible ?_, fun {x} => h x⟩
  rw [← Ideal.span_singleton_prime (nonZeroDivisors.ne_zero h0), ← pow_one (iota p R ξ),
    ← fil_eq_span C hξ, ← (exists_thetaP p R C).choose_spec.2]
  exact RingHom.ker_isPrime _

theorem mem_fil_of_forall {x : DeRhamPeriodRingPlus₂ p R} {m : ℕ}
    (h : ∀ k : ℕ, ∃ a, x - (p : DeRhamPeriodRingPlus₂ p R) ^ k * iota p R a ∈ fil p R m) : x ∈ fil p R m := by
  obtain ⟨ξ, hξ, h0, -⟩ := exists_uniformizer_deRhamPlus p R C
  induction m with
  | zero => simp [fil_eq_span C hξ]
  | succ m ih =>
    have hx := ih fun k => (h k).imp fun a ha => fil_anti m.le_succ ha
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 (fil_eq_span C hξ m ▸ hx)
    have hy : ∀ k, ‖thetaP p R C y‖ ≤ ‖(p : C)‖ ^ k := fun k => by
      obtain ⟨a, ha⟩ := h k
      have ha' : iota p R a ∈ fil p R m := mem_fil_of_pow_mul (k := k) (by
        simpa using sub_mem hx (fil_anti m.le_succ ha))
      rw [iota_mem_fil C, hξ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha'
      obtain ⟨b, rfl⟩ := ha'
      rw [fil_eq_span C hξ, Ideal.mem_span_singleton] at ha
      obtain ⟨c, hc⟩ := ha
      have hb : y - p ^ k * iota p R b = iota p R ξ * c :=
        (mul_cancel_left_mem_nonZeroDivisors (pow_mem h0 m)).1 (by
          rw [map_mul, map_pow] at hc
          linear_combination hc)
      have h1 : theta p R C ξ = 0 := mem_kerTheta.1 (hξ.ge (Ideal.mem_span_singleton_self _))
      have h2 := congrArg (thetaP p R C) hb
      simp only [map_sub, map_mul, map_pow, map_natCast, thetaP_iota, h1, zero_mul,
        sub_eq_zero] at h2
      rw [h2, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (norm_theta_le _)
    have hy0 : y ∈ fil p R 1 := (mem_fil_one (C := C)).2 (norm_le_zero_iff.1 (ge_of_tendsto'
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (IsC.norm_p R)) hy))
    rw [fil_eq_pow C, pow_succ, ← fil_eq_pow C]
    refine Ideal.mul_mem_mul ?_ hy0
    rw [fil_eq_span C hξ]
    exact Ideal.mem_span_singleton_self _

end

theorem coeff_tiltMap (σ : R →+* R) {x : PreTilt R p} {n : ℕ} {r : R}
    (h : Ideal.Quotient.mk _ r = PreTilt.coeff n x) :
    PreTilt.coeff n (tiltMap p R σ x) = Ideal.Quotient.mk _ (σ r) :=
  (Perfection.coeff_map _ _ x n).trans (congrArg _ h.symm)

theorem ainfMap_mem_kerTheta (σ : R →+* R) {a : Ainf p R} (h : a ∈ kerTheta p R) :
    ainfMap p R σ a ∈ kerTheta p R := by
  simp only [kerTheta, Ideal.mem_iInf, RingHom.mem_ker] at h ⊢
  intro n
  have h0 := h n
  simp only [fontaineThetaModPPow, RingHom.comp_apply] at h0 ⊢
  obtain ⟨y, hy⟩ := map_surjective (p := p) _ Ideal.Quotient.mk_surjective (map (PreTilt.coeff 0)
    (map ((_root_.frobeniusEquiv (PreTilt R p) p).symm ^ n : PreTilt R p →+* PreTilt R p) a))
  have hσ : map (PreTilt.coeff 0) (map ((_root_.frobeniusEquiv (PreTilt R p) p).symm ^ n :
      PreTilt R p →+* PreTilt R p) (ainfMap p R σ a)) =
      map (Ideal.Quotient.mk _) (map σ y) := by
    ext k
    simpa [ainfMap_eq] using coeff_tiltMap σ (n := n) (by simpa using congrArg (·.coeff k) hy)
  rw [← hy, ghostComponentModPPow_map_mk] at h0
  have hg : ghostComponent n (map σ y) = σ (ghostComponent n y) := by
    simp [ghostComponent_apply, aeval_wittPolynomial]
  rw [hσ, ghostComponentModPPow_map_mk, hg]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h0 ⊢
  simpa using map_dvd σ h0

theorem exists_lift (σ : R →+* R) : ∃ f : DeRhamPeriodRingPlus₂ p R →+* DeRhamPeriodRingPlus₂ p R,
    (∀ x, f (iota p R x) = iota p R (ainfMap p R σ x)) ∧
      ∀ m, ∀ x ∈ fil p R m, f x ∈ fil p R m := by
  let f : AinfP p R →+* AinfP p R := IsLocalization.Away.lift (p : Ainf p R)
    (g := (algebraMap _ _).comp (ainfMap p R σ)) (by simpa using isUnit_p_Ainf_inv_p)
  have hf : ∀ a, f (algebraMap _ _ a) = algebraMap _ _ (ainfMap p R σ a) :=
    IsLocalization.Away.lift_eq _ _
  have h1 : kerThetaP p R ≤ (kerThetaP p R).comap f :=
    Ideal.map_le_iff_le_comap.2 fun a ha => by
      rw [Ideal.mem_comap, Ideal.mem_comap, hf]
      exact Ideal.mem_map_of_mem _ (ainfMap_mem_kerTheta σ ha)
  have hn : ∀ n, kerThetaP p R ^ n ≤ (kerThetaP p R ^ n).comap f := fun n =>
    (Ideal.pow_right_mono h1 n).trans (Ideal.le_comap_pow _ n)
  refine ⟨AdicCompletion.liftRingHom _ (fun n => (Ideal.quotientMap _ f (hn n)).comp
    (AdicCompletion.evalₐ (kerThetaP p R) n)) fun {m n} h => ?_, fun x => ?_, fun m x hx => ?_⟩
  · ext1 x
    simp only [RingHom.comp_apply, RingHom.coe_coe, ← factorPow_evalₐ _ h x]
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (kerThetaP p R) n x)
    simp [← hy]
  · refine AdicCompletion.ext_evalₐ fun n => ?_
    simp [iota, evalₐ_algebraMap, hf]
  · simp [mem_fil, mem_fil.1 hx]

variable {G : Type} [Group G] [MulSemiringAction G R]

instance instMulSemiringActionPreTilt : MulSemiringAction G (PreTilt R p) where
  smul g x := tiltMap p R (MulSemiringAction.toRingHom G R g) x
  one_smul x := Perfection.ext fun n => by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
    exact (coeff_tiltMap _ hr).trans ((congrArg _ (one_smul G r)).trans hr)
  mul_smul g h x := Perfection.ext fun n => by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
    exact (coeff_tiltMap _ hr).trans ((congrArg _ (mul_smul g h r)).trans
      (coeff_tiltMap (MulSemiringAction.toRingHom G R g)
        (coeff_tiltMap (MulSemiringAction.toRingHom G R h) hr).symm).symm)
  smul_zero g := map_zero _
  smul_add g := map_add _
  smul_one g := map_one _
  smul_mul g := map_mul _

theorem sharp_smul [MulSemiringAction G C] [IsAct G R C] (g : G) (x : PreTilt R p) :
    sharp p R C (g • x) = g • sharp p R C x :=
  sharp_tiltMap g x

variable (p R G) in
theorem exists_deRhamPlusAction : ∃ a : G →* (DeRhamPeriodRingPlus₂ p R ≃+* DeRhamPeriodRingPlus₂ p R),
    (∀ g x, a g (iota p R x) = iota p R (ainfMap p R (MulSemiringAction.toRingHom G R g) x)) ∧
      ∀ g m, ∀ x ∈ fil p R m, a g x ∈ fil p R m := by
  choose f hf hfil using fun g : G => exists_lift (p := p) (MulSemiringAction.toRingHom G R g)
  have hmul : ∀ g h, (f g).comp (f h) = f (g * h) := fun g h =>
    deRhamPlus_hom_ext (fun m x hx => hfil g m _ (hfil h m x hx)) (hfil _) fun a => by
      rw [RingHom.comp_apply, hf, hf, hf]
      refine congrArg _ (WittVector.ext fun n => Perfection.ext fun k => ?_)
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff k (a.coeff n))
      exact (coeff_tiltMap _ (coeff_tiltMap _ hr).symm).trans
        ((congrArg _ (mul_smul g h r).symm).trans
          (coeff_tiltMap (MulSemiringAction.toRingHom G R (g * h)) hr).symm)
  have hone : f 1 = RingHom.id _ := deRhamPlus_hom_ext (hfil _) (fun _ _ hx => hx) fun a => by
    rw [hf]
    refine congrArg (iota p R) (WittVector.ext fun n => Perfection.ext fun k => ?_)
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff k (a.coeff n))
    exact (coeff_tiltMap _ hr).trans ((congrArg _ (one_smul G r)).trans hr)
  exact ⟨MonoidHom.mk' (fun g => RingEquiv.ofRingHom (f g) (f g⁻¹) (by simp [hmul, hone])
    (by simp [hmul, hone])) fun g h => RingEquiv.ext fun x => congr($((hmul g h).symm) x), hf, hfil⟩

variable (p R) in
def deRhamPlusAction : G →* (DeRhamPeriodRingPlus₂ p R ≃+* DeRhamPeriodRingPlus₂ p R) := (exists_deRhamPlusAction p R G).choose

variable (p R) in
def act : G →* (BdR p R ≃+* BdR p R) :=
  (IsFractionRing.ringEquivOfRingEquivHom (DeRhamPeriodRingPlus₂ p R) (BdR p R)).comp (deRhamPlusAction p R)

theorem deRhamPlusAction_iota (g : G) (x : Ainf p R) :
    deRhamPlusAction p R g (iota p R x) = iota p R (ainfMap p R (MulSemiringAction.toRingHom G R g) x) :=
  (exists_deRhamPlusAction p R G).choose_spec.1 g x

theorem deRhamPlusAction_mem_fil (g : G) {m : ℕ} {x : DeRhamPeriodRingPlus₂ p R} (h : x ∈ fil p R m) :
    deRhamPlusAction p R g x ∈ fil p R m := (exists_deRhamPlusAction p R G).choose_spec.2 g m x h

theorem act_toB (g : G) (x : DeRhamPeriodRingPlus₂ p R) : act p R g (toB p R x) = toB p R (deRhamPlusAction p R g x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ x

theorem deRhamPlusAction_padic (g : G) (x : ℚ_[p]) : deRhamPlusAction p R g (qp p R x) = qp p R x := by
  suffices ((deRhamPlusAction p R g : _ →+* _).comp (qp p R)) = qp p R from congr($this x)
  refine IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun z => ?_)
  change deRhamPlusAction p R g (qp p R z) = qp p R z
  simp only [qp_coe_eq_zp, zp, RingHom.comp_apply, deRhamPlusAction_iota, ainfMap_eq]
  congr 1
  ext1 n
  exact congr($(RingHom.ext_zmod ((tiltMap p R _).comp _) _) _)

theorem theta_deRhamPlusAction [MulSemiringAction G C] [IsAct G R C] (g : G) (x : DeRhamPeriodRingPlus₂ p R) :
    thetaP p R C (deRhamPlusAction p R g x) = g • thetaP p R C x := by
  obtain ⟨k, a, h⟩ := exists_iota_approx x 1
  have h1 := (mem_fil_one (C := C)).1 h
  have h2 := (mem_fil_one (C := C)).1 (deRhamPlusAction_mem_fil g h)
  simp only [map_sub, map_mul, map_pow, map_natCast, deRhamPlusAction_iota, thetaP_iota, theta_ainfMap,
    sub_eq_zero] at h1 h2
  refine mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) ?_
  rw [h2, ← h1]
  have hp : g • (p : C) = p := map_natCast (MulSemiringAction.toRingHom G C g) p
  rw [smul_mul', smul_pow', hp]

variable (C) in
include C in
theorem isLift_iff (g : G) (φ : BdR p R →+* BdR p R) :
    IsLift p R (MulSemiringAction.toRingHom G R g) φ ↔ φ = (act p R g : _ →+* _) := by
  refine ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
  · have inj : Function.Injective (toB p R) := IsFractionRing.injective _ _
    have hφ : ∀ x, φ (toB p R x) ∈ (toB p R).range := fun x => by
      obtain ⟨k, a, h⟩ := exists_iota_approx x 1
      obtain ⟨y, -, hy⟩ := h2 _ h
      obtain ⟨q, hq⟩ := (isUnit_p_deRhamPlus (p := p) (R := R)).pow k |>.exists_left_inv
      have hq' := congrArg (toB p R) hq
      simp only [RingHom.map_sub, RingHom.map_mul, RingHom.map_pow, map_natCast, RingHom.map_one,
        h1] at hy hq'
      refine ⟨q * (y + iota p R (ainfMap p R (MulSemiringAction.toRingHom G R g) a)), ?_⟩
      rw [RingHom.map_mul, RingHom.map_add]
      linear_combination φ (toB p R x) * hq' - toB p R q * hy
    choose f hf using hφ
    let F : DeRhamPeriodRingPlus₂ p R →+* DeRhamPeriodRingPlus₂ p R :=
      { toFun := f
        map_one' := inj (by simp only [hf, RingHom.map_one])
        map_zero' := inj (by simp only [hf, RingHom.map_zero])
        map_mul' := fun x y => inj (by simp only [hf, RingHom.map_mul])
        map_add' := fun x y => inj (by simp only [hf, RingHom.map_add]) }
    have hF : fil p R 1 ≤ (fil p R 1).comap F := fun x hx => by
      obtain ⟨y, hy, h⟩ := h2 x hx
      rwa [← inj ((hf x).trans h)] at hy
    have hFa : F = (deRhamPlusAction p R g : _ →+* _) := deRhamPlus_hom_ext
      (fun m x hx => by
        rw [fil_eq_pow C] at hx ⊢
        exact Ideal.le_comap_pow _ m (Ideal.pow_right_mono hF m hx))
      (fun m x hx => deRhamPlusAction_mem_fil g hx)
      fun a => inj ((hf _).trans ((h1 a).trans (congrArg _ (deRhamPlusAction_iota g a).symm)))
    refine IsLocalization.ringHom_ext (nonZeroDivisors (DeRhamPeriodRingPlus₂ p R)) (RingHom.ext fun x => ?_)
    exact (hf x).symm.trans ((congrArg _ congr($hFa x)).trans (act_toB g x).symm)
  · rintro rfl
    exact ⟨fun a => (act_toB g _).trans (congrArg _ (deRhamPlusAction_iota g a)),
      fun x hx => ⟨_, deRhamPlusAction_mem_fil g hx, act_toB g x⟩⟩

variable (C) in
include C in
theorem admissible_iff {d : ℕ} (B : Subring (BdR p R)) (H : Subgroup G)
    (ρ : G →* GL (Fin d) ℚ_[p]) : Admissible p R B H ρ ↔
      ∃ M N : Matrix (Fin d) (Fin d) (BdR p R), (∀ i j, M i j ∈ B) ∧ (∀ i j, N i j ∈ B) ∧
        M * N = 1 ∧ ∀ g ∈ H, deRhamRepMatrix p R ρ g * M.map (act p R g) = M := by
  simp only [Admissible, isLift_iff C, forall_eq]
  rfl

theorem cAdmissible_iff [MulSemiringAction G C] [IsAct G R C] {d : ℕ}
    (ρ : G →* GL (Fin d) ℚ_[p]) : CAdmissible p R ρ ↔
      ∃ M : Matrix (Fin d) (Fin d) C, M.det ≠ 0 ∧ ∀ g,
        (ρ g : Matrix (Fin d) (Fin d) ℚ_[p]).map (qC p R C) * M.map (g • ·) = M := by
  have key : ∀ (M : Matrix (Fin d) (Fin d) (DeRhamPeriodRingPlus₂ p R)) g i j, (∃ y ∈ fil p R 1,
      (deRhamRepMatrix p R ρ g * (M.map (toB p R)).map (act p R g : BdR p R →+* BdR p R) -
        M.map (toB p R) :) i j = toB p R y) ↔ ((ρ g : Matrix (Fin d) (Fin d) ℚ_[p]).map (qC p R C) *
          (M.map (thetaP p R C)).map (g • ·)) i j = M.map (thetaP p R C) i j := fun M g i j => by
    have h : (deRhamRepMatrix p R ρ g * (M.map (toB p R)).map (act p R g : BdR p R →+* BdR p R) -
        M.map (toB p R) :) i j = toB p R (∑ k, qp p R (ρ g i k) * deRhamPlusAction p R g (M k j) - M i j) := by
      simp [deRhamRepMatrix, Matrix.mul_apply, act_toB]
    simp only [h, (IsFractionRing.injective (DeRhamPeriodRingPlus₂ p R) (BdR p R)).eq_iff, exists_eq_right']
    simp [mem_fil_one (C := C), theta_deRhamPlusAction, Matrix.mul_apply, qC, sub_eq_zero]
  simp only [CAdmissible, isLift_iff C, forall_eq, key, Matrix.ext_iff]
  simp only [mem_fil_one (C := C), RingHom.map_det]
  refine ⟨fun ⟨M, h⟩ => ⟨_, h⟩, fun ⟨M, h⟩ => ?_⟩
  choose s hs using thetaP_surjective (p := p) (R := R) (C := C)
  have : (M.map s).map (thetaP p R C) = M := by
    ext
    simp [hs]
  exact ⟨M.map s, by simpa only [RingHom.mapMatrix_apply, this] using h⟩

end PeriodRingTheory
