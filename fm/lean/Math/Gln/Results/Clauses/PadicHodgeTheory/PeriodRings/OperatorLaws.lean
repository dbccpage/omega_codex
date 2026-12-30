import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Steps
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix PadicHodge Polynomial

namespace MainClauses.ArithmeticGeometry.Ring

variable (p : ℕ) [Fact p.Prime]

theorem finite_of_isOpen {K : PadicCoeffField p} (h : IsOpen (K.fixingSubgroup : Set (Γ p))) : FiniteDimensional ℚ_[p] K :=
  (InfiniteGalois.isOpen_iff_finite K).1 h

theorem words : St_words p := by
  have rep (n : ℕ) (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p)) : IsRepL K.fixingSubgroup ρ ↔ IsRep K ρ :=
    ⟨fun h => ⟨finite_of_isOpen p h.1, h.2.1, h.2.2⟩, fun h => ⟨have := h.1; K.fixingSubgroup_isOpen, h.2, h.3⟩⟩
  refine ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, rep,
    fun n K ρ => ⟨and_congr_left' (rep n K ρ), and_congr_left' (rep n K ρ), and_congr_left' (rep n K ρ)⟩,
    fun n K ρ r N => and_congr (rep n K ρ) ⟨?_, ?_⟩⟩
  · rintro ⟨H, W, op, le, h⟩
    have e : (IntermediateField.fixedField H).fixingSubgroup = H :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen op⟩
    refine ⟨IntermediateField.fixedField H, W, (IntermediateField.le_iff_le _ _).2 le, finite_of_isOpen p (by rwa [e]), ?_⟩
    rw [e]
    exact h
  · rintro ⟨L, W, le, fin, h⟩
    exact ⟨L.fixingSubgroup, W, L.fixingSubgroup_isOpen, IntermediateField.fixingSubgroup_antitone le, h⟩

namespace LawsAux

variable {p}

theorem ext (F G : Acris p →+* Acris p) (h : ∀ a : Ainf p, F (algebraMap _ _ a) = G (algebraMap _ _ a)) : F = G :=
  RingHom.ext (W.C_ext W.acris_eq_zero_of_p_mul_eq_zero₂ (fun _ => C_haus) F G h)

theorem bijective_iR_padicInt : Function.Bijective (iR p ℤ_[p]) := by
  obtain ⟨I, e, c, h⟩ := (coord (p := p) ℤ_[p] G.coef_padicInt₂).ex
  have : Finite I := G.coord_fin h (V := ℚ_[p]) (Algebra.linearMap ℤ_[p] ℚ_[p]) Subtype.val_injective
  have := Fintype.ofFinite I
  refine ⟨(injective_iff_map_eq_zero _).2 fun b hb => ?_, fun r => ⟨∑ i, c r i * algebraMap _ _ (e i), ?_⟩⟩
  · rcases isEmpty_or_nonempty I with _ | ⟨⟨i⟩⟩
    · exact absurd (coeffToCompletedAinf_injective G.coef_padicInt₂ (h.inj (Subsingleton.elim _ _))) (zero_ne_one (α := ℤ_[p]))
    · have := h.lin b (aR p _ (e i)) i
      rw [hb, zero_mul, map_zero, h.base] at this
      simpa using this.symm
  · conv_rhs => rw [G.coord_sum h r]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ← aR_alg]; rfl

theorem exists_psi : ∃ ψ : AmaxWithCoefficients p ℤ_[p] →+* Acris p, (∀ b, ψ (aM p _ (iR p _ b)) = algebraMap _ _ (φA b)) ∧
    ∀ z, ψ (cM p _ z) = extA good_φ z := by
  have := acris_isAdicComplete_span_p (p := p)
  let u := RingEquiv.ofBijective _ (bijective_iR_padicInt (p := p))
  have hu (b) : u.symm (iR p _ b) = b := u.symm_apply_apply b
  obtain ⟨ψ, hψ⟩ := W.ex_M (A := ℤ_[p]) W.acris_eq_zero_of_p_mul_eq_zero₂ (((algebraMap (Ainf p) (Acris p)).comp φA.toRingHom).comp u.symm.toRingHom) fun b hb => by
    change _ ∣ algebraMap (Ainf p) (Acris p) (φA (u.symm (iR p _ b)))
    rw [hu]
    exact W.φJ hb
  have key (b) : ψ (aM p _ (iR p _ b)) = algebraMap _ _ (φA b) := (hψ _).trans (congrArg (fun x => algebraMap (Ainf p) (Acris p) (φA x)) (hu b))
  exact ⟨ψ, key, RingHom.congr_fun (ext (ψ.comp (cM p _)) (extA good_φ) fun a => by rw [RingHom.comp_apply, cM_alg, key, ainfExtension_algebraMap_of_good])⟩

theorem assoc {e : Fl p} (h : e.untilt = 1) : Associated (p * logT e) (algebraMap (Ainf p) (Acris p) (φA (tm e - 1))) := by
  obtain ⟨ψ, key, hψ⟩ := exists_psi (p := p)
  obtain ⟨u, unit, eq⟩ := log_unit (A := ℤ_[p]) h
  have := congrArg ψ eq
  rw [hψ, frobenius_logTeichmuller h, map_mul, key] at this
  rw [this]
  exact associated_mul_unit_left _ _ (unit.map ψ)

theorem mu_mem : mu p ∈ muSet p := ⟨ep p ^ p, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, sub_ne_zero.1 eps_ne, rfl⟩

theorem unit_pt : IsUnit (algebraMap (Acris p) (Bcris p) (p * tC p)) :=
  ((assoc untilt_epsilonRoot_pow_eq_one_and_ne_one.1).map (algebraMap (Acris p) (Bcris p))).isUnit_iff.2 (W.mu_unit (good_φ.mu _ mu_mem))

theorem unit_p : IsUnit (p : Bcris p) := by
  have := unit_pt (p := p)
  rw [map_mul, map_natCast] at this
  exact isUnit_of_mul_isUnit_left this

theorem unit_t : IsUnit (algebraMap (Acris p) (Bcris p) (tC p)) := by
  have := unit_pt (p := p)
  rw [map_mul] at this
  exact isUnit_of_mul_isUnit_right this

theorem p_dvd : ∃ N, (p : Acris p) ∣ tC p ^ N := by
  obtain ⟨ψ, key, -⟩ := exists_psi (p := p)
  obtain ⟨U, eq, N, dvd⟩ := ex_mu_div (p := p) (A := ℤ_[p])
  obtain ⟨w, hw⟩ := (assoc (p := p) untilt_epsilonRoot_pow_eq_one_and_ne_one.1).symm.dvd
  have one := congrArg ψ eq
  rw [key, map_mul, map_natCast] at one
  have two : tC p = ψ U * w := sub_eq_zero.1 (W.acris_eq_zero_of_p_mul_eq_zero₂ _ (by
    rw [mul_sub, ← mul_assoc, ← one]; exact sub_eq_zero.2 hw))
  have three := map_dvd ψ dvd
  rw [map_natCast, map_pow] at three
  exact ⟨N, by rw [two, mul_pow]; exact three.mul_right _⟩

theorem mu_dvd {y} (h : y ∈ muSet p) : ∃ N, algebraMap (Ainf p) (Acris p) y ∣ tC p ^ N := by
  obtain ⟨e, he, ne, rfl⟩ := h
  obtain ⟨a, ha⟩ := exists_padicInt_untilt_rt_eq_ep_pow e he
  have a0 : a ≠ 0 := by
    rintro rfl
    have := tilt_isAdicComplete_span_pb (p := p)
    exact ne (sub_eq_zero.1 (haus_dvd (pb p) fun k => by simpa using pFlat_pow_dvd_sub_of_untilt_root_eq (ha k)))
  obtain ⟨N, hN⟩ := p_dvd (p := p)
  have one : algebraMap (Ainf p) (Acris p) (tm e - 1) ∣ p * logT e := by
    refine (_root_.map_dvd _ ?_).trans (assoc he).symm.dvd
    rw [map_sub, map_one, frobenius_teichmuller_ainf₂, ← tm_sub_one_mul_xt]
    exact dvd_mul_right _ _
  have two : a ∣ (p : ℤ_[p]) ^ a.valuation := by
    conv_lhs => rw [PadicInt.unitCoeff_spec a0]
    exact Units.mul_left_dvd.2 dvd_rfl
  have three := map_dvd ((algebraMap (Ainf p) (Acris p)).comp (algebraMap ℤ_[p] (Ainf p))) two
  rw [map_pow, map_natCast] at three
  refine ⟨N + (N * a.valuation + 1), one.trans ?_⟩
  rw [logTeichmuller_eq_padicInt_mul_t a ha, pow_add, pow_succ, pow_mul]
  exact mul_dvd_mul hN (mul_dvd_mul_right (three.trans (pow_dvd_pow_of_dvd hN _)) _)

theorem away : IsLocalization.Away (tC p) (Bcris p) := by
  have dvd (y : muMon p) : ∃ N, y.val ∣ tC p ^ N := by
    obtain ⟨_, y, hy, rfl⟩ := y
    induction hy using Submonoid.closure_induction with
    | mem y hy => exact mu_dvd hy
    | one => exact ⟨0, by simp⟩
    | mul a b _ _ h h' =>
      obtain ⟨m, h⟩ := h
      obtain ⟨n, h'⟩ := h'
      exact ⟨m + n, by rw [pow_add]; exact (map_mul _ a b).dvd.trans (mul_dvd_mul h h')⟩
  refine IsLocalization.Away.mk _ unit_t (fun s => ?_) fun a b h => ?_
  · obtain ⟨⟨x, y⟩, h⟩ := IsLocalization.surj (muMon p) s
    obtain ⟨N, c, e⟩ := dvd y
    exact ⟨N, x * c, by rw [← map_pow, e, map_mul, map_mul, ← mul_assoc, h]⟩
  · obtain ⟨y, h⟩ := IsLocalization.exists_of_eq (M := muMon p) h
    obtain ⟨N, c, e⟩ := dvd y
    exact ⟨N, by rw [e, mul_right_comm, h, mul_right_comm]⟩

theorem unit_nat {n : ℕ} (h : n ≠ 0) : IsUnit (n : Bcris p) := by
  have a0 : (n : ℤ_[p]) ≠ 0 := by exact_mod_cast h
  rw [← map_natCast (algebraMap ℤ_[p] (Bcris p)), PadicInt.unitCoeff_spec a0, map_mul, map_pow, map_natCast]
  exact ((Units.isUnit _).map _).mul (unit_p.pow _)

theorem galois_one_Bcris (x : Bcris p) : σB 1 x = x := by
  have one := ext (extA (good_σ (1 : Γ p))) (RingHom.id _) fun a => by rw [ainfExtension_algebraMap_of_good, σA_one]; rfl
  exact RingHom.congr_fun (IsLocalization.ringHom_ext (muMon p) (j := (σB 1).toRingHom) (k := RingHom.id _)
    (RingHom.ext fun z => (W.extendBcris_acrisToBcris (good_σ 1) z).trans (congrArg W.cB (RingHom.congr_fun one z)))) x

theorem galois_pFlat_eq_mul_iff_eq_kum (g : Γ p) (e) : σF g (pb p) = e * pb p ↔ e = kummerCocycle₃ g :=
  ⟨fun h => mul_right_cancel₀ pFlat_ne_zero₇ (h.symm.trans (galois_pb_eq_kum_mul_and_untilt_kum g).1), fun h => h ▸ (galois_pb_eq_kum_mul_and_untilt_kum g).1⟩

theorem st_ext {T : Type} [CommRing T] {F G : Bst p →+* T} (c : ∀ b, F (C b) = G (C b)) (x : F X = G X) (y) : F y = G y :=
  RingHom.congr_fun (Polynomial.ringHom_ext c x) y

theorem semistableToDeRham_C (x : Bcris p) : semistableRingToDeRhamRing p (C x) = crisToDeRham p x := eval₂_C _ _
theorem semistableToDeRham_X : semistableRingToDeRhamRing p X = algebraMap (BdRPlus p) _ (logPFlatDivP p) := eval₂_X _ _
theorem crisToDeRham_alg (z : Acris p) : crisToDeRham p (algebraMap _ _ z) = algebraMap _ _ (crisPlus p z) :=
  (congrArg Z.κT (W.βT_c z)).trans (Z.κT_b _)
theorem crisToDeRham_act (g : Γ p) (x) : crisToDeRham p (σB g x) = σD g (crisToDeRham p x) := (congrArg Z.κT (W.βT_σ g x)).trans (Z.κT_σ g _)
theorem monodromy_apply_eq_neg_derivative (x : Bst p) : BstMonodromy x = -derivative x := rfl

theorem fractions : IsFractionRing (BdRPlus p) (BdR p) := by
  have := (bdRPlusProperties_holds p).loc
  have irr : Irreducible (aD p (xi p)) := G.prime_xB.irreducible
  exact IsLocalization.of_le (.powers (aD p (xi p))) _ (powers_le_nonZeroDivisors_of_noZeroDivisors irr.ne_zero) fun x mem => by
    obtain ⟨n, w, rfl⟩ := G.D_fac (nonZeroDivisors.ne_zero mem)
    rw [map_mul, map_pow]
    exact (W.isUnit_dD_xB.pow n).mul (w.isUnit.map _)

theorem lift_unique (f : Qp p →ₐ[ℤ_[p]] BdR p) (h : ∀ a, ∃ y, f a = algebraMap _ _ y ∧ thD p y = a) : f = W.fZ p := by
  obtain ⟨f', hf'⟩ := W.lift_inj (W.dD p) W.dD_injective f.toRingHom fun a => (h a).imp fun _ k => k.1.symm
  have th (a) : thD p (f' a) = a := by
    obtain ⟨y, e, k⟩ := h a
    rwa [W.dD_injective ((hf' a).trans e)]
  have base : f'.comp (algebraMap ℚ_[p] (Qp p)) = (G.fD p).comp (algebraMap ℚ_[p] (Qp p)) :=
    IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun c =>
      W.dD_injective ((hf' _).trans ((f.commutes c).trans ((W.fZ p).commutes c).symm)))
  refine AlgHom.ext fun a => (hf' a).symm.trans (congrArg (W.dD p) ?_)
  have sep : (minpoly ℚ_[p] a).Separable := Algebra.IsSeparable.isSeparable _ a
  let P := (minpoly ℚ_[p] a).map ((G.fD p).comp (algebraMap ℚ_[p] (Qp p)))
  have ev (Q : ℚ_[p][X]) (k : Qp p →+* BdRPlus p) : (Q.map (k.comp (algebraMap ℚ_[p] (Qp p)))).eval (k a) = k (aeval a Q) := by
    rw [eval_map, aeval_def, hom_eval₂]
  have one : P.eval (G.fD p a) = 0 := by rw [ev, minpoly.aeval, map_zero]
  have two : P.eval (f' a) = 0 := by rw [show P = _ from congrArg (Polynomial.map · _) base.symm, ev, minpoly.aeval, map_zero]
  obtain ⟨k, hk⟩ := P.binomExpansion (G.fD p a) (f' a - G.fD p a)
  rw [add_sub_cancel, one, two, zero_add, pow_two, ← mul_assoc, ← add_mul] at hk
  refine sub_eq_zero.1 ((mul_eq_zero.1 hk.symm).resolve_left fun zero => ?_)
  have := congrArg (thD p) zero
  rw [map_add, map_mul, map_sub, th, G.thetaBdR_algClosureToBdRPlus, sub_self, mul_zero, add_zero, map_zero, derivative_map, ev, G.thetaBdR_algClosureToBdRPlus] at this
  exact sep.aeval_derivative_ne_zero (minpoly.aeval _ a) (coe_inj (this.trans (map_zero (algebraMap (Qp p) ℂ_[p])).symm))

end LawsAux

open LawsAux in
theorem laws : Laws p where
  pflat := ⟨untilt_pb_eq_p, galois_pFlat_eq_mul_iff_eq_kum⟩
  log e he y := ⟨fun h => h.eq he, fun h => h ▸ isLog_logTeichmuller he⟩
  epsilon := ⟨by simpa [tiltRoot_zero] using isPrimitiveRoot_untilt_rt (p := p) untilt_epsilonRoot_pow_eq_one_and_ne_one.1 untilt_epsilonRoot_pow_eq_one_and_ne_one.2 0, rfl⟩
  phi_t := extA_frobenius_tC_eq_p_mul
  act_t := extA_galois_tC_eq_cyclotomicCharacter_mul
  ext := LawsAux.ext
  away := ⟨away, unit_p⟩
  act_one := st_ext (F := (σS 1).toRingHom) (G := RingHom.id _) (fun b => (W.galois_bst_C 1 b).trans (congrArg C (galois_one_Bcris b)))
    ((W.galois_bst_X 1).trans (by rw [← (galois_pFlat_eq_mul_iff_eq_kum 1 1).1 (by rw [σF_one, one_mul]), logTeichmuller_one, map_zero, map_zero, add_zero]; rfl))
  act_mul := W.galois_bst_mul
  act_phi := W.galois_frobenius_comm_bst
  act_mono g x := (W.bstMonodromy_galois g x).symm
  mono_phi x := by
    induction x using Polynomial.induction_on with
    | C a => simp [monodromy_apply_eq_neg_derivative, W.φS_C]
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add, mul_add]
    | monomial n a _ =>
      simp only [monodromy_apply_eq_neg_derivative, map_mul, map_pow, W.φS_C, W.φS_X, derivative_mul, derivative_C, derivative_pow_succ, derivative_X, map_neg, map_add,
        derivative_natCast, map_natCast, map_one, zero_mul, zero_add, mul_one]
      ring
  mono_exact := by
    refine ⟨C_injective, fun x => ⟨fun h => ⟨x.coeff 0, (Polynomial.ext fun n => ?_ : C (x.coeff 0) = x)⟩, ?_⟩, fun y => ?_⟩
    · cases n with
      | zero => exact coeff_C_zero
      | succ n =>
        have := congrArg (coeff · n) (show derivative x = 0 from neg_eq_zero.1 h)
        simp only [coeff_derivative, coeff_zero] at this
        rw [← Nat.cast_succ] at this
        rw [coeff_C_succ, (unit_nat n.succ_ne_zero).mul_left_eq_zero.1 this]
    · rintro ⟨b, rfl⟩
      exact (congrArg Neg.neg (derivative_C (a := b))).trans neg_zero
    · induction y using Polynomial.induction_on' with
      | add f g hf hg =>
        obtain ⟨f, rfl⟩ := hf
        obtain ⟨g, rfl⟩ := hg
        exact ⟨f + g, map_add _ _ _⟩
      | monomial n a =>
        obtain ⟨u, hu⟩ := (unit_nat (p := p) n.succ_ne_zero).exists_left_inv
        refine ⟨monomial (n + 1) (-(a * u)), ?_⟩
        rw [monodromy_apply_eq_neg_derivative, derivative_monomial_succ, ← map_neg, ← Nat.cast_succ, neg_mul, neg_neg, mul_assoc, hu, mul_one]
  deRham := ⟨inferInstance, (bdRPlusProperties_holds p).ker ▸ (bdRPlusProperties_holds p).complete, fractions, G.thetaBdR_surjective,
    (bdRPlusProperties_holds p).ker.trans (Ideal.span_singleton_eq_span_singleton.2 Z.associated_tBdRPlus_xi.symm), G.thetaBdR_ainfToBdRPlus, W.tUnit_bdR_val.trans (congrArg _ Z.tBdRPlus_eq_tBdRPlus)⟩
  section_ f := ⟨lift_unique f, fun h a => h ▸ ⟨G.fD p a, rfl, G.thetaBdR_algClosureToBdRPlus a⟩⟩
  action_deRham := ⟨RingHom.congr_fun (IsLocalization.ringHom_ext (deRhamSubmonoid p) (j := (σD 1).toRingHom) (k := RingHom.id _)
    (RingHom.ext fun x => (W.sD_d 1 x).trans (congrArg _ (G.σDp_one x)))), W.sD_mul, W.fZ_σ⟩
  toDeRham_act g := st_ext (F := (semistableRingToDeRhamRing p).toRingHom.comp (σS g).toRingHom) (G := (σD g).toRingHom.comp (semistableRingToDeRhamRing p).toRingHom)
    (fun b => by
      change semistableRingToDeRhamRing p (σS g (C b)) = σD g (semistableRingToDeRhamRing p (C b))
      rw [W.galois_bst_C, semistableToDeRham_C, semistableToDeRham_C, crisToDeRham_act])
    (by
      change semistableRingToDeRhamRing p (σS g X) = σD g (semistableRingToDeRhamRing p X)
      rw [W.galois_bst_X, map_add, semistableToDeRham_X, semistableToDeRham_C, W.sD_d, logPFlatDivP, (Z.ex_ell (p := p)).choose_spec.2 g, map_add]
      exact congrArg _ (crisToDeRham_alg _))
  toDeRham_cris := ⟨crisToDeRham_alg, semistableToDeRham_C⟩

end MainClauses.ArithmeticGeometry.Ring
