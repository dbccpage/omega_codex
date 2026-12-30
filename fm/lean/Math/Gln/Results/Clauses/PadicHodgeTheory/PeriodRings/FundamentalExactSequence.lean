import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.FrobeniusInjective

set_option autoImplicit false

noncomputable section

open PadicHodge PadicHodge.W Polynomial
open scoped Nat

namespace MainClauses.ArithmeticGeometry.Ring

namespace CrystallineB

open AcrisFrobeniusInjective

variable {p : ℕ} [Fact p.Prime]

theorem haus {x : BdRPlus p} (h : ∀ n, G.xiBdRPlus p ^ n ∣ x) : x = 0 :=
  G.jD_padicInt_bijective.1 ((D_haus fun n => by simpa only [map_pow, G.jD_xB_eq_xiD] using map_dvd (jD p ℤ_[p]) (h n)).trans (map_zero _).symm)

theorem xB_pow_dvd_of_xiD_pow_dvd_jD {x : BdRPlus p} {n : ℕ} (h : xiD p ℤ_[p] ^ n ∣ jD p ℤ_[p] x) : G.xiBdRPlus p ^ n ∣ x := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨d, rfl⟩ := G.jD_padicInt_bijective.2 d
  exact ⟨d, G.jD_padicInt_bijective.1 (by rw [hd, map_mul, map_pow, G.jD_xB_eq_xiD])⟩

theorem sep {x : BdRPlus p} {n : ℕ} (h : ∀ m : ℕ, ∃ a d, x = p ^ m * aD p a + G.xiBdRPlus p ^ n * d) : G.xiBdRPlus p ^ n ∣ x :=
  xB_pow_dvd_of_xiD_pow_dvd_jD (D_sep G.coef_padicInt₂ n _ fun m => by
    obtain ⟨a, d, rfl⟩ := h m
    exact ⟨iR p _ a, jD p _ d, by simp only [map_add, map_mul, map_pow, map_natCast, jD_aD_eq_rD_iR]; rfl⟩)

theorem iR_bijective₂ : Function.Bijective (iR p ℤ_[p]) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a h => ?_, fun r => ?_⟩
  · have e : aD p a = 0 := by rw [← Z.ιp_i, h, map_zero, map_zero]
    have := A_complete (p := p)
    refine IsHausdorff.haus' (I := J0 p) _ fun n => ?_
    obtain ⟨c, rfl⟩ : xi p ^ n ∣ a := dvd_of_dvd c0_xi_ne (mem_span_singleton_pow_iff_pow_dvd.1 (G.bdRPlus_isAdicCompletion.mem _ n (by
      change aD p a ∈ _
      rw [e]; exact zero_mem _)))
    simpa [SModEq.zero] using Ideal.mul_mem_right c _ (Ideal.pow_mem_pow xi_mem_J n)
  · obtain ⟨I, e, c, h, -⟩ := coord_ex (G.coef_padicInt₂ (p := p))
    have := G.coord_fin h (Algebra.linearMap ℤ_[p] ℚ_[p]) Subtype.val_injective
    have := Fintype.ofFinite I
    refine ⟨∑ i, c r i * algebraMap _ _ (e i), ?_⟩
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (G.coord_sum h r).symm
    rw [map_mul, ← aR_alg]; rfl

theorem ex_psi : ∃ ψ : AmaxWithCoefficients p ℤ_[p] →+* Acris p, (∀ z, ψ (cM p _ z) = extA good_φ z) ∧ ∀ z, cM p _ (ψ z) = (mφ p _).M z := by
  have := acris_isAdicComplete_span_p (p := p)
  let e := RingEquiv.ofBijective _ (iR_bijective₂ (p := p))
  have he (b) : e.symm (iR p _ b) = b := e.symm_apply_apply b
  obtain ⟨ψ, h⟩ := ex_M acris_eq_zero_of_p_mul_eq_zero₂ ((aC.comp φA).toRingHom.comp e.symm.toRingHom) fun b hb => by
    change _ ∣ aC (φA (e.symm _))
    rw [he]; exact φJ hb
  have h' (b) : ψ (aM p _ (iR p _ b)) = algebraMap _ _ (φA b) := (h _).trans (congrArg (fun x => aC (φA x)) (he b))
  refine ⟨ψ, C_ext acris_eq_zero_of_p_mul_eq_zero₂ (fun _ => C_haus) (ψ.comp (cM p _)) _ fun a =>
    ((congrArg ψ (cM_alg a)).trans (h' a)).trans (ainfExtension_algebraMap_of_good _ a).symm, fun z => sub_eq_zero.1 (M_haus fun k => ?_)⟩
  obtain ⟨y, w, hw⟩ := M_dense z k
  obtain ⟨n, hn⟩ := M0_rep y
  obtain ⟨j, -, hj⟩ := hn n le_rfl
  obtain ⟨b, rfl⟩ := iR_bijective₂.2 j
  have e1 : (p : AmaxWithCoefficients p ℤ_[p]) ^ n * m0 p _ y = aM p _ (iR p _ b) := by rw [← m0_a0, ← hj, map_mul, map_pow, map_natCast]
  have e2 : cM p _ (ψ (m0 p _ y)) = (mφ p _).M (m0 p _ y) := amax_p_pow_mul_cancel (n := n) (by
    have := ((congrArg (cM p ℤ_[p]) (h' b)).trans (cM_alg _)).trans (φM_i b).symm
    simpa only [← e1, map_mul, map_pow, map_natCast] using this)
  rw [show z = m0 p _ y + p ^ k * w by linear_combination hw]
  simp only [map_add, map_mul, map_pow, map_natCast, e2]
  exact ⟨cM p _ (ψ w) - (mφ p _).M w, by ring⟩

theorem cM_inj : Function.Injective (cM p ℤ_[p]) := fun x y e => by
  obtain ⟨ψ, h, -⟩ := ex_psi (p := p)
  exact phi_inj (by rw [← h, ← h, e])

theorem plus_inj : Function.Injective (crisPlus p) := fun x y e => by
  rw [crisPlus, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply] at e
  exact cM_inj (amax_to_bmaxPlus_injective (Z.ιp_inj e))

theorem crisToDeRham_algebraMap (z : Acris p) : crisToDeRham p (algebraMap _ _ z) = dD p (crisPlus p z) :=
  (congrArg Z.κT (βT_c z)).trans (Z.κT_b _)

theorem inj_of {T : Type} [CommRing T] (f : Bcris p →+* T) (h : ∀ z : Acris p, f (algebraMap _ _ z) = 0 → z = 0) :
    Function.Injective f := (injective_iff_map_eq_zero _).2 fun x hx => by
  obtain ⟨⟨z, m⟩, e⟩ := IsLocalization.surj (muMon p) x
  rw [h z (by rw [← e, map_mul, hx, zero_mul]), map_zero] at e
  exact (IsLocalization.map_units _ m).mul_left_eq_zero.1 e

theorem crisToDeRham_injective : Function.Injective (crisToDeRham p) := inj_of (crisToDeRham p).toRingHom fun z h =>
  plus_inj (dD_injective (((crisToDeRham_algebraMap z).symm.trans h).trans (by rw [map_zero, map_zero])))

theorem φB_inj : Function.Injective (φB (p := p)) := inj_of φB.toRingHom fun z h => phi_inj (plus_inj (dD_injective (by
  have e : φB (algebraMap _ _ z) = algebraMap _ _ (extA good_φ z) := extendBcris_acrisToBcris good_φ z
  rw [← crisToDeRham_algebraMap, ← e, show φB (algebraMap _ _ z) = 0 from h]
  simp only [map_zero])))

theorem φS_coeff (x : Bst p) (n : ℕ) : (φS x).coeff n = φB (x.coeff n) * p ^ n := by
  induction x using Polynomial.induction_on' with
  | add x y a b => rw [map_add, coeff_add, coeff_add, a, b, map_add, add_mul]
  | monomial m a =>
    rw [coeff_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, φS_C, φS_X, mul_pow, ← map_natCast C, ← map_pow, ← mul_assoc,
      ← map_mul, coeff_C_mul_X_pow]
    by_cases h : n = m
    · simp [h]
    · simp [h, Ne.symm h]

theorem mem_fil {x : BdR p} {n : ℕ} : x ∈ deRhamFiltration p n ↔ ∃ y, x = dD p y ∧ G.xiBdRPlus p ^ n ∣ y := by
  have a := (W.tBdRPlus_associated_xi (p := p)).pow_pow (n := n)
  have e : (tU p ^ (n : ℤ)).val = dD p (W.tD p ^ n) := by rw [zpow_natCast, Units.val_pow_eq_pow_val, tUnit_bdR_val, map_pow]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨W.tD p ^ n * y, by rw [e, map_mul], a.symm.dvd.mul_right _⟩
  · rintro ⟨y, rfl, h⟩
    obtain ⟨w, rfl⟩ := a.dvd.trans h
    exact ⟨w, by rw [e, map_mul]⟩

theorem mem_deRhamFiltration_zero {x : BdR p} : x ∈ deRhamFiltration p 0 ↔ ∃ y, dD p y = x :=
  (mem_fil (n := 0)).trans ⟨fun ⟨y, e, _⟩ => ⟨y, e.symm⟩, fun ⟨y, e⟩ => ⟨y, e.symm, by simp⟩⟩

theorem fil_haus {x : BdR p} (h : ∀ n : ℕ, x ∈ deRhamFiltration p n) : x = 0 := by
  obtain ⟨y, rfl, -⟩ := mem_fil.1 (h 0)
  rw [haus (x := y) fun n => ?_, map_zero]
  obtain ⟨y', e, d⟩ := mem_fil.1 (h n)
  rwa [dD_injective e]

theorem env_eq {T : Type} [CommRing T] (f : Acris p →+* T) (g : AinfP p →+* T)
    (h : ∀ a : Ainf p, f (algebraMap _ _ a) = g (algebraMap _ _ a)) (s : Acris0 p) : f (cc p s) = g s.1 := by
  obtain ⟨n, r, e⟩ := G.ainfP_exists_p_pow_mul_eq_algebraMap s.1
  have e' : p ^ n * s = ac p r := Subtype.ext e
  refine ((G.isUnit_p_ainfP.pow n).map g).mul_left_cancel ?_
  rw [← map_mul, e, ← h, map_pow, map_natCast, ← map_natCast f, ← map_natCast (cc p), ← map_pow, ← map_pow, ← map_mul, ← map_mul, e']
  rfl

theorem plus_alg (a : Ainf p) : crisPlus p (algebraMap _ _ a) = aD p a :=
  (congrArg (fun x => Z.ιp (mB p _ x)) (cM_alg a)).trans (Z.ιp_i a)

theorem plus_cc (s : Acris0 p) : crisPlus p (cc p s) = algebraMap (AinfP p) _ s.1 := 
  env_eq (crisPlus p) (algebraMap (AinfP p) (BdRPlus p)) (fun a => by rw [plus_alg, aD, RingHom.comp_apply]) s

theorem plus_bdd (z : Acris p) (n : ℕ) : ∃ a d, p ^ n * crisPlus p z = aD p a + G.xiBdRPlus p ^ n * d := by
  obtain ⟨r, d, h⟩ := smD_io_mB_p_pow_mul G.coef_padicInt₂ n 0 (cM p ℤ_[p] z)
  obtain ⟨a, rfl⟩ := iR_bijective₂.2 r
  obtain ⟨d, rfl⟩ := G.jD_padicInt_bijective.2 d
  refine ⟨a, d, G.jD_padicInt_bijective.1 ?_⟩
  have e : jD p ℤ_[p] (crisPlus p z) = io G.coef_padicInt₂ (mB p _ (cM p _ z)) := Z.jD_iota_eq_io _
  simp only [map_add, map_mul, map_pow, map_natCast, add_zero, pow_zero, one_mul] at h ⊢
  rw [e, h, G.jD_xB_eq_xiD, jD_aD_eq_rD_iR]

theorem semistableToDeRham_C_algebraMap (z : Acris p) : semistableRingToDeRhamRing p (C (algebraMap _ _ z)) = dD p (crisPlus p z) := (eval₂_C _ _).trans (crisToDeRham_algebraMap z)

theorem semistableToDeRham_X_eq_dD : semistableRingToDeRhamRing p X = dD p (logPFlatDivP p) := eval₂_X _ _

theorem x0_spec : p * (1 + dD p (Z.x0 p)) = dD p (aD p (tm (pb p))) := by
  have := congrArg (dD p) (Z.p_x0 (p := p))
  simp only [G.xiBdRPlus, xi, map_mul, map_neg, map_sub, map_natCast] at this
  linear_combination this

theorem isEmbedding : IsEmbedding (semistableRingToDeRhamRing p).toRingHom where
  base a := (semistableToDeRham_C_algebraMap _).trans (congrArg _ (plus_alg a))
  near z n := by
    obtain ⟨s, y, rfl⟩ := dense z n
    obtain ⟨a, d, e⟩ := plus_bdd y n
    refine ⟨s + ac p a, mem_fil.2 ⟨_, ?_, dvd_mul_right _ d⟩⟩
    have e' : crisPlus p (cc p (ac p a)) = aD p a := plus_alg a
    change semistableRingToDeRhamRing p _ - _ = _
    rw [semistableToDeRham_C_algebraMap, ← plus_cc, ← map_sub]
    simp only [map_add (cc p), map_add (crisPlus p), map_mul (crisPlus p), map_pow (crisPlus p), map_natCast, e, e']
    congr 1; ring
  log x hx N := by
    have u : IsUnit (p : BdR p) := by simpa using G.isUnit_p_bdRPlus.map (dD p)
    obtain rfl : x = dD p (Z.x0 p) := add_left_cancel (u.mul_left_cancel (hx.trans x0_spec.symm))
    refine mem_fil.2 ⟨N ! * (logPFlatDivP p - Z.sL N (Z.x0 p)), ?_, (Z.ex_ell.choose_spec.1 N).mul_left _⟩
    change _ * semistableRingToDeRhamRing p _ - _ = _
    rw [semistableToDeRham_X_eq_dD, mul_sub, Z.fac_sL, map_sub, map_mul, map_natCast, map_truncatedLogSeries]

theorem unique {j : Bst p →+* BdR p} (h : IsEmbedding j) : j = (semistableRingToDeRhamRing p).toRingHom := by
  let f : Acris p →+* BdR p := j.comp (C.comp (algebraMap _ _))
  have h0 (s) : f (cc p s) = dD p (crisPlus p (cc p s)) := by
    rw [plus_cc]; exact env_eq f ((dD p).comp (algebraMap _ _)) h.base s
  have h1 (z n) : ∃ s d, f z = dD p (crisPlus p (cc p s) + G.xiBdRPlus p ^ n * d) := by
    obtain ⟨s, hs⟩ := h.near z n
    obtain ⟨_, e, d, rfl⟩ := mem_fil.1 hs
    exact ⟨s, d, by rw [map_add, plus_cc, ← e]; exact (add_sub_cancel _ _).symm⟩
  have h2 (z) : f z = dD p (crisPlus p z) := by
    obtain ⟨s, d, e⟩ := h1 z 0
    generalize crisPlus p (cc p s) + G.xiBdRPlus p ^ 0 * d = w at e
    rw [e]
    refine congrArg _ (sub_eq_zero.1 (haus fun n => sep fun m => ?_))
    obtain ⟨s, y, rfl⟩ := dense z (m + n)
    obtain ⟨s', d', e'⟩ := h1 y n
    obtain ⟨a, d'', e''⟩ := plus_bdd (cc p s' - y) n
    rw [map_add, map_mul, map_pow, map_natCast, h0, e', ← map_natCast (dD p), ← map_pow, ← map_mul, ← map_add] at e
    rw [← dD_injective e]
    rw [map_sub] at e''
    refine ⟨a, p ^ m * d'' + p ^ (m + n) * d', ?_⟩
    simp only [map_add, map_mul, map_pow, map_natCast]
    linear_combination (p : BdRPlus p) ^ m * e''
  refine Polynomial.ringHom_ext' (IsLocalization.ringHom_ext (muMon p) (RingHom.ext fun z => (h2 z).trans (semistableToDeRham_C_algebraMap z).symm))
    (sub_eq_zero.1 (fil_haus fun n => ?_))
  obtain ⟨y, e, d⟩ := mem_fil.1 (sub_mem (h.log _ x0_spec n) (isEmbedding.log _ x0_spec n))
  have u := Z.nat_unit (p := p) n.factorial_ne_zero
  obtain ⟨y, rfl⟩ := u.dvd (a := y)
  refine mem_fil.2 ⟨y, (u.map (dD p)).mul_left_cancel ?_, (pow_dvd_pow _ n.le_succ).trans (u.dvd_mul_left.1 d)⟩
  rw [← map_mul, ← e, map_natCast]; ring

theorem fixed (h : Laws p) {y : Z.B1 p} (hy : Z.φT y = y) : ∃ x, φB x = x ∧ βT _ x = y := by
  obtain ⟨ψ, -, hψ⟩ := ex_psi (p := p)
  obtain ⟨d, b, e⟩ := Z.T_rep y
  obtain ⟨n, z, e'⟩ := exists_p_pow_mul_eq_mB b
  have := h.away.1
  have u : IsUnit ((p : Bcris p) ^ n * (p * cB (tC p)) ^ d) :=
    (h.away.2.pow n).mul ((h.away.2.mul (IsLocalization.Away.algebraMap_isUnit (tC p))).pow d)
  obtain ⟨x, hx⟩ := u.dvd (a := cB (ψ z))
  have e1 : βT _ x = y := (u.map (βT ℤ_[p])).mul_left_cancel (by
    rw [← map_mul, ← hx, βT_c, hψ, ← Mor.B_alg, ← Z.φT_b, ← e']
    simp only [map_mul, map_pow, map_natCast, e, hy, Z.φT_b, t_phi, βT_c, mul_assoc]
    rfl)
  have inj : Function.Injective (βT (p := p) ℤ_[p]) := Function.Injective.of_comp (f := Z.κT) crisToDeRham_injective
  exact ⟨x, inj (by rw [Z.βT_φ, e1, hy]), e1⟩

theorem κ_q (a : ℚ_[p]) : Z.κT (bT p _ (Z.padicToBmaxPlus a)) = fZ p (algebraMap _ _ a) := by
  rw [Z.κT_b, Z.ιp_q, ← G.algClosureToBdRPlus_padic]; rfl

theorem onto (y : BdR p) : ∃ w, Z.φT w = w ∧ y - Z.κT w ∈ deRhamFiltration p 0 := by
  obtain ⟨k, y', e⟩ := D_rep y
  obtain ⟨c, r, d, e'⟩ := G.D_bdd y' k
  obtain ⟨c', H⟩ := exists_frobenius_eigenvector_amax_xi_pow_dvd_sub (G.coef_padicInt₂ (p := p)) k
  obtain ⟨z, h1, h2⟩ := H (iR p _ r)
  have up : IsUnit (p : Z.B1 p) := by simpa using (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).map (bT p _)
  have u := (up.pow (c + c')).mul (tT_unit.pow k)
  obtain ⟨w, hw⟩ := u.dvd (a := bT p _ (mB p _ z))
  refine ⟨w, ((up.pow k).mul u).mul_left_cancel ?_, mem_deRhamFiltration_zero.2 ?_⟩
  · have := congrArg Z.φT hw
    rw [Z.φT_b, Mor.B_alg, h1] at this
    simp only [map_mul, map_pow, map_natCast, Z.φT_b, t_phi, hw] at this
    linear_combination -this
  · have h3 : G.xiBdRPlus p ^ k ∣ Z.ιp (mB p _ z) - p ^ c' * aD p r := xB_pow_dvd_of_xiD_pow_dvd_jD (by
      simpa only [map_sub, map_mul, map_pow, map_natCast, Z.jD_iota_eq_io, jD_aD_eq_rD_iR] using h2)
    have h4 : (p : BdRPlus p) ^ (c + c') * W.tD p ^ k ∣ p ^ (c + c') * y' - Z.ιp (mB p _ z) := by
      rw [(G.isUnit_p_bdRPlus.pow _).mul_left_dvd]
      refine (W.tBdRPlus_associated_xi.pow_pow).dvd.trans ?_
      convert dvd_sub (dvd_mul_right (G.xiBdRPlus p ^ k) (p ^ c' * d)) h3 using 1
      linear_combination (p : BdRPlus p) ^ c' * e'
    obtain ⟨v, hv⟩ := h4
    refine ⟨v, (u.map Z.κT).mul_left_cancel ?_⟩
    have := congrArg (dD p) hv
    rw [mul_sub, ← map_mul Z.κT _ w, ← hw, Z.κT_b]
    simp only [map_sub, map_mul, map_pow, map_natCast, Z.κT_t, e, ← tUnit_bdR_val] at this ⊢
    linear_combination -this

end CrystallineB

open CrystallineB

theorem crystalline (p : ℕ) [Fact p.Prime] (h : Laws p) : Crystalline p where
  unique _ := ⟨CrystallineB.unique, fun e => e ▸ isEmbedding⟩
  injective := ⟨plus_inj, crisToDeRham_injective⟩
  phi_injective _ _ e := Polynomial.ext fun n =>
    φB_inj ((h.away.2.pow n).mul_right_cancel (by rw [← φS_coeff, ← φS_coeff, e]))
  base := iR_bijective₂
  max := ⟨cM_inj, CrystallineB.ex_psi⟩
  fundamental := by
    refine ⟨fun y => ⟨?_, ?_⟩, fun y => ?_⟩
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      obtain ⟨a, e⟩ := Z.fs_T (y := βT _ x) (by rw [← Z.βT_φ, hx]) ((Z.fil_iff _).2 (mem_deRhamFiltration_zero.1 hy))
      exact ⟨a, (congrArg Z.κT e).trans (κ_q a)⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨x, hx, e⟩ := fixed h (y := bT p _ (Z.padicToBmaxPlus a)) (by rw [Z.φT_b, Z.mor_q])
      exact ⟨⟨x, hx, (congrArg Z.κT e).trans (κ_q a)⟩, mem_deRhamFiltration_zero.2 ⟨_, rfl⟩⟩
    · obtain ⟨w, hw, e⟩ := onto y
      obtain ⟨x, hx, rfl⟩ := fixed h hw
      exact ⟨x, hx, e⟩

end MainClauses.ArithmeticGeometry.Ring
