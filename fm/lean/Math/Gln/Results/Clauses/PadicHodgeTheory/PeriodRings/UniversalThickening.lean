import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Statement

set_option autoImplicit false

noncomputable section

open PadicHodge Ideal
open scoped Nat

namespace MainClauses.ArithmeticGeometry.Ring

namespace RingUniversal

section
variable {A : Type} [CommRing A] {I : Ideal A}

theorem exists_dp (tf : ∀ (n : ℕ) (x y : A), n ! * x = n ! * y → x = y) (sat : ∀ (n : ℕ) (x : A), n ! * x ∈ I → x ∈ I)
    (h : ∀ (n : ℕ) (x : A), x ∈ I → (n ! : A) ∣ x ^ n) : Nonempty (DividedPowers I) := by
  classical
  have : ∀ (n : ℕ) (x : A), ∃ y, (x ∈ I → n ! * y = x ^ n) ∧ (x ∉ I → y = 0) := fun n x => by
    by_cases hx : x ∈ I
    · obtain ⟨y, hy⟩ := h n x hx
      exact ⟨y, fun _ => hy.symm, fun e => absurd hx e⟩
    · exact ⟨0, fun e => absurd e hx, fun _ => rfl⟩
  choose d h1 h2 using this
  have mem : ∀ {n : ℕ} {x : A}, n ≠ 0 → x ∈ I → d n x ∈ I := fun {n x} hn hx =>
    sat n _ (by rw [h1 n x hx]; exact pow_mem_of_mem _ hx _ (Nat.pos_of_ne_zero hn))
  have mul : ∀ {m n : ℕ} {x y : A}, x ∈ I → y ∈ I → ((m + n)! : A) * (d m x * d n y) = (m + n).choose m * (x ^ m * y ^ n) :=
    fun {m n x y} hx hy => by
      rw [← h1 m x hx, ← h1 n y hy, add_comm m n, ← Nat.add_choose_mul_factorial_mul_factorial n m]
      push_cast; ring
  have tfp : ∀ (n m : ℕ) (x y : A), (n ! : A) ^ m * x = (n ! : A) ^ m * y → x = y := fun n m => by
    induction m with
    | zero => simp
    | succ m ih => exact fun x y e => tf n _ _ (ih _ _ (by linear_combination e))
  refine ⟨⟨d, fun {n x} => h2 n x, fun {x} hx => by simpa using h1 0 x hx, fun {x} hx => by simpa using h1 1 x hx, mem,
    fun {n x y} hx hy => tf n _ _ ?_, fun {n a x} hx => tf n _ _ ?_, fun {m n x} hx => tf (m + n) _ _ ?_,
    fun {m n x} hn hx => tf m _ _ (tfp n m _ _ ?_)⟩⟩
  · rw [h1 n _ (add_mem hx hy), (Commute.all x y).add_pow', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 hk
    rw [mul hx hy, nsmul_eq_mul]
  · rw [h1 n _ (mul_mem_left _ _ hx), mul_left_comm, h1 n _ hx, mul_pow]
  · rw [mul hx hx, mul_left_comm ((m + n)! : A), h1 _ _ hx, pow_add]
  · rw [h1 m _ (mem hn hx), ← mul_pow, h1 n _ hx, ← pow_mul, mul_comm n m, ← h1 (m * n) _ hx, ← Nat.uniformBell_mul_eq m hn]
    push_cast; ring

theorem dvd_dpow_sub (δ : DividedPowers I) (n : ℕ) (a : A) {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    a ∣ δ.dpow n (x + a * y) - δ.dpow n x := by
  have e : δ.dpow n x = δ.dpow n (x + 0 * y) := by simp
  rw [e, δ.dpow_add hx (mul_mem_left _ _ hy), δ.dpow_add hx (mul_mem_left _ _ hy), ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  rw [δ.dpow_mul hy, δ.dpow_mul hy, ← mul_sub, ← sub_mul]
  exact ((by simpa using sub_dvd_pow_sub_pow a 0 k.2 : a ∣ a ^ k.2 - 0 ^ k.2).mul_right _).mul_left _

theorem dvd_pow_sub (δ : DividedPowers I) {p : ℕ} (hp : p.Prime) {a b : A} (h : a - b ∈ I) : (p : A) ∣ a ^ p - b ^ p := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp b (a - b)
  rw [add_sub_cancel, ← δ.factorial_mul_dpow_eq_pow h, ← Nat.mul_factorial_pred hp.ne_zero] at hr
  exact ⟨(p - 1)! * δ.dpow p (a - b) + b * (a - b) * r, by rw [hr]; push_cast; ring⟩

end

variable {p : ℕ} [Fact p.Prime]

section
variable {S : Type} [CommRing S] [IsHausdorff (span {(p : S)}) S]

theorem ext_inf (f g : Ainf p →+* S) (h : ∀ x, (p : S) ∣ f (tm x) - g (tm x)) : f = g := by
  have t : ∀ x, f (tm x) = g (tm x) := fun x => sub_eq_zero.1 (haus_dvd (p : S) fun n => by
    have := dvd_sub_pow_of_dvd_sub (h (rt n x)) n
    rw [← map_pow f, ← map_pow g, ← tiltTeichmuller_pow, tiltRoot_pow₂] at this
    exact (pow_dvd_pow _ n.le_succ).trans (by simpa using this))
  have : ∀ (n : ℕ) a, (p : S) ^ n ∣ f a - g a := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro a
      obtain ⟨b, hb⟩ := split_p a
      obtain ⟨c, hc⟩ := ih b
      refine ⟨c, ?_⟩
      rw [hb, map_add, map_add, map_mul, map_mul, map_natCast, map_natCast, t]
      linear_combination (p : S) * hc
  exact RingHom.ext fun a => sub_eq_zero.1 (haus_dvd (p : S) fun n => this n a)

theorem dense (z : Acris p) (n : ℕ) : ∃ s, (p : Acris p) ^ n ∣ z - cc p s := by
  obtain ⟨s, hs⟩ := isCpl_cc_span_p.dense z n
  exact ⟨s, by simpa using mem_span_singleton_pow_iff_pow_dvd.1 hs⟩

theorem ext_cris (f g : Acris p →+* S) (h : ∀ s, f (cc p s) = g (cc p s)) : f = g :=
  RingHom.ext fun z => sub_eq_zero.1 (haus_dvd (p : S) fun n => by
    obtain ⟨s, w, hw⟩ := dense z n
    rw [sub_eq_iff_eq_add'.1 hw]
    exact ⟨f w - g w, by simp only [map_add, map_mul, map_pow, map_natCast, h]; ring⟩)

end

theorem ext_env (f g : Acris0 p →+* ℂ_[p]) (h : ∀ a, f (ac p a) = g (ac p a)) (s : Acris0 p) : f s = g s := by
  obtain ⟨n, r, e⟩ := G.ainfP_exists_p_pow_mul_eq_algebraMap s.val
  have e' : (p : Acris0 p) ^ n * s = ac p r := Subtype.ext (by simpa using e)
  have := h r
  rw [← e'] at this
  simp only [map_mul, map_pow, map_natCast] at this
  exact mul_left_cancel₀ (pow_ne_zero n p_ne_zero) this

theorem thetaEnv_ac (a : Ainf p) : thetaEnv p (ac p a) = θ p a := G.thetaAinfP_algebraMap a

theorem thetaCris_ac (a : Ainf p) : thetaCris p (cc p (ac p a)) = θ p a := by
  have e : crisPlus p (cc p (ac p a)) = aD p a := (congrArg (fun z => Z.ιp (mB p _ z)) (cM_alg a)).trans (Z.ιp_i a)
  exact (congrArg (thD p) e).trans (G.thetaBdR_ainfToBdRPlus a)

theorem thetaCris_cc (s : Acris0 p) : thetaCris p (cc p s) = thetaEnv p s :=
  ext_env ((thetaCris p).comp (cc p)) _ (fun a => (thetaCris_ac a).trans (thetaEnv_ac a).symm) s

theorem theta_onto {c : ℂ_[p]} (h : ‖c‖ ≤ 1) : ∃ a, thetaCris p (cc p (ac p a)) = c := by
  obtain ⟨a, ha⟩ := θ_surj (p := p) ⟨c, (mem_padicComplexInt_iff_norm_le_one₃ _).2 h⟩
  exact ⟨a, by rw [thetaCris_ac, ha]⟩

theorem norm_theta (z : Acris p) : ‖thetaCris p z‖ ≤ 1 := by
  by_contra hz
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖(p : ℂ_[p])‖⁻¹ (not_le.1 hz)
  have h1 : 1 < ‖(p : ℂ_[p]) * thetaCris p z ^ n‖ := by
    rw [norm_mul, norm_pow]
    exact (inv_lt_iff_one_lt_mul₀' norm_p_padicComplex_pos).1 hn
  have h0 : (p : ℂ_[p]) * thetaCris p z ^ n ≠ 0 := norm_pos_iff.1 (one_pos.trans h1)
  obtain ⟨a, ha⟩ := theta_onto (c := -((p : ℂ_[p]) * thetaCris p z ^ n)⁻¹) (by
    rw [norm_neg, norm_inv]; exact inv_le_one_of_one_le₀ h1.le)
  have := acris_isAdicComplete_span_p (p := p)
  have u := (unit_one_add (span {(p : Acris p)}) (x := p * (z ^ n * cc p (ac p a)))
    (mem_span_singleton.2 (dvd_mul_right _ _))).map (thetaCris p)
  rw [map_add, map_one, map_mul, map_mul, map_pow, map_natCast, ha, ← mul_assoc, mul_neg, mul_inv_cancel₀ h0, add_neg_cancel] at u
  exact not_isUnit_zero u

theorem split_ker {z : Acris p} (hz : thetaCris p z = 0) (k : ℕ) :
    ∃ s w, thetaEnv p s = 0 ∧ thetaCris p w = 0 ∧ z = cc p s + p ^ k * w := by
  obtain ⟨s, w, hw⟩ := dense z k
  obtain ⟨a, ha⟩ := theta_onto (norm_theta w)
  have e : z = cc p (s + p ^ k * ac p a) + p ^ k * (w - cc p (ac p a)) := by
    simp only [map_add, map_mul, map_pow, map_natCast]; linear_combination hw
  have e' : thetaCris p (w - cc p (ac p a)) = 0 := by rw [map_sub, ha, sub_self]
  refine ⟨_, _, ?_, e', e⟩
  rw [e, map_add, map_mul, e', mul_zero, add_zero, thetaCris_cc] at hz
  exact hz

theorem factorial_dvd (n : ℕ) : (n ! : Acris p) ∣ p ^ n := by
  obtain ⟨c, hc⟩ := exists_pow_div_factorial (p := p) n
  have := congrArg ((algebraMap (Ainf p) (Acris p)).comp (algebraMap ℤ_[p] _)) hc
  rw [map_mul, map_pow, map_natCast, map_natCast] at this
  exact ⟨_, this.symm⟩

theorem factorial_cancel (n : ℕ) (x y : Acris p) (h : n ! * x = n ! * y) : x = y := by
  have t : ∀ (k : ℕ) (x : Acris p), p ^ k * x = 0 → x = 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => exact fun x e => W.acris_eq_zero_of_p_mul_eq_zero₂ x (ih _ (by linear_combination e))
  obtain ⟨c, hc⟩ := factorial_dvd (p := p) n
  exact sub_eq_zero.1 (t n _ (by rw [hc]; linear_combination c * h))

theorem exists_dp_cris (γ : DividedPowers (RingHom.ker (thetaEnv p))) : Nonempty (DividedPowers (RingHom.ker (thetaCris p))) := by
  refine exists_dp factorial_cancel (fun n x h => ?_) fun n z hz => ?_
  · rw [RingHom.mem_ker, map_mul, map_natCast] at h
    exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 n.factorial_ne_zero)
  · obtain ⟨s, w, hs, -, e⟩ := split_ker hz n
    have h1 : (n ! : Acris p) ∣ z ^ n - cc p s ^ n :=
      ((factorial_dvd n).trans ⟨w, by rw [e]; ring⟩).trans (sub_dvd_pow_sub_pow z (cc p s) n)
    have h2 : (n ! : Acris p) ∣ cc p s ^ n :=
      ⟨cc p (γ.dpow n s), by rw [← map_pow, ← γ.factorial_mul_dpow_eq_pow hs, map_mul, map_natCast]⟩
    simpa using dvd_add h1 h2

theorem isDPMorphism_cc (γ₀ : DividedPowers (RingHom.ker (thetaEnv p))) (γ : DividedPowers (RingHom.ker (thetaCris p))) :
    γ₀.IsDPMorphism γ (cc p) where
  ideal_comp := map_le_iff_le_comap.2 fun s hs => (thetaCris_cc s).trans hs
  dpow_comp {n} s hs := factorial_cancel n _ _ (by
    rw [γ.factorial_mul_dpow_eq_pow ((thetaCris_cc s).trans hs), ← map_pow, ← γ₀.factorial_mul_dpow_eq_pow hs, map_mul, map_natCast])

variable {R : Type} [CommRing R] [IsAdicComplete (span {(p : R)}) R] {π : R →+* PadicComplexIntegers₃ p} (δ : DividedPowers (RingHom.ker π))
include δ

theorem lift_unique (f g : Ainf p →+* R) (h : ∀ a, π (f a) = π (g a)) : f = g :=
  ext_inf f g fun x => by
    have e : tm x = tm (rt 1 x) ^ p := by rw [← tiltTeichmuller_pow, tiltRoot_succ_pow, tiltRoot_zero]
    rw [e, map_pow, map_pow]
    exact dvd_pow_sub δ Fact.out (by rw [RingHom.mem_ker, map_sub, h, sub_self])

theorem exists_lift (hπ : Function.Surjective π) : ∃ f : Ainf p →+* R, ∀ a, π (f a) = θ p a := by
  have : Fact (¬IsUnit (p : R)) := ⟨fun h => (Fact.out : ¬IsUnit (p : PadicComplexIntegers₃ p)) (by simpa using h.map π)⟩
  let q : R →+* ModP (PadicComplexIntegers₃ p) p := (Ideal.Quotient.mk _).comp π
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective.comp hπ
  let u : R →+* ModP R p := (frobenius (ModP R p) p).comp (Ideal.Quotient.mk _)
  have hu : ∀ r, u r = Ideal.Quotient.mk _ (r ^ p) := fun r => (map_pow (Ideal.Quotient.mk _) r p).symm
  have le : RingHom.ker q ≤ RingHom.ker u := fun r hr => by
    obtain ⟨c, hc⟩ := mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (show Ideal.Quotient.mk _ (π r) = 0 from hr))
    obtain ⟨c, rfl⟩ := hπ c
    have h1 := dvd_pow_sub δ (Fact.out : p.Prime) (a := r) (b := p * c) (by rw [RingHom.mem_ker, map_sub, hc]; simp)
    have h2 : (p : R) ∣ (p * c) ^ p := dvd_pow (dvd_mul_right _ _) (Fact.out : p.Prime).ne_zero
    rw [RingHom.mem_ker, hu, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
    simpa using dvd_add h1 h2
  let ψ : ModP (PadicComplexIntegers₃ p) p →+* ModP R p := RingHom.liftOfSurjective q hq ⟨u, le⟩
  have hψ : ∀ r, ψ (q r) = u r := fun r => RingHom.liftOfSurjective_comp_apply ..
  let m : Fl p →+* PreTilt R p := Perfection.map p ψ
  have hm : ∀ x, PreTilt.coeff 0 (m x) = ψ (PreTilt.coeff 0 x) := fun _ => rfl
  let f : Ainf p →+* R := (WittVector.fontaineTheta R p).comp (WittVector.map (m.comp (rt 1)))
  refine ⟨f, RingHom.congr_fun (ext_inf (π.comp f) (θ p) fun x => ?_)⟩
  obtain ⟨r, hr⟩ := hπ (rt 1 x).untilt
  have e1 : f (tm x) = (m (rt 1 x)).untilt := by
    simp only [f, RingHom.comp_apply, WittVector.map_teichmuller, WittVector.fontaineTheta_teichmuller]
  have e2 : (p : R) ∣ f (tm x) - r ^ p := by
    rw [← mem_span_singleton, ← Ideal.Quotient.eq, e1, PreTilt.mk_untilt_eq_coeff_zero, hm, ← PreTilt.mk_untilt_eq_coeff_zero, ← hr]
    exact (hψ r).trans (hu r)
  have e3 := map_dvd π e2
  rw [map_natCast, map_sub, map_pow, hr, ← map_pow, tiltRoot_succ_pow, tiltRoot_zero] at e3
  rwa [theta_teichmuller_eq_untilt₂]

end RingUniversal

open RingUniversal in
theorem universal (p : ℕ) [Fact p.Prime] (h : Envelope p) : Universal p := by
  obtain ⟨γ₀, h⟩ := h
  obtain ⟨γ⟩ := exists_dp_cris γ₀
  refine ⟨acris_isAdicComplete_span_p, fun c => ⟨?_, fun hc => let ⟨_, ha⟩ := theta_onto hc; ⟨_, ha⟩⟩, γ, fun R _ _ π hπ δ => ?_⟩
  · rintro ⟨z, rfl⟩
    exact norm_theta z
  obtain ⟨f, hf⟩ := exists_lift δ hπ
  obtain ⟨F₀, ⟨h1, h2⟩, h3⟩ := h R _ δ f fun x hx => (hf x).trans hx
  obtain ⟨F, hF⟩ := ext_ring (cc p) (p : Acris p) F₀ (p : R) dense fun n r e => by
    simpa using map_dvd F₀ (mem_span_singleton_pow_iff_pow_dvd.1 (isCpl_cc_span_p.mem r n (mem_span_singleton_pow_iff_pow_dvd.2 (by simpa using e))))
  have e0 : ∀ s, F (cc p s) = F₀ s := fun s => sub_eq_zero.1 (haus_dvd (p : R) fun n => hF n _ s (by simp))
  let T : Acris p →+* PadicComplexIntegers₃ p := (thetaCris p).codRestrict _ fun z => (mem_padicComplexInt_iff_norm_le_one₃ _).2 (norm_theta z)
  have e1 : ∀ z, (π (F z) : ℂ_[p]) = thetaCris p z := fun z =>
    congrArg Subtype.val (RingHom.congr_fun (ext_cris (π.comp F) T fun s => Subtype.ext (by
      refine ext_env ((SubringClass.subtype _).comp ((π.comp F).comp (cc p))) ((thetaCris p).comp (cc p)) (fun a => ?_) s
      change (π (F (cc p (ac p a))) : ℂ_[p]) = thetaCris p (cc p (ac p a))
      rw [e0, h2, hf, thetaCris_ac])) z)
  have k : ∀ {z}, thetaCris p z = 0 → F z ∈ RingHom.ker π := fun {z} hz => Subtype.ext ((e1 z).trans hz)
  refine ⟨F, ⟨⟨map_le_iff_le_comap.2 fun z hz => k hz, fun {n} z hz => ?_⟩, e1⟩, fun F' ⟨g1, g2⟩ => ?_⟩
  · refine sub_eq_zero.1 (haus_dvd (p : R) fun m => ?_)
    obtain ⟨s, w, hs, hw, rfl⟩ := split_ker hz m
    have hs' : thetaCris p (cc p s) = 0 := (thetaCris_cc s).trans hs
    have a1 := dvd_dpow_sub δ n ((p : R) ^ m) (k hs') (k hw)
    have a2 := map_dvd F (dvd_dpow_sub γ n ((p : Acris p) ^ m) hs' hw)
    rw [map_sub, (isDPMorphism_cc γ₀ γ).dpow_comp s hs, e0, ← h1.dpow_comp s hs, ← e0, map_pow, map_natCast] at a2
    rw [map_add, map_mul, map_pow, map_natCast]
    simpa using dvd_sub a1 a2
  · have a1 := lift_unique δ ((F'.comp (cc p)).comp (ac p)) f fun a => Subtype.ext (by
      rw [hf]; exact (g2 _).trans (thetaCris_ac a))
    have a2 := h3 (F'.comp (cc p)) ⟨g1.comp δ (isDPMorphism_cc γ₀ γ), RingHom.congr_fun a1⟩
    exact ext_cris F' F fun s => (RingHom.congr_fun a2 s).trans (e0 s).symm

end MainClauses.ArithmeticGeometry.Ring
