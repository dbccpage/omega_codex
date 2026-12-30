import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Steps
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.Tilt
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PrimitiveComparison.TiltOfIntegers
import Gln.PadicHodgeTheory.DeRham.RobbaRings.GaussIrrationalRadiusField

set_option autoImplicit false

noncomputable section

open WittVector PadicHodge ReciprocityAllWeights.LocalGlobalCompatibility DeRhamLocal.GaussAux

namespace MainClauses.ArithmeticGeometry.Ring

namespace Unramified

variable {p : ℕ} [Fact p.Prime]

theorem norm_p : ‖(p : Qp p)‖ = (p : ℝ)⁻¹ := npQ.trans DeRhamLocal.norm_p_C

theorem norm_add_pow {w d : Qp p} (hw : ‖w‖ ≤ 1) (hd : ‖d‖ ≤ 1) (n : ℕ) :
    ∃ e, (w + d) ^ p ^ n = w ^ p ^ n + d ^ p ^ n + e ∧ ‖e‖ ≤ (p : ℝ)⁻¹ * ‖d‖ := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (⟨w, hw⟩ : NormOfPrime.ball (Qp p)) ⟨d, hd⟩ n
  have le : ‖r.val‖ ≤ 1 := r.2
  refine ⟨p * d * (w * r.val), ?_, ?_⟩
  · have := congrArg (NormOfPrime.ball (Qp p)).subtype hr
    simp only [map_add, map_mul, map_pow, map_natCast, Subring.subtype_apply] at this
    rw [this]; ring
  · rw [norm_mul, norm_mul, norm_mul, norm_p]
    exact mul_le_of_le_one_right (mul_nonneg q_pos.le (norm_nonneg _)) (mul_le_one₀ hw (norm_nonneg _) le)

theorem norm_sub_max (a b : Qp p) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

theorem exists_pow_near {x : Qp p} (hx : ‖x‖ ≤ 1) : ∃ n, ‖x - x ^ p ^ (n + 1)‖ < 1 := by
  obtain ⟨m, n, lt, h⟩ := pigeon x hx
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have hw : ‖x ^ p ^ (n + 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  have hd := (norm_sub_max _ _).trans (max_le hx hw)
  obtain ⟨e, eq, le⟩ := norm_add_pow hw hd m
  refine ⟨n, lt_of_pow_lt_pow_left₀ (p ^ m) zero_le_one ?_⟩
  rw [add_sub_cancel, ← pow_mul, ← pow_add, add_comm (n + 1) m, ← add_assoc] at eq
  rw [one_pow, ← norm_pow, show (x - x ^ p ^ (n + 1)) ^ p ^ m = x ^ p ^ m - x ^ p ^ (m + n + 1) - e by linear_combination -eq]
  exact (norm_sub_max _ _).trans_lt (max_lt h (le.trans_lt ((mul_le_of_le_one_right q_pos.le hd).trans_lt q_lt_one)))

theorem fixed (L : PadicCoeffField p) (h : ∀ a ∈ L, ‖a‖ < 1 → ‖a‖ ≤ (p : ℝ)⁻¹) {g : Γ p} (hg : HasDegree g 0 0) {a : Qp p} (ha : a ∈ L) : g a = a := by
  have p0 : (p : Qp p) ≠ 0 := norm_pos_iff.1 (norm_p (p := p) ▸ q_pos)
  have near (x : Qp p) (hx : ‖x‖ ≤ 1) : ‖g x - x‖ < 1 := by simpa using hg x hx
  have step (k : ℕ) : ∀ x ∈ L, ‖x‖ ≤ 1 → ‖g x - x‖ ≤ (p : ℝ)⁻¹ ^ k := by
    induction k with
    | zero => exact fun x _ hx => (near x hx).le.trans_eq (pow_zero _).symm
    | succ k ih =>
      intro x mem hx
      obtain ⟨n, hn⟩ := exists_pow_near hx
      have m1 := sub_mem mem (pow_mem mem (p ^ (n + 1)))
      obtain ⟨y, hy⟩ : ∃ y, x - x ^ p ^ (n + 1) = p * y := ⟨_, (mul_inv_cancel_left₀ p0 _).symm⟩
      have y1 : ‖y‖ ≤ 1 := by
        have := h _ m1 hn
        rwa [hy, norm_mul, norm_p, mul_le_iff_le_one_right q_pos] at this
      have m2 : y ∈ L := by
        have := mul_mem (inv_mem (natCast_mem L p)) m1
        rwa [hy, inv_mul_cancel_left₀ p0] at this
      have gy := congrArg g hy
      rw [map_sub, map_pow, map_mul, map_natCast] at gy
      obtain ⟨e, eq, le⟩ := norm_add_pow hx (near x hx).le (n + 1)
      rw [add_sub_cancel] at eq
      by_contra! lt
      have pos : 0 < ‖g x - x‖ := (pow_pos q_pos _).trans lt
      have key : g x - x = (g x - x) ^ p ^ (n + 1) + e + p * (g y - y) := by linear_combination gy - hy + eq
      refine absurd (congrArg norm key) (ne_of_gt ?_)
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)) ?_)
      · rw [norm_pow]
        exact pow_lt_self_of_lt_one₀ pos (near x hx) (Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt)
      · exact le.trans_lt (mul_lt_of_lt_one_left pos q_lt_one)
      · rw [norm_mul, norm_p]
        exact ((mul_le_mul_of_nonneg_left (ih y m2 y1) q_pos.le).trans_eq (pow_succ' _ _).symm).trans_lt lt
  have ball (x) (mem : x ∈ L) (hx : ‖x‖ ≤ 1) : g x = x := by
    by_contra ne
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (sub_ne_zero.2 ne)) (q_lt_one (p := p))
    exact hk.not_ge (step k x mem hx)
  rcases le_total ‖a‖ 1 with l | l
  · exact ball a ha l
  · have := ball a⁻¹ (inv_mem ha) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ l)
    rwa [map_inv₀, inv_inj] at this

theorem norm_eq {L B : Type} [Field L] [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L] [NormedField B] [NormedAlgebra ℚ_[p] B]
    (ψ : L →+* B) (h : ∀ c, ψ (algebraMap ℚ_[p] L c) = algebraMap _ _ c) (a : L) : ‖ψ a‖ = spectralNorm ℚ_[p] L a :=
  spectralNorm_unique_field_norm_ext (f := ⟨⟨fun a => ‖ψ a‖, fun a b => by rw [map_mul, norm_mul]⟩, fun _ => norm_nonneg _,
    fun a => norm_eq_zero.trans (map_eq_zero ψ), fun a b => (congrArg norm (map_add ψ a b)).trans_le (norm_add_le _ _)⟩)
    (fun c => (congrArg norm (h c)).trans (norm_algebraMap' B c)) a

theorem exists_field {A F B : Type} [CommRing A] [Field F] [NormedField B] [NormedAlgebra ℚ_[p] B] (z : ℤ_[p] → A) {c : A →+* F}
    {b : A →+* B} (hc : Function.Injective c) (hb : Function.Injective b) (f : Qp p →+* F)
    (cz : ∀ k, c (z k) = f (algebraMap ℚ_[p] _ (algebraMap _ _ k))) (bz : ∀ k, b (z k) = algebraMap ℚ_[p] B (algebraMap _ _ k)) :
    ∃ L : PadicCoeffField p, (∀ x y a, y ≠ 0 → c x = f a * c y → a ∈ L) ∧ ∀ a ∈ L, ∃ x y, ‖a‖ = ‖b x‖ / ‖b y‖ := by
  have := hc.isDomain c
  obtain ⟨c', c1⟩ : ∃ c' : FractionRing A →+* F, ∀ x, c' (algebraMap _ _ x) = c x := ⟨_, IsFractionRing.lift_algebraMap hc⟩
  obtain ⟨b', b1⟩ : ∃ b' : FractionRing A →+* B, ∀ x, b' (algebraMap _ _ x) = b x := ⟨_, IsFractionRing.lift_algebraMap hb⟩
  let L : PadicCoeffField p := (c'.fieldRange.comap f).toIntermediateField fun k => by
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) k
    exact ⟨algebraMap _ _ (z x) / algebraMap _ _ (z y), by rw [map_div₀, map_div₀, map_div₀, c1, c1, cz, cz]⟩
  obtain ⟨g, hg⟩ := W.lift_inj c' c'.injective (f.comp L.val.toRingHom) fun a => a.2
  refine ⟨L, fun x y a ne e => ⟨algebraMap _ _ x / algebraMap _ _ y, ?_⟩, fun a ha => ?_⟩
  · rw [map_div₀, c1, c1, e, mul_div_cancel_right₀ _ ((map_ne_zero_iff c hc).2 ne)]
  obtain ⟨x, y, -, e⟩ := IsFractionRing.div_surjective (A := A) (g ⟨a, ha⟩)
  refine ⟨x, y, ?_⟩
  rw [← norm_div, ← b1, ← b1, ← map_div₀, e]
  refine (norm_eq (p := p) L.val.toRingHom (fun _ => rfl) ⟨a, ha⟩).trans (norm_eq (b'.comp g) ?_ _).symm
  refine RingHom.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (j := (b'.comp g).comp (algebraMap ℚ_[p] L))
    (k := algebraMap ℚ_[p] B) (RingHom.ext fun k => ?_))
  have : g (algebraMap ℚ_[p] L (algebraMap _ _ k)) = algebraMap _ _ (z k) := c'.injective (by rw [hg, c1, cz]; rfl)
  exact (congrArg b' this).trans ((b1 _).trans (bz k))

theorem exists_tilt : ∃ v : Fl p →+* DeRhamLocal.Flat p, Function.Bijective v ∧ DeRhamLocal.nrm (v (pb p)) = (p : ℝ)⁻¹ := by
  obtain ⟨v, onto, coeff⟩ := ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Tilt.exists_tilt (p := p)
  refine ⟨v, ⟨fun x y e => Perfection.ext fun n => (coeff x n).symm.trans (e ▸ coeff y n), onto⟩, ?_⟩
  have value : DeRhamLocal.sharp p (v (pb p)) = (θ p (tm (pb p))).val := DeRhamLocal.ThetaAux.eq_of_near fun n => by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n (v (pb p)))
    have near := (mk_pow_fontaineTheta n _).trans
      (DeRhamLocal.ThetaAux.thetaMod_teichmuller n (pb p) (ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Tilt.inc p r) ((coeff _ n).symm.trans (congrArg _ hr.symm)))
    exact DeRhamLocal.ThetaAux.norm_sub_trans' (DeRhamLocal.norm_sharp_sub hr.symm) (ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Tilt.mk_pow_eq_iff.1 near)
  rw [DeRhamLocal.nrm, value, theta_teichmuller_eq_untilt₂]
  exact tiltNorm_pFlat₄.trans DeRhamLocal.norm_p_C

theorem exists_beta {B : Type} [NormedField B] [CompleteSpace B] [IsUltrametricDist B] (hp : ‖(p : B)‖ = (p : ℝ)⁻¹) (j : Ainf p →+* B)
    (le : ∀ a, ‖j a‖ ≤ 1) (small : ‖j (tm (pb p))‖ ≤ (p : ℝ)⁻¹) :
    ∃ b : Acris p →+* B, (∀ z, ‖b z‖ ≤ 1) ∧ ∀ a, b (algebraMap _ _ a) = j a := by
  have unit : IsUnit (p : B) := (norm_pos_iff.1 (hp ▸ q_pos)).isUnit
  have lt : ‖(p : B)‖ < 1 := hp ▸ q_lt_one
  obtain ⟨f, hf⟩ : ∃ f : AinfP p →+* B, ∀ a, f (algebraMap _ _ a) = j a :=
    ⟨_, IsLocalization.Away.lift_eq (g := j) (p : Ainf p) (by rwa [map_natCast])⟩
  have hxi : ‖j (xi p)‖ ≤ ‖(p : B)‖ := by
    rw [xi, map_sub, map_natCast, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl (by rwa [norm_neg, hp]))
  obtain ⟨z, z1, hz⟩ := NormOfPrime.exists_eq_mul (B := B) (p := p) unit lt hxi
  have mem (y) (hy : y ∈ Acris0 p) : ‖f y‖ ≤ 1 := by
    induction hy using Algebra.adjoin_induction with
    | algebraMap a => rw [hf]; exact le a
    | add x y _ _ a b => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
    | mul x y _ _ a b => rw [map_mul, norm_mul]; exact mul_le_one₀ a (norm_nonneg _) b
    | mem y hy =>
      obtain ⟨x, hx, n, hn⟩ := hy
      obtain ⟨w, rfl⟩ := (xi_dvd x).2 hx
      obtain ⟨c, hc⟩ := exists_pow_div_factorial (p := p) n
      have one := congrArg f hn
      have two := congrArg (fun c => j (algebraMap ℤ_[p] _ c)) hc
      have unit := (isUnit_factorial (p := p) n).map f
      simp only [map_mul, map_pow, map_natCast, hf, hz] at one two unit
      have : f y = j (algebraMap ℤ_[p] _ c) * (z * j w) ^ n := unit.mul_left_cancel (by
        rw [one, ← mul_assoc, two, mul_assoc, mul_pow])
      rw [this, norm_mul, norm_pow, norm_mul]
      exact mul_le_one₀ (le _) (by positivity) (pow_le_one₀ (by positivity) (mul_le_one₀ z1 (norm_nonneg _) (le _)))
  obtain ⟨b, b1, hb⟩ := NormOfPrime.exists_bounded (B := B) (p := p) unit lt (j := cc p)
    (fun y k => ⟨0, (isCpl_cc_span_p.dense y k).imp fun s hs => by
      have := mem_span_singleton_pow_iff_pow_dvd.1 hs
      rw [map_natCast] at this
      rwa [zero_add, pow_zero, one_mul]⟩)
    (fun s k dvd => mem_span_singleton_pow_iff_pow_dvd.1 (isCpl_cc_span_p.mem s k (mem_span_singleton_pow_iff_pow_dvd.2 (by rwa [map_natCast]))))
    (f.comp (Acris0 p).val.toRingHom) fun s => mem _ s.2
  exact ⟨b, b1, fun a => (hb (ac p a)).trans (hf a)⟩

theorem pow_dvd_of_gn_le {T : Type} [CommRing T] {r : ℝ} (pos : 0 < r) (lt : r < 1) (f : DeRhamLocal.Ainf p →+* T) {ϖ : DeRhamLocal.Flat p}
    (hϖ : DeRhamLocal.nrm ϖ = (p : ℝ)⁻¹) (dvd : (p : T) ∣ f (teichmuller p ϖ)) {a} {k : ℕ} (h : gn r a ≤ (p : ℝ)⁻¹ ^ k) : (p : T) ^ k ∣ f a := by
  have : ball p r ((p : ℝ)⁻¹ ^ k) ≤ (Ideal.span {(p : T) ^ k}).comap f := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨n, x, hx, rfl⟩
    refine Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 ?_)
    rw [map_mul, map_pow, map_natCast]
    rcases le_total k n with l | l
    · exact (pow_dvd_pow _ l).mul_right _
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [sz, pow_add, mul_le_mul_iff_right₀ (pow_pos q_pos n)] at hx
    have : ϖ ^ d ∣ x := DeRhamLocal.flat_dvd_iff.2 (by
      rw [DeRhamLocal.nrm_pow, hϖ]
      refine le_trans ?_ hx
      simpa using Real.rpow_le_rpow_of_exponent_ge' (DeRhamLocal.nrm_nonneg x) (DeRhamLocal.nrm_le_one x) pos.le lt.le)
    rw [pow_add]
    refine mul_dvd_mul_left _ ((pow_dvd_pow_of_dvd dvd d).trans ?_)
    rw [← map_pow, ← map_pow]
    exact map_dvd f (map_dvd _ this)
  exact Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 (this (ball_mono h (mem_ball_gaussNorm pos a))))

theorem exists_gaussNorm_eq_rpow {r : ℝ} (pos : 0 < r) (hi : Irrational r) {a : DeRhamLocal.Ainf p} (h : a ≠ 0) :
    ∃ (n : ℕ) (s : ℚ), gn r a = (p : ℝ)⁻¹ ^ (n + s * r) := by
  obtain ⟨n, x, hx⟩ := exists_dom pos hi h
  have e := gaussNorm_eq_of_sub_lt pos hx
  rw [gaussNorm_p_pow_mul_teichmuller pos] at e
  have ne : x ≠ 0 := by
    rintro rfl
    exact (gaussNorm_pos pos h).ne' (e.trans (sz_zero pos n))
  obtain ⟨s, hs⟩ := exists_nrm_eq ne
  exact ⟨n, s, by rw [e, sz, hs, Real.rpow_add q_pos, Real.rpow_natCast, Real.rpow_mul q_pos.le]⟩

theorem exists_norm (inj : Function.Injective (extA (good_φ (p := p)))) :
    ∃ (B : Type) (_ : NormedField B) (_ : NormedAlgebra ℚ_[p] B) (b : Acris p →+* B) (r : ℝ), Irrational r ∧ Function.Injective b ∧
      (∀ k : ℤ_[p], b (algebraMap (Ainf p) _ (algebraMap _ _ k)) = algebraMap ℚ_[p] B (algebraMap _ _ k)) ∧
      ∀ z, z ≠ 0 → ∃ (m : ℤ) (s : ℚ), ‖b z‖ = (p : ℝ)⁻¹ ^ (m + s * r) := by
  obtain ⟨@⟨r, hi, r1, r2, B, _, _, _, _, j, jz, hj, -⟩⟩ := DeRhamLocal.nonempty_robbaField p
  have pos : 0 < r := q_pos.trans r1
  replace hj (a) : ‖j a‖ = gn r a := eq_of_forall_ge_iff fun c => (hj a c).trans (gaussNorm_le_iff_term_le pos).symm
  have hp : ‖(p : B)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast j, hj, gaussNorm_natCast_p pos]
  obtain ⟨v, bij, hv⟩ := exists_tilt (p := p)
  obtain ⟨f, back⟩ : ∃ f : DeRhamLocal.Ainf p →+* Acris p, ∀ x, f (WittVector.map v x) = algebraMap _ _ (φA x) := by
    let u := RingEquiv.ofBijective (WittVector.map (p := p) v) ⟨WittVector.map_injective v bij.1, WittVector.map_surjective v bij.2⟩
    exact ⟨((algebraMap _ _).comp φA.toRingHom).comp u.symm.toRingHom,
      fun x => congrArg (fun y => algebraMap _ (Acris p) (φA y)) (u.symm_apply_apply x)⟩
  obtain ⟨b, le, hb⟩ := exists_beta hp (j.comp ((WittVector.map v).comp φA.toRingHom)) (fun a => (hj _).trans_le (gaussNorm_le_one pos _)) (by
    change ‖j (WittVector.map v (φA (tm (pb p))))‖ ≤ _
    rw [frobenius_teichmuller_ainf₂, map_teichmuller, hj, gaussNorm_teichmuller pos, sz, pow_zero, one_mul, map_pow, DeRhamLocal.nrm_pow, hv, ← Real.rpow_natCast, ← Real.rpow_mul q_pos.le]
    refine (Real.rpow_le_rpow_of_exponent_ge q_pos q_lt_one.le ?_).trans_eq (Real.rpow_one _)
    exact ((inv_lt_iff_one_lt_mul₀' p_pos).1 r1).le)
  replace hb (a) : b (algebraMap _ _ a) = j (WittVector.map v (φA a)) := hb a
  have near (z) (k : ℕ) : ∃ (l : ℕ) (a : Ainf p), (p : Acris p) ^ (l + k) ∣ p ^ l * z - algebraMap _ _ a ∧
      ‖p ^ l * b z - b (algebraMap _ _ a)‖ ≤ (p : ℝ)⁻¹ ^ (l + k) := by
    obtain ⟨l, a, c, e⟩ := Ring.dense_cris z k
    refine ⟨l, a, ⟨c, e⟩, ?_⟩
    have := congrArg b e
    simp only [map_sub, map_mul, map_pow, map_natCast] at this
    rw [this, norm_mul, norm_pow, hp]
    exact mul_le_of_le_one_right (pow_pos q_pos _).le (le c)
  have binj : Function.Injective b := (injective_iff_map_eq_zero b).2 fun z zero => inj (inj (by
    rw [map_zero, map_zero]
    refine C_haus fun k => ?_
    obtain ⟨l, a, dvd, small⟩ := near z k
    rw [zero, mul_zero, zero_sub, norm_neg, hb, hj] at small
    have one := pow_dvd_of_gn_le pos r2 f hv (by rw [← map_teichmuller, back]; exact W.φJ tm_pb_mem_J0) small
    have two := map_dvd (extA good_φ) (map_dvd (extA good_φ) dvd)
    simp only [map_sub, map_mul, map_pow, map_natCast, ainfExtension_algebraMap_of_good] at two
    rw [back] at one
    exact NormOfPrime.cancel W.acris_eq_zero_of_p_mul_eq_zero₂ (l := l) (by simpa using dvd_add two one)))
  refine ⟨B, inferInstance, inferInstance, b, r, hi, binj, fun k => ?_, fun z ne => ?_⟩
  · rw [hb, AlgHom.commutes]
    exact (congrArg j (wittVector_map_padicInt v k)).trans (jz k)
  have bz := norm_pos_iff.2 ((map_ne_zero_iff b binj).2 ne)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one bz (q_lt_one (p := p))
  obtain ⟨l, a, -, small⟩ := near z k
  have size : ‖p ^ l * b z‖ = (p : ℝ)⁻¹ ^ l * ‖b z‖ := by rw [norm_mul, norm_pow, hp]
  have lt : ‖-(p ^ l * b z - b (algebraMap _ _ a))‖ < ‖p ^ l * b z‖ := by
    rw [norm_neg, size]
    exact small.trans_lt (by rw [pow_add]; exact mul_lt_mul_of_pos_left hk (pow_pos q_pos l))
  have eq := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne'
  rw [max_eq_left lt.le, ← sub_eq_add_neg, sub_sub_cancel, hb, hj, size] at eq
  obtain ⟨n, s, e⟩ := exists_gaussNorm_eq_rpow pos hi (a := WittVector.map v (φA a)) fun e => by
    rw [e, gaussNorm_zero₃ pos] at eq
    exact (mul_pos (pow_pos q_pos l) bz).ne eq
  refine ⟨n - l, s, mul_left_cancel₀ (pow_pos (q_pos (p := p)) l).ne' ?_⟩
  rw [← eq, e, ← Real.rpow_natCast, ← Real.rpow_add q_pos]
  congr 1
  push_cast
  ring

end Unramified

open Unramified

theorem unramified (p : ℕ) [Fact p.Prime] (h : Crystalline p) : St_unramified p := by
  have cris (z : Acris p) : crisToDeRham p (W.cB z) = W.dD p (crisPlus p z) := (congrArg Z.κT (W.βT_c z)).trans (Z.κT_b _)
  have cinj : Function.Injective ((W.dD p).comp (crisPlus p)) := W.dD_injective.comp h.injective.1
  obtain ⟨B, _, _, b, r, hi, binj, bz, value⟩ := exists_norm (p := p) fun x y e => cinj (by
    have : φS (.C (W.cB x)) = φS (.C (W.cB y)) := by
      rw [W.φS_C, W.φS_C]
      exact congrArg _ ((W.extendBcris_acrisToBcris good_φ x).trans ((congrArg W.cB e).trans (W.extendBcris_acrisToBcris good_φ y).symm))
    exact (cris x).symm.trans ((congrArg _ (Polynomial.C_injective (h.phi_injective this))).trans (cris y)))
  have : Nontrivial (BdR p) := W.dD_injective.nontrivial
  have : IsDomain (BdR p) := IsLocalization.isDomain_of_le_nonZeroDivisors (M := deRhamSubmonoid p) _ fun s hs =>
    mem_nonZeroDivisors_of_ne_zero fun e => (IsLocalization.map_units (BdR p) (⟨s, hs⟩ : deRhamSubmonoid p)).ne_zero (by
      subst e; exact map_zero _)
  obtain ⟨L, mem, norm⟩ := exists_field (fun k : ℤ_[p] => algebraMap (Ainf p) (Acris p) (algebraMap _ _ k))
    (c := (algebraMap (BdR p) (FractionRing (BdR p))).comp ((W.dD p).comp (crisPlus p))) ((IsFractionRing.injective _ _).comp cinj) binj
    ((algebraMap (BdR p) _).comp (W.fZ p).toRingHom)
    (fun k => congrArg (algebraMap (BdR p) _) ((cris _).symm.trans (((crisToDeRham p).commutes k).trans ((W.fZ p).commutes k).symm))) bz
  intro x y a ne e g hg
  refine fixed L (fun a ha lt => ?_) hg (mem x y a ne ((congrArg (algebraMap (BdR p) _) e).trans (map_mul ..)))
  by_cases a0 : a = 0
  · rw [a0, norm_zero]; exact q_pos.le
  obtain ⟨x, y, e⟩ := norm a ha
  have pos := (norm_pos_iff.2 a0).ne'
  obtain ⟨m, s, e1⟩ := value x (by rintro rfl; exact pos (by simpa using e))
  obtain ⟨n, t, e2⟩ := value y (by rintro rfl; exact pos (by simpa using e))
  obtain ⟨u, e3⟩ := DeRhamLocal.exists_norm_eq_rpow (c := (a : ℂ_[p])) (norm_ne_zero_iff.1 (by rwa [PadicComplex.norm_extends]))
  rw [PadicComplex.norm_extends] at e3
  rw [e1, e2, e3, ← Real.rpow_sub q_pos, Real.rpow_right_inj q_pos q_lt_one.ne] at e
  have st : (s : ℝ) - t = 0 := by
    by_contra ne
    refine hi ⟨(u - m + n) / (s - t), ?_⟩
    push_cast
    rw [div_eq_iff ne]
    linear_combination e
  have um : (u : ℝ) = (m - n : ℤ) := by push_cast; linear_combination e + r * st
  rw [e3, um] at lt ⊢
  have one : (1 : ℝ) ≤ (m - n : ℤ) := by
    have := (Real.rpow_lt_one_iff_of_pos q_pos).1 lt
    have : (0 : ℝ) < (m - n : ℤ) := (this.resolve_left fun k => k.1.not_gt q_lt_one).2
    exact_mod_cast Int.add_one_le_of_lt (by exact_mod_cast this : (0 : ℤ) < m - n)
  exact (Real.rpow_le_rpow_of_exponent_ge q_pos q_lt_one.le one).trans_eq (Real.rpow_one _)

end MainClauses.ArithmeticGeometry.Ring
