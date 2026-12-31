import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.RingHomExtension
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.PeriodRings
import Gln.Reciprocity.FontaineMazur.Local.Periods.PeriodRing
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline

set_option maxHeartbeats 150000

noncomputable section

open WittVector PeriodRingTheory Filter Topology FontaineMazurTheory.Local.Periods
open scoped Nat

namespace ReciprocityAllWeights.LocalGlobalCompatibility.Ring

variable {ℓ : ℕ} [Fact ℓ.Prime]

local notation "𝒪" => FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ
local notation "𝐂" => PadicComplexCompletion ℓ
local notation "𝐁" => Bmax ℓ
local notation "ι" => ιb ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "♯" => sharp ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "㏒" => lg ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)

structure IsTilt (v : PadicHodge.Fl ℓ →+* PreTilt 𝒪 ℓ) : Prop where
  bij : Function.Bijective v
  ker : ∀ a, WittVector.map v a ∈ kerTheta ℓ 𝒪 ↔ PadicHodge.θ ℓ a = 0
  act : ∀ (g : PadicHodge.Γ ℓ) x, v (PadicHodge.σF g x) = g • v x

theorem exists_isTilt {i : 𝒪 →+* PadicHodge.PadicComplexIntegers₃ ℓ} (h : FontaineMazurTheory.Automorphy.CMFields.Comparison.IsDense ℓ i)
    (comm : ∀ (g : PadicHodge.Γ ℓ) x, i (g • x) = PadicHodge.σO g (i x)) : ∃ v : PadicHodge.Fl ℓ →+* PreTilt 𝒪 ℓ, IsTilt v := by
  obtain ⟨v, onto, coeff⟩ := h.exists_tilt
  refine ⟨v, ⟨(injective_iff_map_eq_zero v).2 fun x zero => Perfection.ext fun n => ?_, onto⟩, fun a => ?_, fun g x => Perfection.ext fun n => ?_⟩
  · have := (coeff x n 0).1 (by rw [zero, map_zero]; rfl)
    rw [map_zero, map_zero] at this
    exact this.symm
  · have le (n : ℕ) : Ideal.span {(ℓ : 𝒪)} ^ n ≤ (Ideal.span {(ℓ : PadicHodge.PadicComplexIntegers₃ ℓ)} ^ n).comap i := by simp [Ideal.span_singleton_pow, Ideal.span_le]
    have natural (n : ℕ) : (Ideal.quotientMap _ i (le (n + 1))).comp ((fontaineThetaModPPow 𝒪 ℓ n).comp (WittVector.map v)) =
        fontaineThetaModPPow (PadicHodge.PadicComplexIntegers₃ ℓ) ℓ n := by
      refine eq_of_apply_teichmuller_eq _ _ ⟨n + 1, ?_⟩ fun x => ?_
      · rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _
      obtain ⟨r, eq⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n (v x))
      rw [RingHom.comp_apply, RingHom.comp_apply, map_teichmuller, thetaMod_teichmuller eq, thetaMod_teichmuller ((coeff ..).1 eq), Ideal.quotientMap_mk,
        i.map_pow]
    have iff (n : ℕ) : fontaineThetaModPPow 𝒪 ℓ n (WittVector.map v a) = 0 ↔ fontaineTheta (PadicHodge.PadicComplexIntegers₃ ℓ) ℓ a ∈ Ideal.span {(ℓ : PadicHodge.PadicComplexIntegers₃ ℓ)} ^ (n + 1) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, mk_pow_fontaineTheta, ← natural]
      exact (map_eq_zero_iff _ (Ideal.quotientMap_injective' (H := le _) fun x => by
        simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using h.dvd _ x)).symm
    simp only [kerTheta, Ideal.mem_iInf, RingHom.mem_ker, iff]
    exact ⟨fun mem => IsHausdorff.haus' (I := Ideal.span {(ℓ : PadicHodge.PadicComplexIntegers₃ ℓ)}) _ fun n => by
      simpa [SModEq.zero] using Ideal.pow_le_pow_right n.le_succ (mem n), fun e => by simp [e]⟩
  · obtain ⟨r, eq⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n (v x))
    exact ((coeff (tiltMap ℓ _ (PadicHodge.σO g) x) n (g • r)).2 (comm g r ▸ (coeff_tiltMap (PadicHodge.σO g) ((coeff ..).1 eq)).symm)).symm.trans
      (coeff_tiltMap (MulSemiringAction.toRingHom _ 𝒪 g) eq).symm

variable (ℓ) in
theorem ell_lt : ‖(ℓ : 𝐁)‖ < 1 := norm_p_tiltCompletion_lt_one

theorem log_pow_of_sharp_eq_one {η : PreTilt 𝒪 ℓ} (h : ♯ η = 1) (n : ℕ) : ㏒ (η ^ n) = n * ㏒ η := by
  induction n with
  | zero =>
    have := teichmullerLog_mul (C := 𝐂) (η := (1 : PreTilt 𝒪 ℓ)) (norm_sharp_sub_one (map_one _)) (norm_sharp_sub_one (map_one _))
    rw [mul_one] at this
    simpa using this
  | succ n ih => rw [pow_succ, teichmullerLog_mul (norm_sharp_sub_one (by rw [map_pow, h, one_pow])) (norm_sharp_sub_one h), ih]; push_cast; ring

theorem dense_cris (y : PadicHodge.Acris ℓ) (k : ℕ) : ∃ l a, (ℓ : PadicHodge.Acris ℓ) ^ (l + k) ∣ ℓ ^ l * y - algebraMap (PadicHodge.Ainf ℓ) _ a := by
  obtain ⟨s, hs⟩ := PadicHodge.isCpl_cc_span_p.dense y k
  obtain ⟨c, hc⟩ := PadicHodge.mem_span_singleton_pow_iff_pow_dvd.1 hs
  obtain ⟨⟨a, _, l, rfl⟩, e⟩ := IsLocalization.surj (Submonoid.powers (ℓ : PadicHodge.Ainf ℓ)) s.1
  have : PadicHodge.ac ℓ a = ℓ ^ l * s := Subtype.ext (by simpa [mul_comm] using e.symm)
  have : algebraMap (PadicHodge.Ainf ℓ) (PadicHodge.Acris ℓ) a = ℓ ^ l * PadicHodge.cc ℓ s := (congrArg (PadicHodge.cc ℓ) this).trans (by simp only [map_mul, map_pow, map_natCast])
  rw [map_natCast] at hc
  exact ⟨l, a, c, by rw [this, ← mul_sub, hc]; ring⟩

theorem bounded_ext {F G : PadicHodge.Acris ℓ →+* 𝐁} (hF : ∀ z, ‖F z‖ ≤ 1) (hG : ∀ z, ‖G z‖ ≤ 1)
    (h : ∀ a : PadicHodge.Ainf ℓ, F (algebraMap _ _ a) = G (algebraMap _ _ a)) (z) : F z = G z :=
  NormOfPrime.bounded_ext (B := 𝐁) (p := ℓ) (isUnit_ell (ℓ := ℓ)) (ell_lt ℓ) dense_cris hF hG h z

variable {v : PadicHodge.Fl ℓ →+* PreTilt (PadicAlgClosureIntegers₄ ℓ) ℓ}

theorem fr_map (a) : fr (ι (WittVector.map v a)) = ι (WittVector.map v (PadicHodge.φA a)) :=
  (fr_ιB _).trans (congrArg _ (WittVector.ext fun n => (coeff_frobenius_charP ..).trans (map_pow v _ _).symm))

theorem φ_σ (g : PadicHodge.Γ ℓ) (a) : PadicHodge.φA (PadicHodge.σA g a) = PadicHodge.σA g (PadicHodge.φA a) := WittVector.ext fun _ => (map_pow (PadicHodge.σF g) _ _).symm

namespace IsTilt

variable (h : IsTilt v)
include h

theorem smul_map (g : PadicHodge.Γ ℓ) (a) : g • ι (WittVector.map v a) = ι (WittVector.map v (PadicHodge.σA g a)) :=
  (smul_ιb g _).trans (congrArg _ (WittVector.ext fun n => (h.act g _).symm))

theorem sharp_iff {e : PadicHodge.Fl ℓ} : ♯ (v e) = 1 ↔ e.untilt = 1 := by
  rw [← teichmuller_mem_fil 𝐂, ← map_one (iota ℓ 𝒪), ← map_sub, iota_mem_fil 𝐂, pow_one, ← map_teichmuller, ← map_one (WittVector.map v), ← map_sub,
    h.ker, map_sub, PadicHodge.theta_teichmuller_eq_untilt₂, map_one, sub_eq_zero]

theorem sharp_primeFlat : ♯ (v (PadicHodge.pb ℓ)) = ℓ := by
  have := (iota_mem_fil 𝐂).2 (pow_one (kerTheta ℓ 𝒪) ▸ (h.ker _).2 PadicHodge.θ_xi)
  rw [PadicHodge.xi, map_sub, map_sub, map_natCast, map_natCast, map_teichmuller] at this
  refine (inv_mul_mem_fil 𝐂).1 (mem_fil_of_pow_mul (k := 1) ?_)
  rw [pow_one, mul_sub, ← mul_assoc, ← map_natCast (qp ℓ 𝒪), ← map_mul, mul_inv_cancel₀ (NeZero.ne _), map_one, one_mul, mul_one, map_natCast]
  simpa using neg_mem this

theorem exists_beta : ∃ b : PadicHodge.Acris ℓ →+* 𝐁, (∀ z, ‖b z‖ ≤ 1) ∧ ∀ a, b (algebraMap _ _ a) = ι (WittVector.map v (PadicHodge.φA a)) := by
  obtain ⟨f, hf⟩ : ∃ f : PadicHodge.AinfP ℓ →+* 𝐁, ∀ a, f (algebraMap _ _ a) = ι (WittVector.map v (PadicHodge.φA a)) :=
    ⟨_, IsLocalization.Away.lift_eq (g := (ι).comp ((WittVector.map v).comp PadicHodge.φA.toRingHom)) (ℓ : PadicHodge.Ainf ℓ) (by rw [map_natCast]; exact isUnit_ell (ℓ := ℓ))⟩
  have bound (a : PadicHodge.Ainf ℓ) : ‖f (algebraMap _ _ a)‖ ≤ 1 := by rw [hf]; exact norm_ιb_le _
  have xi : ‖f (algebraMap _ _ (PadicHodge.xi ℓ))‖ ≤ ‖(ℓ : 𝐁)‖ := by
    rw [PadicHodge.xi, map_sub, map_sub, map_natCast, map_natCast]
    refine (norm_sub_le_max' _ _).trans (max_le le_rfl ?_)
    rw [hf, PadicHodge.frobenius_teichmuller_ainf₂, map_teichmuller, norm_ιb_teichmuller, map_pow, map_pow, h.sharp_primeFlat, norm_pow, norm_p_tiltCompletion_eq_rpow, ← Real.rpow_natCast]
    have : (2 : ℝ) ≤ ℓ := mod_cast (Fact.out : ℓ.Prime).two_le
    exact Real.rpow_le_rpow_of_exponent_ge (norm_ell_pos (ℓ := ℓ)) (norm_ell_lt (ℓ := ℓ)).le (by linarith)
  obtain ⟨z, small, hz⟩ := NormOfPrime.exists_eq_mul (B := 𝐁) (p := ℓ) (isUnit_ell (ℓ := ℓ)) (ell_lt ℓ) xi
  have mem (y) (hy : y ∈ PadicHodge.Acris0 ℓ) : ‖f y‖ ≤ 1 := by
    induction hy using Algebra.adjoin_induction with
    | algebraMap a => exact bound a
    | add x y _ _ a b => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
    | mul x y _ _ a b => rw [map_mul, norm_mul]; exact mul_le_one₀ a (norm_nonneg _) b
    | mem y hy =>
      obtain ⟨x, hx, n, hn⟩ := hy
      obtain ⟨w, rfl⟩ := (PadicHodge.xi_dvd x).2 hx
      obtain ⟨c, hc⟩ := PadicHodge.exists_pow_div_factorial (p := ℓ) n
      have one := congrArg f hn
      have two := congrArg (fun c => f (algebraMap (PadicHodge.Ainf ℓ) _ (algebraMap ℤ_[ℓ] _ c))) hc
      have unit := (PadicHodge.isUnit_factorial (p := ℓ) n).map f
      simp only [map_mul, map_pow, map_natCast, hz] at one two unit
      have : f y = f (algebraMap (PadicHodge.Ainf ℓ) _ (algebraMap ℤ_[ℓ] _ c)) * (z * f (algebraMap _ _ w)) ^ n := unit.mul_left_cancel (by
        rw [one, ← mul_assoc, two, mul_assoc, mul_pow])
      rw [this, norm_mul, norm_pow, norm_mul]
      exact mul_le_one₀ (bound _) (by positivity) (pow_le_one₀ (by positivity) (mul_le_one₀ small (norm_nonneg _) (bound _)))
  obtain ⟨b, le, hb⟩ := NormOfPrime.exists_bounded (B := 𝐁) (p := ℓ) (isUnit_ell (ℓ := ℓ)) (ell_lt ℓ) (j := PadicHodge.cc ℓ)
    (fun y k => ⟨0, (PadicHodge.isCpl_cc_span_p.dense y k).imp fun s hs => by
      have := PadicHodge.mem_span_singleton_pow_iff_pow_dvd.1 hs
      rw [map_natCast] at this
      rwa [zero_add, pow_zero, one_mul]⟩)
    (fun s k dvd => PadicHodge.mem_span_singleton_pow_iff_pow_dvd.1 (PadicHodge.isCpl_cc_span_p.mem s k (PadicHodge.mem_span_singleton_pow_iff_pow_dvd.2 (by rwa [map_natCast]))))
    (f.comp (PadicHodge.Acris0 ℓ).val.toRingHom) fun s => mem _ s.2
  exact ⟨b, le, fun a => (hb (PadicHodge.ac ℓ a)).trans (hf a)⟩

variable {b : PadicHodge.Acris ℓ →+* Bmax ℓ} (le : ∀ z, ‖b z‖ ≤ 1) (hb : ∀ a, b (algebraMap _ _ a) = ιb ℓ _ (PadicComplexCompletion ℓ) (WittVector.map v (PadicHodge.φA a)))
include le hb

theorem beta_act (g : PadicHodge.Γ ℓ) (z) : b (PadicHodge.extA (PadicHodge.good_σ g) z) = g • b z :=
  bounded_ext (F := b.comp (PadicHodge.extA (PadicHodge.good_σ g))) (G := (MulSemiringAction.toRingHom _ 𝐁 g).comp b) (fun _ => le _)
    (fun z => (norm_smul_tiltCompletion g _).trans_le (le z)) (fun a => by
      rw [RingHom.comp_apply, PadicHodge.ainfExtension_algebraMap_of_good, hb, φ_σ, ← h.smul_map, ← hb]; rfl) z

omit h in
theorem beta_frob (z) : b (PadicHodge.extA PadicHodge.good_φ z) = fr (b z) :=
  bounded_ext (F := b.comp (PadicHodge.extA PadicHodge.good_φ)) (G := fr.comp b) (fun _ => le _) (fun z => (norm_fr_le _).trans (le z)) (fun a => by
    rw [RingHom.comp_apply, RingHom.comp_apply, PadicHodge.ainfExtension_algebraMap_of_good, hb, hb, fr_map]) z

theorem beta_log {e : PadicHodge.Fl ℓ} (he : e.untilt = 1) : b (PadicHodge.logT e) = ℓ * ㏒ (v e) := by
  have one := h.sharp_iff.2 he
  rw [← log_pow_of_sharp_eq_one one]
  refine toDeRham_injective₂ (sub_eq_zero.1 (eq_zero_of_mem_fil fun m => mem_fil_of_forall 𝐂 fun k => ?_))
  obtain ⟨s, hs, -⟩ := PadicHodge.ex_sq (PadicHodge.theta_teichmuller_sub_one he)
  let N := ℓ ^ (k + m) + m
  obtain ⟨c, hc⟩ := (PadicHodge.isLog_logTeichmuller he).spec he (k := k + m) (N := N) le_self_add (hs N)
  obtain ⟨a, ha⟩ : ∃ a, jB ℓ 𝒪 𝐂 (b (PadicHodge.logT e - PadicHodge.cc ℓ (s N))) - ℓ ^ k * iota ℓ 𝒪 a ∈ fil ℓ 𝒪 m := toDeRham_mem_lat_of_norm_le m (by
    rw [hc, map_mul, map_pow, map_natCast, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (le c))
  have near := fil_anti (show m ≤ N + 1 by omega) (isLog_teichmullerLog (C := 𝐂) (η := v e ^ ℓ) (by rw [map_pow, one, one_pow]) N)
  have value : jB ℓ 𝒪 𝐂 (b (PadicHodge.cc ℓ (s N))) =
      ∑ n ∈ Finset.range N, qp ℓ 𝒪 ((-1) ^ n / (n + 1 : ℚ_[ℓ])) * (iota ℓ 𝒪 (teichmuller ℓ (v e ^ ℓ)) - 1) ^ (n + 1) := by
    have unit : IsUnit (N ! : DeRhamPeriodRingPlus₂ ℓ 𝒪) := by
      simpa using (show (N ! : ℚ_[ℓ]) ≠ 0 from mod_cast N.factorial_ne_zero).isUnit.map (qp ℓ 𝒪)
    have eq := congrArg (fun s => jB ℓ 𝒪 𝐂 (b (PadicHodge.cc ℓ s))) (hs N)
    have tm : jB ℓ 𝒪 𝐂 (b (PadicHodge.cc ℓ (PadicHodge.ac ℓ (PadicHodge.tm e)))) = iota ℓ 𝒪 (teichmuller ℓ (v e ^ ℓ)) :=
      (congrArg _ (hb _)).trans (by rw [toDeRham_apply_Ainf, PadicHodge.frobenius_teichmuller_ainf₂, map_teichmuller, map_pow v])
    simp only [map_mul, map_natCast, PadicHodge.map_truncatedLogSeries, map_sub, map_one, tm] at eq
    refine unit.mul_left_cancel (eq.trans ?_)
    rw [PadicHodge.TruncatedLogSeries, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have : ((-1) ^ n * (N ! / (n + 1) : ℕ) : ℚ_[ℓ]) = N ! * ((-1) ^ n / (n + 1)) := by
      rw [Nat.cast_div_charZero (Nat.dvd_factorial n.succ_pos (Finset.mem_range.1 hn))]; push_cast; ring
    have := congrArg (qp ℓ 𝒪) this
    rw [map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, map_natCast] at this
    rw [this, mul_assoc]
  refine ⟨a, ?_⟩
  rw [map_sub, map_sub, value] at ha
  convert sub_mem ha near using 1
  ring

end IsTilt

end ReciprocityAllWeights.LocalGlobalCompatibility.Ring
