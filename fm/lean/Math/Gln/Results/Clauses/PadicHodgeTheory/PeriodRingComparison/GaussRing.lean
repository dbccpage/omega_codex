import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.Statement
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Steps
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.ComparisonMaps

set_option autoImplicit false

noncomputable section

open WittVector PeriodRingTheory Filter Topology FontaineMazurTheory.Local.Periods ReciprocityAllWeights.LocalGlobalCompatibility.Ring
open scoped Nat

namespace MainClauses.ArithmeticGeometry.Ring

variable {ℓ : ℕ} [Fact ℓ.Prime]

local notation "𝒪" => FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ
local notation "𝐂" => PadicComplexCompletion ℓ
local notation "𝐁" => Bmax ℓ
local notation "ι" => ιb ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "㏒" => lg ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "𝐃" => PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ)
local notation "𝐅" => PeriodRingTheory.fil ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ)

variable (ℓ) in
theorem gaussRing : GaussRing ℓ where
  complete := inferInstance
  mul := norm_mul
  unit := isUnit_ell
  norm s a := by rw [norm_ιb_add_mul, norm_p_tiltCompletion_eq_rpow]
  bounded := norm_ιb_le
  dense := Metric.dense_iff.2 fun x r hr => by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr (ell_lt ℓ)
    obtain ⟨l, z, a, eq, near⟩ := exists_pow_mul_near x k
    exact ⟨z, by rw [Metric.mem_ball, dist_eq_norm']; exact near.trans_lt hk, l, a, eq⟩

namespace GaussRingLogarithms

theorem isLog_iff {y l : 𝐃} : PeriodRingTheory.IsLog ℓ 𝒪 y l ↔ ∀ N : ℕ, N ! * l - PadicHodge.TruncatedLogSeries N (y - 1) ∈ 𝐅 (N + 1) := by
  refine forall_congr' fun N => ?_
  have unit : IsUnit (N ! : 𝐃) := by
    simpa using (show (N ! : ℚ_[ℓ]) ≠ 0 from mod_cast N.factorial_ne_zero).isUnit.map (qp ℓ 𝒪)
  rw [← Ideal.unit_mul_mem_iff_mem _ unit, mul_sub, PadicHodge.TruncatedLogSeries, Finset.mul_sum]
  refine iff_of_eq (congrArg (fun s => N ! * l - s ∈ 𝐅 (N + 1)) (Finset.sum_congr rfl fun n hn => ?_))
  have : ((-1) ^ n * (N ! / (n + 1) : ℕ) : ℚ_[ℓ]) = N ! * ((-1) ^ n / (n + 1)) := by
    rw [Nat.cast_div_charZero (Nat.dvd_factorial n.succ_pos (Finset.mem_range.1 hn))]; push_cast; ring
  have := congrArg (qp ℓ 𝒪) this
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, map_natCast] at this
  rw [this, mul_assoc]

theorem log_unique {y l l' : 𝐃} (h : PeriodRingTheory.IsLog ℓ 𝒪 y l) (h' : PeriodRingTheory.IsLog ℓ 𝒪 y l') : l = l' :=
  sub_eq_zero.1 (eq_zero_of_mem_fil fun m => fil_anti m.le_succ (by simpa using sub_mem (h m) (h' m)))

theorem log_mem {y l : 𝐃} (h : PeriodRingTheory.IsLog ℓ 𝒪 y l) : y - 1 ∈ 𝐅 1 := by
  simpa [PadicHodge.TruncatedLogSeries] using sub_mem (isLog_iff.1 h 0) (fil_anti (Nat.le_succ 1) (isLog_iff.1 h 1))

theorem log_div {y y' l l' : 𝐃} (h : PeriodRingTheory.IsLog ℓ 𝒪 (y * y') l) (h' : PeriodRingTheory.IsLog ℓ 𝒪 y' l') : PeriodRingTheory.IsLog ℓ 𝒪 y (l - l') := by
  have : IsDomain 𝐃 := isDomain_deRhamPlus 𝐂
  have : CharZero 𝐃 := charZero_of_injective_ringHom (qp ℓ 𝒪).injective
  have one : y - 1 ∈ 𝐅 1 := by convert sub_mem (log_mem h) (Ideal.mul_mem_left _ y (log_mem h')) using 1; ring
  refine isLog_iff.2 fun N => ?_
  have add := PadicHodge.LS_add_add_mul_sub_mem_pow _ N one (log_mem h')
  rw [← fil_eq_pow 𝐂, show y - 1 + (y' - 1) + (y - 1) * (y' - 1) = y * y' - 1 by ring] at add
  convert add_mem (sub_mem (isLog_iff.1 h N) (isLog_iff.1 h' N)) add using 1
  ring

def Integral (x : 𝐃) : Prop := ∀ m : ℕ, ∃ a, ℓ ^ m * x - iota ℓ 𝒪 a ∈ 𝐅 m

theorem Integral.near {x : 𝐃} (h : Integral x) {m N k : ℕ} (le : N + m ≤ k) : ∃ a, ℓ ^ k * x - ℓ ^ N * iota ℓ 𝒪 a ∈ 𝐅 m := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨a, ha⟩ := h m
  refine ⟨ℓ ^ c * a, ?_⟩
  convert Ideal.mul_mem_left _ ((ℓ : 𝐃) ^ (N + c)) ha using 1
  rw [map_mul, map_pow, map_natCast]; ring

theorem integral_ext {A O : Type} [CommRing A] [CommRing O] {j : A →+* O} (dense : ∀ y k, ∃ l a, (ℓ : O) ^ (l + k) ∣ ℓ ^ l * y - j a)
    {G G' : O →+* 𝐃} (hG : ∀ z, Integral (G z)) (hG' : ∀ z, Integral (G' z)) (h : ∀ a, G (j a) = G' (j a)) (y) : G y = G' y := by
  refine sub_eq_zero.1 (eq_zero_of_mem_fil fun m => mem_fil_of_forall 𝐂 fun k => ?_)
  obtain ⟨l, a, c, hc⟩ := dense y (k + m)
  obtain ⟨b, hb⟩ := hG c m
  obtain ⟨b', hb'⟩ := hG' c m
  have e := congrArg G hc
  have e' := congrArg G' hc
  simp only [map_sub, map_mul, map_pow, map_natCast, h] at e e'
  refine ⟨b - b', mem_fil_of_pow_mul (k := l) ?_⟩
  convert Ideal.mul_mem_left _ ((ℓ : 𝐃) ^ (l + k)) (sub_mem hb hb') using 1
  rw [map_sub]
  linear_combination e - e'

theorem integral_map_of_norm_le_one {x : 𝐁} (h : ‖x‖ ≤ 1) : Integral (jB ℓ 𝒪 𝐂 x) := fun m => by
  obtain ⟨a, ha⟩ : ∃ a, jB ℓ 𝒪 𝐂 (ℓ ^ m * x) - ℓ ^ 0 * iota ℓ 𝒪 a ∈ 𝐅 m := toDeRham_mem_lat_of_norm_le m (by
    rw [norm_mul, norm_pow, zero_add]
    exact mul_le_of_le_one_right (by positivity) h)
  rw [map_mul, map_pow, map_natCast, pow_zero, one_mul] at ha
  exact ⟨a, ha⟩

variable {v : PadicHodge.Fl ℓ →+* PreTilt (PadicAlgClosureIntegers₄ ℓ) ℓ} {F : PadicHodge.BdRPlus ℓ ≃+* PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ (PadicAlgClosureIntegers₄ ℓ)}

theorem ker_eq (h : IsTilt v) : kerTheta ℓ 𝒪 = Ideal.span {WittVector.map v (PadicHodge.xi ℓ)} := Ideal.ext fun a => by
  obtain ⟨a, rfl⟩ := WittVector.map_surjective v h.bij.2 a
  rw [Ideal.mem_span_singleton]
  exact ⟨fun k => map_dvd _ ((PadicHodge.xi_dvd a).2 ((h.ker a).1 k)), fun d => Ideal.mem_of_dvd _ d ((h.ker _).2 PadicHodge.θ_xi)⟩

variable (v F) in
structure IsPlus : Prop where
  tilt : IsTilt v
  value : ∀ a, F (PadicHodge.aD ℓ a) = iota ℓ 𝒪 (WittVector.map v a)
  moves : ∀ (g : PadicHodge.Γ ℓ) x, F (PadicHodge.σDp g x) = deRhamPlusAction ℓ 𝒪 g (F x)

theorem exists_from_ball {A B T U : Type} [CommRing A] [CommRing T] [CommRing U] [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B]
    [NormMulClass B] (unit : IsUnit (ℓ : B)) (lt : ‖(ℓ : B)‖ < 1) (tf : ∀ x : T, ℓ * x = 0 → x = 0) [IsAdicComplete (Ideal.span {(ℓ : T)}) T]
    (j : A →+* B) (le : ∀ x, ‖j x‖ ≤ 1) (near : ∀ (y : B) (k : ℕ), ∃ (l : ℕ) (z : B) (x : A), ℓ ^ l * z = j x ∧ ‖y - z‖ ≤ ‖(ℓ : B)‖ ^ k)
    (f : A →+* T) (small : ∀ x k, ‖j x‖ ≤ ‖(ℓ : B)‖ ^ k → (ℓ : T) ^ k ∣ f x) (κ : T →+* U) (unit' : IsUnit (ℓ : U)) :
    (∃ a : B →+* U, (∀ x, a (j x) = κ (f x)) ∧ ∀ y, ‖y‖ ≤ 1 → ∃ z, a y = κ z) ∧
      ∀ G G' : B →+* 𝐃, (∀ y, ‖y‖ ≤ 1 → Integral (G y)) → (∀ y, ‖y‖ ≤ 1 → Integral (G' y)) → (∀ x, G (j x) = G' (j x)) → ∀ y, G y = G' y := by
  let j₀ := j.codRestrict (ReciprocityAllWeights.LocalGlobalCompatibility.NormOfPrime.ball B) le
  have dense (y : ReciprocityAllWeights.LocalGlobalCompatibility.NormOfPrime.ball B) (k : ℕ) : ∃ l x, (ℓ : ReciprocityAllWeights.LocalGlobalCompatibility.NormOfPrime.ball B) ^ (l + k) ∣ ℓ ^ l * y - j₀ x := by
    obtain ⟨l, z, x, eq, near⟩ := near y.val k
    refine ⟨l, x, (ReciprocityAllWeights.LocalGlobalCompatibility.NormOfPrime.dvd_iff unit).2 ?_⟩
    have : ((ℓ : ReciprocityAllWeights.LocalGlobalCompatibility.NormOfPrime.ball B) ^ l * y - j₀ x).val = ℓ ^ l * (y.val - z) := by rw [mul_sub, eq]; rfl
    rw [this, norm_mul, norm_pow, pow_add]
    gcongr
  obtain ⟨a₀, base⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.NormOfPrime.exists_extend tf (fun _ => PadicHodge.haus_dvd _) dense (PadicHodge.prec_dvd _) f
    fun x k h => small x k ((ReciprocityAllWeights.LocalGlobalCompatibility.NormOfPrime.dvd_iff unit).1 h)
  have := ReciprocityAllWeights.LocalGlobalCompatibility.NormOfPrime.isLocalization_ball unit lt
  obtain ⟨a, ha⟩ : ∃ a : B →+* U, ∀ y : ReciprocityAllWeights.LocalGlobalCompatibility.NormOfPrime.ball B, a y.val = κ (a₀ y) :=
    ⟨_, IsLocalization.Away.lift_eq (g := κ.comp a₀) (ℓ : ReciprocityAllWeights.LocalGlobalCompatibility.NormOfPrime.ball B) (by rwa [map_natCast])⟩
  exact ⟨⟨a, fun x => (ha (j₀ x)).trans (congrArg _ (base x)), fun y hy => ⟨_, ha ⟨y, hy⟩⟩⟩, fun G G' hG hG' e =>
    RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (ℓ : ReciprocityAllWeights.LocalGlobalCompatibility.NormOfPrime.ball B))
      (RingHom.ext (integral_ext dense (fun z => hG _ z.2) (fun z => hG' _ z.2) e)))⟩

theorem max_base (a : PadicHodge.Ainf ℓ) : PadicHodge.Z.ιp (PadicHodge.mB ℓ _ (PadicHodge.aM ℓ _ (PadicHodge.iR ℓ _ a))) = PadicHodge.aD ℓ a := PadicHodge.Z.ιp_i a

theorem cris_base (a : PadicHodge.Ainf ℓ) : crisPlus ℓ (algebraMap _ _ a) = PadicHodge.aD ℓ a :=
  (congrArg (fun z => PadicHodge.Z.ιp (PadicHodge.mB ℓ _ z)) (PadicHodge.cM_alg a)).trans (max_base a)

namespace IsPlus

variable (h : IsPlus v F)
include h

theorem mem_fil {x} {m : ℕ} : F x ∈ 𝐅 m ↔ PadicHodge.G.xiBdRPlus ℓ ^ m ∣ x := by
  rw [PeriodRingTheory.fil_eq_span 𝐂 (ker_eq h.tilt), Ideal.mem_span_singleton, ← h.value, ← map_pow, map_dvd_iff]

theorem integral_max (onto : Function.Surjective (PadicHodge.iR ℓ ℤ_[ℓ])) (z) : Integral (F (PadicHodge.Z.ιp (PadicHodge.mB ℓ _ z))) := fun m => by
  obtain ⟨r, w, e⟩ := PadicHodge.M_decP m z
  obtain ⟨a, rfl⟩ := onto r
  have e := congrArg (fun z => PadicHodge.Z.ιp (PadicHodge.mB ℓ _ z)) e
  simp only [map_add, map_mul, map_pow, map_natCast, max_base] at e
  refine ⟨WittVector.map v a, ?_⟩
  rw [← h.value, ← map_natCast F, ← map_pow, ← map_mul, ← map_sub, h.mem_fil, e, add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem isLog_of {x l} (near : ∀ N, PadicHodge.G.xiBdRPlus ℓ ^ (N + 1) ∣ l - PadicHodge.Z.sL N x) {y} (e : F x = y - 1) : PeriodRingTheory.IsLog ℓ 𝒪 y (F l) :=
  isLog_iff.2 fun N => by
    have := h.mem_fil.2 ((near N).mul_left (N ! : PadicHodge.BdRPlus ℓ))
    rw [mul_sub, PadicHodge.Z.fac_sL, map_sub, map_mul, map_natCast] at this
    rw [← e]
    exact (PadicHodge.map_truncatedLogSeries F.toRingHom N x) ▸ this

theorem isLog_logT {e : PadicHodge.Fl ℓ} (he : e.untilt = 1) : PeriodRingTheory.IsLog ℓ 𝒪 (iota ℓ 𝒪 (teichmuller ℓ (v e))) (F (crisPlus ℓ (PadicHodge.logT e))) :=
  h.isLog_of (PadicHodge.Z.log_D he) (by rw [h.value, map_sub, map_sub, map_one, map_one, map_teichmuller])

theorem jB_log_eq_crisPlus_logT {e : PadicHodge.Fl ℓ} (he : e.untilt = 1) : jB ℓ 𝒪 𝐂 (㏒ (v e)) = F (crisPlus ℓ (PadicHodge.logT e)) :=
  log_unique (isLog_teichmullerLog (h.tilt.sharp_iff.2 he)) (h.isLog_logT he)

theorem isLog_div {ϖ e} (he : e.untilt = 1) (eq : v (PadicHodge.pb ℓ) = ϖ * v e) :
    PeriodRingTheory.IsLog ℓ 𝒪 (qp ℓ 𝒪 (ℓ : ℚ_[ℓ])⁻¹ * iota ℓ 𝒪 (teichmuller ℓ ϖ)) (F (logPFlatDivP ℓ - crisPlus ℓ (PadicHodge.logT e))) := by
  rw [map_sub]
  refine log_div (h.isLog_of (PadicHodge.Z.ex_ell (p := ℓ)).choose_spec.1 (isUnit_p_deRhamPlus.mul_left_cancel ?_)) (h.isLog_logT he)
  have one : (ℓ : 𝐃) * qp ℓ 𝒪 (ℓ : ℚ_[ℓ])⁻¹ = 1 := by rw [← map_natCast (qp ℓ 𝒪), ← map_mul, mul_inv_cancel₀ (NeZero.ne _), map_one]
  have := congrArg F (PadicHodge.Z.p_x0 (p := ℓ))
  rw [map_mul, map_natCast, map_neg, h.value, PadicHodge.xi, map_sub, map_sub, map_natCast, map_natCast, map_teichmuller, eq, map_mul, map_mul] at this
  rw [this]
  linear_combination (-(iota ℓ 𝒪 (teichmuller ℓ ϖ) * iota ℓ 𝒪 (teichmuller ℓ (v e)))) * one

theorem exists_ratio {ϖ} (hϖ : sharp ℓ 𝒪 𝐂 ϖ = ℓ) : ∃ e : PadicHodge.Fl ℓ, e.untilt = 1 ∧ v (PadicHodge.pb ℓ) = ϖ * v e := by
  obtain ⟨η, one, eq⟩ := exists_mul_of_sharp_eq 𝐂 (h.tilt.sharp_primeFlat.trans hϖ.symm) (by rw [hϖ]; exact NeZero.ne _)
  obtain ⟨e, rfl⟩ := h.tilt.bij.2 η
  exact ⟨e, h.tilt.sharp_iff.1 one, eq⟩

theorem small (x) (k : ℕ) (hx : ‖ι (WittVector.map v x)‖ ≤ ‖(ℓ : 𝐁)‖ ^ k) : (ℓ : PadicHodge.AmaxWithCoefficients ℓ ℤ_[ℓ]) ^ k ∣ PadicHodge.aM ℓ _ (PadicHodge.iR ℓ _ x) := by
  let u := RingEquiv.ofBijective (WittVector.map (p := ℓ) v) ⟨WittVector.map_injective v h.tilt.bij.1, WittVector.map_surjective v h.tilt.bij.2⟩
  have back (x) : u.symm.toRingHom (WittVector.map v x) = x := u.symm_apply_apply x
  have le : Ideal.span {(ℓ : Ainf ℓ 𝒪)} ⊔ Ideal.span {teichmuller ℓ (v (PadicHodge.pb ℓ))} ≤ (PadicHodge.J0 ℓ).comap u.symm.toRingHom := by
    refine sup_le ?_ ?_ <;> rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    · rw [map_natCast]; exact PadicHodge.p_mem_J
    · rw [← map_teichmuller, back]; exact PadicHodge.tm_pb_mem_J0
  exact PadicHodge.aM_dvd' (PadicHodge.iR_mem_JR_pow (back x ▸ PadicHodge.map_mem_pow _ le (mem_pow_of_norm_le h.tilt.sharp_primeFlat hx)))

variable (onto : Function.Surjective (PadicHodge.iR ℓ ℤ_[ℓ]))
include onto

theorem exists_beta (z) : ∃ y, jB ℓ 𝒪 𝐂 y = F (crisPlus ℓ (PadicHodge.extA PadicHodge.good_φ z)) := by
  obtain ⟨b, le, hb⟩ := h.tilt.exists_beta
  exact ⟨b z, integral_ext dense_cris (G := (jB ℓ 𝒪 𝐂).comp b) (G' := F.toRingHom.comp ((crisPlus ℓ).comp (PadicHodge.extA PadicHodge.good_φ)))
    (fun z => integral_map_of_norm_le_one (le z)) (fun z => h.integral_max onto _) (fun a => by
      change jB ℓ 𝒪 𝐂 (b _) = F (crisPlus ℓ (PadicHodge.extA _ _))
      rw [hb, toDeRham_apply_Ainf, PadicHodge.ainfExtension_algebraMap_of_good, cris_base, h.value]) z⟩

omit onto in
theorem exists_map_and_ext_on_wittVector : (∃ γ : 𝐁 →+* PadicHodge.Z.B0 ℓ, (∀ x, γ (ι (WittVector.map v x)) = PadicHodge.mB ℓ _ (PadicHodge.aM ℓ _ (PadicHodge.iR ℓ _ x))) ∧
      ∀ y, ‖y‖ ≤ 1 → ∃ z, γ y = PadicHodge.mB ℓ _ z) ∧
    ∀ G G' : 𝐁 →+* 𝐃, (∀ y, ‖y‖ ≤ 1 → Integral (G y)) → (∀ y, ‖y‖ ≤ 1 → Integral (G' y)) →
      (∀ x, G (ι (WittVector.map v x)) = G' (ι (WittVector.map v x))) → ∀ y, G y = G' y := by
  have := PadicHodge.isAdicComplete_MA_span_p (p := ℓ) (A := ℤ_[ℓ])
  obtain ⟨j, hj⟩ : ∃ j : PadicHodge.Ainf ℓ →+* 𝐁, ∀ x, ι (WittVector.map v x) = j x := ⟨(ι).comp (WittVector.map v), fun _ => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : PadicHodge.Ainf ℓ →+* PadicHodge.AmaxWithCoefficients ℓ ℤ_[ℓ], ∀ x, PadicHodge.aM ℓ _ (PadicHodge.iR ℓ _ x) = f x := ⟨(PadicHodge.aM ℓ _).comp (PadicHodge.iR ℓ _), fun _ => rfl⟩
  have small := h.small
  have near := h.tilt.near
  have le (x) : ‖j x‖ ≤ 1 := by rw [← hj]; exact norm_ιb_le _
  simp only [hj, hf] at small near ⊢
  exact exists_from_ball (B := 𝐁) (isUnit_ell (ℓ := ℓ)) (ell_lt ℓ) PadicHodge.amax_eq_zero_of_p_mul_eq_zero₃ j le near f small (PadicHodge.mB ℓ _) PadicHodge.isUnit_p_bmaxPlusWithCoefficients

theorem exists_gamma : ∃ γ : 𝐁 →+* PadicHodge.Z.B0 ℓ, (∀ y, F (PadicHodge.Z.ιp (γ y)) = jB ℓ 𝒪 𝐂 y) ∧ ∀ y, γ (fr y) = (PadicHodge.mφ ℓ _).B (γ y) := by
  obtain ⟨⟨γ, base, ball⟩, ext⟩ := h.exists_map_and_ext_on_wittVector
  obtain ⟨κ, hκ⟩ : ∃ κ : PadicHodge.Z.B0 ℓ →+* 𝐃, ∀ y, κ y = F (PadicHodge.Z.ιp y) := ⟨F.toRingHom.comp PadicHodge.Z.ιp, fun _ => rfl⟩
  have one := ext (κ.comp γ) (jB ℓ 𝒪 𝐂) (fun y hy => by
    obtain ⟨z, e⟩ := ball y hy
    rw [RingHom.comp_apply, e, hκ]
    exact h.integral_max onto _) (fun _ => integral_map_of_norm_le_one) fun x => by rw [RingHom.comp_apply, base, hκ, max_base, h.value, toDeRham_apply_Ainf]
  have two := ext ((κ.comp (PadicHodge.mφ ℓ _).B).comp γ) ((jB ℓ 𝒪 𝐂).comp fr) (fun y hy => by
    obtain ⟨z, e⟩ := ball y hy
    rw [RingHom.comp_apply, RingHom.comp_apply, e, PadicHodge.Mor.B_alg, hκ]
    exact h.integral_max onto _) (fun y hy => by
    rw [RingHom.comp_apply]
    exact integral_map_of_norm_le_one ((norm_fr_le _).trans hy)) fun x => by
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, base, PadicHodge.Mor.B_alg, PadicHodge.φM_i, hκ, max_base, h.value, fr_map, toDeRham_apply_Ainf]
  simp only [RingHom.comp_apply, hκ] at one two
  exact ⟨γ, one, fun y => PadicHodge.Z.ιp_inj (F.injective ((one _).trans (two y).symm))⟩

end IsPlus

end GaussRingLogarithms

end MainClauses.ArithmeticGeometry.Ring
