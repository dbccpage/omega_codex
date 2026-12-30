import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.FormsSurjective

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Complex MvPolynomial Filter Topology
open AppellHumbert₂ (E Period lat Theta fac)
open scoped Real

namespace MetricOscillationTorus
variable {g n d e r : ℕ}

def tens (e : ℕ) (P A B : Fin n → ℂ) (α : Fin n × Fin n × Fin n) : ℂ := P α.1 ^ e * A α.2.1 * B α.2.2

def val {κ : Type} (b : Fin r → MvPolynomial (Fin n) ℂ) (c : κ → Fin r → ℂ) (P : Fin n → ℂ) (α : κ) : ℂ :=
  ∑ i, c α i * eval P (b i)

def unit (P : Fin n → ℂ) : Fin n → ℂ := ((‖P‖ : ℝ) : ℂ)⁻¹ • P

def TwoMinorsVanish {κ : Type} (x y : κ → ℂ) : Prop := ∀ α β, x α * y β = x β * y α

theorem TwoMinorsVanish.smul {κ : Type} {x y : κ → ℂ} (h : TwoMinorsVanish x y) (s t : ℂ) : TwoMinorsVanish (s • x) (t • y) := fun α β => by
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination s * t * h α β

theorem norm_unit {P : Fin n → ℂ} (h : P ≠ 0) : ‖unit P‖ = 1 := by
  rw [unit, norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem tens_smul (p q s : ℂ) (P A B : Fin n → ℂ) : tens e (p • P) (q • A) (s • B) = (p ^ e * q * s) • tens e P A B := by
  funext α
  simp only [tens, Pi.smul_apply, smul_eq_mul]
  ring

theorem val_smul {κ : Type} {b : Fin r → MvPolynomial (Fin n) ℂ} (hb : ∀ i, (b i).IsHomogeneous e) (c : κ → Fin r → ℂ)
    (t : ℂ) (P : Fin n → ℂ) : val b c (t • P) = t ^ e • val b c P := by
  funext α
  simp only [val, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, fun i => FormsOntoTheta.eval_smul (hb i) t P]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem val_smul_left {κ : Type} (b : Fin r → MvPolynomial (Fin n) ℂ) (c : κ → Fin r → ℂ)
    (t : ℂ) (P : Fin n → ℂ) : val b (t • c) P = t • val b c P := by
  funext α
  simp only [val, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem continuous_val {κ : Type} (b : Fin r → MvPolynomial (Fin n) ℂ) :
    Continuous fun p : (κ → Fin r → ℂ) × (Fin n → ℂ) => val b p.1 p.2 := by
  refine continuous_pi fun α => ?_
  simp only [val, eval_eq']
  fun_prop

theorem continuous_tens : Continuous fun p : (Fin n → ℂ) × (Fin n → ℂ) × (Fin n → ℂ) => tens e p.1 p.2.1 p.2.2 := by
  refine continuous_pi fun α => ?_
  simp only [tens]
  fun_prop

theorem exists_norm (P : Fin (n + 1) → ℂ) : ∃ i, ‖P i‖ = ‖P‖ := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖P i‖
  exact ⟨i, (norm_le_pi_norm P i).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi)⟩

theorem norm_tens (P A B : Fin (n + 1) → ℂ) : ‖tens e P A B‖ = ‖P‖ ^ e * ‖A‖ * ‖B‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_) ?_
  · simp only [tens, norm_mul, norm_pow]
    gcongr <;> exact norm_le_pi_norm _ _
  · obtain ⟨l, hl⟩ := exists_norm P
    obtain ⟨i, hi⟩ := exists_norm A
    obtain ⟨j, hj⟩ := exists_norm B
    have := norm_le_pi_norm (tens e P A B) (l, i, j)
    simpa only [tens, norm_mul, norm_pow, hl, hi, hj] using this

variable (F : Frame g n d)

theorem chi_ne (a : HomologyBasisIndex g → ℤ) : F.χ a ≠ 0 := norm_ne_zero_iff.1 (by rw [F.norm]; exact one_ne_zero)

theorem theta_shift (a : HomologyBasisIndex g → ℤ) (v : E g) :
    F.θ (v + lat F.Ω a) = (F.χ a * fac ((d : ℂ) • 1) (lat F.Ω a) v) • F.θ v := funext fun i => (F.theta i).shift a v

theorem continuous_theta : Continuous F.θ := continuous_pi fun i => (F.theta i).diff.continuous

theorem nrm_pos (z : E g) : 0 < F.nrm z := mul_pos (norm_pos_iff.2 (F.ne z)) (Real.exp_pos _)

theorem continuous_nrm : Continuous F.nrm := by
  have := continuous_theta F
  change Continuous fun z => ‖F.θ z‖ * Real.exp (-(π * d * ‖z‖ ^ 2 / 2))
  fun_prop

theorem nrm_shift (a : HomologyBasisIndex g → ℤ) (v : E g) : F.nrm (v + lat F.Ω a) = F.nrm v := by
  have h : ∀ x : E g, ((d : ℂ) • (1 : E g →L[ℂ] E g)) x = (d : ℂ) • x := fun _ => rfl
  rw [Frame.nrm, Frame.nrm, theta_shift, norm_smul, norm_mul, F.norm, one_mul, fac, Complex.norm_exp, mul_comm _ ‖F.θ v‖,
    mul_assoc, ← Real.exp_add, add_comm v, @norm_add_sq ℂ, h, h, inner_smul_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K]
  congr 2
  generalize inner ℂ (lat F.Ω a) v = x
  have : ((π : ℂ) * ((d : ℂ) * x) + π / 2 * ((d : ℂ) * ((‖lat F.Ω a‖ : ℝ) : ℂ) ^ 2)) =
      ((π * d : ℝ) : ℂ) * x + ((π / 2 * (d * ‖lat F.Ω a‖ ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  simp only [Complex.coe_algebraMap, this, add_re, re_ofReal_mul, ofReal_re, RCLike.re_to_complex]
  ring

theorem exists_extr : ∃ v₀ v₁, ∀ v, F.nrm v₀ ≤ F.nrm v ∧ F.nrm v ≤ F.nrm v₁ := by
  have hc : Continuous fun x => F.nrm (F.Ω x) := (continuous_nrm F).comp F.Ω.toLinearMap.continuous_of_finiteDimensional
  have hn : (Set.Icc (0 : HomologyBasisIndex g → ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨x₀, -, h₀⟩ := isCompact_Icc.exists_isMinOn hn hc.continuousOn
  obtain ⟨x₁, -, h₁⟩ := isCompact_Icc.exists_isMaxOn hn hc.continuousOn
  refine ⟨F.Ω x₀, F.Ω x₁, fun v => ?_⟩
  obtain ⟨x, rfl⟩ := F.Ω.surjective v
  have hx : F.Ω x = F.Ω (fun i => Int.fract (x i)) + lat F.Ω fun i => ⌊x i⌋ := by
    rw [lat, ← map_add]
    congr 1
    funext i
    simp
  have hm : (fun i => Int.fract (x i)) ∈ Set.Icc (0 : HomologyBasisIndex g → ℝ) 1 :=
    ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
  rw [hx, nrm_shift]
  exact ⟨h₀ hm, h₁ hm⟩

def sec (e : ℕ) (w v : E g) := tens e (F.θ v) (F.θ (v + w)) (F.θ (v - w))

theorem sec_ne (w v : E g) : sec F e w v ≠ 0 := by
  have h := fun z => norm_pos_iff.2 (F.ne z)
  rw [← norm_pos_iff, sec, norm_tens]
  exact mul_pos (mul_pos (pow_pos (h _) _) (h _)) (h _)

theorem theta_sec (w : E g) (α) : Theta F.Ω ((((e + 2) * d : ℕ) : ℂ) • 1) (F.χ ^ (e + 2)) fun v => sec F e w v α where
  diff := (((F.theta _).diff.pow e).mul ((F.theta _).diff.comp (differentiable_id.add_const w))).mul
    ((F.theta _).diff.comp (differentiable_id.sub_const w))
  shift a v := by
    have h : ∀ x : E g, ((d : ℂ) • (1 : E g →L[ℂ] E g)) x = (d : ℂ) • x := fun _ => rfl
    have h2 : fac ((d : ℂ) • 1) (lat F.Ω a) (v + w) * fac ((d : ℂ) • 1) (lat F.Ω a) (v - w) =
        fac ((d : ℂ) • 1) (lat F.Ω a) v ^ 2 := by
      simp only [fac, sq, ← Complex.exp_add, h, inner_smul_right, inner_add_right, inner_sub_right]
      congr 1
      ring
    rw [sec, add_right_comm, add_sub_right_comm, theta_shift, theta_shift, theta_shift, tens_smul, ← FormsOntoTheta.fac_pow,
      Pi.smul_apply, smul_eq_mul, sec, Pi.pow_apply, pow_add (fac _ _ _), ← h2]
    ring

theorem norm_sec (w v : E g) : ‖F.θ v‖⁻¹ ^ (e + 2) * ‖sec F e w v‖ =
    Real.exp (π * d * ‖w‖ ^ 2) * (F.nrm (v + w) * F.nrm (v - w) / F.nrm v ^ 2) := by
  have h := norm_ne_zero_iff.2 (F.ne v)
  have hp : ‖v + w‖ ^ 2 + ‖v - w‖ ^ 2 = 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
    rw [@norm_add_sq ℂ, @norm_sub_sq ℂ]; ring
  have he : Real.exp (-(π * d * ‖v‖ ^ 2 / 2)) ^ 2 = Real.exp (π * d * ‖w‖ ^ 2) *
      (Real.exp (-(π * d * ‖v + w‖ ^ 2 / 2)) * Real.exp (-(π * d * ‖v - w‖ ^ 2 / 2))) := by
    rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    linear_combination π * d / 2 * hp
  rw [sec, norm_tens, Frame.nrm, Frame.nrm, Frame.nrm, mul_pow, he, inv_pow, pow_add]
  field_simp

theorem theta_val {κ : Type} {b : Fin r → MvPolynomial (Fin (n + 1)) ℂ} (hb : ∀ i, (b i).IsHomogeneous e)
    (c : κ → Fin r → ℂ) (α) : Theta F.Ω (((e * d : ℕ) : ℂ) • 1) (F.χ ^ e) fun v => val b c (F.θ v) α where
  diff := by
    have h := fun i => (F.theta i).diff
    simp only [val, eval_eq']
    fun_prop
  shift a v := by
    rw [theta_shift, val_smul hb, mul_pow, FormsOntoTheta.fac_pow, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]

theorem exists_forms (hH : F.Hilb e) : ∃ b : Fin ((e * d) ^ g) → MvPolynomial (Fin (n + 1)) ℂ,
    (∀ i, (b i).IsHomogeneous e) ∧ LinearIndependent ℂ fun i v => eval (F.θ v) (b i) := by
  have : Module.Finite ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ e) :=
    Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ e)
  have h1 := (FormsOntoTheta.ev F e).finrank_range_add_finrank_ker
  rw [FormsOntoTheta.ker_ev, (Submodule.comapSubtypeEquivOfLe (show F.van e ≤ _ from inf_le_left)).finrank_eq, hH] at h1
  have h2 : Module.finrank ℂ (LinearMap.range (FormsOntoTheta.ev F e)) = (e * d) ^ g := by omega
  let b := Module.finBasisOfFinrankEq ℂ _ h2
  have hb : LinearIndependent ℂ fun i => (b i : E g → ℂ) :=
    b.linearIndependent.map' (LinearMap.range (FormsOntoTheta.ev F e)).subtype (Submodule.ker_subtype _)
  choose Q hQ using fun i => (b i).2
  refine ⟨fun i => (Q i).1, fun i => (Q i).2, ?_⟩
  simp only [← hQ] at hb
  exact hb

theorem exists_comb (hc : AppellHumbert₂.StCount) (hd : 0 < d) {b : Fin (((e + 2) * d) ^ g) → MvPolynomial (Fin (n + 1)) ℂ}
    (hb : ∀ i, (b i).IsHomogeneous (e + 2)) (w : E g) :
    ∃ (c : _ → _ → ℂ) (t : ℂ), ‖c‖ = 1 ∧ ∀ v, val b c (F.θ v) = t • sec F e w v := by
  suffices h : ∃ (c : _ → _ → ℂ) (t : ℂ), c ≠ 0 ∧ ∀ v, val b c (F.θ v) = t • sec F e w v by
    obtain ⟨c, t, c0, h⟩ := h
    refine ⟨((‖c‖ : ℝ) : ℂ)⁻¹ • c, ((‖c‖ : ℝ) : ℂ)⁻¹ * t, ?_, fun v => by rw [val_smul_left, h, mul_smul]⟩
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.2 c0)]
  by_cases hl : LinearIndependent ℂ fun i v => eval (F.θ v) (b i)
  · have hs α : (fun v => sec F e w v α) ∈ Submodule.span ℂ (Set.range fun i v => eval (F.θ v) (b i)) := by
      by_contra hne
      refine absurd (hc g F.Ω ((e + 2) * d) _ (F.χ ^ (e + 2)) _ F.principal (Nat.mul_pos (by omega) hd)
        (fun a => pow_ne_zero _ (chi_ne F a)) (fun i => ?_) (hl.finCons hne)) (by omega)
      exact Fin.cases (theta_sec F w α) (fun i => FormsOntoTheta.theta_eval F (hb i)) i
    choose c h using fun α => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hs α)
    have hv v : val b c (F.θ v) = sec F e w v := funext fun α => by
      simpa [val] using congrFun (h α) v
    refine ⟨c, 1, ?_, fun v => by rw [hv, one_smul]⟩
    rintro rfl
    exact sec_ne F w 0 ((hv 0).symm.trans (funext fun α => by simp [val]))
  · obtain ⟨c, h, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hl
    refine ⟨fun _ => c, 0, fun h0 => hi (congrFun (congrFun h0 (0, 0, 0)) i), fun v => funext fun α => ?_⟩
    simpa [val] using congrFun h v

theorem exists_large (hc : AppellHumbert₂.StCount) (hd : 0 < d) {b : Fin (((e + 2) * d) ^ g) → MvPolynomial (Fin (n + 1)) ℂ}
    (hb : ∀ i, (b i).IsHomogeneous (e + 2)) {C : ℝ} (hC : 0 ≤ C) (h : ¬∀ v w, F.nrm v ≤ C * F.nrm w) :
    ∃ (w v₀ v₁ : E g) (c : _ → _ → ℂ), ‖c‖ = 1 ∧ (∀ v, TwoMinorsVanish (val b c (F.θ v)) (sec F e w v)) ∧
      C * ‖val b c (unit (F.θ v₁))‖ ≤ ‖val b c (unit (F.θ v₀))‖ := by
  obtain ⟨v₀, v₁, hv⟩ := exists_extr F
  obtain ⟨c, t, c1, ht⟩ := exists_comb F hc hd hb (v₁ - v₀)
  have p := nrm_pos F
  have hlt : C * F.nrm v₀ ≤ F.nrm v₁ := by
    by_contra hn
    exact h fun v w => (hv v).2.trans ((not_le.1 hn).le.trans (mul_le_mul_of_nonneg_left (hv w).1 hC))
  have hn v : ‖val b c (unit (F.θ v))‖ = ‖t‖ * Real.exp (π * d * ‖v₁ - v₀‖ ^ 2) *
      (F.nrm (v + (v₁ - v₀)) * F.nrm (v - (v₁ - v₀)) / F.nrm v ^ 2) := by
    rw [unit, val_smul hb, ht, norm_smul, norm_smul, norm_pow, norm_inv, Complex.norm_of_nonneg (norm_nonneg _),
      mul_left_comm, norm_sec, mul_assoc ‖t‖]
  refine ⟨v₁ - v₀, v₀, v₁, c, c1, fun v α β => ?_, ?_⟩
  · simp only [ht, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [hn, hn, mul_left_comm, add_sub_cancel]
    refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hC ?_).trans ?_) (by positivity)
    · rw [div_le_one (pow_pos (p _) _), sq]
      exact mul_le_mul (hv _).2 (hv _).2 (p _).le (p _).le
    · rw [le_div_iff₀ (pow_pos (p _) _), sq, ← mul_assoc]
      exact mul_le_mul hlt (hv _).1 (p _).le (p _).le

theorem exists_const (hL : AppellHumbert₂.StLiouville) {κ : Type} {Ω : Period g} {T : E g →L[ℂ] E g} {χ : (HomologyBasisIndex g → ℤ) → ℂ}
    (hχ : ∀ a, χ a ≠ 0) {f s : E g → κ → ℂ} (hf : ∀ α, Theta Ω T χ fun v => f v α) (hs : ∀ α, Theta Ω T χ fun v => s v α)
    (s0 : ∀ v, s v ≠ 0) (h : ∀ v, TwoMinorsVanish (f v) (s v)) : ∃ t : ℂ, ∀ v, f v = t • s v := by
  choose α hα using fun v => Function.ne_iff.1 (s0 v)
  simp only [Pi.zero_apply] at hα
  let B : E g → ℂ := fun v => f v (α v) / s v (α v)
  have hB v β (hβ : s v β ≠ 0) : B v = f v β / s v β := (div_eq_div_iff (hα v) hβ).2 (h v _ _)
  have hd : Differentiable ℂ B := fun v => by
    refine (((hf (α v)).diff v).mul (((hs (α v)).diff v).inv (hα v))).congr_of_eventuallyEq ?_
    filter_upwards [((hs (α v)).diff.continuous.continuousAt (x := v)).eventually_ne (hα v)] with u hu
    exact (hB u _ hu).trans (div_eq_mul_inv _ _)
  have hp a v : B (v + lat Ω a) = B v := by
    have k : χ a * fac T (lat Ω a) v ≠ 0 := mul_ne_zero (hχ a) (Complex.exp_ne_zero _)
    have h1 := (hf (α v)).shift a v
    have h2 := (hs (α v)).shift a v
    rw [hB _ (α v) (by rw [h2]; exact mul_ne_zero k (hα v)), h1, h2, mul_div_mul_left _ _ k]
  refine ⟨B 0, fun v => funext fun β => ?_⟩
  rw [← hL g Ω B hd (fun a v => by rw [hp]) v 0, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, h v _ β,
    mul_div_cancel_right₀ _ (hα v)]

theorem dense_tors (Ω : Period g) {q : ℕ} (hq : 1 < q) {S : Set (E g)} (hS : IsClosed S)
    (h : ∀ (j : ℕ) (a : HomologyBasisIndex g → ℤ), (Ω fun i => a i / (q ^ j : ℕ)) ∈ S) (v : E g) : v ∈ S := by
  obtain ⟨x, rfl⟩ := Ω.surjective v
  have q1 : (1 : ℝ) < q := by exact_mod_cast hq
  have ht : Tendsto (fun j : ℕ => fun i => ((⌊x i * (q : ℝ) ^ j⌋ : ℤ) : ℝ) / (q ^ j : ℕ)) atTop (𝓝 x) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have h0 : Tendsto (fun j : ℕ => x i - ((q : ℝ) ^ j)⁻¹) atTop (𝓝 (x i - 0)) :=
      tendsto_const_nhds.sub (tendsto_pow_atTop_atTop_of_one_lt q1).inv_tendsto_atTop
    rw [sub_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun j => ?_) fun j => ?_
    · have : (0 : ℝ) < q ^ j := by positivity
      simp only [Nat.cast_pow]
      rw [le_div_iff₀ this, sub_mul, inv_mul_cancel₀ this.ne']
      exact (Int.sub_one_lt_floor _).le
    · have : (0 : ℝ) < q ^ j := by positivity
      simp only [Nat.cast_pow]
      rw [div_le_iff₀ this]
      exact Int.floor_le _
  exact hS.mem_of_tendsto ((Ω.toLinearMap.continuous_of_finiteDimensional.tendsto x).comp ht)
    (Eventually.of_forall fun j => h j _)

end MetricOscillationTorus
end AbelianMotives.ClassicalResults₂.SiegelFamily
