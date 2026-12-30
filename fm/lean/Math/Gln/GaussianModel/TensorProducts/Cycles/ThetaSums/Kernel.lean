import Gln.GaussianModel.AllRanks.TestFunctions.SchwartzSeminorms
import Mathlib

noncomputable section
namespace GaussianTensorProducts.Cycle.Sample
open Grand MeasureTheory Finset Filter Topology
open scoped SchwartzMap FourierTransform ContDiff

def ee (x : ℝ) : ℂ := 𝐞 x

theorem additiveChar_add (x y) : ee (x + y) = ee x * ee y := by simp [ee, AddChar.map_add_eq_mul]
@[simp] theorem additiveChar_zero₂ : ee 0 = 1 := by simp [ee]
@[simp] theorem norm_additiveChar₂ (x) : ‖ee x‖ = 1 := Circle.norm_coe _
@[fun_prop] theorem continuous_additiveChar : Continuous ee := continuous_subtype_val.comp Real.continuous_fourierChar
theorem additiveChar_int (z : ℤ) : ee z = 1 := by
  rw [ee, Real.fourierChar_apply, ← Complex.exp_int_mul_two_pi_mul_I z]; push_cast; ring_nf

def bump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

theorem bump_one {x} (h : |x| ≤ 1 / 4) : bump x = 1 := bump.one_of_mem_closedBall (by simpa [bump] using h)
theorem bump_zero {x} (h : 1 / 2 ≤ |x|) : bump x = 0 := bump.zero_of_le_dist (by simpa [bump] using h)

def plateau : 𝓢(ℝ, ℂ) := (bump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp bump.contDiff)

theorem plateau_apply (x) : plateau x = bump x := rfl

def ker : 𝓢(ℝ, ℂ) := 𝓕 plateau

theorem fourier_eq (F : 𝓢(ℝ, ℂ)) (x) : 𝓕 F x = ∫ ξ, ee (-(ξ * x)) * F ξ := Real.fourier_real_eq _ _

theorem ker_ne : ker 0 ≠ 0 := by
  simpa [ker, fourier_eq, plateau_apply, integral_complex_ofReal] using (bump.integral_pos (μ := volume)).ne'

theorem exists_sum_le (G : 𝓢(ℝ, ℂ)) (k : ℕ) : ∃ C ≥ 1, ∀ (x : ℝ) (s : Finset ℤ), ∑ z ∈ s, ‖G (x - z)‖ * |x - z| ^ k ≤ C := by
  have s : Summable fun z : ℤ => ((1 + |(z : ℝ)|) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
    exact .of_nat_of_neg (by simpa [add_comm] using this) (by simpa [add_comm] using this)
  have p := Schwartz.size_nonneg (k + 2) G
  refine ⟨max 1 (4 * Schwartz.size (k + 2) G * ∑' z : ℤ, ((1 + |(z : ℝ)|) ^ 2)⁻¹), le_max_left .., fun x t => le_max_of_le_right ?_⟩
  grw [← s.sum_le_tsum (t.map (Equiv.subLeft ⌊x⌋).toEmbedding) fun _ _ => by positivity]
  rw [sum_map, mul_sum]
  refine sum_le_sum fun z _ => ?_
  have l : 1 + |(⌊x⌋ - z : ℝ)| ≤ 2 * (1 + |x - z|) := by have := Int.floor_le x; have := Int.lt_floor_add_one x; grind
  rw [le_mul_inv_iff₀ (by positivity)]
  simp only [Equiv.coe_toEmbedding, Equiv.subLeft_apply, Int.cast_sub]
  grw [l, ← Schwartz.apply_le_size G _ (x - z), pow_le_pow_left₀ (abs_nonneg (x - z)) (le_add_of_nonneg_left zero_le_one) k]
  rw [Real.norm_eq_abs]; apply le_of_eq; ring

theorem hasSum_fourier (F : 𝓢(ℝ, ℂ)) (h : ∀ z : ℤ, z ≠ 0 → F z = 0) (x : ℝ) : HasSum (fun z : ℤ => 𝓕 F (x - z)) (F 0) := by
  obtain ⟨C, -, l⟩ := exists_sum_le (𝓕 F) 0
  refine (Summable.of_norm (summable_of_sum_le (c := C) (fun _ => norm_nonneg _) (by simpa using l x))).hasSum_iff.2 ?_
  have e (y) : 𝓕 (𝓕 F) y = F (-y) := by
    conv_rhs => rw [← FourierPair.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) F, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg]
    rfl
  rw [← (Equiv.neg ℤ).tsum_eq]
  simp only [Equiv.neg_apply, Int.cast_neg, sub_neg_eq_add]
  rw [SchwartzMap.tsum_eq_tsum_fourier, tsum_eq_single 0 fun z ne => mul_eq_zero_of_left ((e _).trans (mod_cast h (-z) (by simpa))) _]
  simp [e]

theorem one_le_abs {z : ℤ} (h : z ≠ 0) : 1 ≤ |(z : ℝ)| := mod_cast Int.one_le_abs h

theorem hasSum_moment (x : ℝ) (k : ℕ) : HasSum (fun z : ℤ => ker (x - z) * (x - z : ℝ) ^ k) (0 ^ k) := by
  suffices ∃ F : 𝓢(ℝ, ℂ), (∀ y, 𝓕 F y = ker y * y ^ k) ∧ ∀ z : ℤ, F =ᶠ[𝓝 (z : ℝ)] fun _ => if z = 0 then 0 ^ k else 0 by
    obtain ⟨F, e, h⟩ := this
    have o : F 0 = 0 ^ k := by simpa using (h 0).self_of_nhds
    simpa only [e, o] using hasSum_fourier F (fun z ne => (h z).self_of_nhds.trans (if_neg ne)) x
  induction k with
  | zero =>
    refine ⟨plateau, by simp [ker], fun z => (eventually_abs_sub_lt (z : ℝ) (show (0 : ℝ) < 1 / 4 by simp)).mono fun y l => ?_⟩
    by_cases e : z = 0
    · simp [e, plateau_apply, bump_one (x := y) (by simpa [e] using l.le)]
    have := one_le_abs e
    simp [e, plateau_apply, bump_zero (x := y) (by grind)]
  | succ k ih =>
    obtain ⟨F, e, h⟩ := ih
    refine ⟨(2 * Real.pi * Complex.I)⁻¹ • SchwartzMap.derivCLM ℂ ℂ F, fun y => ?_, fun z => (h z).deriv.mono fun y d => by simp [d]⟩
    have : 𝓕 (SchwartzMap.derivCLM ℂ ℂ F) y = 2 * Real.pi * Complex.I * y * 𝓕 F y :=
      congrFun (Real.fourier_deriv F.integrable F.differentiable (SchwartzMap.derivCLM ℂ ℂ F).integrable) y
    rw [FourierTransform.fourier_smul]
    change _ * 𝓕 (SchwartzMap.derivCLM ℂ ℂ F) y = _
    rw [this, e]; field_simp; ring

structure Narrow (r : ℝ) (B : ℝ → ℂ) : Prop where
  bound : ∃ C, ∀ s, ‖B s‖ ≤ C
  hasSum {a ν : ℝ} (x : ℝ) : 0 < a → a ≤ 1 → |ν| + r ≤ 1 / 4 → HasSum (fun z : ℤ => ker (x + a * z) * ee (ν * (x + a * z)) * B (x + a * z)) (B 0 / a)

theorem Narrow.one : Narrow 0 fun _ => 1 where
  bound := ⟨1, by simp⟩
  hasSum {a ν} x pos le small := by
    let F : 𝓢(ℝ, ℂ) := ((bump.hasCompactSupport.comp_left Complex.ofReal_zero).comp_homeomorph
      ((Homeomorph.mulLeft₀ a⁻¹ (by positivity)).trans (.addRight ν))).toSchwartzMap ((plateau.smooth ⊤).comp (f := fun ξ => a⁻¹ * ξ + ν) (by fun_prop))
    have f (ξ) : F ξ = plateau (a⁻¹ * ξ + ν) := rfl
    have e (y) : 𝓕 F y / a = ker (a * y) * ee (ν * (a * y)) := by
      have := Measure.integral_comp_mul_left (fun ξ => ee (-(ξ * y)) * F ξ) a
      rw [abs_of_pos (inv_pos.2 pos), Complex.real_smul, Complex.ofReal_inv] at this
      rw [ker, fourier_eq, fourier_eq, div_eq_inv_mul, ← this, ← integral_mul_const]
      refine .trans (integral_congr_ae (.of_forall fun ξ => ?_)) (integral_add_right_eq_self _ ν)
      simp only [f, inv_mul_cancel_left₀ pos.ne']
      rw [mul_right_comm (ee _), ← additiveChar_add]; ring_nf
    have := ((Equiv.neg ℤ).hasSum_iff.2 (hasSum_fourier F (fun z ne => by
      have : 1 ≤ |a⁻¹ * z| := by rw [abs_mul, abs_of_pos (inv_pos.2 pos)]; exact one_le_mul_of_one_le_of_one_le ((one_le_inv₀ pos).2 le) (one_le_abs ne)
      rw [f, plateau_apply, bump_zero (by generalize a⁻¹ * z = u at *; grind)]; rfl) (x / a))).div_const a
    convert this using 1
    · simp [e, mul_add a, mul_div_cancel₀ _ pos.ne']
    simp [f, plateau_apply, bump_one (x := ν) (by linarith)]

theorem Narrow.mul {r B} (h : Narrow r B) (c b : ℝ) : Narrow (|b| + r) fun s => ker (c + b * s) * B s := by
  obtain ⟨C, le⟩ := h.bound
  refine ⟨⟨_, fun s => norm_mul_le_of_le (ker.norm_le_seminorm ℝ _) (le s)⟩, fun {a ν} x pos one small => ?_⟩
  have s := (h.hasSum (ν := ν) x pos one (by linarith [abs_nonneg b])).summable.norm
  have := hasSum_integral_of_dominated_convergence (μ := volume) (f := fun ξ => ee (-(ξ * c)) * plateau ξ * (B 0 / a))
    (F := fun (z : ℤ) ξ => ee (-(ξ * (c + b * (x + a * z)))) * plateau ξ * (ker (x + a * z) * ee (ν * (x + a * z)) * B (x + a * z)))
    (fun z ξ => ‖plateau ξ‖ * ‖ker (x + a * z) * ee (ν * (x + a * z)) * B (x + a * z)‖) (fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    (by simp) (.of_forall fun _ => s.mul_left _) (by simp only [tsum_mul_left]; exact plateau.integrable.norm.mul_const _) (.of_forall fun ξ => ?_)
  · simp only [integral_mul_const, ← fourier_eq] at this
    convert this using 1
    · ext z; rw [ker]; ring
    simp [ker, mul_div_assoc]
  obtain l | l := le_total (1 / 2) |ξ|
  · simp [plateau_apply, bump_zero l]
  convert (h.hasSum (ν := ν - ξ * b) x pos one (by grw [abs_sub, abs_mul]; nlinarith [abs_nonneg b])).mul_left (ee (-(ξ * c)) * plateau ξ) using 2 with z
  have : ee (-(ξ * (c + b * (x + a * z)))) * ee (ν * (x + a * z)) = ee (-(ξ * c)) * ee ((ν - ξ * b) * (x + a * z)) := by rw [← additiveChar_add, ← additiveChar_add]; ring_nf
  linear_combination plateau ξ * ker (x + a * z) * B (x + a * z) * this

theorem Narrow.prod {A : Type} (t : Finset A) (c b : A → ℝ) : Narrow (∑ k ∈ t, |b k|) fun s => ∏ k ∈ t, ker (c k + b k * s) := by
  induction t using cons_induction with
  | empty => exact .one
  | cons k t _ ih => simpa only [sum_cons, prod_cons] using ih.mul (c k) (b k)

theorem taylor {B : ℝ} (x : ℝ) (K : ℕ) {f : ℝ → ℂ} (d : ContDiff ℝ ∞ f) (le : ∀ y, ‖iteratedDeriv K f y‖ ≤ B) (y : ℝ) :
    ‖f y - ∑ k ∈ range K, iteratedDeriv k f x / k.factorial * (y - x : ℝ) ^ k‖ ≤ B * |y - x| ^ K := by
  induction K generalizing f y with
  | zero => simpa using le y
  | succ K ih =>
    have b := (norm_nonneg _).trans (le 0)
    simp only [sum_range_succ', iteratedDeriv_succ'] at le ⊢
    have := (convex_closedBall x |y - x|).norm_image_sub_le_of_norm_hasDerivWithin_le (x := x) (y := y) (C := B * |y - x| ^ K)
      (f := fun y => f y - ∑ k ∈ range K, iteratedDeriv k (deriv f) x / (k + 1).factorial * (y - x : ℝ) ^ (k + 1))
      (fun t _ => HasDerivAt.hasDerivWithinAt ?_) (fun t m => (ih (f := deriv f) (contDiff_infty_iff_deriv.1 d).2 le t).trans (by gcongr B * ?_ ^ K; exact m))
      (by simp) (Metric.mem_closedBall.2 le_rfl)
    · simpa [pow_succ |y - x|, mul_assoc, sub_sub] using this
    refine (d.differentiable (by simp) t).hasDerivAt.fun_sub (.fun_sum fun k _ => ((((hasDerivAt_id' t).sub_const x).ofReal_comp.fun_pow _).const_mul _).congr_deriv ?_)
    have := Nat.cast_add_one_ne_zero (R := ℂ) k
    simp only [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; field_simp

theorem sample_line (K : ℕ) : ∃ C ≥ 0, ∀ {f : ℝ → ℂ} {B Λ : ℝ} {s : Finset ℤ} (x : ℝ), ContDiff ℝ ∞ f → (∀ y, ‖iteratedDeriv (K + 1) f y‖ ≤ B) → 0 < Λ →
    (∀ z ∉ s, f (z / Λ) = 0) → ‖f x - ∑ z ∈ s, ker (Λ * x - z) * f (z / Λ)‖ ≤ C * (B / Λ ^ (K + 1)) := by
  obtain ⟨C, c, l⟩ := exists_sum_le ker (K + 1)
  refine ⟨C, by linarith, fun {f B Λ s} x d le pos out => ?_⟩
  have b := (norm_nonneg _).trans (le 0)
  have e (z : ℤ) : z / Λ - x = -Λ⁻¹ * (Λ * x - z) := by field_simp; ring
  have h : HasSum (fun z : ℤ => ker (Λ * x - z) * ∑ k ∈ range (K + 1), iteratedDeriv k f x / k.factorial * (z / Λ - x : ℝ) ^ k) (f x) := by
    convert hasSum_sum (s := range (K + 1)) fun k _ => (hasSum_moment (Λ * x) k).mul_left (iteratedDeriv k f x / k.factorial * (-Λ⁻¹ : ℝ) ^ k) using 1
    · simp only [mul_sum, e, Complex.ofReal_mul (-Λ⁻¹), mul_pow]; exact funext fun z => sum_congr rfl fun k _ => by ring
    simp [sum_range_succ']
  refine le_of_tendsto' (h.sub (hasSum_sum_of_ne_finset_zero fun z m => mul_eq_zero_of_right _ (out z m))).norm fun t => ?_
  grw [← l (Λ * x) t, sum_mul]
  refine norm_sum_le_of_le _ fun z _ => ?_
  grw [← mul_sub, norm_mul, norm_sub_rev, taylor x _ d le, e, abs_mul, abs_neg, abs_of_pos (inv_pos.2 pos), mul_pow, inv_pow]
  apply le_of_eq; ring

theorem sample_pi {X : Type} {L δ : ℝ} (one : 1 ≤ L) (pos : 0 ≤ δ) {m : ℕ} (w : (Fin m → X) → ℂ) (x : Fin m → X) (G : Fin m → Finset X) (f : Fin m → X → ℂ)
    (le : ∀ e, ∑ c ∈ G e, ‖f e c‖ ≤ L) (h : ∀ e y, ‖w (Function.update y e (x e)) - ∑ c ∈ G e, f e c * w (Function.update y e c)‖ ≤ δ) :
    ‖w x - ∑ c ∈ Fintype.piFinset G, (∏ e, f e (c e)) * w c‖ ≤ m * L ^ m * δ := by
  induction m with
  | zero => simp [Subsingleton.elim _ x]
  | succ m ih =>
    rw [← sum_equiv (Fin.consEquiv fun _ => X) (s := G 0 ×ˢ Fintype.piFinset (Fin.tail G)) (by simp [Fin.forall_fin_succ, Fin.tail]) fun _ _ => rfl, sum_product]
    have a := h 0 (Fin.cons (x 0) (Fin.tail x))
    simp only [Fin.update_cons_zero] at a
    rw [Fin.cons_self_tail] at a
    grw [norm_sub_le_norm_sub_add_norm_sub _ (∑ c ∈ G 0, f 0 c * w (Fin.cons c (Fin.tail x))), a, ← sum_sub_distrib,
      norm_sum_le_of_le (n := fun c => ‖f 0 c‖ * (m * L ^ m * δ)) _ fun c _ => ?_, ← sum_mul, le]
    · push_cast; linear_combination δ * one_le_pow₀ (n := m + 1) one
    have := ih (fun y => w (Fin.cons c y)) (Fin.tail x) (Fin.tail G) (Fin.tail f) (fun _ => le _) fun e y => by simp only [Fin.cons_update]; exact h e.succ _
    refine le_trans (le_of_eq (congrArg _ ?_)) (norm_mul_le_of_le le_rfl this)
    simp [Fin.prod_univ_succ, mul_sub, mul_sum, Fin.consEquiv, mul_assoc, Fin.tail]

theorem sample_lower (n : ℕ) : ∃ C : ℕ → ℝ, ∀ {Λ : Fin n → ℝ} {Y : ℝ} {D : ℕ}, 0 < Y → (∀ j, Y ≤ Λ j ∧ 2 * Λ j ≤ D) → ∃ s : Finset (Fin n → Fin n → ℝ),
    #s ≤ ((2 * D + 1) ^ n) ^ n ∧ (∀ c ∈ s, ∀ k j, k < j → c k j = 0) ∧ ∀ {w : (Fin n → Fin n → ℝ) → ℂ} {B : ℝ} {K : ℕ} {g : Fin n → Fin n → ℝ}, ContDiff ℝ ∞ w →
      (∀ y, ‖iteratedFDeriv ℝ (K + 1) w y‖ ≤ B) → (∀ y, w y ≠ 0 → ∀ k j, |y k j| ≤ 2) → (∀ k j, k < j → g k j = 0) →
      ‖w g - ∑ c ∈ s, (∏ k, ∏ j, if k < j then 1 else ker (Λ j * (g k j - c k j))) * w c‖ ≤ C K * (B / Y ^ (K + 1)) := by
  classical
  choose C c line using sample_line
  obtain ⟨L, one, l⟩ := exists_sum_le ker 0
  refine ⟨fun K => n * (L ^ n) ^ n * (n * L ^ n * C K), fun {Λ Y D} pos le => ?_⟩
  have p (j) := pos.trans_le (le j).1
  let G (k j : Fin n) : Finset ℝ := if k < j then {0} else (Icc (-D : ℤ) D).image fun z : ℤ => z / Λ j
  have inj (j) : Set.InjOn (fun z : ℤ => z / Λ j) (Icc (-D : ℤ) D) := fun a _ b _ e => by simpa [(p j).ne'] using e
  refine ⟨Fintype.piFinset fun k => Fintype.piFinset (G k), ?_, fun c m k j h => ?_, fun {w B K g} d bound supp low => ?_⟩
  · simp only [Fintype.card_piFinset]
    refine (prod_le_prod' fun k _ => prod_le_prod' (g := fun _ => 2 * D + 1) fun j _ => ?_).trans (by simp)
    unfold G; split_ifs; exacts [by simp, card_image_le.trans (by simp; omega)]
  · simpa [G, h] using Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 m k) j
  have b := (norm_nonneg _).trans (bound 0)
  have := c K
  let f (k j : Fin n) (c : ℝ) : ℂ := if k < j then 1 else ker (Λ j * (g k j - c))
  have s (k j) : ∑ c ∈ G k j, ‖f k j c‖ ≤ L := by
    unfold G f; split_ifs; · simpa
    rw [sum_image (inj j)]; simpa [mul_sub, mul_div_cancel₀ _ (p j).ne'] using l (Λ j * g k j) _
  refine (sample_pi (one_le_pow₀ (n := n) one) (δ := n * L ^ n * (C K * (B / Y ^ (K + 1)))) (by positivity) w g _ (fun k c => ∏ j, f k j (c j)) (fun k => ?_)
    fun k y => sample_pi one (by positivity) (fun c => w (Function.update y k c)) (g k) (G k) (f k) (s k) fun j z => ?_).trans_eq (by ring)
  · simp only [norm_prod]
    rw [← prod_univ_sum (G k) fun j c => ‖f k j c‖, ← Fin.prod_const]
    gcongr; exact s ..
  unfold G f; split_ifs with h
  · simp only [low k j h, sum_singleton, one_mul, sub_self, norm_zero]; positivity
  let T : ℝ →L[ℝ] Fin n → Fin n → ℝ := .toSpanSingleton ℝ (Pi.single k (Pi.single j 1))
  let o := Function.update y k (Function.update z j 0)
  have e : (fun c => w (Function.update y k (Function.update z j c))) = (fun x => w (o + x)) ∘ T := funext fun c => congrArg w <| by
    ext a b; by_cases x : a = k <;> by_cases y : b = j <;> simp [T, o, x, y]
  have d' : ContDiff ℝ ∞ fun x => w (o + x) := by fun_prop
  simp only [sum_image (inj j), mul_sub, mul_div_cancel₀ _ (p j).ne']
  refine (line K (f := fun c => w (Function.update y k (Function.update z j c))) (B := B) _ (e ▸ d'.comp T.contDiff) (fun t => ?_) (p j) fun a m => ?_).trans
    (by gcongr; exact (le j).1)
  · rw [e, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, T.iteratedFDeriv_comp_right d' _ (mod_cast le_top), iteratedFDeriv_comp_add_left]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans (by simpa [T, Pi.norm_single] using bound _)
  by_contra ne
  have := supp _ ne k j
  simp only [Function.update_self, abs_div, abs_of_pos (p j), div_le_iff₀ (p j)] at this
  exact m (mem_Icc.2 (abs_le.1 (mod_cast this.trans (le j).2)))

end GaussianTensorProducts.Cycle.Sample
