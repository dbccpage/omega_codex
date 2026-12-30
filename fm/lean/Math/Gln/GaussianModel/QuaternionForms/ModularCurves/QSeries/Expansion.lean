import Gln.GaussianModel.QuaternionForms.ModularCurves.QSeries.Basic

noncomputable section
namespace QuaternionForms.Modular
open HahnSeries Finset Filter Topology UpperHalfPlane Real
open scoped Manifold

def Expands (f : ℍ → ℂ) (F : Ser) : Prop := ∀ τ : ℍ, HasSum (fun α : ℚ => F.coeff α * cis (α * τ)) (f τ)

def Moderate (f : ℍ → ℂ) : Prop := ∃ n : ℕ, IsBoundedAtImInfty fun τ => f τ * cis τ ^ n

variable {f g : ℍ → ℂ} {F G : Ser} {α : ℚ} {c : ℂ} {h : ℕ}

theorem expands_single (α : ℚ) (c : ℂ) : Expands (fun τ => c * cis (α * τ)) (single α c) := fun τ => by
  simpa using hasSum_single (f := fun β : ℚ => (single α c).coeff β * cis (β * τ)) α fun β n => by simp [n]

theorem expands_C (c : ℂ) : Expands (fun _ => c) (C c) := by simpa using expands_single 0 c

theorem tendsto_cis_mul_atImInfty (l : 0 < α) : Tendsto (fun τ : ℍ => cis (α * τ)) atImInfty (𝓝 0) :=
  (qParam_tendsto_atImInfty (h := (α : ℝ)⁻¹) (by positivity)).congr fun τ => by simp [Function.Periodic.qParam, cis]; ring_nf

theorem isBoundedAtImInfty_cis_pow (n : ℕ) : IsBoundedAtImInfty fun τ => cis τ ^ n := by
  simpa [IsBoundedAtImInfty, BoundedAtFilter, Pi.one_def] using ((tendsto_cis_mul_atImInfty one_pos).pow n).isBigO_one ℝ

theorem _root_.UpperHalfPlane.IsBoundedAtImInfty.moderate (h : IsBoundedAtImInfty f) : Moderate f := ⟨0, by simpa using h⟩

theorem Moderate.mul (h : Moderate f) (k : Moderate g) : Moderate (f * g) := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, k⟩ := k
  exact ⟨n + m, (BoundedAtFilter.mul h k).congr_left fun τ => by simp only [Pi.mul_apply]; ring⟩

theorem Moderate.add (h : Moderate f) (k : Moderate g) : Moderate (f + g) := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, k⟩ := k
  exact ⟨n + m, ((BoundedAtFilter.mul h (isBoundedAtImInfty_cis_pow m)).add (BoundedAtFilter.mul k (isBoundedAtImInfty_cis_pow n))).congr_left fun τ => by
    simp only [Pi.mul_apply, Pi.add_apply]; ring⟩

namespace Expands

theorem add (h : Expands f F) (k : Expands g G) : Expands (f + g) (F + G) := fun τ => by simpa [add_mul] using (h τ).add (k τ)

theorem sub (h : Expands f F) (k : Expands g G) : Expands (f - g) (F - G) := fun τ => by simpa [sub_mul] using (h τ).sub (k τ)

theorem mul (h : Expands f F) (k : Expands g G) : Expands (f * g) (F * G) := fun τ => by
  refine (((h τ).mul (k τ) (summable_mul_of_summable_norm (h τ).summable.norm (k τ).summable.norm :)).tsum_fiberwise
    fun x => x.1 + x.2).congr_fun fun α => ?_
  rw [_root_.tsum_subtype _ fun x : ℚ × ℚ => F.coeff x.1 * cis (x.1 * τ) * (G.coeff x.2 * cis (x.2 * τ)),
    tsum_eq_sum (s := Finset.antidiagonal F.isPWO_support G.isPWO_support α), coeff_mul, sum_mul]
  · refine sum_congr rfl fun x hx => ?_
    obtain ⟨-, -, rfl⟩ := Finset.mem_antidiagonal.1 hx
    simp [add_mul, cis_add]; ring
  · simp; grind

theorem pow (h : Expands f F) : ∀ n : ℕ, Expands (f ^ n) (F ^ n)
  | 0 => by simpa [Pi.one_def] using expands_C 1
  | n + 1 => by simpa only [pow_succ] using (h.pow n).mul h

theorem tendsto (h : Expands f F) (l : Lead F α c) : Tendsto (fun τ => f τ * cis (-α * τ)) atImInfty (𝓝 c) := by
  have s (τ : ℍ) : HasSum (fun β : ℚ => F.coeff β * cis ((β - α : ℚ) * τ)) (f τ * cis (-α * τ)) :=
    ((h τ).mul_right _).congr_fun fun β => by rw [mul_assoc, ← cis_add]; push_cast; ring_nf
  simp only [← (s _).tsum_eq]
  rw [← (hasSum_ite_eq α c).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (s I).summable.norm (fun β => ?_) ((atImInfty_mem _).2 ⟨1, fun τ t β => ?_⟩)
  · obtain k | rfl | k := lt_trichotomy β α
    · simp [l.lt β k, k.ne]
    · simp [l.eq]
    · simpa [k.ne'] using (tendsto_cis_mul_atImInfty (sub_pos.2 k)).const_mul (F.coeff β)
  · by_cases e : F.coeff β = 0; · simp [e]
    have : (0 : ℝ) ≤ (β - α : ℚ) := mod_cast sub_nonneg.2 (l.le e)
    simp only [norm_mul, norm_cis, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, zero_mul, coe_im, I_im]
    gcongr

theorem unique (h : Expands f F) (k : Expands f G) : F = G := by
  have := (h.sub k).tendsto (lead_order _)
  simpa [eq_comm (a := (0 : ℂ)), sub_eq_zero] using this

theorem eq (h : Expands f F) (k : Expands g F) : f = g := funext fun τ => (h τ).unique (k τ)

theorem moderate (h : Expands f F) : Moderate f := by
  obtain ⟨n, l⟩ := exists_nat_gt (-F.order)
  exact ⟨n, ((h.tendsto ((lead_order F).mono (neg_lt.1 l))).isBigO_one ℝ).congr_left fun τ => by simp [cis_pow]⟩

theorem moderate_of_mul (h : Expands f F) (n : F ≠ 0) {m : ℕ} (hm : m ≠ 0) (k : Moderate (f * g ^ m)) : Moderate g := by
  obtain ⟨a, k⟩ := k
  obtain ⟨b, l⟩ := exists_nat_gt (a + F.order)
  have t := h.tendsto (lead_order F)
  have n := leadingCoeff_ne_zero.2 n
  have : (b : ℚ) ≤ m * b := mod_cast Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero hm)
  refine ⟨b, .of_pow hm ((BoundedAtFilter.mul k (((tendsto_cis_mul_atImInfty (sub_pos.2 (l.trans_le this))).div t n).isBigO_one ℝ)).congr'
    ((t.eventually_ne n).mono fun τ n => ?_) (by simp))⟩
  simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, ← mul_div_assoc, div_eq_iff n, mul_pow, cis_pow]
  trans f τ * g τ ^ m * (cis (m * (b * τ)) * cis (-F.order * τ))
  · rw [mul_assoc, ← cis_add, ← cis_add]; push_cast; ring_nf
  · ring

theorem holomorphic (h : Expands f F) : MDiff f ∧ Expands (Derivative.normalizedDerivOfComplex f) (der F) := by
  refine forall_and.1 fun τ => ?_
  let u (α : ℚ) (z : ℂ) := F.coeff α * cis (α * z)
  have d (α z) : HasDerivAt (u α) (F.coeff α * (cis (α * z) * (2 * π * Complex.I * (α * 1)))) z :=
    (((hasDerivAt_id z).const_mul _).const_mul _).cexp.const_mul _
  have p := τ.im_pos
  have o := (isOpen_Ioo (a := τ.im / 2) (b := τ.im + 1)).preimage Complex.continuous_im
  have m : (τ : ℂ) ∈ Complex.im ⁻¹' Set.Ioo (τ.im / 2) (τ.im + 1) := by simp [p]
  have s := (h ⟨⟨0, τ.im / 2⟩, half_pos p⟩).summable.norm.add (h ⟨⟨0, τ.im + 1⟩, add_pos p one_pos⟩).summable.norm
  have b (α z) (m : z ∈ Complex.im ⁻¹' Set.Ioo (τ.im / 2) (τ.im + 1)) : ‖u α z‖ ≤ ‖u α ⟨0, τ.im / 2⟩‖ + ‖u α ⟨0, τ.im + 1⟩‖ := by
    simp only [u, norm_mul, norm_cis, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, zero_mul, add_zero]
    obtain l | l := le_total (0 : ℝ) α
    · exact le_add_of_le_of_nonneg (by gcongr; exact m.1.le) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity) (by gcongr _ * exp (-(_ * ?_)); exact mul_le_mul_of_nonpos_left m.2.le l)
  have e : f ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] fun z => ∑' α, u α z :=
    (isOpen_upperHalfPlaneSet.eventually_mem p).mono fun z l => by simpa [ofComplex_apply_of_im_pos l] using (h ⟨z, l⟩).tsum_eq.symm
  refine ⟨mdifferentiableAt_iff.2 (((Complex.differentiableOn_tsum_of_summable_norm s
    (fun α z _ => (d α z).differentiableAt.differentiableWithinAt) o b).differentiableAt (o.mem_nhds m)).congr_of_eventuallyEq e), ?_⟩
  rw [Derivative.normalizedDerivOfComplex, e.deriv_eq]
  refine ((Complex.hasSum_deriv_of_summable_norm s (fun α z _ => (d α z).differentiableAt.differentiableWithinAt) o b m).mul_left _).congr_fun fun α => ?_
  rw [(d _ _).deriv, coeff_der]; field_simp

theorem affine (h : Expands f F) {a : ℚ} (ha : 0 < a) (b : ℂ) {A : ℍ → ℍ} (e : ∀ τ, (A τ : ℂ) = a * τ + b) :
    Expands (f ∘ A) (scale a ha (rot b F)) := fun τ => by
  refine (Equiv.mulRight₀ a ha.ne').hasSum_iff.1 ((h (A τ)).congr_fun fun α => ?_)
  simp [ha.ne', e, mul_add, cis_add, mul_assoc]; ring

theorem rot (h : Expands f F) (b : ℂ) {A : ℍ → ℍ} (e : ∀ τ, (A τ : ℂ) = b + τ) : Expands (f ∘ A) (rot b F) := fun τ =>
  (h (A τ)).congr_fun fun α => by simp [e, mul_add, cis_add]; ring

theorem periodic (k : Expands f F) (m : F ∈ grid h) (τ : ℍ) : f ((h : ℝ) +ᵥ τ) = f τ :=
  congrFun ((mem_grid'.1 m ▸ k.rot h (A := ((h : ℝ) +ᵥ ·)) (by simp)).eq k) τ

theorem mem_grid (k : Expands f F) (p : ∀ τ : ℍ, f ((h : ℝ) +ᵥ τ) = f τ) : F ∈ grid h :=
  (k.rot h (A := ((h : ℝ) +ᵥ ·)) (by simp)).unique (by simpa [Function.comp_def, p] using k)

end Expands

theorem expands_qExpansion (hh : 0 < h) (d : MDiff f) (p : ∀ τ : ℍ, f ((h : ℝ) +ᵥ τ) = f τ) (b : IsBoundedAtImInfty f) :
    Expands f (scale (h : ℚ)⁻¹ (by positivity) (ofPowerSeries ℚ ℂ (qExpansion h f))) := fun τ => by
  refine (Equiv.mulRight₀ (h : ℚ)⁻¹ (by positivity)).hasSum_iff.1 ((Nat.cast_injective.hasSum_iff fun α n => ?_).1
    ((hasSum_qExpansion (mod_cast hh) (periodic_comp_ofComplex p) d b τ).congr_fun fun n => ?_))
  · simp [hh.ne']; exact embDomain_of_notMem_range n
  · simp [hh.ne', ofPowerSeries_apply_coeff, Function.Periodic.qParam, cis, ← Complex.exp_nat_mul]; left; ring_nf

theorem exists_expands (hh : 0 < h) (d : MDiff f) (p : ∀ τ : ℍ, f ((h : ℝ) +ᵥ τ) = f τ) (b : Moderate f) : ∃ F, Expands f F := by
  obtain ⟨n, b⟩ := b
  have c : MDiff fun τ : ℍ => cis τ := by simpa using (expands_single 1 1).holomorphic.1
  have := (expands_qExpansion hh (d.mul (c.pow n)) (by simp [p, cis_add, cis_eq_one.2 ⟨h, (Int.cast_natCast h).symm⟩]) b).mul (expands_single (-n) 1)
  exact ⟨_, fun τ => by convert this τ using 1; simp [cis_pow, mul_assoc, ← cis_add]⟩

def convergent : Subring Ser where
  carrier := {F | ∃ f, Expands f F}
  zero_mem' := ⟨_, map_zero (C (Γ := ℚ) (R := ℂ)) ▸ expands_C 0⟩
  one_mem' := ⟨_, expands_C 1⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.add k⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.mul k⟩
  neg_mem' := fun ⟨f, h⟩ => ⟨-f, fun τ => by simpa using (h τ).neg⟩

end QuaternionForms.Modular
