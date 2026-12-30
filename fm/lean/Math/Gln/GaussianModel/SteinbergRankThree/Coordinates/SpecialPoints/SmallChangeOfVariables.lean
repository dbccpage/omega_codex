import Gln.GaussianModel.SteinbergRankThree.Coordinates.SpecialPoints.StandardVertex
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.PolynomialSequences

noncomputable section

namespace SteinbergRankThree.Coordinates.Cube
open Filter Topology Maass Maass.Adic MvPolynomial Real
open scoped Matrix

variable {F : Type} [NontriviallyNormedField F] (g : Matrix (Fin 3) (Fin 3) F) {f : Pol F} {r d θ : ℝ}

def linear (j : Fin 3) : Pol F := ∑ k, g j k • X k

def subst : Pol F →ₐ[F] Pol F := aeval (linear g)

@[simp] theorem eval_linear (y j) : eval y (linear g j) = (g *ᵥ y) j := by simp [linear, Matrix.mulVec, dotProduct]

@[simp] theorem eval_subst (y f) : eval y (subst g f) = eval (g *ᵥ y) f := by induction f using MvPolynomial.induction_on <;> simp_all [subst]

local instance instInfinite_gaussianModel : Infinite F := .of_not_fintype fun _ => not_compactSpace_iff.2 (NormedSpace.noncompactSpace F F) inferInstance

theorem shifted_subst (y f) : shifted y (subst g f) = subst g (shifted (g *ᵥ y) f) := MvPolynomial.funext (by simp [eval_shifted, Matrix.mulVec_add])

theorem isHomogeneous_linear (e : Fin 3 →₀ ℕ) : (∏ j, linear g j ^ e j).IsHomogeneous e.degree := by
  rw [Finsupp.degree_eq_sum]
  exact .prod _ _ _ fun j _ => by simpa using IsHomogeneous.pow (φ := linear g j) (.sum _ _ 1 fun k _ => smul_eq_C_mul (X k) (g j k) ▸ isHomogeneous_C_mul_X ..) (e j)

theorem subst_eq_sum (b : f ∈ below F d) : ∃ s : Finset (Fin 3 →₀ ℕ), subst g f = ∑ e ∈ s, hasse e f * ∏ j, linear (g - 1) j ^ e j := by
  refine ⟨.Iic (Finsupp.equivFunOnFinite.symm fun _ => ⌊d⌋₊), MvPolynomial.funext fun y => ?_⟩
  trans eval ((g - 1) *ᵥ y) (shifted y f)
  · simp [eval_shifted, Matrix.sub_mulVec]
  simp only [map_sum, map_mul, map_prod, map_pow, eval_hasse, eval_linear]
  refine (eval_eq' ..).trans (Finset.sum_subset (fun e m => ?_) (by simp +contextual))
  exact Finset.mem_Iic.2 fun j => Nat.le_floor (mem_below.1 (shifted_mem_below b y) e (mem_support_iff.1 m) j).le

variable [IsUltrametricDist F] {g}

theorem norm_coeff_subst_le (h : ∀ y, ‖g *ᵥ y‖ = ‖y‖) {n : Fin 3 →₀ ℕ} (l : ∀ k : Fin 3 →₀ ℕ, n.degree = k.degree → ‖f.coeff k‖ ≤ r) :
    ‖(subst g f).coeff n‖ ≤ r := by
  have p := (norm_nonneg _).trans (l n rfl)
  have u (j) : gauss 1 (linear g j) ≤ 1 := (gauss_le_iff zero_le_one).2 fun n => by
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one, linear, coeff_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
    have : ‖g j k‖ ≤ 1 := by simpa [Pi.norm_single] using (norm_le_pi_norm _ j).trans (h (Pi.single k 1)).le
    rw [coeff_smul, coeff_X]; split <;> simp [this]
  rw [f.as_sum, map_sum, coeff_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p fun k _ => ?_
  obtain e | e := eq_or_ne n.degree k.degree
  · simpa using (gauss_le_iff zero_le_one (f := subst g _)).1 ((gauss_aeval_le (ρ' := 1) u (monomial k (f.coeff k))).trans
      ((gauss_le_iff zero_le_one (r := r)).2 fun n => by rw [coeff_monomial]; split <;> simp [p, l k e])) n
  · rw [subst, aeval_monomial]; simpa [(isHomogeneous_linear g k).coeff_eq_zero e]

theorem coeff_subst_iff (h : ∀ y, ‖g *ᵥ y‖ = ‖y‖) (u : IsUnit g) (p : ℕ → Prop) :
    (∀ n : Fin 3 →₀ ℕ, p n.degree → ‖(subst g f).coeff n‖ ≤ r) ↔ ∀ n : Fin 3 →₀ ℕ, p n.degree → ‖f.coeff n‖ ≤ r := by
  refine ⟨fun l n m => ?_, fun l n m => norm_coeff_subst_le h fun k e => l k (e ▸ m)⟩
  obtain ⟨g, rfl⟩ := u
  rw [show f = subst g⁻¹.1 (subst g.1 f) from MvPolynomial.funext (by simp)]
  exact norm_coeff_subst_le (fun y => by rw [← h]; simp) fun k e => l k (e ▸ m)

variable [Datum] [NormedAlgebra ℚ_[ℓ] F] {𝔉 : Type} [Field 𝔉] [NumberField 𝔉] {v : GaussianFoundations.Ideles.Place 𝔉} {Q : Line.Embedding v F} {z : Fin 3 → F}
  {σ : Scale} {m : σ → ℕ} {w w' : ℝ}

theorem Aligned.size_subst {e Ψ} (a : Aligned Q z e g Ψ) (h : Standard Q z) (m) : size z m 1 (subst g f) = size z m 1 f := eq_of_forall_ge_iff fun r => by
  have k (f) : size z m 1 f ≤ r ↔ ∀ y ∈ Set.range (Coordinates.site z), ‖y‖ ≤ ℓ ^ m → ∀ n, True → ‖(shifted y f).coeff n‖ ≤ r := by
    simp [size_one_le_iff, h.mem_matricesWithRowsInSubgroup]
  rw [k, k]; nth_rw 2 [← a.image_range h]
  simp only [Set.forall_mem_image, a.norm_eq, shifted_subst, coeff_subst_iff a.norm_eq a.isUnit fun _ => True]

namespace Standard
variable (h : Standard Q z)
include h

theorem size_X_le (m k) : size z m 1 (X k) ≤ ℓ ^ m := size_one_le_iff.2 fun a c n => by
  rw [shifted_X, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X, coeff_C]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_) <;> split
  exacts [norm_one.trans_le (one_le_pow₀ (h.base ▸ Q.one_lt.le)), by simp, (norm_le_pi_norm ..).trans (h.mem_matricesWithRowsInSubgroup.1 c), by simp]

theorem exists_below (near : ∀ i j, ‖(g - 1) i j‖ ≤ θ) (b : f ∈ below F d) {m : ℕ} (l : 1 ≤ exp 1 * θ * ℓ ^ m) (s : ℝ) :
    ∃ f' ∈ below F (d + s), size z m 1 (subst g f - f') * exp s ≤ size z m (fun _ => exp 1 * θ * ℓ ^ m) f := by
  obtain ⟨S, e⟩ := subst_eq_sum g b
  have p : 0 ≤ θ := (norm_nonneg _).trans (near 0 0)
  have u (j) : size z m 1 (linear (g - 1) j) ≤ θ * ℓ ^ m := size_sum_le (by positivity) fun k _ => by grw [size_smul, h.size_X_le, near]
  refine ⟨∑ e ∈ S with e.degree < s, hasse e f * ∏ j, linear (g - 1) j ^ e j,
    sum_mem fun e m => mul_mem_below (hasse_mem_below b e) (mem_below.2 fun n c j => ?_), ?_⟩
  · grw [n.le_degree j, not_not.1 (mt (isHomogeneous_linear _ e).coeff_eq_zero c)]; exact (Finset.mem_filter.1 m).2
  rw [e, ← S.sum_filter_add_sum_filter_not (·.degree < s), add_sub_cancel_left, ← le_div_iff₀ (exp_pos _)]
  refine size_sum_le (div_nonneg size_nonneg (exp_nonneg _)) fun e c => ?_
  have a : size z m 1 (∏ j, linear (g - 1) j ^ e j) ≤ ∏ j, (θ * ℓ ^ m) ^ e j := (size_prod_le ..).trans <|
    Finset.prod_le_prod₀ (fun _ _ => size_nonneg) fun j _ => (size_pow_le _).trans (pow_le_pow_left₀ size_nonneg (u j) _)
  have := size_nonneg (z := z) (m := m) (ρ := fun _ => exp 1 * θ * ℓ ^ m) (f := hasse e f)
  grw [le_div_iff₀ (exp_pos _), size_mul_le, mul_le_mul (size_mono (ρ := 1) zero_le_one fun _ => l) a size_nonneg this,
    not_lt.1 (Finset.mem_filter.1 c).2, ← size_hasse_le (f := f) (fun _ => zero_le_one.trans l) e]
  simp only [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, ← exp_one_pow]
  apply le_of_eq; ring

theorem size_poly_le (P : σ.Poly fun i => ℓ ^ m i) : ∀ᶠ i in σ.𝒰, ∀ ρ ≥ 0, ∀ x : Idx m w i → F,
    size z (m i) (fun _ => ρ) (poly z i x) ≤ ‖x‖ * (exp (σ.N i) ^ 3 * exp (3 * (w * σ.N i * ρ ^ 3))) := by
  filter_upwards [eventually_slack_le P w (slack 1) one_pos] with i s ρ p x
  refine size_sum_le (by positivity) fun k _ => ?_
  have l (j) : (k j : ℕ) ≤ w * unitDeg m i := (Nat.lt_ceil.1 (k j).2).le
  have q : (0 : ℝ) < ℓ := h.base ▸ Q.base_pos
  grw [size_smul, h.distorts.size_binom₃_le fun _ => p, norm_le_pi_norm x]
  gcongr
  · refine (Finset.prod_le_prod₀ (g := fun _ => exp (σ.N i)) (fun _ _ => by positivity) fun j _ => ?_).trans (by simp)
    grw [l, s, one_mul]
  · refine (Finset.sum_le_sum (g := fun _ => w * σ.N i * ρ ^ 3) fun j _ => ?_).trans (by simp)
    grw [h.distorts.potential_le p, l]; simp [unitDeg, ← mul_assoc, q.ne']

theorem eventually_faint (L : IsLevel m) (l : w < w') : ∀ᶠ θ in 𝓝[>] 0, ∀ g : Matrix (Fin 3) (Fin 3) F, (∀ i j, ‖(g - 1) i j‖ ≤ θ) →
    ∀ x : ∀ i, Idx m w i → F, Moderate x → Faint z m fun i => poly z i (polyInverse z m w' i (subst g (poly z i (x i)))) - subst g (poly z i (x i)) := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds <| ContinuousAt.eventually_lt (f := 0) (g := fun θ => w' - w - 3 * w * (exp 1 * θ) ^ 3)
    continuousAt_const (by fun_prop) (x₀ := 0) (by simpa)] with θ (p : 0 < θ) (q : 0 < w' - w - 3 * w * (exp 1 * θ) ^ 3) g near x b
  obtain ⟨B, b⟩ := moderate_iff.1 b
  have t : Tendsto (fun i => (ℓ : ℝ) ^ m i) σ.𝒰 atTop := (tendsto_pow_atTop_atTop_of_one_lt (h.base ▸ Q.one_lt)).comp L.tendsto
  obtain ⟨f, k⟩ := (((t.const_mul_atTop (mul_pos (exp_pos 1) p)).eventually_ge_atTop 1).mono fun i l =>
    h.exists_below near (poly_mem_below (z := z) (x i)) l (w' * unitDeg m i - w * unitDeg m i)).choice
  have n : Faint z m fun i => subst g (poly z i (x i)) - f i := faint_iff.2 fun C => by
    filter_upwards [k, b, h.size_poly_le (w := w) L.poly, (((tendsto_pow_atTop three_ne_zero).comp t).const_mul_atTop q).eventually_ge_atTop (B + 3 - C)]
      with i k b s l
    grw [(le_div_iff₀ (exp_pos _)).2 k.2, s _ (by positivity), b]
    simp only [← exp_nat_mul, ← exp_add, ← exp_sub, exp_le_exp, unitDeg, Function.comp] at l ⊢; push_cast
    linear_combination (σ.N i : ℝ) * l
  refine Null.congr (((h.distorts.faint_poly L.poly).2 (h.distorts.null_polyInverse L.poly n w')).sub n) (k.mono fun i k => ?_)
  simp only [map_sub (polyInverse ..), map_sub (poly ..), h.distorts.poly_polyInverse (add_sub_cancel (w * unitDeg m i) _ ▸ k.1), sub_sub_sub_cancel_right]

end Standard
end SteinbergRankThree.Coordinates.Cube
