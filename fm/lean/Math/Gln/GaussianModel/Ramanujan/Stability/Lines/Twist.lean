import Gln.GaussianModel.Ramanujan.Stability.Lines.Gluing
import Gln.GaussianModel.Ramanujan.Stability.Straightening.Main
import Gln.GaussianModel.Ramanujan.Stability.Rigidity
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits Real Filter Topology Set
open scoped UpperHalfPlane

namespace Lines
variable (z : ℍ)

def low : ℝ := Complex.arg (1 - z)

def top : ℝ := Complex.arg z

theorem low_neg : low z < 0 := Complex.arg_neg_iff.2 (by simpa using z.im_pos)

theorem neg_pi_lt_low : -π < low z := Complex.neg_pi_lt_arg _

theorem top_nonneg : 0 ≤ top z := Complex.arg_nonneg_iff.2 z.im_pos.le

theorem top_le_pi : top z ≤ π := Complex.arg_le_pi _

theorem im_le_norm : z.im ≤ ‖(z : ℂ)‖ := Complex.im_le_norm _

theorem im_le_norm' : z.im ≤ ‖1 - (z : ℂ)‖ := by simpa [norm_sub_rev] using Complex.im_le_norm (z - 1)

theorem area : ‖1 - (z : ℂ)‖ * ‖(z : ℂ)‖ * sin (top z - low z) = z.im := by
  trans ‖(z : ℂ)‖ * sin (top z) * (‖1 - (z : ℂ)‖ * cos (low z)) - ‖(z : ℂ)‖ * cos (top z) * (‖1 - (z : ℂ)‖ * sin (low z))
  · rw [sin_sub]; ring
  · simp [top, low]; ring

theorem top_lt : top z < low z + π := by
  by_contra! h
  have s := sin_nonneg_of_nonneg_of_le_pi (x := top z - low z - π) (by linarith) (by linarith [top_le_pi z, neg_pi_lt_low z])
  rw [sin_sub_pi, neg_nonneg] at s
  exact z.im_pos.not_ge (area z ▸ mul_nonpos_of_nonneg_of_nonpos (by positivity) s)

theorem low_vadd : low ((1 : ℝ) +ᵥ z) = top z - π := by
  simpa [low, top] using Complex.arg_neg_eq_arg_sub_pi_of_im_pos z.im_pos

@[fun_prop] theorem continuous_top : Continuous top := continuous_iff_continuousAt.2 fun z =>
  (Complex.continuousAt_arg (.inr z.im_pos.ne')).comp (by fun_prop)

@[fun_prop] theorem continuous_low : Continuous low := continuous_iff_continuousAt.2 fun z =>
  (Complex.continuousAt_arg (x := 1 - z) (.inr (by simpa using z.im_pos.ne'))).comp (f := fun z : ℍ => 1 - (z : ℂ)) (by fun_prop)

theorem cos_half_pos : 0 < cos ((top z - low z) / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [top_nonneg z, low_neg z, pi_pos], by linarith [top_lt z]⟩

def factor : ℝ := max (max ‖1 - (z : ℂ)‖ ‖(z : ℂ)‖) (z.im * cos ((top z - low z) / 2))⁻¹

theorem factor_pos : 0 < factor z := lt_max_of_lt_right (inv_pos.2 (mul_pos z.im_pos (cos_half_pos z)))

end Lines
open Lines

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {T : Type*} [Category T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

theorem Slicing.turns_of_local (σ : ℝ → Slicing D) {c : ℝ} (h : ∀ x, ∀ᶠ y in 𝓝 x, (σ x).Turns (σ y) id (c * |x - y|)) :
    (σ 0).Turns (σ 1) id c := by
  let S := {x | x ≤ 1 ∧ (σ 0).Turns (σ x) id (c * x)}
  have n : S.Nonempty := ⟨0, zero_le_one, by simpa using Turns.refl _⟩
  obtain ⟨x, u⟩ := exists_isLUB n ⟨1, fun _ h => h.1⟩
  obtain ⟨y, k, t⟩ := ((u.frequently_nhds_mem n).and_eventually (h x)).exists
  have t : (σ 0).Turns (σ x) id (c * x) := (k.2.comp t.symm).mono (by rw [abs_of_nonneg (sub_nonneg.2 (u.1 k))]; linarith)
  obtain rfl | l := (u.2 fun _ h => h.1 : x ≤ 1).eq_or_lt
  · simpa using t
  obtain ⟨y, k, t', l⟩ := ((h x).and (eventually_le_nhds l)).exists_gt
  exact absurd (u.1 ⟨l, (t.comp t').mono (by rw [abs_of_neg (sub_neg.2 k)]; linarith)⟩) k.not_ge

variable {σ σ' : Stability D} {τ τ' : Stability T} {i : T ⥤ D} {U : D ⥤ T} {s : D ⥤ D} {z z' : ℍ} {ε : ℝ}

def Stability.Adds (σ : Stability D) (τ : Stability T) (U : D ⥤ T) (s : D ⥤ D) (z : ℍ) : Prop :=
  σ.IsPair τ (fun E => U.obj (s.obj E)) U.obj ‖1 - (z : ℂ)‖ ‖(z : ℂ)‖ (low z) (top z)

namespace Stability.Adds

theorem charge (h : σ.Adds τ U s z) (E : D) : σ.Z E = (1 - z) * τ.Z (U.obj (s.obj E)) + z * τ.Z (U.obj E) := by
  rw [IsPair.Z h, low, top, Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]

theorem raises (h : σ.Adds τ U s z) (h' : σ'.Adds τ' U s z') (t : τ.Raises τ' id ε) : σ.Raises σ' id (ε + top z' - low z) := fun _ _ b =>
  IsPair.below h' ((t (h.of_below b).1).mono (by linarith [low_neg z', top_nonneg z'])) (t (h.of_below b).2).mono

theorem near (U : D ⥤ T) (s : D ⥤ D) (z : ℍ) : ∃ β ∈ Ico 0 π, ∃ ε > 0, ∀ᶠ z' in 𝓝 z, ∀ {σ σ' : Stability D} {τ τ' : Stability T},
    σ.Adds τ U s z → σ'.Adds τ' U s z' → τ.Turns τ' id ε → σ.Turns σ' id β := by
  have := top_lt z
  obtain ⟨ε, e⟩ : ∃ ε, 3 * ε = low z + π - top z := ⟨_, mul_div_cancel₀ _ three_ne_zero⟩
  refine ⟨π - ε, ⟨by linarith [low_neg z, top_nonneg z], by linarith⟩, ε, by linarith, ?_⟩
  filter_upwards [(continuous_top.tendsto z).eventually_le_const (u := top z + ε) (by linarith),
    (continuous_low.tendsto z).eventually_const_le (u := low z - ε) (by linarith)] with z' a b σ σ' τ τ' h h' t
  exact ⟨(h.raises h' t.1).mono, Slicing.raises_id_iff.1 (h'.raises h t.symm.1).mono⟩

variable [IsTriangulated D] [IsTriangulated T]

theorem mass_le_factor (h : σ.Adds τ U s z) (E : D) : σ.mass E ≤ factor z * (τ.mass (U.obj (s.obj E)) + τ.mass (U.obj E)) := by
  refine (IsPair.mass_le h E).trans ?_
  rw [mul_add]; gcongr <;> simp [factor]

theorem le_factor_mass (h : σ.Adds τ U s z) (E : D) : τ.mass (U.obj (s.obj E)) + τ.mass (U.obj E) ≤ factor z * σ.mass E := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (σ.mass_nonneg E))
  have := cos_half_pos z
  rw [le_inv_mul_iff₀ (mul_pos z.im_pos this), mul_right_comm, mul_add]
  refine le_trans ?_ (h.le_mass E)
  gcongr <;> simp [im_le_norm, im_le_norm']

theorem slope (h : σ.Adds τ U s z) (E : D) : ‖τ.Z (U.obj E) - τ.Z (U.obj (s.obj E))‖ ≤ 2 / z.im * σ.mass E := by
  set d := τ.Z (U.obj E) - τ.Z (U.obj (s.obj E))
  have h₀ : ‖(z : ℂ)‖ * ‖d‖ ≤ σ.mass E + τ.mass (U.obj (s.obj E)) := by
    rw [← norm_mul, show z * d = σ.Z E - τ.Z (U.obj (s.obj E)) by rw [h.charge]; ring]
    exact norm_sub_le_of_le (σ.norm_Z_le _) (τ.norm_Z_le _)
  have h₁ : ‖1 - (z : ℂ)‖ * ‖d‖ ≤ τ.mass (U.obj E) + σ.mass E := by
    rw [← norm_mul, show (1 - z) * d = τ.Z (U.obj E) - σ.Z E by rw [h.charge]; ring]
    exact norm_sub_le_of_le (τ.norm_Z_le _) (σ.norm_Z_le _)
  have m := h.le_mass E
  have c := cos_half_pos z
  have la := im_le_norm' z
  have lb := im_le_norm z
  have v : z.im ≤ ‖1 - (z : ℂ)‖ * ‖(z : ℂ)‖ * (2 * 1 * cos ((top z - low z) / 2)) := by
    rw [← area z]; nth_rw 1 [← mul_div_cancel₀ (top z - low z) two_ne_zero, sin_two_mul]; gcongr; exact sin_le_one _
  have p := z.im_pos
  have q := σ.mass_nonneg E
  have q₀ := τ.mass_nonneg (U.obj (s.obj E))
  have q₁ := τ.mass_nonneg (U.obj E)
  generalize ‖1 - (z : ℂ)‖ = a, ‖(z : ℂ)‖ = b, τ.mass (U.obj (s.obj E)) = x, τ.mass (U.obj E) = y at *
  have pa := p.trans_le la
  have pb := p.trans_le lb
  rw [div_mul_eq_mul_div, le_div_iff₀ p]
  refine le_of_mul_le_mul_left (a := 2 * a * b) ?_ (by positivity)
  linear_combination z.im * a * h₀ + z.im * b * h₁ + (a * x + b * y) * v + 2 * a * b * m + σ.mass E * a * lb + σ.mass E * b * la

theorem turns_vadd {σ : ℍ → Stability D} (h : ∀ z, (σ z).Adds τ U s z) (z : ℍ) : (σ z).Turns (σ ((1 : ℝ) +ᵥ z)) id (4 / z.im) := by
  have loc (z : ℍ) : ∀ᶠ z' in 𝓝 z, (σ z).Turns (σ z') id (4 / z.im * ‖(z : ℂ) - z'‖) := by
    obtain ⟨β, b, ε, p, k⟩ := near U s z
    have c : Continuous fun z' : ℍ => ‖(z : ℂ) - z'‖ * (2 / z.im) := by fun_prop
    filter_upwards [k, (c.tendsto' z 0 (by simp)).eventually_lt_const (rigidBound_pos b.1 b.2)] with z' k l
    refine (rigid (k (h z) (h z') (Slicing.Turns.refl _).mono) (fun E => ?_) b.2 (by positivity) l).mono (le_of_eq (by ring))
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h z).slope E) (norm_nonneg _)).trans (mul_assoc ..).ge)
    rw [← norm_mul, (h z).charge, (h z').charge]; congr 1; ring
  have c : Continuous fun x : ℝ => x +ᵥ z := continuous_induced_rng.2 (by simp only [Function.comp_def, UpperHalfPlane.coe_vadd]; fun_prop)
  simpa using Slicing.turns_of_local (fun x => (σ (x +ᵥ z)).toSlicing) (c := 4 / z.im) fun x => by
    simpa [← Complex.ofReal_sub] using (c.tendsto x).eventually (loc _)

theorem eq_comap [U.CommShift ℤ] [U.IsTriangulated] [s.CommShift ℤ] [s.IsTriangulated] [s.IsEquivalence] (L : IsLine i U s)
    (h : σ.Adds τ U s z) (h' : σ'.Adds τ U s ((1 : ℝ) +ᵥ z)) : σ = σ'.comap s := by
  have := top_lt z
  have := top_lt ((1 : ℝ) +ᵥ z)
  have := low_vadd z
  have := low_neg z
  have := top_nonneg z
  refine eq_of_turns ⟨fun θ E b => ?_, Slicing.raises_id_iff.1 fun θ E b => ?_⟩ (funext fun E => ?_)
  · obtain ⟨a, b⟩ := h.of_below b
    exact IsPair.below h' (L.below_prev a b).mono a.mono
  · obtain ⟨a, b⟩ := h'.of_below b
    exact IsPair.below h b.mono (L.below_next a b).mono
  · have k := τ.additive.comp U (L.koszul E)
    have k' := (τ.additive.comp U).biprod (s.obj E) (s.obj E)
    refine (h.charge E).trans (.trans ?_ (h'.charge (s.obj E)).symm)
    simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one] at k k' ⊢
    linear_combination (z : ℂ) * (k' - k)

end Stability.Adds
end RamanujanBound
