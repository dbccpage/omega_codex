import Gln.GaussianModel.RationalPoints.Duality.IsotypicComponents

noncomputable section
namespace GaussianFoundations.Points.UnitaryFlowRepresentation
open Zeros ComplexConjugate
open scoped InnerProductSpace
variable {Z : Flow} {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {R : UnitaryFlowRepresentation Z H} {S : Spectrum Z}
  {cls : X → H} {Ω : X → X → X → X → ℂ} {ι κ : Type} [Fintype ι] [Fintype κ] {ω ω' : H →ₗ[ℂ] H →ₗ[ℂ] ℂ} {ε ε' : ℝ}

variable (R S) in
structure Cup (ω : H →ₗ[ℂ] H →ₗ[ℂ] ℂ) (ε : ℝ) : Prop where
  sign : ε = 1 ∨ ε = -1
  hodge : R.Hodge S id fun u u' v v' => ε * conj (ω u u') * ω v v'

namespace Hodge
variable (h : R.Hodge S cls Ω)
include h

theorem swap_left (P P' Q Q') : Ω P' P Q Q' = -Ω P P' Q Q' := by rw [h.symm, h.swap, map_neg, ← h.symm]

theorem self_left (P Q Q') : Ω P P Q Q' = 0 := CharZero.eq_neg_self_iff.1 (h.swap_left ..)

theorem nonneg_zero (P : ι → X) (Q : κ → X) (B : ι → κ → ℂ) {x : ℂ} (e : ∑ j, ∑ l, ∑ k, ∑ m, (B j l * conj (B k m) *
    (⟪cls (P j), cls (P k)⟫_ℂ * ⟪cls (Q m), cls (Q l)⟫_ℂ) + B j l * B k m * Ω (P j) (P k) (Q l) (Q m)) = x) : 0 ≤ x.re := by
  have := h.nonneg P Q B (zero_mem _) le_rfl
  have z (v) : R.op 0 v = 0 := by simp [op]
  rw [show traceSq S.τ 0 = 0 by simp [traceSq, Spectrum.τ]] at this
  simpa only [← e, z, inner_zero_left, mul_zero, Finset.sum_const_zero, Complex.zero_re, sub_zero, zero_add, Finset.sum_add_distrib,
    Complex.add_re] using this

theorem linear (P P' Q') {Q₀ Q₁ Q₂} {a b : ℂ} (e : cls Q₂ = a • cls Q₀ + b • cls Q₁) : Ω P P' Q₂ Q' = a * Ω P P' Q₀ Q' + b * Ω P P' Q₁ Q' := by
  by_contra n
  have n := sub_ne_zero.2 (Ne.symm n)
  obtain ⟨x, hx⟩ : ∃ x, x * (a * Ω P P' Q₀ Q' + b * Ω P P' Q₁ Q' - Ω P P' Q₂ Q') = (-1 - ⟪cls P', cls P'⟫_ℂ * ⟪cls Q', cls Q'⟫_ℂ) / 2 :=
    ⟨_, div_mul_cancel₀ _ n⟩
  refine absurd (h.nonneg_zero ![P, P'] ![Q₀, Q₁, Q₂, Q'] ![![x * a, x * b, -x, 0], ![0, 0, 0, 1]] (x := -1) ?_) (by simp)
  simp [-inner_self_eq_norm_sq_to_K, Fin.sum_univ_four, h.self_left, h.swap_left P P', h.swap P P' Q₀ Q', h.swap P P' Q₁ Q', h.swap P P' Q₂ Q', e,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  linear_combination 2 * hx

theorem congr (P P') {Q Q' T T'} (e : cls Q = cls T) (e' : cls Q' = cls T') : Ω P P' Q Q' = Ω P P' T T' := by
  have key {Q T} (Q') (e : cls Q = cls T) : Ω P P' Q Q' = Ω P P' T Q' := by
    simpa using h.linear P P' Q' (Q₀ := T) (Q₁ := T) (Q₂ := Q) (a := 1) (b := 0) (by simpa)
  rw [key _ e, h.swap, key _ e', ← h.swap]

theorem exists_form (onto : cls.Surjective) : ∃ (ω : H →ₗ[ℂ] H →ₗ[ℂ] ℂ) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
    ∀ P P' Q Q', Ω P P' Q Q' = ε * conj (ω (cls P) (cls P')) * ω (cls Q) (cls Q') := by
  by_cases! z : ∀ P P', Ω P P' P P' = 0
  · exact ⟨0, 1, .inl rfl, fun P P' Q Q' => by simpa [z, h.symm P P' Q Q'] using h.mul P P' Q Q' Q Q' P P'⟩
  obtain ⟨A, A', n⟩ := z
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 (h.symm A A' A A').symm
  choose s e using onto
  have add (u u' Q) : Ω A A' (s (u + u')) Q = Ω A A' (s u) Q + Ω A A' (s u') Q :=
    (h.linear A A' Q (Q₀ := s u) (Q₁ := s u') (a := 1) (b := 1) (by simp [e])).trans (by simp)
  have smul (a : ℂ) (u Q) : Ω A A' (s (a • u)) Q = a * Ω A A' (s u) Q :=
    (h.linear A A' Q (Q₀ := s u) (Q₁ := s u) (a := a) (b := 0) (by simp [e])).trans (by simp)
  let ω : H →ₗ[ℂ] H →ₗ[ℂ] ℂ := .mk₂ ℂ (fun u v => Ω A A' (s u) (s v)) (fun _ _ _ => add ..) (fun _ _ _ => smul ..)
    (fun u v v' => by rw [h.swap, add, neg_add, ← h.swap, ← h.swap]) fun a u v => by rw [h.swap, smul, ← mul_neg, ← h.swap]; rfl
  have val (Q Q') : ω (cls Q) (cls Q') = Ω A A' Q Q' := h.congr A A' (e _) (e _)
  obtain ⟨ε, c, sign, one⟩ : ∃ ε c : ℝ, (ε = 1 ∨ ε = -1) ∧ ε * c ^ 2 * r = 1 := by
    have n : r ≠ 0 := by simpa [hr] using n
    rcases le_total 0 r with p | p
    · exact ⟨1, √r⁻¹, .inl rfl, by simp [p, n]⟩
    · exact ⟨-1, (√(-r))⁻¹, .inr rfl, by simp [p, n]⟩
  refine ⟨(c : ℂ) • ω, ε, sign, fun P P' Q Q' => ?_⟩
  have m := h.mul P P' Q Q' A A' A A'
  have one : (ε * c ^ 2 * r : ℂ) = 1 := mod_cast one
  rw [hr, h.symm A A' P P'] at m
  simp only [LinearMap.smul_apply, val, smul_eq_mul, map_mul, Complex.conj_ofReal]
  linear_combination ε * c ^ 2 * m - Ω P P' Q Q' * one

theorem exists_cup (onto : cls.Surjective) : ∃ ω ε, R.Cup S ω ε ∧ ∀ P P' Q Q', Ω P P' Q Q' = ε * conj (ω (cls P) (cls P')) * ω (cls Q) (cls Q') := by
  obtain ⟨ω, ε, sign, eq⟩ := h.exists_form onto
  choose s e using onto
  refine ⟨ω, ε, ⟨sign, fun P Q B _ m p => ?_, fun P P' Q Q' => ?_, fun P P' Q Q' => ?_, fun z P P' Q Q' => ?_, by intros; ring⟩, eq⟩
  · simpa only [eq, e, id] using h.nonneg (fun j => s (P j)) (fun j => s (Q j)) B m p
  · simpa only [eq, e] using h.swap (s P) (s P') (s Q) (s Q')
  · simpa only [eq, e] using h.symm (s P) (s P') (s Q) (s Q')
  · obtain ⟨T, T', x⟩ := h.translate z (s P) (s P') (s Q) (s Q')
    exact ⟨cls T, cls T', by simpa only [eq, e, id] using x⟩

end Hodge

theorem form_unique (s : ε = 1 ∨ ε = -1) (s' : ε' = 1 ∨ ε' = -1) (e : ∀ u u' v v', ε' * conj (ω' u u') * ω' v v' = ε * conj (ω u u') * ω v v') :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ω' = a • ω := by
  have one : |ε| = 1 := (abs_eq zero_le_one).2 s
  have one' : |ε'| = 1 := (abs_eq zero_le_one).2 s'
  have norm (u v) : ‖ω' u v‖ = ‖ω u v‖ := (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 (by simpa [one, one'] using congr(‖$(e u v u v)‖))
  by_cases! z : ∀ u v, ω u v = 0
  · exact ⟨1, by simp, by ext u v; simpa [z] using norm u v⟩
  obtain ⟨u, u', n⟩ := z
  have n' : ε' * conj (ω' u u') ≠ 0 := norm_ne_zero_iff.1 (by rwa [norm_mul, Complex.norm_conj, norm, Complex.norm_real, Real.norm_eq_abs, one', one_mul, norm_ne_zero_iff])
  refine ⟨ε * conj (ω u u') / (ε' * conj (ω' u u')), by simp [one, one', norm, n], ?_⟩
  ext v v'
  simp only [LinearMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ n']

namespace Cup
variable (h : R.Cup S ω ε)
include h

theorem sign_ne : ε ≠ 0 := by rcases h.sign with rfl | rfl <;> simp

theorem alternating (v) : ω v v = 0 := by simpa [h.sign_ne] using h.hodge.self_left v v v

theorem swap (u v) : ω v u = -ω u v := (LinearMap.IsAlt.neg h.alternating u v).symm

theorem translate (z u v) : ω (√(Z.exp z) • R.U z u) (√(Z.exp z) • R.U z v) = Z.exp z * ω u v := by
  by_cases! zero : ∀ u v, ω u v = 0
  · simp only [zero, mul_zero]
  obtain ⟨a, b, n⟩ := zero
  obtain ⟨_, _, rfl, rfl, e⟩ := h.hodge.translate z a b u v
  exact mul_left_cancel₀ (a := ε * conj (ω a b)) (by simp [n, h.sign_ne]) (e.trans (by ring))

theorem invariant (z u v) : ω (R.U z u) (R.U z v) = ω u v := by
  simpa [← mul_assoc, ← Complex.ofReal_mul, (Z.exp_pos z).le, (Z.exp_pos z).ne'] using h.translate z u v

theorem norm_le (u v) : ‖ω u v‖ ≤ ‖u‖ * ‖v‖ := by
  have unit (u v) (a : ‖u‖ = 1) (b : ‖v‖ = 1) (o : ⟪u, v⟫_ℂ = 0) : ‖ω u v‖ ≤ 1 := by
    have := h.hodge.nonneg_zero ![u, v] ![u, v] ![![1, 0], ![0, -ε]] (x := (2 - 2 * ‖ω u v‖ ^ 2 : ℝ)) (by
      rcases h.sign with rfl | rfl <;> simp [a, b, o, h.alternating, h.swap u v, Complex.conj_mul'] <;> ring)
    rw [Complex.ofReal_re] at this
    nlinarith
  have orth (v) (o : ⟪u, v⟫_ℂ = 0) : ‖ω u v‖ ≤ ‖u‖ * ‖v‖ := by
    rcases eq_or_ne u 0 with rfl | a
    · simp
    rcases eq_or_ne v 0 with rfl | b
    · simp
    simpa [inv_mul_le_iff₀, a, b] using unit _ _ (norm_smul_inv_norm (𝕜 := ℂ) a) (norm_smul_inv_norm (𝕜 := ℂ) b)
      (by simp only [inner_smul_left, inner_smul_right, o, mul_zero])
  have := (orth _ (Submodule.mem_orthogonal_singleton_iff_inner_right.1 ((ℂ ∙ u)ᗮ.starProjection_apply_mem v))).trans
    (mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le ..) (norm_nonneg _))
  simpa [Submodule.starProjection_singleton, h.alternating] using this

theorem exists_star [CompleteSpace H] :
    ∃ J : H →ₗ⋆[ℂ] H, (∀ u v, ω u v = ⟪J u, v⟫_ℂ) ∧ (∀ u, ‖J u‖ ≤ ‖u‖) ∧ ∀ z u, J (R.U z u) = R.U z (J u) := by
  obtain ⟨J, e⟩ : ∃ J : H →ₗ⋆[ℂ] H, ∀ u v, ω u v = ⟪J u, v⟫_ℂ :=
    ⟨(InnerProductSpace.toDual ℂ H).symm.toLinearMap.comp (ω.mkContinuous₂ 1 (by simpa using h.norm_le)).toLinearMap, by simp⟩
  refine ⟨J, e, fun u => ?_, fun z u => ext_inner_right ℂ ((R.U z).surjective.forall.2 fun v => by simp [← e, h.invariant])⟩
  have : ‖J u‖ ^ 2 ≤ ‖u‖ * ‖J u‖ := by simpa [e] using h.norm_le u (J u)
  nlinarith [norm_nonneg u]

end Cup
end GaussianFoundations.Points.UnitaryFlowRepresentation
