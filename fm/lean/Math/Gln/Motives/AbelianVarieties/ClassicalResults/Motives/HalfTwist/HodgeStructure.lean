import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Projections

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open Matrix Complex NumberField Module
open MainClauses.AbelianCuspForms (part)
open MainClauses.AbelianCuspForms.TraceFormEigenspaces
open NumberField.ComplexEmbedding (conjugate)
open scoped Classical ComplexConjugate
open RiemannFormAverage

namespace RiemannFormAverage
variable {F : Type} [Field F] [NumberField F] {N : ℕ} {ι : Type} [Fintype ι] (b : Basis ι ℚ F) (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ)

include b in
lemma exists_sign [IsCMField F] (s : (F →+* ℂ) → ℝ) (hs : ∀ φ, s (conjugate φ) = s φ) (h0 : ∀ φ, s φ ≠ 0) :
    ∃ δ : F, IsCMField.complexConj F δ = δ ∧ ∀ φ : F →+* ℂ, 0 < s φ * (φ δ).re := by
  have ho : IsOpen (⋂ φ : F →+* ℂ, {c : ι → ℝ | 0 < s φ * (∑ i, (c i : ℂ) * φ (b i)).re}) :=
    isOpen_iInter_of_finite fun φ => isOpen_lt continuous_const (by fun_prop)
  obtain ⟨q, hq⟩ := (DenseRange.piMap fun _ : ι => Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open ho
    ⟨fun i => (∑ χ : F →+* ℂ, (s χ : ℂ) * χ (b.traceDual i)).re, Set.mem_iInter.2 fun φ => by
      have e : ∑ i, (∑ χ : F →+* ℂ, (s χ : ℂ) * χ (b.traceDual i)) * φ (b i) = s φ := by
        simp only [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [Set.mem_setOf_eq, coeff_real (fun χ => (s χ : ℂ)) (fun χ => by rw [hs, conj_ofReal]), e, ofReal_re]
      exact mul_self_pos.2 (h0 φ)⟩
  refine ⟨∑ i, q i * b i + IsCMField.complexConj F (∑ i, q i * b i), by rw [map_add, IsCMField.complexConj_apply_apply, add_comm], fun φ => ?_⟩
  have h := Set.mem_iInter.1 hq φ
  simp only [Set.mem_setOf_eq, Pi.map_apply, ofReal_ratCast] at h
  rw [map_add, IsCMField.complexEmbedding_complexConj, add_re, conj_re, map_sum]
  simp only [map_mul, map_ratCast]
  linarith

lemma exists_selfAdjoint [IsCMField F] {ψ : SquareMatrix₁₄ N ℚ} (adj : ∀ a, (z a)ᵀ * ψ = ψ * z (IsCMField.complexConj F a)) (s : (F →+* ℂ) → ℝ)
    (hs : ∀ φ, s (conjugate φ) = s φ) : ∃ e ∈ Submodule.span ℝ (Set.range fun a => rat ℝ (z a)),
      (∀ φ, proj b z φ * cplx e = (s φ : ℂ) • proj b z φ) ∧ eᵀ * rat ℝ ψ = rat ℝ ψ * e := by
  obtain ⟨e, he, h⟩ := exists_real b z (fun φ => (s φ : ℂ)) fun χ => by rw [hs, conj_ofReal]
  refine ⟨e, he, fun φ => by rw [h, proj_fn], cplx_inj ?_⟩
  have h1 (a) : (Z ℂ z a)ᵀ * cplx (rat ℝ ψ) = cplx (rat ℝ ψ) * Z ℂ z (IsCMField.complexConj F a) := by
    rw [← cplx_z, ← cplx_z, ← cplx_transpose, ← rat_transpose, ← map_mul, ← map_mul, ← rat_mul, ← rat_mul, adj]
  have h2 (φ : F →+* ℂ) : (proj b z φ)ᵀ * cplx (rat ℝ ψ) = cplx (rat ℝ ψ) * proj b z (conjugate φ) := by
    rw [← proj_conj, proj_eq]
    simp only [transpose_sum, transpose_smul, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, h1]
  rw [map_mul, map_mul, cplx_transpose, h, fn, Finset.mul_sum, ← sum_conj fun φ => cplx (rat ℝ ψ) * (s φ : ℂ) • proj b z φ]
  simp only [transpose_sum, transpose_smul, Finset.sum_mul, Matrix.smul_mul, Matrix.mul_smul, h2, hs]

lemma eq_zero_of_proj (x : Fin N → ℚ) (φ : F →+* ℂ) (h : proj b z φ *ᵥ (fun i => (x i : ℂ)) = 0) : x = 0 := by
  have e (χ : F →+* ℂ) (k) : (proj b z χ *ᵥ fun i => (x i : ℂ)) k = χ (∑ i, b.traceDual i * ((z (b i) *ᵥ x) k : ℚ)) := by
    rw [proj_eq, sum_mulVec, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, map_ratCast]
    simp [mulVec, dotProduct, Z_apply]
  have hx : (fun i => (x i : ℂ)) = 0 := by
    rw [← one_mulVec fun i => (x i : ℂ), ← sum_proj b z, sum_mulVec]
    refine Finset.sum_eq_zero fun χ _ => funext fun k => ?_
    rw [e, (map_eq_zero φ).1 ((e φ k).symm.trans (congrFun h k)), map_zero, Pi.zero_apply]
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun hx i)

lemma form_move {ψ j r : SquareMatrix₁₄ N ℝ} (hr : rᵀ * ψ = ψ * r) (hc : Commute j r) (a : Fin N → ℝ) :
    r *ᵥ a ⬝ᵥ ψ *ᵥ j *ᵥ r *ᵥ a = a ⬝ᵥ ψ *ᵥ (r * r * j) *ᵥ a := by
  conv_lhs => rw [← vecMul_transpose r a, ← dotProduct_mulVec, vecMul_transpose]
  simp only [mulVec_mulVec]
  rw [← mul_assoc, hr, hc.eq]
  simp only [mul_assoc]

lemma pol_twist {ψ j ε d r r' : SquareMatrix₁₄ N ℝ} (h : Pol ψ j) (hε : εᵀ * ψ = ψ * ε) (hd : dᵀ * ψ = ψ * d) (hr : rᵀ * ψ = ψ * r) (cε : Commute j ε)
    (cd : Commute j d) (cr : Commute j r) (c : Commute d ε) (sq : ε * ε = 1) (rr : r * r = d * ε) (inv : r' * r = 1) :
    Pol (ψ * d) (ε * j) where
  sq := by rw [mul_assoc, ← mul_assoc j, cε.eq, mul_assoc, h.sq, ← mul_assoc, sq, one_mul]
  alt := by rw [transpose_mul, h.alt, mul_neg, hd]
  inv := by
    calc (ε * j)ᵀ * (ψ * d) * (ε * j) = jᵀ * (εᵀ * ψ) * (d * ε) * j := by simp only [transpose_mul, mul_assoc]
      _ = jᵀ * ψ * (ε * ε) * (d * j) := by rw [hε, c.eq]; simp only [mul_assoc]
      _ = ψ * d := by rw [sq, mul_one, ← cd.eq, ← mul_assoc, h.inv]
  pos a ha := by
    have := h.pos (r *ᵥ a) fun h0 => ha (by rw [← one_mulVec a, ← inv, ← mulVec_mulVec, h0, mulVec_zero])
    rw [form_move hr cr, rr] at this
    simpa only [mulVec_mulVec, mul_assoc] using this

end RiemannFormAverage

theorem stTwist : StTwist := by
  intro F _ _ _ N z ψ j S h hS
  let b := finBasis ℚ F
  let s : (F →+* ℂ) → ℝ := fun φ => if φ ∈ S ∨ conjugate φ ∈ S then -1 else 1
  have hs (φ) : s (conjugate φ) = s φ := by simp only [s, RiemannFormAverage.conj_conj, or_comm]
  have ss (φ) : s φ * s φ = 1 := by simp only [s]; split_ifs <;> norm_num
  obtain ⟨δ, hδ, pos⟩ := exists_sign b s hs fun φ h0 => by simpa [h0] using ss φ
  have real (φ : F →+* ℂ) : ((φ δ).re : ℂ) = φ δ := by
    rw [← conj_eq_iff_re, ← IsCMField.complexEmbedding_complexConj, hδ]
  let t : (F →+* ℂ) → ℝ := fun φ => √(s φ * (φ δ).re)
  have ht (φ) : t (conjugate φ) = t φ := by simp only [t, hs, ComplexEmbedding.conjugate_coe_eq, conj_re]
  obtain ⟨ε, mε, pε, aε⟩ := exists_selfAdjoint b z h.adj s hs
  obtain ⟨r, mr, pr, ar⟩ := exists_selfAdjoint b z h.adj t ht
  obtain ⟨r', -, pr', -⟩ := exists_selfAdjoint b z h.adj (fun φ => (t φ)⁻¹) fun φ => by rw [ht]
  have zz (a a') : Commute (rat ℝ (z a)) (rat ℝ (z a')) := by
    rw [Commute, SemiconjBy, ← rat_mul, ← rat_mul, ← map_mul, ← map_mul, mul_comm]
  have zε (a) : Commute (rat ℝ (z a)) ε := commute_span z (zz a) mε
  have sq : ε * ε = 1 := cplx_inj <| ext_proj b z fun φ => by
    rw [map_mul, map_one, ← mul_assoc, pε, Matrix.smul_mul, pε, smul_smul, ← ofReal_mul, ss, ofReal_one, one_smul, mul_one]
  have rr : r * r = rat ℝ (z δ) * ε := cplx_inj <| ext_proj b z fun φ => by
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, pr, Matrix.smul_mul, pr, smul_smul, ← ofReal_mul, Real.mul_self_sqrt (pos φ).le,
      cplx_z, proj_Z, Matrix.smul_mul, pε, smul_smul, ofReal_mul, real, mul_comm]
  have inv : r' * r = 1 := cplx_inj <| ext_proj b z fun φ => by
    rw [map_mul, map_one, ← mul_assoc, pr', Matrix.smul_mul, pr, smul_smul, ← ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.2 (pos φ)).ne',
      ofReal_one, one_smul, mul_one]
  have act (j₁) (h₁ : Action z ψ j₁) : Action z (ψ * z δ) (ε * j₁) := by
    refine ⟨?_, fun a => (zε a).symm.mul_left (h₁.comm a)⟩
    rw [rat_mul]
    refine pol_twist h₁.pol aε ?_ ar (commute_span z h₁.comm mε) (h₁.comm δ) (commute_span z h₁.comm mr) (zε δ) sq rr inv
    rw [← rat_transpose, ← rat_mul, ← rat_mul, h.adj, hδ]
  have sub : ε * j - j ∈ Submodule.span ℝ (Set.range fun a => rat ℝ (z a)) := by
    obtain ⟨e, me, he⟩ := exists_real b z (fun φ => (if φ ∈ S then 2 * I else 0) - if conjugate φ ∈ S then 2 * I else 0) fun φ => by
      simp only [RiemannFormAverage.conj_conj]
      split_ifs <;> simp [map_ofNat]
    have : ε * j - j = e := cplx_inj <| ext_proj b z fun φ => by
      have h1 (m : φ ∈ S) := sig_zero b z h.pol.sq h.comm (hS φ m)
      have h2 (m : conjugate φ ∈ S) : proj b z φ * cplx j = I • proj b z φ := by
        have := congrArg bar (sig_zero b z h.pol.sq h.comm (hS _ m))
        rwa [map_mul, bar_smul, bar_proj, bar_cplx, RiemannFormAverage.conj_conj, map_neg, conj_I, neg_neg] at this
      rw [he, proj_fn, map_sub, map_mul, mul_sub, ← mul_assoc, pε, Matrix.smul_mul]
      by_cases m : φ ∈ S <;> by_cases m' : conjugate φ ∈ S <;> simp only [s, m, m', or_true, true_or, or_false, ite_true, ite_false, ofReal_neg, ofReal_one]
      · linear_combination (norm := module) -h1 m - h2 m'
      · rw [h1 m]; module
      · rw [h2 m']; module
      · module
    rwa [this]
  refine ⟨ψ * z δ, ε * j, ⟨h, ⟨act j h.toAction, fun a => ?_⟩, ⟨δ, rfl⟩, sub, fun j₁ h₁ => ⟨_, act j₁ h₁, ?_⟩, ?_⟩, fun φ => ⟨fun m => ?_, fun m m' => ?_⟩⟩
  · rw [← mul_assoc, h.adj, mul_assoc, mul_assoc, ← map_mul, ← map_mul, mul_comm δ]
  · rw [← (commute_span z h₁.comm mε).eq, mul_assoc, ← mul_assoc ε, sq, one_mul]
  · rcases S.eq_empty_or_nonempty with rfl | ⟨φ, m⟩
    · have : ε = 1 := cplx_inj <| ext_proj b z fun φ => by simp [pε, s]
      exact .inl (by rw [this, one_mul])
    refine .inr fun x hx => ?_
    by_contra hn
    let y : Fin N → ℝ := fun i => x i
    have h0 (e) (he : e ∈ Submodule.span ℝ (Set.range fun a => rat ℝ (z a))) : y ⬝ᵥ rat ℝ ψ *ᵥ e *ᵥ y = 0 := by
      induction he using Submodule.span_induction with
      | mem e he =>
        obtain ⟨a, rfl⟩ := he
        have : x ⬝ᵥ ψ *ᵥ z a *ᵥ x = 0 := by
          by_contra h'
          exact hn ⟨a, h'⟩
        simpa [y, dotProduct, mulVec] using congrArg ((↑) : ℚ → ℝ) this
      | zero => simp
      | add e e' _ _ he he' => rw [add_mulVec, mulVec_add, dotProduct_add, he, he', add_zero]
      | smul c e _ he => rw [smul_mulVec, mulVec_smul, dotProduct_smul, he, smul_zero]
    have h1 : (ε - 1) *ᵥ y = 0 := by
      by_contra h'
      have := h.pol.pos _ h'
      rw [form_move (by rw [transpose_sub, transpose_one, sub_mul, mul_sub, aε, one_mul, mul_one])
        ((commute_span z h.comm mε).sub_right (.one_right _)), h0] at this
      · exact this.false
      · have e : (ε - 1) * (ε - 1) * j = (-2 : ℝ) • (ε * j - j) := by
          simp only [sub_mul, mul_sub, sq, one_mul, mul_one]; module
        rw [e]
        exact Submodule.smul_mem _ _ sub
    have h2 : cplx (ε - 1) *ᵥ (fun i => (x i : ℂ)) = 0 := by
      generalize ε - 1 = u at h1
      ext k
      simpa [y, dotProduct, mulVec, cplx_apply] using congrArg ((↑) : ℝ → ℂ) (congrFun h1 k)
    have h3 : proj b z φ = (-2⁻¹ : ℂ) • (proj b z φ * cplx (ε - 1)) := by
      rw [map_sub, map_one, mul_sub, pε, mul_one]
      simp only [s, m, true_or, ite_true, ofReal_neg, ofReal_one]
      module
    exact hx (eq_zero_of_proj b z x φ (by rw [h3, smul_mulVec, ← mulVec_mulVec, h2, mulVec_zero, smul_zero]))
  · refine Nat.cast_injective (R := ℂ) ?_
    rw [sig_conj b z h.pol.sq h.comm, sig_eq b z (act j h.toAction).pol.sq (act j h.toAction).comm, map_mul, ← mul_assoc (proj b z φ), pε]
    simp [s, m]
  · refine Nat.cast_injective (R := ℂ) ?_
    rw [sig_eq b z h.pol.sq h.comm, sig_eq b z (act j h.toAction).pol.sq (act j h.toAction).comm, map_mul, ← mul_assoc (proj b z φ), pε]
    simp [s, m, m']

end AbelianMotives.ClassicalResults₂.HalfTwist₂
