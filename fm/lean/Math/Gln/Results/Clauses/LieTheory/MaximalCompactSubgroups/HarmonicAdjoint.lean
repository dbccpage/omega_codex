import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs

set_option autoImplicit false

noncomputable section

open Matrix NormedSpace

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace Adjoint

variable {n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

omit [DecidableEq n] in
theorem jensen (p l : n → ℝ) (hp : ∀ k, 0 ≤ p k) (h1 : ∑ k, p k = 1) {c m : ℝ} (hc : ∑ k, p k * l k = c)
    (hm : ∑ k, p k * Real.exp (l k) = m) :
    Real.exp c ≤ m ∧ (Real.exp c = m → ∀ k, p k = 0 ∨ Real.exp (l k) = m) := by
  have he (k) : Real.exp (l k) = Real.exp c * Real.exp (l k - c) := by
    rw [← Real.exp_add]; congr 1; ring
  have hg (k) : 0 ≤ p k * (Real.exp c * (Real.exp (l k - c) - (l k - c + 1))) :=
    mul_nonneg (hp k) (mul_nonneg (Real.exp_pos c).le (sub_nonneg.2 (Real.add_one_le_exp _)))
  have hs : ∑ k, p k * (Real.exp c * (Real.exp (l k - c) - (l k - c + 1))) = m - Real.exp c := by
    have : ∀ k, p k * (Real.exp c * (Real.exp (l k - c) - (l k - c + 1))) =
        p k * Real.exp (l k) - Real.exp c * (p k * l k) + Real.exp c * (c - 1) * p k := fun k => by
      rw [he k]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm, hc, h1]
    ring
  refine ⟨?_, fun h k => ?_⟩
  · have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hg k
    linarith
  · rw [h, sub_self, ← h] at hs
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hg k).1 hs k (Finset.mem_univ k)
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact Or.inl h0
    · right
      have h2 := (mul_eq_zero.1 h0).resolve_left (Real.exp_pos c).ne'
      by_contra hne
      have h3 : l k - c ≠ 0 := fun h3 => hne (by rw [he k, h3, Real.exp_zero, mul_one, h])
      have := Real.add_one_lt_exp h3
      linarith

omit [Fintype r] [DecidableEq r] in
theorem entry (M : Matrix n r ℂ) (l : n → ℝ) (j : r) :
    (Mᴴ * diagonal (fun k => (l k : ℂ)) * M) j j = ((∑ k, Complex.normSq (M k j) * l k : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, conjTranspose_apply, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

theorem diag_case (M : Matrix n r ℂ) (l : n → ℝ) (μ : r → ℝ) (hM : Mᴴ * M = 1)
    (hμ : Mᴴ * diagonal (fun k => (Real.exp (l k) : ℂ)) * M = diagonal fun j => (μ j : ℂ)) :
    0 < ∏ j, μ j ∧ (Mᴴ * diagonal (fun k => (l k : ℂ)) * M).trace.re ≤ Real.log (∏ j, μ j) ∧
      ((Mᴴ * diagonal (fun k => (l k : ℂ)) * M).trace.re = Real.log (∏ j, μ j) →
        diagonal (fun k => (Real.exp (l k) : ℂ)) * M = M * diagonal fun j => (μ j : ℂ)) := by
  have h1 (j) : ∑ k, Complex.normSq (M k j) = 1 := by
    have := entry M (fun _ => 1) j
    simp only [Complex.ofReal_one, diagonal_one, Matrix.mul_one, hM, one_apply_eq, mul_one] at this
    exact_mod_cast this.symm
  have hm (j) : ∑ k, Complex.normSq (M k j) * Real.exp (l k) = μ j := by
    have := entry M (fun k => Real.exp (l k)) j
    rw [hμ, diagonal_apply_eq] at this
    exact (Complex.ofReal_injective this).symm
  have hJ (j) := jensen (fun k => Complex.normSq (M k j)) l (fun _ => Complex.normSq_nonneg _) (h1 j) rfl (hm j)
  have hpos (j) : 0 < μ j := (Real.exp_pos _).trans_le (hJ j).1
  have hle (j) : ∑ k, Complex.normSq (M k j) * l k ≤ Real.log (μ j) := (Real.le_log_iff_exp_le (hpos j)).2 (hJ j).1
  have ht : (Mᴴ * diagonal (fun k => (l k : ℂ)) * M).trace.re = ∑ j, ∑ k, Complex.normSq (M k j) * l k := by
    simp only [Matrix.trace, Matrix.diag_apply, entry, Complex.re_sum, Complex.ofReal_re]
  rw [ht, Real.log_prod fun j _ => (hpos j).ne']
  refine ⟨Finset.prod_pos fun j _ => hpos j, Finset.sum_le_sum fun j _ => hle j, fun h => ?_⟩
  have h2 := (Finset.sum_eq_sum_iff_of_le fun j _ => hle j).1 h
  ext k j
  rw [diagonal_mul, mul_diagonal]
  rcases (hJ j).2 (by rw [h2 j (Finset.mem_univ j), Real.exp_log (hpos j)]) k with h3 | h3
  · rw [Complex.normSq_eq_zero.1 h3, mul_zero, zero_mul]
  · rw [h3, mul_comm]

theorem spectral {X : Matrix n n ℂ} (hX : X.IsHermitian) : ∃ (V : Matrix n n ℂ) (l : n → ℝ), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
    X = V * diagonal (fun k => (l k : ℂ)) * Vᴴ ∧ exp X = V * diagonal (fun k => (Real.exp (l k) : ℂ)) * Vᴴ := by
  have h1 : (hX.eigenvectorUnitary : Matrix n n ℂ)ᴴ * hX.eigenvectorUnitary = 1 := hX.eigenvectorUnitary.2.1
  have h2 : (hX.eigenvectorUnitary : Matrix n n ℂ) * (hX.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 := hX.eigenvectorUnitary.2.2
  have h3 : X = hX.eigenvectorUnitary * diagonal (fun k => (hX.eigenvalues k : ℂ)) * (hX.eigenvectorUnitary : Matrix n n ℂ)ᴴ :=
    hX.spectral_theorem
  refine ⟨_, _, h1, h2, h3, ?_⟩
  generalize (hX.eigenvectorUnitary : Matrix n n ℂ) = V at *
  generalize hX.eigenvalues = l at *
  rw [h3, ← Matrix.inv_eq_left_inv h1, Matrix.exp_conj _ _ ⟨⟨V, Vᴴ, h2, h1⟩, rfl⟩, Matrix.exp_diagonal, Pi.exp_def]
  simp only [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

theorem trace_le {X : Matrix n n ℂ} (hX : X.IsHermitian) (J : Matrix n r ℂ) (hJ : Jᴴ * J = 1) :
    ∃ d : ℝ, 0 < d ∧ (Jᴴ * exp X * J).det = d ∧ (Jᴴ * X * J).trace.re ≤ Real.log d ∧
      ((Jᴴ * X * J).trace.re = Real.log d → ∃ b : Matrix r r ℂ, exp X * J = J * b) := by
  obtain ⟨W, μ, w1, w2, hB, -⟩ := spectral (isHermitian_conjTranspose_mul_mul J hX.exp)
  obtain ⟨V, l, v1, v2, hD, hE⟩ := spectral hX
  have hc (D : Matrix n n ℂ) : (Vᴴ * J * W)ᴴ * D * (Vᴴ * J * W) = Wᴴ * (Jᴴ * (V * D * Vᴴ) * J) * W := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hM : (Vᴴ * J * W)ᴴ * (Vᴴ * J * W) = 1 := by
    have := hc 1
    rwa [Matrix.mul_one, Matrix.mul_one, v2, Matrix.mul_one, hJ, Matrix.mul_one, w1] at this
  have hμ : (Vᴴ * J * W)ᴴ * diagonal (fun k => (Real.exp (l k) : ℂ)) * (Vᴴ * J * W) = diagonal fun j => (μ j : ℂ) := by
    rw [hc, ← hE, hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w1, Matrix.one_mul, Matrix.mul_assoc, w1, Matrix.mul_one]
  obtain ⟨h0, h1, h2⟩ := diag_case _ l μ hM hμ
  rw [hc, ← hD, Matrix.trace_mul_cycle, w2, Matrix.one_mul] at h1 h2
  refine ⟨_, h0, ?_, h1, fun h => ⟨W * diagonal (fun j => (μ j : ℂ)) * Wᴴ, ?_⟩⟩
  · rw [hB, det_mul_comm, ← Matrix.mul_assoc, w1, Matrix.one_mul, det_diagonal, Complex.ofReal_prod]
  · calc exp X * J = V * (diagonal (fun k => (Real.exp (l k) : ℂ)) * (Vᴴ * J * W)) * Wᴴ := by
          rw [hE]; simp only [Matrix.mul_assoc, w2, Matrix.mul_one]
      _ = _ := by
          rw [h2 h]; simp only [← Matrix.mul_assoc, v2, Matrix.one_mul]

omit [DecidableEq n] in
theorem exists_isometry (U : Submodule ℂ (n → ℂ)) :
    ∃ (d : ℕ) (J : Matrix n (Fin d) ℂ), Jᴴ * J = 1 ∧ ∀ v, v ∈ U ↔ ∃ w, v = J *ᵥ w := by
  let U' : Submodule ℂ (EuclideanSpace ℂ n) := U.comap (WithLp.linearEquiv 2 ℂ (n → ℂ)).toLinearMap
  let b := stdOrthonormalBasis ℂ U'
  have key (w : Fin (Module.finrank ℂ U') → ℂ) :
      (Matrix.of fun k j => (b j).val k) *ᵥ w = WithLp.ofLp (∑ j, w j • b j : U').val := by
    ext k
    simp [mulVec, dotProduct, mul_comm]
  refine ⟨_, Matrix.of fun k j => (b j).val k, ?_, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · ext i j
    have := orthonormal_iff_ite.1 b.orthonormal i j
    rw [Submodule.coe_inner, PiLp.inner_apply] at this
    rw [Matrix.mul_apply, Matrix.one_apply, ← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  · refine ⟨fun j => b.repr ⟨WithLp.toLp 2 v, hv⟩ j, ?_⟩
    rw [key, b.sum_repr]
  · rintro ⟨w, rfl⟩
    rw [key]
    exact (∑ j, w j • b j : U').2

theorem pair {h h' X Y : Matrix n n ℂ} {J : Matrix n r ℂ} {a : Matrix r r ℂ} (hJ : Jᴴ * J = 1) (hh : h * h' = 1)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (eX : hᴴ * h = exp X) (eY : h'ᴴ * h' = exp Y) (ha : h * J = J * a) :
    (Jᴴ * (X + Y) * J).trace.re ≤ 0 ∧ ((Jᴴ * (X + Y) * J).trace.re = 0 → ∃ b : Matrix r r ℂ, hᴴ * J = J * b) := by
  have sq (g : Matrix n n ℂ) (c : Matrix r r ℂ) (hc : g * J = J * c) : (Jᴴ * (gᴴ * g) * J).det = star c.det * c.det := by
    have : Jᴴ * (gᴴ * g) * J = cᴴ * (Jᴴ * J) * c := by
      calc _ = (g * J)ᴴ * (g * J) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hc]; simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [this, hJ, Matrix.mul_one, det_mul, det_conjTranspose]
  obtain ⟨d, d0, d1, d2, d3⟩ := trace_le hX J hJ
  obtain ⟨e, e0, e1, e2, -⟩ := trace_le hY J hJ
  rw [← eX, sq h a ha] at d1
  have a0 : a.det ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at d1
    exact d0.ne (by exact_mod_cast d1)
  have ai : a * a⁻¹ = 1 := mul_nonsing_inv a (Ne.isUnit a0)
  have hh' : h' * h = 1 := mul_eq_one_comm.1 hh
  have ha' : h' * J = J * a⁻¹ := by
    calc h' * J = h' * (J * a) * a⁻¹ := by simp only [Matrix.mul_assoc, ai, Matrix.mul_one]
      _ = _ := by rw [← ha, ← Matrix.mul_assoc, hh', Matrix.one_mul]
  rw [← eY, sq h' _ ha'] at e1
  have de : d * e = 1 := by
    have h1 : a.det * a⁻¹.det = 1 := by rw [← det_mul, ai, det_one]
    have h2 : (d : ℂ) * e = star (a.det * a⁻¹.det) * (a.det * a⁻¹.det) := by
      rw [← d1, ← e1, star_mul']; ring
    rw [h1, star_one, one_mul] at h2
    exact_mod_cast h2
  have hl : Real.log d + Real.log e = 0 := by rw [← Real.log_mul d0.ne' e0.ne', de, Real.log_one]
  rw [Matrix.mul_add, Matrix.add_mul, trace_add, Complex.add_re]
  refine ⟨by linarith, fun h0 => ?_⟩
  obtain ⟨b, hb⟩ := d3 (by linarith)
  refine ⟨b * a⁻¹, ?_⟩
  rw [← Matrix.mul_assoc, ← hb, ← eX, Matrix.mul_assoc hᴴ, ha]
  simp only [Matrix.mul_assoc, ai, Matrix.mul_one]

end Adjoint

open Adjoint in
theorem st_adjoint : St_Adjoint := by
  rintro ι n _ _ _ h h' U ⟨hh, X, Y, hXY, hs⟩ hU
  obtain ⟨d, J, hJ, hm⟩ := exists_isometry U
  have ha (i) : h i * J = J * (Jᴴ * h i * J) := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    obtain ⟨w, hw⟩ := (hm _).1 (hU _ ⟨i, rfl⟩ _ ((hm _).2 ⟨Pi.single j 1, rfl⟩))
    simp only [← mulVec_mulVec]
    rw [hw, mulVec_mulVec w Jᴴ J, hJ, one_mulVec]
  have hp (i) := pair hJ (hh i) (hXY i).1 (hXY i).2.1 (hXY i).2.2.1 (hXY i).2.2.2 (ha i)
  have h0 : ∑ i, (Jᴴ * (X i + Y i) * J).trace.re = 0 := by
    rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hs]
    simp
  rintro _ ⟨i, rfl⟩ v hv
  obtain ⟨b, hb⟩ := (hp i).2 ((Finset.sum_eq_zero_iff_of_nonpos fun i _ => (hp i).1).1 h0 i (Finset.mem_univ i))
  obtain ⟨w, rfl⟩ := (hm v).1 hv
  exact (hm _).2 ⟨b *ᵥ w, by simp only [mulVec_mulVec, hb]⟩

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
