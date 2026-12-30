import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.BorelElements
section
open Matrix Filter Topology
open scoped ComplexOrder
namespace UnitaryCusps.ComplexMatrixInequalities
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem exists_fact {P : Matrix ι ι ℂ} (h : P.PosSemidef) : ∃ C : Matrix ι ι ℂ, P = Cᴴ * C := by
  obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨y, hy⟩

theorem spectral_conj {A : Matrix ι ι ℂ} (h : A.IsHermitian) :
    ∃ V : Matrix ι ι ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      A = Vᴴ * diagonal (fun i => (h.eigenvalues i : ℂ)) * V := by
  refine ⟨star (h.eigenvectorUnitary : Matrix ι ι ℂ), ?_, ?_, ?_⟩
  · have := Unitary.coe_mul_star_self h.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  · have := Unitary.coe_star_mul_self h.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  · have := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, Function.comp_def] using this

theorem one_add_sum_le (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i _ => ha i
    nlinarith [ha i]

theorem gram_diag {κ : Type} [Fintype κ] (C : Matrix κ ι ℂ) (i : ι) :
    ((Cᴴ * C) i i).re = ∑ k, ‖C k i‖ ^ 2 := by
  rw [mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul']
  norm_cast

theorem entry_two {P : Matrix ι ι ℂ} (h : P.PosSemidef) (i j : ι) :
    2 * ‖P i j‖ ≤ (P i i).re + (P j j).re := by
  obtain ⟨C, rfl⟩ := exists_fact h
  rw [gram_diag, gram_diag, mul_apply, ← Finset.sum_add_distrib]
  calc 2 * ‖∑ k, Cᴴ i k * C k j‖ ≤ 2 * ∑ k, ‖Cᴴ i k * C k j‖ := by
        gcongr; exact norm_sum_le _ _
    _ = ∑ k, 2 * (‖C k i‖ * ‖C k j‖) := by
        rw [Finset.mul_sum]; simp [conjTranspose_apply]
    _ ≤ _ := Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (‖C k i‖ - ‖C k j‖)]

theorem diag_re_nonneg {P : Matrix ι ι ℂ} (h : P.PosSemidef) (i : ι) : 0 ≤ (P i i).re :=
  (Complex.le_def.mp h.diag_nonneg).1

theorem diag_le_trace {P : Matrix ι ι ℂ} (h : P.PosSemidef) (i : ι) : (P i i).re ≤ P.trace.re := by
  rw [trace, Complex.re_sum]
  exact Finset.single_le_sum (f := fun k => (diag P k).re) (fun k _ => diag_re_nonneg h k) (Finset.mem_univ i)

theorem smul_one_posDef {e : ℝ} (h : 0 < e) : ((e : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  have : (0 : ℂ) < (e : ℂ) := by exact_mod_cast h
  exact PosDef.one.smul this

theorem smul_one_posSemidef {e : ℝ} (h : 0 ≤ e) : ((e : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  have : (0 : ℂ) ≤ (e : ℂ) := by exact_mod_cast h
  exact PosSemidef.one.smul this

theorem le_of_pert {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ e, 0 < e → f e ≤ g e) : f 0 ≤ g 0 :=
  le_of_tendsto_of_tendsto ((hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    ((hg.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun x hx => h x hx)

theorem continuous_pert (A : Matrix ι ι ℂ) :
    Continuous fun e : ℝ => A + (e : ℂ) • (1 : Matrix ι ι ℂ) :=
  continuous_const.add (Complex.continuous_ofReal.smul continuous_const)

theorem det_conj_re (L : Matrix ι ι ℂ) : (Lᴴ * L).det.re = ‖L.det‖ ^ 2 := by
  rw [det_mul, det_conjTranspose, Complex.star_def, Complex.conj_mul']
  norm_cast

theorem one_add_trace {P : Matrix ι ι ℂ} (h : P.PosSemidef) : 1 + P.trace.re ≤ (1 + P).det.re := by
  obtain ⟨V, h1, h2, h3⟩ := spectral_conj h.1
  have e : 1 + P = Vᴴ * diagonal (fun i => ((1 + h.1.eigenvalues i : ℝ) : ℂ)) * V := by
    have : diagonal (fun i => ((1 + h.1.eigenvalues i : ℝ) : ℂ))
        = 1 + diagonal (fun i => (h.1.eigenvalues i : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [diagonal, one_apply, hij]
    rw [this, mul_add, add_mul, mul_one, h1, ← h3]
  have d : (1 + P).det = ((∏ i, (1 + h.1.eigenvalues i) : ℝ) : ℂ) := by
    have hv : Vᴴ.det * V.det = 1 := by rw [← det_mul, h1, det_one]
    rw [e, det_mul, det_mul, det_diagonal]
    calc Vᴴ.det * (∏ i, ((1 + h.1.eigenvalues i : ℝ) : ℂ)) * V.det
        = (Vᴴ.det * V.det) * ∏ i, ((1 + h.1.eigenvalues i : ℝ) : ℂ) := by ring
      _ = _ := by rw [hv, one_mul]; push_cast; rfl
  rw [d, Complex.ofReal_re, h.1.trace_eq_sum_eigenvalues]
  have := one_add_sum_le Finset.univ h.1.eigenvalues h.eigenvalues_nonneg
  simpa [Complex.re_sum] using this

theorem trace_re_nonneg {P : Matrix ι ι ℂ} (h : P.PosSemidef) : 0 ≤ P.trace.re := by
  rw [trace, Complex.re_sum]
  exact Finset.sum_nonneg fun k _ => diag_re_nonneg h k

theorem det_mono_posDef {A P : Matrix ι ι ℂ} (hA : A.PosDef) (hP : P.PosSemidef) :
    A.det.re ≤ (A + P).det.re := by
  have hpos := Complex.lt_def.mp hA.det_pos
  obtain ⟨C, rfl⟩ := exists_fact hA.posSemidef
  have hd : (Cᴴ * C).det ≠ 0 := hA.det_pos.ne'
  have hC : IsUnit C.det := isUnit_iff_ne_zero.mpr fun h0 => hd (by rw [det_mul, h0, mul_zero])
  have h1 : C⁻¹ * C = 1 := nonsing_inv_mul _ hC
  have h2 : Cᴴ * (C⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  have hQ : ((C⁻¹)ᴴ * P * C⁻¹).PosSemidef := hP.conjTranspose_mul_mul_same _
  have e : Cᴴ * C + P = Cᴴ * (1 + (C⁻¹)ᴴ * P * C⁻¹) * C := by
    have : Cᴴ * ((C⁻¹)ᴴ * P * C⁻¹) * C = P := by
      calc Cᴴ * ((C⁻¹)ᴴ * P * C⁻¹) * C = (Cᴴ * (C⁻¹)ᴴ) * P * (C⁻¹ * C) := by
            simp only [Matrix.mul_assoc]
        _ = P := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, this]
  have d : (Cᴴ * C + P).det = (1 + (C⁻¹)ᴴ * P * C⁻¹).det * (Cᴴ * C).det := by
    rw [e, det_mul, det_mul, det_mul]; ring
  have q1 : 1 ≤ (1 + (C⁻¹)ᴴ * P * C⁻¹).det.re := by
    have := one_add_trace hQ
    have := trace_re_nonneg hQ
    linarith
  rw [d, Complex.mul_re, ← hpos.2]
  have hp := hpos.1
  simp only [Complex.zero_re] at hp
  simp only [Complex.zero_im, mul_zero, sub_zero]
  nlinarith

theorem det_mono {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (h : (B - A).PosSemidef) : A.det.re ≤ B.det.re := by
  have := le_of_pert (f := fun e => (A + (e : ℂ) • (1 : Matrix ι ι ℂ)).det.re)
    (g := fun e => (B + (e : ℂ) • (1 : Matrix ι ι ℂ)).det.re)
    (Complex.continuous_re.comp (continuous_pert A).matrix_det)
    (Complex.continuous_re.comp (continuous_pert B).matrix_det)
    (fun e he => by
      have := det_mono_posDef (PosDef.posSemidef_add hA (smul_one_posDef he)) h
      rwa [show A + (e : ℂ) • (1 : Matrix ι ι ℂ) + (B - A) = B + (e : ℂ) • (1 : Matrix ι ι ℂ) by abel] at this)
  simpa using this

theorem det_herm_posDef {A : Matrix ι ι ℂ} (h : ((2⁻¹ : ℂ) • (A + Aᴴ)).PosDef) :
    ((2⁻¹ : ℂ) • (A + Aᴴ)).det.re ≤ ‖A.det‖ := by
  obtain ⟨H, hHdef⟩ : ∃ H, H = (2⁻¹ : ℂ) • (A + Aᴴ) := ⟨_, rfl⟩
  rw [← hHdef] at h ⊢
  have h2 : Aᴴ = H + H - A := by
    rw [hHdef, ← add_smul]; norm_num
  have hH : Hᴴ = H := h.1
  obtain ⟨K, hK⟩ : ∃ K, K = A - H := ⟨_, rfl⟩
  have hA1 : A = H + K := by rw [hK]; abel
  have hA2 : Aᴴ = H - K := by rw [h2, hK]; abel
  have hKs : Kᴴ = -K := by
    rw [hK, conjTranspose_sub, hH, h2]; abel
  have hu : IsUnit H.det := isUnit_iff_ne_zero.mpr h.det_pos.ne'
  have g1 : H⁻¹ * H = 1 := nonsing_inv_mul _ hu
  have g2 : H * H⁻¹ = 1 := mul_nonsing_inv _ hu
  have e : Aᴴ * H⁻¹ * A = H + Kᴴ * H⁻¹ * K := by
    have a1 : H * H⁻¹ * H = H := by rw [g2, Matrix.one_mul]
    have a2 : H * H⁻¹ * K = K := by rw [g2, Matrix.one_mul]
    have a3 : K * H⁻¹ * H = K := by rw [Matrix.mul_assoc, g1, Matrix.mul_one]
    rw [hA2, hKs]
    nth_rewrite 1 [hA1]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.neg_mul, a1, a2, a3]
    abel
  have dm := det_mono h.posSemidef (B := Aᴴ * H⁻¹ * A) (by
    rw [e, add_sub_cancel_left]
    exact h.inv.posSemidef.conjTranspose_mul_mul_same K)
  have hpos := Complex.lt_def.mp h.det_pos
  simp only [Complex.zero_re, Complex.zero_im] at hpos
  have hx : H.det = (H.det.re : ℂ) := Complex.ext (by simp) (by simp [← hpos.2])
  have hG : (H⁻¹).det = ((H.det.re)⁻¹ : ℝ) := by
    have := det_nonsing_inv_mul_det H hu
    rw [hx] at this
    push_cast
    exact eq_inv_of_mul_eq_one_left this
  have hD : (Aᴴ * H⁻¹ * A).det.re = (H.det.re)⁻¹ * ‖A.det‖ ^ 2 := by
    have : (Aᴴ * H⁻¹ * A).det = (((H.det.re)⁻¹ * ‖A.det‖ ^ 2 : ℝ) : ℂ) := by
      rw [det_mul, det_mul, hG, det_conjTranspose, mul_comm (star A.det), mul_assoc,
        mul_comm _ A.det, Complex.star_def, Complex.mul_conj']
      push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [hD] at dm
  have hp := hpos.1
  have : H.det.re ^ 2 ≤ ‖A.det‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left dm hp.le
    rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at this
    nlinarith
  exact (sq_le_sq₀ hp.le (norm_nonneg _)).mp this

theorem det_herm_le {A : Matrix ι ι ℂ} (h : (A + Aᴴ).PosSemidef) : ((2⁻¹ : ℂ) • (A + Aᴴ)).det.re ≤ ‖A.det‖ := by
  have c := continuous_pert A
  have c1 : Continuous fun e : ℝ => (A + (e : ℂ) • (1 : Matrix ι ι ℂ)) + (A + (e : ℂ) • (1 : Matrix ι ι ℂ))ᴴ :=
    c.add c.matrix_conjTranspose
  have c2 : Continuous fun e : ℝ =>
      (2⁻¹ : ℂ) • ((A + (e : ℂ) • (1 : Matrix ι ι ℂ)) + (A + (e : ℂ) • (1 : Matrix ι ι ℂ))ᴴ) :=
    (continuous_const_smul (2⁻¹ : ℂ)).comp c1
  have := le_of_pert
    (f := fun e => ((2⁻¹ : ℂ) • ((A + (e : ℂ) • (1 : Matrix ι ι ℂ)) + (A + (e : ℂ) • (1 : Matrix ι ι ℂ))ᴴ)).det.re)
    (g := fun e => ‖(A + (e : ℂ) • (1 : Matrix ι ι ℂ)).det‖)
    (Complex.continuous_re.comp c2.matrix_det)
    (continuous_norm.comp c.matrix_det)
    (fun e he => by
      refine det_herm_posDef ?_
      have h2 : (0 : ℂ) ≤ 2⁻¹ := by
        rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl]
        exact_mod_cast (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      have hp := PosDef.posSemidef_add (h.smul h2) (smul_one_posDef (ι := ι) he)
      have e2 : (2⁻¹ : ℂ) • ((A + (e : ℂ) • (1 : Matrix ι ι ℂ)) + (A + (e : ℂ) • (1 : Matrix ι ι ℂ))ᴴ)
          = (2⁻¹ : ℂ) • (A + Aᴴ) + (e : ℂ) • (1 : Matrix ι ι ℂ) := by
        rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
        module
      rwa [e2])
  simpa using this

theorem entry_le_trace {P : Matrix ι ι ℂ} (h : P.PosSemidef) (i j : ι) : ‖P i j‖ ≤ P.trace.re := by
  have := entry_two h i j
  have := diag_le_trace h i
  have := diag_le_trace h j
  linarith

theorem entry_le_of_le {P : Matrix ι ι ℂ} {C : ℝ} (h : P.PosSemidef) (h' : ((C : ℂ) • (1 : Matrix ι ι ℂ) - P).PosSemidef)
    (i j : ι) : ‖P i j‖ ≤ C := by
  have key : ∀ i, (P i i).re ≤ C := fun i => by
    have := diag_re_nonneg h' i
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at this
    linarith
  have := entry_two h i j
  have := key i
  have := key j
  linarith

theorem quad_self (x : ι → ℂ) : star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  push_cast; rfl

theorem quad_star {A : Matrix ι ι ℂ} (h : A.IsHermitian) (x : ι → ℂ) :
    star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
  have key : star (A *ᵥ x) ⬝ᵥ x = star x ⬝ᵥ (A *ᵥ x) := by
    rw [star_mulVec, h.eq, dotProduct_mulVec]
  rw [← star_dotProduct, key]

theorem quad_norm_le {A : Matrix ι ι ℂ} {C : ℝ} (hC : ∀ i j, ‖A i j‖ ≤ C) (x : ι → ℂ) :
    ‖star x ⬝ᵥ (A *ᵥ x)‖ ≤ C * (∑ i, ‖x i‖) ^ 2 := by
  calc ‖star x ⬝ᵥ (A *ᵥ x)‖ ≤ ∑ i, ‖x i‖ * ∑ j, C * ‖x j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, Pi.star_apply, norm_star]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (norm_nonneg _)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC i j) (norm_nonneg _)
    _ = _ := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

theorem le_of_entry_le {A : Matrix ι ι ℂ} {C : ℝ} (h : A.IsHermitian) (hC : ∀ i j, ‖A i j‖ ≤ C) :
    (((Fintype.card ι * C : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · rw [Subsingleton.elim (((Fintype.card ι * C : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - A) 0]
    exact PosSemidef.zero
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC i0 i0)
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((smul_one_posSemidef (by positivity)).1.sub h) fun x => ?_
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, quad_self]
  have hq := quad_star h x
  obtain ⟨q, hqd⟩ : ∃ q, q = star x ⬝ᵥ (A *ᵥ x) := ⟨_, rfl⟩
  rw [← hqd] at hq ⊢
  have hr : q = (q.re : ℂ) := (Complex.conj_eq_iff_real.mp hq).choose_spec ▸ by simp
  have hn : q.re ≤ C * (∑ i, ‖x i‖) ^ 2 :=
    (Complex.re_le_norm q).trans (hqd ▸ quad_norm_le hC x)
  have hs : (∑ i, ‖x i‖) ^ 2 ≤ Fintype.card ι * ∑ i, ‖x i‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖x i‖)
  rw [hr, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.zero_le_real]
  nlinarith [mul_le_mul_of_nonneg_left hs hC0]

theorem exists_low {A : Matrix ι ι ℂ} (h : A.PosDef) : ∃ c : ℝ, 0 < c ∧ (A - (c : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  have hH : A.IsHermitian := h.1
  obtain ⟨V, h1, h2, h3⟩ := spectral_conj hH
  have hpos := h.eigenvalues_pos
  obtain ⟨c, hc, hlt⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i, c < hH.eigenvalues i := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
      refine ⟨hH.eigenvalues i / 2, half_pos (hpos i), fun j => ?_⟩
      have := hi j (Finset.mem_univ j)
      have := hpos i
      linarith
  refine ⟨c, hc, ?_⟩
  have e : A - (c : ℂ) • (1 : Matrix ι ι ℂ)
      = Vᴴ * diagonal (fun i => ((hH.eigenvalues i - c : ℝ) : ℂ)) * V := by
    have : diagonal (fun i => ((hH.eigenvalues i - c : ℝ) : ℂ))
        = diagonal (fun i => (hH.eigenvalues i : ℂ)) - (c : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [diagonal, one_apply, hij]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, ← h3, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]
  rw [e]
  have hV : IsUnit V := ⟨⟨V, Vᴴ, h2, h1⟩, rfl⟩
  refine (Matrix.IsUnit.posDef_star_left_conjugate_iff hV).2 (posDef_diagonal_iff.2 fun i => ?_)
  have := hlt i
  exact_mod_cast sub_pos.2 this

theorem eventually_low {α : Type} {l : Filter α} {A : α → Matrix ι ι ℂ} {B : Matrix ι ι ℂ} (hB : B.PosDef)
    (hA : ∀ m, (A m).IsHermitian) (h : ∀ i j, Tendsto (fun m => A m i j) l (𝓝 (B i j))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in l, (A m - (c : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  obtain ⟨c0, hc0, hB0⟩ := exists_low hB
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card ι := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := hn ▸ Nat.cast_nonneg _
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = c0 / (2 * (n + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := hδd ▸ by positivity
  have hnδ : n * δ ≤ c0 / 2 := by
    have : δ * (2 * (n + 1)) = c0 := by rw [hδd]; field_simp
    nlinarith
  have hev : ∀ᶠ m in l, ∀ i j, ‖(B - A m) i j‖ ≤ δ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have t := ((h i j).const_sub (B i j)).norm
    rw [sub_self, norm_zero] at t
    exact t.eventually_le_const hδ
  refine ⟨c0 / 2, half_pos hc0, hev.mono fun m hm => ?_⟩
  have p1 := le_of_entry_le (hB.1.sub (hA m)) hm
  rw [← hn] at p1
  have p2 := smul_one_posSemidef (ι := ι) (e := c0 / 2 - n * δ) (sub_nonneg.2 hnδ)
  have e : A m - ((c0 / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
      = (B - (c0 : ℂ) • (1 : Matrix ι ι ℂ)) + (((n * δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (B - A m))
        + ((c0 / 2 - n * δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    push_cast
    module
  rw [e]
  exact (hB0.add_posSemidef p1).add_posSemidef p2

theorem inv_entry_le {A : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c) (h : (A + Aᴴ - (c : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef)
    (i j : ι) : ‖A⁻¹ i j‖ ≤ 2 / c := by
  by_cases hu : IsUnit A.det
  swap
  · rw [nonsing_inv_apply_not_isUnit _ hu]
    simpa using by positivity
  obtain ⟨G, hG⟩ : ∃ G, G = A⁻¹ := ⟨_, rfl⟩
  rw [← hG]
  have aG : A * G = 1 := hG ▸ mul_nonsing_inv _ hu
  have W := h.conjTranspose_mul_mul_same G
  have e : Gᴴ * (A + Aᴴ - (c : ℂ) • (1 : Matrix ι ι ℂ)) * G = Gᴴ + G - (c : ℂ) • (Gᴴ * G) := by
    have a1 : Gᴴ * A * G = Gᴴ := by rw [Matrix.mul_assoc, aG, Matrix.mul_one]
    have a2 : Gᴴ * Aᴴ * G = G := by rw [← conjTranspose_mul, aG, conjTranspose_one, Matrix.one_mul]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, a1, a2, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one]
  rw [e] at W
  have d := diag_re_nonneg W j
  have gd := gram_diag G j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re, Complex.add_re,
    Complex.re_ofReal_mul, conjTranspose_apply, Complex.star_def, Complex.conj_re, gd] at d
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ k, ‖G k j‖ ^ 2 := ⟨_, rfl⟩
  rw [← hs] at d
  have st : ‖G i j‖ ^ 2 ≤ s := hs ▸ Finset.single_le_sum (f := fun k => ‖G k j‖ ^ 2)
    (fun k _ => by positivity) (Finset.mem_univ i)
  have su : ‖G j j‖ ^ 2 ≤ s := hs ▸ Finset.single_le_sum (f := fun k => ‖G k j‖ ^ 2)
    (fun k _ => by positivity) (Finset.mem_univ j)
  have hre := Complex.re_le_norm (G j j)
  have hu0 := norm_nonneg (G j j)
  have ht0 := norm_nonneg (G i j)
  have cu : c * ‖G j j‖ ≤ 2 := by
    by_contra hcon
    push Not at hcon
    have up : 0 < ‖G j j‖ := by
      by_contra h0
      have : ‖G j j‖ = 0 := le_antisymm (not_lt.mp h0) hu0
      rw [this] at hcon
      linarith
    nlinarith [mul_le_mul_of_nonneg_left su hc.le]
  rw [le_div_iff₀ hc]
  have cs : c * s ≤ 2 * ‖G j j‖ := by linarith
  have : (‖G i j‖ * c) ^ 2 ≤ 2 ^ 2 := by
    have : c * (c * s) ≤ c * (2 * ‖G j j‖) := mul_le_mul_of_nonneg_left cs hc.le
    nlinarith [mul_le_mul_of_nonneg_left st (mul_pos hc hc).le]
  exact (sq_le_sq₀ (by positivity) (by norm_num)).mp this

theorem minor_le_gram {κ : Type} [Fintype κ] [DecidableEq κ] (l : Matrix κ ι ℂ) (s : ι → κ) :
    ‖(l.submatrix s id).det‖ ^ 2 ≤ (lᴴ * l).det.re := by
  by_cases hs : Function.Injective s
  · rw [← det_conj_re]
    refine det_mono (posSemidef_conjTranspose_mul_self _) ?_
    have e : lᴴ * l - (l.submatrix s id)ᴴ * l.submatrix s id
        = lᴴ * diagonal (fun k => if k ∈ Finset.univ.image s then (0 : ℂ) else 1) * l := by
      ext i j
      have key : ∑ a, star (l (s a) i) * l (s a) j
          = ∑ k, if k ∈ Finset.univ.image s then star (l k i) * l k j else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image hs.injOn]
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [mul_diagonal, conjTranspose_apply, submatrix_apply, id_eq]
      rw [key, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    rw [e]
    refine PosSemidef.conjTranspose_mul_mul_same (PosSemidef.diagonal fun k => ?_) l
    simp only [Pi.zero_apply]
    split_ifs <;> norm_num
  · obtain ⟨a, b, hab, hne⟩ : ∃ a b, s a = s b ∧ a ≠ b := by
      simpa [Function.Injective] using hs
    have : (l.submatrix s id).det = 0 :=
      det_zero_of_row_eq hne (by ext j; simp [hab])
    rw [this]
    simpa using (Complex.le_def.mp (posSemidef_conjTranspose_mul_self l).det_nonneg).1

end UnitaryCusps.ComplexMatrixInequalities
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
abbrev BlockIndex₅ : Type := Fin IwahoriModel.Rank.r ⊕ Fin IwahoriModel.Rank.r
def Sfm (A : Type) [CommRing A] : Matrix BlockIndex₅ BlockIndex₅ A := fromBlocks 0 1 1 0
def majorantMatrix (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : Matrix BlockIndex₅ BlockIndex₅ ℂ :=
  Sfm ℂ - (2 : ℂ) • (Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ)
def majorantNormSq (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (v : BlockIndex₅ → ℂ) : ℝ := (star v ⬝ᵥ (majorantMatrix z *ᵥ v)).re
variable (F : Type) [Field F] [NumberField F] [IsCMField F]
def cmConjugation : F →+* F := (IsCMField.complexConj F : F ≃ₐ[maximalRealSubfield F] F).toRingEquiv.toRingHom
abbrev InfiniteFrame : Type := InfinitePlace F → Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ
abbrev PlacewiseMatrix : Type := InfinitePlace F → Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ
def IsUni {F : Type} [Field F] [NumberField F] [IsCMField F] (g : GL BlockIndex₅ F) : Prop :=
  (g.val.map (cmConjugation F))ᵀ * Sfm F * g.val = Sfm F
variable {F}
def IsNeg (Z : InfiniteFrame F) : Prop := ∀ w, (-((Z w)ᴴ * Sfm ℂ * Z w)).PosDef
def actF (g : Matrix BlockIndex₅ BlockIndex₅ F) (Z : InfiniteFrame F) : InfiniteFrame F := fun w => g.map w.embedding * Z w
def changeFrame₂ (Z : InfiniteFrame F) (h : PlacewiseMatrix F) : InfiniteFrame F := fun w => Z w * h w
def placeDetProduct (h : PlacewiseMatrix F) : ℂ := ∏ w, (h w).det
def standardFrame (ζ : PlacewiseMatrix F) : InfiniteFrame F := fun w => fromRows (ζ w) 1
def petF (Z : InfiniteFrame F) : ℝ := ∏ w, (-((Z w)ᴴ * Sfm ℂ * Z w)).det.re
def nrmF (Z : InfiniteFrame F) (v : BlockIndex₅ → F) : ℝ := ∏ w : InfinitePlace F, majorantNormSq (Z w) fun i => w.embedding (v i)
structure Arith (Γ : Subgroup (GL BlockIndex₅ F)) (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) (n : ℕ) : Prop where
  uni : ∀ γ ∈ Γ, IsUni γ
  fg : Λ.FG
  span : Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤
  ten : 10 ≤ n
  big : 4 * IwahoriModel.Rank.r + 2 ≤ n
  lev : ∀ γ ∈ Γ, ∀ v ∈ Λ, ∃ v' ∈ Λ, γ.val *ᵥ v - v = n • v'
  cong : ∃ m : ℕ, 0 < m ∧ ∀ γ : GL BlockIndex₅ F, IsUni γ → (∀ v ∈ Λ, ∃ v' ∈ Λ, γ.val *ᵥ v - v = m • v') → γ ∈ Γ
structure IsUnitaryModularForm (Γ : Subgroup (GL BlockIndex₅ F)) (k : ℕ) (f : InfiniteFrame F → ℂ) : Prop where
  hol : DifferentiableOn ℂ f {Z | IsNeg Z}
  hom : ∀ Z h, IsNeg Z → placeDetProduct h ≠ 0 → placeDetProduct h ^ k * f (changeFrame₂ Z h) = f Z
  inv : ∀ γ ∈ Γ, ∀ Z, IsNeg Z → f (actF γ.val Z) = f Z
def spanL (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) : Submodule F (BlockIndex₅ → F) := LinearMap.range L.mulVecLin
def IsSemi (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) : Prop := Function.Injective L.mulVec ∧
  ∀ w : InfinitePlace F, ((L.map w.embedding)ᴴ * Sfm ℂ * L.map w.embedding).PosSemidef
def planeRadical (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) : Submodule F (BlockIndex₅ → F) :=
  (LinearMap.ker ((L.map (cmConjugation F))ᵀ * Sfm F * L).mulVecLin).map L.mulVecLin
def planeFramePairing (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (Z : InfiniteFrame F) : ℂ := ∏ w : InfinitePlace F, (fromCols (L.map w.embedding) (Z w)).det
def subspaceStabiliser (Γ : Subgroup (GL BlockIndex₅ F)) (W : Submodule F (BlockIndex₅ → F)) : Subgroup Γ where
  carrier := {γ | ∀ v, γ.1.val *ᵥ v ∈ W ↔ v ∈ W}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb v => by
    have : (a * b).1.val *ᵥ v = a.1.val *ᵥ (b.1.val *ᵥ v) := by simp
    rw [this, ha, hb]
  inv_mem' := fun {a} ha v => by
    have : a.1.val *ᵥ ((a⁻¹).1.val *ᵥ v) = v := by simp [← Units.val_mul]
    rw [← ha, this]
def poincareEisensteinSeries (Γ : Subgroup (GL BlockIndex₅ F)) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (k : ℕ) (Z : InfiniteFrame F) : ℂ :=
  ∑' q : Γ ⧸ subspaceStabiliser Γ (spanL L), ((planeFramePairing (q.out.1.val * L) Z) ^ k)⁻¹
def IsWt (k : ℕ) : Prop := Even k ∧ 2 * (2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r < k
def InDom (ζ : PlacewiseMatrix F) : Prop := ∀ w, (-(ζ w + (ζ w)ᴴ)).PosDef
abbrev BIx (c : Fin IwahoriModel.Rank.r) : Type := {i : Fin IwahoriModel.Rank.r // c < i}
abbrev BoundaryCoordinates (F : Type) [Field F] [NumberField F] (c : Fin IwahoriModel.Rank.r) : Type :=
  InfinitePlace F → Matrix (BIx c) (BIx c) ℂ
abbrev CuspBoundaryDatum (F : Type) [Field F] [NumberField F] : Type := Σ c : Fin IwahoriModel.Rank.r, BoundaryCoordinates F c
def InBoundaryDomain {F : Type} [Field F] [NumberField F] {c : Fin IwahoriModel.Rank.r} (z : BoundaryCoordinates F c) : Prop :=
  ∀ w, (-(z w + (z w)ᴴ)).PosDef
def initialProjector (c : Fin IwahoriModel.Rank.r) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ := diagonal fun i => if i ≤ c then 1 else 0
structure IsStandardBoundarySequence (ζ : ℕ → PlacewiseMatrix F) (δ : CuspBoundaryDatum F) : Prop where
  dom : ∀ m, InDom (ζ m)
  neg : InBoundaryDomain δ.2
  lim : ∀ w (i j : BIx δ.1), Tendsto (fun m => ζ m w i.1 j.1) atTop (𝓝 (δ.2 w i j))
  bdd : ∃ C : ℝ, ∀ m w i j, ‖(ζ m w - (ζ m w)ᴴ) i j‖ ≤ C ∧ (δ.1 < i ∨ δ.1 < j → ‖ζ m w i j‖ ≤ C)
  top : ∀ (w) (R : ℝ), ∀ᶠ m in atTop, (-(ζ m w + (ζ m w)ᴴ) - (R : ℂ) • initialProjector δ.1).PosDef
def standardIsotropicSubspace (F : Type) [Field F] (c : Fin IwahoriModel.Rank.r) : Submodule F (BlockIndex₅ → F) :=
  Submodule.span F {v | ∃ i, i ≤ c ∧ v = Pi.single (Sum.inl i) 1}
def cuspSubspace (g : GL BlockIndex₅ F) (c : Fin IwahoriModel.Rank.r) : Submodule F (BlockIndex₅ → F) := (standardIsotropicSubspace F c).map g.val.mulVecLin
def wtW (c : Fin IwahoriModel.Rank.r) : BlockIndex₅ → ℤ
  | Sum.inl i => if i ≤ c then 1 else 0
  | Sum.inr i => if i ≤ c then -1 else 0
structure IsSieg (Γ : Subgroup (GL BlockIndex₅ F)) (G₀ : Finset (GL BlockIndex₅ F)) (𝔖 : Set (PlacewiseMatrix F)) : Prop where
  uni : ∀ g ∈ G₀, IsUni g
  dom : ∀ ζ ∈ 𝔖, InDom ζ
  cov : ∀ Z, IsNeg Z → ∃ γ ∈ Γ, ∃ g ∈ G₀, ∃ ζ ∈ 𝔖, ∃ h, placeDetProduct h ≠ 0 ∧ actF γ.val Z = changeFrame₂ (actF g.val (standardFrame ζ)) h
  sub : ∀ ζ : ℕ → PlacewiseMatrix F, (∀ m, ζ m ∈ 𝔖) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ((∃ ζ₀, InDom ζ₀ ∧ Tendsto (ζ ∘ φ) atTop (𝓝 ζ₀)) ∨ ∃ δ, IsStandardBoundarySequence (ζ ∘ φ) δ)
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def complexFrameAction (M : InfinitePlace F → Matrix BlockIndex₅ BlockIndex₅ ℂ) (Z : InfiniteFrame F) : InfiniteFrame F := fun w => M w * Z w
def placewiseUnipotent (E : Matrix BlockIndex₅ BlockIndex₅ F) (s : ℂ) : InfinitePlace F → Matrix BlockIndex₅ BlockIndex₅ ℂ :=
  fun w => 1 + s • E.map w.embedding
def HasLatticeModerateGrowth (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) (k : ℕ) (f : InfiniteFrame F → ℂ) : Prop :=
  ∃ C c : ℝ, ∀ Z, IsNeg Z → ∀ H : ℝ, 1 ≤ H → (∀ v ∈ Λ, v ≠ 0 → 1 ≤ H * nrmF Z v) →
    ‖f Z‖ ^ 2 * petF Z ^ k ≤ C * H ^ c
def IsMon (E : Matrix BlockIndex₅ BlockIndex₅ F) : Prop :=
  E ≠ 0 ∧ E * E = 0 ∧ ∀ s : ℂ, 0 ≤ s.im → ∀ Z, IsNeg Z → IsNeg (complexFrameAction (placewiseUnipotent E s) Z)
def VanishesAlongUnipotents (Γ : Subgroup (GL BlockIndex₅ F)) (k : ℕ) (f : InfiniteFrame F → ℂ) : Prop :=
  ∀ E : Matrix BlockIndex₅ BlockIndex₅ F, IsMon E → (∃ γ ∈ Γ, γ.val = 1 + E) → ∀ Z, IsNeg Z →
    Tendsto (fun y : ℝ => ‖f (complexFrameAction (placewiseUnipotent E (y * Complex.I)) Z)‖ ^ 2 * petF (complexFrameAction (placewiseUnipotent E (y * Complex.I)) Z) ^ k)
      atTop (𝓝 0)
def cuspLeviMatrix (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T : ℕ) : Matrix BlockIndex₅ BlockIndex₅ F :=
  g.val * diagonal (fun i => (T : F) ^ wtW one i) * g⁻¹.val
structure IsArc (Zf : ℂ → InfiniteFrame F) (c : ℝ) (T : Matrix BlockIndex₅ BlockIndex₅ F) : Prop where
  hol : DifferentiableOn ℂ Zf {u | c < u.im}
  neg : ∀ u, c < u.im → IsNeg (Zf u)
  mon : ∀ u, c < u.im → ∃ h, placeDetProduct h ≠ 0 ∧ Zf (u + 1) = changeFrame₂ (actF T (Zf u)) h

def TSiegA (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∃ G₀ 𝔖, IsSieg Γ G₀ 𝔖
def EisensteinModerateGrowth (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  TSiegA F → ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ L, IsSemi L → ∀ k, IsWt k →
    IsUnitaryModularForm Γ k (poincareEisensteinSeries Γ L k) ∧ HasLatticeModerateGrowth Λ k (poincareEisensteinSeries Γ L k)
def StandardSequenceLimits (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ L, IsSemi L → ∀ k, IsWt k → ∀ g : GL BlockIndex₅ F, IsUni g →
    ∃ ℓ : CuspBoundaryDatum F → ℂ, (∀ ζ δ, IsStandardBoundarySequence ζ δ → Tendsto (fun m => poincareEisensteinSeries Γ L k (actF g.val (standardFrame (ζ m)))) atTop (𝓝 (ℓ δ))) ∧
      ∀ δ, ℓ δ ≠ 0 → ∃ γ ∈ Γ, cuspSubspace g δ.1 ≤ planeRadical (γ.val * L)
def BoundaryNonvanishing (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ g : GL BlockIndex₅ F, IsUni g → ∀ δ : CuspBoundaryDatum F,
    InBoundaryDomain δ.2 →
    ∃ L, IsSemi L ∧ planeRadical L = cuspSubspace g δ.1 ∧ ∃ k₀, ∀ k, k₀ ≤ k → IsWt k → ∀ ζ, IsStandardBoundarySequence ζ δ →
      ¬ Tendsto (fun m => poincareEisensteinSeries Γ L k (actF g.val (standardFrame (ζ m)))) atTop (𝓝 0)
def InteriorNonvanishingSeparation (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ Z, IsNeg Z →
    (∃ L, IsSemi L ∧ ∃ k₀, ∀ k, k₀ ≤ k → IsWt k → poincareEisensteinSeries Γ L k Z ≠ 0) ∧
    ∀ Z', IsNeg Z' → (¬ ∃ γ ∈ Γ, ∃ h, placeDetProduct h ≠ 0 ∧ Z' = changeFrame₂ (actF γ.val Z) h) →
      ∃ L L', IsSemi L ∧ IsSemi L' ∧ ∃ k₀, ∀ k, k₀ ≤ k → IsWt k →
        poincareEisensteinSeries Γ L k Z * poincareEisensteinSeries Γ L' k Z' ≠ poincareEisensteinSeries Γ L k Z' * poincareEisensteinSeries Γ L' k Z
def BasePointFreeBound (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  TSiegA F → ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n →
    ∃ (N K : ℕ) (L : Fin N → Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (k : Fin N → ℕ) (c : ℝ), 0 < c ∧ (∀ j, IsSemi (L j)) ∧
      (∀ j, IsWt (k j) ∧ k j ∣ K) ∧ ∀ Z, IsNeg Z →
        c ≤ ∑ j, ‖poincareEisensteinSeries Γ (L j) (k j) Z‖ ^ (2 * (K / k j)) * petF Z ^ K
def FreeProperlyDiscontinuousAction (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n →
    (∀ γ ∈ Γ, ∀ Z, IsNeg Z → ∀ h, actF γ.val Z = changeFrame₂ Z h → γ = 1) ∧
    ∀ Z, IsNeg Z → ∃ U ∈ 𝓝 Z, ∀ γ ∈ Γ, ∀ Z' ∈ U, IsNeg Z' → ∀ Z'' ∈ U, ∀ h, actF γ.val Z' = changeFrame₂ Z'' h → γ = 1
def THtInf (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ (Z : ℕ → InfiniteFrame F) (v : ℕ → BlockIndex₅ → F),
    (∀ m, IsNeg (Z m)) → (∀ m, v m ∈ Λ ∧ v m ≠ 0) → Tendsto (fun m => nrmF (Z m) (v m)) atTop (𝓝 0) →
    ¬ ∃ (γ : ℕ → Γ) (h : ℕ → PlacewiseMatrix F) (Z₀ : InfiniteFrame F), IsNeg Z₀ ∧ (∀ m, placeDetProduct (h m) ≠ 0) ∧
      Tendsto (fun m => changeFrame₂ (actF (γ m).1.val (Z m)) (h m)) atTop (𝓝 Z₀)
def TStdShort (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) (ζ : ℕ → PlacewiseMatrix F) δ, Λ.FG → IsStandardBoundarySequence ζ δ →
    (∀ v ∈ standardIsotropicSubspace F δ.1, Tendsto (fun m => nrmF (standardFrame (ζ m)) v) atTop (𝓝 0)) ∧
    ∃ c > 0, ∀ᶠ m in atTop, ∀ v ∈ Λ, v ∉ standardIsotropicSubspace F δ.1 → c ≤ nrmF (standardFrame (ζ m)) v
def TStdStab (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (ζ : ℕ → PlacewiseMatrix F) δ, IsStandardBoundarySequence ζ δ →
    (∀ p : GL BlockIndex₅ F, IsUni p → (∀ v, p.val *ᵥ v ∈ standardIsotropicSubspace F δ.1 ↔ v ∈ standardIsotropicSubspace F δ.1) →
      ∃ (ζ' : ℕ → PlacewiseMatrix F) (δ' : CuspBoundaryDatum F) (h : ℕ → PlacewiseMatrix F), IsStandardBoundarySequence ζ' δ' ∧ δ'.1 = δ.1 ∧ (∀ m, placeDetProduct (h m) ≠ 0) ∧
        ∀ m, actF p.val (standardFrame (ζ m)) = changeFrame₂ (standardFrame (ζ' m)) (h m)) ∧
    ∀ (t : ℕ → ℝ) (a b : ℝ), 0 < a → (∀ m, a ≤ t m ∧ t m ≤ b) →
      ∃ (ζ' : ℕ → PlacewiseMatrix F) (h : ℕ → PlacewiseMatrix F), IsStandardBoundarySequence ζ' δ ∧ (∀ m, placeDetProduct (h m) ≠ 0) ∧
        ∀ m, complexFrameAction (fun _ => diagonal fun i => ((t m : ℂ) ^ wtW δ.1 i)) (standardFrame (ζ m)) = changeFrame₂ (standardFrame (ζ' m)) (h m)
def DiscMajorantPolynomialGrowth (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∃ N : ℕ, ∀ (Zf : ℂ → InfiniteFrame F) (c : ℝ), DifferentiableOn ℂ Zf {u | c < u.im} → (∀ u, c < u.im → IsNeg (Zf u)) →
    ∀ u₀ : ℂ, c + 1 ≤ u₀.im → ∃ C > 0, ∀ u : ℂ, u₀.im ≤ u.im → |u.re - u₀.re| ≤ 1 → ∀ v : BlockIndex₅ → F,
      C⁻¹ * (u.im - c) ^ (-(N : ℤ)) * nrmF (Zf u₀) v ≤ nrmF (Zf u) v ∧
        nrmF (Zf u) v ≤ C * (u.im - c) ^ N * nrmF (Zf u₀) v
def DiscMonodromyDichotomy (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ (Zf : ℂ → InfiniteFrame F) (c : ℝ) (γ : Γ),
    IsArc Zf c γ.1.val →
    (γ = 1 → ∃ (Z₀ : InfiniteFrame F) (h : ℂ → PlacewiseMatrix F), IsNeg Z₀ ∧ (∀ u, placeDetProduct (h u) ≠ 0) ∧
      Tendsto (fun u => changeFrame₂ (Zf u) (h u)) (Filter.comap Complex.im atTop) (𝓝 Z₀)) ∧
    (γ ≠ 1 → IsMon (γ.1.val - 1) ∧ ∀ u : ℂ, c + 1 ≤ u.im → ∀ w (v : BlockIndex₅ → ℂ),
      majorantNormSq (Zf u w) ((γ.1.val - 1).map w.embedding *ᵥ v) ≤ (C₀ / (u.im - c)) ^ 2 * majorantNormSq (Zf u w) v)
def TDecay : Prop := ∀ (ψ : ℂ → ℂ) (Y M : ℝ), 0 < Y → (∀ w, ψ (w + 1) = ψ w) →
  DifferentiableOn ℂ ψ {w | -Y < w.im} → ContinuousOn ψ {w | -Y ≤ w.im} → (∀ w, w.im = -Y → ‖ψ w‖ ≤ M) →
  Tendsto ψ (Filter.comap Complex.im atTop) (𝓝 0) →
  ∀ w, -Y ≤ w.im → ‖ψ w‖ ≤ M * Real.exp (-2 * Real.pi * (w.im + Y))
def TDecArc (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∃ c₁ > 0, ∀ k f, IsUnitaryModularForm Γ k f → HasLatticeModerateGrowth Λ k f → VanishesAlongUnipotents Γ k f →
    ∀ (Zf : ℂ → InfiniteFrame F) (c : ℝ) (γ : Γ), IsArc Zf c γ.1.val → γ ≠ 1 →
    ∀ (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T : ℕ), IsUni g → 1 ≤ T →
      (∀ v, (γ.1.val - 1) *ᵥ v ∈ cuspSubspace g one) →
      ∃ C c' y₀ : ℝ, ∀ u : ℂ, y₀ ≤ u.im → |u.re| ≤ 1 →
        ‖f (actF (cuspLeviMatrix g one T) (Zf u))‖ ^ 2 * petF (Zf u) ^ k ≤
          C * u.im ^ c' * Real.exp (-c₁ * (T : ℝ) ^ 2 * u.im)
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def HasBoundaryValuesVariant (f : InfiniteFrame F → ℂ) : Prop := ∀ g : GL BlockIndex₅ F, IsUni g → ∃ v : CuspBoundaryDatum F → ℂ,
  (∀ c, DifferentiableOn ℂ (fun z : BoundaryCoordinates F c => v ⟨c, z⟩) {z | InBoundaryDomain z}) ∧
  ∀ ζ δ, IsStandardBoundarySequence ζ δ → Tendsto (fun m => f (actF g.val (standardFrame (ζ m)))) atTop (𝓝 (v δ))
def IsCuspR (f : InfiniteFrame F → ℂ) : Prop := ∀ g : GL BlockIndex₅ F, IsUni g →
  ∀ ζ δ, IsStandardBoundarySequence ζ δ → Tendsto (fun m => f (actF g.val (standardFrame (ζ m)))) atTop (𝓝 0)
def NoLimR (Γ : Subgroup (GL BlockIndex₅ F)) (Z : ℕ → InfiniteFrame F) : Prop := ∀ (Z₀ : InfiniteFrame F) (φ : ℕ → ℕ) (γ : ℕ → GL BlockIndex₅ F)
  (h : ℕ → PlacewiseMatrix F), IsNeg Z₀ → StrictMono φ → (∀ m, γ m ∈ Γ) → (∀ m, placeDetProduct (h m) ≠ 0) →
  ¬ Tendsto (fun m => changeFrame₂ (actF (γ m).val (Z (φ m))) (h m)) atTop (𝓝 Z₀)
structure NonvanishingFormFamily (Γ : Subgroup (GL BlockIndex₅ F)) (k : ℕ) {M : ℕ} (f : Fin M → InfiniteFrame F → ℂ) : Prop where
  mf : ∀ i, IsUnitaryModularForm Γ k (f i)
  mod : ∃ Λ : Submodule (𝓞 F) (BlockIndex₅ → F), Λ.FG ∧ Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤ ∧ ∀ i, HasLatticeModerateGrowth Λ k (f i)
  bv : ∀ i, HasBoundaryValuesVariant (f i)
  int : ∀ Z, IsNeg Z → ∃ i, f i Z ≠ 0
  boundary₂ : ∀ g : GL BlockIndex₅ F, IsUni g → ∀ ζ δ, IsStandardBoundarySequence ζ δ →
    ∃ i, ¬ Tendsto (fun m => f i (actF g.val (standardFrame (ζ m)))) atTop (𝓝 0)
  low : ∃ c : ℝ, 0 < c ∧ ∀ Z, IsNeg Z → ∃ i, c ≤ ‖f i Z‖ ^ 2 * petF Z ^ k
def formFamilySup {M : ℕ} (f : Fin M → InfiniteFrame F → ℂ) (Z : InfiniteFrame F) : ℝ := ⨆ i, ‖f i Z‖
def SeriesBoundaryValues (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ L, IsSemi L → ∀ k, IsWt k →
    HasBoundaryValuesVariant (poincareEisensteinSeries Γ L k) ∧ ∀ g : GL BlockIndex₅ F, IsUni g → ∀ ζ δ, IsStandardBoundarySequence ζ δ →
      ¬ Tendsto (fun m => poincareEisensteinSeries Γ L k (actF g.val (standardFrame (ζ m)))) atTop (𝓝 0) →
      ∃ γ ∈ Γ, (cuspSubspace g δ.1).map γ.val.mulVecLin ≤ planeRadical L
def TStd (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  (∀ ζ : PlacewiseMatrix F, InDom ζ → ∀ g : GL BlockIndex₅ F, IsUni g → IsNeg (actF g.val (standardFrame ζ))) ∧
  (∀ (Z : InfiniteFrame F) (g : GL BlockIndex₅ F), IsUni g → IsNeg Z → IsNeg (actF g.val Z)) ∧
  (∀ (Z : InfiniteFrame F) (h : PlacewiseMatrix F), placeDetProduct h ≠ 0 → IsNeg Z → IsNeg (changeFrame₂ Z h)) ∧
  (∀ (g g' : GL BlockIndex₅ F) ζ δ, IsUni g → IsUni g' → IsStandardBoundarySequence ζ δ → cuspSubspace g' δ.1 = cuspSubspace g δ.1 →
    ∃ (ζ' : ℕ → PlacewiseMatrix F) (δ' : CuspBoundaryDatum F) (h : ℕ → PlacewiseMatrix F), δ'.1 = δ.1 ∧ IsStandardBoundarySequence ζ' δ' ∧
      ∀ m, placeDetProduct (h m) ≠ 0 ∧ actF g.val (standardFrame (ζ m)) = changeFrame₂ (actF g'.val (standardFrame (ζ' m))) (h m)) ∧
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n (g : GL BlockIndex₅ F) ζ δ, Arith Γ Λ n → IsUni g → IsStandardBoundarySequence ζ δ →
    NoLimR Γ fun m => actF g.val (standardFrame (ζ m))
def TNz (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ g : GL BlockIndex₅ F, IsUni g →
  ∀ ζ δ, IsStandardBoundarySequence ζ δ → ∃ L k₀, IsSemi L ∧ planeRadical L = cuspSubspace g δ.1 ∧ ∀ k, k₀ ≤ k → IsWt k →
    ¬ Tendsto (fun m => poincareEisensteinSeries Γ L k (actF g.val (standardFrame (ζ m)))) atTop (𝓝 0)
def ExistsSeriesProductFamily (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  TSiegA F → ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ K₀ : ℕ, 0 < K₀ →
    ∃ (M K : ℕ) (L : Fin M → Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (k : Fin M → ℕ), 0 < K ∧ K₀ ∣ K ∧ (∀ i, IsSemi (L i) ∧ IsWt (k i) ∧ k i ∣ K) ∧
      NonvanishingFormFamily Γ K fun i Z => poincareEisensteinSeries Γ (L i) (k i) Z ^ (K / k i)
def TArc (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  TSiegA F → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (Γ Γ' : Subgroup (GL BlockIndex₅ F)) Λ n Λ' n',
  Arith Γ Λ n → Arith Γ' Λ' n' → Γ' ≤ Γ → ∀ (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T : ℕ) (p N : ℝ), IsUni g → 0 < T → 0 < p →
  N * p < c₀ * T ^ 2 → ∀ (k e m M : ℕ) (s : Fin M → InfiniteFrame F → ℂ) (f : InfiniteFrame F → ℂ) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F),
  NonvanishingFormFamily Γ k s → IsUnitaryModularForm Γ (k * e) f → IsCuspR f → (∃ C : ℝ, ∀ Z, IsNeg Z → ‖f Z‖ ≤ C * formFamilySup s Z ^ e) →
  (∀ γ ∈ Γ', ∀ Z, IsNeg Z → f (actF (cuspLeviMatrix g one T) (actF γ.val Z)) = f (actF (cuspLeviMatrix g one T) Z)) →
  IsSemi L → planeRadical L = cuspSubspace g one → IsWt (k * m) →
  ∀ (Z : ℂ → InfiniteFrame F) (γ : GL BlockIndex₅ F) (x : ℕ → ℂ) (ε B : ℝ), DifferentiableOn ℂ Z {v | 0 < v.im} →
  (∀ v : ℂ, 0 < v.im → IsNeg (Z v)) → γ ∈ Γ →
  (∀ v : ℂ, 0 < v.im → ∃ h, placeDetProduct h ≠ 0 ∧ Z (v + p) = changeFrame₂ (actF γ.val (Z v)) h) →
  (∀ i, 0 < (x i).im ∧ |(x i).re| ≤ B) → Tendsto (fun i => (x i).im) atTop atTop → NoLimR Γ (fun i => Z (x i)) →
  0 < ε → (∀ i, ε * formFamilySup s (Z (x i)) ^ m ≤ ‖poincareEisensteinSeries Γ' L (k * m) (Z (x i))‖) →
  ∃ C : ℝ, ∀ i, ‖f (actF (cuspLeviMatrix g one T) (Z (x i)))‖ ≤ C * Real.exp (-N * (x i).im) * formFamilySup s (Z (x i)) ^ e
def WittIsotropicSubspaceIsCusp (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (one : Fin IwahoriModel.Rank.r) (W : Submodule F (BlockIndex₅ → F)), Module.finrank F W = one.val + 1 →
    (∀ v ∈ W, ∀ v' ∈ W, (fun i => cmConjugation F (v i)) ⬝ᵥ (Sfm F *ᵥ v') = 0) → ∃ g : GL BlockIndex₅ F, IsUni g ∧ cuspSubspace g one = W
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def gdet (Z : InfiniteFrame F) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) : ℝ :=
  ∏ w : InfinitePlace F, ((L.map w.embedding)ᴴ * majorantMatrix (Z w) * L.map w.embedding).det.re
def TermGramDeterminantBound (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ Z : InfiniteFrame F, IsNeg Z → ∀ L, IsSemi L → c * gdet Z L * petF Z ≤ ‖planeFramePairing L Z‖ ^ 2
def EpsteinOrbitSummability (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ L, IsSemi L → ∀ k, IsWt k → ∀ Z₀ : InfiniteFrame F, IsNeg Z₀ →
    (∀ q : Γ ⧸ subspaceStabiliser Γ (spanL L), 0 < gdet Z₀ (q.out.1.val * L)) ∧
    Summable fun q : Γ ⧸ subspaceStabiliser Γ (spanL L) => (gdet Z₀ (q.out.1.val * L) ^ (k / 2))⁻¹
def GramDeterminantMonotonicity (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Z₀ Z : InfiniteFrame F) (ρ : ℝ), IsNeg Z₀ → IsNeg Z → 1 ≤ ρ → (∀ w v, majorantNormSq (Z₀ w) v ≤ ρ * majorantNormSq (Z w) v) →
    ∀ L, IsSemi L → gdet Z₀ L ≤ ρ ^ (IwahoriModel.Rank.r * Fintype.card (InfinitePlace F)) * gdet Z L
def TermDominationOnRegion (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ c C : ℝ, 0 < c → ∃ κ : ℝ, 0 < κ ∧ ∀ ζ : PlacewiseMatrix F, InDom ζ →
    (∀ w, (-(ζ w + (ζ w)ᴴ) - (c : ℂ) • 1).PosSemidef ∧ ∀ i j, ‖(ζ w - (ζ w)ᴴ) i j‖ ≤ C) →
    ∀ L, IsSemi L → κ * ‖planeFramePairing L (standardFrame fun _ => -1)‖ ≤ ‖planeFramePairing L (standardFrame ζ)‖
def SeriesTermInvariance (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ L, IsSemi L → ∀ k, IsWt k →
    (∀ γ : Γ, ∀ s ∈ subspaceStabiliser Γ (spanL L), ∀ Z, planeFramePairing ((γ * s).1.val * L) Z ^ k = planeFramePairing (γ.1.val * L) Z ^ k) ∧
    ∀ γ ∈ Γ, ∀ (M : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) Z, planeFramePairing (γ.val * M) (actF γ.val Z) = planeFramePairing M Z
def TDecArcU (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∃ c₁ > 0, ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ k f, IsUnitaryModularForm Γ k f → HasLatticeModerateGrowth Λ k f → VanishesAlongUnipotents Γ k f →
    ∀ (Zf : ℂ → InfiniteFrame F) (c : ℝ) (γ : Γ), IsArc Zf c γ.1.val → γ ≠ 1 →
    ∀ (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T : ℕ), IsUni g → 1 ≤ T →
      (∀ v, (γ.1.val - 1) *ᵥ v ∈ cuspSubspace g one) →
      ∃ C c' y₀ : ℝ, ∀ u : ℂ, y₀ ≤ u.im → |u.re| ≤ 1 →
        ‖f (actF (cuspLeviMatrix g one T) (Zf u))‖ ^ 2 * petF (Zf u) ^ k ≤
          C * u.im ^ c' * Real.exp (-c₁ * (T : ℝ) ^ 2 * u.im)
def TDiscS (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Zf : ℂ → InfiniteFrame F) (c : ℝ), DifferentiableOn ℂ Zf {u | c < u.im} → (∀ u, c < u.im → IsNeg (Zf u)) →
    ∀ u₀ : ℂ, c < u₀.im → ∃ C > 0, ∀ u : ℂ, u₀.im ≤ u.im → |u.re - u₀.re| ≤ 1 → ∀ w v,
      C⁻¹ * (u.im - c)⁻¹ * majorantNormSq (Zf u₀ w) v ≤ majorantNormSq (Zf u w) v ∧ majorantNormSq (Zf u w) v ≤ C * (u.im - c) * majorantNormSq (Zf u₀ w) v
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace LatticeGramDeterminant

abbrev M2 : Type := Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ

theorem re_nonneg_of_accretive {R : M2} (h : (R + Rᴴ).PosSemidef) (u : Fin IwahoriModel.Rank.r → ℂ) :
    0 ≤ (star u ⬝ᵥ (R *ᵥ u)).re := by
  have h1 : 0 ≤ (star u ⬝ᵥ ((R + Rᴴ) *ᵥ u)).re := h.re_dotProduct_nonneg u
  have h2 : (star u ⬝ᵥ (Rᴴ *ᵥ u)).re = (star u ⬝ᵥ (R *ᵥ u)).re := by
    have e : star u ⬝ᵥ (Rᴴ *ᵥ u) = star (star u ⬝ᵥ (R *ᵥ u)) := by
      rw [dotProduct_mulVec, ← star_mulVec, star_dotProduct]
    rw [e]
    simp
  rw [add_mulVec, dotProduct_add, Complex.add_re, h2] at h1
  linarith

theorem det_one_add_vec (x y : Fin IwahoriModel.Rank.r → ℂ) : (1 + vecMulVec x y : M2).det = 1 + y ⬝ᵥ x := by
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]

theorem rank_one (P Q : M2) (u : Fin IwahoriModel.Rank.r → ℂ) (h : (Pᴴ * Q + Qᴴ * P).PosSemidef) :
    ‖P.det‖ ≤ ‖(P + vecMulVec u (star u) * Q).det‖ := by
  by_cases h0 : P.det = 0
  · simp [h0]
  have hu : IsUnit P.det := isUnit_iff_ne_zero.2 h0
  obtain ⟨R, hR⟩ : ∃ R, R = Q * P⁻¹ := ⟨_, rfl⟩
  have hPi : P⁻¹ * P = 1 := nonsing_inv_mul _ hu
  have hPi' : P * P⁻¹ = 1 := mul_nonsing_inv _ hu
  have hacc : (R + Rᴴ).PosSemidef := by
    have := h.conjTranspose_mul_mul_same P⁻¹
    have e : (P⁻¹)ᴴ * (Pᴴ * Q + Qᴴ * P) * P⁻¹ = R + Rᴴ := by
      have hc : (P⁻¹)ᴴ * Pᴴ = 1 := by rw [← conjTranspose_mul, hPi', conjTranspose_one]
      rw [hR, conjTranspose_mul, Matrix.mul_add, Matrix.add_mul]
      congr 1
      · rw [← Matrix.mul_assoc (P⁻¹)ᴴ, hc, Matrix.one_mul]
      · rw [Matrix.mul_assoc, Matrix.mul_assoc, hPi', Matrix.mul_one]
    rwa [e] at this
  have e : P + vecMulVec u (star u) * Q = (1 + vecMulVec u (star u ᵥ* R)) * P := by
    have hq : R * P = Q := by rw [hR, Matrix.mul_assoc, hPi, Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.one_mul, vecMulVec_mul, vecMulVec_mul, vecMul_vecMul, hq]
  rw [e, det_mul, det_one_add_vec, norm_mul, ← dotProduct_mulVec]
  have h1 : 1 ≤ ‖1 + star u ⬝ᵥ (R *ᵥ u)‖ := by
    have := re_nonneg_of_accretive hacc u
    have h2 := Complex.abs_re_le_norm (1 + star u ⬝ᵥ (R *ᵥ u))
    rw [Complex.add_re, Complex.one_re] at h2
    linarith [le_abs_self (1 + (star u ⬝ᵥ (R *ᵥ u)).re)]
  nlinarith [norm_nonneg P.det]

theorem herm_step (P Q : M2) (u : Fin IwahoriModel.Rank.r → ℂ) (h : (Pᴴ * Q + Qᴴ * P).PosSemidef) :
    ((P + vecMulVec u (star u) * Q)ᴴ * Q + Qᴴ * (P + vecMulVec u (star u) * Q)).PosSemidef := by
  have hU : (vecMulVec u (star u))ᴴ = vecMulVec u (star u) :=
    (posSemidef_vecMulVec_self_star u).1
  have hp := (posSemidef_vecMulVec_self_star u).conjTranspose_mul_mul_same Q
  have e : (P + vecMulVec u (star u) * Q)ᴴ * Q + Qᴴ * (P + vecMulVec u (star u) * Q) =
      (Pᴴ * Q + Qᴴ * P) + (Qᴴ * vecMulVec u (star u) * Q + Qᴴ * vecMulVec u (star u) * Q) := by
    rw [conjTranspose_add, conjTranspose_mul, hU, Matrix.add_mul, Matrix.mul_add,
      ← Matrix.mul_assoc Qᴴ (vecMulVec u (star u)) Q]
    abel
  rw [e]
  exact h.add (hp.add hp)

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem exists_factor_of_posSemidef {D : M2} (hD : D.PosSemidef) : ∃ B : M2, D = Bᴴ * B := by
  obtain ⟨B, h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
  exact ⟨B, h⟩

theorem sum_step (P Q : M2) (h : (Pᴴ * Q + Qᴴ * P).PosSemidef) (s : Finset (Fin IwahoriModel.Rank.r))
    (u : Fin IwahoriModel.Rank.r → Fin IwahoriModel.Rank.r → ℂ) :
    ((P + (∑ k ∈ s, vecMulVec (u k) (star (u k))) * Q)ᴴ * Q +
        Qᴴ * (P + (∑ k ∈ s, vecMulVec (u k) (star (u k))) * Q)).PosSemidef ∧
      ‖P.det‖ ≤ ‖(P + (∑ k ∈ s, vecMulVec (u k) (star (u k))) * Q).det‖ := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have e : P + (vecMulVec (u a) (star (u a)) + ∑ k ∈ s, vecMulVec (u k) (star (u k))) * Q =
        (P + (∑ k ∈ s, vecMulVec (u k) (star (u k))) * Q) + vecMulVec (u a) (star (u a)) * Q := by
      rw [Matrix.add_mul]
      abel
    rw [e]
    exact ⟨herm_step _ Q _ ih.1, ih.2.trans (rank_one _ Q _ ih.1)⟩

theorem det_mono_acc (P Q D : M2) (h : (Pᴴ * Q + Qᴴ * P).PosSemidef) (hD : D.PosSemidef) :
    ‖P.det‖ ≤ ‖(P + D * Q).det‖ := by
  obtain ⟨B, rfl⟩ := exists_factor_of_posSemidef hD
  let u : Fin IwahoriModel.Rank.r → Fin IwahoriModel.Rank.r → ℂ := fun k i => star (B k i)
  have e : Bᴴ * B = ∑ k, vecMulVec (u k) (star (u k)) := by
    ext i j
    simp [u, Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply, conjTranspose_apply]
  rw [e]
  exact (sum_step P Q h Finset.univ u).2

theorem star_mul_vec (A B : M2) (v : Fin IwahoriModel.Rank.r → ℂ) :
    star v ⬝ᵥ ((Aᴴ * B) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

theorem re_star_dot (x : Fin IwahoriModel.Rank.r → ℂ) : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
  simp [dotProduct, Complex.re_sum, Complex.sq_norm, Complex.normSq_apply]

theorem entry_bound {R : M2} {c : ℝ} (hc : 0 < c)
    (h : (R + Rᴴ - (c : ℂ) • (Rᴴ * R)).PosSemidef) (i j : Fin IwahoriModel.Rank.r) : ‖R i j‖ ≤ 2 / c := by
  have hd := (Complex.nonneg_iff.mp (h.diag_nonneg (i := j))).1
  have hs : ((Rᴴ * R) j j).re = ∑ i, ‖R i j‖ ^ 2 := by
    simp [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, Complex.sq_norm,
      Complex.normSq_apply]
  have e : ((R + Rᴴ - (c : ℂ) • (Rᴴ * R)) j j).re = 2 * (R j j).re - c * ∑ i, ‖R i j‖ ^ 2 := by
    rw [← hs]
    simp [conjTranspose_apply]
    ring
  have hd' : 0 ≤ 2 * (R j j).re - c * ∑ i, ‖R i j‖ ^ 2 := by
    have h0 : (0 : ℂ).re ≤ ((R + Rᴴ - (c : ℂ) • (Rᴴ * R)) j j).re := hd
    rw [e] at h0
    simpa using h0
  have hN : ∀ i, ‖R i j‖ ^ 2 ≤ ∑ i, ‖R i j‖ ^ 2 := fun i =>
    Finset.single_le_sum (f := fun i => ‖R i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  have hre : (R j j).re ≤ ‖R j j‖ := Complex.re_le_norm _
  have hp0 := norm_nonneg (R j j)
  have h2c : 0 < 2 / c := by positivity
  have hcc : c * (2 / c) = 2 := by field_simp
  have hS : c * ∑ i, ‖R i j‖ ^ 2 ≤ 2 * ‖R j j‖ := by linarith
  have hp : ‖R j j‖ ≤ 2 / c := by
    by_contra hcon
    push Not at hcon
    have h1 : c * ‖R j j‖ ^ 2 ≤ 2 * ‖R j j‖ := by nlinarith [hN j]
    have h3 : 2 < c * ‖R j j‖ := by nlinarith
    nlinarith
  have hfin : ‖R i j‖ ^ 2 ≤ (2 / c) ^ 2 := by
    have h1 : c * ∑ i, ‖R i j‖ ^ 2 ≤ c * (2 / c * (2 / c)) := by
      have : c * (2 / c * (2 / c)) = 2 * (2 / c) := by rw [← mul_assoc, hcc]
      rw [this]
      linarith
    have h2 := le_of_mul_le_mul_left h1 hc
    nlinarith [hN i]
  exact (sq_le_sq₀ (norm_nonneg _) h2c.le).1 hfin

theorem det_one_add_le (T : M2) (τ : ℝ) (hT : ∀ i j, ‖T i j‖ ≤ τ) :
    ‖(1 + T).det‖ ≤ (IwahoriModel.Rank.r.factorial : ℝ) * (1 + τ) ^ IwahoriModel.Rank.r := by
  have hE : ∀ a b, ‖(1 + T : M2) a b‖ ≤ 1 + τ := fun a b => by
    have h1 : ‖(1 : M2) a b‖ ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    exact (norm_add_le _ _).trans (add_le_add h1 (hT a b))
  rw [det_apply]
  calc _ ≤ ∑ σ : Equiv.Perm (Fin IwahoriModel.Rank.r),
        ‖Equiv.Perm.sign σ • ∏ i, (1 + T : M2) (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin IwahoriModel.Rank.r), (1 + τ) ^ IwahoriModel.Rank.r := Finset.sum_le_sum fun σ _ => ?_
    _ = _ := by simp [Finset.card_univ, Fintype.card_perm]
  have hp : ‖∏ i, (1 + T : M2) (σ i) i‖ ≤ (1 + τ) ^ IwahoriModel.Rank.r := by
    rw [norm_prod]
    calc _ ≤ ∏ _i : Fin IwahoriModel.Rank.r, (1 + τ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hE _ _
      _ = _ := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · simpa using hp
  · simpa [Units.smul_def] using hp

theorem cmp_bdd {c t : ℝ} (hc : 0 < c) (M b E₁ : M2)
    (hG : (Mᴴ * b + bᴴ * M - (c : ℂ) • (bᴴ * b)).PosSemidef) (ht : ∀ i j, ‖E₁ i j‖ ≤ t) :
    ‖(M + E₁ * b).det‖ ≤
      ((IwahoriModel.Rank.r.factorial : ℝ) * (1 + 2 * IwahoriModel.Rank.r * t / c) ^ IwahoriModel.Rank.r) * ‖M.det‖ := by
  have ht0 : 0 ≤ t := (norm_nonneg _).trans (ht ⟨0, IwahoriModel.Rank.pos⟩ ⟨0, IwahoriModel.Rank.pos⟩)
  by_cases h0 : M.det = 0
  · obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 h0
    have hbv : b *ᵥ v = 0 := by
      have h1 := hG.re_dotProduct_nonneg v
      rw [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
        star_mul_vec, star_mul_vec, star_mul_vec, hMv] at h1
      simp only [star_zero, zero_dotProduct, dotProduct_zero, add_zero, zero_sub] at h1
      have e := re_star_dot (b *ᵥ v)
      generalize b *ᵥ v = x at h1 e ⊢
      have h2 : 0 ≤ -(c * ∑ i, ‖x i‖ ^ 2) := by
        simp only [smul_eq_mul, map_neg, RCLike.re_to_complex, Complex.re_ofReal_mul, e] at h1
        exact h1
      have h3 : ∑ i, ‖x i‖ ^ 2 ≤ 0 := by
        by_contra hcon
        push Not at hcon
        nlinarith
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1
        (le_antisymm h3 (Finset.sum_nonneg fun i _ => by positivity))
      ext i
      simpa using h4 i (Finset.mem_univ i)
    have hz : (M + E₁ * b) *ᵥ v = 0 := by
      rw [add_mulVec, ← mulVec_mulVec, hMv, hbv]
      simp
    have hd : (M + E₁ * b).det = 0 := exists_mulVec_eq_zero_iff.1 ⟨v, hv, hz⟩
    simp [hd, h0]
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 h0
  obtain ⟨R, hR⟩ : ∃ R, R = b * M⁻¹ := ⟨_, rfl⟩
  have hMi : M⁻¹ * M = 1 := nonsing_inv_mul _ hu
  have hMi' : M * M⁻¹ = 1 := mul_nonsing_inv _ hu
  have hc' : (M⁻¹)ᴴ * Mᴴ = 1 := by rw [← conjTranspose_mul, hMi', conjTranspose_one]
  have hRG : (R + Rᴴ - (c : ℂ) • (Rᴴ * R)).PosSemidef := by
    have h1 := hG.conjTranspose_mul_mul_same M⁻¹
    have e : (M⁻¹)ᴴ * (Mᴴ * b + bᴴ * M - (c : ℂ) • (bᴴ * b)) * M⁻¹ = R + Rᴴ - (c : ℂ) • (Rᴴ * R) := by
      have e1 : (M⁻¹)ᴴ * (Mᴴ * b) * M⁻¹ = R := by
        rw [← Matrix.mul_assoc (M⁻¹)ᴴ, hc', Matrix.one_mul, hR]
      have e2 : (M⁻¹)ᴴ * (bᴴ * M) * M⁻¹ = Rᴴ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hMi', Matrix.mul_one, hR, conjTranspose_mul]
      have e3 : (M⁻¹)ᴴ * (bᴴ * b) * M⁻¹ = Rᴴ * R := by
        rw [hR, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, e1, e2,
        Matrix.mul_smul, Matrix.smul_mul, e3]
    rwa [e] at h1
  have hRb := entry_bound hc hRG
  have hT : ∀ i j, ‖(E₁ * R) i j‖ ≤ 2 * IwahoriModel.Rank.r * t / c := by
    intro i j
    rw [Matrix.mul_apply]
    calc _ ≤ ∑ k : Fin IwahoriModel.Rank.r, ‖E₁ i k * R k j‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin IwahoriModel.Rank.r, t * (2 / c) := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]
          exact mul_le_mul (ht _ _) (hRb _ _) (norm_nonneg _) ht0
      _ = 2 * IwahoriModel.Rank.r * t / c := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have e : M + E₁ * b = (1 + E₁ * R) * M := by
    have hq : R * M = b := by rw [hR, Matrix.mul_assoc, hMi, Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hq]
  rw [e, det_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (det_one_add_le _ _ hT) (norm_nonneg _)

end LatticeGramDeterminant
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace LatticeGramDeterminant

def placeComparisonConst (c C : ℝ) : ℝ :=
  (IwahoriModel.Rank.r.factorial : ℝ) * (1 + 2 * IwahoriModel.Rank.r * (|C| / 2 + 1 + c / 2) / c) ^ IwahoriModel.Rank.r

theorem placeComparisonConst_pos (c C : ℝ) (hc : 0 < c) : 0 < placeComparisonConst c C := by
  have h0 : 0 < (IwahoriModel.Rank.r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h1 : 0 ≤ 2 * (IwahoriModel.Rank.r : ℝ) * (|C| / 2 + 1 + c / 2) / c := by positivity
  unfold placeComparisonConst
  positivity

theorem place_bd {c C : ℝ} (hc : 0 < c) (a b ζ : M2) (hH : (aᴴ * b + bᴴ * a).PosSemidef)
    (hY : (-(ζ + ζᴴ) - (c : ℂ) • 1).PosSemidef) (hX : ∀ i j, ‖(ζ - ζᴴ) i j‖ ≤ C) :
    ‖(a + b).det‖ ≤ placeComparisonConst c C * ‖(a - ζ * b).det‖ := by
  obtain ⟨E, hE⟩ : ∃ E : M2, E = (1 / 2 : ℂ) • (ζ - ζᴴ) - ((c / 2 : ℝ) : ℂ) • 1 := ⟨_, rfl⟩
  have hEE : Eᴴ + E = -((c : ℂ) • 1) := by
    ext i j
    have s1 : star (1 / 2 : ℂ) = 1 / 2 := by simp
    have s2 : star (((c / 2 : ℝ)) : ℂ) = ((c / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
    have s3 : star ((1 : M2) j i) = (1 : M2) i j := by rw [← conjTranspose_apply, conjTranspose_one]
    rw [hE]
    simp only [Matrix.add_apply, conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.neg_apply, smul_eq_mul, star_sub, star_mul', star_star, s1, s2, s3]
    push_cast
    ring
  obtain ⟨M, hM⟩ : ∃ M, M = a - E * b := ⟨_, rfl⟩
  have hMG : Mᴴ * b + bᴴ * M - (c : ℂ) • (bᴴ * b) = aᴴ * b + bᴴ * a := by
    have h1 : bᴴ * Eᴴ * b + bᴴ * E * b = -((c : ℂ) • (bᴴ * b)) := by
      rw [← Matrix.add_mul, ← Matrix.mul_add, hEE]
      simp
    have h2 : (c : ℂ) • (bᴴ * b) = -(bᴴ * Eᴴ * b + bᴴ * E * b) := by rw [h1, neg_neg]
    rw [hM, conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub, h2,
      ← Matrix.mul_assoc bᴴ E b]
    abel
  have hMH : (Mᴴ * b + bᴴ * M).PosSemidef := by
    have e : Mᴴ * b + bᴴ * M = (aᴴ * b + bᴴ * a) + (c : ℂ) • (bᴴ * b) := by rw [← hMG]; abel
    rw [e]
    exact hH.add ((posSemidef_conjTranspose_mul_self b).smul (by exact_mod_cast hc.le))
  have hD : ((1 / 2 : ℂ) • (-(ζ + ζᴴ) - (c : ℂ) • 1)).PosSemidef :=
    hY.smul (by
      have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e]
      exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hstep := det_mono_acc M b _ hMH hD
  have e1 : M + ((1 / 2 : ℂ) • (-(ζ + ζᴴ) - (c : ℂ) • 1)) * b = a - ζ * b := by
    have : (1 / 2 : ℂ) • (-(ζ + ζᴴ) - (c : ℂ) • 1) = E - ζ := by
      ext i j
      rw [hE]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply,
        smul_eq_mul]
      push_cast
      ring
    rw [this, hM, Matrix.sub_mul]
    abel
  rw [e1] at hstep
  have ht : ∀ i j, ‖(E + 1) i j‖ ≤ |C| / 2 + 1 + c / 2 := by
    intro i j
    have e2 : (E + 1) i j = (1 / 2 : ℂ) * (ζ - ζᴴ) i j + (1 - ((c / 2 : ℝ) : ℂ)) * (1 : M2) i j := by
      rw [hE]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have h1 : ‖(1 : M2) i j‖ ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    have h2 : ‖(1 - ((c / 2 : ℝ) : ℂ))‖ ≤ 1 + c / 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [h3]
    have h4 := (hX i j).trans (le_abs_self C)
    have h5 : ‖(1 - ((c / 2 : ℝ) : ℂ))‖ * ‖(1 : M2) i j‖ ≤ (1 + c / 2) * 1 :=
      mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    linarith
  have hcmp := cmp_bdd hc M b (E + 1) (by rw [hMG]; exact hH) ht
  have e3 : M + (E + 1) * b = a + b := by
    rw [hM, Matrix.add_mul, Matrix.one_mul]
    abel
  rw [e3] at hcmp
  refine hcmp.trans ?_
  exact mul_le_mul_of_nonneg_left hstep (placeComparisonConst_pos c C hc).le

theorem pair_std (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (ζ : M2) :
    (fromCols L (fromRows ζ 1)).det = (L.toRows₁ - ζ * L.toRows₂).det := by
  have : fromCols L (fromRows ζ 1) = fromBlocks L.toRows₁ ζ L.toRows₂ 1 := by
    ext (i | i) (j | j) <;> simp [toRows₁, toRows₂]
  rw [this, det_fromBlocks_one₂₂]

theorem gram_rows (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) :
    Lᴴ * Sfm ℂ * L = (L.toRows₁)ᴴ * L.toRows₂ + (L.toRows₂)ᴴ * L.toRows₁ := by
  have hS : Sfm ℂ * L = fromRows L.toRows₂ L.toRows₁ := by
    ext (i | i) j <;> simp [Sfm, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, toRows₁, toRows₂]
  rw [Matrix.mul_assoc, hS]
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, toRows₁, toRows₂, conjTranspose_apply]

end LatticeGramDeterminant

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem term_domination : TermDominationOnRegion F := by
  intro c C hc
  have hK := LatticeGramDeterminant.placeComparisonConst_pos c C hc
  refine ⟨(LatticeGramDeterminant.placeComparisonConst c C ^ Fintype.card (InfinitePlace F))⁻¹, by positivity, fun ζ _ hz L hL => ?_⟩
  simp only [planeFramePairing, norm_prod]
  rw [inv_mul_le_iff₀ (by positivity)]
  have key : ∀ w : InfinitePlace F, ‖(fromCols (L.map w.embedding) (standardFrame (fun _ => -1) w)).det‖ ≤
      LatticeGramDeterminant.placeComparisonConst c C * ‖(fromCols (L.map w.embedding) (standardFrame ζ w)).det‖ := by
    intro w
    have hG := hL.2 w
    rw [LatticeGramDeterminant.gram_rows] at hG
    have := LatticeGramDeterminant.place_bd hc _ _ (ζ w) hG (hz w).1 (hz w).2
    show ‖(fromCols (L.map w.embedding) (fromRows (-1) 1)).det‖ ≤
      LatticeGramDeterminant.placeComparisonConst c C * ‖(fromCols (L.map w.embedding) (fromRows (ζ w) 1)).det‖
    rw [LatticeGramDeterminant.pair_std, LatticeGramDeterminant.pair_std]
    simpa [sub_eq_add_neg] using this
  calc _ ≤ ∏ w : InfinitePlace F, LatticeGramDeterminant.placeComparisonConst c C * ‖(fromCols (L.map w.embedding) (standardFrame ζ w)).det‖ :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => key w
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps.StabiliserUnitReal
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem fromCols_chg (A B : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (h : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    fromCols A (B * h) = fromCols A B * fromBlocks 1 0 0 h := by
  rw [fromCols_mul_fromBlocks]; simp

theorem fromCols_rmul (A B : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (a : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    fromCols (A * a) B = fromCols A B * fromBlocks a 0 0 1 := by
  rw [fromCols_mul_fromBlocks]; simp

theorem planeFramePairing_changeFrame (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (Z : InfiniteFrame F) (h : PlacewiseMatrix F) :
    planeFramePairing L (changeFrame₂ Z h) = placeDetProduct h * planeFramePairing L Z := by
  simp only [planeFramePairing, placeDetProduct, changeFrame₂, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [fromCols_chg, det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, mul_comm]

theorem det_map_emb (w : InfinitePlace F) {m : Type} [Fintype m] [DecidableEq m] (a : Matrix m m F) :
    (a.map w.embedding).det = w.embedding a.det := by
  rw [RingHom.map_det]; rfl

def embeddingProduct (x : F) : ℂ := ∏ w : InfinitePlace F, w.embedding x

theorem planeFramePairing_mul_right (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (a : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) (Z : InfiniteFrame F) :
    planeFramePairing (L * a) Z = embeddingProduct a.det * planeFramePairing L Z := by
  simp only [planeFramePairing, embeddingProduct, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Matrix.map_mul, fromCols_rmul, det_mul, det_fromBlocks_zero₂₁, det_one, mul_one, mul_comm,
    det_map_emb]

theorem fromCols_lmul (g : Matrix BlockIndex₅ BlockIndex₅ ℂ) (A B : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) :
    fromCols (g * A) (g * B) = g * fromCols A B := by
  ext i (j | j) <;> simp [mul_apply, fromCols]

theorem planeFramePairing_act (g : Matrix BlockIndex₅ BlockIndex₅ F) (M : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (Z : InfiniteFrame F) :
    planeFramePairing (g * M) (actF g Z) = embeddingProduct g.det * planeFramePairing M Z := by
  simp only [planeFramePairing, embeddingProduct, actF, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Matrix.map_mul, fromCols_lmul, det_mul, det_map_emb]

theorem poincareEisensteinSeries_changeFrame (Γ : Subgroup (GL BlockIndex₅ F)) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (k : ℕ) (Z : InfiniteFrame F) (h : PlacewiseMatrix F) :
    poincareEisensteinSeries Γ L k (changeFrame₂ Z h) = (placeDetProduct h ^ k)⁻¹ * poincareEisensteinSeries Γ L k Z := by
  simp only [poincareEisensteinSeries, planeFramePairing_changeFrame, mul_pow, mul_inv]
  exact tsum_mul_left

theorem poincareEisensteinSeries_homogeneous (Γ : Subgroup (GL BlockIndex₅ F)) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (k : ℕ) (Z : InfiniteFrame F) (h : PlacewiseMatrix F)
    (hh : placeDetProduct h ≠ 0) : placeDetProduct h ^ k * poincareEisensteinSeries Γ L k (changeFrame₂ Z h) = poincareEisensteinSeries Γ L k Z := by
  rw [poincareEisensteinSeries_changeFrame, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hh), one_mul]

end UnitaryCusps.StabiliserUnitReal
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.StabiliserUnitReal
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem stab_coeff {Γ : Subgroup (GL BlockIndex₅ F)} (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (s : Γ)
    (hs : s ∈ subspaceStabiliser Γ (spanL L)) : ∃ A : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F, s.1.val * L = L * A := by
  have hcol : ∀ j : Fin IwahoriModel.Rank.r, ∃ a : Fin IwahoriModel.Rank.r → F, L *ᵥ a = s.1.val *ᵥ (L *ᵥ Pi.single j 1) := by
    intro j
    have hm : s.1.val *ᵥ (L *ᵥ Pi.single j 1) ∈ spanL L := (hs _).2 ⟨Pi.single j 1, rfl⟩
    obtain ⟨a, ha⟩ := hm
    exact ⟨a, ha⟩
  choose a ha using hcol
  refine ⟨(Matrix.of fun i j => a j i), ?_⟩
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← ha j]
  congr 1
  ext i
  simp

def PUnit (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n →
    (∀ γ ∈ Γ, γ.val.det = 1) ∧ ∀ L, IsSemi L → ∀ s ∈ subspaceStabiliser Γ (spanL L), ∀ A : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F,
      s.1.val * L = L * A → ∀ k, Even k → embeddingProduct A.det ^ k = 1

theorem planeFramePairing_pow_mul_stabiliser {Γ : Subgroup (GL BlockIndex₅ F)} {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} {k : ℕ}
    (hS : ∀ s ∈ subspaceStabiliser Γ (spanL L), ∀ A : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F, s.1.val * L = L * A → embeddingProduct A.det ^ k = 1)
    (x s : Γ) (hs : s ∈ subspaceStabiliser Γ (spanL L)) (Z : InfiniteFrame F) :
    planeFramePairing ((x * s).1.val * L) Z ^ k = planeFramePairing (x.1.val * L) Z ^ k := by
  obtain ⟨A, hA⟩ := stab_coeff L s hs
  have e : (x * s).1.val * L = x.1.val * L * A := by
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, hA, Matrix.mul_assoc]
  rw [e, planeFramePairing_mul_right, mul_pow, hS s hs A hA, one_mul]

theorem poincareEisensteinSeries_invariant {Γ : Subgroup (GL BlockIndex₅ F)} {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} {k : ℕ}
    (hD : ∀ γ ∈ Γ, γ.val.det = 1)
    (hS : ∀ s ∈ subspaceStabiliser Γ (spanL L), ∀ A : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F, s.1.val * L = L * A → embeddingProduct A.det ^ k = 1)
    (g : Γ) (Z : InfiniteFrame F) : poincareEisensteinSeries Γ L k (actF g.1.val Z) = poincareEisensteinSeries Γ L k Z := by
  have h1 : ∀ q : Γ ⧸ subspaceStabiliser Γ (spanL L),
      planeFramePairing (q.out.1.val * L) (actF g.1.val Z) ^ k = planeFramePairing ((Quotient.out (g⁻¹ • q : Γ ⧸ subspaceStabiliser Γ (spanL L))).1.val * L) Z ^ k := by
    intro q
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (subspaceStabiliser Γ (spanL L)) (g⁻¹ * q.out)
    have e1 : g⁻¹ • q = (QuotientGroup.mk (g⁻¹ * q.out) : Γ ⧸ subspaceStabiliser Γ (spanL L)) := by
      rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
    rw [e1, hs, planeFramePairing_pow_mul_stabiliser hS _ _ s.2]
    have e2 : g.1.val * ((g⁻¹ * q.out).1.val * L) = q.out.1.val * L := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc,
        mul_inv_cancel, one_mul]
    rw [← e2, planeFramePairing_act, hD g.1 g.2]
    simp only [embeddingProduct, map_one, Finset.prod_const_one, one_mul]
  have key := Equiv.tsum_eq (MulAction.toPerm (α := Γ) (β := Γ ⧸ subspaceStabiliser Γ (spanL L)) g⁻¹)
    (fun q => ((planeFramePairing ((Quotient.out q).1.val * L) Z) ^ k)⁻¹)
  simp only [MulAction.toPerm_apply] at key
  unfold poincareEisensteinSeries
  rw [← key]
  exact tsum_congr fun q => by rw [h1 q]

end UnitaryCusps.StabiliserUnitReal
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology Metric
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.StabiliserUnitReal
variable [IwahoriModel.Rank]
open UniformisedCompactification.EisensteinHermitianForm (hol_tsum')
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def SeriesLocalSummableBound (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ L, IsSemi L → ∀ k, IsWt k →
    ∀ Z : InfiniteFrame F, IsNeg Z → ∃ U ∈ 𝓝 Z, ∃ u : Γ ⧸ subspaceStabiliser Γ (spanL L) → ℝ, Summable u ∧
      ∀ q : Γ ⧸ subspaceStabiliser Γ (spanL L), ∀ Z' ∈ U,
        planeFramePairing (q.out.1.val * L) Z' ≠ 0 ∧ ‖((planeFramePairing (q.out.1.val * L) Z') ^ k)⁻¹‖ ≤ u q

def PGrowth (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  TSiegA F → ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ L, IsSemi L → ∀ k, IsWt k →
    ∃ C c : ℝ, ∀ Z, IsNeg Z → ∀ H : ℝ, 1 ≤ H → (∀ v ∈ Λ, v ≠ 0 → 1 ≤ H * nrmF Z v) →
      (∑' q : Γ ⧸ subspaceStabiliser Γ (spanL L), ‖((planeFramePairing (q.out.1.val * L) Z) ^ k)⁻¹‖) ^ 2 * petF Z ^ k ≤ C * H ^ c

section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem entry_diff (w : InfinitePlace F) (i : BlockIndex₅) (j : Fin IwahoriModel.Rank.r) :
    Differentiable ℂ fun Z : InfiniteFrame F => Z w i j := by
  have h1 : Differentiable ℂ fun Z : InfiniteFrame F => (Z w : BlockIndex₅ → Fin IwahoriModel.Rank.r → ℂ) := differentiable_apply w
  have h2 : Differentiable ℂ fun x : BlockIndex₅ → Fin IwahoriModel.Rank.r → ℂ => x i j := by fun_prop
  exact h2.comp h1

theorem differentiable_planeFramePairing (M : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) : Differentiable ℂ (planeFramePairing M) := by
  have he : ∀ (w : InfinitePlace F) (i : BlockIndex₅) (j : Fin IwahoriModel.Rank.r ⊕ Fin IwahoriModel.Rank.r),
      Differentiable ℂ fun Z : InfiniteFrame F => fromCols (M.map w.embedding) (Z w) i j := by
    intro w i j
    rcases j with j | j
    · simp only [fromCols_apply_inl]; exact differentiable_const _
    · simp only [fromCols_apply_inr]; exact entry_diff w i j
  unfold planeFramePairing
  simp only [Matrix.det_apply]
  fun_prop

theorem eis_hol {Γ : Subgroup (GL BlockIndex₅ F)} {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} {k : ℕ}
    (hC : ∀ Z : InfiniteFrame F, IsNeg Z → ∃ U ∈ 𝓝 Z, ∃ u : Γ ⧸ subspaceStabiliser Γ (spanL L) → ℝ,
      Summable u ∧ ∀ q : Γ ⧸ subspaceStabiliser Γ (spanL L), ∀ Z' ∈ U,
        planeFramePairing (q.out.1.val * L) Z' ≠ 0 ∧ ‖((planeFramePairing (q.out.1.val * L) Z') ^ k)⁻¹‖ ≤ u q) :
    DifferentiableOn ℂ (poincareEisensteinSeries Γ L k) {Z | IsNeg Z} := by
  refine hol_tsum' (fun (q : Γ ⧸ subspaceStabiliser Γ (spanL L)) (Z : InfiniteFrame F) => ((planeFramePairing (q.out.1.val * L) Z) ^ k)⁻¹)
    {Z | IsNeg Z} ?_
  intro Z hZ
  obtain ⟨U, hU, u, hu, hb⟩ := hC Z hZ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨r, hr, u, hu, fun q x hx => ⟨?_, (hb q x (hball hx)).2⟩⟩
  exact ((differentiable_planeFramePairing _).differentiableAt.pow k).inv (pow_ne_zero _ (hb q x (hball hx)).1)

end

theorem eisensteinModerateGrowth_of_unit (hU : PUnit F) (hC : SeriesLocalSummableBound F) (hG : PGrowth F) : EisensteinModerateGrowth F := by
  intro hS Γ Λ n hA L hL k hk
  obtain ⟨hD, hSt⟩ := hU Γ Λ n hA
  have hS' := fun s hs A hA' => hSt L hL s hs A hA' k hk.1
  have hC' := hC Γ Λ n hA L hL k hk
  refine ⟨⟨eis_hol hC', fun Z h _ hh => poincareEisensteinSeries_homogeneous Γ L k Z h hh, fun γ hγ Z _ => poincareEisensteinSeries_invariant hD hS' ⟨γ, hγ⟩ Z⟩, ?_⟩
  obtain ⟨C, c, hCc⟩ := hG hS Γ Λ n hA L hL k hk
  refine ⟨C, c, fun Z hZ H hH hv => ?_⟩
  obtain ⟨U, hU', u, hu, hb⟩ := hC' Z hZ
  have hsum : Summable fun q : Γ ⧸ subspaceStabiliser Γ (spanL L) => ‖((planeFramePairing (q.out.1.val * L) Z) ^ k)⁻¹‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => (hb q Z (mem_of_mem_nhds hU')).2) hu
  have h1 : ‖poincareEisensteinSeries Γ L k Z‖ ≤ ∑' q : Γ ⧸ subspaceStabiliser Γ (spanL L), ‖((planeFramePairing (q.out.1.val * L) Z) ^ k)⁻¹‖ :=
    norm_tsum_le_tsum_norm hsum
  have hp : 0 ≤ petF Z ^ k := hk.1.pow_nonneg _
  calc ‖poincareEisensteinSeries Γ L k Z‖ ^ 2 * petF Z ^ k
      ≤ (∑' q : Γ ⧸ subspaceStabiliser Γ (spanL L), ‖((planeFramePairing (q.out.1.val * L) Z) ^ k)⁻¹‖) ^ 2 * petF Z ^ k := by
        gcongr
    _ ≤ C * H ^ c := hCc Z hZ H hH hv

end UnitaryCusps.StabiliserUnitReal
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology Metric
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.StabiliserUnitReal
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem seriesTermInvariance_of_unit (hU : PUnit F) : SeriesTermInvariance F := by
  intro Γ Λ n hA L hL k hk
  obtain ⟨hD, hS⟩ := hU Γ Λ n hA
  refine ⟨fun γ s hs Z => planeFramePairing_pow_mul_stabiliser (fun s hs A hA' => hS L hL s hs A hA' k hk.1) γ s hs Z,
    fun γ hγ M Z => ?_⟩
  rw [planeFramePairing_act, hD γ hγ]
  simp only [embeddingProduct, map_one, Finset.prod_const_one, one_mul]

theorem poincareEisensteinSeries_invariant_of_terms {Γ : Subgroup (GL BlockIndex₅ F)} {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} {k : ℕ}
    (hP : ∀ γ ∈ Γ, ∀ (M : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) Z, planeFramePairing (γ.val * M) (actF γ.val Z) = planeFramePairing M Z)
    (hT : ∀ γ : Γ, ∀ s ∈ subspaceStabiliser Γ (spanL L), ∀ Z, planeFramePairing ((γ * s).1.val * L) Z ^ k = planeFramePairing (γ.1.val * L) Z ^ k)
    (g : Γ) (Z : InfiniteFrame F) : poincareEisensteinSeries Γ L k (actF g.1.val Z) = poincareEisensteinSeries Γ L k Z := by
  have h1 : ∀ q : Γ ⧸ subspaceStabiliser Γ (spanL L),
      planeFramePairing (q.out.1.val * L) (actF g.1.val Z) ^ k =
        planeFramePairing ((Quotient.out (g⁻¹ • q : Γ ⧸ subspaceStabiliser Γ (spanL L))).1.val * L) Z ^ k := by
    intro q
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (subspaceStabiliser Γ (spanL L)) (g⁻¹ * q.out)
    have e1 : g⁻¹ • q = (QuotientGroup.mk (g⁻¹ * q.out) : Γ ⧸ subspaceStabiliser Γ (spanL L)) := by
      rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
    rw [e1, hs, hT _ _ s.2]
    have e2 : g.1.val * ((g⁻¹ * q.out).1.val * L) = q.out.1.val * L := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc,
        mul_inv_cancel, one_mul]
    rw [← e2, hP g.1 g.2]
  have key := Equiv.tsum_eq (MulAction.toPerm (α := Γ) (β := Γ ⧸ subspaceStabiliser Γ (spanL L)) g⁻¹)
    (fun q => ((planeFramePairing ((Quotient.out q).1.val * L) Z) ^ k)⁻¹)
  simp only [MulAction.toPerm_apply] at key
  unfold poincareEisensteinSeries
  rw [← key]
  exact tsum_congr fun q => by rw [h1 q]

theorem eisensteinModerateGrowth_of_termInvariance (hE : SeriesTermInvariance F) (hC : SeriesLocalSummableBound F) (hG : PGrowth F) : EisensteinModerateGrowth F := by
  intro hS Γ Λ n hA L hL k hk
  obtain ⟨hT, hP⟩ := hE Γ Λ n hA L hL k hk
  have hC' := hC Γ Λ n hA L hL k hk
  refine ⟨⟨eis_hol hC', fun Z h _ hh => poincareEisensteinSeries_homogeneous Γ L k Z h hh,
    fun γ hγ Z _ => poincareEisensteinSeries_invariant_of_terms hP hT ⟨γ, hγ⟩ Z⟩, ?_⟩
  obtain ⟨C, c, hCc⟩ := hG hS Γ Λ n hA L hL k hk
  refine ⟨C, c, fun Z hZ H hH hv => ?_⟩
  obtain ⟨U, hU', u, hu, hb⟩ := hC' Z hZ
  have hsum : Summable fun q : Γ ⧸ subspaceStabiliser Γ (spanL L) => ‖((planeFramePairing (q.out.1.val * L) Z) ^ k)⁻¹‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => (hb q Z (mem_of_mem_nhds hU')).2) hu
  have h1 : ‖poincareEisensteinSeries Γ L k Z‖ ≤ ∑' q : Γ ⧸ subspaceStabiliser Γ (spanL L), ‖((planeFramePairing (q.out.1.val * L) Z) ^ k)⁻¹‖ :=
    norm_tsum_le_tsum_norm hsum
  have hp : 0 ≤ petF Z ^ k := hk.1.pow_nonneg _
  calc ‖poincareEisensteinSeries Γ L k Z‖ ^ 2 * petF Z ^ k
      ≤ (∑' q : Γ ⧸ subspaceStabiliser Γ (spanL L), ‖((planeFramePairing (q.out.1.val * L) Z) ^ k)⁻¹‖) ^ 2 * petF Z ^ k := by
        gcongr
    _ ≤ C * H ^ c := hCc Z hZ H hH hv

end UnitaryCusps.StabiliserUnitReal
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.StabiliserUnitReal
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem conj_emb (w : InfinitePlace F) (x : F) : w.embedding (cmConjugation F x) = conj (w.embedding x) :=
  IsCMField.complexEmbedding_complexConj (K := F) w.embedding x

theorem eq_one_of_int (x : F) (n : ℕ) (hn : 3 ≤ n) (hi : IsIntegral ℤ ((x - 1) / n))
    (hx : ∀ w : InfinitePlace F, ‖w.embedding x‖ = 1) : x = 1 := by
  by_contra hne
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hy : (x - 1) / n ≠ 0 := div_ne_zero (sub_ne_zero.2 hne) hn0
  let a : 𝓞 F := ⟨(x - 1) / n, hi⟩
  have ha : a ≠ 0 := fun h => hy (congrArg Subtype.val h)
  have hlt : ∀ z : InfinitePlace F, z (a : F) < 1 := by
    intro z
    rw [← InfinitePlace.norm_embedding_eq]
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have e : z.embedding (a : F) = (z.embedding x - 1) / n := by
      show z.embedding ((x - 1) / n) = _
      simp [map_div₀]
    rw [e, norm_div, Complex.norm_natCast, div_lt_one (by linarith)]
    calc ‖z.embedding x - 1‖ ≤ ‖z.embedding x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hx z, norm_one]; norm_num
      _ < n := by linarith
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact absurd (InfinitePlace.one_le_of_lt_one (w := w) ha (fun z _ => hlt z)) (not_le.2 (hlt w))

theorem splitForm_det_ne_zero : (Sfm F).det ≠ 0 := by
  have h : Sfm F * Sfm F = 1 := by
    simp [Sfm, fromBlocks_multiply, fromBlocks_one]
  intro h0
  have := congrArg Matrix.det h
  rw [det_mul, h0, zero_mul, det_one] at this
  exact zero_ne_one this

theorem norm_emb_of_conj_mul (u : F) (h : cmConjugation F u * u = 1) (w : InfinitePlace F) :
    ‖w.embedding u‖ = 1 := by
  have h1 : w.embedding u * conj (w.embedding u) = 1 := by
    rw [← conj_emb, ← map_mul, mul_comm, h, map_one]
  rw [Complex.mul_conj'] at h1
  have h2 : ‖w.embedding u‖ ^ 2 = 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg (w.embedding u)]

def LatticeDeterminantIntegrality (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n →
    (∀ γ ∈ Γ, IsIntegral ℤ ((γ.val.det - 1) / n)) ∧ ∀ L, IsSemi L → ∀ s ∈ subspaceStabiliser Γ (spanL L),
      ∀ A : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F, s.1.val * L = L * A →
        IsIntegral ℤ A.det ∧ IsIntegral ℤ A.det⁻¹ ∧ IsIntegral ℤ ((A.det - 1) / n)

theorem det_one_of {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ} (hA : Arith Γ Λ n)
    (hI : ∀ γ ∈ Γ, IsIntegral ℤ ((γ.val.det - 1) / n)) (γ : GL BlockIndex₅ F) (hγ : γ ∈ Γ) : γ.val.det = 1 := by
  have hu := congrArg Matrix.det (hA.uni γ hγ)
  have e : (γ.val.map (cmConjugation F)).det = cmConjugation F γ.val.det := by rw [RingHom.map_det]; rfl
  rw [det_mul, det_mul, det_transpose, e] at hu
  have hc : cmConjugation F γ.val.det * γ.val.det = 1 := by
    have := splitForm_det_ne_zero (F := F)
    have h2 : (cmConjugation F γ.val.det * γ.val.det) * (Sfm F).det = 1 * (Sfm F).det := by
      linear_combination hu
    exact mul_right_cancel₀ this h2
  exact eq_one_of_int _ n (by have := hA.ten; omega) (hI γ hγ) (norm_emb_of_conj_mul _ hc)

end UnitaryCusps.StabiliserUnitReal
end
end
