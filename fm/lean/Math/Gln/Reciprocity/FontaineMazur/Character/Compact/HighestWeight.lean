import Mathlib

noncomputable section

open Polynomial Matrix
open scoped ComplexOrder

namespace FontaineMazurTheory.Character.Compact

theorem exists_polynomial {s : Set ℂ} (hs : s.Finite) (f : ℂ → ℂ) : ∃ q : ℂ[X], ∀ z ∈ s, q.eval z = f z :=
  ⟨Lagrange.interpolate hs.toFinset id f, fun _ hz =>
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hs.mem_toFinset.2 hz)⟩

section Algebra

variable {A : Type} [Ring A] [Algebra ℂ A] {𝔤 : Submodule ℂ A} {P : A}

theorem aeval_diagonal {n : Type} (D : (n → ℂ) →ₐ[ℂ] A) (x : n → ℂ) (q : ℂ[X]) :
    aeval (D x) q = D fun a => q.eval (x a) := by
  rw [aeval_algHom_apply]; congr 1; ext a; simp

theorem compress_of_lower (bracket : ∀ Y ∈ 𝔤, ∀ Z ∈ 𝔤, Y * Z - Z * Y ∈ 𝔤) (idem : P * P = P)
    (h : ∀ Y ∈ 𝔤, ∃ N ∈ 𝔤, P * N = 0 ∧ ∃ c : ℂ, Y * P = N * P + c • P) {a : A}
    (ha : a ∈ Algebra.adjoin ℂ (𝔤 : Set A)) : ∃ c : ℂ, P * a * P = c • P := by
  let M := Submonoid.closure {N | N ∈ 𝔤 ∧ P * N = 0}
  let W := Submodule.span ℂ ((· * P) '' M)
  have gen {m} (hm : m ∈ M) : m * P ∈ W := Submodule.subset_span ⟨m, hm, rfl⟩
  have base : P ∈ W := by simpa using gen M.one_mem
  have span (Y : A) (V : Submodule ℂ A) (h : ∀ m ∈ M, Y * (m * P) ∈ V) : ∀ w ∈ W, Y * w ∈ V :=
    (Submodule.span_le (p := V.comap (LinearMap.mulLeft ℂ Y))).2 (Set.image_subset_iff.2 h)
  have lower {N} (hN : N ∈ 𝔤 ∧ P * N = 0) : ∀ w ∈ W, N * w ∈ W := span N W fun m hm =>
    mul_assoc N m P ▸ gen (M.mul_mem (Submonoid.subset_closure hN) hm)
  have step {m} (hm : m ∈ M) : ∀ Y ∈ 𝔤, Y * (m * P) ∈ W := by
    induction hm using Submonoid.closure_induction_left with
    | one =>
      intro Y hY
      obtain ⟨N, hN, zero, c, eq⟩ := h Y hY
      rw [one_mul, eq]
      exact add_mem (lower ⟨hN, zero⟩ P base) (W.smul_mem c base)
    | mul_left N hN m _ ih =>
      intro Y hY
      convert add_mem (lower hN _ (ih Y hY)) (ih _ (bracket Y hY N hN.1)) using 1
      noncomm_ring
  have all : ∀ w ∈ W, a * w ∈ W := by
    induction ha using Algebra.adjoin_induction with
    | mem Y hY => exact span Y W fun m hm => step hm Y hY
    | algebraMap c => exact fun w hw => Algebra.smul_def c w ▸ W.smul_mem c hw
    | add a b _ _ ha hb => exact fun w hw => (add_mul a b w).symm ▸ add_mem (ha w hw) (hb w hw)
    | mul a b _ _ ha hb => exact fun w hw => (mul_assoc a b w).symm ▸ ha _ (hb w hw)
  have := span P (ℂ ∙ P) (fun m hm => ?_) _ (all P base)
  · simpa only [Submodule.mem_span_singleton, mul_assoc, eq_comm] using this
  induction hm using Submonoid.closure_induction_left with
  | one => simp [idem]
  | mul_left N hN m _ _ => simp [← mul_assoc, hN.2]

theorem exists_lower {H Y : A} (bracket : ∀ Y ∈ 𝔤, H * Y - Y * H ∈ 𝔤) (left : H * P = 0) (right : P * H = 0)
    (hY : Y ∈ 𝔤) (q : ℂ[X]) : ∃ N ∈ 𝔤, N * P = aeval H q * (Y * P) ∧ P * N = P * Y * aeval (-H) q := by
  induction q using Polynomial.induction_on with
  | C c => exact ⟨c • Y, 𝔤.smul_mem c hY, by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add p q hp hq =>
    obtain ⟨N, hN, a, b⟩ := hp
    obtain ⟨N', hN', a', b'⟩ := hq
    exact ⟨N + N', add_mem hN hN', by simp [add_mul, mul_add, a, b, a', b']⟩
  | monomial n c ih =>
    obtain ⟨N, hN, a, b⟩ := ih
    rw [pow_succ, ← mul_assoc (C c)]
    generalize C c * X ^ n = q at a b
    refine ⟨_, bracket N hN, ?_, ?_⟩
    · rw [mul_comm q]; simp [sub_mul, mul_assoc, left, a]
    · simp [mul_sub, ← mul_assoc, right, b]

end Algebra

variable {n : Type} [Fintype n] [DecidableEq n]

theorem eq_zero_of_form {M : Matrix n n ℂ} (h : ∀ w, star w ⬝ᵥ M *ᵥ w = 0) : M = 0 := by
  refine toEuclideanLin.map_eq_zero_iff.1 ((inner_map_self_eq_zero _).1 fun w => inner_eq_zero_symm.1 ?_)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact h w.ofLp

theorem exists_face [Nonempty n] {J : Type} [Fintype J] {Y : J → Matrix n n ℂ} (hY : ∀ j, (Y j).IsHermitian) :
    ∃ (c : J → ℝ) (t : ℝ) (H : Matrix n n ℂ), H = t • 1 - ∑ j, c j • Y j ∧ H.PosSemidef ∧ (∃ v ≠ 0, H *ᵥ v = 0) ∧
      ∀ w, H *ᵥ w = 0 → ∀ j, star w ⬝ᵥ Y j *ᵥ w = c j * (star w ⬝ᵥ w) := by
  let m j (w : n → ℂ) := (star w ⬝ᵥ Y j *ᵥ w / (star w ⬝ᵥ w)).re
  have ne {w : n → ℂ} (h : w ≠ 0) : star w ⬝ᵥ w ≠ 0 := by simpa using h
  have form j w : star w ⬝ᵥ Y j *ᵥ w = m j w * (star w ⬝ᵥ w) := by
    obtain rfl | hw := eq_or_ne w 0
    · simp
    rw [← div_eq_iff (ne hw)]
    have a : (star w ⬝ᵥ Y j *ᵥ w).im = 0 := (hY j).im_star_dotProduct_mulVec_self w
    have b : (star w ⬝ᵥ w).im = 0 := (dotProduct_star_self_nonneg w).2.symm
    exact Complex.ext rfl (by simp [Complex.div_im, a, b])
  have sphere {w : n → ℂ} (h : w ∈ Metric.sphere 0 1) : w ≠ 0 := Metric.ne_of_mem_sphere h one_ne_zero
  obtain ⟨v, hv, max⟩ := (isCompact_sphere (0 : n → ℂ) 1).exists_isMaxOn (f := fun w => ∑ j, m j w ^ 2)
    ⟨1, by simp⟩ (continuousOn_finset_sum _ fun j _ => (Complex.continuous_re.comp_continuousOn
      (.div (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) fun w hw => ne (sphere hw))).pow 2)
  have le w : ∑ j, m j w ^ 2 ≤ ∑ j, m j v ^ 2 := by
    obtain rfl | hw := eq_or_ne w 0
    · exact Finset.sum_le_sum fun j _ => by simp [m, sq_nonneg]
    have scale j : m j (‖w‖⁻¹ • w) = m j w := by
      simp [m, mulVec_smul, mul_div_mul_left, hw]
    simpa [scale] using max (a := ‖w‖⁻¹ • w) (by simp [norm_smul, hw])
  let gap w := ∑ j, m j v ^ 2 - ∑ j, m j v * m j w
  have strict w : ∑ j, (m j v - m j w) ^ 2 ≤ 2 * gap w := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, gap]
    linarith [le w]
  set H : Matrix n n ℂ := (∑ j, m j v ^ 2) • 1 - ∑ j, m j v • Y j with hH
  have formH w : star w ⬝ᵥ H *ᵥ w = gap w * (star w ⬝ᵥ w) := by
    simp [hH, sub_mulVec, sum_mulVec, smul_mulVec, dotProduct_sum, form, gap, sub_mul, Finset.sum_mul, mul_assoc]
  have pos : H.PosSemidef := .of_dotProduct_mulVec_nonneg (by simp [IsHermitian, hH, conjTranspose_sum, (hY _).eq]) fun w => by
    rw [formH]
    refine mul_nonneg (Complex.zero_le_real.2 ?_) (dotProduct_star_self_nonneg w)
    linarith [strict w, show 0 ≤ ∑ j, (m j v - m j w) ^ 2 by positivity]
  refine ⟨_, _, H, hH, pos, ⟨v, sphere hv, pos.dotProduct_mulVec_zero_iff.1 (by simp [formH, gap, sq])⟩, fun w zero j => ?_⟩
  obtain rfl | hw := eq_or_ne w 0
  · simp
  have : gap w = 0 := by simpa [zero, hw] using formH w
  have := (Finset.single_le_sum (fun j _ => sq_nonneg (m j v - m j w)) (Finset.mem_univ j)).trans (this ▸ strict w)
  rw [mul_zero, sq_nonpos_iff, sub_eq_zero] at this
  rw [form, this]

theorem exists_highestWeight [Nonempty n] (𝔨 : Submodule ℝ (Matrix n n ℂ)) (skew : ∀ Z ∈ 𝔨, (Complex.I • Z).IsHermitian)
    (bracket : ∀ Y ∈ 𝔨, ∀ Z ∈ 𝔨, Y * Z - Z * Y ∈ 𝔨) :
    ∃ (D : (n → ℂ) →ₐ[ℂ] Matrix n n ℂ) (x : n → ℝ) (t : ℝ) (P : Matrix n n ℂ), P = D (fun a => if x a = 0 then 1 else 0) ∧
      (∀ y, (D y).trace = ∑ a, y a) ∧ (∃ a, x a = 0) ∧ D (fun a => Complex.I * (x a - t)) ∈ 𝔨 ∧ P * P = P ∧
      ∀ M ∈ Algebra.adjoin ℂ (𝔨 : Set (Matrix n n ℂ)), ∃ c : ℂ, P * M * P = c • P := by
  obtain ⟨N, Z, span⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian 𝔨)
  have mem j : Z j ∈ 𝔨 := span ▸ Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨c, t, H, hH, pos, ⟨v, hv, kill⟩, face⟩ := exists_face fun j => skew _ (mem j)
  obtain ⟨D, x, trace, nonneg, eq⟩ : ∃ (D : (n → ℂ) →ₐ[ℂ] Matrix n n ℂ) (x : n → ℝ),
      (∀ y, (D y).trace = ∑ a, y a ∧ (D y)ᴴ = D (star y)) ∧ (∀ a, 0 ≤ x a) ∧ H = D fun a => x a := by
    refine ⟨(Unitary.conjStarAlgAut ℂ _ pos.1.eigenvectorUnitary).toAlgEquiv.toAlgHom.comp (diagonalAlgHom ℂ),
      _, fun y => ⟨?_, ?_⟩, pos.eigenvalues_nonneg, pos.1.spectral_theorem⟩
    · simp [trace_mul_cycle _ (diagonal y)]
    · simp [star_eq_conjTranspose, mul_assoc]
  set P := D fun a => if x a = 0 then 1 else 0 with hP
  have idem : P * P = P := by rw [hP, ← map_mul]; congr 1; ext a; simp +contextual
  have left : H * P = 0 := by rw [hP, eq, ← map_mul, ← map_zero D]; congr 1; ext a; simp
  have right : P * H = 0 := by rw [← left, hP, eq, ← map_mul, mul_comm, map_mul]
  have herm : Pᴴ = P := by rw [hP, (trace _).2]; congr 1; ext a; simp
  obtain ⟨Z₀, hZ, hH⟩ : ∃ Z₀ ∈ 𝔨, H = t • 1 - Complex.I • Z₀ :=
    ⟨∑ j, c j • Z j, sum_mem fun j _ => 𝔨.smul_mem _ (mem j), by simp only [hH, Finset.smul_sum, smul_comm Complex.I]⟩
  refine ⟨D, x, t, P, hP, fun y => (trace y).1, ?_, ?_, idem, fun M hM => ?_⟩
  · by_contra! ne
    have : D (fun a => (x a : ℂ)⁻¹) * H = 1 := by rw [eq, ← map_mul, ← map_one D]; congr 1; ext a; simp [ne]
    exact hv (by rw [← one_mulVec v, ← this, ← mulVec_mulVec, kill, mulVec_zero])
  · rw [show (fun a => Complex.I * (x a - t)) = Complex.I • ((fun a => (x a : ℂ)) - (t : ℂ) • 1) by ext; simp,
      map_smul, map_sub, map_smul, ← eq, hH]
    simpa [smul_smul] using hZ
  let 𝔤 := Submodule.span ℂ (𝔨 : Set (Matrix n n ℂ))
  have bracket' : ∀ Y ∈ 𝔤, ∀ Z ∈ 𝔤, Y * Z - Z * Y ∈ 𝔤 := fun Y hY Z hZ =>
    LinearMap.BilinMap.apply_apply_mem_of_mem_span 𝔤 _ _ (LinearMap.mul ℂ _ - (LinearMap.mul ℂ _).flip)
      (fun Y hY Z hZ => Submodule.subset_span (bracket Y hY Z hZ)) Y Z hY hZ
  have compress : 𝔤 ≤ (ℂ ∙ P).comap (LinearMap.mulLeftRight ℂ (P, P)) := by
    simp only [𝔤, ← span, Submodule.span_span_of_tower, Submodule.span_le, Set.range_subset_iff]
    refine fun j => (Submodule.smul_mem_iff _ Complex.I_ne_zero).1 (Submodule.mem_span_singleton.2 ⟨c j, ?_⟩)
    refine (sub_eq_zero.1 (eq_zero_of_form fun w => ?_)).symm
    have := face (P *ᵥ w) (by rw [mulVec_mulVec, left, zero_mulVec]) j
    simp only [star_mulVec, herm, ← dotProduct_mulVec, mulVec_mulVec, idem] at this
    rw [LinearMap.mulLeftRight_apply, sub_mulVec, dotProduct_sub, mul_assoc, this, smul_mulVec]
    simp
  refine compress_of_lower bracket' idem (fun Y hY => ?_) (Algebra.adjoin_mono Submodule.subset_span hM)
  obtain ⟨q, hq⟩ := exists_polynomial ((Set.finite_range fun a => (x a : ℂ)).union (Set.finite_range fun a => -(x a : ℂ)))
    fun z => if 0 < z.re then 1 else 0
  have up : aeval H q = 1 - P := by
    rw [eq, aeval_diagonal, hP, ← map_one D, ← map_sub]; congr 1; ext a
    rw [hq _ (.inl ⟨a, rfl⟩)]
    by_cases h : x a = 0 <;> simp [h, (nonneg a).lt_iff_ne']
  have down : aeval (-H) q = 0 := by
    rw [eq, ← map_neg, aeval_diagonal, ← map_zero D]; congr 1; ext a
    simp [hq _ (.inr ⟨a, rfl⟩), nonneg a]
  obtain ⟨N, hN, a, b⟩ := exists_lower (𝔤 := 𝔤) (fun Y hY => by
    convert 𝔤.smul_mem Complex.I (bracket' Y hY Z₀ (Submodule.subset_span hZ)) using 1
    simp [hH, sub_mul, mul_sub, smul_sub]) left right hY q
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (compress hY)
  exact ⟨N, hN, by simp [b, down], s, by simp [a, up, hs, sub_mul, mul_assoc]⟩

end FontaineMazurTheory.Character.Compact
