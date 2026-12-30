import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.NarrowPolynomials.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Wick

noncomputable section
namespace AutomorphicGLn.Converse
open AutomorphicGLn.Statement MvPolynomial Finset ComplexConjugate

variable {k : Type} [Field k] [NumberField k] {F : Forms k} {K N : ℕ} {ex : Finset ℕ} {θ c D y R : ℝ}
  {w : F.Form →₀ ℝ} {b B : Poly k} {σ : F.Form}

theorem eval_conjPoly (h : F.IsRegular σ) (B : Poly k) : eval (F.seq σ) (conjPoly B) = conj (eval (F.seq σ) B) := by
  have (n : Power k) : F.seq σ (conjPower n) = conj (F.seq σ n) := by simp [Forms.seq, powerSums, h.selfDual, map_multiset_sum]
  induction B using MvPolynomial.induction_on <;> simp_all

theorem conjPoly_eq (B : Poly k) : conjPoly B = rename conjPower (map conj B) := by
  induction B using MvPolynomial.induction_on <;> simp_all

theorem IsFamily.mean_mul_conjPoly (hw : IsFamily F K N ex θ c D w) (B : Poly k) :
    mean F w (B * conjPoly B) = (∑ σ ∈ w.support, w σ * ‖eval (F.seq σ) B‖ ^ 2 : ℝ) := by
  push_cast
  exact sum_congr rfl fun σ hσ => by rw [map_mul, eval_conjPoly (hw.regular σ hσ), Complex.mul_conj']

theorem IsHecke.of_le (h : IsHecke ex y b) (le : ∀ m ∈ B.support, ∃ m' ∈ b.support, m ≤ m') (hB : ∀ m, ‖B.coeff m‖ ≤ 1) :
    IsHecke ex y B := by
  refine ⟨fun n hn => ?_, fun m hm => ?_, hB⟩
  · obtain ⟨m, hm, hn⟩ := (mem_vars_iff_mem_support n).1 hn
    obtain ⟨m', hm', le⟩ := le m hm
    exact h.avoids n ((mem_vars_iff_mem_support n).2 ⟨m', hm', Finsupp.support_mono le hn⟩)
  · obtain ⟨m', hm', le⟩ := le m hm
    obtain ⟨d, rfl⟩ := exists_add_of_le le
    linarith [h.monomialDegree_le _ hm', map_add monomialDegree m d, monomialDegree_nonneg d]

variable [IsImaginaryQuadratic k]

theorem IsHecke.isHecke_conjPoly (h : IsHecke ex y B) : IsHecke ex y (conjPoly B) := by
  classical
  have inj := (conjPower_involutive (k := k)).injective
  have key (m) (hm : m ∈ (rename conjPower (map conj B)).support) : ∃ m' ∈ B.support, Finsupp.mapDomain conjPower m' = m := by
    rwa [support_rename_of_injective inj, support_map_of_injective _ (RingHom.injective _), mem_image] at hm
  rw [conjPoly_eq]
  refine ⟨fun n hn => ?_, fun m hm => ?_, fun m => ?_⟩
  · obtain ⟨n, hn', rfl⟩ := mem_vars_rename _ _ hn
    simpa using h.avoids n (vars_map _ _ hn')
  · obtain ⟨m, hm', rfl⟩ := key m hm
    simpa [monomialDegree, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj inj] using h.monomialDegree_le m hm'
  · by_cases hm : m ∈ (rename conjPower (map conj B)).support
    · obtain ⟨m, -, rfl⟩ := key m hm
      simpa [coeff_rename_mapDomain _ inj, coeff_map] using h.coeff_le m
    · simp [notMem_support_iff.1 hm]

theorem conjPoly_normal (B : Poly k) : conjPoly (normal B) = normal (conjPoly B) := by
  have d (n : Power k) (B) : conjPoly (pderiv n B) = pderiv (conjPower n) (conjPoly B) := by
    rw [conjPoly_eq, conjPoly_eq, pderiv_rename conjPower_involutive.injective, pderiv_map]
  have e (n : Power k) : conj (drift n) = drift (conjPower n) := by
    have := bar_bar n.1
    unfold drift conjPower; split_ifs <;> first | exact map_one _ | exact map_zero _ | grind
  induction B using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h => rw [mul_comm]; simp [normal_X_mul, ← pderiv_normal, d, h, e]

theorem support_normal_le (b : Poly k) : ∀ m ∈ (normal b).support, ∃ m' ∈ b.support, m ≤ m' := by
  classical
  have step (m' : Power k →₀ ℕ) (a : ℂ) (n) (ih : ∀ m, ¬m ≤ m' → (normal (monomial m' a)).coeff m = 0) (m)
      (hm : ¬m ≤ Finsupp.single n 1 + m') : (normal (monomial (Finsupp.single n 1 + m') a)).coeff m = 0 := by
    have h : ¬m ≤ m' := fun h => hm (le_add_left h)
    rw [monomial_single_add, pow_one, normal_X_mul, ← pderiv_normal, sub_mul]
    simp only [coeff_sub, coeff_C_mul, coeff_X_mul', coeff_pderiv, ih m h,
      ih (m + _) fun h' => h (le_self_add.trans h'), ih (m - _) fun h' => hm (tsub_le_iff_left.1 h')]
    simp
  have key (a : ℂ) (s : Multiset (Power k)) : ∀ m, ¬m ≤ s.toFinsupp → (normal (monomial s.toFinsupp a)).coeff m = 0 := by
    induction s using Multiset.induction_on with
    | empty => intro m hm; simp_all [coeff_C, eq_comm]
    | cons n s ih => rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]; exact step _ a n ih
  intro m hm
  by_contra! h
  refine mem_support_iff.1 hm ?_
  rw [b.as_sum, map_sum, coeff_sum]
  exact sum_eq_zero fun m' hm' => by simpa using key (b.coeff m') m'.toMultiset m (by simpa using h m' hm')

theorem IsUnitNarrow.mean_sq_le (hb : IsUnitNarrow F K N ex θ D y b) (hw : IsFamily F K N ex θ c D w)
    (hc : 4 * K ^ 2 ≤ c) (hD : 0 ≤ D) : ∑ σ ∈ w.support, w σ * ‖eval (F.seq σ) (normal b)‖ ^ 2 ≤ 2 := by
  have le (m) : Real.exp (-c * D) * ‖(normal b).coeff m‖ ≤ 1 := by
    grw [hb.moderate, hc, ← Real.exp_add]; simp
  have h := hw.narrow y b
  have pos := Real.exp_pos (-c * D)
  generalize Real.exp (-c * D) = ε at *
  have H : IsHecke ex (y + 1 / 3) (C (ε : ℂ) * normal b) := hb.hecke.of_le
    (fun m hm => support_normal_le b m (support_smul (C_mul' (p := normal b) ▸ hm)))
    fun m => by simpa [abs_of_pos pos] using le m
  have h := h _ hb.narrow hb.hecke H.isHecke_conjPoly
  have e (B : Poly k) : mean F w (C (ε : ℂ) * B) = ε * mean F w B := by simp [mean, mul_sum, mul_left_comm]
  rw [map_mul, conjPoly_C, Complex.conj_ofReal, mul_left_comm, e, gauss_C_mul, ← mul_sub, norm_mul,
    Complex.norm_of_nonneg pos.le, mul_le_iff_le_one_right pos, hw.mean_mul_conjPoly, conjPoly_normal] at h
  have := (Complex.re_le_norm _).trans h
  rw [Complex.sub_re, Complex.ofReal_re] at this
  linarith [(Complex.re_le_norm _).trans hb.square]

omit [IsImaginaryQuadratic k] in
theorem IsFamily.mean_le_of_sq (hw : IsFamily F K N ex θ c D w) {f : F.Form → ℝ} (hR : 0 ≤ R)
    (h : ∑ σ ∈ w.support, w σ * f σ ^ 2 ≤ R ^ 2) : ∑ σ ∈ w.support, w σ * f σ ≤ R :=
  le_of_sq_le_sq ((Real.pow_arith_mean_le_arith_mean_pow_of_even _ _ _ (fun σ _ => hw.nonneg σ) hw.total even_two).trans h) hR

theorem IsNarrowOfSize.mean_le (hb : IsNarrowOfSize F K N ex θ D y R b) (hw : IsFamily F K N ex θ c D w)
    (hc : 4 * K ^ 2 ≤ c) (hD : 0 ≤ D) : ∑ σ ∈ w.support, w σ * ‖eval (F.seq σ) (normal b)‖ ≤ R * 2 := by
  obtain ⟨hR, b, hb, rfl⟩ := hb
  simp only [normal_C_mul, map_mul, eval_C, norm_mul, Complex.norm_of_nonneg hR, mul_left_comm _ R, ← mul_sum]
  gcongr
  exact hw.mean_le_of_sq zero_le_two ((hb.mean_sq_le hw hc hD).trans (by norm_num))

end AutomorphicGLn.Converse
