import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.DirichletMeans
import Gln.Reciprocity.FontaineMazur.Automorphy.Galois.Realisation

open NumberField MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.Completion

open Character Character.Euler Traces.Galois

section

variable {K F : Type} [Group K] [SheetGroup K] {law : Cover.FrobeniusLaw K} {χ : K → ℂ} {b b' : ℕ → ℕ → ℂ} [Field F] [NumberField F]

theorem Shows.congr (h : Shows law χ b) (eq : b =ᶠ[cofinite] b') : Shows law χ b' := ⟨h.1, (h.2.and eq).mono fun _ k => k.2 ▸ k.1⟩

theorem Shows.exists_mean (h : Shows law χ b) (curve : HasCurve law) : ∃ m : ℕ, m = ∫ k, χ k ∧ PrimeMean (fun p => (b p 1).re) m := by
  obtain ⟨n, -, le⟩ := h.exists_degree
  have h' : Shows law χ fun p j => if ‖b p j‖ ≤ n then b p j else 0 :=
    ⟨h.1, h.2.mono fun p e => e.mono fun k e j => by rw [← e, if_pos (le _).1]⟩
  have bound : SumsLE (fun p j => if ‖b p j‖ ≤ n then b p j else 0) n := fun p _ j _ => by
    dsimp only; split_ifs with k
    exacts [k, by simp]
  obtain ⟨m, hm, k⟩ := h'.continues curve bound
  exact ⟨m, hm, (primeMean_of_continues bound k).congr ((h'.eventually_integral.and h.eventually_integral).mono fun p e hp =>
    congrArg _ (((e.1 hp).2 1).symm.trans ((e.2 hp).2 1)))⟩

theorem Model.obeysRiemann {M : Model F law} {g Z} (h : M.Has g Z) (curve : HasCurve law) : ObeysRiemann Z :=
  let ⟨R, Z', bounded, eq⟩ := M.bounded h
  let ⟨m, _, k⟩ := (M.shows (M.congr h eq.symm)).continues curve bounded.sumsLE
  ⟨R, Z', m, bounded, eq, k⟩

theorem sum_product (Z Z' : System F) (v) : (product Z Z' v).sum = (Z v).sum * (Z' v).sum := by
  simpa [powerSum] using powerSum_product (Z := Z) (Z' := Z') 1 v 1

theorem sum_product_conjugate (Z : System F) (v) : (product Z (conjugate Z) v).sum = (‖(Z v).sum‖ ^ 2 : ℝ) := by
  rw [sum_product, conjugate, ← map_multiset_sum, Complex.mul_conj', Complex.ofReal_pow]

theorem fieldSums_baseChange (α : ℕ → Multiset ℂ) : fieldSums (baseChange F α) = sums α * fieldSums (F := F) fun _ => {1} := by
  rw [← fieldSums_product_baseChange]
  congr 1; funext v
  simpa [product] using ((baseChange F α v).bind_singleton id).symm

end

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  {σ : PadicAlgCl ℓ →+* ℂ} {w : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {α : ℕ → Multiset ℂ} (F F' : Type) [Field F] [NumberField F] [Field F'] [NumberField F']

variable (Ω) in
theorem nonempty_algebra : Nonempty (Algebra F Ω) := ⟨(IsAlgClosed.lift : F →ₐ[ℚ] Ω).toRingHom.toAlgebra⟩

variable (Ω σ) in
theorem isGaloisSystem_one [Algebra F Ω] : IsGaloisSystem (F := F) Ω σ fun _ => {1} :=
  ⟨_, _, ((isRational_one Ω σ).matches F).congr (.of_forall fun v => by simp [baseChange])⟩

variable {F} in
theorem IsGaloisSystem.obeysRiemann [Algebra F Ω] {Z : System F} (h : IsGaloisSystem Ω σ Z) : ObeysRiemann Z := by
  obtain ⟨K, _, _, law, M, χ, a, g, g', curve, -, -, hg, -⟩ := exists_model (isRational_one Ω σ) h h
  exact M.obeysRiemann hg curve

theorem IsRational.exists_shows (h : IsRational σ w τ α) :
    ∃ (K : Type) (_ : Group K) (_ : SheetGroup K) (law : Cover.FrobeniusLaw K) (χ : K → ℂ), HasCurve law ∧ Shows law χ (sums α) := by
  obtain ⟨K, _, _, law, M, χ, a, g, g', curve, hχ, -⟩ := exists_model h (isGaloisSystem_one Ω σ ℚ) (isGaloisSystem_one Ω σ ℚ)
  exact ⟨K, _, _, law, χ, curve, hχ⟩

theorem IsRational.eventually_isRegular (h : IsRational σ w τ α) : ∀ᶠ p in cofinite, p.Prime → IsRegular (sums α) p := by
  obtain ⟨K, _, _, law, χ, curve, hχ⟩ := h.exists_shows
  exact hχ.eventually_isRegular (nonempty_explicitFormula curve).some

theorem IsRational.obeysRiemann (h : IsRational σ w τ α) : ObeysRiemann (baseChange F α) := by
  obtain ⟨_⟩ := nonempty_algebra Ω F
  exact IsGaloisSystem.obeysRiemann ⟨_, _, h.matches F⟩

theorem IsRational.terms_baseChange (h : IsRational σ w τ α) {Z Z₁ : System F} (eq : Z =ᶠ[cofinite] baseChange F α)
    (eq₁ : Z₁ =ᶠ[cofinite] fun _ => {1}) : HasCompletion (fieldSums Z) ∧ HasCompletion (fieldSums Z₁) ∧
      ∀ p, p.Prime → IsRegular (sums α) p → ∀ j, terms (fieldSums Z) (point p j) = sums α p (j + 1) * terms (fieldSums Z₁) (point p j) := by
  obtain ⟨_⟩ := nonempty_algebra Ω F
  obtain ⟨K, _, _, law, M, χ, a, g, g', curve, hχ, -, hg, -⟩ := exists_model h (isGaloisSystem_one Ω σ F) (isGaloisSystem_one Ω σ F)
  obtain ⟨X⟩ := nonempty_explicitFormula curve
  have h₁ := M.shows (M.congr hg eq₁.symm)
  have h₂ := (hχ.mul (M.shows hg)).congr (b' := fieldSums Z) ((eventually_above eq).mono fun p e => by rw [fieldSums_congr e, fieldSums_baseChange])
  refine ⟨h₂.hasCompletion X, h₁.hasCompletion X, fun p hp reg j => ?_⟩
  rw [← hχ.terms_mul h₁ X hp reg, point_of_ae (h₂.terms_eq X) hp, point_of_ae ((hχ.mul h₁).terms_eq X) hp]

variable (Ω) in
private structure Embedded where
  F : Type
  [field : Field F]
  [numberField : NumberField F]
  [algebra : Algebra F Ω]

attribute [local instance] Embedded.field Embedded.numberField Embedded.algebra in
theorem IsRational.exists_mean_pos (h : IsRational σ w τ α) (ne : τ 1 ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ PrimeMean (fun p => (fieldSums (baseChange F α) p 1 * star (fieldSums (baseChange F' α) p 1)).re) m := by
  suffices ∀ G : Fin 2 → Embedded Ω, ∃ m : ℕ, 0 < m ∧
      PrimeMean (fun p => (fieldSums (baseChange (G 0).F α) p 1 * star (fieldSums (baseChange (G 1).F α) p 1)).re) m by
    obtain ⟨_⟩ := nonempty_algebra Ω F
    obtain ⟨_⟩ := nonempty_algebra Ω F'
    exact this ![⟨F⟩, ⟨F'⟩]
  intro G
  choose W T one using fun j => isGaloisSystem_one Ω σ (G j).F
  obtain ⟨K, _, _, law, χ, curve, hχ, all⟩ := exists_models h fun j (_ : Unit) => one j
  have induced (j) : ∃ u : K → ℝ, (∀ k, 0 ≤ u k) ∧ u 1 ≠ 0 ∧ Continuous u ∧ Shows law (χ * fun k => (u k : ℂ)) (fieldSums (baseChange (G j).F α)) := by
    obtain ⟨M, hM⟩ := all j
    obtain ⟨g, hg, -⟩ := hM ()
    have cont := M.continuous hg
    obtain ⟨v, hv⟩ := (M.one hg).exists
    refine ⟨fun k => ∑ i, ‖g i k‖ ^ 2, fun k => by positivity, by simp [hv, M.pos.ne'], by fun_prop, fieldSums_baseChange (F := (G j).F) α ▸ hχ.mul ?_⟩
    simpa [Complex.mul_conj'] using M.shows (M.congr (Z' := fun _ => {1}) (M.mul hg (M.conjugate hg)) (.of_forall fun v => by simp [product, conjugate]))
  choose u u0 u1 cont shows using induced
  obtain ⟨m, hm, mean⟩ := ((shows 0).mul (shows 1).star).exists_mean curve
  have χ1 : χ 1 ≠ 0 := by
    obtain ⟨p, hp, e, k⟩ := (Nat.infinite_setOf_prime.frequently_cofinite.and_eventually (hχ.eventually_integral.and h.2)).exists
    rw [← integral_law_eq law (F := fun k => χ (k ^ 0)) (a := χ 1) (e hp).1 (by simp), (e hp).2, ← k hp _ (Primes.isFrobenius_frob Ω hp)]
    simpa
  have := hχ.continuous
  refine ⟨m, Nat.cast_pos.1 ((Zeros.Spectrum.integral_sheet_pos (f := fun k => ‖χ k‖ ^ 2 * (u 0 k * u 1 k)) (by fun_prop)
    (fun k => mul_nonneg (sq_nonneg _) (mul_nonneg (u0 ..) (u0 ..))) (by simp [χ1, u1])).trans_eq (Complex.ofReal_injective ?_)), mean⟩
  rw [Complex.ofReal_natCast, hm, ← integral_complex_ofReal]
  congr 1; ext k
  simp [← Complex.mul_conj']; ring

theorem IsRational.exists_mean_sq (h : IsRational σ w τ α) : ∃ m : ℕ, PrimeMean (fun p => ‖(α p).sum‖ ^ 2) m := by
  obtain ⟨K, _, _, law, χ, curve, hχ⟩ := h.exists_shows
  obtain ⟨m, -, mean⟩ := (hχ.mul hχ.star).exists_mean curve
  exact ⟨m, by simpa [sums, Complex.sq_norm, Complex.normSq_apply] using mean⟩

theorem IsRational.isIrreducible [Algebra F Ω] (h : IsRational σ w τ α) (irr : IsIrreducibleTrace (inclusion Ω F).range (res (inclusion Ω F).range τ))
    {n : ℕ} (hn : 0 < n) {a : Place F → Fin n → ℂ} (unit : IsUnitary a) (eq : baseChange F α = ofFn a) : IsIrreducible a := by
  obtain ⟨K, _, _, law, M, χ, g, _, _, curve, -, hg, -, -, norm⟩ := exists_model h (isGaloisSystem_one Ω σ F) (isGaloisSystem_one Ω σ F)
  rw [eq] at hg
  have cont := M.continuous hg
  have le (v) : ‖∑ i, a v i‖ ≤ n := (norm_sum_le_of_le _ fun i _ => (unit v i).le).trans (by simp)
  have power (k : ℕ) : ∃ Z, M.Has ((g * star g) ^ (k + 1)) Z ∧ ∀ v, (Z v).sum = ((‖∑ i, a v i‖ ^ 2) ^ (k + 1) : ℝ) := by
    have sq := M.mul hg (M.conjugate hg)
    induction k with
    | zero => simp only [zero_add, pow_one]; exact ⟨_, sq, sum_product_conjugate _⟩
    | succ k ih =>
      obtain ⟨Z, hZ, e⟩ := ih
      exact ⟨_, M.mul hZ sq, fun v => by rw [sum_product, e, sum_product_conjugate, ← Complex.ofReal_mul]; rfl⟩
  have moment (k : ℕ) : PrimeMean (fun p => ∑ v ∈ primesAbove F {p} with residueDegree v = 1, (‖∑ i, a v i‖ ^ 2) ^ (k + 1))
      (∑ r, ∫ x, (‖g r x‖ ^ 2) ^ (k + 1)) := by
    obtain ⟨Z, hZ, e⟩ := power k
    obtain ⟨m, hm, mean⟩ := (M.shows hZ).exists_mean curve
    simp only [fieldSums_one, e, Complex.re_sum, Complex.ofReal_re] at mean
    refine Eq.subst (motive := PrimeMean _) (Complex.ofReal_injective (hm.trans ?_)) mean
    rw [← integral_finsetSum _ fun r _ => integrable_of_sheet (f := fun x => (‖g r x‖ ^ 2) ^ (k + 1)) (by fun_prop) _, ← integral_complex_ofReal]
    simp [Complex.mul_conj']
  have first := moment 0
  simp only [zero_add, pow_one, norm irr] at first
  refine ⟨(hasDirichletMean_iff (C := n ^ 2) (.of_forall fun v => by grw [abs_sq, le])).2 first, fun rare => ?_⟩
  rw [hasDirichletMean_iff (C := 1) (.of_forall fun v => by split_ifs <;> simp)] at rare
  have n1 : (1 : ℝ) ≤ n := mod_cast hn
  obtain ⟨z, z1, z2⟩ := exists_between (show ((n : ℝ) - 1 / 2) ^ 2 < n ^ 2 by linarith)
  have z0 : 0 < z := (sq_nonneg _).trans_lt z1
  let r : Fin M.d := ⟨0, M.pos⟩
  obtain ⟨v, hv⟩ := (M.one hg).exists
  have pos := Zeros.Spectrum.integral_sheet_pos (f := fun x => max (‖g r x‖ ^ 2 - z) 0) (by fun_prop) (by simp) (by simpa [hv, ofFn])
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one pos ((div_lt_one z0).2 z1)
  rw [div_pow, div_lt_iff₀ (by positivity), ← integral_mul_const] at hk
  have upper := (moment k).le ((first.const_mul ((((n : ℝ) - 1 / 2) ^ 2) ^ k)).add (rare.const_mul (((n : ℝ) ^ 2) ^ (k + 1)))) <| .of_forall fun p _ => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs with large
    · exact le_add_of_nonneg_of_le (by positivity) (by grw [le, mul_one])
    · rw [mul_zero, add_zero, pow_succ]; gcongr; exact not_lt.1 large
  rw [mul_one, mul_zero, add_zero] at upper
  refine hk.not_ge (le_trans ?_ ((Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ r)).trans upper))
  refine integral_mono (integrable_of_sheet (by fun_prop) _) (integrable_of_sheet (by fun_prop) _) fun x => ?_
  rcases le_total (‖g r x‖ ^ 2) z with c | c
  · simp only [max_eq_right (sub_nonpos.2 c), zero_mul]; positivity
  · simp only [max_eq_left (sub_nonneg.2 c), pow_succ' _ k]; gcongr; linarith

end FontaineMazurTheory.Automorphy.Completion
