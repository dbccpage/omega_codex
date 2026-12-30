import Gln.Reciprocity.FontaineMazur.Comparison.EulerFactors.Frobenius
import Gln.Reciprocity.FontaineMazur.Comparison.Ramification.Examples

open NumberField IsDedekindDomain Polynomial Matrix

namespace FontaineMazurTheory.Checks.TateTwistExamples

section Hypotheses

variable (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

noncomputable def chi : Gal(AlgebraicClosure F/F) →* ℤ_[ℓ]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure F) ℓ).comp (MulSemiringAction.toRingAut _ _)

noncomputable def tate (k : ℕ) : Gal(AlgebraicClosure F/F) →* GL (Fin 1) (PadicAlgCl ℓ) :=
  (Units.map (ArtinExamples.toMatrix ℓ).toMonoidHom).comp (chi F ℓ ^ k)⁻¹

variable {F ℓ} in
theorem chi_frob {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : (ℓ : 𝓞 F) ∉ 𝔭.asIdeal)
    {𝔓 : Ideal (𝓞 (AlgebraicClosure F))} [h𝔓 : 𝔓.IsPrime] [hover : 𝔓.LiesOver 𝔭.asIdeal]
    {σ : Gal(AlgebraicClosure F/F)} (hσ : IsArithFrobAt (𝓞 F) σ 𝔓) :
    (chi F ℓ σ).val = Ideal.absNorm 𝔭.asIdeal := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  change PadicInt.toZModPow n (cyclotomicCharacter (AlgebraicClosure F) ℓ σ.toRingEquiv).val = _
  rw [cyclotomicCharacter.toZModPow, map_natCast]
  refine (modularCyclotomicCharacter.unique _ _ σ.toRingEquiv fun t ht => ?_).symm
  have ht' := (mem_rootsOfUnity' _ _).1 ht
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ ht']
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 (AlgebraicClosure F), (x : AlgebraicClosure F) = t :=
    ⟨⟨t, IsIntegral.of_pow (pow_pos hℓ.out.pos n) (ht' ▸ isIntegral_one)⟩, rfl⟩
  rw [← hx] at ht' ⊢
  have := hσ.apply_of_pow_eq_one (ζ := x) (m := ℓ ^ n) (RingOfIntegers.ext (by simpa using ht'))
    fun h => h𝔭 (by
      rw [Nat.cast_pow] at h
      simpa [hover.over] using h𝔓.mem_of_pow_mem _ h)
  rw [← hover.over] at this
  exact congrArg (fun z : 𝓞 (AlgebraicClosure F) => (z : AlgebraicClosure F)) this

theorem hypotheses_tate (k : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ 𝔭 ∉ S, (ℓ : 𝓞 F) ∉ 𝔭.asIdeal) :
    Hypotheses (Rat.castHom _) (2 * k) (tate F ℓ k) S
      fun 𝔭 => X - C ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ k) := by
  refine ⟨?_, fun 𝔭 h𝔭 => ?_, fun 𝔭 _ n => ?_, fun 𝔭 _ e α hα => ?_⟩
  · exact (((ArtinExamples.continuous_cyc F (AlgebraicClosure F) ℓ).pow k).inv).congr fun σ => by
      simp [tate, ArtinExamples.cyc, chi]
  · obtain ⟨𝔓, σ, h𝔓, hover, hσ⟩ := exists_frob (AlgebraicClosure F) 𝔭
    have h1 := chi_frob (hS 𝔭 h𝔭) hσ
    refine (goodAt_iff _ _ _).2 ⟨𝔓, σ, h𝔓, hover, fun τ hτ => ?_, hσ, ?_⟩
    · have h2 : IsArithFrobAt (𝓞 F) (τ * σ) 𝔓 := fun x => by
        have h3 : τ • σ • x - σ • x ∈ 𝔓 := hτ _
        simpa [mul_smul] using add_mem h3 (hσ x)
      have h3 : chi F ℓ τ = 1 := by
        simpa using Units.ext ((chi_frob (hS 𝔭 h𝔭) h2).trans h1.symm)
      simp [tate, h3]
    · have h2 : (tate F ℓ k σ⁻¹).val = ArtinExamples.toMatrix ℓ ((chi F ℓ σ).val ^ k) := by
        change ArtinExamples.toMatrix ℓ ((chi F ℓ σ⁻¹ ^ k)⁻¹).val = _
        rw [map_inv, inv_pow, inv_inv, Units.val_pow_eq_pow_val]
      rw [h2, h1, ← Nat.cast_pow, map_natCast, charpoly_natCast]
      simp
  · have : (X - C ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ k) : ℚ[X]) =
        (X - C ((Ideal.absNorm 𝔭.asIdeal : ℤ) ^ k) : ℤ[X]).map (algebraMap ℤ ℚ) := by simp
    dsimp only
    rw [this, coeff_map]
    exact isIntegral_algebraMap
  · dsimp only at hα
    rw [Polynomial.map_sub, map_X, map_C, roots_X_sub_C, Multiset.mem_singleton] at hα
    simp [hα]

theorem hypotheses_artin {r : ℕ} (K : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F K] [IsGalois F K] (E : Type) [Field E] [NumberField E]
    (j : E →+* PadicAlgCl ℓ) (ρ : Gal(K/F) →* GL (Fin r) E) :
    ∃ S P, Hypotheses j 0 (((GeneralLinearGroup.map j).comp ρ).comp (AlgEquiv.restrictNormalHom K))
      S P := by
  obtain ⟨hc, hfin, -⟩ := ArtinExamples.artin K ((GeneralLinearGroup.map j).comp ρ) _ rfl
  choose 𝔓 σ h𝔓 hover hσ using exists_frob (F := F) (AlgebraicClosure F)
  have root (g : Gal(K/F)) (e : E →+* ℂ) (α : ℂ) (h : ((ρ g).val.charpoly.map e).IsRoot α) :
      α ^ Nat.card Gal(K/F) = 1 := by
    rw [← charpoly_map, ← Matrix.mem_spectrum_iff_isRoot_charpoly] at h
    have h1 := spectrum.pow_mem_pow _ (Nat.card Gal(K/F)) h
    rw [← Matrix.map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one,
      Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_map, Units.val_one, charpoly_one] at h1
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero (n := r) (by simpa using h1))
  refine ⟨(hfin.preimage (f := HeightOneSpectrum.asIdeal)
    fun v _ w _ h => HeightOneSpectrum.ext h).toFinset,
    fun 𝔭 => (ρ (AlgEquiv.restrictNormalHom K (σ 𝔭)⁻¹)).val.charpoly, hc, fun 𝔭 h𝔭 => ?_,
    fun 𝔭 _ n => ?_, fun 𝔭 _ e α hα => ?_⟩
  · exact (goodAt_iff _ _ _).2 ⟨𝔓 𝔭, σ 𝔭, h𝔓 𝔭, hover 𝔭, fun τ hτ => by_contra fun hne =>
      h𝔭 ((Set.Finite.mem_toFinset _).2 ⟨𝔓 𝔭, h𝔓 𝔭, hover 𝔭, τ, hτ, hne⟩), hσ 𝔭, charpoly_map _ _⟩
  · obtain ⟨e⟩ : Nonempty (E →+* ℂ) := inferInstance
    refine (isIntegral_algHom_iff e.toIntAlgHom e.injective).1 ?_
    rw [RingHom.toIntAlgHom_apply, ← coeff_map]
    exact isIntegral_coeff_of_factors _
      (by rw [((charpoly_monic _).map e).leadingCoeff]; exact isIntegral_one) (IsAlgClosed.splits _)
      (fun α h => IsIntegral.of_pow (n := Nat.card Gal(K/F)) Nat.card_pos
        (by rw [root _ e α h]; exact isIntegral_one)) n
  · simpa using Complex.norm_eq_one_of_pow_eq_one (root _ e α (isRoot_of_mem_roots hα))
      Nat.card_pos.ne'

theorem rank_zero {E : Type} [Field E] (j : E →+* PadicAlgCl ℓ) (ι : E →+* ℂ) (w : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 0) (PadicAlgCl ℓ)) (S P) (h : Hypotheses j w ρ S P) :
    Conclusion S (fun 𝔭 => factor ((P 𝔭).map ι) (Ideal.absNorm 𝔭.asIdeal) w) 0 := by
  have (𝔭 : {𝔭 // 𝔭 ∉ S}) := Multiset.card_eq_zero.1 ((h.2.1 𝔭.1 𝔭.2).monic.2 ι)
  exact ⟨fun _ => 1, by fun_prop, fun s _ => by simp [factor, this], by simp⟩

theorem zeta_of_statement (h : RiemannHypothesisForPureRepresentations) (k : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : ∀ 𝔭 ∉ S, (ℓ : 𝓞 F) ∉ 𝔭.asIdeal) :
    ∃ m, Conclusion S (fun 𝔭 s => (1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s))⁻¹) m := by
  obtain ⟨m, hm, -⟩ := statement_iff.1 h F ℚ ℓ _ (Rat.castHom ℂ) _ _ _ _ _ (hypotheses_tate F ℓ k S hS)
  refine ⟨m, ?_⟩
  convert hm using 1
  ext 𝔭 s
  have h0 : (Ideal.absNorm 𝔭.asIdeal : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭).ne_bot
  rw [factor, Polynomial.map_sub, map_X, map_C, roots_X_sub_C, Multiset.map_singleton,
    Multiset.prod_singleton, map_pow, map_natCast, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ h0]
  congr 3
  push_cast
  ring

end Hypotheses

section Zeta

open Rat.HeightOneSpectrum

theorem absNorm_rat (𝔭 : HeightOneSpectrum (𝓞 ℚ)) : Ideal.absNorm 𝔭.asIdeal = natGenerator 𝔭 :=
  (Nat.card_congr ((Ideal.quotientEquiv _ _ (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
    (span_natGenerator 𝔭)).trans (Int.quotientSpanNatEquivZMod _)).toEquiv).trans (Nat.card_zmod _)

variable (S : Finset (HeightOneSpectrum (𝓞 ℚ)))

noncomputable def partialZeta (s : ℂ) : ℂ :=
  riemannZeta₁ s * ∏ 𝔭 ∈ S, (1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s))

@[fun_prop]
theorem differentiable_partialZeta : Differentiable ℂ (partialZeta S) :=
  differentiable_riemannZeta₁.mul (Differentiable.fun_finsetProd fun 𝔭 _ =>
    (differentiable_const _).sub (differentiable_neg.const_cpow
      (.inl (Nat.cast_ne_zero.2 (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭).ne_bot))))

theorem local_ne_zero (𝔭 : HeightOneSpectrum (𝓞 ℚ)) {s : ℂ} (hs : 0 < s.re) :
    1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s) ≠ 0 := by
  simpa using one_sub_ne_zero (w := 0) (α := 1) (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭)
    (by simp) hs

theorem partialZeta_eq_zero {s : ℂ} (hs : 0 < s.re) : partialZeta S s = 0 ↔ riemannZeta s = 0 := by
  rw [partialZeta, mul_eq_zero, or_iff_left (Finset.prod_ne_zero_iff.2 fun 𝔭 _ => local_ne_zero 𝔭 hs)]
  by_cases h : s = 1
  · simp [h, riemannZeta_one_ne_zero]
  · simp [riemannZeta_eq_inv_sub_mul h, sub_eq_zero, h]

theorem hasProd_partialZeta {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun 𝔭 : {𝔭 // 𝔭 ∉ S} => (1 - (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ (-s))⁻¹)
      (partialZeta S s / (s - 1)) := by
  let f (𝔭 : HeightOneSpectrum (𝓞 ℚ)) := 1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)
  have h1 : HasProd (fun 𝔭 => (f 𝔭)⁻¹) (riemannZeta s) := by
    simp only [f, absNorm_rat]
    exact (primesEquiv (R := 𝓞 ℚ)).hasProd_iff.2 (riemannZeta_eulerProduct_hasProd hs)
  have h2 := h1.mul (hasProd_subtype_iff_mulIndicator.1 (S.hasProd f))
  rw [riemannZeta_eq_inv_sub_mul (by rintro rfl; simp at hs), mul_assoc, inv_mul_eq_div] at h2
  refine (hasProd_subtype_iff_mulIndicator (f := fun 𝔭 => (f 𝔭)⁻¹) (s := {𝔭 | 𝔭 ∉ S})).2
    (h2.congr_fun fun 𝔭 => ?_)
  have : f 𝔭 ≠ 0 := local_ne_zero 𝔭 (by linarith)
  by_cases h : 𝔭 ∈ S <;> simp [h, this]

theorem continuation {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {s | 0 < s.re})
    (hg : Differentiable ℂ g) (h : ∀ s : ℂ, 1 < s.re → f s = g s) (s : ℂ) (hs : 0 < s.re) :
    f s = g s :=
  (hf.analyticOnNhd (Complex.isOpen_re_gt 0)).eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => hg.analyticAt z) (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp)
    (Filter.eventually_of_mem ((Complex.isOpen_re_gt 1).mem_nhds (by simp)) h) hs

theorem conclusion_zeta_iff (m : ℕ) :
    Conclusion S (fun 𝔭 s => (1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s))⁻¹) m ↔
      m = 1 ∧ RiemannHypothesis := by
  have ne {s : ℂ} (hs : 1 < s.re) : s - 1 ≠ 0 := sub_ne_zero.2 (by rintro rfl; simp at hs)
  constructor
  · rintro ⟨Λ, a, b, c⟩
    have eq {s : ℂ} (hs : 1 < s.re) := (div_eq_div_iff (pow_ne_zero m (ne hs)) (ne hs)).1
      ((b s hs).unique (hasProd_partialZeta S hs))
    obtain _ | m := m
    · have := continuation (f := fun s => Λ s * (s - 1)) (a.mul (by fun_prop))
        (differentiable_partialZeta S) (fun s hs => by simpa using eq hs) 1 (by simp)
      exact (riemannZeta_one_ne_zero ((partialZeta_eq_zero S (by simp)).1 (by simpa using this.symm))).elim
    have key := continuation (g := fun s => partialZeta S s * (s - 1) ^ m) a (by fun_prop)
      fun s hs => mul_right_cancel₀ (ne hs) (by rw [eq hs]; ring)
    refine ⟨by_contra fun hm => ?_, fun s h0 htriv _ => ?_⟩
    · have := c 1 (by simp) (by rw [key 1 (by simp), sub_self, zero_pow (by omega), mul_zero])
      norm_num at this
    by_cases hs : 0 < s.re
    · exact c s hs (by rw [key s hs, (partialZeta_eq_zero S hs).2 h0, zero_mul])
    have hs0 : s ≠ 0 := by rintro rfl; norm_num [riemannZeta_zero] at h0
    rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff, Complex.Gammaℝ_eq_zero_iff] at h0
    obtain h0 | ⟨_ | n, hn⟩ := h0
    · refine (riemannZeta_ne_zero_of_one_le_re (s := 1 - s) (by simpa using hs) ?_).elim
      rw [riemannZeta_def_of_ne_zero (sub_ne_zero.2 (Ne.symm ‹_›)), completedRiemannZeta_one_sub, h0,
        zero_div]
    · exact (hs0 (by simpa using hn)).elim
    · exact (htriv ⟨n, by simpa using hn⟩).elim
  · rintro ⟨rfl, h⟩
    refine ⟨partialZeta S, (differentiable_partialZeta S).differentiableOn,
      fun s hs => by simpa using hasProd_partialZeta S hs, fun s hs h0 => ?_⟩
    rw [partialZeta_eq_zero S hs] at h0
    refine h s h0 ?_ (by rintro rfl; exact riemannZeta_one_ne_zero h0)
    rintro ⟨n, rfl⟩
    have := n.cast_nonneg (α := ℝ)
    simp at hs
    linarith

theorem riemannHypothesis_of_statement (h : RiemannHypothesisForPureRepresentations) :
    RiemannHypothesis := by
  have hfin := (Ring.HasFiniteQuotients.finite_setOf_mem ((2 : ℕ) : 𝓞 ℚ) (by simp)).preimage
    (f := HeightOneSpectrum.asIdeal) fun v _ w _ h => HeightOneSpectrum.ext h
  obtain ⟨m, hm⟩ := zeta_of_statement ℚ 2 h 1 hfin.toFinset fun 𝔭 h𝔭 h2 => h𝔭 (hfin.mem_toFinset.2 h2)
  exact ((conclusion_zeta_iff _ m).1 hm).2

theorem not_conclusion_wrong_weight (m : ℕ) :
    ¬ Conclusion S (fun 𝔭 => factor (X - C 1) (Ideal.absNorm 𝔭.asIdeal) 1) m := by
  rintro ⟨Λ, a, b, -⟩
  have ne {s : ℂ} (hs : 1 < s.re) : s - 1 ≠ 0 := sub_ne_zero.2 (by rintro rfl; simp at hs)
  have := continuation (f := fun s => Λ s * (s + 1 / 2 - 1))
    (g := fun s => partialZeta S (s + 1 / 2) * (s - 1) ^ m) (a.mul (by fun_prop)) (by fun_prop)
    (fun s hs => by
      have hs' : 1 < (s + 1 / 2).re := by simp; linarith
      refine (div_eq_div_iff (pow_ne_zero m (ne hs)) (ne hs')).1
        ((b s hs).unique ((hasProd_partialZeta S hs').congr_fun fun 𝔭 => ?_))
      simp only [factor, roots_X_sub_C]
      simp [sub_eq_add_neg]) (1 / 2) (by simp)
  norm_num at this
  exact riemannZeta_one_ne_zero ((partialZeta_eq_zero S (by simp)).1 this)

end Zeta

end FontaineMazurTheory.Checks.TateTwistExamples
