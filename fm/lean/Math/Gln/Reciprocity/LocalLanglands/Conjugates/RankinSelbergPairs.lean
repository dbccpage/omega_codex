import Gln.Reciprocity.LocalLanglands.Conjugates.Propositions
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.LocalConverseTheorem
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists

set_option autoImplicit false

open NumberField Matrix Filter MeasureTheory Polynomial

noncomputable section
namespace LocalLanglandsTheory.ConjugatesUnderAutComplex.Pairs
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.Ja
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m j : ℕ} {ψ ψ' χ : AddChar (Fv F v) Circle} {γ : ℂ ≃+* ℂ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GG n v) V} {Λ : V →ₗ[ℂ] ℂ}
  {ρ ρ' : Rp (GG n v)} {τ : Rp (GG m v)} {P Pd : ℂ[X]} {ε : ℂ → ℂ} {W' : GG m v → ℂ} {t t' : ℂ}

theorem eq_one_and_exists_ne_zero_of_laurent {𝓘 : Set (ℂ → ℂ)} (h : ∀ Ψ ∈ 𝓘, La v Ψ) (G : GeneratesLFactorIdeal v 𝓘 P) : P = 1 ∧ ∀ s, ∃ Ψ ∈ 𝓘, Ψ s ≠ 0 := by
  obtain ⟨p0, -, Ψ, a, b⟩ := G
  have l : La v Ψ := Submodule.span_induction (p := fun Ψ _ => La v Ψ) h (isLaurentPolynomialIn_const 0) (fun _ _ _ _ => IsLaurentPolynomialIn₂.add)
    (fun c _ _ e => (isLaurentPolynomialIn_const c).mul e) a
  have e : ∀ s, 1 = Ψ s * P.eval (Xs v s) := congrFun ((quot_iff.1 b).1.ext (l.mul (isLaurentPolynomialIn_eval P)) (quot_iff.1 b).2)
  refine ⟨?_, fun s => by_contra fun c => ?_⟩
  · obtain ⟨p, N, l⟩ := l
    have d : p * P - X ^ N = 0 := by_contra fun c => (poly_ev (v := v) c).exists.elim fun s z => z (by
      simp only [eval_sub, eval_mul, eval_pow, eval_X, ← l]
      linear_combination (-Xs v s ^ N) * e s)
    rw [eq_C_of_degree_le_zero (p := P) (not_lt.1 fun c => ?_), coeff_zero_eq_eval_zero, p0, C_1]
    obtain ⟨z, hz⟩ := Complex.exists_root c
    have := congrArg (eval z) d
    simp only [eval_sub, eval_mul, eval_pow, eval_X, hz.eq_zero, mul_zero, zero_sub, eval_zero, neg_eq_zero] at this
    exact one_ne_zero (p0.symm.trans (eq_zero_of_pow_eq_zero this ▸ hz.eq_zero))
  · have : Ψ s = 0 := Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : ℂ => ℂ) s)) |>.2
      (fun Φ k => by_contra fun z => c ⟨Φ, k, z⟩) a
    simpa [this] using e s

theorem aut_q (k : ℤ) : γ ((qv v ^ k : ℝ) : ℂ) = (qv v ^ k : ℝ) := by simp [qv]

theorem nd_eq_map_nd_of_cpow_eq (h : (qv v : ℂ) ^ t' = γ ((qv v : ℂ) ^ t)) (g : GG m v) : E2.nd t' g = γ (E2.nd t g) := by
  obtain ⟨k, hk⟩ := exists_norm_zpow (GeneralLinearGroup.det g).ne_zero
  exact (nt_eq_zpow_of_norm_eq hk t').trans (by rw [h, ← map_zpow₀, ← nt_eq_zpow_of_norm_eq hk]; rfl)

theorem intN_comp_aut (I : St_integral) {H : GG m v → ℂ} (c : HasCompactSupportModN H) (l : IsLocallyConstant H) :
    intN (fun g => γ (H g)) = γ (intN H) := by
  rw [integralModUnipotent_eq_finite_sum (S := c.2.toFinset) fun μ k a b => c.2.mem_toFinset.2 ⟨k, a, fun z => b (by simp [z])⟩,
    integralModUnipotent_eq_finite_sum (S := c.2.toFinset) fun μ k a b => c.2.mem_toFinset.2 ⟨k, a, b⟩, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_mul, auxiliarySquare, ← _root_.zpow_neg, aut_q, I.1 (IntegralGLSubgroup v (Fin m)) _ ⊤ isCompact_univ isOpen_univ measure_univ γ
    (fun k => H (tμ m v μ * k.1)) (l.comp_continuous (f := fun k : IntegralGLSubgroup v (Fin m) => tμ m v μ * k.1) (by fun_prop))
    (.of_compactSpace _)]

theorem wf_lc (h : Smooth π) (y) : IsLocallyConstant (Wf π Λ y) := (GelfandKazhdan.orb_lc h y).comp Λ

theorem integral_map_Wf_eq_map_IJ (I : St_integral) (S : WhittakerFunctionalData π χ Λ) (hm : m ≤ n) (hj : m + j < n) (y g) :
    ∫ x, γ (Wf π Λ y (emb hm g * lw hm (of x))) ∂mM v j m = γ (LowerUnipotentIntegral j π Λ hm y g) := by
  obtain ⟨R, h⟩ := (x_supp S hm hj j y).exists
  let K : AddSubgroup (Fin j → Fin m → Fv F v) :=
    { carrier := MatrixNormBall v j m 0
      zero_mem' := fun a b => norm_zero.le.trans (zpow_pos (residueCard_pos₃ v) _).le
      add_mem' := fun p q a b => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (p a b) (q a b))
      neg_mem' := fun p a b => (norm_neg _).le.trans (p a b) }
  exact I.2 _ _ K (isCompact_matrixNormBall 0) (isOpen_matrixNormBall 0) isAddHaarMeasure_and_matrixNormBall_zero.2 γ (fun x => Wf π Λ y (emb hm g * lw hm (of x)))
    ((wf_lc S.s y).comp_continuous (f := fun x => emb hm g * lw hm (of x)) (continuous_const.mul (continuous_lowerUnipotent₃ hm)))
    (.of_support_subset_isCompact (isCompact_matrixNormBall R) fun x => h g x fun a e => absurd a.2 (by omega))

theorem laurent_psiJ (S : WhittakerFunctionalData π χ Λ) (f : ∀ y, HasBoundedRootSupport (Wf π Λ y)) (hj : m + j < n) (c : Continuous W') (y) :
    La v (PsiJ ψ j (Wf π Λ y) W') := by
  have hm : m < n := by omega
  obtain ⟨z, hz⟩ := (lowerUnipotentIntegral_eq_whittakerFunction S hm.le hj y).1
  simp only [psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ hm.le, hz, mul_comm _ (Wf π Λ z _)]
  exact ((((f z).cs (S.cont z) hm).mul continuous_const).mul c).la _

theorem psi_aut (I : St_integral) (S : WhittakerFunctionalData π χ Λ) (f : ∀ y, HasBoundedRootSupport (Wf π Λ y)) (hj : m + j < n) (l : IsLocallyConstant W')
    (d : selfDualVolume₂ ψ = 1) (d' : selfDualVolume₂ ψ' = 1) (h : (qv v : ℂ) ^ (t' - ((n : ℂ) - m) / 2) = γ ((qv v : ℂ) ^ (t - ((n : ℂ) - m) / 2))) (y) :
    PsiJ ψ' j (γ ∘ Wf π Λ y) (γ ∘ W') t' = γ (PsiJ ψ j (Wf π Λ y) W' t) := by
  have hm : m < n := by omega
  obtain ⟨z, hz⟩ := (lowerUnipotentIntegral_eq_whittakerFunction S hm.le hj y).1
  simp only [psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ hm.le, hz, d, one_pow, Complex.ofReal_one, one_mul, QuotientZetaIntegral]
  have a : IsLocallyConstant fun g => Wf π Λ z (emb hm.le g) := (wf_lc S.s z).comp_continuous (emb_cont hm.le)
  rw [← intN_comp_aut I ((((f z).cs (S.cont z) hm).mul l.continuous).mul (continuous_normDetPow _))
    ((a.mul l).mul (E2.fSmooth_nd _).isLocallyConstant)]
  simp only [PsiJ, blk_eq hm.le, d', one_pow, Complex.ofReal_one, one_mul, map_mul, ← nd_eq_map_nd_of_cpow_eq h, ← hz, ← integral_map_Wf_eq_map_IJ I S hm.le hj]
  rfl

theorem isLocallyConstant_of_mem_whittaker (g : τ.Good) (h : W' ∈ Wh τ χ) : IsLocallyConstant W' ∧ IsLocallyConstant (tilde W') := by
  obtain ⟨l, -, y, e⟩ := h
  rw [show W' = Wf τ.π l y from e, tilde_Wf]
  exact ⟨wf_lc g.1 y, wf_lc (contragredient_smooth g.1) y⟩

theorem functionalEquation_supercuspidal {Λ} (S : WhittakerFunctionalData ρ.π ψ Λ) (C : Cu ρ.π) (g : τ.Good) (hm : m < n) (L : LEpsilonFactorsOfLt ρ τ ψ P Pd ε) (s) :
    (∀ W ∈ Wh ρ ψ, ∀ W' ∈ Wh τ ψ⁻¹, PsiJ ψ (n - m - 1) (rt (partialLongWeylElement₂ n m v) (tilde W)) (tilde W') (1 - s) =
      centralCharacterNegOne τ ^ (n - 1) * ε s * PsiJ ψ 0 W W' s) ∧ ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh τ ψ⁻¹, PsiJ ψ 0 W W' s ≠ 0 := by
  obtain ⟨rfl, a⟩ := eq_one_and_exists_ne_zero_of_laurent (by
    rintro _ ⟨W, p, W', q, rfl⟩
    obtain ⟨y, rfl⟩ := S.wh.1 p
    exact laurent_psiJ S (fs_of S C) hm (isLocallyConstant_of_mem_whittaker g q).1.continuous y) L.1
  obtain ⟨rfl, -⟩ := eq_one_and_exists_ne_zero_of_laurent (by
    rintro _ ⟨W, p, W', q, rfl⟩
    obtain ⟨y, rfl⟩ := S.wh.1 p
    exact tilde_Wf (ρ := ρ.π) y ▸ laurent_psiJ S.tilde_whittakerData (hasBoundedRootSupport_tilde S C) hm (isLocallyConstant_of_mem_whittaker g q).2.continuous y) L.2.1
  obtain ⟨_, ⟨W, p, W', q, rfl⟩, a⟩ := a s
  refine ⟨fun W p W' q => ?_, W, p, W', q, a⟩
  obtain ⟨y, rfl⟩ := S.wh.1 p
  refine L.2.2 _ p _ q _ _ (quot_one (laurent_psiJ S (fs_of S C) hm (isLocallyConstant_of_mem_whittaker g q).1.continuous y)) (quot_one ?_) s
  rw [tilde_Wf, rt_Wf_eq_Wf_apply]
  exact laurent_psiJ S.tilde_whittakerData (hasBoundedRootSupport_tilde S C) (by omega) (isLocallyConstant_of_mem_whittaker g q).2.continuous _

theorem aut_comp_mem_whittaker (A : IsAutC γ ρ ρ') (c : ∀ y, (ψ' y : ℂ) = γ (ψ y)) {W} (h : W ∈ Wh ρ ψ) : γ ∘ W ∈ Wh ρ' ψ' := by
  obtain ⟨e, h1, h2⟩ := A
  obtain ⟨l, a, y, rfl⟩ := h
  refine ⟨⟨⟨fun z => γ (l (e.symm z)), by simp⟩, fun b z => ?_⟩, fun u hu z => ?_, e y, funext fun g => by simp [← h2]⟩
  · obtain ⟨z, rfl⟩ := e.surjective z
    obtain ⟨b, rfl⟩ := γ.surjective b
    simp [← h1]
  · obtain ⟨z, rfl⟩ := e.surjective z
    simp [← h2, a u hu, c]

theorem sgn_smul (g : ρ.Good) (y) : ρ.π (GeneralLinearGroup.scalar _ (-1)) y = centralCharacterNegOne ρ • y := by
  obtain ⟨c, hc⟩ := GelfandKazhdan.schur (admissible_of_smooth_irreducible_GL v _ g.1 g.2) g.2 (ρ.π (GeneralLinearGroup.scalar _ (-1))) fun a x => by
    rw [← Module.End.mul_apply, ← map_mul, GeneralLinearGroup.scalar_commute, map_mul, Module.End.mul_apply]
  exact LinearMap.congr_fun (Classical.epsilon_spec (p := fun c : ℂ => ρ.π (GeneralLinearGroup.scalar _ (-1)) = c • 1)
    ⟨c, by ext x; simpa using hc x⟩) y

theorem sgn_aut (A : IsAutC γ ρ ρ') (g : ρ.Good) : centralCharacterNegOne ρ' = γ (centralCharacterNegOne ρ) := by
  have g' := DefiniteUnitaryGroup.good_aut A g
  obtain ⟨e, h1, h2⟩ := A
  have := g.2.1
  obtain ⟨y, hy⟩ := exists_ne (0 : ρ.Y)
  exact smul_left_injective ℂ (e.map_ne_zero_iff.2 hy) (by simp only [← sgn_smul g', ← h2, ← h1, sgn_smul g])

theorem selfDualVolume_aut (c : ∀ y, (ψ' y : ℂ) = γ (ψ y)) : selfDualVolume₂ ψ' = selfDualVolume₂ ψ := by
  simp only [selfDualVolume₂, ← Circle.coe_eq_one, c, EmbeddingLike.map_eq_one_iff]

end Pairs
set_option backward.isDefEq.respectTransparency false in
open Pairs LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.Ja in
theorem pairs : St_integral → St_pairs := by
  intro I x γ ψ ψ' n m ρ ρ' τ τ' P Pd ε P' Pd' ε' s s' G G' c d hm sc st A B L L' h
  rw [← Complex.ofReal_natCast x.q, ← AutomorphicRepresentationsGL.Lc.q_eq] at h
  replace L := (L.resolve_right (by rintro (⟨_, -⟩ | ⟨_, -⟩) <;> omega)).2
  replace L' := (L'.resolve_right (by rintro (⟨_, -⟩ | ⟨_, -⟩) <;> omega)).2
  have sc' : AutomorphicRepresentationsGL.SC ρ' := ⟨sc.1, DefiniteUnitaryGroup.good_aut A sc.2.1, DefiniteUnitaryGroup.supercuspidal_of_isConjugateRep A sc.2.2⟩
  have g' := DefiniteUnitaryGroup.good_aut B st.2.1
  have d' := (selfDualVolume_aut c).trans d
  obtain ⟨Λ, S⟩ := exists_whittakerFunctionalData_of_generic G.1 G.2 sc.2.1 (sc_gen G.1 G.2 sc)
  obtain ⟨Λ', S'⟩ := exists_whittakerFunctionalData_of_generic G'.1 G'.2 sc'.2.1 (sc_gen G'.1 G'.2 sc')
  have C := hasTrivialJacquetModules_of_supercuspidal sc.2.2
  obtain ⟨a, W, p, W', q, z⟩ := functionalEquation_supercuspidal S C st.2.1 hm L s
  have b := (functionalEquation_supercuspidal S' (hasTrivialJacquetModules_of_supercuspidal sc'.2.2) g' hm L' s').1 _ (aut_comp_mem_whittaker A c p) _ (aut_comp_mem_whittaker B (fun y => c (-y)) q)
  replace a := congrArg γ (a W p W' q)
  obtain ⟨y, rfl⟩ := S.wh.1 p
  have e : ∀ t : ℂ, (SymplecticTransfer.qv x.v : ℂ) ^ (1 - t - ((n : ℂ) - m) / 2) =
      (SymplecticTransfer.qv x.v ^ (1 - n + m : ℤ) : ℝ) / (SymplecticTransfer.qv x.v : ℂ) ^ (t - ((n : ℂ) - m) / 2) := fun t => by
    rw [Complex.ofReal_zpow, ← Complex.cpow_intCast, ← Complex.cpow_sub _ _ qc0]
    congr 1; push_cast; ring
  have k := psi_aut (j := n - m - 1) (t := 1 - s) (t' := 1 - s') I S.tilde_whittakerData (hasBoundedRootSupport_tilde S C) (by omega) (isLocallyConstant_of_mem_whittaker st.2.1 q).2 d d'
    (by rw [e, e, map_div₀, aut_q, h]) (tρ ρ.π (AutomorphicRepresentationsGL.partialLongWeylElement₂ n m x.v) y)
  rw [← rt_Wf_eq_Wf_apply, ← tilde_Wf, a] at k
  rw [psi_aut (j := 0) I S (fs_of S C) hm (isLocallyConstant_of_mem_whittaker st.2.1 q).1 d d' h] at b
  rw [map_mul, map_mul, map_pow, ← sgn_aut B st.2.1] at k
  exact mul_left_cancel₀ (pow_ne_zero _ (sgn_ne g')) (mul_right_cancel₀ (γ.map_ne_zero_iff.2 z) (b.symm.trans k))

end LocalLanglandsTheory.ConjugatesUnderAutComplex
