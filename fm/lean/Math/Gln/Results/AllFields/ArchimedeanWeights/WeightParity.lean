import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ArchimedeanWeights.LaplaceEigenvaluesGL2
import Gln.Results.AllFields.ArchimedeanWeights.PureTensor

set_option autoImplicit false

open NumberField Matrix Complex
open scoped Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G lie SmoothAt blockScalarDiagonal)
open AutomorphicRepresentation (Rep UnitaryMatrices rt HasExponentRealPart InfiniteAdeleSpace jArch)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open Place

namespace Types
section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

local instance topologicalRing : IsTopologicalRing 𝕜 := NonUnitalSeminormedRing.toIsTopologicalRing

theorem mem_maximalCompact_iff₁₁ {κ : GL (Fin n) 𝕜} : κ ∈ UnitaryMatrices n 𝕜 ↔ κ ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact 𝕜 (Fin n) := mem_unitaryGroup_iff'.trans AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.symm

theorem exp_scalar (c : 𝕜) (t : ℝ) : (AutomorphicRepresentationsGL.matrixExpGL (diagonal fun _ : Fin n => c) t).val = diagonal fun _ => NormedSpace.exp (t * c) := by
  rw [AutomorphicRepresentationsGL.Loc.expG_val, ← diagonal_smul, exp_diagonal, Pi.exp_def]
  rfl

theorem centre {H : Type} [Group H] {j : GL (Fin n) 𝕜 →* H} {V M} {χ : Fin n → 𝕜 → ℂ} (mo : Modelled j V M) (hM : M ⊆ ArchimedeanLanglandsParameter.principalSeries χ) {c : 𝕜} (h : ∀ (t : ℝ) a, χ a (NormedSpace.exp (t * c)) = 1)
    {ψ} (m : ψ ∈ V) (s : SmoothAt j ψ) (st : ∀ X, lie j X ψ ∈ V) {z : GL (Fin n) 𝕜} (hz : z.val = diagonal fun _ => NormedSpace.exp c) : rt (j z) ψ = ψ := by
  have o : lie j (diagonal fun _ => c) ψ = 0 := by_contra fun ne => by
    obtain ⟨T, hT, t⟩ := mo.back _ (st _) ne
    refine t (((hT ψ m).2.2 _).trans ((lie_of_exp _ fun t => funext fun g => ?_).trans (zero_smul ..)))
    have e : AutomorphicRepresentationsGL.matrixExpGL (diagonal fun _ : Fin n => c) t = GeneralLinearGroup.scalar _ (NormedSpace.isUnit_exp (t * c)).unit := Units.ext (exp_scalar c t)
    show T ψ (g * AutomorphicRepresentationsGL.matrixExpGL _ t) = _
    rw [e, AutomorphicRepresentationsGL.Loc.prin_apply_mul_scalar ((ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary.principalSeries_models_eq _).le (hM (hT ψ m).1))]
    simp [h]
  obtain rfl : z = AutomorphicRepresentationsGL.matrixExpGL (diagonal fun _ => c) 1 := Units.ext (by rw [hz, exp_scalar, RCLike.ofReal_one, one_mul])
  funext g
  have d (t : ℝ) : HasDerivAt (fun t => ψ (g * j (AutomorphicRepresentationsGL.matrixExpGL (diagonal fun _ => c) t))) 0 t := by
    have p := (AutomorphicRepresentationsGL.Loc.hasDerivAt_lD_of_smoothG (s (g * j (AutomorphicRepresentationsGL.matrixExpGL (diagonal fun _ => c) t))) (diagonal fun _ => c) 1).differentiableAt.hasDerivAt
    simp only [one_mul] at p
    have p := p.congr_deriv (congrFun o (g * j (AutomorphicRepresentationsGL.matrixExpGL (diagonal fun _ => c) t)))
    rw [← sub_self t] at p
    refine (p.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun x => ?_)
    simp only [mul_assoc, ← map_mul, ← AutomorphicRepresentationsGL.Loc.expG_add, add_sub_cancel]
  have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
  rwa [AutomorphicRepresentationsGL.Loc.expG_zero, map_one, mul_one] at this

variable {F : Type} [Field F] [NumberField F] {π : Rep F n}

theorem ne_bot (π : Rep F n) : π.V ≠ ⊥ := π.irr.2.2.1.ne_bot

theorem model (u : AuxiliaryRepCondition π) {τ : F →+* ℂ} {rc : (Set (GL (Fin n) 𝕜 → ℂ) → Prop) → Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ) → Prop}
    (k : Infinity.Standard (n := n) (𝕜 := 𝕜) (τ := τ) rc) {j : GL (Fin n) 𝕜 →* G F n} {a} (p : HasExponentRealPart a 0) (r : rc (Modelled j π.V) a) :
    ∃ M, rc (· = M) a ∧ Modelled j π.V M ∧ ∀ χ, M ⊆ ArchimedeanLanglandsParameter.principalSeries χ → ∀ f ∈ M, f ≠ 0 → ∀ R : _ → ℂ → Prop, (∀ κ a, R κ a → rt κ f = a • f) → Has j π R := by
  obtain ⟨M, mo, m⟩ := (k.module _ a).1 r
  refine ⟨M, m, mo, fun χ hM f hf ne R e => ?_⟩
  obtain ⟨_, _, P, _, rfl, ad, -, si⟩ := k.data a M m
  obtain ⟨_, T, hT, inj, -⟩ := Set.nonempty_iff_ne_empty.2 fun z => ne_bot π (le_bot_iff.1 (mo.span.trans_eq ((congrArg _ z).trans Submodule.span_empty)))
  refine ⟨⟨P, ⊥, fun g hg => ⟨(hM hg).1, (hM hg).2.1⟩, ?_, fun g hg => ⟨fun κ h => (ad.gk g hg).2.2.1 κ (mem_maximalCompact_iff₁₁.1 h), (ad.gk g hg).2.2.2⟩, (si p).1.bot_lt,
    fun U s _ l => (si p).2 U l fun g hg => ⟨(ad.gk g (l hg)).1, (ad.gk g (l hg)).2.1, fun κ h => (s g hg).1 κ (mem_maximalCompact_iff₁₁.2 h), (s g hg).2⟩⟩,
    ⟨T, ⟨f, hf, fun z => ne (inj f hf (u.1.2.1.le z))⟩, ?_, fun g hg => ⟨(hT g hg).1, ?_⟩⟩, ⟨f, hf⟩, ne, e⟩
  · rintro _ rfl
    exact ⟨fun _ _ => rfl, fun X => funext fun _ => deriv_const ..⟩
  · rintro _ rfl
    exact (map_zero T).symm ▸ π.W.zero_mem
  · rintro (κ | X)
    · exact (sub_eq_zero.2 ((hT g hg).2.1 κ.1 κ.2)).symm ▸ π.W.zero_mem
    · exact (sub_eq_zero.2 ((hT g hg).2.2 X)).symm ▸ π.W.zero_mem

theorem spherical (pos : 0 < n) : ∃ f ∈ ArchimedeanLanglandsParameter.principalSeries fun (_ : Fin n) (_ : 𝕜) => 1, f ≠ 0 ∧ ∀ κ ∈ UnitaryMatrices n 𝕜, rt κ f = f := by
  obtain ⟨f, m, o, -⟩ := (Infinity.s_xi 𝕜 n pos).2.2.2.1
  refine ⟨f, m, fun z => one_ne_zero ((o 1 (mem_maximalCompact_iff₁₁.2 (one_mem _))).symm.trans (congrFun z 1)), fun κ h => funext fun g => ?_⟩
  obtain ⟨b, k, hk, t, rfl⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ g
  show f (b * k * κ) = f (b * k)
  rw [mul_assoc, m.2.2 _ _ t, m.2.2 _ _ t, o k (mem_maximalCompact_iff₁₁.2 hk), o _ (mem_maximalCompact_iff₁₁.2 (mul_mem hk (mem_maximalCompact_iff₁₁.1 h)))]
end

open AutomorphicRepresentationsGL.BadulescuRenardClassification in
theorem weightVector_weight (ε α) (m : ℤ) (u) : Weight (.id _) (fm ε α m u) (-m) := fun θ => funext fun g => by
  have z : bottomRowComplex (g * rot θ) = bottomRowComplex g * exp ((-θ : ℝ) * I) := by
    rw [exp_mul_I]
    simp [bottomRowComplex, mul_apply, rot_val]
    linear_combination (g.val 1 0 * sin θ : ℂ) * I_sq
  have d : (rot θ).val.det = 1 := by
    rw [rot_val, det_fin_two_of, mul_neg, sub_neg_eq_add, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have c : AutomorphicRepresentationsGL.Loc.complexCharHom m u (exp ((-θ : ℝ) * I)) = exp ((-m : ℤ) * θ * I) := by
    show AutomorphicRepresentationsGL.chC _ _ _ = _
    rw [AutomorphicRepresentationsGL.chC, norm_exp_ofReal_mul_I, ofReal_one, div_one, one_cpow, mul_one, ← exp_int_mul]
    congr 1
    push_cast
    ring
  show fm ε α m u (g * rot θ) = _ * fm ε α m u g
  rw [fm, fm, z, map_mul, map_mul, c, AutomorphicRepresentationsGL.Loc.cdet_apply_eq_det _ (rot θ), d, map_one]
  ring

open AutomorphicRepresentationsGL.BadulescuRenardClassification in
theorem weight {e : Fin 2 → ℕ} {k : ℤ} (h : (-1 : ℂ) ^ e 0 * (-1) ^ e 1 = (-1) ^ k) : ∃ f ∈ ArchimedeanLanglandsParameter.principalSeries fun a => ArchimedeanLanglandsParameter.realQuasiCharacter (e a) 0, f ≠ 0 ∧ Weight (.id _) f k := by
  have p : Even ((e 0 + e 1 : ℕ) - k) := by_contra fun o => by
    have := (Int.not_even_iff_odd.1 o).neg_one_zpow (α := ℂ)
    rw [zpow_sub₀ (by norm_num), zpow_natCast, pow_add, h, div_self (zpow_ne_zero _ (by norm_num))] at this
    norm_num at this
  rw [ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary.principalSeries_models_eq, show (fun a => ArchimedeanLanglandsParameter.realQuasiCharacter (e a) 0) = ![AutomorphicRepresentationsGL.chR (e 0) 0, AutomorphicRepresentationsGL.chR (e 1) 0] from funext fun a => by fin_cases a <;> rfl]
  have ne (ε α m u) : fm ε α m u ≠ 0 := fun z => by simpa [fm, bottomRowComplex] using congrFun z 1
  have ne' (κ : GL (Fin 2) ℝ) (f) (z : f ≠ 0) : rt κ f ≠ 0 := fun o => z (funext fun g => (congrArg f (inv_mul_cancel_right g κ).symm).trans (congrFun o (g * κ⁻¹)))
  obtain ⟨r, p⟩ := p
  obtain ⟨N, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact ⟨_, AutomorphicRepresentationsGL.Loc.rightTranslate_mem_principalSeriesKFinite (fm_mem_prin (p := 0) (m := N) (by simp) (by omega)) (mem_maximalCompact_iff₁₁.1 reflection_mem), ne' _ _ (ne _ _ _ _),
      (congrArg (Weight _ _) (neg_neg (N : ℤ))).mp (weightVector_weight _ _ N _).reflect⟩
  · exact ⟨_, fm_mem_prin (p := 0) (m := N) (by simp) (by omega), ne _ _ _ _, weightVector_weight _ _ _ _⟩

variable {F : Type} [Field F] [NumberField F] {π : Rep F 2} (B : Basic F 2) (u : AuxiliaryRepCondition π) (fl : Flat π)
include B u fl

theorem real (w : RealPlace F) {k : ℤ} (h : ∀ ψ ∈ π.V, rt (realPlaceEmbedding₂ w (-1)) ψ = (-1 : ℂ) ^ k • ψ) : Has (realPlaceEmbedding₂ w) π (fun κ a => ∃ θ : ℝ, κ = rot θ ∧ a = exp (k * θ * I)) ∧
    ∀ ψ ∈ π.V, ∀ x > 0, ∀ z : GL (Fin 2) ℝ, z.val = diagonal (fun _ => x) → rt (realPlaceEmbedding₂ w z) ψ = ψ := by
  obtain ⟨⟨a, r⟩, p⟩ := pure u w.1.embedding
  obtain ⟨_, ⟨b, l, s, e, -, -, wt, -, rfl⟩, mo, has⟩ := model u ((Infinity.s_standard Infinity.s_bridge F 2 _ two_pos).1 (InfinitePlace.isReal_iff.1 w.2)) (p a r) (atRe u w a r)
  obtain rfl : l = 0 := funext fun i => (flat_data wt (fl _ a r) i).1
  obtain rfl : s = 0 := funext fun i => (flat_data wt (fl _ a r) i).2
  simp only [Pi.zero_apply, Int.cast_zero, zero_div, add_zero, lt_self_iff_false, IsEmpty.forall_iff, implies_true, and_true, Set.ofPred_mem_eq] at mo has
  refine ⟨?_, fun ψ m x o z hz => centre mo subset_rfl (c := Real.log x) (fun t a => ?_) m (stableRe B m w).1 (stableRe B m w).2.1 ?_⟩
  · obtain ⟨ψ, m, ne⟩ := π.V.ne_bot_iff.1 (ne_bot π)
    obtain ⟨T, hT, t⟩ := mo.back ψ m ne
    have neg : rt (-1) (T ψ) = ((-1) ^ e 0 * (-1) ^ e 1 : ℂ) • T ψ := funext fun g => by
      have := AutomorphicRepresentationsGL.Loc.prin_apply_mul_scalar ((ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary.principalSeries_models_eq _).le (hT ψ m).1) (-1) g
      rw [show GeneralLinearGroup.scalar (Fin 2) (-1 : ℝˣ) = -1 from Units.ext ((map_neg (scalar _) 1).trans (congrArg _ (map_one _)))] at this
      exact this.trans (by simp [ArchimedeanLanglandsParameter.realQuasiCharacter])
    obtain ⟨f, hf, nf, wf⟩ := weight (k := k) (smul_left_injective ℂ t (neg.symm.trans
      (((hT ψ m).2.1 (-1) (rot_pi ▸ rot_mem _)).symm.trans ((congrArg T (h ψ m)).trans (map_smul ..)))))
    refine has _ subset_rfl f hf nf _ ?_
    rintro _ _ ⟨θ, rfl, rfl⟩
    exact wf θ
  · simp [ArchimedeanLanglandsParameter.realQuasiCharacter, ← Real.exp_eq_exp_ℝ, Real.exp_pos]
  · rw [hz, ← Real.exp_eq_exp_ℝ, Real.exp_log o]

theorem complex (w : ComplexPlace F) : Has (complexPlaceAdelicEmbedding w) π (fun κ a => κ ∈ UnitaryMatrices 2 ℂ ∧ a = 1) ∧
    ∀ ψ ∈ π.V, ∀ x ≠ 0, ∀ z : GL (Fin 2) ℂ, z.val = diagonal (fun _ => x) → rt (complexPlaceAdelicEmbedding w z) ψ = ψ := by
  obtain ⟨⟨a, r⟩, p⟩ := pure u w.1.embedding
  obtain ⟨_, ⟨b, l, s, wt, rfl⟩, mo, has⟩ := model u ((Infinity.s_standard Infinity.s_bridge F 2 _ two_pos).2 (InfinitePlace.isComplex_iff.1 w.2)) (p a r) (atCo u w a r)
  rw [show (fun a => ArchimedeanLanglandsParameter.complexQuasiCharacter (l a) (s a)) = fun _ _ => 1 from funext₂ fun i x => by simp [ArchimedeanLanglandsParameter.complexQuasiCharacter, flat_data wt (fl _ a r) i]] at mo has
  refine ⟨?_, fun ψ m x o z hz => centre mo subset_rfl (c := log x) (fun _ _ => rfl) m ((B.named _ (smoothAt B m)).2 w) ((B.named _ (π.irr.2.1 ψ m).1).2 w) ?_⟩
  · obtain ⟨f, hf, nf, wf⟩ := spherical (𝕜 := ℂ) two_pos
    refine has _ subset_rfl f hf nf _ ?_
    rintro κ _ ⟨q, rfl⟩
    exact (wf κ q).trans (one_smul ..).symm
  · rw [hz, ← exp_eq_exp_ℂ, exp_log o]

end Types
open FlathDecomposition.Groups

theorem s_types (b : St_basic) (_s : St_spectral) : St_types := by
  intro F _ _ π u fl k h
  have B := b F 2 two_pos
  obtain ⟨ψ, m, ne, r, c⟩ := Types.joint u.1.2.1 (fun w => (Types.real B u fl w (h w)).1) fun w => (Types.complex B u fl w).1
  refine ⟨ψ, m, ne, fun w θ => r w _ (rot_mem θ) _ ⟨θ, rfl, rfl⟩, fun w κ q g => (congrFun (c w κ q 1 ⟨q, rfl⟩) g).trans (one_mul _), fun z hz => ?_⟩
  have d {A : Type} [CommRing A] (p : InfiniteAdeleSpace F →+* A) : (GeneralLinearGroup.map p (blockScalarDiagonal 2 z : GL (Fin 2) _)).val = diagonal fun _ => p z.val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blockScalarDiagonal]
  have e : ∀ p, rt (jArch (part (blockScalarDiagonal 2 z) p)) ψ = ψ := by
    rintro (w | w)
    · exact jRe_eq w _ ▸ (Types.real B u fl w (h w)).2 ψ m _ (hz w) _ (d (pR w))
    · exact jCo_eq w _ ▸ (Types.complex B u fl w).2 ψ m _ (z.isUnit.map (complexPlaceProjection₂ w)).ne_zero _ (d (complexPlaceProjection₂ w))
  obtain ⟨l, hl⟩ := prod_part (blockScalarDiagonal 2 z : GL (Fin 2) _)
  rw [← hl]
  clear hl
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, map_one, rightTranslate_one₂]
  | cons p l ih => rw [List.map_cons, List.prod_cons, map_mul, rightTranslate_mul, ih, e]

end MainClauses.ArithmeticGeometry.Congruence
