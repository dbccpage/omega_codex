import Gln.Results.AllFields.WeilForm.Ideles
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.HeckeCentralCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace SectionsAndComplements.Close.WeilForm
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open GeneralLinearForms.MainStatements₂.Weil2 (IdeleClass atPlace)
open InfinitePlace.Completion

section
variable {k : Type} [Field k] [NumberField k]

theorem eval_ofCompletion_self (w : InfinitePlace k) (y : w.Completionˣ) : RamanujanSelberg.evI w (IdeleGroup.ofCompletion (𝓞 k) k w y).val = y.val :=
  letI := Classical.decEq (InfinitePlace k)
  Pi.mulSingle_eq_same (M := InfinitePlace.Completion) w y.val

theorem eval_ofCompletion_of_ne {w w' : InfinitePlace k} (h : w' ≠ w) (y : w.Completionˣ) : RamanujanSelberg.evI w' (IdeleGroup.ofCompletion (𝓞 k) k w y).val = 1 :=
  letI := Classical.decEq (InfinitePlace k)
  Pi.mulSingle_eq_of_ne (M := InfinitePlace.Completion) h y.val

theorem atInfinity {τ : k →+* ℂ} {w : InfinitePlace k} (h : InfinitePlace.mk τ = w) (t : w.Completion →+* ℂ) (y : w.Completionˣ) (c : Continuous t)
    (e : ∀ a : k, t (algebraMap k _ a) = τ a) {z : ℂ} (v : t y = z) : AtInfinity τ z (QuotientGroup.mk (IdeleGroup.ofCompletion (𝓞 k) k w y)) := by
  subst h
  exact ⟨t, y, c, e, v, rfl⟩

theorem extension_apply (w : InfinitePlace k) (a : k) : extensionEmbedding w (algebraMap k _ a) = w.embedding a :=
  extensionEmbedding_coe w ((WithAbs.equiv w.1).symm a)

theorem exists_real (w : RP k) (r : ℝˣ) : ∃ x : (RamanujanSelberg.Ad k)ˣ, components x = iR w r ∧ AtInfinity w.1.embedding (r : ℝ) (QuotientGroup.mk x) := by
  let y : w.1.Completionˣ := Units.map (ringEquivRealOfIsReal w.2).symm.toRingHom.toMonoidHom r
  have hy : ringEquivRealOfIsReal w.2 y.val = r := (ringEquivRealOfIsReal w.2).apply_symm_apply _
  refine ⟨IdeleGroup.ofCompletion (𝓞 k) k w.1 y, Prod.ext (Prod.ext (funext fun v => Units.ext ?_) (funext fun v => Units.ext ?_)) (Units.ext rfl),
    atInfinity w.1.mk_embedding _ y (isometry_extensionEmbedding _).continuous (extension_apply _)
      ((extensionEmbeddingOfIsReal_apply w.2 _).symm.trans (congrArg ofReal hy))⟩
  · by_cases h : v = w
    · subst h
      exact ((congrArg (ringEquivRealOfIsReal v.2) (eval_ofCompletion_self _ y)).trans hy).trans (by simp [iR])
    · exact ((congrArg (ringEquivRealOfIsReal v.2) (eval_ofCompletion_of_ne (fun e => h (Subtype.ext e)) y)).trans (map_one _)).trans (by simp [iR, h])
  · exact (congrArg (ringEquivComplexOfIsComplex v.2) (eval_ofCompletion_of_ne (rc_ne w v).symm y)).trans (map_one _)

theorem exists_complex (w : CP k) (z : ℂˣ) : ∃ x : (RamanujanSelberg.Ad k)ˣ, components x = iC w z ∧ AtInfinity w.1.embedding z (QuotientGroup.mk x) ∧
    AtInfinity (conjugation₂ w.1.embedding) (conj (z : ℂ)) (QuotientGroup.mk x) := by
  let y : w.1.Completionˣ := Units.map (ringEquivComplexOfIsComplex w.2).symm.toRingHom.toMonoidHom z
  have hy : ringEquivComplexOfIsComplex w.2 y.val = z := (ringEquivComplexOfIsComplex w.2).apply_symm_apply _
  refine ⟨IdeleGroup.ofCompletion (𝓞 k) k w.1 y, Prod.ext (Prod.ext (funext fun v => Units.ext ?_) (funext fun v => Units.ext ?_)) (Units.ext rfl),
    atInfinity w.1.mk_embedding _ y (isometry_extensionEmbedding _).continuous (extension_apply _) hy,
    atInfinity ((mk_embeddingConj _).trans w.1.mk_embedding) ((starRingEnd ℂ).comp (extensionEmbedding w.1)) y
      (continuous_conj.comp (isometry_extensionEmbedding _).continuous) (fun a => congrArg conj (extension_apply _ a)) (congrArg conj hy)⟩
  · exact (congrArg (ringEquivRealOfIsReal v.2) (eval_ofCompletion_of_ne (rc_ne v w) y)).trans (map_one _)
  · by_cases h : v = w
    · subst h
      exact ((congrArg (ringEquivComplexOfIsComplex v.2) (eval_ofCompletion_self _ y)).trans hy).trans (by simp [iC])
    · exact ((congrArg (ringEquivComplexOfIsComplex v.2) (eval_ofCompletion_of_ne (fun e => h (Subtype.ext e)) y)).trans (map_one _)).trans (by simp [iC, h])

theorem exists_idele_components_atInfinity (τ : k →+* ℂ) (u : ℂˣ) : ∃ x : (RamanujanSelberg.Ad k)ˣ, components x = iE τ u ∧
    AtInfinity τ (if ComplexEmbedding.IsReal τ then u * conj (u : ℂ) else u) (QuotientGroup.mk x) := by
  rcases emb_tri τ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [iE, embeddingCases_real, if_pos (InfinitePlace.isReal_iff.1 w.2), mul_conj]
    exact exists_real w _
  · rw [iE, embeddingCases_complex, if_neg (InfinitePlace.isComplex_iff.1 w.2)]
    exact (exists_complex w u).imp fun _ h => ⟨h.1, h.2.1⟩
  · rw [iE, embeddingCases_conj, if_neg fun h => embeddingConj_complex_ne w (h.symm.trans (embeddingConj_embeddingConj _))]
    refine (exists_complex w (uC u)).imp fun _ h => ⟨h.1, ?_⟩
    have := h.2.2
    rwa [unitsConj_val, conj_conj] at this
end

theorem s_values (H : Inputs) : St_values := by
  refine ⟨fun y ξ χ a σ c => ?_, fun K _ τ => ⟨fun u => ?_, fun r => ?_⟩⟩
  · obtain ⟨D, h⟩ := H.global.2.1
    have p := Small.at_pt y (isobaricOfHecke χ)
    rw [p.2.1, Param.Chars.trP_hecke_eq_loc compatibilityPrerequisites_holds y χ (p.2.2 (((localGlobal.2 D h).2.1 y.k).1 _ (Chars.unit_isobaricOfHecke a.1)).choose_spec.2.temperedFin), Hecke.loc_apply,
      ← components_place]
    exact a.2 _
  · obtain ⟨x, e, b⟩ := exists_idele_components_atInfinity τ u
    refine ⟨_, b, fun ξ χ a => ?_⟩
    obtain ⟨l, s, p, q⟩ := χ.exists_embeddingParam_cusp LocalCoefficients.locInf τ
    have p' : BaseChangeAndInduction.pE (isobaricOfHecke χ) τ = {(l, s)} := (Multiset.singleton_bind ..).trans p
    rw [a.2, e, q, characterOnComplexUnits, p', Multiset.map_singleton, Multiset.sum_singleton]
  · have h : (InfinitePlace.mk τ).IsReal := InfinitePlace.isReal_mk_iff.2 r
    obtain ⟨x, e, b⟩ := exists_real ⟨_, h⟩ (-1)
    refine ⟨QuotientGroup.mk x, by simpa only [InfinitePlace.embedding_mk_eq_of_isReal r, Units.val_neg, Units.val_one, ofReal_neg, ofReal_one] using b, fun ξ χ a => ?_⟩
    obtain ⟨l, t, s, q⟩ := char_real _ (χ.re_cont ⟨_, h⟩)
    have p : realParameter (isobaricOfHecke χ) ⟨_, h⟩ = {(.inl (l, t), s)} := (Multiset.singleton_bind ..).trans (χ.parR_cusp LocalCoefficients.locInf _ l t s q)
    rw [a.2, e, ← re_eq, q, characterOnNontrivialCoset, dif_pos h, p]
    simp [chR]

end SectionsAndComplements.Close.WeilForm
