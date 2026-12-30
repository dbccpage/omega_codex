import Gln.Reciprocity.FontaineMazur.HodgeTateWeights.Statement
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.Hecke.CMField
import Gln.Reciprocity.FontaineMazur.Character.Reduction

open NumberField ComplexEmbedding
open scoped ComplexConjugate

namespace FontaineMazurTheory.Weights

open Character.Euler Traces.Galois
open Local.Hodge.ComplexMultiplicationCharacters (part)

theorem real_or_cm {K : Type} [Field K] [NumberField K] (h : ∀ x : K, ∃ y, ∀ e : K →+* ℂ, e y = conj (e x)) : IsTotallyReal K ∨ IsCMField K := by
  choose c hc using h
  by_cases! same : ∀ x, c x = x
  · exact .inl ⟨fun v => InfinitePlace.isReal_iff.2 (RingHom.ext fun x => (hc x v.embedding).symm.trans (congrArg _ (same x)))⟩
  obtain ⟨d, ne, imaginary⟩ : ∃ d : K, d ≠ 0 ∧ ∀ e : K →+* ℂ, conj (e d) = -e d :=
    same.elim fun x ne => ⟨c x - x, sub_ne_zero.2 ne, fun e => by simp [hc]⟩
  have moves (e : K →+* ℂ) : conj (e d) ≠ e d := by simpa [imaginary, CharZero.neg_eq_self_iff] using ne
  have : IsTotallyComplex K := ⟨fun v => InfinitePlace.isComplex_iff.2 fun real => moves v.embedding (RingHom.congr_fun real d)⟩
  obtain ⟨e⟩ : Nonempty (K →+* ℂ) := inferInstance
  have free : LinearIndependent (maximalRealSubfield K) ![1, d] := (LinearIndependent.pair_iff' one_ne_zero).2 fun a eq =>
    moves e (by rw [← eq, Subfield.smul_def, smul_eq_mul, mul_one]; exact a.2 e)
  have span : ⊤ ≤ Submodule.span (maximalRealSubfield K) (Set.range ![1, d]) := fun z _ => by
    have a : (z + c z) / 2 ∈ maximalRealSubfield K := fun e => by simp [hc, map_ofNat, add_comm]
    have b : (z - c z) / (2 * d) ∈ maximalRealSubfield K := fun e => by simp [hc, map_ofNat, imaginary, div_neg, ← neg_div]
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨![⟨_, a⟩, ⟨_, b⟩], ?_⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Subfield.smul_def, smul_eq_mul]
    field_simp; ring
  have : Algebra.IsQuadraticExtension (maximalRealSubfield K) K := ⟨Module.finrank_eq_card_basis (.mk free span)⟩
  exact .inr {}

variable (F : Type) [Field F] [NumberField F]

theorem part_real_or_cm : IsTotallyReal (part F).toSubfield ∨ IsCMField (part F).toSubfield :=
  real_or_cm fun ⟨x, y, h⟩ => ⟨⟨y, x, fun e => by simp [h]⟩, fun e => by rw [← lift_comp_algebraMap F e]; exact h (ComplexEmbedding.lift F e)⟩

theorem realOrCMPart_eq : realOrCMPart F = part F := by
  refine Set.Subset.antisymm ?_ fun x mem => ⟨_, part_real_or_cm F, mem⟩
  rintro x ⟨K, real | cm, mem⟩
  · exact ⟨x, fun e => (RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal (e.comp K.subtype)) ⟨x, mem⟩).symm⟩
  · exact ⟨IsCMField.complexConj K ⟨x, mem⟩, fun e => IsCMField.complexEmbedding_complexConj K (e.comp K.subtype) ⟨x, mem⟩⟩

theorem exists_eq_realOrCMPart : ∃ K : Subfield F, (IsTotallyReal K ∨ IsCMField K) ∧ realOrCMPart F = K :=
  ⟨_, part_real_or_cm F, realOrCMPart_eq F⟩

variable {F} {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [Algebra F Ω]

theorem exists_isConj_at (ι : Ω →+* ℂ) : ∃ c : Gal(Ω/ℚ), ComplexEmbedding.IsConj ι c :=
  (exists_comp_symm_eq_of_comp_eq (k := ℚ) ι (conjugate ι) (Subsingleton.elim ..)).elim fun c h => ⟨c.symm, h.symm⟩

theorem mem_of_fixes_part {S : Subgroup Gal(Ω/ℚ)} (le : (inclusion Ω F).range ≤ S)
    (products : ∀ {ι ι' : Ω →+* ℂ} {c c'}, ComplexEmbedding.IsConj ι c → ComplexEmbedding.IsConj ι' c' → c * c' ∈ S) {γ : Gal(Ω/ℚ)}
    (fixes : ∀ x ∈ realOrCMPart F, γ (algebraMap F Ω x) = algebraMap F Ω x) : γ ∈ S := by
  have : IsGalois F Ω := .tower_top_of_isGalois ℚ F Ω
  have closed := S.isClosed_of_isOpen (Subgroup.isOpen_mono le (isOpenEmbedding_inclusion Ω F).isOpen_range)
  refine (InfiniteGalois.fixingSubgroup_fixedField ⟨S, closed⟩).le fun ⟨z, fixed⟩ => ?_
  replace fixed (g) (mem : g ∈ S) : g z = z := fixed ⟨g, mem⟩
  obtain ⟨x, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) z).2 fun g => fixed _ (le ⟨g, rfl⟩)
  have ι₀ : Ω →+* ℂ := (IsAlgClosed.lift : Ω →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c₀, h₀⟩ := exists_isConj_at ι₀
  have all (ι : Ω →+* ℂ) : ι (c₀ (algebraMap F Ω x)) = conj (ι (algebraMap F Ω x)) := by
    obtain ⟨c, h⟩ := exists_isConj_at ι
    conv_rhs => rw [← fixed _ (products h h₀), AlgEquiv.mul_apply, h.eq]
    exact (star_star _).symm
  obtain ⟨y, eq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (c₀ (algebraMap F Ω x))).2 fun g =>
    ι₀.injective ((all (ι₀.comp g.toRingHom)).trans (by simp [all]))
  refine fixes x ((realOrCMPart_eq F).ge ⟨y, fun e => ?_⟩)
  simpa [← eq] using all (ComplexEmbedding.lift Ω e)

end FontaineMazurTheory.Weights
