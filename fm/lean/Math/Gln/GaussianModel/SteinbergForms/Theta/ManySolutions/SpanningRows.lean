import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.Tactic

noncomputable section
namespace SteinbergForms.Theta.Many
open Module Finset Matrix NumberField

variable {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ]

theorem exists_greatest {M : Type} [AddCommGroup M] [Module K M] (v : AbsoluteValue K ℝ) (B : Basis ι K M) {b : κ → M} (h : Submodule.span K (.range b) = ⊤) :
    ∃ (e : ι → κ) (C : Basis ι K M), (∀ i, C i = b (e i)) ∧ ∀ k i, v (C.repr (b k) i) ≤ 1 := by
  classical
  obtain ⟨μ, a, -, s, l⟩ := exists_linearIndependent' K b
  let D := Basis.mk l (s.trans h).ge
  let e₀ := a ∘ B.indexEquiv D
  have : Nonempty (ι → κ) := ⟨e₀⟩
  obtain ⟨e, top⟩ := Finite.exists_max fun e : ι → κ => v (B.det (b ∘ e))
  have n : B.det (b ∘ e₀) ≠ 0 := by convert (B.isUnit_det (D.reindex (B.indexEquiv D).symm)).ne_zero using 2; ext; simp [D, e₀]
  have p := (v.pos n).trans_le (top e₀)
  obtain ⟨i, s⟩ := B.is_basis_iff_det.2 (v.pos_iff.1 p).isUnit
  refine ⟨e, .mk i s.ge, by simp, fun k j => (mul_le_iff_le_one_right p).1 ?_⟩
  have := congr($(B.det_smul_mk_coord_eq_det_update i s.ge j) (b k))
  rw [← map_mul]
  exact (congrArg v this).trans_le (by simpa [Function.comp_update] using top (Function.update e j k))

theorem exists_rows (σ : K →+* ℂ) (A : Matrix κ ι K) {η : ℝ} (p : 0 < η) {k : ℕ} (S : Submodule ℂ (ι → ℂ)) (c : Fintype.card ι ≤ finrank ℂ S + k)
    (h : ∀ x ∈ S, ∀ r, ‖(A.map σ *ᵥ x) r‖ ≤ η * ‖x‖) {t : K} (l : Fintype.card ι * η < ‖σ t‖) :
    ∃ (s : Finset κ) (u : Matrix κ κ K), #s ≤ k ∧ (∀ r j, ‖σ (u r j)‖ ≤ 1) ∧ ∀ r i, ‖σ (A r i - ∑ j ∈ s, u r j * A j i)‖ ≤ ‖σ t‖ := by
  classical
  have pt : 0 < ‖σ t‖ := l.trans_le' (by positivity)
  have nt : t ≠ 0 := by rintro rfl; simp at pt
  let b : κ ⊕ ι → ι → K := Sum.elim (fun r i => A r i) fun i => t • Pi.single i 1
  obtain ⟨e, C, eq, le⟩ := exists_greatest (place σ) (Pi.basisFun K ι) (b := b) <| top_unique <| (Pi.basisFun K ι).span_eq.ge.trans <|
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun i => (Submodule.smul_mem_iff _ nt).1 (Submodule.subset_span ⟨.inr i, by simp [b]⟩)
  have inj : e.Injective := fun i j h => C.injective (by rw [eq, eq, h])
  let U (r) : κ ⊕ ι → K := Function.extend e (C.repr (b r)) 0
  have U₁ (r j) : ‖σ (U r j)‖ ≤ 1 := by simp only [U, Function.extend]; split; exacts [le .., by simp]
  let T := univ.map ⟨e, inj⟩
  have sum (r i) : b r i = ∑ j ∈ T.toLeft, U r (.inl j) * A j i + if i ∈ T.toRight then U r (.inr i) * t else 0 := by
    trans ∑ j ∈ T.toLeft.disjSum T.toRight, U r j * b j i
    · rw [toLeft_disjSum_toRight]; simpa [T, U, inj.extend_apply, eq, -Basis.sum_repr] using congrFun (C.sum_repr (b r)).symm i
    · rw [sum_disjSum]; simp [b, Pi.single_apply]
  refine ⟨T.toLeft, fun r j => U (.inl r) (.inl j), ?_, fun _ _ => U₁ .., fun r i => ?_⟩
  · have key : Function.Injective (LinearMap.funLeft ℂ ℂ (Subtype.val : T.toRight → ι) ∘ₗ S.subtype) := (injective_iff_map_eq_zero _).2 fun x z => by
      have z (i) (m : i ∈ T.toRight) : x.1 i = 0 := congrFun z ⟨i, m⟩
      have each (i) : ‖σ t‖ * ‖x.1 i‖ ≤ Fintype.card ι * η * ‖x.1‖ := by
        have : σ t * x.1 i = ∑ j ∈ T.toLeft, σ (U (.inr i) (.inl j)) * (A.map σ *ᵥ x.1) j := by
          trans ∑ c, σ (b (.inr i) c) * x.1 c
          · simp [b, Pi.single_apply, apply_ite σ]
          simp only [mulVec, dotProduct, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun c _ => ?_
          rw [sum]; split
          · simp [z c ‹_›]
          · simp [sum_mul, mul_assoc]
        rw [← norm_mul, this]
        refine (norm_sum_le_of_le _ (n := fun _ => η * ‖x.1‖) fun j _ => by grw [norm_mul, U₁, h _ x.2, one_mul]).trans ?_
        grw [sum_const, nsmul_eq_mul, card_toLeft_le]; simp [T, mul_assoc]
      have := (pi_norm_le_iff_of_nonneg (x := σ t • x.1) (by positivity)).2 fun i => (norm_mul ..).trans_le (each i)
      rw [norm_smul] at this
      exact Subtype.ext (norm_le_zero_iff.1 (by nlinarith))
    have a := LinearMap.finrank_le_finrank_of_injective key
    have b : #T.toLeft + #T.toRight = Fintype.card ι := card_toLeft_add_card_toRight.trans (by simp [T])
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at a; omega
  · rw [show A r i = _ from sum (.inl r) i, add_sub_cancel_left]; split
    · grw [map_mul, norm_mul, U₁, one_mul]
    · simp

variable (K) in
theorem exists_integer_near [NumberField K] : ∃ C, ∀ x : InfinitePlace K → K, ∃ y : 𝓞 K, ∀ w : InfinitePlace K, w (y - x w) ≤ C := by
  classical
  let B := mixedEmbedding.latticeBasis K
  refine ⟨∑ i, ‖B i‖, fun x => ?_⟩
  let z : mixedEmbedding.mixedSpace K := (fun w => (mixedEmbedding K (x w)).1 w, fun w => (mixedEmbedding K (x w)).2 w)
  obtain ⟨y, e⟩ := (mixedEmbedding.mem_span_latticeBasis K).1 (ZSpan.floor B z).2
  refine ⟨y, fun w => le_trans ?_ (ZSpan.norm_fract_le B z)⟩
  rw [ZSpan.fract, ← e, norm_sub_rev, mixedEmbedding.norm_eq_sup'_normAtPlace, ← mixedEmbedding.normAtPlace_apply, map_sub]
  refine le_sup'_of_le _ (mem_univ w) (le_of_eq ?_)
  obtain h | h := w.isReal_or_isComplex
  · simp only [mixedEmbedding.normAtPlace_apply_of_isReal h]; rfl
  · simp only [mixedEmbedding.normAtPlace_apply_of_isComplex h]; rfl

end SteinbergForms.Theta.Many
