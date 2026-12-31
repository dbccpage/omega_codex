import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.BlockSumField
import Gln.Reciprocity.RegularWeight.RepresentationTheory.InvariantForms.RightTranslation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.IsomorphismInvariance
import Gln.Reciprocity.RegularWeight.RepresentationTheory.InvariantForms.FormsOnIsotypicSums
section

namespace DeRhamReciprocity.AlgebraicLieAlgebraParts

theorem unipotentPartLogarithm_holds : UnipotentPartLogarithm :=
  DeRhamReciprocity.AlgebraicGroupJordan.unipotentPartLogarithm_of_parts DeRhamReciprocity.AlgebraicGroupJordan.jCm_holds DeRhamReciprocity.AlgebraicGroupJordan.totalDegreeBoundPreserved_holds DeRhamReciprocity.AlgebraicGroupJordan.translationIsExpOfDerivation_holds
    DeRhamReciprocity.AlgebraicGroupJordan.logNilpotentIsPolynomialInExp_holds DeRhamReciprocity.AlgebraicGroupJordan.trU_holds

end DeRhamReciprocity.AlgebraicLieAlgebraParts

namespace DeRhamReciprocity

theorem logarithmInZariskiLieAlgebra_holds : LogarithmInZariskiLieAlgebra :=
  DeRhamReciprocity.LieAlgebraConclusion.logarithmInZariskiLieAlgebra_of_parts DeRhamReciprocity.AlgebraicLieAlgebraParts.unipotentPartLogarithm_holds DeRhamReciprocity.AlgebraicLieAlgebraParts.eigenvalueRatioNotRootOfUnity_holds DeRhamReciprocity.AlgebraicLieAlgebraParts.additiveMapDetectsInfiniteOrder_holds

end DeRhamReciprocity

end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace InvariantFormCancellation
namespace OrthogonalComplementRank

variable {k : Type} [Field k] {n : ℕ}

theorem orthogonal_sup_left {X : Matrix (Fin n) (Fin n) k} {A B C : Submodule k (Fin n → k)} (hA : Ort X A C)
    (hB : Ort X B C) : Ort X (A ⊔ B) C := by
  intro x hx y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [add_dotProduct, hA a ha y hy, hB b hb y hy, add_zero]

theorem orthogonal_sup_right {X : Matrix (Fin n) (Fin n) k} {A B C : Submodule k (Fin n → k)} (hB : Ort X A B)
    (hC : Ort X A C) : Ort X A (B ⊔ C) := by
  intro x hx y hy
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
  rw [Matrix.mulVec_add, dotProduct_add, hB x hx b hb, hC x hx c hc, add_zero]

theorem orthogonal_symm {X : Matrix (Fin n) (Fin n) k} (hX : Xᵀ = X) {A B : Submodule k (Fin n → k)} (h : Ort X A B) :
    Ort X B A := fun x hx y hy => by rw [NormalFormGluing.symm_form X hX]; exact h y hy x hx

theorem orthogonal_mono {X : Matrix (Fin n) (Fin n) k} {A B A' B' : Submodule k (Fin n → k)} (h : Ort X A B)
    (h1 : A' ≤ A) (h2 : B' ≤ B) : Ort X A' B' := fun x hx y hy => h x (h1 hx) y (h2 hy)

theorem orthogonal_orthogonalComplement (X : Matrix (Fin n) (Fin n) k) (A : Submodule k (Fin n → k)) : Ort X A (StableOrthogonalComplement.orth X A) :=
  fun x hx y hy => (StableOrthogonalComplement.mem_orth X A y).1 hy x hx

theorem eq_bot_of_orthogonal_of_nondegenerate (X : Matrix (Fin n) (Fin n) k) (S : Submodule k (Fin n → k)) (h : NonDeg X S)
    (A : Submodule k (Fin n → k)) (hA : A ≤ S) (hs : Ort X A S) : A = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  exact (Submodule.mem_bot k).2 (h x (hA hx) (hs x hx))

theorem finrank_inf_orth (X : Matrix (Fin n) (Fin n) k) (A B : Submodule k (Fin n → k)) :
    Module.finrank k B ≤ Module.finrank k ((B ⊓ StableOrthogonalComplement.orth X A : Submodule k (Fin n → k))) + Module.finrank k A := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq B (StableOrthogonalComplement.orth X A)
  have h1 := Submodule.finrank_le (B ⊔ StableOrthogonalComplement.orth X A)
  have h2 := StableOrthogonalComplement.finrank_orth X A
  rw [Module.finrank_fin_fun] at h1
  omega

theorem simpleSummandSplitsWithPartner_holds : SimpleSummandSplitsWithPartner := by
  intro k _ _ n Γ _ θ χ r X X' S U U' Z W h2 hc hd hW hWU
  obtain ⟨hθ, hX, -, hi, -, hss⟩ := hc
  obtain ⟨nd, hUS, hU'S, hZS, iU, iU', iZ, hsum, oU, oU', aZ⟩ := hd
  obtain ⟨C, iC, hWC⟩ := hss W hW.2.1
  have iU₂ : Inv r (C ⊓ U) := fun g v hv => ⟨iC g v hv.1, iU g v hv.2⟩
  have b0 : W ⊓ (C ⊓ U) = ⊥ := eq_bot_iff.2 (le_trans (inf_le_inf_left W inf_le_left) hWC.inf_eq_bot.le)
  have s0 : W ⊔ C ⊓ U = U := by rw [← sup_inf_assoc_of_le C hWU, hWC.sup_eq_top, top_inf_eq]
  set U₂ := C ⊓ U with hU₂
  have hU₂U : U₂ ≤ U := inf_le_right
  have oUU : Ort X.val U U := orthogonal_mono oU le_rfl le_sup_left
  have oUZ : Ort X.val U Z := orthogonal_mono oU le_rfl le_sup_right
  have oU'U' : Ort X.val U' U' := orthogonal_mono oU' le_rfl le_sup_left
  have oU'Z : Ort X.val U' Z := orthogonal_mono oU' le_rfl le_sup_right
  have perpS : ∀ x ∈ S, (∀ y ∈ U, x ⬝ᵥ X.val *ᵥ y = 0) → (∀ y ∈ U', x ⬝ᵥ X.val *ᵥ y = 0) →
      (∀ y ∈ Z, x ⬝ᵥ X.val *ᵥ y = 0) → x = 0 := by
    intro x hx h1 h2 h3
    apply nd x hx
    intro y hy
    rw [← hsum] at hy
    obtain ⟨uv, huv, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 huv
    simp only [Matrix.mulVec_add, dotProduct_add, h1 u hu, h2 v hv, h3 z hz, add_zero]
  have bUU' : U ⊓ U' = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact perpS x (hUS hx.1) (fun y hy => oUU x hx.1 y hy) (fun y hy => oU'U' x hx.2 y hy)
      (fun y hy => oUZ x hx.1 y hy)
  have ndUU' : NonDeg X.val (U ⊔ U') := by
    intro x hx hp
    exact perpS x (sup_le hUS hU'S hx) (fun y hy => hp y (Submodule.mem_sup_left hy))
      (fun y hy => hp y (Submodule.mem_sup_right hy)) (fun y hy => orthogonal_sup_left oUZ oU'Z x hx y hy)
  have dUU' : Module.finrank k U' = Module.finrank k U := InvariantBilinearPairing.pair_dim X.val hX U U' ⟨oUU, oU'U', bUU', ndUU'⟩
  set W₁ := U' ⊓ StableOrthogonalComplement.orth X.val U₂ with hW₁
  set U₂' := U' ⊓ StableOrthogonalComplement.orth X.val W with hU₂'
  have oU₂W₁ : Ort X.val U₂ W₁ := orthogonal_mono (orthogonal_orthogonalComplement _ _) le_rfl inf_le_right
  have oWU₂' : Ort X.val W U₂' := orthogonal_mono (orthogonal_orthogonalComplement _ _) le_rfl inf_le_right
  have perpU : ∀ x, (∀ y ∈ W, x ⬝ᵥ X.val *ᵥ y = 0) → (∀ y ∈ U₂, x ⬝ᵥ X.val *ᵥ y = 0) →
      ∀ y ∈ U, x ⬝ᵥ X.val *ᵥ y = 0 := by
    intro x h1 h3 y hy
    rw [← s0] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    rw [Matrix.mulVec_add, dotProduct_add, h1 a ha, h3 b hb, add_zero]
  have bC : W₁ ⊓ U₂' = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hxU' : x ∈ U' := hx.1.1
    exact perpS x (hU'S hxU') (perpU x (fun y hy => by rw [NormalFormGluing.symm_form _ hX]; exact oWU₂' y hy x hx.2)
      (fun y hy => by rw [NormalFormGluing.symm_form _ hX]; exact oU₂W₁ y hy x hx.1))
      (fun y hy => oU'U' x hxU' y hy) (fun y hy => oU'Z x hxU' y hy)
  have dW₁ : Module.finrank k U' ≤ Module.finrank k W₁ + Module.finrank k U₂ := finrank_inf_orth X.val U₂ U'
  have dU₂' : Module.finrank k U' ≤ Module.finrank k U₂' + Module.finrank k W := finrank_inf_orth X.val W U'
  have dU := Submodule.finrank_sup_add_finrank_inf_eq W U₂
  have dC := Submodule.finrank_sup_add_finrank_inf_eq W₁ U₂'
  rw [s0, b0, finrank_bot] at dU
  rw [bC, finrank_bot] at dC
  have sD : W₁ ⊔ U₂' = U' := Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left) (by omega)
  have perpU' : ∀ x, (∀ y ∈ W₁, x ⬝ᵥ X.val *ᵥ y = 0) → (∀ y ∈ U₂', x ⬝ᵥ X.val *ᵥ y = 0) →
      ∀ y ∈ U', x ⬝ᵥ X.val *ᵥ y = 0 := by
    intro x h1 h3 y hy
    rw [← sD] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    rw [Matrix.mulVec_add, dotProduct_add, h1 a ha, h3 b hb, add_zero]
  have perp5 : ∀ x ∈ S, (∀ y ∈ W, x ⬝ᵥ X.val *ᵥ y = 0) → (∀ y ∈ U₂, x ⬝ᵥ X.val *ᵥ y = 0) →
      (∀ y ∈ W₁, x ⬝ᵥ X.val *ᵥ y = 0) → (∀ y ∈ U₂', x ⬝ᵥ X.val *ᵥ y = 0) →
      (∀ y ∈ Z, x ⬝ᵥ X.val *ᵥ y = 0) → x = 0 :=
    fun x hx a b c d e => perpS x hx (perpU x a b) (perpU' x c d) e
  have iW₁ : Inv r W₁ := fun g v hv => ⟨iU' g v hv.1, StableOrthogonalComplement.orth_inv θ χ r X.val hθ hi U₂ iU₂ g v hv.2⟩
  have iU₂' : Inv r U₂' := fun g v hv => ⟨iU' g v hv.1, StableOrthogonalComplement.orth_inv θ χ r X.val hθ hi W hW.2.1 g v hv.2⟩
  have oWW : Ort X.val W W := orthogonal_mono oUU hWU hWU
  have oW₁W₁ : Ort X.val W₁ W₁ := orthogonal_mono oU'U' inf_le_left inf_le_left
  have oH : Ort X.val (W ⊔ W₁) (U₂ ⊔ U₂' ⊔ Z) :=
    orthogonal_sup_left (orthogonal_sup_right (orthogonal_sup_right (orthogonal_mono oUU hWU hU₂U) oWU₂') (orthogonal_mono oUZ hWU le_rfl))
      (orthogonal_sup_right (orthogonal_sup_right (orthogonal_symm hX oU₂W₁) (orthogonal_mono oU'U' inf_le_left inf_le_left))
        (orthogonal_mono oU'Z inf_le_left le_rfl))
  have o2 := orthogonal_symm hX oH
  have hHS : W ⊔ W₁ ≤ S := sup_le (hWU.trans hUS) (inf_le_left.trans hU'S)
  have hS₁S : U₂ ⊔ U₂' ⊔ Z ≤ S := sup_le (sup_le (hU₂U.trans hUS) (inf_le_left.trans hU'S)) hZS
  refine ⟨W₁, U₂ ⊔ U₂' ⊔ Z, inf_le_left, iW₁, ⟨oWW, oW₁W₁, ?_, ?_⟩, NormalFormDecompositionStep.inv_sup (NormalFormDecompositionStep.inv_sup iU₂ iU₂') iZ, ?_, ?_, oH, ?_⟩
  · exact eq_bot_iff.2 (le_trans (inf_le_inf hWU inf_le_left) bUU'.le)
  · intro x hx hp
    exact perp5 x (hHS hx) (fun y hy => hp y (Submodule.mem_sup_left hy))
      (fun y hy => oH x hx y (Submodule.mem_sup_left (Submodule.mem_sup_left hy)))
      (fun y hy => hp y (Submodule.mem_sup_right hy))
      (fun y hy => oH x hx y (Submodule.mem_sup_left (Submodule.mem_sup_right hy)))
      (fun y hy => oH x hx y (Submodule.mem_sup_right hy))
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    obtain ⟨h1, h3⟩ := hx
    exact perp5 x (hHS h1) (fun y hy => o2 x h3 y (Submodule.mem_sup_left hy))
      (fun y hy => oH x h1 y (Submodule.mem_sup_left (Submodule.mem_sup_left hy)))
      (fun y hy => o2 x h3 y (Submodule.mem_sup_right hy))
      (fun y hy => oH x h1 y (Submodule.mem_sup_left (Submodule.mem_sup_right hy)))
      (fun y hy => oH x h1 y (Submodule.mem_sup_right hy))
  · rw [← hsum, ← s0, ← sD]
    simp only [sup_assoc, sup_comm, sup_left_comm]
  · refine ⟨?_, U₂, U₂', Z, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, le_sup_right, iU₂,
      iU₂', iZ, rfl, orthogonal_mono oU hU₂U (sup_le_sup_right hU₂U Z),
      orthogonal_mono oU' inf_le_left (sup_le_sup_right inf_le_left Z), aZ⟩
    intro x hx hp
    exact perp5 x (hS₁S hx) (fun y hy => o2 x hx y (Submodule.mem_sup_left hy))
      (fun y hy => hp y (Submodule.mem_sup_left (Submodule.mem_sup_left hy)))
      (fun y hy => o2 x hx y (Submodule.mem_sup_right hy))
      (fun y hy => hp y (Submodule.mem_sup_left (Submodule.mem_sup_right hy)))
      (fun y hy => hp y (Submodule.mem_sup_right hy))

end OrthogonalComplementRank
end InvariantFormCancellation
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace InvariantFormTransport

variable {k : Type} [Field k] {n : ℕ}

def eY (Y : GL (Fin n) k) : (Fin n → k) ≃ₗ[k] (Fin n → k) where
  toFun v := Y⁻¹.val *ᵥ v
  invFun v := Y.val *ᵥ v
  map_add' v w := Matrix.mulVec_add _ v w
  map_smul' c v := by simp [Matrix.mulVec_smul]
  left_inv v := by simp [Matrix.mulVec_mulVec]
  right_inv v := by simp [Matrix.mulVec_mulVec]

def tr (Y : GL (Fin n) k) : Submodule k (Fin n → k) ≃o Submodule k (Fin n → k) :=
  Submodule.orderIsoMapComap (eY Y)

theorem mem_tr (Y : GL (Fin n) k) (p : Submodule k (Fin n → k)) (x : Fin n → k) :
    x ∈ tr Y p ↔ Y.val *ᵥ x ∈ p := by
  rw [tr, Submodule.orderIsoMapComap_apply, Submodule.mem_map_equiv]
  rfl

theorem mem_transport_symm_iff (Y : GL (Fin n) k) (p : Submodule k (Fin n → k)) (x : Fin n → k) :
    x ∈ (tr Y).symm p ↔ Y⁻¹.val *ᵥ x ∈ p := Iff.rfl

theorem bil (Y X : Matrix (Fin n) (Fin n) k) (x y : Fin n → k) :
    x ⬝ᵥ (Yᵀ * X * Y) *ᵥ y = (Y *ᵥ x) ⬝ᵥ X *ᵥ (Y *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem normalForm_transport_of_conj {Γ : Type} [Group Γ] (r r' : Γ →* GL (Fin n) k) (Y X : GL (Fin n) k)
    (hY : ∀ g, r' g = Y * r g * Y⁻¹) (hN : PairingNormalForm r' X.val) : PairingNormalForm r (Y.valᵀ * X.val * Y.val) := by
  obtain ⟨U, U', Z, hinv, htop, hoU, hoU', hss, hZ⟩ := hN
  have hc : ∀ g v, Y.val *ᵥ ((r g).val *ᵥ v) = (r' g).val *ᵥ (Y.val *ᵥ v) := by
    intro g v; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hY g]; simp [mul_assoc]
  have hc' : ∀ g v, Y⁻¹.val *ᵥ ((r' g).val *ᵥ v) = (r g).val *ᵥ (Y⁻¹.val *ᵥ v) := by
    intro g v; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hY g]; simp [← mul_assoc]
  have tinv : ∀ p : Submodule k (Fin n → k), (∀ g, ∀ v ∈ p, (r' g).val *ᵥ v ∈ p) →
      ∀ g, ∀ v ∈ tr Y p, (r g).val *ᵥ v ∈ tr Y p := by
    intro p hp g v hv; rw [mem_tr] at hv ⊢; rw [hc]; exact hp g _ hv
  have tinv' : ∀ q : Submodule k (Fin n → k), (∀ g, ∀ v ∈ q, (r g).val *ᵥ v ∈ q) →
      ∀ g, ∀ v ∈ (tr Y).symm q, (r' g).val *ᵥ v ∈ (tr Y).symm q := by
    intro q hq g v hv; rw [mem_transport_symm_iff] at hv ⊢; rw [hc']; exact hq g _ hv
  refine ⟨tr Y U, tr Y U', tr Y Z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hV
    rcases hV with rfl | rfl | rfl
    · exact tinv U (hinv U (by simp))
    · exact tinv U' (hinv U' (by simp))
    · exact tinv Z (hinv Z (by simp))
  · rw [← (tr Y).map_sup, ← (tr Y).map_sup, htop]; exact (tr Y).map_top
  · intro x hx y hy
    rw [← (tr Y).map_sup, mem_tr] at hy; rw [mem_tr] at hx; rw [bil]; exact hoU _ hx _ hy
  · intro x hx y hy
    rw [← (tr Y).map_sup, mem_tr] at hy; rw [mem_tr] at hx; rw [bil]; exact hoU' _ hx _ hy
  · intro V hV hVi
    obtain ⟨V', h1, h2, h3, h4⟩ := hss ((tr Y).symm V) ((tr Y).symm_apply_le.2 hV) (tinv' V hVi)
    refine ⟨tr Y V', (tr Y).monotone h1, tinv V' h2, ?_, ?_⟩
    · have e := congrArg (tr Y) h3
      rwa [(tr Y).map_inf, (tr Y).apply_symm_apply, (tr Y).map_bot] at e
    · have e := congrArg (tr Y) h4
      rwa [(tr Y).map_sup, (tr Y).apply_symm_apply] at e
  · intro V hV hVi hiso
    have hW := hZ ((tr Y).symm V) ((tr Y).symm_apply_le.2 hV) (tinv' V hVi) (fun x hx y hy => by
      rw [mem_transport_symm_iff] at hx hy
      have h0 := hiso _ hx _ hy
      have e : ∀ w, Y.val *ᵥ (Y⁻¹.val *ᵥ w) = w := fun w => by
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      rwa [bil, e, e] at h0)
    rw [← (tr Y).apply_symm_apply V, hW, (tr Y).map_bot]

end InvariantFormTransport

namespace SemisimpleNormalFormStatements

theorem normalForm_transport_holds : NFt := fun _ _ _ _ _ r r' Y X hY hN => InvariantFormTransport.normalForm_transport_of_conj r r' Y X hY hN

end SemisimpleNormalFormStatements
end DeRhamReciprocity
end
end
section

namespace DeRhamReciprocity
namespace InvariantFormAssembly

theorem normalForm_uniqueness_of_parts (ha : SemisimpleNormalFormStatements.NFa) (hb : NormalFormCharTwoSplit.NormalFormCharTwo) : NFu :=
  SemisimpleNormalFormStatements.normalForm_unique_of_parts ha SemisimpleNormalFormStatements.normalForm_transport_holds (NormalFormCharTwoSplit.nFb_of_normalFormCharTwo NormalFormCharTwoSplit.sqp hb)

end InvariantFormAssembly
end DeRhamReciprocity

end
section

namespace DeRhamReciprocity
namespace NormalFormCharTwoSplit

theorem normalFormCharTwo_holds : NormalFormCharTwo :=
  InvariantFormCancellation.NormalFormInduction.normalFormCharTwo_of_parts InvariantFormCancellation.base_holds
    (InvariantFormCancellation.NormalFormDecompositionStep.step_of InvariantFormCancellation.OrthogonalComplementRank.simpleSummandSplitsWithPartner_holds
      (InvariantFormCancellation.of_ab IsotypicForms.ocA_holds IsotypicForms.ocB_holds) InvariantFormCancellation.HyperbolicComplementProjection.hyperbolicSpacesIsometric_holds InvariantFormCancellation.semisimpleCancellation_holds)
    InvariantFormCancellation.NormalFormGluing.glue_holds SemisimpleNormalFormStatements.normalForm_first_statement_holds

end NormalFormCharTwoSplit

theorem nFu_holds : NFu := InvariantFormAssembly.normalForm_uniqueness_of_parts SemisimpleNormalFormStatements.normalForm_first_statement_holds NormalFormCharTwoSplit.normalFormCharTwo_holds

end DeRhamReciprocity

end
