import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.ConjugatedRestriction
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation
namespace CMPairComplexConjugation

theorem exists_conj : ∃ c, GreenbergWilesCohomology.Conj c := by
  obtain ⟨φ⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨c, hc⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (NumberField.ComplexEmbedding.conjugate φ) (Subsingleton.elim _ _)
  exact ⟨c.symm, φ, fun y => congrArg (fun f : Qb →+* ℂ => f y) hc⟩

theorem conj_mem_gal_totallyReal {c : G} (K : Fld) (hc : GreenbergWilesCohomology.Conj c) : c ∈ Gal (kp K) := by
  have h1 : c ∈ (IntermediateField.fixedField (Subgroup.closure {c | GreenbergWilesCohomology.Conj c})).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact (IntermediateField.mem_fixedField_iff _ _).1 hx c (Subgroup.subset_closure hc)
  exact IntermediateField.fixingSubgroup_le inf_le_right h1

theorem nrm {K : Fld} (hK : Fd K) {g : G} (hg : g ∈ Gal (kp K)) {h : G} (hh : h ∈ Gal K) :
    g * h * g⁻¹ ∈ Gal K := by
  by_cases hgK : g ∈ Gal K
  · exact mul_mem (mul_mem hgK hh) (inv_mem hgK)
  · have hF : h ∈ Gal (kp K) := IntermediateField.fixingSubgroup_le hK.1.le hh
    have h1 : g * h ∉ Gal K := fun e => hgK (by
      have : g = (g * h) * h⁻¹ := by group
      rw [this]; exact mul_mem e (inv_mem hh))
    have h2 : g⁻¹ ∉ Gal K := fun e => hgK (by simpa using inv_mem e)
    exact hK.1.two _ (mul_mem hg hF) _ (inv_mem hg) h1 h2

end CMPairComplexConjugation
end FramedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

namespace FramedDeformation

theorem galoisNormalInRealSubfield_holds : CMFieldGaloisLemmas.GaloisNormalInRealSubfield := fun _ hK _ hg _ hh => CMPairComplexConjugation.nrm hK hg hh

theorem exists_complex_conjugation_holds : CMFieldGaloisLemmas.NormalisingElementExists := by
  intro L L' hL hL' _
  obtain ⟨c, hc⟩ := CMPairComplexConjugation.exists_conj
  refine ⟨c, CMPairComplexConjugation.conj_mem_gal_totallyReal L' hc, hL'.1.cx c hc, CMPairComplexConjugation.conj_mem_gal_totallyReal L hc, hL.1.cx c hc, fun g => ⟨fun h =>
    CMPairComplexConjugation.nrm hL' (CMPairComplexConjugation.conj_mem_gal_totallyReal L' hc) h, fun h => ?_⟩⟩
  have := CMPairComplexConjugation.nrm hL' (inv_mem (CMPairComplexConjugation.conj_mem_gal_totallyReal L' hc)) h
  simpa [mul_assoc] using this

end FramedDeformation

end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace BlockProductFrame

section Blk
variable {m : ℕ} {R : Type} [CommRing R]

theorem mul_blocks (A B : BlockMatrix₃ m R) : A * B = Matrix.fromBlocks
    (A.toBlocks₁₁ * B.toBlocks₁₁ + A.toBlocks₁₂ * B.toBlocks₂₁)
    (A.toBlocks₁₁ * B.toBlocks₁₂ + A.toBlocks₁₂ * B.toBlocks₂₂)
    (A.toBlocks₂₁ * B.toBlocks₁₁ + A.toBlocks₂₂ * B.toBlocks₂₁)
    (A.toBlocks₂₁ * B.toBlocks₁₂ + A.toBlocks₂₂ * B.toBlocks₂₂) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks A, ← Matrix.fromBlocks_toBlocks B, Matrix.fromBlocks_multiply]

theorem mul_toBlocks11 (A B : BlockMatrix₃ m R) :
    (A * B).toBlocks₁₁ = A.toBlocks₁₁ * B.toBlocks₁₁ + A.toBlocks₁₂ * B.toBlocks₂₁ := by
  rw [mul_blocks, Matrix.toBlocks_fromBlocks₁₁]

theorem mul_toBlocks12 (A B : BlockMatrix₃ m R) :
    (A * B).toBlocks₁₂ = A.toBlocks₁₁ * B.toBlocks₁₂ + A.toBlocks₁₂ * B.toBlocks₂₂ := by
  rw [mul_blocks, Matrix.toBlocks_fromBlocks₁₂]

theorem mul_toBlocks21 (A B : BlockMatrix₃ m R) :
    (A * B).toBlocks₂₁ = A.toBlocks₂₁ * B.toBlocks₁₁ + A.toBlocks₂₂ * B.toBlocks₂₁ := by
  rw [mul_blocks, Matrix.toBlocks_fromBlocks₂₁]

theorem mul_toBlocks22 (A B : BlockMatrix₃ m R) :
    (A * B).toBlocks₂₂ = A.toBlocks₂₁ * B.toBlocks₁₂ + A.toBlocks₂₂ * B.toBlocks₂₂ := by
  rw [mul_blocks, Matrix.toBlocks_fromBlocks₂₂]

theorem one_toBlocks11₂ : (1 : BlockMatrix₃ m R).toBlocks₁₁ = 1 := by
  ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]

theorem one_toBlocks22₂ : (1 : BlockMatrix₃ m R).toBlocks₂₂ = 1 := by
  ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]

end Blk

section Frame
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l}

theorem frame_of (B C : Matrix (Fin m) (Fin m) (Ql l)) (hB : ∀ a b, B a b ∈ OE E) (hC : ∀ a b, C a b ∈ OE E)
    (hBC : B * C = 1) (hCB : C * B = 1) :
    ∃ β : GL (Fin m) (OE E), β.val.map ((↑) : OE E → Ql l) = B := by
  let Bo : Matrix (Fin m) (Fin m) (OE E) := fun a b => ⟨B a b, hB a b⟩
  let Co : Matrix (Fin m) (Fin m) (OE E) := fun a b => ⟨C a b, hC a b⟩
  have eB : Bo.map ((OE E).subtype) = B := Matrix.ext fun _ _ => rfl
  have eC : Co.map ((OE E).subtype) = C := Matrix.ext fun _ _ => rfl
  have key : ∀ X Y : Matrix (Fin m) (Fin m) (OE E), X.map ((OE E).subtype) * Y.map ((OE E).subtype) = 1 →
      X * Y = 1 := by
    intro X Y h
    apply Matrix.map_injective (f := ((OE E).subtype)) Subtype.val_injective
    show (X * Y).map _ = (1 : Matrix (Fin m) (Fin m) (OE E)).map _
    rw [Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨⟨Bo, Co, key Bo Co (by rw [eB, eC, hBC]), key Co Bo (by rw [eB, eC, hCB])⟩, eB⟩

end Frame

end BlockProductFrame
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation

theorem betaEx_holds : CMFieldGaloisLemmas.BetaEx := by
  intro l _ m L E a r' R' hG hE hint hnorm δ hδ
  have mem : ∀ g ∈ Gal (kp L), ∀ a b, r' g a b ∈ OE E := fun g hg a b => by
    obtain ⟨x, hx⟩ := hint g hg a b
    rw [← hx]; exact x.2
  have hδi : δ⁻¹ ∈ Gal (kp L) := inv_mem hδ
  have sub : ∀ g ∈ Gal L, g ∈ Gal (kp L) := fun g hg => by
    unfold Gal at *
    exact IntermediateField.fixingSubgroup_antitone (show kp L ≤ L from inf_le_left) hg
  have h1 : r' δ * r' δ⁻¹ = 1 := by rw [← hG.hom δ hδ δ⁻¹ hδi, mul_inv_cancel, hG.one]
  have h2 : r' δ⁻¹ * r' δ = 1 := by rw [← hG.hom δ⁻¹ hδi δ hδ, inv_mul_cancel, hG.one]
  have hc : ∀ g ∈ Gal L, δ⁻¹ * g * δ ∈ Gal L := fun g hg => by simpa using hnorm δ⁻¹ hδi g hg
  have conj : ∀ g ∈ Gal L, r' g * r' δ = r' δ * r' (δ⁻¹ * g * δ) := by
    intro g hg
    rw [← hG.hom g (sub g hg) δ hδ, ← hG.hom δ hδ _ (sub _ (hc g hg))]
    congr 1; group
  have gen_eq : ∀ g ∈ Gal L, (gen R' (δ⁻¹ * g * δ)).val = (r' (δ⁻¹ * g * δ)).toBlocks₁₁ :=
    fun g hg => (hE _ (hc g hg)).symm
  by_cases hL : δ ∈ Gal L
  · have hLi : δ⁻¹ ∈ Gal L := inv_mem hL
    have e0 := (hG.ev δ hδ hL).1
    have e1 := (hG.ev δ⁻¹ hδi hLi).1
    obtain ⟨β, hβ⟩ := BlockProductFrame.frame_of (E := E) (r' δ).toBlocks₁₁ (r' δ⁻¹).toBlocks₁₁
      (fun a b => mem δ hδ _ _) (fun a b => mem _ hδi _ _) (by
        have := congrArg Matrix.toBlocks₁₁ h1
        simpa only [BlockProductFrame.mul_toBlocks11, e0, zero_mul, add_zero, BlockProductFrame.one_toBlocks11₂] using this) (by
        have := congrArg Matrix.toBlocks₁₁ h2
        simpa only [BlockProductFrame.mul_toBlocks11, e1, zero_mul, add_zero, BlockProductFrame.one_toBlocks11₂] using this)
    refine ⟨β, by rw [if_pos hL, hβ], fun g hg => ?_⟩
    rw [if_pos hL, hβ, gen_eq g hg]
    have := congrArg Matrix.toBlocks₁₁ (conj g hg)
    simpa only [BlockProductFrame.mul_toBlocks11, (hG.ev g (sub g hg) hg).1, e0, zero_mul, add_zero] using this
  · have hLi : δ⁻¹ ∉ Gal L := fun h => hL (by simpa using inv_mem h)
    have o0 := hG.od δ hδ hL
    have o1 := hG.od δ⁻¹ hδi hLi
    obtain ⟨β, hβ⟩ := BlockProductFrame.frame_of (E := E) (r' δ).toBlocks₂₁ (r' δ⁻¹).toBlocks₁₂
      (fun a b => mem δ hδ _ _) (fun a b => mem _ hδi _ _) (by
        have := congrArg Matrix.toBlocks₂₂ h1
        simpa only [BlockProductFrame.mul_toBlocks22, o0.2, zero_mul, add_zero, BlockProductFrame.one_toBlocks22₂] using this) (by
        have := congrArg Matrix.toBlocks₁₁ h2
        simpa only [BlockProductFrame.mul_toBlocks11, o1.1, zero_mul, zero_add, BlockProductFrame.one_toBlocks11₂] using this)
    refine ⟨β, by rw [if_neg hL, hβ], fun g hg => ?_⟩
    rw [if_neg hL, hβ, gen_eq g hg]
    have := congrArg Matrix.toBlocks₂₁ (conj g hg)
    simpa only [BlockProductFrame.mul_toBlocks21, o0.1, o0.2, mul_zero, zero_mul, zero_add, add_zero] using this

end FramedDeformation

end
end
section

open LocalLiftingRing AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation
namespace DivisibilityExists
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem ex_div {m : ℕ} (c : ℕ) (X : Matrix (Fin m) (Fin m) (Ql l))
    (hX : ∀ a b, X a b ∈ Set.range ((↑) : OE E → Ql l))
    (hN : ∀ a b, ‖(X - 1) a b‖ ≤ ‖(l : Ql l)‖ ^ c) :
    ∃ Z : Matrix (Fin m) (Fin m) (OE E), ∀ a b,
      (((l : OE E) ^ c * Z a b : OE E) : Ql l) = (X - 1) a b := by
  have h : ∀ a b, ∃ z : OE E, (((l : OE E) ^ c * z : OE E) : Ql l) = (X - 1) a b := by
    intro a b
    obtain ⟨o, ho⟩ := hX a b
    let y : OE E := o - (1 : Matrix (Fin m) (Fin m) (OE E)) a b
    have hy : (y : Ql l) = (X - 1) a b := by
      simp only [y, Matrix.sub_apply, ← ho, Matrix.one_apply]
      split_ifs <;> simp
    have hn : ‖(y : Ql l)‖ ≤ ‖(((l : OE E) ^ c : OE E) : Ql l)‖ := by
      rw [hy]; simpa using hN a b
    obtain ⟨z, hz⟩ := dvd_of_norm (a := (l : OE E) ^ c) (b := y) (by simpa using pow_ne_zero c (l_ne (l := l))) hn
    exact ⟨z, by rw [← hy, hz]⟩
  choose Z hZ using h
  exact ⟨Matrix.of Z, fun a b => hZ a b⟩

end DivisibilityExists

theorem conjCongruentOne_holds : FramedDeformation.CMFieldGaloisLemmas.ConjCongruentOne := by
  intro l _ m E c β X hX hN
  obtain ⟨Z, hZ⟩ := DivisibilityExists.ex_div c X hX hN
  let φ := ((OE E).subtype : OE E →+* Ql l).mapMatrix (m := Fin m)
  have hY : φ ((l : OE E) ^ c • Z) = X - 1 := by
    ext a b; simpa [φ] using hZ a b
  refine ⟨1 + β.val * ((l : OE E) ^ c • Z) * (β⁻¹ : GL (Fin m) (OE E)).val, ?_, ?_⟩
  · have e1 : ∀ A : Matrix (Fin m) (Fin m) (OE E), A.map ((↑) : OE E → Ql l) = φ A := fun _ => rfl
    rw [e1, e1, ← map_mul, add_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, one_mul,
      show β.val + β.val * ((l : OE E) ^ c • Z) = β.val * (1 + (l : OE E) ^ c • Z) by
        rw [Matrix.mul_add, Matrix.mul_one], map_mul, map_add, map_one, hY, add_sub_cancel]
  · intro a b
    rw [add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)

end FramedDeformation

end
end
