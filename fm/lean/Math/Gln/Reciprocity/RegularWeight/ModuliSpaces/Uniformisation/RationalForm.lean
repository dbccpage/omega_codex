import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.ComplexTorusLattice
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ComplexStructure
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
noncomputable section
namespace IwahoriModel.UnIff
open _root_.MiddleDegreeVanishing.UnIff (IsLimitOfIntegers split)
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F)
theorem chi_surj : Function.Surjective c.χ := fun x => by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hd : (Module.finrank ℚ F : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  refine ⟨algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (algebraMap ℚ F (r / Module.finrank ℚ F)), ?_⟩
  rw [c.χ_rat, Algebra.trace_algebraMap]
  simp only [nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hd]
theorem character_mul_eq_zero_of_profiniteInt {ε : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (hε : IsLimitOfIntegers ε) {a : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (ha : c.χ a = 0) : c.χ (ε * a) = 0 := by
  obtain ⟨N, hN, hNa⟩ := DefiniteUnitaryGroup.den_ad a
  obtain ⟨m, r, hr, e⟩ := hε N hN
  have e1 : ε * a = m • a + r * (N • a) := by
    have : ε = (m : AutomorphicRepresentationsGL.FiniteAdeles₄ F) + (N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * r := by rw [← e]; ring
    rw [this, zsmul_eq_mul, nsmul_eq_mul]; ring
  rw [e1, map_add, map_zsmul, ha, smul_zero, zero_add]
  exact c.χ_int _ (mul_mem hr hNa)
theorem exists_addHom_character_mul {ε : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (hε : IsLimitOfIntegers ε) :
    ∃ G : _root_.UnitaryShimuraModels.RatModInt →+ _root_.UnitaryShimuraModels.RatModInt, ∀ a, G (c.χ a) = c.χ (ε * a) := by
  let s := Function.surjInv (chi_surj c)
  have hs : ∀ x, c.χ (s x) = x := Function.surjInv_eq _
  have h0 : ∀ a b, c.χ a = c.χ b → c.χ (ε * a) = c.χ (ε * b) := fun a b h => by
    have := character_mul_eq_zero_of_profiniteInt c hε (a := a - b) (by rw [map_sub, h, sub_self])
    rwa [mul_sub, map_sub, sub_eq_zero] at this
  refine ⟨AddMonoidHom.mk' (fun x => c.χ (ε * s x)) fun x y => ?_, fun a => h0 _ _ (hs _)⟩
  rw [← map_add, ← mul_add]
  exact h0 _ _ (by rw [map_add, hs, hs, hs])
theorem exists_addEquiv_character_mul {ε ε' : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (hε : IsLimitOfIntegers ε) (hε' : IsLimitOfIntegers ε') (h : ε * ε' = 1) :
    ∃ u : _root_.UnitaryShimuraModels.RatModInt ≃+ _root_.UnitaryShimuraModels.RatModInt, ∀ a, c.χ (ε * a) = u (c.χ a) := by
  obtain ⟨G, hG⟩ := exists_addHom_character_mul c hε
  obtain ⟨G', hG'⟩ := exists_addHom_character_mul c hε'
  refine ⟨{ toFun := G, invFun := G', left_inv := fun x => ?_, right_inv := fun x => ?_, map_add' := map_add G },
    fun a => (hG a).symm⟩
  · obtain ⟨a, rfl⟩ := chi_surj c x
    rw [hG, hG', ← mul_assoc, mul_comm ε', h, one_mul]
  · obtain ⟨a, rfl⟩ := chi_surj c x
    rw [hG', hG, ← mul_assoc, h, one_mul]
theorem star_algebraMap_finiteAdele₂ (a : F) : star (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (star a) := (UnitaryLift.cA F).ext a
theorem hermitianForm_adelicEmbedding (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) : star (rationalToAdelicVector y) ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ rationalToAdelicVector y') =
    algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r F *ᵥ y')) := by
  have hS : UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) = (UnitaryLift.EvenFormMatrix Rank.r F).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
    rw [UnitaryLift.EvenFormMatrix, UnitaryLift.EvenFormMatrix, fromBlocks_map]; simp
  rw [RingHom.map_dotProduct, hS]
  congr 1
  · funext i; simp [rationalToAdelicVector, star_algebraMap_finiteAdele₂]
  · funext i; rw [Function.comp_apply, RingHom.map_mulVec]; rfl
theorem form_split (x : GUa F) : ∃ (q : ℚ) (u : _root_.UnitaryShimuraModels.RatModInt ≃+ _root_.UnitaryShimuraModels.RatModInt), 0 < q ∧ ∀ y y',
    c.D.ψ (thetaX c x y) (thetaX c x y') = u (((q * Algebra.trace ℚ F (scaledHermitianForm c y y') : ℚ) : ℚ) : _root_.UnitaryShimuraModels.RatModInt) := by
  obtain ⟨ν, hν⟩ := (x⁻¹ : GUa F).2
  obtain ⟨q, ε, ε', hq, h1, h2, h3, h4⟩ := MiddleDegreeVanishing.UnIff.split (k := F) ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F)
    (((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ν : UnitarySimilitudeShimura.RationalFiniteAdeles F).2 (((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F)).2
    (by rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Subring.coe_one]) one_ne_zero
  obtain ⟨u, hu⟩ := exists_addEquiv_character_mul c h1 h2 h3
  refine ⟨q, u, by simpa using hq, fun y y' => ?_⟩
  set X := (x⁻¹ : GUa F).1.val
  have e1 : star (X *ᵥ rationalToAdelicVector y) ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ (X *ᵥ rationalToAdelicVector y')) =
      ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r F *ᵥ y')) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hν, smul_mulVec,
      dotProduct_smul, smul_eq_mul, hermitianForm_adelicEmbedding]
  rw [c.ψ_eq]
  simp only [thetaX, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.apply_symm_apply]
  rw [e1, h4, scaledHermitianForm, show algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) c.ξ * (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (q : F) * ε *
      algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r F *ᵥ y'))) = ε * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((q : F) * (c.ξ *
      (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r F *ᵥ y')))) by rw [map_mul, map_mul]; ring, hu, c.χ_rat]
  congr 1
  rw [show ((q : F) * (c.ξ * (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r F *ᵥ y')))) = q • (c.ξ * (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r F *ᵥ y'))) by
    rw [Rat.smul_def], map_smul, smul_eq_mul]
end IwahoriModel.UnIff
