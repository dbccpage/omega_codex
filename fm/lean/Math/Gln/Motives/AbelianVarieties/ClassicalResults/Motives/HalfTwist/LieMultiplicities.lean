import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.LieTrace
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.HomologyAndWeil

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory AlgebraicGeometry MonObj Matrix
open MainClauses.AbelianCuspForms NumberField Module Polynomial

namespace LieAux

open HomologyLatticeEndomorphisms in
theorem lattice_holds : St_lattice := by
  intro K _ _ A
  have hc := coordinates
  have hi := induced
  obtain ⟨g, r, hdim, hT⟩ := homology_and_weil_holds.homology K A
  obtain ⟨ρ, S, -, hS⟩ := hT 2
  refine ⟨⟨g, r, hdim, fun φ ψ h h' hr => ?_, fun φ ψ h h' => ?_, fun φ ψ h h' => ?_, ?_, fun ℓ _ => ?_⟩⟩
  · rw [← mul_inv_eq_one]
    refine (homology_and_weil_holds.classical K).torsion A A 2 _ Nat.prime_two (hom_mul h (hom_inv h')) fun y hy => ?_
    obtain ⟨a, rfl⟩ := (S.range y).2 hy
    rw [MonObj.comp_mul, GrpObj.comp_inv, hS φ h a, hS ψ h' a, hr, mul_inv_cancel]
  · apply cast_inj (ℓ := 2)
    refine induces_unique hc hi S (hom_mul h h') (hS _ (hom_mul h h')) fun a => ?_
    rw [MonObj.comp_mul, hS φ h a, hS ψ h' a, ← S.point_add, Matrix.map_add _ Int.cast_add, map_add, LinearMap.add_apply]
  · apply cast_inj (ℓ := 2)
    refine induces_unique hc hi S (hom_comp h h') (hS _ (hom_comp h h')) fun a => ?_
    have := Matrix.map_mul (L := r ψ) (M := r φ) (f := Int.castRingHom ℚ_[2])
    simp only [Int.coe_castRingHom] at this
    rw [← Category.assoc, hS φ h a, hS ψ h', this, Matrix.toLin'_mul, LinearMap.comp_apply]
  · apply cast_inj (ℓ := 2)
    refine induces_unique hc hi S hom_id (hS _ hom_id) fun a => ?_
    rw [Category.comp_id, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.toLin'_one, LinearMap.id_apply]
  · obtain ⟨ρ', S', hρ', hS'⟩ := hT ℓ
    refine ⟨⟨((hc K ℓ A).2 _ ρ' S').choose⟩, fun T => ?_⟩
    obtain ⟨e, he, hg⟩ := HomologyLatticeEndomorphisms.compare hc hi S' T
    refine ⟨continuous_of hρ' T.ρ e hg, e, fun φ h x => ?_⟩
    rw [he, he, hS' φ h x, Matrix.toLin'_apply]

theorem centre_field_holds : St_centre_field := centre_field (division homology_and_weil_holds.classical) lattice_holds end_free

open LieAlgebraEigenspaces in
theorem lieDim_along {K : Type} [Field K] [Algebra K ℂ] (P : Pair K ℂ) [NumberField P.E]
    (hq : ∀ a, ∃ (m : ℕ) (e : P.A.Centre), 0 < m ∧ m • a = P.toImageField e) {g : ℕ} (𝔇 : LieData P.A.X (Fin g → K)) (δ : P.E →+* Matrix (Fin g) (Fin g) K)
    (hδ : ∀ e : P.A.Centre, 𝔇.Induces e.1 (Matrix.toLin' (δ (P.toImageField e)))) (ψ : P.E →+* ℂ) :
    (Hodge.along P ψ).LieDim (algebraMap K ℂ) (finrank ℂ (space (dual (algebraMap K ℂ) δ) ψ)) := by
  set V := space (dual (algebraMap K ℂ) δ) ψ with hV
  let B := (Module.finBasis ℂ V).equivFun.symm
  let L : (Fin (finrank ℂ V) → ℂ) →ₗ[ℂ] ((Fin g → K) →ₗ[K] ℂ) := (form g).toLinearMap ∘ₗ V.subtype ∘ₗ B.toLinearMap
  have hL : Function.Injective L := (form g).injective.comp (V.injective_subtype.comp B.injective)
  have key : ∀ v : Fin g → ℂ, v ∈ V ↔ ∀ e : P.A.Centre, (𝔇.i ℂ (form g v) ≫ e.1).left = scale (ψ (P.toImageField e)) ≫ (𝔇.i ℂ (form g v)).left := by
    intro v
    have h : ∀ e : P.A.Centre, (𝔇.i ℂ (form g v) ≫ e.1).left = scale (ψ (P.toImageField e)) ≫ (𝔇.i ℂ (form g v)).left ↔
        dual (algebraMap K ℂ) δ (P.toImageField e) *ᵥ v = ψ (P.toImageField e) • v := by
      intro e
      rw [← hδ e, ← i_smul, form_comp, ← map_smul]
      exact ⟨fun h => (form g).injective (𝔇.inj ℂ (Over.OverMorphism.ext h)), fun h => congrArg (fun u => (𝔇.i ℂ (form g u)).left) h⟩
    rw [hV, mem_space]
    refine ⟨fun hv e => (h e).2 (hv _), fun hv a => ?_⟩
    obtain ⟨m, e, hm, he⟩ := hq a
    have := (h e).1 (hv e)
    rw [← he, map_nsmul, map_nsmul, Matrix.smul_mulVec, smul_assoc, ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at this
    exact smul_right_injective _ (by exact_mod_cast hm.ne') this
  refine ⟨MonoidHom.mk' (fun x => 𝔇.i ℂ (L x.toAdd)) fun x y => ?_, fun x y h => hL (𝔇.inj ℂ h), fun c x => ?_, fun y => ⟨?_, ?_⟩⟩
  · rw [toAdd_mul, map_add]
    exact (lie_add K _ _ 𝔇).1 ℂ _ _
  · change (𝔇.i ℂ (L (c • x))).left = scale c ≫ (𝔇.i ℂ (L x)).left
    rw [map_smul, i_smul]
  · rintro ⟨x, rfl⟩
    exact ⟨(mem_range 𝔇 lie_add _).1 ⟨_, rfl⟩, (key _).1 (B x.toAdd).2⟩
  · rintro ⟨h, h'⟩
    obtain ⟨l, rfl⟩ := (mem_range 𝔇 lie_add y).2 h
    obtain ⟨v, rfl⟩ := (form g).surjective l
    obtain ⟨x, hx⟩ := B.surjective ⟨v, (key v).2 h'⟩
    refine ⟨.ofAdd x, ?_⟩
    change 𝔇.i ℂ (form g (B x).1) = _
    rw [hx]

end LieAux
open LieAux LieAlgebraEigenspaces

theorem stLieDim : StLieDim := by
  classical
  intro K _ _ Q _ τ
  let : Algebra K ℂ := τ.toAlgebra
  obtain ⟨Λ⟩ := lattice_holds K Q.A
  obtain ⟨-, -, -, hq, -⟩ := (centre_field_holds K).1 Q Λ
  obtain ⟨g, hg, -⟩ := dimension K Q.A
  obtain ⟨𝔇⟩ := lie_free K Q.A.X g hg
  obtain ⟨δ, hδ⟩ := exists_action lie_add lattice_holds centre_field_holds Q 𝔇
  have hm : ∀ ψ, (Hodge.along Q ψ).LieDim τ (finrank ℂ (space (dual τ δ) ψ)) := lieDim_along Q hq 𝔇 δ fun e => (hδ e _).2 rfl
  obtain ⟨w, hw, hc⟩ := MainClauses.AbelianCuspForms.diagonal Q.E ℂ g (dual τ δ)
  refine ⟨_, fun ψ x => ⟨fun h => (lieDim_le h (hm ψ)).antisymm (lieDim_le (hm ψ) h), fun h => h ▸ hm ψ⟩, fun e g' 𝔈 E hE => ?_⟩
  have := e.2.1
  have h1 : τ (δ (Q.toImageField e)).trace = (dual τ δ (Q.toImageField e)).trace := map_sum τ _ _
  rw [trace_eq 𝔈 𝔇 e.1 hE ((hδ e _).2 rfl), h1, Matrix.trace_eq_neg_charpoly_nextCoeff, hw, prod_X_sub_C_nextCoeff, neg_neg,
    ← Finset.sum_fiberwise' Finset.univ w fun ψ => ψ (Q.toImageField e)]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [← hc ψ, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_const, nsmul_eq_mul]

end AbelianMotives.ClassicalResults₂.HalfTwist₂
