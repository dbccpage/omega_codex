import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.Uniformisation

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix NeronModelInfra GoodReductionJacobian
open ShtukaTheory.Abelian (HomologyBasisIndex intMat)
open MainClauses.AbelianCuspForms (AbelianScheme Analytic law homAsPoint specAlongRingHom)
open scoped ComplexConjugate

namespace AbelianHomLatticeLinearLift

theorem exists_lift (g' : ℕ) (B' : AV ℂ) (hg : SmoothOfRelativeDimension g' B'.X.hom) :
    ∃ e : Multiplicative (Fin g' → ℂ) →* B'.Pt, ∀ (g : ℕ) (B : AV ℂ) (u : Unif B g) (Φ : B.X ⟶ B'.X), IsMonHom Φ →
      ∃ T : E g →ₗ[ℂ] (Fin g' → ℂ), ∀ w, e (.ofAdd (T w)) = u.e (.ofAdd w) ≫ Φ := by
  obtain ⟨hA, hc, -, hd⟩ := MainClauses.AbelianCuspForms.to_bundle.1 ℂ B'
  obtain ⟨Λ, e₀, ⟨b, hb⟩, he, hAN, hCOV⟩ := hA.exists_submodule_pointEquiv_quotient_differentiableOn_appLE (law B'.X) hc (hd g' hg)
  have hpts : ∀ A : AV ℂ, ∃ c : A.Pt ≃ SchemeHomOver (𝟙 _) A.X.hom, (∀ x, (c x).1 = x.left) ∧ ∀ x y, c (x * y) = (law A.X).mul (𝟙 _) (c x) (c y) :=
    fun A => MainClauses.AbelianCuspForms.exists_unit_points A.X _ (RiemannForm.specMap_algebraMap_self (k := ℂ))
  obtain ⟨c', hc1', hc2'⟩ := hpts B'
  let e : Multiplicative (Fin g' → ℂ) →* B'.Pt := MonoidHom.mk' (fun v => c'.symm (e₀.symm (QuotientAddGroup.mk v.toAdd))) fun v w => by
    apply c'.injective
    apply e₀.injective
    rw [hc2', he]
    simp
  have hv : ∀ v, e₀ (c' (e (.ofAdd v))) = QuotientAddGroup.mk v := fun v => by simp [e]
  refine ⟨e, fun g B u Φ hΦ => ?_⟩
  obtain ⟨c, hc1, hc2⟩ := hpts B
  let a : (Fin g → ℂ) →+ Additive B.Pt := (MonoidHom.toAdditiveRight u.e).comp (WithLp.addEquiv 2 (Fin g → ℂ)).symm.toAddMonoidHom
  have hs : Function.Surjective a := fun y => by
    obtain ⟨w, hw⟩ := u.surjective y.toMul
    exact ⟨w.toAdd.ofLp, congrArg Additive.ofMul hw⟩
  let Λ' : Submodule ℤ (Fin g → ℂ) := AddSubgroup.toIntSubmodule a.ker
  let q : ((Fin g → ℂ) ⧸ Λ'.toAddSubgroup) ≃+ Additive B.Pt := QuotientAddGroup.quotientKerEquivOfSurjective a hs
  let e₁ : SchemeHomOver (𝟙 _) B.X.hom ≃ ((Fin g → ℂ) ⧸ Λ'.toAddSubgroup) := (c.symm.trans Additive.ofMul).trans q.symm.toEquiv
  have h1 : ∀ v : Fin g → ℂ, e₁.symm (QuotientAddGroup.mk v) = c (u.e (.ofAdd (WithLp.toLp 2 v))) := fun v => rfl
  have hl' : (fun v : Fin g → ℂ => (u.e (.ofAdd (WithLp.toLp 2 v))).left) = fun v : Fin g → ℂ => (e₁.symm (QuotientAddGroup.mk v)).1 :=
    funext fun v => by rw [h1, hc1]
  have he₁ : ∀ P Q, e₁ ((law B.X).mul (𝟙 _) P Q) = e₁ P + e₁ Q := fun P Q => by
    obtain ⟨x, rfl⟩ := c.surjective P
    obtain ⟨y, rfl⟩ := c.surjective Q
    rw [← hc2]
    simp [e₁]
  have hAN₁ : Analytic fun v : Fin g → ℂ => (e₁.symm (QuotientAddGroup.mk v)).1 := hl' ▸ u.analytic
  obtain ⟨T, ⟨-, hT⟩, -⟩ := RelativeGroupLaw.existsUnique_linearMap_forall_pointEquiv_mapPt_eq_of_differentiableOn_appLE (law B.X) (law B'.X) Λ' Λ e₁ e₀
    ⟨b, hb⟩ he₁ he hAN₁ hAN hCOV
    (exists_finset_forall_pointEquiv_eq_coe_mem_ball_of_differentiableOn_appLE_of_isSeparated Λ e₀ ⟨b, hb⟩ hAN) Φ.left (Over.w Φ)
    fun P Q => ((MainClauses.AbelianCuspForms.law_spec ℂ B.X).2.2 B'.X Φ).1 hΦ _ P Q
  refine ⟨T ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin g → ℂ)).toLinearMap, fun w => c'.injective (e₀.injective ?_)⟩
  rw [hv]
  refine (hT (c (u.e (.ofAdd w))) w.ofLp (by rw [← e₁.eq_symm_apply, h1])).symm.trans (congrArg e₀ (Subtype.ext ?_))
  change (c _).1 ≫ Φ.left = _
  rw [hc1, hc1']
  rfl

theorem eq_zero_of_line {g : ℕ} {B : AV ℂ} (u : Unif B g) (w : E g) (h : ∀ t : ℝ, u.e (.ofAdd (t • w)) = 1) : w = 0 := by
  obtain ⟨a, rfl⟩ := u.period.surjective w
  rw [u.period.map_eq_zero_iff]
  funext i
  by_contra hi
  obtain ⟨k, hk⟩ := (u.ker ((1 / (2 * a i)) • a)).1 (by rw [map_smul]; exact h _) i
  have hi' : a i ≠ 0 := hi
  have h2 : (1 : ℝ) = 2 * k := by
    rw [← hk, Pi.smul_apply, smul_eq_mul]
    field_simp
  have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

end AbelianHomLatticeLinearLift
open AbelianHomLatticeLinearLift

theorem linear : LLinear := by
  intro g g' B B' u u' Φ _ hg' hΦ
  obtain ⟨e, he⟩ := exists_lift g' B' hg'
  obtain ⟨T, hT⟩ := he g B u Φ hΦ
  obtain ⟨S, hS⟩ := he g' B' u' (𝟙 _) inferInstance
  have hinj : Function.Injective S := (injective_iff_map_eq_zero S).2 fun w hw => eq_zero_of_line u' w fun t => by
    rw [← Category.comp_id (u'.e _), ← hS, S.map_smul_of_tower, hw, smul_zero, ofAdd_zero, map_one]
  let S' : E g' ≃ₗ[ℂ] (Fin g' → ℂ) := S.linearEquivOfInjective hinj (by simp)
  let L : E g →ₗ[ℂ] E g' := S'.symm.toLinearMap ∘ₗ T
  have hL : ∀ w, u'.e (.ofAdd (L w)) = u.e (.ofAdd w) ≫ Φ := fun w => by
    rw [← Category.comp_id (u'.e _), ← hS, ← hT]
    exact congrArg (fun v => e (.ofAdd v)) (S'.apply_symm_apply _)
  let M : (HomologyBasisIndex g → ℝ) →ₗ[ℝ] (HomologyBasisIndex g' → ℝ) := u'.period.symm.toLinearMap ∘ₗ L.restrictScalars ℝ ∘ₗ u.period.toLinearMap
  have hM : ∀ a, u'.period (M a) = L (u.period a) := fun a => u'.period.apply_symm_apply _
  have hint : ∀ i j, ∃ k : ℤ, M (Pi.single j 1) i = k := fun i j => by
    refine (u'.ker _).1 ?_ i
    rw [hM, hL, (u.ker _).2 fun l => ⟨if l = j then 1 else 0, by simp [Pi.single_apply]⟩, MonObj.one_comp]
  choose f hf using hint
  refine ⟨Matrix.of f, LinearMap.toContinuousLinearMap L, fun a => ?_, hL⟩
  have : intMat ℝ (Matrix.of f) = LinearMap.toMatrix' M := by
    ext i j
    rw [LinearMap.toMatrix'_apply, hf]
    rfl
  rw [this, LinearMap.toMatrix'_mulVec, hM]
  rfl

end AbelianMotives.ClassicalResults₂.VersalFamily
