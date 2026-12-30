import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.Uniformisation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ComplexUniformization.JacobianHomomorphismOfLatticeMap

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix NeronModelInfra GoodReductionJacobian
open ShtukaTheory.Abelian (HomologyBasisIndex intMat)
open MainClauses.AbelianCuspForms (AbelianScheme Analytic law homAsPoint specAlongRingHom)
open scoped ComplexConjugate

namespace ChowLatticeHom

theorem exists_unif {g : ℕ} (B : AV ℂ) (Λ : Submodule ℤ (Fin g → ℂ)) (e₀ : SchemeHomOver (𝟙 _) B.X.hom ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup))
    (hb : ∃ b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ), Λ = Submodule.span ℤ (Set.range b))
    (he : ∀ P Q, e₀ ((law B.X).mul (𝟙 _) P Q) = e₀ P + e₀ Q) (hAN : Analytic fun v : Fin g → ℂ => (e₀.symm (QuotientAddGroup.mk v)).1) :
    ∃ u : Unif B g, (∀ w, (u.e (.ofAdd w)).left = (e₀.symm (QuotientAddGroup.mk w.ofLp)).1) ∧ ∀ w, u.e (.ofAdd w) = 1 ↔ w.ofLp ∈ Λ := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc1, hc2⟩ : ∃ c : B.Pt ≃ SchemeHomOver (𝟙 _) B.X.hom, (∀ x, (c x).1 = x.left) ∧ ∀ x y, c (x * y) = (law B.X).mul (𝟙 _) (c x) (c y) :=
    MainClauses.AbelianCuspForms.exists_unit_points B.X _ (RiemannForm.specMap_algebraMap_self (k := ℂ))
  let e : Multiplicative (E g) →* B.Pt := MonoidHom.mk' (fun v => c.symm (e₀.symm (QuotientAddGroup.mk v.toAdd.ofLp))) fun v w => by
    apply c.injective
    apply e₀.injective
    rw [hc2, he]
    simp
  have hv : ∀ v, e₀ (c (e (.ofAdd v))) = QuotientAddGroup.mk v.ofLp := fun v => by simp [e]
  have hl : ∀ w, (e (.ofAdd w)).left = (e₀.symm (QuotientAddGroup.mk w.ofLp)).1 := fun v => by
    rw [← hc1, ← hv, Equiv.symm_apply_apply]
  have hk : ∀ w, e (.ofAdd w) = 1 ↔ w.ofLp ∈ Λ := fun w => by
    rw [← map_one e, ← c.injective.eq_iff, ← e₀.injective.eq_iff, hv, ← ofAdd_zero, hv]
    exact QuotientAddGroup.eq_zero_iff w.ofLp
  let b' : Module.Basis (HomologyBasisIndex g) ℝ (Fin g → ℂ) := b.reindex ((finCongr (two_mul g)).trans finSumFinEquiv.symm)
  refine ⟨⟨b'.equivFun.symm.trans (WithLp.linearEquiv 2 ℝ (Fin g → ℂ)).symm, e, fun y => ?_, fun a => ?_, ?_⟩, hl, hk⟩
  · obtain ⟨v, h⟩ := QuotientAddGroup.mk_surjective (e₀ (c y))
    exact ⟨.ofAdd (WithLp.toLp 2 v), c.injective (e₀.injective ((hv _).trans h))⟩
  · rw [hk, hb, ← b.range_reindex ((finCongr (two_mul g)).trans finSumFinEquiv.symm), Module.Basis.mem_span_iff_repr_mem]
    refine forall_congr' fun i => exists_congr fun k => ?_
    have : b'.repr (b'.equivFun.symm a) i = a i := by rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [← this]
    exact eq_comm
  · exact (funext fun v => hl (WithLp.toLp 2 v) :
      (fun v : Fin g → ℂ => (e (.ofAdd (WithLp.toLp 2 v))).left) = fun v : Fin g → ℂ => (e₀.symm (QuotientAddGroup.mk v)).1) ▸ hAN

end ChowLatticeHom
open ChowLatticeHom

theorem chow (h₁ : LLinear) : ChowLatticeMapIsHomomorphism := by
  intro g g' B B' u u' f L hg hg' hL
  obtain ⟨hA, hc, -, hd⟩ := MainClauses.AbelianCuspForms.to_bundle.1 ℂ B
  obtain ⟨hA', hc', -, hd'⟩ := MainClauses.AbelianCuspForms.to_bundle.1 ℂ B'
  obtain ⟨Λ, e₀, hb, he, hAN, hCOV⟩ := hA.exists_submodule_pointEquiv_quotient_differentiableOn_appLE (law B.X) hc (hd g hg)
  obtain ⟨Λ', e₀', hb', he', hAN', hCOV'⟩ := hA'.exists_submodule_pointEquiv_quotient_differentiableOn_appLE (law B'.X) hc' (hd' g' hg')
  obtain ⟨u₀, hl, hk⟩ := exists_unif B Λ e₀ hb he hAN
  obtain ⟨u₀', hl', hk'⟩ := exists_unif B' Λ' e₀' hb' he' hAN'
  obtain ⟨-, A, -, hAe⟩ := h₁ g g B B u₀ u (𝟙 _) hg hg inferInstance
  obtain ⟨-, A', -, hAe'⟩ := h₁ g' g' B' B' u' u₀' (𝟙 _) hg' hg' inferInstance
  simp only [Category.comp_id] at hAe hAe'
  have hker : ∀ w, u.e (.ofAdd w) = 1 → u'.e (.ofAdd (L w)) = 1 := fun w hw => by
    obtain ⟨a, rfl⟩ := u.period.surjective w
    choose k hk using (u.ker a).1 hw
    rw [hL]
    refine (u'.ker _).2 fun i => ⟨(f *ᵥ k) i, ?_⟩
    simp [Matrix.mulVec, dotProduct, hk]
  let T : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ) := (WithLp.linearEquiv 2 ℂ (Fin g' → ℂ)).toLinearMap ∘ₗ A'.toLinearMap ∘ₗ L.toLinearMap ∘ₗ A.toLinearMap ∘ₗ
    (WithLp.linearEquiv 2 ℂ (Fin g → ℂ)).symm.toLinearMap
  have hT : Λ.toAddSubgroup ≤ Λ'.toAddSubgroup.comap T.toAddMonoidHom := fun v hv =>
    (hk' (A' (L (A (WithLp.toLp 2 v))))).1 ((hAe' _).trans (hker _ ((hAe _).trans ((hk (WithLp.toLp 2 v)).2 hv))))
  obtain ⟨s, hs, hmul, hpt⟩ := hA.exists_hom_mapPt_eq_pointEquiv_symm_quotientMap_of_le_comap (law B.X) (law B'.X) hA' (hd g hg) (hd' g' hg')
    Λ Λ' e₀ e₀' hb hb' he he' hAN hAN' hCOV hCOV' T hT
  let Φ : B.X ⟶ B'.X := Over.homMk s hs
  refine ⟨Φ, ((MainClauses.AbelianCuspForms.law_spec ℂ B.X).2.2 B'.X Φ).2 fun t x y => hmul t x y, fun w => ?_⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, u₀.e (.ofAdd w₀) = u.e (.ofAdd w) := u₀.surjective _
  have h2 : u'.e (.ofAdd (L w)) = u'.e (.ofAdd (L (A w₀))) := by
    rw [← div_eq_one, ← map_div, ← ofAdd_sub, ← map_sub]
    refine hker _ ?_
    rw [ofAdd_sub, map_div, hAe, hw₀, div_self']
  rw [h2, ← hAe', ← hw₀]
  refine Over.OverMorphism.ext ?_
  change _ = (u₀.e (.ofAdd w₀)).left ≫ s
  rw [hl, hl']
  have := congrArg Subtype.val (hpt (e₀.symm (QuotientAddGroup.mk w₀.ofLp)))
  simp only [Equiv.apply_symm_apply] at this
  exact this.symm

end AbelianMotives.ClassicalResults₂.VersalFamily
