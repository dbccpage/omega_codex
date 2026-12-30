import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.ReductionSymplectic
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.WeilFiniteField
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.NeronModel

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open CategoryTheory AlgebraicGeometry MonObj
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange)
open VersalFamily (Fibre sp)
open VersalFamily.TateModuleReductionWeilPairing (sp_comp)
open VersalFamily.WeilFiniteFieldFibre (cancel)

namespace AbelianSchemeModel
variable {R O k : Type} [CommRing R] [CommRing O] [Field k] {𝒳 : AbelianScheme R} {φ : R →+* O}

theorem proj_unique {ψ : R →+* k} {M : Model 𝒳 φ} {h : O →+* k} {F : Fibre 𝒳 ψ} {q q' : F.B.X.left ⟶ M.A.X.left}
    (a : M.IsProj h F q) (b : M.IsProj h F q') : q = q' :=
  M.isBase.isPullback.hom_ext (a.1.trans b.1.symm) (a.2.trans b.2.symm)

theorem exists_proj (M : Model 𝒳 φ) (h : O →+* k) (F : Fibre 𝒳 (h.comp φ)) : ∃ q, M.IsProj h F q ∧ IsBaseChange h M.A.X F.B.X q := by
  obtain ⟨q, a, b⟩ := cancel M.isBase F.isBase
  exact ⟨q, ⟨a, b.isPullback.w⟩, b⟩

theorem pt_hom {B : VersalFamily.AV k} (z : B.Pt) : z.left ≫ B.X.hom = 𝟙 (Spec (.of k)) := (Over.w z).trans (Spec.map_id _)

theorem exists_proj_up {O₁ : Type} [CommRing O₁] {i : O →+* O₁} {χ : R →+* O₁} {ψ : R →+* k} {M : Model 𝒳 φ} {N : Model 𝒳 χ}
    {r : N.A.X.left ⟶ M.A.X.left} (hr : r ≫ M.pr = N.pr) (hb : IsBaseChange i M.A.X N.A.X r) {h : O₁ →+* k} {F : Fibre 𝒳 ψ}
    {q : F.B.X.left ⟶ M.A.X.left} (a : M.IsProj (h.comp i) F q) : ∃ q₁, N.IsProj h F q₁ ∧ q₁ ≫ r = q := by
  have hw : q ≫ M.A.X.hom = (F.B.X.hom ≫ sp h) ≫ sp i := by rw [a.2, Category.assoc, sp_comp]
  refine ⟨hb.isPullback.lift q _ hw, ⟨?_, hb.isPullback.lift_snd _ _ _⟩, hb.isPullback.lift_fst _ _ _⟩
  rw [← hr, ← Category.assoc, hb.isPullback.lift_fst, a.1]

end AbelianSchemeModel
open AbelianSchemeModel

theorem lModel : LModel := by
  intro R O _ _ 𝒳 φ φ'
  refine ⟨?_, fun M M' => ⟨?_, fun Ψ hΨ => ⟨?_, fun y hy => ?_, ?_⟩⟩⟩
  · obtain ⟨A, p, hp⟩ := MainClauses.AbelianCuspForms.PModel.exists_baseChange φ 𝒳
    exact ⟨⟨A, p, hp⟩⟩
  · rintro k _ h _ F rfl
    obtain ⟨q, a, b⟩ := exists_proj M h F
    exact ⟨⟨q, a, fun q' a' => proj_unique a' a⟩, fun q' a' => proj_unique a a' ▸ b⟩
  · rintro k _ h _ _ F F' rfl rfl
    obtain ⟨q, a, b⟩ := exists_proj M h F
    obtain ⟨q', a', b'⟩ := exists_proj M' h F'
    obtain ⟨Φ, hΦ, -⟩ := (MainClauses.AbelianCuspForms.base_hom _ _ _ _ _ _ _ q q' b b').2.1 Ψ
    exact ⟨Φ, b.isMonHom b' Ψ Φ hΦ, q, q', a, a', hΦ⟩
  · have hw : y ≫ 𝒳.X.hom = 𝟙 _ ≫ sp φ := hy.trans (Category.id_comp _).symm
    obtain ⟨t, t₁, t₂⟩ : ∃ t : Spec (.of O) ⟶ M.A.X.left, t ≫ M.pr = y ∧ t ≫ M.A.X.hom = 𝟙 _ :=
      ⟨_, M.isBase.isPullback.lift_fst _ _ hw, M.isBase.isPullback.lift_snd _ _ hw⟩
    refine ⟨t ≫ Ψ.left ≫ M'.pr, ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, M'.isBase.isPullback.w, Over.w_assoc, ← Category.assoc, t₂, Category.id_comp]
    · rintro k _ h ψ ψ' F F' Φ z ⟨q, q', a, a', e⟩ hz
      obtain ⟨z₀, z₁, z₂, z₃⟩ : ∃ z₀ : Spec (.of k) ⟶ F.B.X.left, z₀ ≫ F.pr = sp h ≫ y ∧ z₀ ≫ F.B.X.hom = 𝟙 _ ∧
          F'.pt (z ≫ Φ) = (z₀ ≫ Φ.left) ≫ F'.pr := ⟨z.left, hz, pt_hom z, rfl⟩
      have e₁ : z₀ ≫ q = sp h ≫ t := M.isBase.isPullback.hom_ext (by rw [Category.assoc, Category.assoc, a.1, t₁, z₁]) (by
        rw [Category.assoc, Category.assoc, a.2, t₂, ← Category.assoc, z₂, Category.id_comp, Category.comp_id])
      rw [z₃, ← a'.1, Category.assoc, ← Category.assoc Φ.left, e, Category.assoc, ← Category.assoc, e₁, Category.assoc]
  · rintro O₁ _ i _ _ N N' rfl rfl
    obtain ⟨r, c, b⟩ := cancel M.isBase N.isBase
    obtain ⟨r', c', b'⟩ := cancel M'.isBase N'.isBase
    obtain ⟨Ψ₁, h₁, -⟩ := (MainClauses.AbelianCuspForms.base_hom _ _ _ _ _ _ _ r r' b b').2.1 Ψ
    refine ⟨Ψ₁, b.isMonHom b' Ψ Ψ₁ h₁, ?_⟩
    rintro k _ h ψ ψ' F F' Φ ⟨q, q', a, a', e⟩
    obtain ⟨q₁, a₁, rfl⟩ := exists_proj_up c b a
    obtain ⟨q₂, a₂, rfl⟩ := exists_proj_up c' b' a'
    refine ⟨q₁, q₂, a₁, a₂, b'.isPullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, e, Category.assoc, Category.assoc, h₁]
    · rw [Category.assoc, Category.assoc, a₂.2, Over.w, a₁.2, Over.w_assoc]

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
