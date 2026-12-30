import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.ReductionSymplectic
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.FrobeniusEndomorphism

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open CategoryTheory AlgebraicGeometry MonObj
open VersalFamily (Fibre sp)
open VersalFamily.TateModuleReductionWeilPairing (sp_comp)

theorem exists_absoluteFrobenius (p n : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] :
    ∃ A : ∀ T : Over (Spec (.of k)), T.left ⟶ T.left, (∀ T, A T ≫ T.hom = T.hom ≫ sp (iterateFrobenius k p n)) ∧
      ∀ (T U : Over (Spec (.of k))) (x : T ⟶ U), x.left ≫ A U = A T ≫ x.left := by
  have hp : p.Prime := Fact.out
  have hk : (p : k) = 0 := CharP.cast_eq_zero k p
  have h : powCharRingHom k p n hp hk = iterateFrobenius k p n := RingHom.ext fun x => (iterateFrobenius_def ..).symm
  refine ⟨fun T => T.left.frobenius p n hp (MainClauses.AbelianCuspForms.cast_sections hk T), fun T => ?_,
    fun T U x => (Scheme.frobenius_comp x.left p n hp _ _).symm⟩
  have := Scheme.frobenius_comp T.hom p n hp (MainClauses.AbelianCuspForms.cast_sections hk T) (Scheme.natCast_eq_zero_ΓSpec hk)
  rw [Scheme.frobenius_Spec p n hp hk, h] at this
  exact this

theorem lFrob : RelativeFrobeniusMorphism := by
  intro p n _ R k _ _ _ 𝒳 ψ ψ' F F' hψ
  subst hψ
  obtain ⟨A, h₁, h₂⟩ := exists_absoluteFrobenius p n k
  have h₃ : ∀ T : Over (Spec (.of k)), A T ≫ T.hom ≫ sp ψ = T.hom ≫ sp ((iterateFrobenius k p n).comp ψ) := fun T => by
    rw [← Category.assoc, h₁, Category.assoc, sp_comp]
  obtain ⟨π, hπ⟩ := F'.isBase.exists_up F.B.X (A F.B.X ≫ F.pr) (by rw [Category.assoc, F.isBase.isPullback.w, h₃])
  have h₄ : ∀ (T) (x : T ⟶ F.B.X), A T ≫ x.left ≫ F.pr = (x ≫ π).left ≫ F'.pr := fun T x => by
    rw [Over.comp_left, Category.assoc, hπ, ← Category.assoc, ← h₂, Category.assoc]
  refine ⟨π, MainClauses.AbelianCuspForms.isMonHom_of_mul π fun T x y => F'.isBase.hom_ext ?_, fun y => ?_⟩
  · refine (h₄ T _).symm.trans (Eq.trans ?_ (F'.isBase.mul_left T (Over.mk (T.hom ≫ sp ψ)) (A T) (h₃ T) _ _ (F.isBase.down x) (F.isBase.down y)
      (h₄ T x) (h₄ T y)))
    exact congrArg (A T ≫ ·) (F.isBase.mul T x y _ _ rfl rfl).symm
  · have e : sp (algebraMap k k) = 𝟙 _ := Spec.map_id _
    obtain ⟨a, ha, hb⟩ : ∃ a : Spec (.of k) ⟶ Spec (.of k), a ≫ sp (algebraMap k k) = sp (algebraMap k k) ≫ sp (iterateFrobenius k p n) ∧
        a ≫ F.pt y = F'.pt (y ≫ π) := ⟨A (MainClauses.AbelianCuspForms.specAlong (algebraMap k k)), h₁ _, h₄ _ y⟩
    rw [e, Category.comp_id, Category.id_comp] at ha
    rw [← hb, ha]

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
