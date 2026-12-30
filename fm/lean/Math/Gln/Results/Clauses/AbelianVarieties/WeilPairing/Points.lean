import Gln.Results.Clauses.AbelianVarieties.Statements.SubgroupSteps
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.Lemmas

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry MonObj Matrix NeronModelInfra GoodReductionJacobian

namespace WeilPairingPoints
variable {k : Type} [Field k] {A : AbelianVariety k}

def str (A : AbelianVariety k) : A.X ⟶ specAlong (algebraMap k k) :=
  Over.homMk A.X.hom ((congrArg (A.X.hom ≫ ·) RiemannForm.specMap_algebraMap_self).trans (Category.comp_id _))

theorem comp_str (x : A.X ⟶ A.X) : x ≫ str A = str A := Over.OverMorphism.ext (Over.w x)

theorem translation_eq (y : A.Pt) : RiemannForm.translation A.X.hom (law A.X) (homAsPoint y) = (𝟙 A.X * (str A ≫ y)).left :=
  (congrArg Subtype.val (toPt_mul (𝟙 A.X) (str A ≫ y))).symm

theorem schemeNsmul_eq (n : ℕ) : (law A.X).schemeNsmul n = (𝟙 A.X ^ n).left := (congrArg Subtype.val (toPt_pow (𝟙 A.X) n)).symm

theorem comp_translation (x : A.X ⟶ A.X) [IsMonHom x] (y : A.Pt) :
    x.left ≫ RiemannForm.translation A.X.hom (law A.X) (homAsPoint (y ≫ x)) = RiemannForm.translation A.X.hom (law A.X) (homAsPoint y) ≫ x.left := by
  rw [translation_eq, translation_eq, ← Over.comp_left, ← Over.comp_left, MonObj.comp_mul, MonObj.mul_comp, Category.comp_id, Category.id_comp, ← Category.assoc, comp_str, Category.assoc]

theorem comp_schemeNsmul (x : A.X ⟶ A.X) [IsMonHom x] (n : ℕ) : x.left ≫ (law A.X).schemeNsmul n = (law A.X).schemeNsmul n ≫ x.left := by
  rw [schemeNsmul_eq, ← Over.comp_left, ← Over.comp_left, MonObj.comp_pow, MonObj.pow_comp, Category.comp_id, Category.id_comp]

def pt (hc : (law A.X).IsCommutative) (y : A.Pt) : (law A.X).AlgPoints hc k := RelativeGroupLaw.AlgPoints.ofPoint (homAsPoint y)

theorem nsmul_pt (hc : (law A.X).IsCommutative) (y : A.Pt) (n : ℕ) : n • pt hc y = 0 ↔ y ^ n = 1 := by
  rw [RelativeGroupLaw.AlgPoints.nsmul_eq_zero_iff, RelativeGroupLaw.isTorsionPoint_def]
  exact (Iff.of_eq (congrArg₂ Eq (toPt_pow y n) (toPt_one (T := specAlong (algebraMap k k)) (X := A.X)))).symm.trans toPt_injective.eq_iff

theorem pt_surjective (hc : (law A.X).IsCommutative) (P : (law A.X).AlgPoints hc k) : ∃ y, pt hc y = P :=
  toPt_surjective (T := specAlong (algebraMap k k)) (X := A.X) (RelativeGroupLaw.AlgPoints.toPoint P)

end WeilPairingPoints

end MainClauses.AbelianCuspForms
