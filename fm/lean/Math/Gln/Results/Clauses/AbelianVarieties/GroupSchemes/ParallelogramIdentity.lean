import Gln.Results.Clauses.AbelianVarieties.Statements.SubgroupSteps
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.InvertibleSheaf.CubePullbackFormulaMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianMultiplicationDegreeInvertible
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.TrivialOverFieldMonoidal

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry MonObj

namespace ParallelogramIdentity

theorem geometricallyConnected {X S : Scheme.{0}} (f : X ⟶ S) [GeometricallyIntegral f] : GeometricallyConnected f := by
  refine ⟨fun K _ y Y fst snd h => ?_⟩
  have : IsIntegral Y := GeometricallyIntegral.geometrically_isIntegral y fst snd h
  infer_instance

def rearrange {C : Type*} [Category C] [MonoidalCategory C] {Y Z Z' P Q U A B : C} (c : Y ⊗ Y ⊗ Z ⊗ Z' ≅ P ⊗ Q ⊗ U) (eY : Y ≅ A) (eZ : Z ≅ B) (e' : Z' ≅ Z) (eU : U ≅ 𝟙_ C) :
    P ⊗ Q ≅ (A ⊗ A) ⊗ B ⊗ B :=
  (Iso.refl P ⊗ᵢ ((Iso.refl Q ⊗ᵢ eU) ≪≫ ρ_ Q)).symm ≪≫ c.symm ≪≫ (eY ⊗ᵢ eY ⊗ᵢ eZ ⊗ᵢ (e' ≪≫ eZ)) ≪≫ (α_ A A (B ⊗ B)).symm

variable {k : Type} [Field k] (A : AbelianVariety k) (𝓛 : A.X.left.Modules)

theorem cube [IsAlgClosed k] (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (f g h : A.X ⟶ A.X) :
    Nonempty (pull (f * g * h) 𝓛 ⊗ pull f 𝓛 ⊗ pull g 𝓛 ⊗ pull h 𝓛 ≅ pull (f * g) 𝓛 ⊗ pull (f * h) 𝓛 ⊗ pull (g * h) 𝓛) :=
  @Scheme.Modules.nonempty_pullback_mul_mul_tensor_iso_monoidalV2 k _ _ _ A.X.hom A.grp (isCommMonObj_of_isProper_of_geometricallyIntegral A.X)
    A.smooth A.isProper (geometricallyConnected _) 𝓛 h𝓛 A.X f g h

theorem pull_one (h𝓛 : Scheme.Modules.IsInvertible 𝓛) : Nonempty (pull (1 : A.X ⟶ A.X) 𝓛 ≅ 𝟙_ A.X.left.Modules) := by
  let e : Spec (.of k) ⟶ A.X.left := (η[A.X]).left
  have he : A.X.hom ≫ e = (1 : A.X ⟶ A.X).left := rfl
  obtain ⟨u⟩ := Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field_monoidalV2 k _ (h𝓛.pullback e)
  exact ⟨((Scheme.Modules.pullbackCongr he).app 𝓛).symm ≪≫ ((Scheme.Modules.pullbackComp A.X.hom e).app 𝓛).symm ≪≫
    (Scheme.Modules.pullback A.X.hom).mapIso u ≪≫ Scheme.Modules.pullbackUnitIso A.X.hom⟩

theorem pull_inv (hs : Symmetric' A 𝓛) (z : A.X ⟶ A.X) : Nonempty (pull z⁻¹ 𝓛 ≅ pull z 𝓛) := by
  obtain ⟨s⟩ := hs
  have hz : z.left ≫ (𝟙 A.X)⁻¹.left = (z⁻¹).left := by rw [← Over.comp_left, GrpObj.comp_inv, Category.comp_id]
  exact ⟨((Scheme.Modules.pullbackCongr hz).app 𝓛).symm ≪≫ ((Scheme.Modules.pullbackComp z.left (𝟙 A.X)⁻¹.left).app 𝓛).symm ≪≫
    (Scheme.Modules.pullback z.left).mapIso s⟩

theorem pull_pow [IsAlgClosed k] (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hs : Symmetric' A 𝓛) (a : ℕ) : Nonempty (pull (𝟙 A.X ^ a) 𝓛 ≅ 𝓛.tensorPow (a ^ 2)) := by
  have h : Nonempty (pull (𝟙 A.X ^ (a : ℤ)) 𝓛 ≅ 𝓛.tensorPow ((a : ℤ) * a).toNat) :=
    @Scheme.Modules.nonempty_pullback_zpow_iso_tensorPow_of_symmetric k _ _ _ A.X.hom A.grp (isCommMonObj_of_isProper_of_geometricallyIntegral A.X)
      A.smooth A.isProper (geometricallyConnected _) 𝓛 h𝓛 hs a
  rwa [zpow_natCast, ← Nat.cast_mul, Int.toNat_natCast, ← sq] at h

end ParallelogramIdentity

theorem parallelogram (h₁ : St_tensor_pow) : St_parallelogram := by
  intro k _ _ A 𝓛 y z a b h𝓛 hs
  refine ⟨ParallelogramIdentity.pull_pow A 𝓛 h𝓛 hs a, fun _ _ ⟨eY⟩ ⟨eZ⟩ => ?_⟩
  have hc := ParallelogramIdentity.cube A 𝓛 h𝓛 y z z⁻¹
  rw [mul_inv_cancel_right, mul_inv_cancel] at hc
  obtain ⟨c⟩ := hc
  obtain ⟨e'⟩ := ParallelogramIdentity.pull_inv A 𝓛 hs z
  obtain ⟨eU⟩ := ParallelogramIdentity.pull_one A 𝓛 h𝓛
  obtain ⟨p⟩ := ((h₁ _ 𝓛).1 a a).1
  obtain ⟨q⟩ := ((h₁ _ 𝓛).1 b b).1
  obtain ⟨r⟩ := ((h₁ _ 𝓛).1 (a + a) (b + b)).1
  rw [two_mul, two_mul]
  exact ⟨ParallelogramIdentity.rearrange c eY eZ e' eU ≪≫ (p ⊗ᵢ q).symm ≪≫ r.symm⟩

end MainClauses.AbelianCuspForms
