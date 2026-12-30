import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.ConjugateParametrisation

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix NeronModelInfra GoodReductionJacobian
open ShtukaTheory.Abelian (HomologyBasisIndex intMat)
open MainClauses.AbelianCuspForms (AbelianScheme Analytic law homAsPoint specAlongRingHom)
open scoped ComplexConjugate
open MainClauses.AbelianCuspForms.ConjugateParametrisation

namespace ConjugateUniformisation

def coordinateConjugation (g : ℕ) : E g ≃ₗ[ℝ] E g where
  toFun w := WithLp.toLp 2 (star w.ofLp)
  invFun w := WithLp.toLp 2 (star w.ofLp)
  map_add' v w := by ext i; simp
  map_smul' t w := by ext i; simp
  left_inv w := by ext i; simp
  right_inv w := by ext i; simp

theorem coordinateConjugation_coordinateConjugation {g : ℕ} (w : E g) : coordinateConjugation g (coordinateConjugation g w) = w := (coordinateConjugation g).left_inv w

end ConjugateUniformisation
open ConjugateUniformisation

theorem conjugateUniformisation_holds : ConjugateUniformisation₂ := by
  intro g R _ 𝒳 φ φ' F F' u hφ
  obtain ⟨D, hD⟩ := (MainClauses.AbelianCuspForms.base_hom R ℂ φ 𝒳.X 𝒳.X F.B.X F.B.X F.pr F.pr F.isBase F.isBase).1 ℂ (algebraMap ℂ ℂ)
  obtain ⟨D', hD'⟩ := (MainClauses.AbelianCuspForms.base_hom R ℂ φ' 𝒳.X 𝒳.X F'.B.X F'.B.X F'.pr F'.pr F'.isBase F'.isBase).1 ℂ (algebraMap ℂ ℂ)
  have hc : conjSpec ≫ sp φ = sp φ' := by
    rw [← Spec.map_comp, hφ]
    rfl
  have hc' : conjSpec ≫ sp φ' = sp φ := by rw [← hc, ← Category.assoc, conjSpec_conjSpec, Category.id_comp]
  let c : specAlongRingHom ((algebraMap ℂ ℂ).comp φ') ⟶ specAlongRingHom ((algebraMap ℂ ℂ).comp φ) := Over.homMk conjSpec hc
  let c' : specAlongRingHom ((algebraMap ℂ ℂ).comp φ) ⟶ specAlongRingHom ((algebraMap ℂ ℂ).comp φ') := Over.homMk conjSpec hc'
  have hcc : c ≫ c' = 𝟙 _ := Over.OverMorphism.ext conjSpec_conjSpec
  have hcc' : c' ≫ c = 𝟙 _ := Over.OverMorphism.ext conjSpec_conjSpec
  let e' : Multiplicative (E g) →* F'.B.Pt := MonoidHom.mk' (fun w => D'.symm (c ≫ D (u.e (.ofAdd (coordinateConjugation g w.toAdd))))) fun a b => by
    rw [toAdd_mul, map_add, ofAdd_add, map_mul, map_mul, MonObj.comp_mul, map_mul]
  have hdef : ∀ w, e' (.ofAdd w) = D'.symm (c ≫ D (u.e (.ofAdd (coordinateConjugation g w)))) := fun _ => rfl
  have he' : ∀ v, (e' (.ofAdd v)).left ≫ F'.pr = conjSpec ≫ (u.e (.ofAdd (coordinateConjugation g v))).left ≫ F.pr := fun v => by
    rw [← hD, ← hD']
    exact congrArg CommaMorphism.left (D'.apply_symm_apply _)
  let s : F.B.X.left ⟶ F'.B.X.left := F'.isBase.isPullback.lift F.pr (F.B.X.hom ≫ conjSpec) (by rw [Category.assoc, hc', F.isBase.isPullback.w])
  have hid : ∀ (B : AV ℂ) (y : B.Pt), y.left ≫ B.X.hom = 𝟙 (Spec (.of ℂ)) := fun _ y => (Over.w y).trans (Spec.map_id _)
  have hs : ∀ v, (e' (.ofAdd v)).left = (conjSpec ≫ (u.e (.ofAdd (coordinateConjugation g v))).left) ≫ s := fun v =>
    F'.isBase.isPullback.hom_ext
      (by rw [he', Category.assoc, IsPullback.lift_fst, Category.assoc])
      (by
        rw [hid, Category.assoc, IsPullback.lift_snd, Category.assoc, ← Category.assoc _ F.B.X.hom, hid]
        exact ((congrArg (conjSpec ≫ ·) (Category.id_comp _)).trans conjSpec_conjSpec).symm)
  refine ⟨⟨u.period.trans (coordinateConjugation g), e', fun y => ?_, fun a => ?_, ?_⟩, fun a => ⟨fun i => rfl, ?_⟩⟩
  · obtain ⟨w, hw⟩ := u.surjective (D.symm (c' ≫ D' y))
    refine ⟨.ofAdd (coordinateConjugation g w.toAdd), ?_⟩
    rw [hdef, coordinateConjugation_coordinateConjugation, ofAdd_toAdd, hw, D.apply_symm_apply, ← Category.assoc, hcc, Category.id_comp, D'.symm_apply_apply]
  · rw [← u.ker, hdef, LinearEquiv.trans_apply, coordinateConjugation_coordinateConjugation, D'.symm.map_eq_one_iff, ← D.map_eq_one_iff]
    refine ⟨fun h => ?_, fun h => by rw [h, MonObj.comp_one]⟩
    rw [← Category.id_comp (D _), ← hcc', Category.assoc, h, MonObj.comp_one]
  · exact (funext fun v => hs (WithLp.toLp 2 v) : (fun v : Fin g → ℂ => (e' (.ofAdd (WithLp.toLp 2 v))).left) =
      fun v : Fin g → ℂ => (conjSpec ≫ (u.e (.ofAdd (WithLp.toLp 2 (star v)))).left) ≫ s) ▸ analytic_comp (analytic_conj u.analytic) s
  · have := he' (coordinateConjugation g (u.period a))
    rw [coordinateConjugation_coordinateConjugation] at this
    exact this

end AbelianMotives.ClassicalResults₂.VersalFamily
