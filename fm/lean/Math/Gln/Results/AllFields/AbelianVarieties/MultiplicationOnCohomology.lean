import Gln.Results.AllFields.AbelianVarieties.CohomologySteps
import Gln.Results.AllFields.AbelianVarieties.KunnethDegreeOne
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ModuleBaseChange
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianExistenceOfFiniteBySections

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory EtaleCohomologyTheory

noncomputable section
namespace MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.AbelianCuspForms (AbelianVariety)

namespace Kill

variable {Λ : Type} [CommRing Λ] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (A : AbelianVariety Ω) {T : Over (Spec (.of Ω))}

theorem isProj : EtaleCohomologyTheory.IsProj A.X.hom := by
  have := A.smooth
  obtain ⟨_, -, N, P, hP⟩ := GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isInvertible_finiteBySections Ω A.X.hom (MainClauses.AbelianCuspForms.bundle_of A.X)
  exact ⟨N, P.toProj, hP, P.toProj_π⟩

theorem pull_one (c : EtaleHypercohomology (done Λ A.X.left) 1) : puL Λ (1 : T ⟶ A.X).left 1 c = 0 := by
  have h : Subsingleton (EtaleHypercohomology (done Λ (𝟙_ (Over (Spec (.of Ω)))).left) 1) := (isLE_iff_hypercohomology (done Λ (Sp Ω)) 0).1 inferInstance 1 one_pos
  rw [Hom.one_def, Over.comp_left, puL_comp', h.elim (puL Λ _ 1 c) 0, map_zero]

theorem pull_mul (hA : UniversalPushforwardBaseChange Λ A.X.hom) (f g : T ⟶ A.X) (c : EtaleHypercohomology (done Λ A.X.left) 1) : puL Λ (f * g).left 1 c = puL Λ f.left 1 c + puL Λ g.left 1 c := by
  have : IsQuasiCompactSeparated A.X.left := IsQuasiCompactSeparated.of_hom (Y := Sp Ω) A.X.hom
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have sq : IsPullback (fst A.X A.X).left (snd A.X A.X).left A.X.hom A.X.hom := IsPullback.of_hasPullback A.X.hom A.X.hom
  obtain ⟨u, v, h⟩ := kunneth (κ := Ω) hA (η[A.X]).left (Over.w η[A.X]) sq (puL Λ (μ[A.X]).left 1 c)
  have key : ∀ f g : T ⟶ A.X, puL Λ (f * g).left 1 c = puL Λ f.left 1 u + puL Λ g.left 1 v := fun f g => by
    rw [Hom.mul_def, Over.comp_left, puL_comp', h, map_add, ← puL_comp', ← puL_comp', ← Over.comp_left, ← Over.comp_left, lift_fst, lift_snd]
  have h₁ := key f 1
  have h₂ := key 1 g
  rw [_root_.mul_one, pull_one, add_zero] at h₁
  rw [_root_.one_mul, pull_one, zero_add] at h₂
  rw [key, h₁, h₂]

theorem pull_pow (hA : UniversalPushforwardBaseChange Λ A.X.hom) (f : T ⟶ A.X) (N : ℕ) (c : EtaleHypercohomology (done Λ A.X.left) 1) : puL Λ (f ^ N).left 1 c = N • puL Λ f.left 1 c := by
  induction N with
  | zero => rw [pow_zero, pull_one, zero_smul]
  | succ N ih => rw [pow_succ, pull_mul A hA, ih, succ_nsmul]

end Kill

theorem st_kill : St_kill := by
  intro Ω _ _ _ A ℓ n hℓ c
  have h0 : ℓ ^ n ≠ 0 := pow_ne_zero _ hℓ.out.ne_zero
  have : EtaleCohomologyTheory.Tor (ZMod (ℓ ^ n)) (ℓ ^ n) := ⟨h0, ZMod.natCast_self _⟩
  have hA : UniversalPushforwardBaseChange (ZMod (ℓ ^ n)) A.X.hom := properBaseChange_of_isProj (n := ℓ ^ n) (R := Ω) (Nat.cast_ne_zero.2 h0).isUnit (Kill.isProj A)
  apply (levelCohomologyEquiv A.X.left n 1).injective
  rw [levelCohomologyEquiv_pull, map_zero]
  refine (Kill.pull_pow A hA (𝟙 A.X) (ℓ ^ n) (levelCohomologyEquiv A.X.left n 1 c)).trans ?_
  rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ n)), ZMod.natCast_self, zero_smul]

end MainClauses.ArithmeticGeometry.AbelGeometry
