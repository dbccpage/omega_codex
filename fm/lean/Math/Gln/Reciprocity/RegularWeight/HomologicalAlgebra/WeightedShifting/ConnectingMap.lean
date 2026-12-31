import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Statement
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace ConnectingMapOnCocycles
variable {T Γ : Type} [CommRing T] [Group Γ] {X : ShortComplex (Rep T Γ)} (hX : X.ShortExact)
theorem exact_one (n : ℕ) : Function.Exact (δ hX n (n + 1) rfl) (map (MonoidHom.id Γ) X.f (n + 1)) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (mapShortComplex₁_exact hX (i := n) rfl)
theorem exact_three (n : ℕ) : Function.Exact (map (MonoidHom.id Γ) X.g n) (δ hX n (n + 1) rfl) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (mapShortComplex₃_exact hX (i := n) rfl)
theorem exact_rep (hX : X.ShortExact) : Function.Exact X.f.hom X.g.hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hX.exact.map (forget₂ (Rep T Γ) (ModuleCat T)))
theorem surj_g (hX : X.ShortExact) : Function.Surjective X.g.hom := (Rep.epi_iff_surjective _).1 hX.epi_g
theorem delta_eq {n : ℕ} (z : cocycles X.X₃ n) (y : (Fin n → Γ) → X.X₂)
    (hy : ∀ γ, X.g.hom (y γ) = iCocycles X.X₃ n z γ) (x : (Fin (n + 1) → Γ) → X.X₁)
    (hx : ∀ γ, X.f.hom (x γ) = (inhomogeneousCochains.d X.X₂ n).hom y γ) :
    ∃ c : cocycles X.X₁ (n + 1), iCocycles X.X₁ (n + 1) c = x ∧ δ hX n (n + 1) rfl (π X.X₃ n z) = π X.X₁ (n + 1) c := by
  have hz : (inhomogeneousCochains X.X₃).d n (n + 1) (iCocycles X.X₃ n z) = 0 := by
    rw [inhomogeneousCochains.d_def]
    exact ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle X.X₃ n z
  have hy' : (cochainsMap (MonoidHom.id Γ) X.g).f n y = iCocycles X.X₃ n z := by
    funext γ
    exact hy γ
  have hx' : X.f.hom ∘ x = (inhomogeneousCochains X.X₂).d n (n + 1) y := by
    rw [inhomogeneousCochains.d_def]
    funext γ
    exact hx γ
  have key := δ_apply hX rfl (iCocycles X.X₃ n z) hz y hy' x hx'
  refine ⟨cocyclesMkOfCompEqD hX hx', iCocycles_mk _ _, ?_⟩
  rw [← key]
  congr 2
  apply ArithmeticGroupCohomology.PolynomialOperatorMap₂.i_inj
  rw [iCocycles_mk]
end ConnectingMapOnCocycles
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace ConnectingMapSemilinear
open ConnectingMapOnCocycles
variable {T Γ : Type} [CommRing T] [Group Γ] {X : ShortComplex (Rep T Γ)} (hX : X.ShortExact) {φ : Γ →* Γ}
  {u₁ : X.X₁.V →ₗ[T] X.X₁.V} {u₂ : X.X₂.V →ₗ[T] X.X₂.V} {u₃ : X.X₃.V →ₗ[T] X.X₃.V}
theorem delta_comm (h₂ : ∀ γ v, u₂ (X.X₂.ρ (φ γ) v) = X.X₂.ρ γ (u₂ v))
    (hf : ∀ v, X.f.hom (u₁ v) = u₂ (X.f.hom v)) (hg : ∀ v, X.g.hom (u₂ v) = u₃ (X.g.hom v)) (n : ℕ)
    (b₁ : groupCohomology X.X₁ (n + 1) →+ groupCohomology X.X₁ (n + 1))
    (b₃ : groupCohomology X.X₃ n →+ groupCohomology X.X₃ n)
    (e₁ : ArithmeticGroupCohomology.Induces φ X.X₁ X.X₁ u₁.toAddMonoidHom (n + 1) b₁)
    (e₃ : ArithmeticGroupCohomology.Induces φ X.X₃ X.X₃ u₃.toAddMonoidHom n b₃) (x : groupCohomology X.X₃ n) :
    δ hX n (n + 1) rfl (b₃ x) = b₁ (δ hX n (n + 1) rfl x) := by
  obtain ⟨z, rfl⟩ := ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj X.X₃ n x
  choose s hs using surj_g hX
  let y : (Fin n → Γ) → X.X₂ := fun γ => s (iCocycles X.X₃ n z γ)
  have hy : ∀ γ, X.g.hom (y γ) = iCocycles X.X₃ n z γ := fun γ => hs _
  have hgd : ∀ γ, X.g.hom ((inhomogeneousCochains.d X.X₂ n).hom y γ) = 0 := by
    intro γ
    have h0 := congr_fun (ArithmeticGroupCohomology.PolynomialOperatorMap₂.pull_d (MonoidHom.id Γ) (M' := X.X₂) (M := X.X₃)
      (b := X.g.hom.toAddMonoidHom) (fun γ v => Rep.hom_comm_apply X.g γ v) y) γ
    have hpy : ArithmeticGroupCohomology.PolynomialOperatorMap₂.pull (MonoidHom.id Γ) X.X₂ X.X₃ X.g.hom.toAddMonoidHom y = iCocycles X.X₃ n z :=
      funext fun γ => hy γ
    rw [hpy, ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle] at h0
    exact h0.symm
  choose xc hxc using fun γ => (exact_rep hX ((inhomogeneousCochains.d X.X₂ n).hom y γ)).1 (hgd γ)
  obtain ⟨c, hc, hδ⟩ := delta_eq hX z y hy xc hxc
  obtain ⟨z', hz', hb₃⟩ := e₃ z
  let y' := ArithmeticGroupCohomology.PolynomialOperatorMap₂.pull φ X.X₂ X.X₂ u₂.toAddMonoidHom y
  have hy' : ∀ γ, X.g.hom (y' γ) = iCocycles X.X₃ n z' γ := by
    intro γ
    rw [hz']
    show X.g.hom (u₂ (y _)) = u₃ _
    rw [hg, hy]
  let x' := ArithmeticGroupCohomology.PolynomialOperatorMap₂.pull φ X.X₁ X.X₁ u₁.toAddMonoidHom xc
  have hx' : ∀ γ, X.f.hom (x' γ) = (inhomogeneousCochains.d X.X₂ n).hom y' γ := by
    intro γ
    rw [ArithmeticGroupCohomology.PolynomialOperatorMap₂.pull_d φ h₂ y]
    show X.f.hom (u₁ (xc _)) = u₂ _
    rw [hf, hxc]
  obtain ⟨c', hc', hδ'⟩ := delta_eq hX z' y' hy' x' hx'
  obtain ⟨c'', hc'', hb₁⟩ := e₁ c
  rw [hb₃, hδ', hδ, hb₁]
  congr 1
  apply ArithmeticGroupCohomology.PolynomialOperatorMap₂.i_inj
  funext γ
  rw [hc', hc'', hc]
  rfl
theorem aeval_intertwine {M N : Type*} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
    (L : M →ₗ[T] N) (A : Module.End T M) (B : Module.End T N) (h : ∀ x, L (A x) = B (L x)) (P : Polynomial T)
    (x : M) : L (Polynomial.aeval A P x) = Polynomial.aeval B P (L x) := by
  induction P using Polynomial.induction_on' generalizing x with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
    congr 1
    induction k generalizing x with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]
end ConnectingMapSemilinear
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
noncomputable section
namespace WeightedShifting
theorem semilinearLongExactAnnihilation_holds : SemilinearLongExactAnnihilation := by
  intro T Γ _ _ X hX φ u₁ u₂ u₃ β₁ β₃ P n h₁ h₂ h₃ hf hg e₁ e₃
  have hc : ∀ x, δ hX n (n + 1) rfl (Polynomial.aeval (β₃ n) P x) =
      Polynomial.aeval (β₁ (n + 1)) P (δ hX n (n + 1) rfl x) := fun x =>
    ConnectingMapSemilinear.aeval_intertwine (δ hX n (n + 1) rfl).hom (β₃ n) (β₁ (n + 1))
      (fun x => ConnectingMapSemilinear.delta_comm hX h₂ hf hg n _ _ (e₁ (n + 1)) (e₃ n) x) P x
  refine ⟨fun hk x hx => ?_, fun hk x => ?_⟩
  · obtain ⟨y, rfl⟩ := (ConnectingMapOnCocycles.exact_one hX n x).1 hx
    rw [← hc, hk, map_zero]
  · exact (ConnectingMapOnCocycles.exact_three hX n _).1 (by rw [hc, hk])
end WeightedShifting
end
end
