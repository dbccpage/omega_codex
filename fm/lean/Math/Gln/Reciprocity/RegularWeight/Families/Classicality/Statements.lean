import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AlgebraicFormsDefs

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
def tensorWithMatrixAction {A Δ : Type} [CommRing A] [Monoid Δ] {d : ℕ} (W : Δ →* Matrix (Fin d) (Fin d) A) (M : ProfiniteCoefficientModule A Δ) : ProfiniteCoefficientModule A Δ where
  X := Fin d → M.X
  act :=
    { toFun := fun δ => LinearMap.pi fun i => ∑ j, W δ i j • (M.act δ ∘ₗ LinearMap.proj j)
      map_one' := by ext x i; simp [Matrix.one_apply, Pi.single_apply]
      map_mul' := fun a b => LinearMap.ext fun x => funext fun i => by
        simp only [map_mul, Matrix.mul_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          LinearMap.proj_apply, Module.End.mul_apply, map_sum, map_smul, Finset.sum_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm }
  F i := Submodule.pi Set.univ fun _ => M.F i
  anti i j h x hx k hk := M.anti h (hx k hk)
  stab i δ x hx k _ := by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (M.stab i δ _ (hx j trivial))
  fin i := by
    haveI := M.fin i
    exact Finite.of_equiv _ (Submodule.quotientPi fun _ : Fin d => M.F i).toEquiv.symm
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}
def LocalDataAtPrime.Deep (T : Set L.V) (k : ℕ) (g : L.G N) : Prop :=
  ∀ v ∈ T, ∀ i j, ((g v).val - 1) i j * ((L.ϖ v)⁻¹ ^ k : (L.K v)ˣ) ∈ L.Ov v
def IsAlgW (ιc : E →+* ℂ) (v : L.V) (μ : L.Emb → Fin N → ℤ) {d : ℕ} (W : L.G N →* Matrix (Fin d) (Fin d) E) : Prop :=
  ∃ (dd : {e // L.pl e = v} → ℕ) (ξ : ∀ e, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (dd e) ℂ) (P : Matrix (Fin d) (∀ e, Fin (dd e)) ℂ)
    (P' : Matrix (∀ e, Fin (dd e)) (Fin d) ℂ), (∀ e, DefiniteUnitaryGroup.IsHighestWeightRep (fun i => μ e.1 i.rev) (ξ e)) ∧ P * P' = 1 ∧ P' * P = 1 ∧
    ∀ g, (W g).map ιc * P = P * Matrix.of fun a b => ∏ e, ξ e (Matrix.GeneralLinearGroup.map
      (ιc.comp (L.τ e.1 : L.K (L.pl e.1) →+* E)) (g (L.pl e.1))) (a e) (b e)
end
namespace T
def MonomialModuleContinuity : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (N C : ℕ) (Δ : Submonoid (L.G N)) β η
  (𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (B : Type) [CommRing B] [IsLocalRing B] (f : PowerSeries O →+* B)
  (M : ProfiniteCoefficientModule B Δ), LocalDataAtPrime.Pts β η 𝔞 → CompleteLocalCoefficient B (f (PowerSeries.C ϖ)) → IsMono 𝔞 f Set.univ M →
  ∀ i, ∃ k, ∀ δ : Δ, LocalDataAtPrime.Deep Set.univ k (δ : L.G N) → ∀ x, M.act δ x - x ∈ M.F i
def ClS : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (N C : ℕ) (Γ σ : Type) [Group Γ] (P : HeckeMonoidDatum Γ (L.G N) σ) β η
  (𝔞 : MonoidActionMatrices (PowerSeries O) P.Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (B : Type) [CommRing B] [IsLocalRing B] [Algebra O B]
  (ev : PowerSeries O →ₐ[O] O) (r k : ℕ) (v : L.V) (ιc : E →+* ℂ) (a₀ : σ) (ex : L.V → Fin N → ℤ) (M : ProfiniteCoefficientModule B P.Δ),
  P.K = L.SemilocalIwahoriSubgroup N → P.Δ = L.IwahoriDominantMonoid N → LocalDataAtPrime.Pts β η 𝔞 → ev PowerSeries.X = p * r → CompleteLocalCoefficient B (algebraMap O B ϖ) →
  IsMono 𝔞 ((algebraMap O B).comp (ev : PowerSeries O →+* O)) Set.univ M → (P.t a₀ : L.G N) = L.tor ex → (∀ w, StrictAnti (ex w)) →
  (∀ e, L.pl e = v → ∀ i j : Fin N, i < j → (β e i + p * r * η e i) + k ≤ β e j + p * r * η e j) →
  ∃ (d : ℕ) (W : L.G N →* Matrix (Fin d) (Fin d) E) (W₀ : P.Δ →* Matrix (Fin d) (Fin d) O) (M' : ProfiniteCoefficientModule B P.Δ)
    (g : M.X →ₗ[B] (tensorWithMatrixAction ((algebraMap O B).mapMatrix.toMonoidHom.comp W₀) M').X) (hg : ∀ δ x, g (M.act δ x) = ProfiniteCoefficientModule.act _ δ (g x)),
    IsAlgW ιc v (fun e i => β e i + p * r * η e i) W ∧
    (∀ (δ : P.Δ) (a : L.V → Fin N → ℤ), (∀ w, Antitone (a w)) → ∀ x ∈ L.SemilocalIwahoriSubgroup N, ∀ y ∈ L.SemilocalIwahoriSubgroup N, (δ : L.G N) = x * L.tor a * y →
      W δ = (∏ e ∈ Finset.univ.filter (L.pl · = v), L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ ∑ i, (β e i + p * r * η e i) * a v i) •
        (W₀ δ).map (algebraMap O E)) ∧
    (∀ δ : P.Δ, (∀ w ≠ v, (δ : L.G N) w = 1) → M'.act δ = 1) ∧ IsTopologicallyNilpotentOn (maximalIdeal B) M' ∧
    (∀ i, ∃ j, ∀ δ : P.Δ, LocalDataAtPrime.Deep {w | w ≠ v} j (δ : L.G N) → (δ : L.G N) ∈ L.SemilocalIwahoriSubgroup N → ∀ x, M'.act δ x - x ∈ M'.F i) ∧
    (∀ x : L.G N, (∀ i j, (x v).val i j ∈ L.Ov v ∧ (x v)⁻¹.val i j ∈ L.Ov v) → ∀ a b, W x a b ∈ (algebraMap O E).range) ∧
    (∃ c : ℕ, ∀ y : (tensorWithMatrixAction ((algebraMap O B).mapMatrix.toMonoidHom.comp W₀) M').X, ∃ x, g x = (p : B) ^ c • y) ∧ (∀ i, ∃ j, M.F j ≤ (ProfiniteCoefficientModule.F _ i).comap g) ∧
    (∀ i, ∃ j, (ProfiniteCoefficientModule.F _ j).comap g ≤ M.F i ⊔ LinearMap.ker g) ∧
    SmP P a₀ (algebraMap O B ϖ) k (filteredSubmodule₂ M (LinearMap.ker g) fun δ x hx => by
      rw [LinearMap.mem_ker, hg, LinearMap.mem_ker.1 hx, map_zero])
end T
end Classicality
