import Gln.GaussianModel.Varieties.Fibre.TraceFormula
import Gln.GaussianModel.Varieties.PointCounts.ImmanantBound
import Gln.GaussianModel.Varieties.PointCounts.ErrorBound
import Gln.GaussianModel.Varieties.Tate.Main

noncomputable section

namespace GaussianVarieties.Count
open Filter Weil Weil.Super Setting Ground Statement

section
variable {F R Z : Type} [GaussianFoundations.Laurent.OpField F] [Algebra Qbar F] [GaussianFoundations.Laurent.OpField R] [Algebra Qbar R] [RamanujanBound.IsHard (GaussianFoundations.Laurent.lin R)] [GaussianFoundations.Laurent.AlgClosed R]
  {γ : Germs F R} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [RamanujanBound.IsHard (GaussianFoundations.Laurent.lin F)] [GaussianFoundations.Laurent.AlgClosed F] [γ.HasModels] {t : Z →* ℝ} {σ φ} (A : Acts γ t σ φ) (X : Factor)

theorem par_eq (j) (x) (m : x ∈ A.theorem1.deg X j) : H.par x = (-1 : ℂ) ^ j • x := Hodge.par_eq _ _ _ m

theorem isBigO_kernel {m n : ℕ} {c : Equiv.Perm (Fin m) → ℝ} (kill : ∀ f : _ → Σ j, Fin (Module.finrank ℂ (A.theorem1.deg X j)), n ≤ ∑ k, (f k).1 → Young.Kills Sigma.fst c f)
    (W x y) (ℓ : Module.Dual ℂ ((super γ).A W)) :
    (fun z => ℓ (immanant (H.kernel (A.act (W := obj X) z).toLinearMap).even c x y)) =O[⊤] fun z => ∑ v ∈ .range n, √(t z) ^ v :=
  isBigO_immanant (T := super γ) (X := obj X) (A.theorem1.basis X) (fun a => par_eq A X _ _ (A.theorem1.basis_mem X a)) (fun _ => Real.sqrt_nonneg _)
    (fun a b => (A.theorem1.isBigO_repr X (fun z => (A.symm z).pos.le) a b).congr_left fun z => by
      rw [H.of_kernel (by exact fun _ => (Super.Symmetry.onH_par ..).symm), H.app_kernel]; rfl) kill x y ℓ

theorem coordinatesAreTests_ofCycles : Tate.CoordinatesAreTests A.theorem1.toOfCycles X := fun ℓ =>
  γ.exists_test (X := (obj X).var) (Complex.reLm ∘ₗ (show Module.Dual ℂ ((super γ).H (obj X)) from ℓ).restrictScalars ℝ ∘ₗ (toH γ).toLinearMap)

end

variable [Ground]

theorem theorem2 : FrobeniusCountsPoints acts.theorem1 := theorem2_of _ fun X => ⟨H.par.toLinearMap, par_eq acts X, fun m pos c n kill =>
  (Fibre.trace_formula X pos c fun W x y ℓ => (isBigO_kernel acts X kill W x y ℓ).comp_tendsto (k := fun q : (_ × Z) × ℕ => q.1.2 ^ q.2) tendsto_top).congr'
    ((tendsto_snd.eventually (mem_principal_self _)).mono fun q h => Finset.sum_congr rfl fun σ _ => congrArg (fun x => c σ • (x - _)) (ncard_twisted q.1.1.1 (ne_of_gt h) σ)) .rfl⟩

theorem theorem3 : TateAndRiemannHypothesis acts.theorem1 := Tate.theorem3 acts.points acts.symm (coordinatesAreTests_ofCycles acts) theorem2

end GaussianVarieties.Count
