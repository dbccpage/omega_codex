import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.ModuleLength.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.EntireFunctions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Counts
open Module
variable {S M E : Type} [Ring S] [Algebra ℂ S] [HasDim S] [AddCommGroup M] [Module S M] [Module ℂ M] [IsScalarTower ℂ S M]
  (Θ : Submodule ℂ (E → ℂ)) [FiniteDimensional ℂ Θ]

def Interpolates {n : ℕ} (y : Fin n → E) : Prop := ∀ i, ∃ θ ∈ Θ, ∀ j, θ (y j) = if i = j then 1 else 0

theorem exists_interpolates : ∃ y : Fin (finrank ℂ Θ) → E, Interpolates Θ y := by
  let ev (x : E) : Dual ℂ Θ := .proj x ∘ₗ Θ.subtype
  have s : Submodule.span ℂ (.range ev) = ⊤ := Submodule.span_eq_top_of_ne_zero fun θ n =>
    (Function.ne_iff.1 (Subtype.coe_ne_coe.2 n)).elim fun x n => ⟨_, ⟨x, rfl⟩, n⟩
  let B := Basis.ofSpan s.ge
  let C := B.reindex (B.indexEquiv (finBasis ℂ Θ).dualBasis)
  choose y e using fun j => show C j ∈ Set.range ev from Basis.ofSpan_subset s.ge ⟨_, (B.reindex_apply ..).symm⟩
  refine ⟨y, fun i => ⟨_, ((evalEquiv ℂ Θ).symm (C.coord i)).2, fun j => ?_⟩⟩
  change ev (y j) _ = _
  simp [e, Finsupp.single_apply, eq_comm]

variable [NormedAddCommGroup E] [NormedSpace ℂ E] {Θ}

omit [FiniteDimensional ℂ Θ] in
theorem Interpolates.translate {n} {y : Fin n → E} (h : Interpolates Θ y) (d : ∀ θ ∈ Θ, Differentiable ℂ θ) (G : Finset E) :
    ∃ a, ∀ g ∈ G, Interpolates Θ fun j => g + (a + y j) := by
  choose θ m e using h
  let D (g a : E) : Matrix (Fin n) (Fin n) ℂ := .of fun i j => θ i (g + (a + y j))
  have d i := d _ (m i)
  let δ (g : E) : entire E := ⟨fun a => (D g a).det, by
    change Differentiable ℂ _
    simp only [Matrix.det_apply', D, Matrix.of_apply]
    exact .fun_sum fun _ _ => .const_mul (fun _ => (HasFDerivAt.finsetProd fun i _ => DifferentiableAt.hasFDerivAt (by fun_prop)).differentiableAt) _⟩
  have k : ∏ g ∈ G, δ g ≠ 0 := Finset.prod_ne_zero_iff.2 fun g _ z => by
    simpa [δ, show D g (-g) = 1 by ext; simp [D, e, Matrix.one_apply]] using congr($(z).1 (-g))
  obtain ⟨a, k⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 k)
  replace k : ∀ g ∈ G, (D g a).det ≠ 0 := by simpa [Finset.prod_eq_zero_iff, δ] using k
  refine ⟨a, fun g hg i => ⟨∑ l, (D g a)⁻¹ i l • θ l, sum_mem fun l _ => Θ.smul_mem _ (m l), fun j => ?_⟩⟩
  rw [Finset.sum_apply]
  exact congr($((D g a).nonsing_inv_mul (k g hg).isUnit) i j)

theorem finrank_mul_realDim_le {V N : Submodule S (E → M)} [FinDim V] [FinDim N] (d : ∀ θ ∈ Θ, Differentiable ℂ θ) {G : Finset E}
    (h : ∀ a, ∀ Φ ∈ V, (∀ g ∈ G, Φ (g + a) = 0) → Φ = 0) (m : ∀ θ ∈ Θ, ∀ Φ ∈ V, θ • Φ ∈ N) : finrank ℂ Θ * realDim V ≤ G.card * realDim N := by
  obtain ⟨y, k⟩ := exists_interpolates Θ
  obtain ⟨a, k⟩ := k.translate d G
  let U g j := V.map (.proj (g + (a + y j)))
  have p j : realDim V ≤ ∑ g : G, realDim (U g j) := by
    rw [← realDim_pi]
    exact realDim_le_of_injOn (.funLeft S M fun g : G => g + (a + y j)) (fun Φ m _ _ => ⟨Φ, m, rfl⟩) fun Φ m z => h _ Φ m fun g m => congrFun z ⟨g, m⟩
  have q (g : G) : ∑ j, realDim (U g j) ≤ realDim N := by
    rw [← realDim_pi, ← Submodule.iSup_map_single]
    refine (realDim_mono (iSup_le fun j => ?_)).trans (realDim_map_le (.funLeft S M fun j => g + (a + y j)) N)
    rintro _ ⟨_, ⟨Φ, v, rfl⟩, rfl⟩
    obtain ⟨θ, t, e⟩ := k g g.2 j
    exact ⟨_, m θ t Φ v, funext fun i => by by_cases c : j = i <;> simp [e i, c]⟩
  simpa using (Finset.sum_le_sum (s := .univ) fun j _ => p j).trans (Finset.sum_comm.trans_le (Finset.sum_le_sum fun g _ => q g))
