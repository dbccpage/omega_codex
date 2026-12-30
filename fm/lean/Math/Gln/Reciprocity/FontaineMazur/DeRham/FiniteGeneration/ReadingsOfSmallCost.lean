import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.ReadingsAndNoises
import Gln.Reciprocity.FontaineMazur.DeRham.Noise.Main
import Gln.Reciprocity.FontaineMazur.DeRham.Noise.Projection
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Submodularity

noncomputable section

open Real Filter Topology CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Registers FontaineMazurTheory.DeRham.TruncatedTateFiltrationsNoise

namespace FontaineMazurTheory.DeRham.Generation

section

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {K A : Type} [Fintype K] [Nonempty K] [Finite A] [Nonempty A] {ϖ : Λ}
  {Δ c d : ℝ}

def IsNearLinearlyBoundedMark (L : Energy G K ϖ Δ) (σ : K → Equiv.Perm A) (c d : ℝ) (x : G.points.Point A) : Prop :=
  ∀ μ > 0, ∃ y : G.points.Point A, L.FiltrationFunctionalLECost μ (sheetMarks σ y) (c * μ) ∧ dist y x ≤ d

theorem IsNearLinearlyBoundedMark.coneAdd_neg {L : Energy G K ϖ Δ} {σ : K → Equiv.Perm A} {x : G.points.Point A}
    (h : IsNearLinearlyBoundedMark L σ c d x) (ht : HtLE (Point.filt (G.points.neg A)) 0) :
    IsNearLinearlyBoundedMark L σ c d (x ∔ G.points.neg A) := fun μ pos => by
  obtain ⟨y, cost, near⟩ := h μ pos
  refine ⟨y ∔ G.points.neg A, ?_, by rwa [G.points.dist_coneAdd_neg]⟩
  convert cost.coneAdd pos ht using 1
  · funext κ
    have := G.points.relabel_coneAdd (σ κ)⁻¹ y (G.points.neg A)
    rw [G.points.relabel_neg] at this
    exact congrArg Point.filt this
  · simp

end

theorem exists_isNearLinearlyBoundedMark (ℓ : ℕ) [Fact ℓ.Prime] (ι : Type) [Fintype ι] {k : ℕ} (hk : 0 < k) (a : ℕ) (C₁ C₂ : ℝ) :
    ∃ C : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ}
      {K A : Type} [Fintype K] [Nonempty K] [AddCommGroup A] [Finite A] {σ : K → Equiv.Perm A} {Δ : ℝ} {L : Energy G K (P ℓ) Δ}
      {loss : ∀ k : ℕ, ((ZMod k)ˣ → RealFiltration G.Sub) → ℝ} {w : ℕ} {ξ : ι → A}, Tate.HasTate P ℓ loss ι w C₁ →
      Compares (fun μ b => {y | L.FiltrationFunctionalLECost μ y b}) σ loss w (ℓ ^ (n + a)) k C₂ →
      (∀ T, (ℓ : ℝ) ^ n ≤ T → ∀ v, v ∈ Integral.seeds ξ T) → ∀ {α : Type} {Z : A → α},
      HtLE (Point.filt (G.points.info Z)) 0 → G.points.drift (G.points.info Z) ≤ ε / 2 * √n →
      IsNearLinearlyBoundedMark L σ (C * n) (ε * √n) (G.points.info Z) := by
  obtain ⟨C, C0, cheap⟩ := exists_near_bounded_of_hasTate ℓ ι hk C₁ C₂
  have two : (2 : ℝ) ≤ ℓ := mod_cast (Fact.out : ℓ.Prime).two_le
  have ℓ0 : (0 : ℝ) < ℓ := by linarith
  have grows := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ℓ0
  refine ⟨C * ℓ, fun ε pos => ?_⟩
  filter_upwards [eventually_gt_atTop a, grows.eventually_ge_atTop C,
    grows.eventually (isLittleO_log_id_atTop.bound (c := (ε / (2 * C)) ^ 2 / ℓ) (by positivity))]
    with n lt large small Λ G _ P K A _ _ _ _ σ Δ L loss w ξ tate compares spans α Z ht drift μ hμ
  have small : log (ℓ * n) ≤ (ε / (2 * C)) ^ 2 * n := ((le_abs_self _).trans small).trans_eq (by
    rw [id, norm_of_nonneg (by positivity)]; field_simp)
  obtain ⟨y, cost, near⟩ := cheap tate compares large (by omega) (by grw [← two]; exact mod_cast by omega) hμ
    (spans _ (by rw [mul_comm, exp_nat_mul]; gcongr; linarith [add_one_le_exp (ℓ : ℝ)])) (onVar_info Z) ht
  refine ⟨y, mul_assoc C ℓ n ▸ cost, near.trans ((add_le_add_left drift _).trans ?_)⟩
  grw [small, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  exact le_of_eq (by field_simp; ring)

end FontaineMazurTheory.DeRham.Generation
