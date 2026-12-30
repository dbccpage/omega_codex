import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.RealLowerBound
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.EntireFunctionProducts
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Counts
open Matrix Filter Topology
open scoped UpperHalfPlane ComplexOrder
variable {S ι : Type} [Ring S] [Algebra ℂ S] [HasDim S] [Fintype ι] [DecidableEq ι] {τ : Bool → ℍ} {A : ℕ → Twist ι} {T : Twist ι}

variable (S τ) in
theorem Tends.generation (h : Tends false A T) {r : ℝ} (l : r < (T false).det.re) : ∀ᶠ b in atTop,
    ∀ (W : Sharp S ι τ b) c (Θ : Submodule ℂ ((ι → ℂ) → ℂ)) [FiniteDimensional ℂ Θ] (N : Submodule S ((Bool → ι → ℂ) → W.M)) [FinDim N],
      (∀ θ ∈ Θ, Differentiable ℂ θ ∧ ∀ Φ ∈ W.F.sections (A b) c, (fun x => θ (x true) • Φ x) ∈ N) →
      r * (Module.finrank ℂ Θ / b ^ Fintype.card ι) ≤ realDim N / (size S W.M * (b ^ Fintype.card ι) ^ 2) := by
  have p := det_re_pos h.schur
  obtain ⟨s, k, l⟩ := ((tendsto_id.const_mul r).eventually_lt_const (show r * (Counts.schur T).det.re < volume T by
    rw [volume_eq h.posDef, mul_comm]; gcongr)).exists_gt
  filter_upwards [h.information S τ k, h.atLeast (S := S) (τ := τ) _ l, eventually_gt_atTop 0] with b ⟨G, g, i⟩ q n W c Θ _ N _ m
  let R : ((Bool → ι → ℂ) → W.M) →ₗ[S] _ := .pi fun y => .funLeft S W.M (Function.update · true y)
  have inj : Function.Injective R := fun Φ Ψ e => funext fun x => by simpa [R] using congr($e (x true) x)
  have t := finrank_mul_realDim_le (V := (W.F.sections (A b) c).map R) (N := N.map R) (G := G) (fun θ t => (m θ t).1) (by
    rintro a _ ⟨Φ, m, rfl⟩ z
    rw [i W c a Φ m fun x g => by simpa [R] using congrFun (z _ g) x, map_zero]) (by
    rintro θ t _ ⟨Φ, v, rfl⟩
    exact ⟨_, (m θ t).2 Φ v, by ext; simp [R]⟩)
  have := W.sharp.size_pos
  have := p.trans k
  have q := (lt_div_iff₀ (by positivity)).1 (q W c)
  grw [realDim_map_of_injective inj, realDim_map_of_injective inj, ← q.le] at t
  have t := t.trans (mul_le_mul_of_nonneg_right g (realDim_nonneg N))
  rw [id] at t
  field_simp at t ⊢
  linarith
