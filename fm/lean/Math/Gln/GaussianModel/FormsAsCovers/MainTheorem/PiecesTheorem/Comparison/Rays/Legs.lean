import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Rays.BandOfSlope
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Divisors.ConvexLimitDegree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.DoubleTestSpecialFibre
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.AgreementOneLevel

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex units)
open Far.Wild.Base (chained)
open scoped Grand.Volume
open FibreRefinement (LocalTestData)
open FormsAsCovers.Summit.Prime.Term (Floor Footing)

variable {G : Main.Given} {C : Main.Choices G} [C.HasGrids] {A : C.base.counted.Atlas} (f : A.model.Lower C.top (C.base.pull · ∘ C.place 0)) {H : (Summit.convex C.Top).Convex}
  (B : Footing C.toScene A C.surface.F) (r : Fin 2 → ℚ)

structure AreFlowLegs (u v : Deg H) (a b : ℝ) : Prop where
  pos : 0 < a ∧ 0 < b
  times : a = r 0 * Real.log 2 ∧ b = r 1 * Real.log 2
  fast : u.1 = a • C.fast ∘ C.place 0
  slow : v.1 = b • C.slow ∘ C.place 0
  area : ((lengths C.L G.n r).1 * (lengths C.L G.n r).2)⁻¹ = fdeg G.n * a * b
  zeros : letI H := (marked (W := C.base.counted) (C.holds.restrict B.le B.𝓣)).flow r
    u.1 = C.base.pull (zerosOf H (1, 0)) ∘ C.place 0 ∧ v.1 = C.base.pull (zerosOf H (0, 1)) ∘ C.place 0
  unit {z : Deg H} : z.1 = C.fast ∘ C.place 0 → z = plane u v (a⁻¹, 0)
  slant {w : C.T.P → ℝ} : (C.T.ballBase C.target.square.full).Descends w → ∃ e, FibreRefinement.Slant C.top (w ∘ C.place 0) u.1 v.1 e

variable {r} in
include f in
set_option maxHeartbeats 800000 in
theorem exists_flowed (degrees : C.HasDegrees) (fast : Finer.fast (fun p => (C.pr (C.place 0 p)).det) ∈ Deg H) (slow : Finer.slow (fun p => (C.pr (C.place 0 p)).det) ∈ Deg H)
    (pos : ∀ j, 0 < r j) : ∃ (u v : Deg H) (a b : ℝ), AreFlowLegs B r u v a b := by
  have legs := zerosOf_poles (f := f) (le := B.le) (𝓣 := B.𝓣) (y := ⟨_, fast⟩) (y' := ⟨_, slow⟩) pos (C.demand 0 [] zero_le).above ⟨rfl, rfl⟩
  have f0 : (0 : ℝ) < fdeg (Graph.base G.n) := mod_cast Module.finrank_pos
  obtain ⟨a0, b0⟩ : 0 < (lengths C.L G.n r).1 ∧ 0 < (lengths C.L G.n r).2 := by
    have := pos 0; have := pos 1; have := FormsAsCovers.Near.Diagonal.scale_pos (L := C.L); constructor <;> dsimp only [lengths] <;> positivity
  generalize same : lengths C.L G.n r = a at legs a0 b0
  have first : (a.1⁻¹ • (⟨_, fast⟩ : Deg H)).1 = (a.1 * fdeg (Graph.base G.n))⁻¹ • C.fast ∘ C.place 0 := funext fun p => by dsimp [Finer.fast, Main.Choices.fast]; ring
  have second : (a.2⁻¹ • (⟨_, slow⟩ : Deg H)).1 = a.2⁻¹ • C.slow ∘ C.place 0 := rfl
  have leg {v} : FibreRefinement.IsLeg A.model v → FibreRefinement.IsLeg C.top (C.base.pull v ∘ C.place 0) := fun ⟨n, φ, e⟩ =>
    ⟨n, f.exp n φ, by rw [← e, f.val, Counted.Base.pull_sup, map_zero]; rfl⟩
  obtain ⟨_, zero⟩ := exists_degree (B.flows r pos).1 .zero
  refine ⟨_, _, _, _, ⟨inv_pos.2 (mul_pos a0 f0), inv_pos.2 b0⟩, ?_, first, second, ?_, legs, fun e => Subtype.ext ?_, fun down => let ⟨_, slant⟩ := degrees down
    ⟨_, by rw [first, second]; exact slant.rescale (Real.log_pos one_lt_two) (inv_pos.2 (mul_pos a0 f0)) (inv_pos.2 b0) (legs.1.symm.trans first ▸ leg (zero.legs _ (.head _))) (
      legs.2.symm.trans second ▸ leg (zero.legs _ (.tail _ (.head _))))⟩⟩
  · rw [← same, ← inv_eq_of_mul_eq_one_right (FormsAsCovers.Near.Diagonal.scale_mul_log C.L)]; constructor <;> dsimp only [lengths] <;> field_simp
  · rw [same, show fdeg G.n = fdeg (Graph.base G.n) from rfl]; field_simp
  change _ = (a.1 * fdeg (Graph.base G.n))⁻¹⁻¹ • (a.1⁻¹ • (⟨_, fast⟩ : Deg H)).1 + (0 : ℝ) • _
  rw [first, inv_inv, smul_inv_smul₀ (mul_pos a0 f0).ne', zero_smul, add_zero, e]

end FormsAsCovers.Summit.Fibres.Finer
