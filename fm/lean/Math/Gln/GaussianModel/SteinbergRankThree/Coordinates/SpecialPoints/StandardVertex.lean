import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Defs
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LevelsAndLattice
import Gln.GaussianModel.SteinbergRankThree.Line.Sites.Discs

noncomputable section

namespace SteinbergRankThree.Coordinates.Cube
open Matrix Function

variable {𝔉 : Type} [Field 𝔉] [NumberField 𝔉] {v : GaussianFoundations.Ideles.Place 𝔉} {F : Type} [NontriviallyNormedField F]

theorem norm_mulVec_of_near [IsUltrametricDist F] {g : Matrix (Fin 3) (Fin 3) F} {θ : ℝ} (h : ∀ i j, ‖(g - 1) i j‖ ≤ θ) (l : θ < 1) (y) : ‖g *ᵥ y‖ = ‖y‖ := by
  obtain rfl | n := eq_or_ne y 0
  · simp
  have p : 0 ≤ θ := (norm_nonneg _).trans (h 0 0)
  have : ‖(g - 1) *ᵥ y‖ ≤ θ * ‖y‖ := (pi_norm_le_iff_of_nonempty _).2 fun i =>
    show ‖∑ j, (g - 1) i j * y j‖ ≤ θ * ‖y‖ from IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => by grw [norm_mul, h, norm_le_pi_norm y]
  have k := this.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 n) l)
  simpa [sub_mulVec] using (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm k.ne).trans (max_eq_right k.le)

variable [Datum] [NormedAlgebra ℚ_[ℓ] F] (Q : Line.Embedding v F) (z : Fin 3 → F)

structure Standard : Prop where
  base : Q.base = ℓ
  pnorm : GaussianFoundations.Ideles.pnorm v = ℓ ^ 3
  norm_dot (y) : ‖dot z y‖ = ‖y‖
  range_dot : Set.range (dot z) = closure (.range Q.pos)

structure Aligned (e : (Fin 3 → 𝔉) → D) (g : Matrix (Fin 3) (Fin 3) F) (Ψ : (Fin 3 → Away v) ≃ₜ Addr) : Prop where
  surjective : Surjective e
  norm_eq (y) : ‖g *ᵥ y‖ = ‖y‖
  site (c) : site z (matL (e c)) = g *ᵥ fun j => Q.pos (c j)
  addr (c) : addr (e c) = Ψ fun j => Line.addr v (c j)

variable {Q z}

theorem range_site : Set.range (site z) = .pi .univ fun _ => .range (dot z) := Set.range_piMap fun _ => dot z

theorem closure_sites : closure (.range fun a => site z (matL a)) = .range (site z) :=
  (closure_minimal (Set.range_comp_subset_range ..) (site z).range.closed_of_finiteDimensional).antisymm <| by
    simpa [← Set.range_comp, comp_def] using (site z).continuous_of_finiteDimensional.range_subset_closure_image_dense denseRange_matL

namespace Standard
variable (h : Standard Q z) {m : ℕ}
include h

theorem indep : LinearIndependent ℚ_[ℓ] z := Fintype.linearIndependent_iff.2 fun y e =>
  congrFun (norm_eq_zero.1 (by rw [← h.norm_dot y, dot_apply, e, norm_zero]))

theorem distorts : HasBoundedDistortion z 1 := fun y => by simp [h.norm_dot]

theorem mem_disc {c} : c ∈ Line.disc v m ↔ ‖Q.pos c‖ ≤ ℓ ^ m := by simp [← Q.norm_pos_le, h.base]

theorem mem_discs {c : Fin 3 → 𝔉} : (∀ j, c j ∈ Line.disc v m) ↔ ‖fun j => Q.pos (c j)‖ ≤ ℓ ^ m := by
  simp only [h.mem_disc, pi_norm_le_iff_of_nonempty]

theorem mem_matricesWithRowsInSubgroup {a} : a ∈ matricesWithRowsInSubgroup m ↔ ‖site z a‖ ≤ ℓ ^ m := by
  simp only [Coordinates.mem_matricesWithRowsInSubgroup, mem_rowBall_iff_norm_le, pi_norm_le_iff_of_nonempty, site_apply, h.norm_dot]

end Standard

namespace Aligned
variable {e g Ψ} (a : Aligned Q z e g Ψ) (h : Standard Q z)
include a

theorem isUnit : IsUnit g := mulVec_injective_iff_isUnit.1 (AddMonoidHomClass.isometry_of_norm g.mulVecLin a.norm_eq).injective

include h

theorem mem_matricesWithRowsInSubgroup {c m} : matL (e c) ∈ matricesWithRowsInSubgroup m ↔ ∀ j, c j ∈ Line.disc v m := by rw [h.mem_matricesWithRowsInSubgroup, a.site, a.norm_eq, h.mem_discs]

theorem image_range : g.mulVec '' .range (Coordinates.site z) = .range (Coordinates.site z) := by
  obtain ⟨g, rfl⟩ := a.isUnit
  let f : (Fin 3 → F) ≃ₜ (Fin 3 → F) := ⟨⟨g.1.mulVec, g⁻¹.1.mulVec, fun _ => by simp, fun _ => by simp⟩, by fun_prop, by fun_prop⟩
  change f '' _ = _
  nth_rw 2 [← closure_sites]
  rw [range_site, h.range_dot, ← closure_pi_set, f.image_closure, ← Set.range_piMap, ← Set.range_comp, ← a.surjective.range_comp]
  exact congrArg _ (congrArg _ (funext fun c => (a.site c).symm))

end Aligned
end SteinbergRankThree.Coordinates.Cube
