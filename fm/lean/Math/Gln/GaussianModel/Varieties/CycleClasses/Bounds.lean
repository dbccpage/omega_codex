import Gln.GaussianModel.Varieties.CycleClasses.Limit
import Gln.GaussianModel.Varieties.CycleClasses.Multiplier
import Gln.GaussianModel.Varieties.Germ.BoundedSections

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Germs
open Filter Topology GaussianCohomology ClassSpace GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Class

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {X Y : Variety Qbar} {S T : Blocks} [e : Embedded X S] [e' : Embedded Y T] (γ : Germs F R)

variable (S) in
abbrev stages : Stages S ℕ := ⟨fun i => S.units (γ.n i), fun i => S.units_pos (γ.pos i)⟩

theorem vol_stages (i) : (γ.stages S).vol i = S.volAt (γ.n i) := by simp [Stages.vol, Blocks.volAt]

namespace BoundedCl
variable {γ} [IsHard (lin R)] [AlgClosed R] {x x' : ℕ → ClassSpace X R} {y : ℕ → ClassSpace Y R} (f : Map Y X) [f.Linear] [m : f.Moderate]

theorem of_le (h : γ.BoundedCl x) {C : ℝ} (C0 : 0 ≤ C) (l : ∀ i, e.norm R (S.units (γ.n i)) (x' i) ≤ C * e.norm R (S.units (γ.n i)) (x i)) : γ.BoundedCl x' :=
  have ⟨D, h⟩ := h
  ⟨C * D, h.mono fun i h => by grw [l, h, mul_assoc]⟩

theorem one : γ.BoundedCl fun _ => (1 : ClassSpace X R) := by
  obtain ⟨m, g⟩ := (Jets.eventually_goodFrom X X.O).exists
  obtain ⟨C, C0, a⟩ := Class.exists_norm_ord_le R X m
  obtain ⟨D, -, b⟩ := e.exists_finrank_le fun _ => (m + (S.width + 1) : ℕ)
  refine ⟨C * D, .of_forall fun i => (a _ X.O .of_finite (g _ (S.units_pos (γ.pos i)))).trans ?_⟩
  rw [mul_assoc, ← vol_stages, ← unit_nsmul]
  exact mul_le_mul_of_nonneg_left (b _ _ (S.units_pos (γ.pos i)) (by simp [-Blocks.cast_units])) C0.le

protected theorem push (h : γ.BoundedCl y) : γ.BoundedCl fun i => (S.volAt (γ.n i) / T.volAt (γ.n i)) • push f (y i) := by
  obtain ⟨m, g⟩ := m.out
  obtain ⟨C, C0, a⟩ := Class.exists_norm_push_le R f m
  obtain ⟨D, h⟩ := h
  refine ⟨C * D, h.mono fun i h => ?_⟩
  have := γ.volAt_pos S i
  have := γ.volAt_pos T i
  grw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), a _ _ (g _ (γ.pos i)), h]
  exact le_of_eq (by field)

protected theorem chi (h : γ.BoundedCl x) : ∃ C, ∀ᶠ i in γ.filter, |chi (x i) / S.volAt (γ.n i)| ≤ C :=
  have ⟨D, h⟩ := h
  ⟨(S.width + 1) * D, h.mono fun i h => by grw [abs_div, abs_of_pos (γ.volAt_pos S i), div_le_iff₀ (γ.volAt_pos S i), Class.abs_chi_le (S.units (γ.n i)), h, mul_assoc]⟩

protected theorem box (h : γ.BoundedCl x) (h' : γ.BoundedCl y) : γ.BoundedCl fun i => x i ⊠ y i := by
  obtain ⟨C, C0, l⟩ := Class.exists_norm_box_le R X Y
  obtain ⟨A, a⟩ := h
  obtain ⟨B, b⟩ := h'
  refine ⟨C * (A * B), (a.and b).mono fun i h => (l ..).trans ?_⟩
  rw [mul_assoc, Blocks.volAt_prod]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul h.1 h.2 (apply_nonneg ..) ((apply_nonneg ..).trans h.1)) C0.le).trans_eq (by ring)

protected theorem pull (h : γ.BoundedCl x) : γ.BoundedCl fun i => pull f (x i) := by
  obtain ⟨m, g⟩ := (inferInstance : (f.prodMap (.id X)).Moderate).out
  obtain ⟨C, C0, l⟩ := diagonal_mem (R := R) (s := γ.stages S) (γ.stages (T.prod S)) (f.prodMap (.id X)) fun i => g _ (γ.pos i)
  refine (((one.box h).of_le C0 fun i => l i _).push (Y.fst X)).congr fun i => ?_
  dsimp only
  rw [smul_mul_assoc, map_smul, smul_smul, vol_stages, Blocks.volAt_prod, div_mul_cancel_left₀ (by simp), inv_mul_cancel₀ (by simp), one_smul,
    ← CorrespondenceSpace.comp_graph, CorrespondenceSpace.Δ_comp, CorrespondenceSpace.graph, push_mul]
  simp

theorem mul (h : γ.BoundedCl x) (h' : γ.BoundedCl x') : γ.BoundedCl fun i => x i * x' i := ((h.box h').pull _).congr fun _ => (ClassSpace.mul_def ..).symm

end BoundedCl

end GaussianVarieties.Germs
