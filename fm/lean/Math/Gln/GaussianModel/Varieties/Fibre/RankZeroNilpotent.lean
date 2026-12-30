import Gln.GaussianModel.Cohomology.Motive.HodgeRiemann
import Gln.GaussianModel.Cohomology.Variety.SubschemeClass
import Gln.GaussianModel.Cohomology.Variety.ZeroCycles
import Gln.GaussianModel.Cohomology.Weil.Hyperplane

namespace GaussianVarieties.Fibre
open GaussianCohomology RamanujanBound RamanujanBound.Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace Motive

variable {k R : Type} [Field k] [OpField R] [Algebra k R] {X : Variety k} [X.Projective] [X.IsSmooth] {d : ℕ}

theorem push_fromPoint (v : X.Coords k) : push v.fromPoint (1 : ClassSpace _ R) = ord R v.pt.sheaf := push_immersion_one R v.fromPoint

def RankZero (x : ClassSpace X R) : Prop := ∀ v : X.Coords k, pull v.fromPoint x = 0

variable {x : ClassSpace X R}

theorem RankZero.of_nilpotent (h : IsNilpotent x) : RankZero x := fun v => by
  obtain ⟨n, z⟩ := h
  have := congr(pull v.fromPoint $z)
  rw [pull_pow, ← chi_smul_one (pull v.fromPoint x), smul_pow, one_pow, map_zero, smul_eq_zero] at this
  rw [← chi_smul_one (pull v.fromPoint x), smul_eq_zero]
  exact this.imp_left eq_zero_of_pow_eq_zero

variable [IsAlgClosed k]

theorem RankZero.mul_zeroCycle (h : RankZero x) {z : ClassSpace X R} (m : z ∈ zeroCycles X R) : x * z = 0 := by
  refine zeroCycles_le (A := (LinearMap.mulLeft ℝ x).ker) (fun y m => ?_) m
  obtain ⟨v, rfl⟩ := Point.exists_coords m
  rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, ← push_fromPoint, mul_push, h v, zero_mul, map_zero]

variable [IsHard (lin R)]

theorem dot_eq_zero_of_isotropic (p : X.PureDim (d + d)) {g : X.G} (a : X.Ample g) {y : ClassSpace X R} (hx : logLine g * x = 0) (hy : logLine g * y = 0)
    (z : x ⬝ x = 0) : x ⬝ y = 0 := by
  have (t : ℝ) : 0 ≤ 0 * (t * t) + 2 * (-1) ^ (d : ℤ) * (x ⬝ y) * t + (-1) ^ (d : ℤ) * (y ⬝ y) := by
    have := (hodge_riemann (n := 0) (x := t • x + y) p a (by simp [mul_add, hx, hy])).2 d (by push_cast; ring)
    simp only [pow_zero, one_mul, map_add, map_smul, add_apply, smul_apply, z, dot_comm y x, smul_eq_mul] at this
    linarith
  simpa [discrim] using discrim_le_zero this

theorem RankZero.cube (h : RankZero x) (p : X.PureDim d) {g : X.G} (a : X.Ample g) (z : logLine g * x = 0) : x ^ 3 = 0 := by
  refine eq_zero_of_dot _ fun y => ?_
  have := dot_eq_zero_of_isotropic (x := mult x) (y := x ⊠ (x * y)) (p.prod p) (a.prod a) ?_ ?_ ?_
  · rwa [dot_box, app_mult, dot_def, ← mul_assoc, ← pow_three', ← dot_def] at this
  · rw [mult_def, mul_push, logLine_prod]
    simp [add_mul, z]
  · simp [logLine_prod, add_mul, ← mul_assoc, z]
  · have : mult x = pull (X.fst X) x * Δ X := by rw [← comp_mult, Δ_comp]
    nth_rw 2 [this]
    rw [mult_def, push_dot, pull_mul, pull_pull, Map.fst_pair, pull_id, Δ_def, h.mul_zeroCycle (diagonal_mem_zeroCycles p), map_zero]

theorem RankZero.isNilpotent (h : RankZero x) (p : X.PureDim d) : IsNilpotent x := by
  induction d generalizing X with
  | zero => exact ⟨1, by simpa using h.mul_zeroCycle (ord_mem_zeroCycles (V := X.O) (.of_finite fun y _ => Nat.lt_succ_of_le (p.dim_le y)))⟩
  | succ d ih =>
    obtain ⟨g, v⟩ := X.exists_veryAmple
    obtain ⟨f, rfl, tr⟩ := v.exists_transversal
    have := tr.isSmooth
    obtain ⟨n, z⟩ := ih (x := pull (X.cutMap (.span {f.val})) x) (fun v => by rw [pull_pull]; exact h (v.map (X.cutMap _))) (tr.pureDim p)
    refine ⟨(n + 1) * 3, (pow_mul ..).trans <| RankZero.cube (fun v => by simp [h v]) p v.polarises.ample ?_⟩
    exact ((Weil.hyperplane_even p v.embeds tr _).out 1 2).2 (by simp [pow_succ, z])

theorem RankZero.isUnit (h : RankZero (x - 1)) (p : X.PureDim d) : IsUnit x := by simpa using (h.isNilpotent p).isUnit_add_one

end GaussianVarieties.Fibre
