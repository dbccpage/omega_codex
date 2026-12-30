import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup.Subgroups

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Matrix

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  {a b g u κ : G k n} {S S' : Set (Option (Place k))} {v : Place k} {ψ : AddChar (Adele k) Circle}

open Grp

@[simp] theorem norm_generic (g : G k n) : ‖generic ψ g‖ = 1 := Circle.norm_coe _

def Grp.super : Matrix (Fin n) (Fin n) (Adele k) →+ Adele k where
  toFun x := ∑ i : Fin n, ∑ j : Fin n with i.1 + 1 = j.1, x i j
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

theorem Grp.super_apply (x : Matrix (Fin n) (Fin n) (Adele k)) : super x = ∑ i : Fin n, ∑ j : Fin n with i.1 + 1 = j.1, x i j := rfl

theorem Grp.generic_eq (g : G k n) : generic ψ g = ψ (super g.1) := rfl

theorem Grp.super_congr {x y : Matrix (Fin n) (Fin n) (Adele k)} (h : ∀ i j : Fin n, i.1 + 1 = j.1 → x i j = y i j) :
    super x = super y := by
  rw [super_apply, super_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => h i j (Finset.mem_filter.1 hj).2

theorem Grp.super_one : super (1 : Matrix (Fin n) (Fin n) (Adele k)) = 0 :=
  (super_congr (y := 0) fun i j h => Matrix.one_apply_ne (by omega)).trans (map_zero _)

theorem Grp.super_mem {R : Subring (Adele k)} (h : ∀ i j, g i j ∈ R) : super g.1 ∈ R := by
  rw [super_apply]
  exact R.sum_mem fun _ _ => R.sum_mem fun _ _ => h _ _

@[simp] theorem generic_one : generic ψ (1 : G k n) = 1 := by simp [generic_eq, super_one]

theorem generic_mul (ha : a ∈ Uni k n) (hb : b ∈ Uni k n) : generic ψ (a * b) = generic ψ a * generic ψ b := by
  rw [generic_eq, generic_eq, generic_eq, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← map_add, super_congr (y := a.1 + b.1)]
  intro i j h
  rw [mem_Uni] at ha hb
  rw [Units.val_mul, Matrix.mul_apply, Fintype.sum_eq_add j i (by omega), ha.2, hb.2, one_mul, mul_one, Matrix.add_apply]
  intro l hl
  obtain h | h : l < i ∨ j < l := by omega
  · rw [ha.1 h, zero_mul]
  · rw [hb.1 h, mul_zero]

theorem generic_inv (ha : a ∈ Uni k n) : generic ψ a⁻¹ = starRingEnd ℂ (generic ψ a) := by
  rw [← Complex.inv_eq_conj (norm_generic a)]
  exact eq_inv_of_mul_eq_one_left (by rw [← generic_mul (inv_mem ha) ha, inv_mul_cancel, generic_one])

theorem generic_of_global {p₀} (hψ : IsChar p₀ ψ) (h : g ∈ global k n) : generic ψ g = 1 := by
  obtain ⟨x, e⟩ := super_mem (R := (principal k).range) (mem_global_iff.1 h)
  rw [generic_eq, ← e, hψ.global, Circle.coe_one]

theorem generic_of_real {p₀} (hψ : IsChar p₀ ψ) (h : g ∈ real k n) : generic ψ g = 1 := by
  rw [generic_eq, hψ.real _ (super_mem (real_entry h)), Circle.coe_one]

theorem absDet_pos (g : G k n) : 0 < absDet g := ideleNorm_pos (Matrix.GeneralLinearGroup.det g)
@[simp] theorem absDet_one : absDet (1 : G k n) = 1 := by simp [absDet]

theorem absDet_mul (a b : G k n) : absDet (a * b) = absDet a * absDet b :=
  (congrArg ideleNorm (Matrix.det_mul a.1 b.1)).trans (ideleNorm_mul _ _)

theorem absDet_inv (g : G k n) : absDet g⁻¹ = (absDet g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← absDet_mul, inv_mul_cancel, absDet_one])

theorem absDet_transp (g : G k n) : absDet (transp g) = absDet g := congrArg ideleNorm (Matrix.det_transpose g.1)

theorem norm_det_torus (t : Fin n → (Adele k)ˣ) : ‖(torus t).1.det.2‖ = ∏ i, ‖(t i).1.2‖ := by
  rw [det_torus, finNorm_prod]

theorem absDet_torus (t : Fin n → (Adele k)ˣ) : absDet (torus t) = ∏ i, ‖(t i).1.1‖ ^ 2 * ‖(t i).1.2‖ := by
  rw [absDet, norm_det_torus, det_torus, Prod.fst_prod, norm_prod, Finset.prod_mul_distrib, Finset.prod_pow]

theorem norm_det_snd_mul (a b : G k n) : ‖(a * b).1.det.2‖ = ‖a.1.det.2‖ * ‖b.1.det.2‖ := by
  rw [Units.val_mul, Matrix.det_mul, Prod.snd_mul, finNorm_mul]

theorem absDet_of_mem_Uni (h : u ∈ Uni k n) : absDet u = 1 := by simp [absDet, det_of_mem_Uni h]
theorem absDet_of_mem_maximalCompact (h : κ ∈ Kmax k n) : absDet κ = 1 := by simp [absDet, norm_det_of_mem_maximalCompact h]

theorem absDet_of_mem_global [IsImaginaryQuadratic k] (h : g ∈ global k n) : absDet g = 1 := by
  obtain ⟨γ, rfl⟩ := h
  exact (congrArg ideleNorm ((principal k).map_det γ.1)).symm.trans (ideleNorm_principal γ.det_ne_zero)

theorem absDet_realUnit [IsImaginaryQuadratic k] (x : Fin n → ℝ) (d : Fin n → {d : ℚ // 0 < d}) :
    absDet (torus fun i => realUnit k (x i) (d i)) = ∏ i, (Real.exp (x i) / (d i).1) ^ 2 :=
  (absDet_torus _).trans (Finset.prod_congr rfl fun _ _ => ideleNorm_realUnit _ _)

def elem {i j : Fin n} (h : i ≠ j) (x : Adele k) : G k n :=
  ⟨Matrix.transvection i j x, Matrix.transvection i j (-x), by simp [Matrix.transvection_mul_transvection_same _ _ h],
    by simp [Matrix.transvection_mul_transvection_same _ _ h]⟩

variable {i j : Fin n} (h : i ≠ j) {x : Adele k}

theorem coe_elem (x : Adele k) : (elem h x).1 = 1 + Matrix.single i j x := rfl

theorem elem_mem_Uni (l : i < j) (x) : elem h x ∈ Uni k n := fun i' j' l' => by
  rw [coe_elem, Matrix.add_apply, Matrix.single_apply_of_ne _ _ _ _ _ (by omega), add_zero, Units.val_one]

theorem elem_mem_principalCongruenceAdelic {q} (h0 : x.1 = 0) (hx : IsMul q x) : elem h x ∈ PrincipalCongruenceAdelic k n q := by
  have key {x} (hx : IsMul q x) (i' j') : IsMul q (((elem h x : G k n).1 - 1) i' j') := by
    rw [coe_elem, add_sub_cancel_left, Matrix.single_apply]; split_ifs <;> simp [hx]
  refine mem_principalCongruenceAdelic_of ((agree_none_iff.1 fun i' j' => ?_).trans (map_one _)) (key hx) (key hx.neg)
  rw [coe_elem, Matrix.add_apply, Matrix.single_apply]; split_ifs <;> simp [h0]

theorem torus_mul_elem (t) (x : Adele k) : torus t * elem h x = elem h ((t i).1 * x * (t j)⁻¹.1) * torus t := by
  refine Units.ext ?_
  simp only [Units.val_mul, coe_elem, coe_torus, mul_add, add_mul, mul_one, one_mul, add_right_inj]
  refine Matrix.ext fun i' j' => ?_
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply]
  split_ifs with e <;> simp [e]

theorem generic_elem (x : Adele k) : generic ψ (elem h x) = if i.1 + 1 = j.1 then (ψ x : ℂ) else 1 := by
  have : super (Matrix.single i j x) = if i.1 + 1 = j.1 then x else 0 := by
    rw [super_apply, Finset.sum_eq_single i (fun l _ hl => by simp [hl.symm]) (by simp)]
    simp [Matrix.single_apply]
  rw [generic_eq, coe_elem, map_add, super_one, zero_add, this]
  split_ifs <;> simp

end AutomorphicGLn.Family
