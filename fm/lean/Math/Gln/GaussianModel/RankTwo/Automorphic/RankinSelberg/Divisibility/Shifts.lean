import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.TestVectors.EulerUnramifiedComputation
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.ShiftPolynomial
import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.TateConvergence

noncomputable section
namespace Automorphic.Rankin
open NumberField Filter Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open MeasureTheory hiding integral
open Complex (I)
open mixedEmbedding (mixedSpace)
open scoped SchwartzMap Classical
variable {F : Type} [Field F] [NumberField F]
open Vectors (Fn W IsVector Space shifts shifts_cons)
open Matrix.GeneralLinearGroup (upperRightHom)
variable {f : Eigenform F} {S T : Finset (Place F)} {φ φ' J : Fn F} {Ω : Set (GA F)} {v : Place F} {χ : Class F →ₜ* Circle} {s : ℂ} {g : GA F}

namespace Divides

def body (S : Finset (Place F)) (J : Fn F) (χ : Class F →ₜ* Circle) (s : ℂ) (g : GA F) : Idele F → ℂ :=
  (shell S).indicator fun y => J (diagonalGL y 1 * g) * power χ (s - 1) y

theorem mul_mem_shell {t y : Idele F} (m : t ∈ unitsOff S) : t * y ∈ shell S ↔ y ∈ shell S :=
  forall₂_congr fun v h => by simp [show ‖ev v t.1‖ = 1 from m v h]

theorem body_mul {t : Idele F} (m : t ∈ unitsOff S) (y) :
    body S J χ s g (t * y) = power χ (s - 1) t * (shell S).indicator (fun y => J (diagonalGL (t * y) 1 * g) * power χ (s - 1) y) y := by
  simp only [body, Set.indicator, mul_mem_shell m, QuotientGroup.mk_mul, map_mul]; split_ifs <;> ring

theorem integral_shifts (i : Integrable (body S J χ s g)) {P : List (Idele F × ℂ)} (m : ∀ p ∈ P, p.1 ∈ unitsOff S) :
    Integrable (body S (shifts P J) χ s g) ∧ (P.map fun p => 1 - p.2 * power χ (s - 1) p.1).prod * ∫ y, body S J χ s g y =
      power χ (s - 1) ((P.map Prod.fst).prod : Idele F) * ∫ y, body S (shifts P J) χ s g y := by
  induction P with
  | nil => simpa
  | cons p P h =>
    rw [List.forall_mem_cons] at m
    obtain ⟨i, h⟩ := h m.2
    have n := (Group.isUnit (p.1 : Class F)).map (power χ (s - 1))
    have e (y) : power χ (s - 1) p.1 * body S (shifts (p :: P) J) χ s g y =
        body S (shifts P J) χ s g (p.1 * y) - p.2 * power χ (s - 1) p.1 * body S (shifts P J) χ s g y := by
      rw [body_mul m.1]; simp only [body, Set.indicator, shifts_cons, ← mul_assoc, diagonalGL_mul, mul_one]; split_ifs <;> ring
    refine ⟨(integrable_const_mul_iff n _).1 (by simp only [e]; exact (i.comp_mul_left _).sub (i.const_mul _)), ?_⟩
    have k := integral_congr_ae (μ := volume) (.of_forall e)
    rw [integral_sub (i.comp_mul_left _) (i.const_mul _), integral_const_mul, integral_const_mul, integral_mul_left_eq_self] at k
    simp only [List.map_cons, List.prod_cons, QuotientGroup.mk_mul, map_mul]
    linear_combination (1 - p.2 * power χ (s - 1) p.1) * h - power χ (s - 1) ((P.map Prod.fst).prod : Idele F) * k

def Flat (J : Fn F) : Prop := ∀ x z g, J (upperRightHom x * (diagonalGL z z * g)) = J g

theorem flat (m : IsVector f S φ) (m' : IsVector f S φ') (P) : Flat (shifts P (W φ * star (W φ'))) := by
  induction P with intro x z g
  | nil =>
    have e (c : Circle) (a b : ℂ) : c * a * conj (c * b) = a * conj b := by rw [map_mul, mul_mul_mul_comm, Complex.mul_conj]; simp
    change W φ _ * conj (W φ' _) = W φ _ * conj (W φ' _)
    rw [m.W_upper, m'.W_upper, m.W_central, m'.W_central, e, e]
  | cons p P h =>
    rw [shifts_cons, shifts_cons, h, ← mul_assoc, diagonalGL_mul_upper, mul_assoc, ← mul_assoc _ _ g, ← diagonalGL_comm, mul_assoc _ _ g, h]

theorem Flat.body (h : Flat J) {d : Idele F} (m : d ∈ unitsOff S) (x y) : body S J χ s (upperRightHom x * diagonalGL d⁻¹ d * g) y =
    power χ (s - 1) (d * d : Idele F) * body S J χ s g ((d * d)⁻¹ * y) := by
  rw [body_mul (inv_mem (mul_mem m m)), ← mul_assoc, ← map_mul, QuotientGroup.mk_inv, mul_inv_cancel, map_one, one_mul]
  refine if_congr .rfl (congrArg (· * _) ?_) rfl
  rw [← mul_assoc, ← mul_assoc, diagonalGL_mul_upper]
  refine .trans (congrArg J ?_) (h ((y * 1⁻¹ : Idele F) * x) d _)
  rw [mul_assoc (upperRightHom _), mul_assoc (upperRightHom _), ← mul_assoc (diagonalGL d d), diagonalGL_mul, diagonalGL_mul]
  simp [mul_assoc, mul_comm y]

def Steady (v : Place F) (Ω : Set (GA F)) (J : Fn F) : Prop := ∃ r > 0, ∀ k ∈ Ω, ∀ y : Idele F, ‖ev v y.1‖ ≤ r →
  ∀ u : (v.adicCompletion F)ˣ, ‖u.1‖ = 1 → J (diagonalGL (y * atFin v u) 1 * k) = J (diagonalGL y 1 * k)

theorem Steady.shifts (a : Steady v Ω φ) (b : Steady v Ω φ') (P) : Steady v Ω (shifts P (φ * star φ')) := by
  induction P with
  | nil =>
    obtain ⟨r, p, a⟩ := a
    obtain ⟨r', q, b⟩ := b
    exact ⟨min r r', lt_min p q, fun k m y l u n => by simp [a k m y (le_min_iff.1 l).1 u n, b k m y (le_min_iff.1 l).2 u n]⟩
  | cons p P h =>
    obtain ⟨r, q, h⟩ := h
    have z : 0 < ‖ev v p.1.1‖ := (fin v p.1).norm_pos
    refine ⟨min r (r / ‖ev v p.1.1‖), by positivity, fun k m y l u n => ?_⟩
    rw [le_min_iff, le_div_iff₀' z] at l
    simp only [shifts_cons, ← mul_assoc, diagonalGL_mul, mul_one, h k m y l.1 u n, h k m (p.1 * y) (by simpa using l.2) u n]

def size (S : Finset (Place F)) : Idele F →* ℝ where
  toFun y := mixedEmbedding.norm (arch y.1) * ∏ v ∈ S, ‖ev v y.1‖
  map_one' := by simp
  map_mul' x y := by simp only [Units.val_mul, map_mul, norm_mul, Finset.prod_mul_distrib]; ring

theorem size_apply (y : Idele F) : size S y = mixedEmbedding.norm (arch y.1) * ∏ v ∈ S, ‖ev v y.1‖ := rfl

def Small (S : Finset (Place F)) (Ω : Set (GA F)) (J : Fn F) : Prop :=
  ∃ N ≠ 0, ∀ B, ∃ C ≥ 0, ∀ k ∈ Ω, ∀ y, ‖J (diagonalGL y 1 * k)‖ ≤ C * size S y ^ 2 * Tate.envelope N B y.1

theorem norm_ev_unit {u : (v.adicCompletion F)ˣ} (e : ‖u.1‖ = 1) (w) : ‖ev w (atFin v u).1‖ = 1 := by
  obtain rfl | h := eq_or_ne w v; rwa [ev_atFin]; rw [ev_atFin_ne h, norm_one]

theorem Small.insert {P} (a : Small S Ω (shifts P J)) (b : Steady v Ω (shifts P J)) (o : v ∉ S) {u : (v.adicCompletion F)ˣ} (e : ‖u.1‖ = 1) :
    Small (insert v S) Ω (shifts ((atFin v u, 1) :: P) J) := by
  obtain ⟨N, n, a⟩ := a
  obtain ⟨r, p, b⟩ := b
  refine ⟨N, n, fun B => ?_⟩
  obtain ⟨C, c, a⟩ := a B
  refine ⟨2 * C / r ^ 2, by positivity, fun k m y => ?_⟩
  have : 0 ≤ Tate.envelope N B y.1 := by unfold Tate.envelope; positivity
  rw [shifts_cons, ← mul_assoc, diagonalGL_mul, one_mul, one_mul, mul_comm _ y]
  obtain l | l := le_total ‖ev v y.1‖ r
  · rw [b k m y l u e, sub_self, norm_zero]; positivity
  have one := norm_ev_unit e
  have x : size S (y * atFin v u) = size S y := by rw [size_apply, size_apply]; simp only [Units.val_mul, map_mul, norm_mul, one, arch_atFin, mul_one]
  have z : Tate.envelope N B (y * atFin v u).1 = Tate.envelope N B y.1 := by
    simp only [Tate.envelope, mem_integral, Units.val_mul, map_mul, norm_mul, one, arch_atFin, mul_one]
  grw [norm_sub_le, a k m, a k m, x, z]
  rw [show size (Insert.insert v S) y = ‖ev v y.1‖ * size S y by simp only [size_apply, Finset.prod_insert o]; ring, mul_pow]
  grw [← l]; apply le_of_eq; field_simp; ring

theorem Small.extend {P} (a : Small S Ω (shifts P J)) (b : ∀ v ∉ S, ∀ P, Steady v Ω (shifts P J))
    (r : ∀ v ∈ T, v ∉ S → ∃ u, ‖u.1‖ = 1 ∧ χ (atFin v u) ≠ 1) : ∃ Q, Small (T ∪ S) Ω (shifts (Q ++ P) J) ∧ (∀ p ∈ Q, ∀ v, ‖ev v p.1.1‖ = 1) ∧
      ∃ c ≠ 0, ∀ s, (Q.map fun p => 1 - p.2 * power χ s p.1).prod = c := by
  induction T using Finset.induction with
  | empty => exact ⟨[], by simpa⟩
  | insert v T _ h =>
    rw [Finset.forall_mem_insert] at r
    rw [Finset.insert_union]
    by_cases m : v ∈ T ∪ S
    · rw [Finset.insert_eq_of_mem m]; exact h r.2
    obtain ⟨Q, a, q, c, z, e⟩ := h r.2
    obtain ⟨u, n, x⟩ := r.1 (by simp_all)
    refine ⟨(atFin v u, 1) :: Q, a.insert (b v (Finset.notMem_union.1 m).2 _) m n, List.forall_mem_cons.2 ⟨norm_ev_unit n, q⟩, (1 - χ (atFin v u)) * c,
      mul_ne_zero (sub_ne_zero.2 fun h => x (Circle.ext h.symm)) z, fun s => ?_⟩
    rw [List.map_cons, List.prod_cons, e, power_apply, pos_mk, inorm_eq]
    simp only [norm_ev_unit n, arch_atFin]; simp

theorem Small.lintegral_le (a : Small S Ω J) (p : 0 < s.re) : ∃ C ≠ ⊤, ∀ k ∈ Ω, ∫⁻ y, ‖body S J χ s k y‖ₑ ≤ C := by
  obtain ⟨N, n, a⟩ := a
  obtain ⟨B, b⟩ := exists_nat_gt (Module.finrank ℚ F * (s.re + 1))
  obtain ⟨C, c, a⟩ := a B
  refine ⟨_, ((integrable_envelope_rpow n (by linarith) b).const_mul (C * (inorm (Tate.different F) / size S (Tate.different F)) ^ 2)).2.ne,
    fun k m => lintegral_mono fun y => enorm_le_iff_norm_le.2 ?_⟩
  by_cases h : y ∈ shell S; swap
  · rw [body, Set.indicator_of_notMem h, norm_zero]; positivity
  have e : inorm (Tate.different F * y) = size S (Tate.different F * y) := by
    rw [inorm_eq, finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v => not_imp_comm.1 (h v), size_apply]
  rw [map_mul, map_mul, mul_comm (size S _), ← div_eq_iff ((Group.isUnit _).map (size S)).ne_zero] at e
  have q := inorm_pos y
  rw [body, Set.indicator_of_mem h, norm_mul, norm_power_mk]
  grw [a k m, ← e]
  refine (le_of_eq ?_).trans (Real.le_norm_self _)
  simp only [Complex.sub_re, Complex.one_re, Real.rpow_sub_one q.ne', Real.rpow_add_one q.ne']; field_simp

end Automorphic.Rankin.Divides
