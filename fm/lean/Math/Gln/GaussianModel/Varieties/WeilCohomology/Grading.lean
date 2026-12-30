import Gln.GaussianModel.Varieties.WeilCohomology.FlowEigenvalues
import Gln.GaussianModel.Varieties.WeilCohomology.LimitOfTheories
import Gln.GaussianModel.Varieties.WeilCohomology.Symmetry

noncomputable section
namespace GaussianVarieties.Weil
open CategoryTheory Module

theorem Flow.euclidean {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (P : Flow V) (j : ℕ) :
    ∃ (n : ℕ) (e : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n)), ∀ G s, P.Moves G s → ∀ x ∈ P.deg j, ‖e (G x)‖ ^ 2 = s ^ j * ‖e x‖ ^ 2 := by
  obtain ⟨q, sym, pos, inv⟩ := P.unitary j
  obtain ⟨π, h⟩ := LinearMap.exists_extend (.id : End ℂ (P.deg j))
  replace h (x) (m : x ∈ P.deg j) : (π x).1 = x := congr(($h ⟨x, m⟩).1)
  let u := (finBasis ℂ V).equivFun ≪≫ₗ (WithLp.linearEquiv 2 ℂ _).symm
  have nonneg (x : P.deg j) : 0 ≤ (q x x).re := (em (x.1 = 0)).elim (fun e => by simp [e]) fun e => (pos _ x.2 e).le
  let core : InnerProductSpace.Core ℂ V :=
    { inner x y := q (π x) (π y) + inner ℂ (u (x - π x)) (u (y - π y))
      conj_inner_symm _ _ := by rw [map_add, sym, inner_conj_symm]
      re_inner_nonneg _ := add_nonneg (nonneg _) (inner_self_nonneg (𝕜 := ℂ))
      add_left _ _ _ := by simp [-map_sub, add_sub_add_comm]; ring
      smul_left _ _ _ := by simp [-map_sub, ← smul_sub]; ring
      definite x z := by
        obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg (nonneg _) (inner_self_nonneg (𝕜 := ℂ))).1 (congrArg Complex.re z)
        simpa [not_not.1 fun n => (pos _ (π x).2 n).ne' a] using re_inner_self_nonpos.1 b.le }
  let := core.toNormedAddCommGroup; let := InnerProductSpace.ofCore core.toCore
  have e (x) (m : x ∈ P.deg j) : ‖x‖ ^ 2 = (q x x).re := (norm_sq_eq_re_inner (𝕜 := ℂ) x).trans (congrArg Complex.re (show _ + _ = _ by simp [h x m]))
  exact ⟨_, (stdOrthonormalBasis ℂ V).repr.toLinearEquiv, fun G s M x m => by
    simp [e x m, e _ (P.map_mem P G rfl M.comm m), inv G s M x m x m, -Complex.ofReal_pow]⟩

namespace Super.Hodge
open H
variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {E X : C} {T : Super E} {ω : T.A X} {d j k : ℕ} (h : T.Hodge ω d) {z : T.Symmetry} {t v w : ℝ} {x y : T.H X}

def polar (h : T.Hodge ω d) : Polar (T.H X) where
  d
  h := LinearMap.comp (form (T := T) (X := X)) H.conj
  ω := .mulLeft ℂ (of ω)
  symm x y := by simp [← H.chi_conj, H.conj_mul, chi_swap x.par]
  eq_zero z := eq_zero fun x => by simpa using z x.par.conj
  adjoint x y := by simp [H.conj_mul, ← mul_assoc]; rw [h.real, (of_comm x.conj ω).eq]
  nilpotent := by rw [LinearMap.pow_mulLeft, ← map_pow, h.nilpotent]; simp
  sign z := by simpa using (h.sign (by simpa using z)).1

@[simp] theorem polar_pow (n : ℕ) : (h.polar.ω ^ n) x = of ω ^ n * x := by simp [polar]

theorem dilates (p : 0 < t) (e : z.act ω = (t : ℂ) • ω) (s : z.scale X = t ^ d) : h.polar.IsSimilitude₂ z.onH.toLinearMap t :=
  ⟨p, by simp [-Complex.coe_smul, polar, e], by simp [polar, ← z.onH_conj, ← map_mul, z.chi_onH, s]⟩

variable (l : 1 < t) (D : h.polar.IsSimilitude₂ z.onH.toLinearMap t)

abbrev flow : Flow (T.H X) := ⟨h.polar, _, t, l, D⟩

theorem one_mem : 1 ∈ (h.flow l D).deg 0 := Flow.mem_deg _ (μ := 1) (End.eigenspace_le_maxGenEigenspace (by simp)) (by simp)

theorem mul_mem (a : x ∈ (h.flow l D).deg v) (b : y ∈ (h.flow l D).deg w) : x * y ∈ (h.flow l D).deg (v + w) := by
  refine Flow.deg_le _ (.comap (.mulRight ℂ y) ((h.flow l D).deg _)) (fun μ p x a => Flow.deg_le _ (.comap (.mulLeft ℂ x) ((h.flow l D).deg (v + w))) (fun ν q y b =>
    (h.flow l D).mem_deg (μ := μ * ν) (x := x * y) ?_ (by simp [p, q, add_div, Real.rpow_add D.pos])) b) a
  rw [End.mem_maxGenEigenspace] at a b
  obtain ⟨i, a⟩ := a
  obtain ⟨j, b⟩ := b
  clear * - a b
  induction i generalizing x y j with
  | zero => simp [show x = 0 from a, -End.mem_maxGenEigenspace]
  | succ i hi => induction j generalizing y with
    | zero => simp [show y = 0 from b, -End.mem_maxGenEigenspace]
    | succ j hj =>
      obtain ⟨k, e⟩ := (End.mem_maxGenEigenspace ..).1 (add_mem (add_mem (Submodule.smul_mem _ ν (hi (z.onH x - μ • x) y a _ b))
        (Submodule.smul_mem _ μ (hj (z.onH y - ν • y) b))) (hi (z.onH x - μ • x) (z.onH y - ν • y) a j b))
      exact (End.mem_maxGenEigenspace ..).2 ⟨k + 1, by rw [← e, pow_succ, End.mul_apply]; congr 1; simp [mul_sub, sub_mul]; module⟩

theorem conj_mem (a : x ∈ (h.flow l D).deg w) : x.conj ∈ (h.flow l D).deg w := by
  refine Flow.deg_le _ (.comap H.conj ((h.flow l D).deg w)) (fun μ p x a => (h.flow l D).mem_deg (μ := starRingEnd ℂ μ) ?_ (by simpa)) a
  rw [End.mem_maxGenEigenspace] at a ⊢
  exact a.imp fun k e => by
    rw [End.pow_apply] at e ⊢
    exact (Function.Semiconj.iterate_right (fun _ => by simp [z.onH_conj]) k x).symm.trans ((congrArg H.conj e).trans (map_zero _))

theorem par_eq (m : x ∈ (h.flow l D).deg j) : x.par = (-1 : ℂ) ^ j • x := by
  refine (h.flow l D).induction (fun j => par.toLinearMap.eqLocus ((-1 : ℂ) ^ j • .id)) (fun j n e x m k => sub_eq_zero.1 (by_contra fun o => ?_))
    (by simp +contextual [polar, pow_add]) j m
  replace k : of ω ^ (n + 1) * (x.par - (-1 : ℂ) ^ j • x) = 0 := by rw [polar_pow] at k; simpa [mul_sub, k] using (map_mul par ..).symm.trans (congrArg par k)
  have pos := (h.flow l D).definite (x := x.par - (-1 : ℂ) ^ j • x) e
    (sub_mem (Flow.map_mem (h.flow l D) _ par.toLinearMap rfl z.onH_par m) (Submodule.smul_mem _ _ m)) (by rwa [polar_pow]) o
  have s := (h.sign k).2
  have p : (x.par - (-1 : ℂ) ^ j • x).par = -(-1 : ℂ) ^ j • (x.par - (-1 : ℂ) ^ j • x) := by obtain s | s := neg_one_pow_eq_or ℂ j <;> simp [s, add_comm]
  generalize x.par - _ = y at pos s p
  obtain rfl : j + n = d := e
  rw [polar_pow] at pos
  rw [add_assoc, pow_add, Even.neg_one_pow ⟨n, rfl⟩, p] at s
  obtain e | e := j.even_or_odd <;> simp [e.neg_one_pow, neg_eq_self, self_eq_neg] at s <;> simp [polar, s] at pos

end Super.Hodge
end GaussianVarieties.Weil
