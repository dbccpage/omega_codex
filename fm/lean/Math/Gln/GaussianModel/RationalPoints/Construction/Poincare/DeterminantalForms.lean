import Gln.GaussianModel.RationalPoints.Construction.Poincare.WeightMatrices

noncomputable section
namespace GaussianFoundations.Points.Construction.Poincare
open Herm ComplexConjugate Complex

theorem exists_abs_le {σ : Type} [Fintype σ] (N : Herm σ) : ∃ C : ℝ, ∀ (δ : Herm σ → ℝ) (r : ℝ), Determinantal δ → 0 ≤ r → (∀ n : ℕ, 0 ≤ δ (n • 1)) →
    (∀ N (m : ℕ), Effective N → Effective (m • 1 - N) → δ N ≤ m ^ 2 * r) → |δ N| ≤ C * r := by
  have step {δ : Herm σ → ℝ} (h : Determinantal δ) N a : δ N = 2 * δ (N + square a) - δ (N + square a + square a) := by simpa using h.extrapolate N a 1
  induction N using Herm.extrapolate with
  | step N a h h' =>
    obtain ⟨C, h⟩ := h; obtain ⟨C', h'⟩ := h'
    refine ⟨2 * C + C', fun δ r d p x y => ?_⟩
    grw [step d N a, abs_sub, abs_mul, h δ r d p x y, h' δ r d p x y]; simp [add_mul, mul_assoc]
  | eff N e =>
    have above (N : Herm σ) : ∃ m : ℕ, Effective (m • 1 - N) := by simpa [sub_eq_add_neg] using (eventually_effective (-N)).exists
    obtain ⟨C, c, h⟩ := Herm.descend (p := fun N => ∃ C ≥ (0 : ℝ), ∀ (δ : Herm σ → ℝ) (r : ℝ), Determinantal δ → (∀ n : ℕ, 0 ≤ δ (n • 1)) →
        (∀ N (m : ℕ), Effective N → Effective (m • 1 - N) → δ N ≤ m ^ 2 * r) → -(C * r) ≤ δ N) (fun n => ⟨0, by simp +contextual⟩)
      (fun N a e ⟨C, c, h⟩ => (above (N + square a + square a)).elim fun m k => ⟨2 * C + m ^ 2, by positivity, fun δ r d x y => by
        linarith [step d N a, h δ r d x y, y _ m ((e.add_sq a).add_sq a) k]⟩) e
    obtain ⟨m, k⟩ := above N
    exact ⟨C + m ^ 2, fun δ r d p x y => abs_le.2 ⟨by nlinarith [h δ r d x y], by nlinarith [y N m e k]⟩⟩

def block (N N' : Herm (Fin 2)) : Herm Four := push (·, 0) N + push (·, 1) N'

theorem block_apply (N N' j l) : block N N' j l = if j.2 = l.2 then if j.2 = 0 then N j.1 l.1 else N' j.1 l.1 else 0 := by
  obtain ⟨i, j⟩ := j; obtain ⟨i', l⟩ := l
  fin_cases j <;> fin_cases l <;> simp [block, push_eq, pull_apply, Pi.single_apply, apply_ite star, -Fin.sum_univ_two]

def pairing (c : ℝ × ℝ × ℂ) (N : Herm (Fin 2)) : ℝ := c.1 * (N 0 0 : ℂ).re + c.2.1 * (N 1 1 : ℂ).re + (c.2.2 * N 0 1).re

def fourRows : Fin 4 → Fin 2 → GaussianInt := ![![1, 0], ![0, 1], ![1, 1], ![1, ⟨0, 1⟩]]

def ofValues : (Fin 4 → ℝ) →L[ℝ] ℝ × ℝ × ℂ := LinearMap.toContinuousLinearMap
  ⟨⟨fun f => (f 0, f 1, ⟨f 2 - f 0 - f 1, f 0 + f 1 - f 3⟩), fun _ _ => by simp [Complex.ext_iff]; grind⟩, fun _ _ => by simp [Complex.ext_iff]; grind⟩

theorem ofValues_pairing (c) : ofValues (fun r => pairing c (square (fourRows r))) = c := by
  refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp [ofValues, pairing, fourRows, GaussianInt.toComplex_def']
  ring

@[simp] theorem _root_.GaussianFoundations.Points.Herm.det_square (a : Fin 2 → GaussianInt) : (square a).det = 0 := by
  simp only [det, sq_apply, map_mul, GaussianInt.toComplex_star, ← normSq_eq_conj_mul_self, ofReal_re, normSq_conj, sub_self]

theorem _root_.GaussianFoundations.Points.Herm.det_neg (N : Herm (Fin 2)) : (-N).det = N.det := by simp [det]

structure IsQuadratic (δ : Herm Four → ℝ) : Prop where
  det : Determinantal δ
  degree : DegreeLe δ 2
  zero : δ 0 = 0
  even (N) : δ (-N) = δ N

variable (δ : Herm Four → ℝ)

def coef (j l p q : Four) : ℂ := Herm.deriv j l (Herm.deriv p q fun N => (δ N : ℂ)) 0

def mixedCoef (N' : Herm (Fin 2)) (i j : Fin 2) : ℂ := ∑ p, ∑ q, N' p q * coef δ (i, 0) (j, 0) (p, 1) (q, 1)

def cross (N' : Herm (Fin 2)) : ℝ × ℝ × ℂ := ((mixedCoef δ N' 0 0).re, (mixedCoef δ N' 1 1).re, 2 * mixedCoef δ N' 0 1)

theorem cross_nsmul (n : ℕ) (N') : cross δ (n • N') = (n : ℝ) • cross δ N' := by
  have (i j : Fin 2) : mixedCoef δ (n • N') i j = n * mixedCoef δ N' i j := by simp [mixedCoef]; ring
  simp [cross, this, mul_left_comm]

theorem conj_coef (j l p q) : conj (coef δ j l p q) = coef δ l j q p := by
  have := congrFun (deriv_conj l j (Herm.deriv p q fun N => (δ N : ℂ))) 0
  rw [← deriv_conj] at this; simpa [coef] using this.symm

theorem conj_entry {σ : Type} (N : Herm σ) (i j) : conj (N i j : ℂ) = N j i := by rw [← GaussianInt.toComplex_star, N.star_eq]

variable {δ}

theorem IsQuadratic.eq (h : IsQuadratic δ) (N) : (δ N : ℂ) = (∑ j, ∑ l, ∑ p, ∑ q, (N j l : ℂ) * (N p q : ℂ) * coef δ j l p q) / 2 := by
  have a := h.det.quadratic h.degree N; have b := h.det.quadratic h.degree (-N)
  simp only [h.even, h.zero, Herm.neg_apply, map_neg, neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib, ofReal_zero] at a b
  unfold coef; linear_combination (a + b) / 2

theorem IsQuadratic.nsmul (h : IsQuadratic δ) (n : ℕ) (N) : δ (n • N) = n ^ 2 * δ N := by
  refine ofReal_injective ?_
  push_cast; rw [h.eq, h.eq, ← mul_div_assoc]; simp only [Finset.mul_sum, Herm.nsmul_apply, map_mul, map_natCast]; congr! 5; ring

theorem IsQuadratic.block_eq (h : IsQuadratic δ) (N : Herm (Fin 2)) {N' : Herm (Fin 2)} (z : N'.det = 0) :
    δ (block N N') = N.det * (coef δ (0, 0) (0, 0) (1, 0) (1, 0)).re + pairing (cross δ N') N := by
  have swap j l p q : coef δ j l p q = -coef δ j q p l := congrFun (h.det.ofReal.deriv_swap j l p q) 0
  have comm j l p q : coef δ j l p q = coef δ p q j l := congrFun (deriv_comm ..) 0
  have real (N : Herm (Fin 2)) i : ((N i i : ℂ).re : ℂ) = N i i := conj_eq_iff_re.1 (conj_entry N i i)
  let b (c c' : Fin 2) (N N' : Herm (Fin 2)) := ∑ i, ∑ j, ∑ p, ∑ q, (N i j : ℂ) * N' p q * coef δ (i, c) (j, c) (p, c') (q, c')
  have pure c N : b c c N N = 2 * N.det * coef δ (0, c) (0, c) (1, c) (1, c) := by
    have x j l p : coef δ j l p l = 0 := by linear_combination swap j l p l / 2
    have y j l q : coef δ j l j q = 0 := by linear_combination (swap j l j q + comm j l j q) / 2
    simp only [b, Herm.det, Fin.sum_univ_two, x, y, ofReal_sub, ofReal_mul, real, ← mul_conj, conj_entry]
    rw [swap (0, c) (1, c), swap (1, c) (0, c), comm (1, c)]; ring
  have : (δ (block N N') : ℂ) = (b 0 0 N N + b 1 1 N' N') / 2 + ∑ i, ∑ j, mixedCoef δ N' i j * N i j := by
    simp only [h.eq, Fintype.sum_prod_type, block_apply, apply_ite GaussianInt.toComplex, map_zero, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp [b, mixedCoef, comm (_, 1) (_, 1) (_, 0) (_, 0)]; ring
  have c : mixedCoef δ N' 1 0 * N 1 0 = conj (mixedCoef δ N' 0 1 * N 0 1) := by simp only [mixedCoef, Fin.sum_univ_two, map_add, map_mul, conj_coef, conj_entry]; ring
  rw [pure, pure, z] at this; simp only [Fin.sum_univ_two, c] at this; rw [← real N 0, ← real N 1] at this
  refine (congrArg re this).trans ?_
  simp only [add_re, conj_re, pairing, cross]; simp; ring

theorem coef_axes {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {g : Ω → Gram} (herm : ∀ᵐ ω ∂μ, (g ω).IsHermitian)
    (i : ∀ f : Gram → ℂ, Continuous f → MeasureTheory.Integrable (fun ω => f (g ω)) μ)
    (h : ∀ a b, δ (square (onAxis 0 a) + square (onAxis 1 b)) = ∫ ω, rowHeight a (g ω) * rowHeight b (g ω) ∂μ) (j l p q) :
    coef δ (0, j) (0, l) (1, p) (1, q) = ∫ ω, g ω j l * g ω p q ∂μ := by
  have row (i j l : Fin 2) (c : GaussianInt) : Pi.single (i, j) 1 + Pi.single (i, l) c = onAxis i (Pi.single j 1 + Pi.single l c) := by
    ext1 ⟨a, _⟩; by_cases e : a = i <;> simp [onAxis, Pi.single_apply, e]
  let f j l (r : Fin 4) (m : Gram) := (-I) ^ (r : ℕ) / 4 * rowHeight (Pi.single j 1 + Pi.single l ((⟨0, 1⟩ : GaussianInt) ^ (r : ℕ))) m
  have polar {m : Gram} (h : m.IsHermitian) j l : m j l = ∑ r, f j l r m := by
    have e (a : Fin 2 → GaussianInt) : (rowHeight a m : ℂ) = ∑ j, ∑ l, conj (a j : ℂ) * (a l : ℂ) * m j l := conj_eq_iff_re.1 (by
      have (j l : Fin 2) : conj (m j l) = m l j := h.apply l j
      simp [this]; ring)
    simp only [f, e, Fin.sum_univ_four]
    fin_cases j <;> fin_cases l <;> simp [GaussianInt.toComplex_def'] <;> grind [I_sq]
  rw [MeasureTheory.integral_congr_ae (herm.mono fun ω h => by rw [polar h j l, polar h p q, Finset.sum_mul_sum, ← Finset.sum_product'] :
    _ =ᵐ[μ] fun ω => ∑ r ∈ .univ ×ˢ .univ, f j l r.1 (g ω) * f p q r.2 (g ω)),
    MeasureTheory.integral_finsetSum _ fun r _ => i (fun m => f j l r.1 m * f p q r.2 m) (by fun_prop), Finset.sum_product]
  simp only [coef, deriv_apply, row, zero_add, h, smul_eq_mul, Finset.mul_sum, ← integral_complex_ofReal, ← MeasureTheory.integral_const_mul, f]
  congr! 4; push_cast; ring

theorem IsQuadratic.polar (h : IsQuadratic δ) :
    ∑ r ∈ .range 4, I ^ r * (cross δ (-square ![1, ⟨0, 1⟩ ^ r])).2.2 = 8 * coef δ (0, 0) (0, 1) (1, 1) (1, 0) := by
  rw [show coef δ (0, 0) (0, 1) (1, 1) (1, 0) = -coef δ (0, 0) (1, 0) (1, 1) (0, 1) from congrFun (h.det.ofReal.deriv_swap ..) 0]
  simp [Finset.sum_range_succ, cross, mixedCoef, GaussianInt.toComplex_def']; grind [I_sq]

end GaussianFoundations.Points.Construction.Poincare
