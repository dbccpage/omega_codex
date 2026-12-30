import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Heights
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Ensemble

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology MeasureTheory Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι] {V : Vars c} {v : Axis c → c.spectrum.N} {X Y Y' : L.Sub ι} {g μ : ℝ}

def tail (V : Vars c) (v : Axis c → c.spectrum.N) (Y Y' : L.Sub ι) (g s : ℝ) : ℝ := V.h0 v Y Y' (-s - g) + V.h1 v Y Y' (s - g)

structure Square (V : Vars c) (v : Axis c → c.spectrum.N) (Y Y' : L.Sub ι) : Prop where
  subq : V.IsFiniteDegreeSubquotient v Y Y'
  sum : Summable fun i : ℕ => tail V v Y Y' 0 i

theorem evaluated (h : V.IsFiniteDegreeSubquotient v Y Y') : IsSubbundlePair (V.ev (V.lift v) Y) (V.ev (V.lift v) Y') :=
  ⟨h.left.2.2, h.right.2.2, PHom.mono _ h.left.2.1 h.right.2.1 h.le⟩

theorem tail_nonneg (h : V.IsFiniteDegreeSubquotient v Y Y') (g s) : 0 ≤ tail V v Y Y' g s := add_nonneg (h0_nonneg (evaluated h) _) (h1_nonneg (evaluated h) _)

theorem sum_tail_le (h : V.IsFiniteDegreeSubquotient v Y Y') (m : MemLp (fun σ => σ) 2 (V.slopes v Y Y')) (p : 0 ≤ μ) (g N) :
    ∑ i ∈ range N, μ * tail V v Y Y' g ((i + 1) * μ) ≤ ∫ σ, (σ - g) ^ 2 ∂V.slopes v Y Y' := by
  have q := evaluated h
  have : IsFiniteMeasure (V.slopes v Y Y') := by unfold Vars.slopes; infer_instance
  have i := m.integrable one_le_two
  have i₀ (s : ℝ) : Integrable (fun σ => max (σ + s) 0) (V.slopes v Y Y') := (i.add (integrable_const s)).pos_part
  have i₁ (s : ℝ) : Integrable (fun σ => max (-σ - s) 0) (V.slopes v Y Y') := (i.neg.sub (integrable_const s)).pos_part
  have e (s) : μ * tail V v Y Y' g s = ∫ σ, μ * (max (σ + (-s - g)) 0 + max (-σ - (s - g)) 0) ∂V.slopes v Y Y' := by
    rw [integral_const_mul, integral_add (i₀ _) (i₁ _), tail, Vars.h0, Vars.h1, h0_eq_integral q, h1_eq_integral q, Vars.slopes,
      integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    congr 3 <;> ext <;> congr 1 <;> ring
  have j (s) : Integrable (fun σ => μ * (max (σ + (-s - g)) 0 + max (-σ - (s - g)) 0)) (V.slopes v Y Y') := ((i₀ _).add (i₁ _)).const_mul _
  simp only [e]
  rw [← integral_finsetSum _ fun _ _ => j _]
  refine integral_mono (integrable_finsetSum _ fun _ _ => j _) (m.sub (memLp_const g)).integrable_sq fun σ => ?_
  refine le_trans (le_add_of_nonneg_right (sq_nonneg (max (|σ - g| - N * μ) 0))) ?_
  induction N with
  | zero => simp
  | succ N k =>
    have n : 0 ≤ N * μ := by positivity
    have e : max (σ + (-((N + 1) * μ) - g)) 0 + max (-σ - ((N + 1) * μ - g)) 0 = max (|σ - g| - (N + 1) * μ) 0 := by grind
    refine le_trans ?_ k
    simp only [sum_range_succ, e, Nat.cast_succ, add_assoc, add_le_add_iff_left]
    rcases le_total (|σ - g| - (N + 1) * μ) 0 with l | l
    · simp [max_eq_right l, sq_nonneg]
    · rw [max_eq_left l, max_eq_left (by linarith)]; nlinarith

namespace Square

theorem of_memLp (h : V.IsFiniteDegreeSubquotient v Y Y') (m : MemLp (fun σ => σ) 2 (V.slopes v Y Y')) : Square V v Y Y' :=
  ⟨h, (summable_nat_add_iff 1).1 (summable_of_sum_range_le (fun _ => tail_nonneg h ..) fun N => by simpa using sum_tail_le h m zero_le_one 0 N)⟩

theorem of_bounded (h : V.IsFiniteDegreeSubquotient v Y Y') (b : ∀ᶠ K in atTop, V.h0 v Y Y' (-K) ≤ 0 ∧ V.h1 v Y Y' K ≤ 0) : Square V v Y Y' :=
  ⟨h, .of_norm_bounded_eventually_nat summable_zero <| (tendsto_natCast_atTop_atTop.eventually b).mono fun i k => by
    rw [Real.norm_of_nonneg (tail_nonneg h ..)]; simpa [tail] using add_nonpos k.1 k.2⟩

theorem trans (h : Square V v X Y) (k : Square V v Y Y') : Square V v X Y' :=
  have q : V.IsFiniteDegreeSubquotient v X Y' := ⟨h.subq.left, k.subq.right, h.subq.le.trans k.subq.le, k.subq.le_ambient_pow⟩
  ⟨q, (h.sum.add k.sum).of_nonneg_of_le (fun _ => tail_nonneg q ..) fun _ =>
    (add_le_add (h0_subadd (evaluated h.subq) (evaluated k.subq) _) (h1_subadd (evaluated h.subq) (evaluated k.subq) _)).trans_eq (add_add_add_comm ..)⟩

theorem summable_h0 (h : Square V v Y Y') : Summable fun i : ℕ => V.h0 v Y Y' (-i) :=
  h.sum.of_nonneg_of_le (fun _ => h0_nonneg (evaluated h.subq) _) fun _ => by simp only [tail, sub_zero, le_add_iff_nonneg_right]; exact h1_nonneg (evaluated h.subq) _

theorem summable_h1 (h : Square V v Y Y') : Summable fun i : ℕ => V.h1 v Y Y' i :=
  h.sum.of_nonneg_of_le (fun _ => h1_nonneg (evaluated h.subq) _) fun _ => by simp only [tail, sub_zero, le_add_iff_nonneg_left]; exact h0_nonneg (evaluated h.subq) _

end Square

namespace Piece
variable (P : Piece c U) (x : U)

def square : ℝ := ∫ σ, (σ - P.form x) ^ 2 ∂P.vars.slopes (P.probe x) P.lo P.hi

structure Moderate : Prop where
  below (u) : Square P.vars (P.probe u) ⊥ P.lo
  memLp (u) : MemLp (fun σ => σ) 2 (P.vars.slopes (P.probe u) P.lo P.hi)
  above (u) : Square P.vars (P.probe u) P.hi P.vars.amb

theorem square_nonneg : 0 ≤ P.square x := integral_nonneg fun _ => sq_nonneg _

variable {P}

theorem Moderate.square (h : P.Moderate) (u) : Square P.vars (P.probe u) P.lo P.hi := .of_memLp (P.subq u) (h.memLp u)

theorem Moderate.sum_le (h : P.Moderate) (p : 0 ≤ μ) (N) :
    ∑ i ∈ range N, μ * (P.h0 x P.lo P.hi (-((i + 1) * μ)) + P.h1 x P.lo P.hi ((i + 1) * μ)) ≤ P.square x := sum_tail_le (P.subq x) (h.memLp x) p _ N

theorem Moderate.defect_le [c.spectrum.Growth] (h : P.Moderate) (p : 0 < μ) : P.defect x ≤ 2 * μ * P.size + P.square x / μ := by
  have k := h.sum_le x p.le 1
  have q := evaluated (P.subq x)
  have r : rk (P.ev x P.hi) - rk (P.ev x P.lo) = P.size := by rw [P.fin_hi.rk_ev, P.fin_lo.rk_ev]; rfl
  have a := h0_le_add q (by linarith : P.shift x + -μ ≤ P.shift x + 0)
  have b := h0_mono q (by linarith : P.shift x + 0 ≤ P.shift x + μ)
  have d := h0_sub_h1 (P.ev x P.lo) (P.ev x P.hi)
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_add, one_mul, ← le_div_iff₀' p, defect, h0_eq, h1_eq] at k ⊢
  simp only [r] at a d
  linarith [d (P.shift x + 0), d (P.shift x + μ)]

end Piece

theorem Member.moderate (m : Member c U Unit) (b : ∀ u, Square m.vars (m.probe u) ⊥ m.bot) (a : ∀ u, Square m.vars (m.probe u) m.top m.vars.amb) (t g) :
    (m.piece t g).Moderate := by
  obtain ⟨n, e, s, z, top, h⟩ := m.fills
  obtain ⟨i, rfl⟩ := e.surjective t
  have step (u) {j} (l : j < n) : Square m.vars (m.probe u) (s j) (s (j + 1)) := by
    simpa only [h] using Square.of_memLp (m.subq (e ⟨j, l⟩) u) (m.memLp _ u)
  have low (u j) (l : j ≤ n) : Square m.vars (m.probe u) ⊥ (s j) := by
    induction j with
    | zero => exact z ▸ b u
    | succ j k => exact (k (by omega)).trans (step u l)
  have high (u j) (l : j ≤ n) : Square m.vars (m.probe u) (s j) m.vars.amb := by
    induction l using Nat.decreasingInduction with
    | self => exact top ▸ a u
    | of_succ j l k => exact (step u l).trans k
  exact ⟨fun u => by simpa [h] using low u i i.2.le, m.memLp _, fun u => by simpa [h] using high u (i + 1) i.2⟩

end GaussianFoundations.Points.Construction.Flat
