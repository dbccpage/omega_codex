import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Grading.SubquotientVariance
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.ChainRefinement

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub MeasureTheory Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι]

structure Member.Refinement (m : Member c U Unit) (N : ℕ) where
  step : m.T → ℕ → L.Sub Unit
  fin (t l) : (m.piece t (m.chern t)).Fin (step t l)
  le (t l) : step t l ≤ step t (l + 1)
  zero (t) : step t 0 = m.lo t
  last (t) : step t N = m.hi t
  memLp (t l x) : MemLp (fun σ => σ) 2 (m.vars.slopes (m.probe x) (step t l) (step t (l + 1)))

namespace Member.Refinement
variable {m : Member c U Unit} {N : ℕ} (s : m.Refinement N) (x v : U) (p : m.T × Fin N)

def mean : Form U := (m.piece p.1 (m.chern p.1)).mean (s.step p.1 p.2) (s.step p.1 (p.2 + 1))
def sq : ℝ := (m.piece p.1 (m.chern p.1)).sq x (s.step p.1 p.2) (s.step p.1 (p.2 + 1)) (m.chern p.1 x)

@[reducible] def member : Member c U Unit where
  vars := m.vars
  probe := m.probe
  bot := m.bot
  top := m.top
  χ := m.χ
  T := m.T × Fin N
  lo p := s.step p.1 p.2
  hi p := s.step p.1 (p.2 + 1)
  chern p := m.chern p.1 + s.mean p
  fills := m.fills.prod (l := fun t (l : Fin N) => s.step t l) (u := fun t l => s.step t (l + 1)) fun t => s.zero t ▸ s.last t ▸ .chain (s.step t) N
  subq p := (s.fin p.1 _).isSubbundlePair_of_fin (s.fin p.1 _) (s.le ..)
  deg_eq p := (s.fin p.1 _).deg_mean (s.fin p.1 _) (s.le ..)
  memLp p := s.memLp p.1 p.2

theorem size_nonneg : 0 ≤ s.member.size p := sub_nonneg.2 (rk_mono (s.le ..))
theorem var_nonneg : 0 ≤ s.member.var x p := integral_nonneg fun _ => sq_nonneg _
theorem sq_eq : s.sq x p = s.member.var x p + s.member.size p * s.mean p x ^ 2 := (s.fin p.1 _).sq_mean (s.fin p.1 _) (s.le ..) (s.memLp ..)

theorem sum_sub (f : m.T → L.Sub Unit → ℝ) : ∑ p : m.T × Fin N, (f p.1 (s.step p.1 (p.2 + 1)) - f p.1 (s.step p.1 p.2)) = ∑ t, (f t (m.hi t) - f t (m.lo t)) := by
  rw [Fintype.sum_prod_type]; exact sum_congr rfl fun t _ => by rw [(Fills.chain (s.step t) N).sum_sub (f t), s.zero, s.last]

theorem sum_size : ∑ p, s.member.size p = ∑ t, m.size t := s.sum_sub fun _ => rk

theorem disc_le : s.member.disc x v ≤ m.disc x v + ∑ p, s.member.size p * (s.mean p x * s.mean p v) := by
  have h := sum_le_sum fun (p : m.T × Fin N) (_ : p ∈ univ) => (s.fin p.1 p.2).rk_sub_mul_ch_mean_le (s.fin p.1 _) (s.le ..) x v
  have e t : (m.piece t (m.chern t)).tangent x v (m.hi t) - (m.piece t (m.chern t)).tangent x v (m.lo t) = m.size t * (m.chern t).ch x v := by
    have : (m.piece t (m.chern t)).htForm (m.hi t) = (m.piece t (m.chern t)).htForm (m.lo t) := Form.ext fun y => by
      refine ((m.piece t _).fin_hi.htForm_apply y).trans (.trans ?_ ((m.piece t _).fin_lo.htForm_apply y).symm)
      simp only [Piece.ht, Piece.rk, piece]; linarith [m.deg_eq t y]
    simp only [Piece.tangent, this, size, piece_form]; ring
  rw [sum_add_distrib, s.sum_sub fun t => (m.piece t (m.chern t)).tangent x v] at h
  simp only [e] at h
  exact (sub_le_sub_right h _).trans_eq (add_sub_right_comm ..)

end Member.Refinement

namespace Ensemble
variable (E : Ensemble c U Unit) {N : ℕ} (s : ∀ m, (E m).Refinement N) (r : NNReal)

@[reducible] def refine : Ensemble c U Unit := ⟨E.M, fun m => (s m).member, fun m => r * E.weight m, fun m => mul_nonneg r.2 (E.nonneg m)⟩

theorem size_refine : (E.refine s r).size = r * E.size := by
  rw [size, size, mul_sum]; exact sum_congr rfl fun m _ => by rw [← (s m).sum_size, ← mul_assoc]

theorem refine_le {q : Form U} (d : q.PosDef) {ε : ℝ} (h : ∀ x, ∑ m, E.weight m * ∑ p, (s m).sq x p ≤ ε * q x ^ 2) (x v) :
    (E.refine s r).var x ≤ r * (ε * q x ^ 2) ∧ (E.refine s r).disc x v ≤ r * (E.disc x v + ε * (q x * q v)) ∧
      ∑ m, (E.refine s r).weight m * ∑ p, (s m).member.size p * (s m).mean p x ^ 2 ≤ r * (ε * q x ^ 2) := by
  have mono {f g : E.M → ℝ} (l : ∀ m, f m ≤ g m) : ∑ m, E.weight m * f m ≤ ∑ m, E.weight m * g m := sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (l m) (E.nonneg m)
  have scale {f : E.M → ℝ} {a} (l : ∑ m, E.weight m * f m ≤ a) : ∑ m, r * E.weight m * f m ≤ r * a := by simp only [mul_assoc, ← mul_sum]; gcongr
  have dev x : ∑ m, E.weight m * ∑ p, (s m).member.size p * (s m).mean p x ^ 2 ≤ ε * q x ^ 2 :=
    (mono fun m => sum_le_sum fun p _ => by linarith [(s m).sq_eq x p, (s m).var_nonneg x p]).trans (h x)
  refine ⟨scale ((mono fun m => sum_le_sum fun p _ => ?_).trans (h x)), scale ((mono fun m => (s m).disc_le x v).trans ?_), scale (dev x)⟩
  · exact (le_add_of_nonneg_right (mul_nonneg ((s m).size_nonneg p) (sq_nonneg _))).trans ((s m).sq_eq x p).ge
  simp only [mul_add, sum_add_distrib]; refine add_le_add le_rfl ?_
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne v 0 with rfl | hv; · simp
  have k := mono fun m => sum_le_sum fun p (_ : p ∈ univ) => mul_le_mul_of_nonneg_left
    (show 2 * (q x * q v) * ((s m).mean p x * (s m).mean p v) ≤ q v ^ 2 * (s m).mean p x ^ 2 + q x ^ 2 * (s m).mean p v ^ 2 by
      linarith [sq_nonneg (q v * (s m).mean p x - q x * (s m).mean p v)]) ((s m).size_nonneg p)
  have out (a : ℝ) (f : ∀ m, (E m).T × Fin N → ℝ) : ∑ m, E.weight m * ∑ p, (s m).member.size p * (a * f m p) = a * ∑ m, E.weight m * ∑ p, (s m).member.size p * f m p := by
    simp only [mul_sum]; congr! 2; ring
  simp only [mul_add, sum_add_distrib] at k
  rw [out, out, out] at k
  exact le_of_mul_le_mul_left (a := 2 * (q x * q v)) (by linear_combination k + q v ^ 2 * dev x + q x ^ 2 * dev v) (mul_pos two_pos (mul_pos (d x hx) (d v hv)))

end Ensemble
end GaussianFoundations.Points.Construction.Flat
