import Gln.GaussianModel.RationalPoints.Construction.Peeling.OneFibreInequality
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.WeakRegularity
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.ChainRefinement

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Member
open MeasureTheory Lin.Sub SlopeInstability Finset
open GaussianFoundations.Flag (Between)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] (m : Member c U ι)

structure Order where
  subq (x) : m.vars.IsFiniteDegreeSubquotient (m.probe x) m.bot m.top
  chain : Chain (degreeData subq).Fin
  e : Fin chain.n ≃ m.T
  lo_eq (i) : m.lo (e i) = (chain i).1
  hi_eq (i) : m.hi (e i) = (chain (i + 1)).1

theorem exists_order (s : ∀ x, m.vars.IsFiniteDegreeSubquotient (m.probe x) m.bot m.top) : Nonempty m.Order := by
  obtain ⟨n, e, f, mono, bot, top, h⟩ := m.fills.exists_monotone fun t => (m.subq t 0).le
  refine ⟨s, ⟨n, fun i => ⟨f i, inf_le_of_left_le (bot ▸ mono i.zero_le), top _ (le_max_right i n) ▸ mono (le_max_left i n)⟩, mono,
    Between.ext (bot.trans (inf_eq_left.2 (s 0).le).symm), Between.ext (top n le_rfl), fun i x => ?_⟩, e, (h · |>.1), (h · |>.2)⟩
  change m.vars.Fin _ (f i)
  rcases lt_or_ge i n with l | l
  exacts [(h ⟨i, l⟩).1 ▸ (m.subq _ x).left, (top i l).symm ▸ (s x).right]

namespace Order
variable {m} (o : m.Order) (i : Fin o.chain.n)

abbrev data : DegreeData (Between m.bot m.top) (firstSideDirections U) := degreeData o.subq

theorem sum_eq {f : ℕ → ℝ} {g : m.T → ℝ} (h : ∀ i : Fin o.chain.n, f i = g (o.e i)) : ∑ j ∈ range o.chain.n, f j = ∑ t, g t := by
  rw [sum_range, ← o.e.sum_comp]; simp only [h]

theorem rank_eq : o.chain.rank i = m.size (o.e i) := by simp [Chain.rank, size, o.lo_eq, o.hi_eq, Between.rk_def]

theorem chern_eq (n : m.size (o.e i) ≠ 0) : o.data.chern o.chain i = m.chern (o.e i) := Form.ext fun x => mul_left_cancel₀ n <| by
  have := o.data.mul_chern o.chain ((firstSideDirections U).ev x) i
  rw [o.rank_eq, degreeData_along (o.chain.mem _), degreeData_along (o.chain.mem _), ← o.lo_eq, ← o.hi_eq, sub_sub_sub_cancel_right, m.deg_eq] at this
  exact this

theorem mean_eq (f : Form U → ℝ) : o.data.mean o.chain f = ∑ t, m.size t * f (m.chern t) :=
  o.sum_eq fun i => by by_cases n : m.size (o.e i) = 0 <;> simp [o.rank_eq, o.chern_eq, n]

theorem disc_eq (x v) : o.data.disc o.chain m.χ x v = m.disc x v := by simp [DegreeData.disc, o.mean_eq, disc]

theorem centred_le (x) : o.data.centred o.chain ((firstSideDirections U).ev x) (o.data.chern o.chain) ≤ .ofReal (∑ t, m.var x t) := by
  rw [ENNReal.ofReal_sum_of_nonneg (f := m.var x) fun _ _ => integral_nonneg fun _ => sq_nonneg _, DegreeData.centred, sum_range, ← o.e.sum_comp]
  refine sum_le_sum fun i _ => ?_
  by_cases n : m.size (o.e i) = 0
  · rw [← o.rank_eq] at n
    simp [eq_of_le_of_rk_le (o.chain.le_succ i) (sub_eq_zero.1 n).le]
  have := m.memLp (o.e i) x
  simp only [o.chern_eq i n, var, o.lo_eq, o.hi_eq] at this ⊢
  exact pieceMeanSquareSlope_le_integral (o.chain.mem _) (o.chain.mem _) (o.chain.le_succ i) this _

theorem finiteHeat : o.data.FiniteMeanSquareSlope o.chain := fun x => by
  rw [← DegreeData.centred_zero, DegreeData.centred_eq_add]
  exact ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (by simp) (o.centred_le x), by simp⟩

theorem instability_le (x) : o.data.instability o.chain ((firstSideDirections U).ev x) ≤ ∑ t, m.var x t := (DegreeData.instability_eq (o.finiteHeat x)).2.trans_le
  (ENNReal.toReal_le_of_le_ofReal (sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (o.centred_le x))

theorem instability_mix_le (P : Mixture U) : o.data.instability o.chain ((firstSideDirections U).mix P) ≤ P.eval (fun _ => 1) * P.eval fun x => ∑ t, m.var x t :=
  (Flat.instability_mix_le o.finiteHeat P).trans (mul_le_mul_of_nonneg_left (P.eval_mono o.instability_le) (P.eval_nonneg (by simp)))

end Order

theorem slopes_pow {V : Vars c} {x} {Y Y' : L.Sub Unit} (s : V.IsFiniteDegreeSubquotient x Y Y') : V.slopes x (Y.pow ι) (Y'.pow ι) = ENNReal.ofReal (Nat.card ι) • V.slopes x Y Y' ∧
    V.deg x (Y'.pow ι) - V.deg x (Y.pow ι) = Nat.card ι * (V.deg x Y' - V.deg x Y) := by
  have a := alike_pow ι ((V.lifts x).isFiniteDegreeSubquotient_eval s)
  simp only [Vars.slopes, Vars.deg, PHom.map_pow _ s.left.2.1, PHom.map_pow _ s.right.2.1, a.slopes_eq, rk_pow]
  exact ⟨by rw [Measure.map_smul]; all_goals fun_prop, by linarith [a.ht_eq]⟩

theorem isSubbundlePair_pow {V : Vars c} {x} {Y Y' : L.Sub Unit} (s : V.IsFiniteDegreeSubquotient x Y Y') : V.IsFiniteDegreeSubquotient x (Y.pow ι) (Y'.pow ι) :=
  ⟨Class.pow _ s.1, Class.pow _ s.2, fun _ h => mem_pow.2 fun i => s.3 (mem_pow.1 h i), fun _ h => mem_pow.2 fun i => mem_pow.1 (s.4 (mem_pow.1 h i)) ()⟩

variable (m : Member c U Unit) (ι)

abbrev pow : Member c U ι where
  vars := m.vars
  probe := m.probe
  bot := m.bot.pow ι
  top := m.top.pow ι
  T := m.T
  lo t := (m.lo t).pow ι
  hi t := (m.hi t).pow ι
  chern := m.chern
  χ x v := Nat.card ι * m.χ x v
  fills := m.fills.map _
  subq t x := isSubbundlePair_pow (m.subq t x)
  deg_eq t x := by rw [(slopes_pow (m.subq t x)).2, m.deg_eq, rk_pow, rk_pow]; ring
  memLp t x := (slopes_pow (ι := ι) (m.subq t x)).1 ▸ (m.memLp t x).smul_measure ENNReal.ofReal_ne_top

theorem size_pow (t) : (m.pow ι).size t = Nat.card ι * m.size t := by simp [size, mul_sub]
theorem var_pow (x t) : (m.pow ι).var x t = Nat.card ι * m.var x t := by simp [var, (slopes_pow (m.subq t x)).1]
theorem disc_pow (x v) : (m.pow ι).disc x v = Nat.card ι * m.disc x v := by simp [disc, size_pow, mul_sub, mul_sum, mul_assoc]

variable {m} in
theorem IsWeaklyRegularMember.exists_order (h : m.IsWeaklyRegularMember) (_ : c.C.HasSwaps) : ∃ o : (m.pow ι).Order, o.data.Cools (m.pow ι).χ := by
  obtain ⟨χ, r, e⟩ := h ι
  obtain ⟨o⟩ := (m.pow ι).exists_order fun x => let ⟨_, a⟩ := r.left (m.probe x); let ⟨_, b⟩ := r.right (m.probe x); ⟨a.mem.1, b.mem.1, r.le, b.mem.2⟩
  exact ⟨o, by simpa only [e] using r.cools o.subq⟩

end GaussianFoundations.Points.Construction.Flat.Member
