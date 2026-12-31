import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.PackedChain
import Gln.GaussianModel.RationalPoints.Construction.Restriction.Families
import Gln.GaussianModel.RationalPoints.Construction.Restriction.BoundedApproximation
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.ChainRefinement

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport.PackedEnsembleMember
open Finset SlopeInstability Plane MeasureTheory
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N}
  {unit : ℕ+} {sites : Set Site} (s : PackedEnsembleMember k e unit sites)

def warmth (P : Mixture (Fin 2 → e.ideal)) : ℝ := s.ω.V.instability s.chain ((dirs e _).mix (.map s.dir P))

omit [World L] [Sheaves L] [Places L] in
theorem controls_untwist {α D E U : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {S : Zeros.Spectrum Z} [S.Growth] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] [FiniteDimensional ℝ U] {X : Directions D E} {V : DegreeData α X} {χ}
    (B : Cut.Probed U V χ) (cools : V.Cools χ) (γ : E) (y : Chain V.Fin) (finite : (V.untwist γ).FiniteMeanSquareSlope y) {dir} (d : B.dir = dir)
    {law : ℕ → U → Measure ℝ} (l : ∀ j x, B.law (y j) (y (j + 1)) x = law j x) {q : Form U} (low : ∀ x v, -(q x * q v) ≤ χ (dir x) (dir v)) :
    (∀ x, ∀ j < y.n, MemLp (fun σ => σ) 2 (law j x)) ∧ Cut.Controls (fun x => ∑ j ∈ range y.n, ∫ σ, (σ - X.ev (dir x) ((V.untwist γ).chern y j + γ)) ^ 2 ∂law j x)
      (fun P => (V.untwist γ).instability y (X.mix (.map dir P))) fun x v => (V.untwist γ).disc y (V.untwistChi γ χ) (dir x) (dir v) := by
  subst d
  have f : V.FiniteMeanSquareSlope y := (DegreeData.untwist_finiteHeat γ).1 finite
  refine ⟨fun x j h => l j x ▸ B.memLp cools f low x h, ?_⟩
  convert B.controls cools f low using 1
  · refine funext fun x => sum_congr rfl fun j _ => ?_
    obtain ⟨_, mass, -⟩ := B.isLaw (y.mem j) (y.mem (j + 1)) (y.monotone j.le_succ) x
    rw [← l]
    rcases eq_or_ne (y.rank j) 0 with z | z
    · simp only [Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 (mass.trans z)), integral_zero_measure]
    · rw [B.ev_eq, show V.chern y j = (V.untwist γ).chern y j + γ from ?_]
      change (y.rank j)⁻¹ • _ = (y.rank j)⁻¹ • (_ - _ • γ - (_ - _ • γ)) + γ
      rw [sub_sub_sub_comm, ← sub_smul, ← Chain.rank, smul_sub _ _ (_ • γ), inv_smul_smul₀ z, sub_add_cancel]
  · exact funext fun P => DegreeData.untwist_instability _ (f.mix _)
  · exact funext₂ fun x v => DegreeData.untwist_disc ..

theorem family_controls : (∀ x, ∀ j < s.chain.n, MemLp (fun σ => σ) 2 (s.law j x)) ∧ Cut.Controls s.variance s.warmth s.discr := by
  obtain ⟨A, dir, law⟩ := s.ω.exists_probed s.ω.roch
  obtain ⟨q, low⟩ := (s.fair 0).regular.exists_low s.probe
  have := controls_untwist (A.comap (.ofMatrix e.ideal s.L)) s.ω.data_cools s.ω.centre s.chain s.finite (dir := s.dir) (funext fun _ => congrFun dir _)
    (law := s.law) (fun _ _ => law ..) (q := q) fun x v => (low x v).trans_eq ((s.fair 0).euler ..)
  exact this

theorem fibre_controls : (∀ (t : Fin s.chain.n) x, MemLp (fun σ => σ) 2 (s.ω.vars.slopes (s.probe x) (s.step t) (s.step (t + 1)))) ∧
    ∃ I : Mixture (Fin 2 → e.ideal) → ℝ, I (exists_gauge e).choose_spec.choose ≤ (Nat.card s.ω.ι : ℝ)⁻¹ * (gauge e).eval s.variance ∧
      Cut.Controls (fun x => ∑ t : Fin s.chain.n, ∫ σ, (σ - (s.chern t + s.centre).1 x) ^ 2 ∂s.ω.vars.slopes (s.probe x) (s.step t) (s.step (t + 1))) I
        fun x v => (Nat.card s.ω.ι : ℝ)⁻¹ * s.discr x v := by
  obtain ⟨pos, warms⟩ := (exists_gauge e).choose_spec.choose_spec
  obtain ⟨q, low⟩ := s.regular.1.exists_low s.probe
  obtain ⟨m, I, le, h⟩ := Flat.controls (g := fun t : Fin s.chain.n => (s.chern t + s.centre).1) (s.isSubbundlePair_step (Nat.zero_le s.chain.n)) (Curve.Equipped.swaps k)
    s.regular.1.roch low pos (.chain s.step _) (fun t => s.isSubbundlePair_step t.1.le_succ) (fun t => s.deg_sub t)
    (fun t => (gauge e).eval_nonneg fun x => integral_nonneg fun σ => sq_nonneg (σ - (s.chern t + s.centre).1 x))
    fun t => warms (s.isSubbundlePair_step t.1.le_succ) (fun x m => s.slopes_step t m ▸ (s.family_controls.1 x t t.2).smul_measure ENNReal.ofReal_ne_top) _
  refine ⟨m, I, le.trans_eq ?_, ?_⟩
  · simp only [Mixture.eval_eq, variance, sum_range, mul_sum]
    refine sum_comm.trans (sum_congr rfl fun x m => sum_congr rfl fun t _ => ?_)
    rw [s.slopes_step t m, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_left_comm]
  · simpa only [s.regular.2, size_step, discr_eq, sum_range, mul_sub (Nat.card s.ω.ι : ℝ)⁻¹, mul_sum, mul_assoc] using h

abbrev member : Flat.Member c (Fin 2 → e.ideal) Unit where
  vars := s.ω.vars
  probe := s.probe
  bot := s.step 0
  top := s.step s.chain.n
  T := Fin s.chain.n
  lo t := s.step t
  hi t := s.step (t + 1)
  chern t := (s.chern t + s.centre).1
  χ x v := (Nat.card s.ω.ι : ℝ)⁻¹ * s.ω.chi (s.dir x) (s.dir v)
  fills := .chain s.step _
  subq t := s.isSubbundlePair_step t.1.le_succ
  deg_eq t := s.deg_sub t
  memLp := s.fibre_controls.1

theorem disc_member (x v) : s.member.disc x v = (Nat.card s.ω.ι : ℝ)⁻¹ * s.discr x v := by
  simp only [Flat.Member.disc, Flat.Member.size, size_step, discr_eq, sum_range, mul_sub (Nat.card s.ω.ι : ℝ)⁻¹, mul_sum, mul_assoc]

end GaussianFoundations.Points.Construction.Transport.PackedEnsembleMember
