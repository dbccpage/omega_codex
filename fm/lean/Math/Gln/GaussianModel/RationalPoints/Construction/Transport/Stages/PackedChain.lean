import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.StageMember
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.EulerCharacteristic
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.FlatStages

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport.PackedEnsembleMember
open Filter Finset Lin.Sub SlopeInstability Plane MeasureTheory
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N}
  {unit : ℕ+} {sites : Set Site} (s : PackedEnsembleMember k e unit sites) (j : ℕ) (x v : Fin 2 → e.ideal)

local instance : Fintype (offsets k (unit * unit)) := .ofFinite _

abbrev dir : Dir e s.ω.I := .inl (ShiftEquivariantMap.ofMatrix e.ideal s.L x)

theorem inv_bulk : s.bulk⁻¹ * Fintype.card (offsets k (unit * unit)) = (Nat.card s.ω.ι : ℝ)⁻¹ := by simp [bulk]

theorem on_sum : On sites (.pi fun w : offsets k (unit * unit) => (s.chain j).1.fibre (place s.A s.point w)) := Class.pi _ fun w => (s.fair w).on j

theorem rk_step : rk (s.step j) = (Nat.card s.ω.ι : ℝ)⁻¹ * rk (s.chain j).1 := by
  rw [step, s.packing.packs.rk_pack (On.indep_compl (s.on_sum j) s.apart.off_base), rk_pi, rk_base, ← inv_bulk, sum_congr rfl fun w _ => (s.fair w).rk_eq j]
  simp only [sum_const, card_univ, nsmul_eq_mul]; exact (mul_rotate ..).symm

theorem deg_step : s.ω.vars.deg (s.probe x) (s.step j) = (Nat.card s.ω.ι : ℝ)⁻¹ * s.ω.vars.famDeg (s.probe x) (s.chain j).1 := by
  have f w := (s.subquotient_chain_fibre (le_refl j) x w).left
  rw [step, s.apart.deg (Class.pi _ f) (s.on_sum j), Vars.deg_pi f, rk_base, ← inv_bulk, mul_assoc, ← nsmul_eq_mul]
  exact congrArg _ (sum_eq_card_nsmul fun w _ => (s.fair w).deg_eq j _)

theorem size_step : rk (s.step (j + 1)) - rk (s.step j) = (Nat.card s.ω.ι : ℝ)⁻¹ * s.chain.rank j := by
  rw [rk_step, rk_step, ← mul_sub]
  exact congrArg _ ((sub_sub_sub_cancel_right ..).symm.trans (congrArg₂ (· - ·) (s.ω.sheaf.rk_eq _) (s.ω.sheaf.rk_eq _)).symm)

theorem famDeg_sub : s.ω.vars.famDeg (s.probe x) (s.chain (j + 1)).1 - s.ω.vars.famDeg (s.probe x) (s.chain j).1 = s.chain.rank j * (s.chern j + s.centre).1 x := by
  have d j : s.ω.V.along ((dirs e _).ev (s.dir x)) (s.chain j) =
      s.ω.vars.famDeg (s.probe x) (s.chain j).1 - s.ω.vars.famDeg (s.probe x) s.ω.lo - rk (s.chain j) * s.centre.1 x :=
    congrArg (· - _) (congrArg₂ (· - ·) ((allFin (S := s.ω.toSheaf) s.chain j).ev (s.dir x)) (s.ω.fin_lo.ev (s.dir x)))
  have : s.chain.rank j * (s.chern j).1 x = _ := (s.ω.V.mul_chern s.chain ((dirs e _).ev (s.dir x)) j).trans (congrArg₂ (· - ·) (d _) (d _))
  rw [show (s.chern j + s.centre).1 x = (s.chern j).1 x + s.centre.1 x from rfl, mul_add, this, Chain.rank]; ring

theorem deg_sub : s.ω.vars.deg (s.probe x) (s.step (j + 1)) - s.ω.vars.deg (s.probe x) (s.step j) =
    (rk (s.step (j + 1)) - rk (s.step j)) * (s.chern j + s.centre).1 x := by rw [deg_step, deg_step, ← mul_sub, famDeg_sub, size_step, mul_assoc]

def law : Measure ℝ := s.ω.vars.famSlopes (s.probe x) (s.chain j).1 (s.chain (j + 1)).1

variable {x} in
theorem slopes_step (m : x ∈ (gauge e).support) :
    s.ω.vars.slopes (s.probe x) (s.step j) (s.step (j + 1)) = ENNReal.ofReal (Nat.card s.ω.ι : ℝ)⁻¹ • s.law j x := by
  have f := s.subquotient_chain_fibre j.le_succ x
  rw [step, step, s.apart.slopes (Packing.subquotient_pi f) (s.on_sum _) (s.on_sum _), Packing.slopes_pi f, rk_base, ← inv_bulk,
    ENNReal.ofReal_mul (inv_pos.2 s.bulk_pos).le, mul_smul, ENNReal.ofReal_natCast, Nat.cast_smul_eq_nsmul]
  exact congrArg _ (sum_eq_card_nsmul fun w _ => s.typical w j x m)

theorem step_zero : s.step 0 = pack s.Φ (.pi fun w : offsets k (unit * unit) => s.ω.lo.fibre (place s.A s.point w)) := by
  rw [step, show (s.chain 0).1 = s.ω.lo from (congrArg (·.1) s.chain.isChain.bot).trans s.ω.sheaf.val_bot]

theorem step_last : s.step s.chain.n = pack s.Φ (.pi fun w : offsets k (unit * unit) => s.ω.hi.fibre (place s.A s.point w)) := by
  rw [step, show (s.chain s.chain.n).1 = s.ω.hi from congrArg (·.1) s.chain.isChain.top]

theorem regular : s.ω.vars.Regular (s.step 0) (s.step s.chain.n) ∧ ∀ x v,
    (s.ω.vars.euler (s.step s.chain.n) - s.ω.vars.euler (s.step 0)) (s.probe x) (s.probe v) = (Nat.card s.ω.ι : ℝ)⁻¹ * s.ω.chi (s.dir x) (s.dir v) := by
  have i := On.indep_compl (s.on_sum 0) s.off
  have i' := On.indep_compl (s.on_sum s.chain.n) s.off
  rw [show (s.chain 0).1 = s.ω.lo from (congrArg (·.1) s.chain.isChain.bot).trans s.ω.sheaf.val_bot] at i
  rw [show (s.chain s.chain.n).1 = s.ω.hi from congrArg (·.1) s.chain.isChain.top] at i'
  have r w := (s.fair w).regular
  rw [step_zero, step_last, ((Vars.Exact.pi fun w => (r w).left).pack s.packing s.coef i).euler_eq,
    ((Vars.Exact.pi fun w => (r w).right).pack s.packing s.coef i').euler_eq, ← s.packing.rk_base, rk_base, ← inv_bulk]
  refine ⟨(Vars.Regular.pi r).pack s.packing s.coef i i', fun x v => ?_⟩
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← mul_sub, ← sum_sub_distrib]
  rw [mul_assoc, ← nsmul_eq_mul]
  exact congrArg _ (sum_eq_card_nsmul fun w _ => (s.fair w).euler ..)

def discr : ℝ := s.ω.V.disc s.chain s.ω.χ (s.dir x) (s.dir v)

def variance : ℝ := ∑ j ∈ range s.chain.n, ∫ σ, (σ - (s.chern j + s.centre).1 x) ^ 2 ∂s.law j x

theorem discr_eq : s.discr x v = ∑ j ∈ range s.chain.n, s.chain.rank j * (s.chern j + s.centre).1.ch x v - s.ω.chi (s.dir x) (s.dir v) := by
  refine (s.ω.sheaf.data.untwist_disc s.ω.centre s.chain ..).trans (congrArg (· - _) ?_)
  have := s.ω.sheaf.data.untwist_mean s.ω.centre s.chain fun g => (dirs e _).ch (s.dir x) (s.dir v) (g + s.ω.centre)
  simp only [sub_add_cancel] at this
  refine this.symm.trans (sum_congr rfl fun j _ => congrArg _ ?_)
  rw [View.chern, centre, ← map_add]
  have (g : Forms e s.ω.I) : (Plane.pull s.L g).1 = Form.comap (.ofMatrix e.ideal s.L) g.1 := rfl
  simp only [this, Directions.sum_chernForm_inl, probeDirections_ch, Form.chernForm_apply, Form.comap_apply, Form.kappa_comap]; rfl

end GaussianFoundations.Points.Construction.Transport.PackedEnsembleMember
