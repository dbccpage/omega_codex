import Gln.GaussianModel.RationalPoints.Construction.Transport.FlatSheafStages
import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.PackedChain
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.ChainRefinement
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Finset Lin.Sub
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N}

namespace PackedEnsembleMember
variable {unit : ℕ+} {sites : Set Site} (s : PackedEnsembleMember k e unit sites)

@[simps] def whole : Flat.Piece c (Fin 2 → e.ideal) := ⟨s.ω.vars, s.probe, s.step 0, s.step s.chain.n, s.centre.1, s.isSubbundlePair_step (Nat.zero_le _)⟩

theorem step_mono : Monotone s.step := fun _ _ l => (s.isSubbundlePair_step l 0).le

namespace Splits
variable {s} (h : s.Splits) (j : Fin s.ω.split.n)

theorem step_zero : h.seat.step 0 = s.step 0 := h.seat.step_zero.trans s.step_zero.symm
theorem step_last : h.seat.step s.ω.split.n = s.step s.chain.n := h.seat.step_last.trans s.step_last.symm

variable (s) in
def _root_.GaussianFoundations.Points.Construction.Transport.PackedEnsembleMember.part : L.Sub Unit :=
  pack s.Φ (.pi fun w : offsets k (unit * unit) => (summand s.ω.toSheaf j).1.fibre (place s.A s.point w))

theorem part_inf : s.part j ⊓ h.seat.step j = s.step 0 := by
  rw [s.step_zero]
  refine (s.packing.packs.pack_inf ..).symm.trans (congrArg _ (Lin.Sub.ext fun x => ?_))
  simp only [← (h.parted j _).inf, Lin.Sub.mem_inf, Lin.Sub.mem_pi, forall_and]

theorem part_sup : s.part j ⊔ h.seat.step j = h.seat.step (j + 1) := by
  refine (s.packing.packs.pack_sup (On.indep_compl (Class.pi _ fun w => (h.parted j w).on) s.apart.off_base)
    (On.indep_compl (h.seat.on_sum j) s.apart.off_base)).symm.trans (congrArg _ ?_)
  exact (pi_sup ..).symm.trans (congrArg _ (funext fun w => (h.parted j w).sup))

include h in
theorem fin_part : s.whole.Fin (s.part j) := by
  have f x : s.ω.vars.Fin (s.probe x) (s.part j) := Class.pack _ (Vars.fin_of_coef s.coef) (Class.pi _ fun w => (h.parted j w).fin _)
  refine ⟨⟨(f 0).1, ?_, ?_⟩, f⟩
  · simpa using (h.part_inf j).ge.trans inf_le_left
  · simpa using le_sup_left.trans ((h.part_sup j).trans_le ((h.seat.step_mono j.2).trans h.step_last.le))

theorem part_deg (x) : s.ω.vars.deg (s.probe x) (h.seat.step (j + 1)) - s.ω.vars.deg (s.probe x) (h.seat.step j) =
    s.ω.vars.deg (s.probe x) (s.part j) - s.ω.vars.deg (s.probe x) (s.step 0) := by
  let _ := Fintype.ofFinite (offsets k (unit * unit))
  have f w : s.ω.vars.Fin (s.probe x) _ := (h.parted j w).fin (ShiftEquivariantMap.ofMatrix e.ideal s.L x)
  have d w : s.ω.vars.deg (s.probe x) _ = s.ω.vars.famDeg (s.probe x) _ - s.ω.vars.famDeg (s.probe x) _ + s.ω.vars.famDeg (s.probe x) _ :=
    (h.parted j w).deg (ShiftEquivariantMap.ofMatrix e.ideal s.L x)
  have t j : s.ω.vars.deg (s.probe x) (h.seat.step j) = (Nat.card s.ω.ι : ℝ)⁻¹ * s.ω.vars.famDeg (s.probe x) (s.ω.split j).1 := h.seat.deg_step j x
  rw [PackedEnsembleMember.part, s.apart.deg (Class.pi _ f) (Class.pi _ fun w => (h.parted j w).on), Vars.deg_pi f, s.rk_base, sum_eq_card_nsmul fun w _ => d w, nsmul_eq_mul,
    ← mul_assoc, card_univ, s.inv_bulk, t, t, s.deg_step, show (s.chain 0).1 = s.ω.lo from (congrArg (·.1) s.chain.isChain.bot).trans s.ω.sheaf.val_bot]
  ring

end Splits
end PackedEnsembleMember

namespace Scene
variable {D : ℝ} (S : Scene k e D)

theorem fills (n m) {top : S.M n → L.Sub Unit} (t : (S.seat n m).step (S.seat n m).chain.n = top m) :
    Flat.Fills (fun j : {j : S.J n // j.1 = m} => (S.stages n j.1).lo ⊓ top m) (fun j => (S.stages n j.1).hi ⊓ top m) ((S.seat n m).step 0) (top m) :=
  t ▸ (Flat.Fills.chain (S.seat n m).step _).congr (Equiv.sigmaSubtype (β := fun m => Fin (S.seat n m).chain.n) m).symm
    (fun j => inf_eq_left.2 ((S.seat n m).step_mono j.2.le)) fun j => inf_eq_left.2 ((S.seat n m).step_mono j.2)

variable {S}

namespace Splits
variable (h : S.Splits) (n : ℕ) (j : h.scene.J n)

theorem part_inf : (S.seat n j.1).part j.2 ⊓ (h.scene.stages n j).lo = (S.seat n j.1).whole.lo := (h.seat n j.1).part_inf j.2
theorem part_sup : (S.seat n j.1).part j.2 ⊔ (h.scene.stages n j).lo = (h.scene.stages n j).hi := (h.seat n j.1).part_sup j.2

theorem part_deg (x) : let d : L.Sub Unit → ℝ := (h.scene.stages n j).vars.deg ((h.scene.stages n j).probe x)
    d (h.scene.stages n j).hi - d (h.scene.stages n j).lo ≤ d ((S.seat n j.1).part j.2) - d (S.seat n j.1).whole.lo := ((h.seat n j.1).part_deg j.2 x).le

theorem fin_part : (S.seat n j.1).whole.Fin ((S.seat n j.1).part j.2) := (h.seat n j.1).fin_part j.2

theorem vars_eq : (h.scene.stages n j).vars = (S.seat n j.1).whole.vars := rfl
theorem stages_testMap_eq_whole : (h.scene.stages n j).probe = (S.seat n j.1).whole.probe := rfl
theorem weight_eq : (h.scene.stages n).weight j = S.weight n j.1 * Nat.card (S.seat n j.1).ω.ι := rfl
theorem sites_eq : h.scene.stages.sites = S.stages.sites := rfl
theorem vars_eq' (j : S.J n) : (S.stages n j).vars = (S.seat n j.1).whole.vars := rfl
theorem stages_probe_eq_whole_probe (j : S.J n) : (S.stages n j).probe = (S.seat n j.1).whole.probe := rfl
theorem hi_le' (j : S.J n) : (S.stages n j).hi ≤ (S.seat n j.1).whole.hi := (S.seat n j.1).step_mono j.2.2

theorem on_part : On S.sites ((S.seat n j.1).part j.2) := Class.pack _ (S.on n j.1) (Class.pi _ fun w => On.mono ((h.seat n j.1).parted j.2 w).on S.subset)

theorem fills (m) : Flat.Fills (fun j : {j : h.scene.J n // j.1 = m} => (h.scene.stages n j.1).lo ⊓ (S.seat n m).whole.hi)
    (fun j => (h.scene.stages n j.1).hi ⊓ (S.seat n m).whole.hi) (S.seat n m).whole.lo (S.seat n m).whole.hi := by
  have := h.scene.fills n m (top := fun m => (S.seat n m).whole.hi) (h.seat n m).step_last
  rwa [(h.seat n m).step_zero] at this

end Splits

abbrev Splits.degeneration (h : S.Splits) : h.scene.stages.Degeneration S.stages where
  M := S.M
  V n m := (S.seat n m).whole
  weight n m := S.weight n m * Nat.card (S.seat n m).ω.ι
  over₀ _ j := j.1
  over₁ _ j := j.1
  part n j := (S.seat n j.1).part j.2
  sites := h.sites_eq
  on_lo n m := Class.pack _ (S.on n m) (On.mono ((S.seat n m).on_sum 0) S.subset)
  on_hi n m := Class.pack _ (S.on n m) (On.mono ((S.seat n m).on_sum _) S.subset)
  subset n m := (S.seat n m).subset.trans S.subset
  on_part := h.on_part
  vars₀ := h.vars_eq
  vars := Splits.vars_eq'
  probe_over_base := h.stages_testMap_eq_whole
  probe := Splits.stages_probe_eq_whole_probe
  weight₀ := h.weight_eq
  weight_eq _ _ := rfl
  fin_part := h.fin_part
  part_inf := h.part_inf
  part_sup := h.part_sup
  part_deg := h.part_deg
  fills₀ := h.fills
  fills n m := S.fills n m (top := fun m => (S.seat n m).whole.hi) rfl
  hi_le n j := ((S.seat n j.1).step_mono j.2.2)

end Scene
end GaussianFoundations.Points.Construction.Transport
