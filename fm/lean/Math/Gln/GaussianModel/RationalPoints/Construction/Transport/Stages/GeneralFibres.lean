import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.EnsembleMembers
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.ChainInFibre

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter Lin.Sub SlopeInstability Plane MeasureTheory
open scoped NNReal
variable {k : Type} [Field k] [Ground k] [Uncountable k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N}
  {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U]

variable (c) in
def VarianceBoundsInstability (R P : Mixture U) : Prop := ∀ {V : Vars c} {p : ShiftEquivariantMap U _} {Y Y' : L.Sub Unit}, (∀ x, V.IsFiniteDegreeSubquotient (p x) Y Y') →
  (∀ x ∈ R.support, MemLp (fun σ => σ) 2 (V.slopes (p x) Y Y')) → ∀ g : U → ℝ,
    Flat.shiftedSlopeSecondMoment V p P Y Y' (P.eval g) ≤ .ofReal (R.eval fun x => ∫ σ, (σ - g x) ^ 2 ∂V.slopes (p x) Y Y')

open Flat in
variable (c) in
theorem exists_varianceBoundsInstability (P : Mixture U) : ∃ R, VarianceBoundsInstability c R P := by
  induction P using Mixture.induction with
  | zero => exact ⟨0, by unfold VarianceBoundsInstability Flat.shiftedSlopeSecondMoment tilt; simp⟩
  | add P Q h k =>
    obtain ⟨R, h⟩ := h; obtain ⟨S, k⟩ := k
    refine ⟨(2 : ℝ≥0) • R + (2 : ℝ≥0) • S, fun {V p Y Y'} s m g => ?_⟩
    have a : shiftedSlopeSecondMoment V p (P + Q) Y Y' ((P + Q).eval g) ≤ .ofReal 2⁻¹⁻¹ * shiftedSlopeSecondMoment V p P Y Y' (P.eval g) + .ofReal 2⁻¹⁻¹ * shiftedSlopeSecondMoment V p Q Y Y' (Q.eval g) :=
      le_of_eq_of_le (by unfold Flat.shiftedSlopeSecondMoment tilt; simp only [Mixture.eval_add]; congr! 2; ring) (pieceMeanSquareSlope_add_le (by simp) (by simp) (by norm_num))
    have n (R : Mixture U) : 0 ≤ 2 * R.eval fun x => ∫ σ, (σ - g x) ^ 2 ∂V.slopes (p x) Y Y' :=
      mul_nonneg zero_le_two (R.eval_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
    grw [a, h s fun x z => m x (by simp [Finsupp.mem_support_iff.1 z]), k s fun x z => m x (by simp [Finsupp.mem_support_iff.1 z])]
    simp [ENNReal.ofReal_add (n R) (n S)]
  | single x t =>
    rcases eq_or_ne t 0 with rfl | z
    · exact ⟨0, by unfold VarianceBoundsInstability Flat.shiftedSlopeSecondMoment tilt; simp⟩
    refine ⟨t ^ 2 • .dirac x, fun {V p Y Y'} s m g => ?_⟩
    have l := ((degreeData s).isDegree x).isLat
    have b : (⊥ : Flag.Between Y Y').1 = Y := inf_eq_left.2 (s 0).le
    have h := pieceMeanSquareSlope_le_integral l.bot l.top bot_le (x := x) (by rw [b]; exact m x (by simpa [Mixture.dirac])) (g x)
    have e : shiftedSlopeSecondMoment V p (t • .dirac x) Y Y' (t * g x) = .ofReal (t ^ 2) * shiftedSlopeSecondMoment V p (.dirac x) Y Y' (g x) :=
      Eq.trans (by unfold Flat.shiftedSlopeSecondMoment tilt; simp only [Mixture.eval_smul]; congr! 2; ring) (pieceMeanSquareSlope_mul t.coe_nonneg)
    rw [show (firstSideDirections U).ev x = (firstSideDirections U).mix (.dirac x) by simp, ← shiftedSlopeSecondMoment_eq l.bot l.top, b] at h
    simp only [Mixture.eval_smul, Mixture.eval_dirac, e]
    rw [ENNReal.ofReal_mul (by positivity)]; exact mul_le_mul' le_rfl h

variable (e) in
theorem exists_gauge : ∃ R P : Mixture (Fin 2 → e.ideal), P.Positive (Construction.forms _) ∧ VarianceBoundsInstability c R P :=
  let ⟨P, h⟩ := Mixture.exists_positive (Fin 2 → e.ideal); (exists_varianceBoundsInstability c P).imp fun _ w => ⟨P, h, w⟩

variable (e) in
def gauge : Mixture (Fin 2 → e.ideal) := (exists_gauge e).choose

variable (k e) in
abbrev View := Plane.View (GaussianMixingBounds.Chained.member (k := k) (e := e))

structure IsGeneralFibreChain (S : GaussianMixingBounds.Sheaf k e) (chain : Chain S.V.Fin) (sites : Set Site) (q : S.I → M k) : Prop where
  mono : Monotone fun j => (chain j).1.fibre q
  le (j) : (chain j).1.fibre q ≤ S.vars.amb.pow _
  fin (j x) : S.vars.Fin (S.probe x) ((chain j).1.fibre q)
  on (j) : On sites ((chain j).1.fibre q)
  rk_eq (j) : rk ((chain j).1.fibre q) = rk (chain j).1
  deg_eq (j x) : S.vars.deg (S.probe x) ((chain j).1.fibre q) = S.vars.famDeg (S.probe x) (chain j).1
  regular : S.vars.Regular (S.lo.fibre q) (S.hi.fibre q)
  euler (x v) : S.vars.euler (S.hi.fibre q) (S.probe x) (S.probe v) - S.vars.euler (S.lo.fibre q) (S.probe x) (S.probe v) = S.chi (.inl x) (.inl v)

def Typical (v : View k e) (q : v.ω.I → M k) : Prop := ∀ j, ∀ x ∈ (gauge e).support,
  v.ω.vars.slopes (v.ω.probe (ShiftEquivariantMap.ofMatrix e.ideal v.L x)) ((v.chain j).1.fibre q) ((v.chain (j + 1)).1.fibre q) =
    v.ω.vars.famSlopes (v.ω.probe (ShiftEquivariantMap.ofMatrix e.ideal v.L x)) (v.chain j).1 (v.chain (j + 1)).1

theorem general_deg {J ι : Type} [Finite J] [Finite ι] {V : Vars c} {p : ShiftEquivariantMap U _} {Y : (Fam (J → M k) L).Sub ι} (h : V.AllFin p Y) :
    ∀ᶠ q in general _, Y.fibre q ≤ V.amb.pow ι ∧ ∀ x, V.Fin (p x) (Y.fibre q) ∧ V.deg (p x) (Y.fibre q) = V.famDeg (p x) Y := by
  obtain ⟨s, span⟩ := Module.Finite.fg_top (R := ℝ) (M := U)
  obtain ⟨t, ker⟩ := Finset.exists_inf_eq_iInf fun x : U => LinearMap.ker (Form.eval x)
  filter_upwards [h.probe 0, s.eventually_all.2 fun x _ => (h.probe x).fin, t.eventually_all.2 fun x _ => Vars.deg_general (h.probe x).fin] with q z fin deg
  have all := Vars.quadratic p z.1.1 z.2 (top_unique (span.ge.trans (Submodule.span_le.2 Probe.subset_span))) fin
  have : V.form p (Y.fibre q) - (V.bothForms p Y).1 ∈ ⨅ x : U, LinearMap.ker (Form.eval x) :=
    ker ▸ Submodule.mem_finsetInf.2 fun x m => sub_eq_zero.2 (((all x).2.symm.trans (deg x m)).trans (h.ev (.inl x)).symm)
  exact ⟨z.2, fun x => ⟨(all x).1, ((all x).2.trans (sub_eq_zero.1 ((Submodule.mem_iInf _).1 this x))).trans (h.ev (.inl x))⟩⟩

theorem allFin {S : GaussianMixingBounds.Sheaf k e} (chain : Chain S.V.Fin) (j) : S.vars.AllFin S.probe (chain j).1 := chain.isChain.mem j

theorem eventually_generalFibre_condition {S : GaussianMixingBounds.Sheaf k e} {chain : Chain S.V.Fin} {sites} (o : ∀ j, (On sites : Class L).fam _ (chain j).1) :
    ∀ᶠ q in general _, IsGeneralFibreChain S chain sites q := by
  filter_upwards [eventually_countable_forall.2 fun j => Fam.le_iff.1 (chain.isChain.mono (Nat.le_succ j)), eventually_countable_forall.2 o,
    eventually_countable_forall.2 fun j => general_deg (allFin chain j), eventually_countable_forall.2 fun j => Fam.fibre_rk (chain j).1, S.regular, S.euler]
    with q mono o deg rk regular euler
  exact ⟨monotone_nat_of_le_succ mono, fun j => (deg j).1, fun j x => ((deg j).2 x).1, o, rk, fun j x => ((deg j).2 x).2, regular, euler⟩

theorem general_typical (v : View k e) : ∀ᶠ q in general _, Typical v q := eventually_countable_forall.2 fun j => (Finset.eventually_all _).2 fun _ _ =>
  Vars.slopes_general ((allFin (S := v.ω.toSheaf) v.chain j).probe _).fin ((allFin (S := v.ω.toSheaf) v.chain _).probe _).fin (v.chain.isChain.mono j.le_succ)

end GaussianFoundations.Points.Construction.Transport
