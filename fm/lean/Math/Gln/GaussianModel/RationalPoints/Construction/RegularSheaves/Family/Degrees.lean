import Gln.GaussianModel.RationalPoints.Construction.Family.Degree
import Gln.GaussianModel.RationalPoints.Construction.Family.Probe.Forms
import Gln.GaussianModel.RationalPoints.Construction.Instability.SideDirections

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Lin.Sub SlopeInstability GaussianFoundations.Flag
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι J : Type} [Finite ι] [Finite J] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U]
  {Y Y' : (Fam (J → M k) L).Sub ι}

namespace Vars
variable (V : Vars c) (p : ShiftEquivariantMap U (Axis c → c.spectrum.N))

def dirDeg : U ⊕ (J → ℤ) → (Fam (J → M k) L).Sub ι → ℝ := Sum.elim (fun x => V.famDeg (p x)) fun t => Fam.deg t

structure AllFin (Y : (Fam (J → M k) L).Sub ι) : Prop where
  probe (x) : V.FamFin (p x) Y
  vector (t) : Fam.Fin t Y

open Classical in
def bothForms (Y : (Fam (J → M k) L).Sub ι) : Form U × intForms (J → ℤ) :=
  if h : (fun x => V.famDeg (p x) Y) ∈ forms U ∧ (Fam.deg · Y) ∈ intForms _ then (⟨_, h.1⟩, ⟨_, h.2⟩) else 0

variable {V p}

theorem AllFin.le_ambient_pow (h : V.AllFin p Y) : Y ≤ Fam.const _ (V.amb.pow ι) :=
  Fam.le_iff.2 (by filter_upwards [h.probe 0, Fam.fibre_const (J → M k) (V.amb.pow ι)] with _ a e using a.2.trans e.ge)

theorem AllFin.sh (h : V.AllFin p Y) : V.SubsheafClass.fam _ Y := (h.probe 0).mono fun _ a => a.1.1

theorem AllFin.sup (h : V.AllFin p Y) (h' : V.AllFin p Y') : V.AllFin p (Y ⊔ Y') :=
  ⟨fun x => by filter_upwards [h.1 x, h'.1 x, Fam.fibre_sup Y Y'] with _ a b e using e ▸ ⟨Class.sup _ a.1 b.1, sup_le a.2 b.2⟩,
    fun t => Class.sup _ (h.2 t) (h'.2 t)⟩

theorem AllFin.inf (h : V.AllFin p Y) (h' : V.AllFin p Y') : V.AllFin p (Y ⊓ Y') :=
  ⟨fun x => by filter_upwards [h.1 x, h'.1 x, Fam.fibre_inf Y Y'] with _ a b e using e ▸ ⟨Class.inf _ a.1 b.1, inf_le_of_left_le a.2⟩,
    fun t => Class.inf _ (h.2 t) (h'.2 t)⟩

theorem AllFin.bot : V.AllFin p (⊥ : (Fam (J → M k) L).Sub ι) :=
  ⟨fun _ => (Fam.fibre_bot _ ι L).mono fun _ e => e ▸ ⟨Class.bot _, bot_le⟩, fun _ => Class.bot _⟩

variable [c.C.toClass.HasScalars k] [c.spectrum.Growth] [FiniteDimensional ℝ U]

theorem AllFin.ev (h : V.AllFin p Y) (x) : (sides U (J → ℤ)).ev x (V.bothForms p Y) = V.dirDeg p x Y := by
  have : (fun x => V.famDeg (p x) Y) ∈ forms U := by apply famDeg_mem_forms; exact h.1
  simp only [bothForms, this, Fam.deg_mem_intForms h.2, and_self, ↓reduceDIte]
  cases x <;> rfl

end Vars

variable (k c U J ι) in
structure FamSheaf where
  vars : Vars c
  probe : ShiftEquivariantMap U (Axis c → c.spectrum.N)
  (lo hi : (Fam (J → M k) L).Sub ι)
  le : lo ≤ hi
  fin_lo : vars.AllFin probe lo
  fin_hi : vars.AllFin probe hi

namespace FamSheaf
variable (S : FamSheaf k ι J c U)

theorem lo_le (X : Between S.lo S.hi) : S.lo ≤ X.1 := (le_inf le_rfl S.le).trans X.ge
theorem val_bot : (⊥ : Between S.lo S.hi).1 = S.lo := inf_eq_left.2 S.le
theorem rk_eq (X : Between S.lo S.hi) : rk X = rk X.1 - rk S.lo := by rw [Between.rk_def, inf_eq_left.2 S.le]

variable [c.C.toClass.HasScalars k] [c.spectrum.Growth] [FiniteDimensional ℝ U]

def data : DegreeData (Between S.lo S.hi) (sides U (J → ℤ)) where
  Fin X := S.vars.AllFin S.probe X.1
  deg X := S.vars.bothForms S.probe X.1 - S.vars.bothForms S.probe S.lo
  isDegree x :=
    { isLat := ⟨by rw [val_bot]; exact S.fin_lo, S.fin_hi, .inf, .sup⟩
      bot := by rw [val_bot]; simp
      super a b := by
        simp only [map_sub, Between.val_inf, Between.val_sup, a.ev, b.ev, (a.sup b).ev, (a.inf b).ev]
        rcases x with x | t <;> simp only [Vars.dirDeg, Sum.elim_inl, Sum.elim_inr]
        · linarith [Vars.famDeg_super (a.1 x).fin (b.1 x).fin]
        · linarith [Fam.deg_super (a.2 t) (b.2 t)]
      bdd := ⟨0 - _, fun _ a => by
        rw [map_sub, a.ev]; refine sub_le_sub_right ?_ _
        rcases x with x | t; exacts [Vars.famDeg_nonpos (a.1 x), Fam.deg_nonpos]⟩ }
  closed f := by
    let g x := f x + S.vars.dirDeg S.probe x S.lo
    convert ((isClosed_iInter fun x => (S.vars.degreeAlongProbe (J → M k) ι (S.probe x)).closed (g (.inl x))).inter
      (isClosed_iInter fun t => Fam.isClosed_deg t (g (.inr t)))).preimage (Between.isometry (A := S.lo) (B := S.hi)).continuous
    ext X
    have e (a : S.vars.AllFin S.probe X.1) x : f x ≤ (sides U _).ev x (S.vars.bothForms S.probe X.1 - S.vars.bothForms S.probe S.lo) ↔
      g x ≤ S.vars.dirDeg S.probe x X.1 := by rw [map_sub, a.ev, S.fin_lo.ev, le_sub_iff_add_le]
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun ⟨a, h⟩ => ⟨fun x => ⟨a.1 x, (e a _).1 (h (.inl x))⟩, fun t => ⟨a.2 t, (e a _).1 (h (.inr t))⟩⟩, fun ⟨h, k⟩ =>
      have a : S.vars.AllFin S.probe X.1 := ⟨fun x => (h x).1, fun t => (k t).1⟩
      ⟨a, fun x => (e a x).2 (x.rec (fun x => (h x).2) fun t => (k t).2)⟩⟩

variable {S} {X : Between S.lo S.hi}

theorem data_fin : S.data.Fin X ↔ S.vars.AllFin S.probe X.1 := .rfl

theorem ev_deg (h : S.data.Fin X) (x) : (sides U (J → ℤ)).ev x (S.data.deg X) = S.vars.dirDeg S.probe x X.1 - S.vars.dirDeg S.probe x S.lo := by
  rw [← Vars.AllFin.ev h, ← S.fin_lo.ev, ← map_sub]; rfl

theorem deg_fst_eq_famDeg_probe_sub (h : S.data.Fin X) (x) : (S.data.deg X).1 x = S.vars.famDeg (S.probe x) X.1 - S.vars.famDeg (S.probe x) S.lo := ev_deg h (.inl x)
theorem deg_vector (h : S.data.Fin X) (t) : (S.data.deg X).2.1 t = Fam.deg t X.1 - Fam.deg t S.lo := ev_deg h (.inr t)

end FamSheaf
end GaussianFoundations.Points.Construction
