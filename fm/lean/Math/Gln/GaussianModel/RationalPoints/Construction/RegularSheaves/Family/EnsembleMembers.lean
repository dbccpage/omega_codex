import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.LineBundleEulerCharacteristic
import Gln.GaussianModel.RationalPoints.Construction.Peeling.TwoSidedInequality
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.InstabilityBound
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.Centring
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.DirectSummands
import Gln.GaussianModel.RationalPoints.Construction.Plane.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds
open Finset Filter Lin.Sub SlopeInstability Plane
open GaussianFoundations.Flag hiding Chain
variable {k : Type} [Field k] [Ground k] [Uncountable k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {e : c.spectrum.N}

variable (k e) in
structure Sheaf where
  (I ι σ : Type)
  [fintype_I : Fintype I]
  [decEq_I : DecidableEq I]
  [finite_ι : Finite ι]
  [nonempty_ι : Nonempty ι]
  [fintype_σ : Fintype σ]
  vars : Vars c
  R : RegularFamily k ι I σ vars
  (lo hi : (Fam (I → M k) L).Sub ι)
  lo_eq : R.lo = lo
  hi_eq : R.hi = hi
  probe : ShiftEquivariantMap (I → e.ideal) (Axis c → c.spectrum.N)
  probeMemIdeal (x F) : probe x F ∈ e.ideal
  centre : Forms e I
  real (a) : IsReal ((Form.comap probe (R.chern a), R.form a) - centre)
  [charZero : CharZero k]

attribute [instance] Sheaf.fintype_I Sheaf.decEq_I Sheaf.finite_ι Sheaf.nonempty_ι Sheaf.fintype_σ

variable [c.Equipped k] [c.spectrum.Growth]

namespace Sheaf
variable (S : Sheaf k e) (a : S.σ)

abbrev Sub := Between S.lo S.hi

theorem step_empty : S.R.step ∅ = S.lo := S.R.step_empty.trans S.lo_eq
theorem step_univ : S.R.step univ = S.hi := S.R.step_univ.trans S.hi_eq
theorem fin_step (s) : S.vars.AllFin S.probe (S.R.step s) := ⟨fun _ => S.R.famFin_step s _, S.R.fin_step s⟩
theorem le : S.lo ≤ S.hi := S.step_empty.ge.trans ((S.R.step_mono (subset_univ _)).trans S.step_univ.le)
theorem fin_lo : S.vars.AllFin S.probe S.lo := S.step_empty ▸ S.fin_step _
theorem fin_hi : S.vars.AllFin S.probe S.hi := S.step_univ ▸ S.fin_step _

abbrev sheaf : FamSheaf k S.ι S.I c (S.I → e.ideal) := ⟨S.vars, S.probe, S.lo, S.hi, S.le, S.fin_lo, S.fin_hi⟩

def V : DegreeData S.Sub (dirs e S.I) := S.sheaf.data.untwist S.centre

def form : Forms e S.I := (Form.comap S.probe (S.R.chern a), S.R.form a)

def γ : Forms e S.I := S.form a - S.centre

def error : Dir e S.I → Dir e S.I → ℝ
  | .inl x, .inl v => (S.R.gas a).error S.vars.axes (S.probe x) (S.probe v)
  | _, _ => 0

def chi (x v : Dir e S.I) : ℝ := ∑ a, S.R.weight a * ((dirs e S.I).ch x v (S.form a) + S.error a x v)

def χ : Dir e S.I → Dir e S.I → ℝ := S.sheaf.data.untwistChi S.centre S.chi

theorem regular : ∀ᶠ p in general _, S.vars.Regular (S.lo.fibre p) (S.hi.fibre p) := S.lo_eq ▸ S.hi_eq ▸ S.R.regular.mono fun _ h => h.1

omit [c.Equipped k] [c.spectrum.Growth] in
theorem chi_inl_inl_eq_sum (x v) : S.chi (.inl x) (.inl v) = ∑ a, S.R.weight a * S.R.chi a (S.probe x) (S.probe v) := by
  simp [chi, error, form, WeightedConfiguration.error_eq, RegularFamily.chi, RegularFamily.chern]

theorem euler : ∀ᶠ p in general _, ∀ x v,
    S.vars.euler (S.hi.fibre p) (S.probe x) (S.probe v) - S.vars.euler (S.lo.fibre p) (S.probe x) (S.probe v) = S.chi (.inl x) (.inl v) :=
  S.R.regular.mono fun _ h x v => by rw [← S.lo_eq, ← S.hi_eq, h.2, chi_inl_inl_eq_sum]

theorem roch : S.sheaf.Roch S.chi := by
  have := S.charZero
  refine ⟨fun x => ?_, fun t => ?_, fun {x _} d v _ p => ?_, fun {x _} t d => ?_, fun t v δ p => ?_⟩
  · simpa only [S.step_empty, S.step_univ] using And.intro (S.R.bounded_degreeAlongProbe_step ∅ (S.probe x)) (S.R.bounded_degreeAlongProbe_step univ (S.probe x))
  · simpa only [S.step_empty, S.step_univ] using And.intro (S.R.bounded_step ∅ t) (S.R.bounded_step univ t)
  · filter_upwards [S.regular, S.euler] with _ r e
    simpa only [Pi.sub_apply, e] using r.roch.out d (S.probe v) p
  · refine (S.R.deg_sections t d).imp fun _ => .imp_right fun h => h.mono fun w h F a l => ?_
    obtain ⟨A, B, a, b, -, -, h⟩ := h F a l
    rw [S.lo_eq] at a h; rw [S.hi_eq] at b h
    exact ⟨A, B, a, b, by simp [h, chi, error, form]⟩
  rcases v with x | v
  · filter_upwards [S.R.famDeg_sec (S.probe x) t] with a h
    rw [S.lo_eq, S.hi_eq] at h
    simp [Vars.dirDeg, h, chi, error, form, p.le]
  · have e : S.chi (.inr t) (.inr v) = ∑ i, S.R.weight i * IntForm.ch (S.R.form i).1 t v := by
      simp [chi, error, form, IntForm.ch, Directions.ch, polar_apply, sq]
    filter_upwards [(S.R.tendsto_sec t v).eventually_const_le (sub_lt_self _ p)] with a h
    rw [S.lo_eq, S.hi_eq, ← e] at h
    simp only [Vars.dirDeg, Sum.elim_inr]; linarith

theorem data_cools : S.sheaf.data.Cools S.chi := have := S.charZero; S.roch.cools
theorem cools : S.V.Cools S.χ := S.data_cools.untwist _

theorem val_sup (s : Finset S.σ) : (s.sup fun a => induce S.lo S.hi (S.R.part a)).1 = S.R.step s := by
  induction s using cons_induction with
  | empty => exact S.sheaf.val_bot.trans S.step_empty.symm
  | cons a s _ h =>
    rw [sup_cons, Between.val_sup, h, val_induce, inf_eq_left.2 S.le, inf_eq_left.2 ((le_sup (mem_univ a)).trans S.hi_eq.le), S.R.step_eq, S.R.step_eq, S.lo_eq,
      sup_cons, ← sup_sup_distrib_right]

theorem rk_sup (s : Finset S.σ) : rk (s.sup fun a => induce S.lo S.hi (S.R.part a)) = ∑ a ∈ s, S.R.weight a := by
  rw [S.sheaf.rk_eq, val_sup, ← S.R.rk_step, S.lo_eq]

def H : Recording.Summands S.Sub S.σ :=
  have h : (univ.sup fun a => induce S.lo S.hi (S.R.part a)) = ⊤ := Between.ext ((S.val_sup _).trans S.step_univ)
  ⟨fun a => induce _ _ (S.R.part a), h, by rw [← h, rk_sup]; exact sum_congr rfl fun a _ => by simpa using S.rk_sup {a}⟩

theorem val_H : (S.H a).1 = S.R.part a ⊔ S.lo := by simpa only [H, sup_singleton, S.R.step_eq, S.lo_eq] using S.val_sup {a}
@[simp] theorem rk_H : rk (S.H a) = S.R.weight a := by simpa [H] using S.rk_sup {a}
theorem fin_sup (s : Finset S.σ) : S.V.Fin (s.sup S.H) := by have := S.fin_step s; rwa [← val_sup] at this
theorem fin_H : S.V.Fin (S.H a) := by simpa using S.fin_sup {a}

theorem deg_sup (s : Finset S.σ) : S.sheaf.data.deg (s.sup S.H) = ∑ a ∈ s, S.R.weight a • S.form a := sub_eq_zero.1 <| (dirs e S.I).ext fun x => by
  rw [map_sub, FamSheaf.ev_deg (S.fin_sup s), sub_eq_zero, show (s.sup S.H).1 = _ from S.val_sup s, map_sum]
  rcases x with x | t
  · have := S.R.famDeg_step s (S.probe x); rwa [S.lo_eq] at this
  · have := S.R.deg_step s t; rwa [S.lo_eq] at this

theorem data_deg_H : S.sheaf.data.deg (S.H a) = S.R.weight a • S.form a := by simpa using S.deg_sup {a}
theorem deg_H : S.V.deg (S.H a) = rk (S.H a) • S.γ a := by simp [V, data_deg_H, γ, smul_sub]

def split : Chain S.V.Fin := ⟨Fintype.card S.σ, fun j => Finset.sup {a | (Fintype.equivFin _ a).1 < j} S.H,
  fun _ _ l => sup_mono (by gcongr), by simp, by simpa using S.H.sup_eq, fun _ => S.fin_sup _⟩

theorem val_split (j) : (S.split j).1 = S.R.step {a | (Fintype.equivFin _ a).1 < j} := S.val_sup _

theorem sum_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∑ j ∈ range S.split.n, f j = ∑ a, f (Fintype.equivFin S.σ a) := by
  rw [sum_range]; exact ((Fintype.equivFin S.σ).sum_comp _).symm

theorem exists_cons : ∃ (s : _) (m : a ∉ s), S.split (Fintype.equivFin _ a) = s.sup S.H ∧ S.split (Fintype.equivFin _ a + 1) = (cons a s m).sup S.H :=
  ⟨_, by simp, rfl, congrArg (Finset.sup · _) (by ext; simp [-Fin.val_fin_lt, -Order.lt_add_one_iff, Nat.lt_succ_iff_lt_or_eq, Fin.val_inj, or_comm])⟩

theorem data_mean_split (f) : S.sheaf.data.mean S.split f = ∑ a, S.R.weight a * f (S.form a) := (S.sum_split _).trans <| sum_congr rfl fun a _ => by
  obtain ⟨s, m, p, q⟩ := S.exists_cons a
  simp only [DegreeData.chern, Chain.rank, p, q, S.H.rk_sup, sum_cons, add_sub_cancel_right, rk_H]
  rw [S.deg_sup, S.deg_sup, sum_cons]
  by_cases z : S.R.weight a = 0 <;> simp [z]

theorem mean_split (f) : S.V.mean S.split f = ∑ a, rk (S.H a) * f (S.γ a) :=
  (S.sheaf.data.untwist_mean _ _ f).trans ((S.data_mean_split _).trans (by simp [γ]))

def variance : Dir e S.I → ℝ := Sum.elim (fun x => 2 * WeightedConfiguration.spread e.ideal ^ 2 * ∑ F ∈ S.vars.axes, (S.R.matching a).size (S.probe x) F ^ 2) 0

theorem data_instability (x) : Chain.heat (C := S.sheaf.data.Fin) S.split (S.sheaf.data.along ((dirs e S.I).ev x)) ≠ ⊤ ∧
    S.sheaf.data.instability S.split ((dirs e S.I).ev x) ≤ ∑ a, S.R.weight a * S.variance a x := by
  have pos (a) (_ : a ∈ univ) : 0 ≤ S.R.weight a * S.variance a x := mul_nonneg (S.R.weight_nonneg a) (by cases x <;> dsimp [variance] <;> positivity)
  refine S.sheaf.data.instability_le_sum _ _ (sum_nonneg pos) ((S.sum_split _).trans_le ?_)
  rw [ENNReal.ofReal_sum_of_nonneg pos]; gcongr with a
  obtain ⟨s, m, p, q⟩ := S.exists_cons a
  rw [p, q]
  have l : s.sup S.H ≤ (cons a s m).sup S.H := sup_mono (subset_cons m)
  have r : rk ((cons a s m).sup S.H) - rk (s.sup S.H) = S.R.weight a := by simp only [S.H.rk_sup, sum_cons, add_sub_cancel_right, rk_H]
  have d : S.sheaf.data.along ((dirs e S.I).ev x) ((cons a s m).sup S.H) - S.sheaf.data.along ((dirs e S.I).ev x) (s.sup S.H) =
      S.R.weight a * (dirs e S.I).ev x (S.form a) := by unfold DegreeData.along; rw [S.deg_sup, S.deg_sup, sum_cons]; simp
  have t {T : S.Sub} (f : S.sheaf.data.Fin T) (l : s.sup S.H ≤ T) (u : T ≤ (cons a s m).sup S.H) : S.R.step s ≤ T.1 ∧ T.1 ≤ S.R.step (cons a s m) ∧
      rk T - rk (s.sup S.H) = rk T.1 - rk (S.R.step s) ∧ S.sheaf.data.along ((dirs e S.I).ev x) T - S.sheaf.data.along ((dirs e S.I).ev x) (s.sup S.H) =
        S.vars.dirDeg S.probe x T.1 - S.vars.dirDeg S.probe x (S.R.step s) := by
    simp only [← val_sup, DegreeData.along]
    exact ⟨l, u, sub_sub_sub_cancel_right .., by rw [FamSheaf.ev_deg f, FamSheaf.ev_deg (S.fin_sup s)]; exact sub_sub_sub_cancel_right ..⟩
  rcases x with x | v
  · obtain ⟨μ, _, sq, mass, mean, h0, var⟩ := S.R.exists_law a (S.probe x) (S.probeMemIdeal x)
    refine (pieceInstability_le_variance (S.fin_sup _) (S.fin_sup _) l (by rw [r, d]; rfl) sq (mass.trans r.symm) (mean.trans d.symm) fun T f l u w => ?_).trans
      (ENNReal.ofReal_le_ofReal var)
    obtain ⟨l, u, r, d⟩ := t f l u
    rw [r, d, h0]; exact S.R.famDeg_le _ m (f.1 x) l u w
  · refine (pieceInstability_eq_zero (S.fin_sup _) (S.fin_sup _) l (by rw [r, d]) fun T f l u => ?_).trans_le bot_le
    obtain ⟨l, u, r, d⟩ := t f l u
    rw [r, d]; exact S.R.deg_le v m (f.2 v) l u

theorem finite_split : S.V.FiniteMeanSquareSlope S.split := DegreeData.FiniteMeanSquareSlope.untwist (V := S.sheaf.data) _ fun x => (S.data_instability x).1

def bondSize (F : Axis c) : Form (S.I → e.ideal) := ((S.R.matching a).w F)⁻¹ • Form.comap S.probe
  (Form.comap (.proj (M := fun _ => c.spectrum.N) F) (.normSq _) + Form.comap (.proj (M := fun _ => c.spectrum.N) ((S.R.matching a).p F)) (.normSq _))

omit [c.Equipped k] [c.spectrum.Growth] in
@[simp] theorem bondSize_apply (F x) : S.bondSize a F x = (S.R.matching a).size (S.probe x) F := by
  simp [bondSize, WeightedConfiguration.Matching.size, -smul_add, inv_mul_eq_div]

def size (b : S.σ × S.vars.axes) : Forms e S.I := (√((20 + 2 * WeightedConfiguration.spread e.ideal ^ 2) * S.R.weight b.1) • S.bondSize b.1 b.2, 0)

omit [c.Equipped k] [c.spectrum.Growth] in
theorem bondSize_nonneg (F x) : 0 ≤ (S.R.matching a).size (S.probe x) F := div_nonneg (by positivity) ((S.R.matching a).pos F).le

omit [c.Equipped k] [c.spectrum.Growth] in
theorem size_nonneg (b x) : 0 ≤ (dirs e S.I).ev x (S.size b) := by
  rcases x with x | t
  · simpa [size] using mul_nonneg (Real.sqrt_nonneg _) (S.bondSize_nonneg b.1 b.2 x)
  · simp [size]

theorem sum_size (x v) : ∑ b, (dirs e S.I).ev (.inl x) (S.size b) * (dirs e S.I).ev (.inl v) (S.size b) = ∑ a, S.R.weight a *
    ((20 + 2 * WeightedConfiguration.spread e.ideal ^ 2) * ∑ F ∈ S.vars.axes, (S.R.matching a).size (S.probe x) F * (S.R.matching a).size (S.probe v) F) := by
  simp only [Fintype.sum_prod_type, ← sum_coe_sort S.vars.axes, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun F _ => ?_
  have := S.R.weight_nonneg a
  simp only [size, Directions.sum_ev_inl, probeDirections_eval, Form.smul_apply, bondSize_apply]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]; ring

theorem instability_split (x) : S.V.instability S.split ((dirs e S.I).ev x) ≤ ∑ b, (dirs e S.I).ev x (S.size b) ^ 2 := by
  refine (S.sheaf.data.untwist_instability _ (S.data_instability x).1).trans_le ((S.data_instability x).2.trans ?_)
  rcases x with x | t
  · have := S.sum_size x x
    simp only [← sq] at this; rw [this]; dsimp [variance]; gcongr with a
    exacts [S.R.weight_nonneg a, by simp]
  · simp [variance, size]

theorem disc_split (x v) : |S.V.disc S.split S.χ x v| ≤ ∑ b, (dirs e S.I).ev x (S.size b) * (dirs e S.I).ev v (S.size b) := by
  rw [show S.V.disc S.split S.χ x v = -∑ a, S.R.weight a * S.error a x v from (S.sheaf.data.untwist_disc ..).trans
    ((congrArg (· - _) (S.data_mean_split _)).trans (by simp [chi, mul_add, sum_add_distrib])), abs_neg]
  rcases x with x | t <;> rcases v with v | s <;> try (simp [error, size]; done)
  grw [sum_size, abs_sum_le_sum_abs]; gcongr with a
  rw [abs_mul, abs_of_nonneg (S.R.weight_nonneg a)]
  exact mul_le_mul_of_nonneg_left ((S.R.bond.abs_error_le (S.R.closed a) ..).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (sum_nonneg fun _ _ => mul_nonneg (S.bondSize_nonneg ..) (S.bondSize_nonneg ..)))) (S.R.weight_nonneg a)

@[simps] def member (chain : Chain S.V.Fin) (finite : S.V.FiniteMeanSquareSlope chain) (scale : ℝ) : Member e S.I S.Sub where
  V := S.V
  χ := S.χ
  cools := S.cools
  ι := S.σ
  H := S.H
  fin_H := S.fin_H
  rk_H := S.H.sum_rk
  γ := S.γ
  real := S.real
  deg_H := S.deg_H
  Φ := S.H.label
  Φ_apply := S.H.label_apply
  split := S.split
  mean_split := S.mean_split
  finite_split := S.finite_split
  B := S.σ × S.vars.axes
  size := S.size
  size_nonneg := S.size_nonneg
  instability_split := S.instability_split
  disc_split := S.disc_split
  chain := chain
  finite_chain := finite
  scale := scale

end Sheaf

variable (k e) in
structure Chained extends Sheaf k e where
  chain : Chain toSheaf.V.Fin
  finite : toSheaf.V.FiniteMeanSquareSlope chain
  scale : ℝ

abbrev Chained.member (S : Chained k e) : Member e S.I S.Sub := S.toSheaf.member S.chain S.finite S.scale

variable (k e) in
structure Flats where
  D : ℝ
  pos : 0 < D
  W : ℕ → Mixture (View (Chained.member (k := k) (e := e)))
  flat : IsFlat W D
  split : IsFlat (fun n => Mixture.map View.split (W n)) 0
  rational (n) : ∀ p ∈ (W n).support, ∀ i j, ∃ q : ℚ, p.L i j = q
  bounded (n) : ∀ p ∈ (W n).support, ∃ P : Mixture (Dir e p.ω.I), P.Positive (dirs e _).forms ∧
    ∀ j, Bounded p.ω.V.Fin (p.ω.V.along ((dirs e _).mix P)) (p.chain j)

end GaussianFoundations.Points.Construction.GaussianMixingBounds
