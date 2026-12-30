import Gln.GaussianModel.RationalPoints.Construction.Peeling.FamilyFibres
import Gln.GaussianModel.RationalPoints.Construction.Peeling.ProbeInequality
import Gln.GaussianModel.RationalPoints.Construction.Peeling.MixtureSpan
import Gln.GaussianModel.RationalPoints.Construction.Peeling.IntegerVector
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.Degrees

noncomputable section
namespace GaussianFoundations.Points.Construction.FamSheaf
open Lin.Sub Filter Topology
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L] [Sheaves L] [Places L] {Z : Flow} {ι J : Type} [Finite ι]
  [Finite J] {c : Curve L Z} [c.C.toClass.HasScalars k] [c.Spectral] [c.spectrum.Growth] {V : Vars c} {Y Y' : (Fam (J → M k) L).Sub ι} {t : J → ℤ}
  {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U]
open SlopeInstability GaussianFoundations.Flag
open Peel hiding Mixture

structure Roch (S : FamSheaf k ι J c U) (χ : U ⊕ (J → ℤ) → U ⊕ (J → ℤ) → ℝ) : Prop where
  probe (x) : (S.vars.degreeAlongProbe _ ι (S.probe x)).Bounded S.lo ∧ (S.vars.degreeAlongProbe _ ι (S.probe x)).Bounded S.hi
  vector (t : J → ℤ) : (Fam.toDeg k ι L t).Bounded S.lo ∧ (Fam.toDeg k ι L t).Bounded S.hi
  eventuallyProbeBound {x D} (d : S.vars.Lifts (S.probe x) D) (v) {δ : ℝ} : 0 < δ → ∀ᶠ p in general _, ∀ᶠ a in atTop,
    a * (S.vars.deg (S.probe v) (S.hi.fibre p) - S.vars.deg (S.probe v) (S.lo.fibre p)) + χ (.inl x) (.inl v) - δ ≤
      d.fits.q (S.hi.fibre p) a (S.probe v) 0 - d.fits.q (S.lo.fibre p) a (S.probe v) 0
  mixed {x D} (t : J → ℤ) : S.vars.Lifts (S.probe x) D → ∃ T : Set Site, T.Countable ∧ ∀ᶠ w in atTop, ∀ F : Axis c, Disjoint T F.sites → w ≤ F.width →
    ∃ A B : (Fam (J → M k) L).Sub ι, (∀ᶠ p in general _, A.fibre p = F.Γ (S.vars.ev D (S.lo.fibre p)) ⊓ (F.T w).pow ι) ∧
      (∀ᶠ p in general _, B.fibre p = F.Γ (S.vars.ev D (S.hi.fibre p)) ⊓ (F.T w).pow ι) ∧
        (w - S.vars.ν D) * (Fam.deg t S.hi - Fam.deg t S.lo) + χ (.inl x) (.inr t) ≤ F.width * (Fam.deg t B - Fam.deg t A)
  vectors (t : J → ℤ) (v) {δ : ℝ} : 0 < δ → ∀ᶠ a : ℕ in atTop, a * (S.vars.dirDeg S.probe v S.hi - S.vars.dirDeg S.probe v S.lo) + χ (.inr t) v - δ ≤
    S.vars.dirDeg S.probe v (Fam.sec t S.hi a) - S.vars.dirDeg S.probe v (Fam.sec t S.lo a)

variable (S : FamSheaf k ι J c U) {χ : U ⊕ (J → ℤ) → U ⊕ (J → ℤ) → ℝ} {P : Mixture (U ⊕ (J → ℤ))}

def dir : U ⊕ (J → ℤ) → c.spectrum.N → Direction (.family k ι J c) S.vars.axes
  | .inl u, φ => .probe _ _ (S.probe u) φ
  | .inr t, _ => .vector k ι c t _

theorem dir_inl (u φ) : (S.dir (.inl u) φ).D S.vars = S.vars.degreeAlongProbe _ ι (S.probe u) := (Direction.probe_D_eq_of_axes_subset le_rfl).trans (Fibres.family_probe_eq_degreeAlongProbe _)
theorem dir_d (v) : ((S.dir v 0).D S.vars).d = S.vars.dirDeg S.probe v := by cases v; exacts [by rw [dir_inl]; rfl, rfl]

variable {S}

theorem dir_mem (h : S.vars.AllFin S.probe Y) (v) : ((S.dir v 0).D S.vars).C Y := by
  cases v; exacts [by rw [dir_inl]; exact h.1 _, ⟨h.2 _, Fibres.sh_of_fin (h.1 0)⟩]

theorem allFin {κ : Type} [Finite κ] {Y : (Fam (J → M k) L).Sub κ} (pos : P.Positive (sides U (J → ℤ)).forms) (sh : (Fibres.family k κ J c).IsAmbientSubsheaf S.vars Y)
    (a : ∀ u, .inl u ∈ P.support → (S.vars.Fin (S.probe u)).fam _ Y) (b : ∀ t, .inr t ∈ P.support → Fam.Fin t Y) : S.vars.AllFin S.probe Y := by
  simp only [Directions.sum_forms, probeDirections_forms, vectors_forms] at pos
  refine ⟨fun x => ?_, fun t => (pos.span_inr t).elim fun _ h => Fam.fin_of_span (h := b) (z := h.1) (m := h.2)⟩
  filter_upwards [sh, (P.support.finite_toSet.preimage Sum.inl_injective.injOn).eventually_all.2 a] with _ h a
  exact ⟨(Vars.quadratic S.probe h.1 h.2 pos.span_inl a x).1, h.2⟩

theorem allFin_dir (pos : P.Positive (sides U (J → ℤ)).forms) (sh : (Fibres.family k ι J c).IsAmbientSubsheaf S.vars Y) (h : ∀ v ∈ P.support, ((S.dir v 0).D S.vars).C Y) :
    S.vars.AllFin S.probe Y := allFin pos sh (fun u m => Vars.FamFin.fin (by have := h _ m; rwa [dir_inl] at this)) fun _ m => (h _ m).1

namespace Roch
variable (R : S.Roch χ)
include R

theorem bounded (v) : ((S.dir v 0).D S.vars).Bounded S.lo ∧ ((S.dir v 0).D S.vars).Bounded S.hi := by
  obtain u | t := v
  · rw [dir_inl]; exact R.probe u
  · exact (R.vector t).imp (.imp fun _ p => ⟨dir_mem S.fin_lo _, p.2, (p.le ·.1)⟩) (.imp fun _ p => ⟨dir_mem S.fin_hi _, p.2, (p.le ·.1)⟩)

theorem directionDegree_sub_add_le {x D} (d : S.vars.Lifts (S.probe x) D) (v) {δ : ℝ} (z : 0 < δ) : ∀ᶠ a in atTop,
    a * (S.vars.dirDeg S.probe v S.hi - S.vars.dirDeg S.probe v S.lo) + χ (.inl x) v - δ ≤ (S.dir v 0).q d.fits S.hi a - (S.dir v 0).q d.fits S.lo a := by
  have f := Direction.finite_of_bounded le_rfl d (R.bounded v).1 (S.fin_lo.1 x)
  have f' := Direction.finite_of_bounded le_rfl d (R.bounded v).2 (S.fin_hi.1 x)
  have m := Fibres.moving_ev (𝔣 := .family k ι J c) d (S.fin_lo.1 x); have m' := Fibres.moving_ev (𝔣 := .family k ι J c) d (S.fin_hi.1 x)
  obtain u | t := v
  · filter_upwards [Cut.eventually_frequently (R.eventuallyProbeBound d u z), eventually_gt_atTop (-S.vars.ν D)] with a h l
    refine frequently_const.1 (h.mp ?_)
    filter_upwards [(f (a + S.vars.ν D)).general rfl m (by linarith), (f' (a + S.vars.ν D)).general rfl m' (by linarith), Vars.deg_general (S.fin_lo.1 u).fin,
      Vars.deg_general (S.fin_hi.1 u).fin, (Fibres.is_ev (Direction.sh _ (R.bounded (.inl u)).1.mem) D).1, (Fibres.is_ev (Direction.sh _ (R.bounded (.inl u)).2.mem) D).1]
      with p q q' g g' e e' h
    rw [e] at q; rw [e'] at q'; rw [g, g'] at h; exact h.trans_eq (congrArg₂ _ q'.2 q.2)
  obtain ⟨T, n, h⟩ := R.mixed t d
  obtain ⟨A, n, l, s, o, o'⟩ := Site.exists_large <| (Site.eventually_subset n).and <| (Site.eventually_subset S.vars.countable).and <|
    ((Fibres.family k ι J c).eventually_on S.lo).and ((Fibres.family k ι J c).eventually_on S.hi)
  have M := Moving.plain (𝔣 := .family k ι J c) d n s (S.fin_lo.1 x) (S.fin_hi.1 x) S.le o o'
  filter_upwards [(tendsto_atTop_add_const_right _ (S.vars.ν D) tendsto_id).eventually (h.and (eventually_gt_atTop 0))] with a ⟨h, p⟩
  obtain ⟨F, e, n⟩ := M.exists_axis (a + S.vars.ν D)
  have n := @n (a + S.vars.ν D) p le_rfl
  obtain ⟨B, B', b, b', h⟩ := h F (e.mono_left l) n.lt.le
  rw [← (M.lower.is_sec e (a + S.vars.ν D)).eq ⟨b⟩ (by simp), ← (M.upper.is_sec e (a + S.vars.ν D)).eq ⟨b'⟩ (by simp)] at h
  rw [Direction.q, Direction.q, (Direction.degree_eq (s := S.vars.axes) (V := d.fits.wide) le_rfl n m (M.off_ev e) (f _ n (M.off_ev e))).2,
    (Direction.degree_eq (s := S.vars.axes) (V := d.fits.wide) le_rfl n m' (M.upper.off_ev e) (f' _ n (M.upper.off_ev e))).2]
  simp only [Fibres.moving_self, id, dir, Direction.vector_D_d, Vars.dirDeg, Sum.elim_inr] at h ⊢; linarith

@[simps j inl R] def setting : Setting (.family k ι J c) S.vars S.probe S.data χ where
  j a := a.1
  map_inf := Between.val_inf
  rk_eq a := by rw [S.rk_eq, S.val_bot, add_sub_cancel]
  onto {Y} l h := ⟨⟨Y, l, h⟩, rfl⟩
  inl := .inl
  form := .fst ..
  ev_inl _ _ := rfl
  mixed_inl _ _ _ _ := rfl
  R := S.dir
  R_inl _ _ := rfl
  other := Sum.rec (fun u => .inl ⟨u, rfl⟩) fun _ => .inr ⟨fun _ => rfl, Direction.untwisted_vector, fun _ => rfl⟩
  mem v h := dir_mem h v
  d_eq v h := by rw [ev_deg h, dir_d, S.val_bot, add_sub_cancel]
  base := (S.vars.bothForms S.probe S.lo).1
  base_eq u := by rw [S.val_bot, Fibres.family_deg]; exact (S.fin_lo.ev (.inl u)).symm
  fin := allFin_dir
  finite_along_probe pos sh h := (allFin_dir pos sh h).1
  bot v := by rw [S.val_bot]; exact (R.bounded v).1
  top v := (R.bounded v).2
  roch d v _ z := by simp only [S.val_bot, dir_d, show (⊤ : Between S.lo S.hi).1 = S.hi from rfl]; exact R.directionDegree_sub_add_le d v z

end Roch

variable (P) in
@[simps] def vectorsOf : Vectors J P.support.toRight :=
  ⟨fun t => P (.inr t), (↑), fun t => NNReal.coe_pos.2 (Finsupp.mem_support_iff.1 (Finset.mem_toRight.1 t.2)).bot_lt⟩

variable (S P) in
abbrev probeFibreDegree : FibreDeg k L := S.vars.fibreDeg (σ := P.support.toLeft) k
  ⟨fun u => P (.inl u), (S.probe ·), fun u => NNReal.coe_pos.2 (Finsupp.mem_support_iff.1 (Finset.mem_toLeft.1 u.2)).bot_lt⟩

theorem eval_sides (f : U ⊕ (J → ℤ) → ℝ) : P.eval f = ∑ u : P.support.toLeft, P (.inl u) * f (.inl u) + ∑ t : P.support.toRight, P (.inr t) * f (.inr t) := by
  rw [Mixture.eval_eq, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight, ← Finset.sum_coe_sort, ← Finset.sum_coe_sort P.support.toRight]

variable (pos : P.Positive (sides U (J → ℤ)).forms) {κ : Type} [Finite κ] {X : (Fam (J → M k) L).Sub κ}

include pos in
theorem mem_iff : ((S.probeFibreDegree P).mix κ (vectorsOf P)).C X ↔ S.vars.AllFin S.probe X := by
  refine Vars.fibreDeg_mem.trans ⟨fun ⟨s, l, a, b⟩ => allFin pos (Eventually.and s ((Fibres.le_const (𝔣 := .family k κ J c)).1 (by simpa using l)))
    (fun u m => a ⟨u, Finset.mem_toLeft.2 m⟩) fun t m => b ⟨t, Finset.mem_toRight.2 m⟩, fun h => ⟨h.sh, by simpa using h.le_ambient_pow, fun _ => (h.1 _).fin, fun _ => h.2 _⟩⟩

theorem d_eq (h : S.vars.AllFin S.probe X) : ((S.probeFibreDegree P).mix κ (vectorsOf P)).d X = P.eval (S.vars.dirDeg S.probe · X) := by
  rw [FibreDeg.mix_d, Vars.fibreDeg_deg, eval_sides]
  exacts [by simp only [Vars.dirDeg, Sum.elim_inl, Sum.elim_inr, vectorsOf], fun u => (h.1 u).fin]

theorem Roch.cools (R : S.Roch χ) : S.data.Cools χ := by
  refine ⟨R.setting.boundedSlopes, fun {P} pos x F G finite mem cooling C steps => ?_⟩
  obtain x | t := x
  · exact R.setting.le_flagDeg pos x finite mem cooling C steps
  have iff {Y} : ((R.setting.mix P 0).D S.vars).C Y ↔ S.vars.AllFin S.probe Y :=
    ⟨fun h => allFin_dir pos h.1 fun v m => h.2 ⟨v, m⟩, fun h => ⟨Fibres.sh_of_fin (h.1 0), fun _ => dir_mem h _⟩⟩
  have deg {Y} (h : S.vars.AllFin S.probe Y) : ((S.probeFibreDegree P).mix ι (vectorsOf P)).d Y = ((R.setting.mix P 0).D S.vars).d Y := by
    simp only [d_eq h, Setting.mix_d, setting_R, dir_d]
  have bd {Y} (h : ((R.setting.mix P 0).D S.vars).Bounded Y) : ((S.probeFibreDegree P).mix ι (vectorsOf P)).Bounded Y := h.imp fun K p =>
    ⟨(mem_iff pos).2 (iff.1 p.mem), p.2, fun m => by rw [mem_iff pos] at m; rw [deg m, deg (iff.1 p.mem)]; exact p.le (iff.2 m)⟩
  have I : Inside ((S.probeFibreDegree P).mix ι (vectorsOf P)) ((S.probeFibreDegree P).along ι t) S.data P (.inr t) (·.1) 1 :=
    { R.setting.inside pos 0 with
      onto {Y} m l h := ⟨⟨Y, l, h⟩, (mem_iff pos).1 m, rfl⟩
      mem h := ⟨(mem_iff pos).2 h, h.2 t, ((mem_iff pos).2 h).le⟩
      d_eq h := by rw [deg h, deg (S.data.isDegree (.inr t)).isLat.bot]; exact (R.setting.inside pos 0).d_eq h
      along_eq h := by rw [DegreeData.along, ev_deg h, S.val_bot]; simp [Vars.dirDeg]
      bot := bd (R.setting.inside pos 0).bot
      top := bd (R.setting.inside pos 0).top }
  have tame {Y} (b : ((S.probeFibreDegree P).mix ι (vectorsOf P)).Bounded Y) : (S.probeFibreDegree P).Tame Y (vectorsOf P) t := ⟨by simpa [FibreDeg.top] using bd (Direction.bounded ..), b, ((mem_iff pos).1 b.mem).2 t⟩
  rw [Mixture.eval_fun_add, ← S.data.mean_eval]
  refine I.le_flagDeg R.setting.boundedSlopes pos finite mem cooling C steps ((S.probeFibreDegree P).chi · (vectorsOf P) t) (le_of_forall_sub_le fun ε z => ?_)
    fun a b g f f' _ y y' e δ z => ?_
  · obtain ⟨δ, z, e⟩ := exists_pos (eventually_mul_le (P.eval 1) z)
    refine ge_of_tendsto ((tame I.top).tendsto_chi.sub (tame I.bot).tendsto_chi) ?_
    filter_upwards [P.support.eventually_all.2 fun v _ => R.vectors t v z, eventually_gt_atTop 1] with a h l
    have := Finset.sum_le_sum fun v m => mul_le_mul_of_nonneg_left (h v m) (P v).coe_nonneg
    simp only [← Mixture.eval_eq, Mixture.eval_fun_add, Mixture.eval_fun_sub, Mixture.eval_const_mul] at this
    simp only [← Mixture.eval_mul_const, Pi.one_apply, one_mul] at e
    rw [d_eq ((mem_iff pos).1 ((tame I.top).mem l)), d_eq ((mem_iff pos).1 ((tame I.bot).mem l)), S.val_bot, show (⊤ : Between S.lo S.hi).1 = S.hi from rfl,
      d_eq S.fin_lo, d_eq S.fin_hi]; linarith
  have best : (vectorsOf P).cost b.1 t (fun v => -polar t v g.2) - (vectorsOf P).cost a.1 t (fun v => -polar t v g.2) =
      -(rk b - rk a) * P.eval ((sides U _).mixed (.inr t) · g g) := by
    have H (v) : Fam.deg v b.1 = Fam.deg v a.1 + (rk b - rk a) * g.2.1 v := by
      have := congrArg ((sides U _).ev (.inr v)) e
      rw [map_sub, ev_deg f, ev_deg f'] at this; simp [Vars.dirDeg] at this; linarith
    simp only [eval_sides, Directions.sum_mixed_inr_inl, LinearMap.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Vectors.cost, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by simp [H, vectorsOf, polar_apply, S.rk_eq]; ring
  obtain ⟨n, ψ, n0, near⟩ := exists_fraction ((Continuous.tendsto' (f := fun φ => (vectorsOf P).cost b.1 t φ - (vectorsOf P).cost a.1 t φ)
    (by unfold Vectors.cost; fun_prop) _ _ best).eventually_lt_const (lt_add_of_pos_right _ (half_pos z)))
  have lim {Y} y := (tame (Y := Y) y).tendsto_twisted ((mem_iff pos).1 y.mem).2 ((eventually_gt_atTop 1).mono fun _ l => ((mem_iff pos).1 ((tame y).mem l)).2) n0 ψ
  refine Eventually.frequently ?_
  filter_upwards [((lim y').sub (lim y)).eventually_const_le (sub_lt_self _ (half_pos z)), eventually_gt_atTop 1] with w h l
  have G := (S.probeFibreDegree P).grids_twist (ι := ι) ((vectorsOf P).scale n0) t ψ (Fam.isBasis_std (k := k) (w + 1)) l
  rw [FibreDeg.mix_scale] at G
  refine ⟨_, G.windows (fun _ m => ⟨((mem_iff pos).1 m).2 t, m.le⟩) fun Y y => (FibreDeg.twist_d l.pos
    (show ((S.probeFibreDegree P).mix _ ((vectorsOf P).scale n0)).C _ by rw [FibreDeg.mix_scale]; exact (tame y).mem (by omega)) ψ).1, ?_⟩
  simp only [FibreDeg.twisted, div_one] at h ⊢; linarith

end GaussianFoundations.Points.Construction.FamSheaf
