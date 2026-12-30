import Gln.GaussianModel.RankTwo.Points.Skew.GenericFibres
import Gln.GaussianModel.RankTwo.Points.Legs.Defs
import Gln.GaussianModel.RankTwo.Points.Legs.TaylorSeries
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Basic
import Gln.GaussianModel.RankTwo.Square.FarImages.TaylorTests

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology ValuedField Generic

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {F : Far W} {Q : Square Θ} [Q.Crossings]
  [Q.Taylor] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {c r : ℝ} {f : SitedFieldEmbedding S.const.lin F.K}

theorem Skew.exists_flip (g : Anchor) (m : Member) (r : Leg) :
    ∃ (g' : Anchor) (m' : Member), ∀ s w, Near 0 (m'.problem (.ofPoint g'.g s w g'.sheet)) (m.problem (.ofPoint g.g w (r * s) g.sheet)) := by
  refine ⟨⟨g.g * dil r * fricke, -(g.sheet + r.cls)⟩, (m * .ofLegs 1 r).mirror, fun s w => ?_⟩
  convert Near.mirrorOn (B := m.g * (g.g * dil (r * s / w))) (s := m.leg 0 * w) (w := m.leg 1 * (r * s)) (g.sheet + (r * s / w).cls) using 1
  · ext : 1 <;> simp [mul_assoc, mul_div_assoc, dil_mul, dil_mul_fricke (s / w), ← dil_inv, Leg.cls]; abel
  rfl

namespace Far.HasUnit
variable (u : F.HasUnit Q c)
include u

theorem exists_red : ∃ e : PartialFieldEmb Θ.field F.K.Res, ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Θ.field X → e X = red (F.limit.lim fun _ => X) := by
  refine ⟨(((red.comp F.limit.point).comp (udiag F.𝒰 L).toPoint).toPPoint Θ.field).toPartialFieldEmb fun _ _ X Z x z => ?_, fun _ _ _ _ => rfl⟩
  have := tendsto_nhds_unique_of_eventuallyEq (tendsto_excMod_zero ..) tendsto_const_nhds <| eventually_nhdsWithin_of_forall fun θ p =>
    (u.excMod_eq (ξ := 0) (σ := fun i => (F.p i).frob) (Legs.isGaloisExt_self _) (.const x) (.const z) (by simp) p).trans
      (Q.taylor_const (div_pos p u.pos) X Z)
  rw [exc, exc, red.rk_eq, F.limit.rk_lim_eq (X := fun _ => Z) tendsto_const_nhds, sub_left_inj] at this
  exact this.ge

variable [H : Q.HasMembers Y]

variable (Y) in
theorem tendsto_dist (g : Anchor) (m) : Tendsto (fun r => dist (red (F.member Y.toRules (fun i => .ofPoint g.g (F.p i).leg (.real r) g.sheet) m))
    (red (F.limit.lim fun _ => Y.member (.ofPoint g.g 1 (.real r) g.sheet) m))) atTop (𝓝 0) := by
  obtain ⟨C, pos, drift⟩ := H.drift_le
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (by simpa using ((H.tendsto_count g m).comp (((Posn.tendsto_mk_atTop 0).comp Real.tendsto_log_atTop).mono_right Posn.atTop_le_cocompact)).sqrt.const_mul C)
  filter_upwards [eventually_gt_atTop 0] with r o
  obtain ⟨g', m', n⟩ := Skew.exists_flip g m (.real r)
  have v (w : Leg) : Y.fn g' m' (posn w.log) = Y.member (.ofPoint g.g w (.real r) g.sheet) m := by
    simpa only [Y.fn_position, Rules.member, mul_one] using Y.val_eq (n 1 w)
  have le : Y.count g' m' 0 ≤ Y.count g m (r.log, 0) := by
    have a := Y.count_position g' m' 1; have b := Y.count_position g m (.real r)
    rw [Leg.log_one, map_zero] at a; rw [show posn (Leg.real r).log = (r.log, 0) by ext <;> simp] at b
    rw [a, b]; refine sub_le_sub (by simpa only [mul_one] using (Y.ex_eq (n 1 1)).le) ?_
    have : Nonempty {P : Problem // P.α = 0} := ⟨.ofPoint 1 1 1, rfl⟩
    refine le_ciInf fun ⟨P, _⟩ => ciInf_le_of_le ⟨0, Set.forall_mem_range.2 fun _ => Y.ex_nonneg _⟩ ⟨⟨1, P.w, .real r * P.s, 0⟩, rfl⟩ ?_
    simpa only [Letter.problem, Option.elim] using (Y.ex_eq (n P.s P.w)).ge
  have a := (H.isFn g' m').toIsFn
  have b : Q.IsFn Θ.field fun _ => Y.fn g' m' 0 := .const (H.mem rfl)
  refine le_of_tendsto_of_tendsto (g := fun θ => C * √(θ / c / m'.scale 1 + Y.count g m (r.log, 0))) (tendsto_distMod_zero ..)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall fun θ p => ?_)
  have t : Tendsto (fun i => (F.p i).frob - (F.p i).frob) F.𝒰 (𝓝 0) := by simp
  have := drift g' m' _ 0 (div_pos p u.pos)
  rw [Square.drift, Prod.fst_zero, Real.exp_zero, mul_one, ← u.excMod_eq (Legs.isGaloisExt_self _) a b t p, ← u.excMod_eq (Legs.isGaloisExt_self _) b a t p] at this
  grw [le, show Y.fn g' m' 0 = _ from (congrArg _ posn.map_zero.symm).trans (v 1)] at this
  simp only [RayPrime.frob, v] at this; exact this

theorem keepsConst (e : F.Embeds R f) : KeepsConst S f := by
  obtain ⟨j, hj⟩ := u.exists_red
  have base {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : R.base X) := Θ.neutral_mem (R.neutral x)
  have mem {r} (o : 0 < r) (g : Anchor) (m) : Θ.field (Y.member (.ofPoint g.g 1 (.real r) g.sheet) m) := H.mem rfl
  have type : TendsToType atTop (fun _ => j.comp R.emb fun _ _ _ => base) (fun r (x : Anchor × Member) => j (Y.member (.ofPoint x.1.g 1 (.real r) x.1.sheet) x.2))
      fun x => S.value x.1.g x.2 x.1.sheet := fun α _ p g K k => by
    have l : Tendsto (fun r : ℝ => (Leg.real r, (1 : Leg))) atTop farLegs :=
      GenericLegs.far_iff.2 (tendsto_id.congr' ((eventually_gt_atTop 0).mono fun r o => by simp [Leg.coe_real o]))
    refine ((R.fixed p g K k).comp (GenericLegs.swap.comp (l.mono_right le_sup_left))).congr' ((eventually_gt_atTop 0).mono fun r o => ?_)
    have b := blockOf_mem (fun x : Anchor × Member => mem o x.1 x.2) p g
    refine (j.rk_eq (Θ.field.inf b (base k))).symm.trans ?_
    rw [j.map_inf b (base k)]; congr 2; exact j.toPPoint.map_blockOf (fun x : Anchor × Member => mem o x.1 x.2) p g
  have act (r) {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : S.const X) : nearEmb S f r (S.const.toLin X) = f (S.const.toLin (S.act (.of 1 r) X)) :=
    congrArg (fun C : S.const.lin.Sub ι => f C) (show (Symmetry.act S (.of 1 r)).const (S.const.toLin X) = S.const.toLin (S.act (.of 1 r) X) by
      rw [← S.const.toLin_incl (Symmetry.const _ _), Symmetry.incl_const, S.const.incl_toLin x]; rfl)
  let x (r) := ((red.comp (nearEmb S f r).toPoint).toPPoint ⊤).comp (S.const.toLin.restrict R.const_eq.ge).toPPoint fun _ _ _ _ => trivial
  have tr {ι : Type} [Finite ι] (C : S.const.lin.Sub ι) := type.tracks (x := x) (fun r => ⟨fun _ _ _ => SubField.adjoin_const, fun {_} _ X b => by
    change red (nearEmb S f r (S.const.toLin X)) = j (R.emb X)
    rw [act r (R.base_le b), R.act_base _ b, e.base b, hj (base b)]⟩) (fun a => (Tracks.gen a).of_dist <| (u.tendsto_dist Y a.1 a.2).congr' <|
      (eventually_gt_atTop 0).mono fun r o => congrArg₂ dist (congrArg (fun C : F.K.Sub Unit => ValuedField.red C) <| ((e.scale (a := fun i => (F.p i).leg)
        (by simpa using F.isFar_mul 1 (.real r)) (act r)).value _ _ _).symm) (hj (mem o a.1 a.2)).symm) (R.const_eq.le (S.const.incl_mem C))
  intro ι _ C D
  have e (r) (C : S.const.lin.Sub ι) : x r (S.const.incl C) = red (nearEmb S f r C) := congrArg (fun C => red (nearEmb S f r C)) (S.const.toLin_incl C)
  simpa only [e, ← Hom.map_sup, S.const.incl.rk_eq] using type.tendsto_rk ((tr C).sup (tr D))

end Far.HasUnit
end RankTwoForms.Points
