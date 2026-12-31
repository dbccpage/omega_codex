import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Flow

noncomputable section
namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology Hodge
open RankTwoForms (Fun)

theorem Tame.skewHt_zero {L : Lin} [World L] {u : ℝ} (p : 0 ≤ u) (A : L.Sub Unit) : skewHt 0 u A = 0 ∧ skewHt u 0 A = 0 :=
  ⟨(Norms.skewHt_nonneg le_rfl p A).antisymm' ((Norms.skewHt_le le_rfl p (Class.top _) A).trans (by simp [exc])),
    (Norms.skewHt_nonneg p le_rfl A).antisymm' ((Norms.skewHt_le p le_rfl (Class.bot _) A).trans (by simp [exc]))⟩

namespace Base.Ruling
variable {G : HaarGroup} {B : Base G} (R : B.Ruling) {L : RankTwoForms.Ground} {u : ℕ → ℕ} {X : Sys B.Ω} {M A : B.Ω.Sub Unit} {a b : ℝ}

theorem const_emb (c : B.v.const M) : R.surf.V.const (R.emb M) := by
  obtain ⟨M, -, rfl⟩ := B.const_eq.le c
  rw [R.emb_const, R.surf.const_eq]; exact (Fun.const _).range_self M

theorem field_emb (a : B.v.field A) : R.surf.V.field (R.emb A) := R.field_iff.2 ⟨A, a, rfl⟩

theorem over_emb (x : X.Over B.V.const B.V.field) : (X.map R.emb.toPPoint).Over R.surf.V.const R.surf.V.field :=
  x.map _ B.V.le (fun _ => R.const_emb) fun _ => R.field_emb

theorem tilt_emb (m : B.v.const M) (a : B.v.field A) (i τ) :
    (R.surf.V.height i).tilt ((sys M A).map R.emb.toPPoint) τ = tiltHt τ ((R.surf.V.height i).emb (R.emb (M ⊓ A))) / exc M A := by
  replace m : B.v.field M := B.V.le m
  rw [Sys.map_sys _ m a, ← R.emb.exc_apply_apply m a, PHom.map_inf _ m a, PHom.map_inf _ (R.field_emb m) (R.field_emb a)]
  exact Height.tilt_sys _ (R.field_emb m) (R.field_emb a) τ

theorem rational_emb (x : B.V.Finite X) : (R.surf.V.family.Rational fun _ => X.map R.emb.toPPoint) ∧
    ∀ i, R.surf.V.family.deg (fun _ => X.map R.emb.toPPoint) i = R.N (1 - i) ⬝ B.V.cls X := by
  obtain ⟨M, A, rfl⟩ := X.exists_rep
  obtain ⟨m, a : B.v.field A, p⟩ := Sys.over_sys.1 x.over
  have n : B.v.field M := B.V.le m
  have k := Class.inf _ n a
  have e : exc M (M ⊓ A) = exc M A := by simp [excess_eq_rank_sub_rank_inf₂]
  have map : (sys M (M ⊓ A)).map R.emb.toPPoint = sys (R.emb M) (R.emb (M ⊓ A)) := Sys.map_sys _ n k
  have ⟨r, d⟩ := Sheaf.rational_fixed (map ▸ R.over_emb (Sys.over_sys.2 ⟨m, k, e ▸ p⟩)) (R.emb.mono k n inf_le_left) (R.bdl · x)
  have same : R.surf.V.family.tilt (fun _ => (sys M A).map R.emb.toPPoint) = R.surf.V.family.tilt fun _ => sys (R.emb M) (R.emb (M ⊓ A)) := by
    ext i τ
    rw [Sheaf.tilt_family, Sheaf.tilt_family, ← map, R.tilt_emb m a, R.tilt_emb m k, e, inf_left_idem]
  refine ⟨⟨.of_forall fun _ => R.over_emb x.over, same ▸ r.bdd⟩, fun i => ?_⟩
  rw [Varieties.deg, same, ← Varieties.deg, d, R.ht i x, R.emb.exc_apply_apply n k, e, Hodge.Variety.chern, dot_smul, Sys.rank_sys, mul_div_cancel_left₀ _ p.ne']

theorem over_lift (x : X.Over B.V.const B.V.field) (f : R.ground.Hom L) (u) : (L.scaled u).Over (R.lift f u X) :=
  RankTwoForms.Nagata.over_up f (.of_forall fun _ => R.over_emb (R.flow.over_sys x _))

variable (x : X.Over B.V.const B.V.field) (f : R.ground.Hom L) (top : Tendsto u (hyperfilter ℕ) atTop)
include x top

theorem skew_lift (i) (p : 0 ≤ a) (q : 0 ≤ b) : (L.scaled u).skew (R.lift f u X) i a b = R.surf.V.family.skew (fun _ => X.map R.emb.toPPoint) i a b := by
  refine (L.scaled u).lim_congr ?_
  filter_upwards [RankTwoForms.Nagata.unit_eq top L] with n unit
  have z := unit ▸ (L.scaled u).unit_pos n
  obtain ⟨M, A, rfl⟩ := X.exists_rep
  obtain ⟨m, k : B.v.field A, -⟩ := Sys.over_sys.1 x
  replace m : B.v.field M := B.V.le m
  set s := Real.log (u n)
  have step {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {F : SubField Ω} (σ : PartialFieldEmb F Ω') {M A} (m : F M) (a : F A) : (sys M A).map σ.toPPoint = sys (σ M) (σ A) :=
    Sys.map_sys _ m a
  have m' := (R.flow.fn s).field m; have k' := (R.flow.fn s).field k
  let e := f.change.toChange
  have : R.lift f u (sys M A) n = e.sys ((R.flow.sys s (sys M A)).map R.emb.toPPoint) := by
    rw [lift, RankTwoForms.Nagata.up_apply, Flow.sys, RankTwoForms.Change.sys, step _ m k, step _ m' k', step _ (R.field_emb m') (R.field_emb k')]
    simp [e, RankTwoForms.Surf.IsChange.toChange_apply]
  change Norms.skew (L.S.V.height i) _ _ _ / _ = Norms.skew (R.surf.V.height i) _ (a * 1) (b * 1) / 1
  rw [this, unit, Flow.sys, RankTwoForms.Change.sys, step _ m k, step _ m k, step _ m' k', step _ (R.field_emb m') (R.field_emb k'),
    Norms.skew_sys _ (e.field (R.field_emb m')) (e.field (R.field_emb k')), Norms.skew_sys _ (R.field_emb m) (R.field_emb k),
    ← PHom.map_inf _ (e.field (R.field_emb m')) (e.field (R.field_emb k')), ← PHom.map_inf _ (R.field_emb m') (R.field_emb k'), ← PHom.map_inf _ m' k',
    ← PHom.map_inf _ m k, ← PHom.map_inf _ (R.field_emb m) (R.field_emb k), ← PHom.map_inf _ m k, e.exc_apply_apply (R.field_emb m') (R.field_emb k'), R.emb.exc_apply_apply m' k',
    R.emb.exc_apply_apply m k, (R.flow.fn s).emb.exc_apply_apply m k, mul_one, mul_one, div_one]
  obtain rfl | p := p.eq_or_lt
  · simp [Tame.skewHt_zero q, Tame.skewHt_zero (mul_nonneg q z.le)]
  obtain rfl | q := q.eq_or_lt
  · simp [Tame.skewHt_zero p.le, Tame.skewHt_zero (mul_pos p z).le]
  have y := Class.inf _ m k
  have flow := R.skew i s y p q
  rw [Real.exp_log z] at flow
  rw [e.skew i (R.field_emb ((R.flow.fn s).field y)) (mul_pos p z) (mul_pos q z), mul_comm a, mul_comm b, flow, mul_div_assoc, mul_div_cancel_left₀ _ z.ne']

theorem tilt_lift (i) (p : 0 ≤ a) : (L.scaled u).tilt (R.lift f u X) i a = R.surf.V.family.tilt (fun _ => X.map R.emb.toPPoint) i a := by
  simpa only [skew_eq_tilt] using R.skew_lift x f top i p p

theorem deg_lift_eq (i) : (L.scaled u).deg (R.lift f u X) i = R.surf.V.family.deg (fun _ => X.map R.emb.toPPoint) i :=
  iSup_congr fun n => R.tilt_lift x f top i n.cast_nonneg

theorem sideTail_lift (s i) (p : 0 ≤ a) : (L.scaled u).sideTail s (R.lift f u X) i a = R.surf.V.family.sideTail s (fun _ => X.map R.emb.toPPoint) i a := by
  simp only [sideTail, R.deg_lift_eq x f top, R.skew_lift x f top i (Norms.cond_nonneg s p (Nat.cast_nonneg _)) (Norms.cond_nonneg s (Nat.cast_nonneg _) p)]

end Base.Ruling
end SteinbergRankThree.Descent
