import Gln.GaussianModel.RankTwo.Heights.Sizes.ConcreteSizes
import Gln.GaussianModel.RankTwo.Points.Legs.TaylorSeries
import Gln.GaussianModel.RankTwo.Points.Legs.Defs

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Square Filter Topology Real ValuedField
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {ι : Type} [Finite ι] {F : Far W} {c θ : ℝ} {x : MainLog}

theorem tendsto_testAt_rankModulo (X Z : F.I → L.Sub ι) [HasLim X] [HasLim Z] {d : F.I → ℝ} (t : Tendsto d F.𝒰 (𝓝 θ)) (p : 0 < θ) :
    Tendsto (fun n => (testAt (power W (F.p n) 1) (F.v n)).exc (d n) (X n) (Z n)) F.𝒰 (𝓝 (excMod θ (F.limit.lim X) (F.limit.lim Z))) := by
  have z := (((t.div_const θ).const_sub 1).max (((tendsto_const_nhds (x := θ)).div t p.ne').const_sub 1)).mul (tendsto_exc_ultralimit F.𝒰 X Z)
  rw [div_self p.ne', sub_self, max_self, zero_mul] at z
  refine (F.limit.tendsto_excMod X Z p).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ z)
  filter_upwards [t.eventually_const_lt p] with n q
  have k {a b} (l : a ≤ b) (p : 0 < b) : dist ((testAt (power W (F.p n) 1) (F.v n)).exc b (X n) (Z n)) ((testAt (power W (F.p n) 1) (F.v n)).exc a (X n) (Z n)) ≤
      (1 - a / b) * exc (X n) (Z n) := (abs_of_nonneg (sub_nonneg.2 (by gcongr))).trans_le (sub_le_iff_le_add'.2 (testAt_excess_le_add_depth _ _ _ _ l p))
  obtain l | l := le_total (d n) θ
  · exact (k l p).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (exc_nonneg ..))
  · exact (dist_comm ..).trans_le ((k l q).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (exc_nonneg ..)))

variable {Q : Square Θ} [Q.Crossings] (u : F.HasUnit Q c) {A B : Posn → L.Sub ι} {i : Fin 2}

include u in
theorem tendsto_reductionRankModulo (X Z : F.I → L.Sub ι) [HasLim X] [HasLim Z] (p : 0 < θ) :
    Tendsto (fun n => Q.reductionRankModulo (F.p n, F.v n) θ (X n) (Z n)) F.𝒰 (𝓝 (excMod (θ * c) (F.limit.lim X) (F.limit.lim Z))) := by
  refine (tendsto_testAt_rankModulo X Z (u.tendsto.const_mul θ) (mul_pos p u.pos)).congr' ?_
  filter_upwards [u.eventually_pos] with n ⟨a, b⟩
  rw [reductionRankModulo, show θ * Q.unit (F.p n, F.v n) = ord (power W (F.p n) 1) (F.v n) * (θ * (Q.unit (F.p n, F.v n) / ord (power W (F.p n) 1) (F.v n))) by field,
    excTo_eq_testAt _ _ (by positivity), mul_div_cancel_left₀ _ (by positivity)]

variable [HasCopies L] [Q.Taylor]

@[irreducible] def farAt (i : Fin 2) (x : Posn) : SitedFieldEmbedding (IteratedFunctionField Θ) F.K :=
  (F.limit.point.comp (IteratedFunctionField.atSide Q i (tendsto_shift x (tendsto_frobOf F))).toPoint).toSitedFieldEmbedding fun ι _ X Z => by
    obtain ⟨⟨A, a, rfl⟩, B, b, rfl⟩ := And.intro (IteratedFunctionField.exists_germ Q X) (IteratedFunctionField.exists_germ Q Z)
    have t := tendsto_shift x (tendsto_frobOf F)
    have e := (u.exc_lim_eq_genericExcess (ξ := x) (σ := fun n => x + (F.p n).frob) (Legs.isGaloisExt_self _) (a.side i).1 (b.side i).1 (by simp)).trans
      ((a.side i).excess_ulim_eq_genericExcess (t.mono_right Posn.atTop_le_cocompact) (b.side i).1).symm
    rw [ValuedLimit.lim, ValuedLimit.lim, ← IteratedFunctionField.atSide_germ (h := t) a, ← IteratedFunctionField.atSide_germ (h := t) b, Emb.excess_hom_eq, exc, exc, F.limit.point.rk_eq, Emb.rk_eq] at e
    exact (sub_left_inj.1 e).ge

theorem farAt_germ {x} (a : Q.IsFn₂ A) : farAt u i x (germ Θ _ A) = F.limit.lim fun n => side Θ i A (x + (F.p n).frob) := by
  rw [farAt]; exact congrArg (F.limit.point ·) (IteratedFunctionField.atSide_germ a)

@[irreducible] def farEmb (i : Fin 2) (x : MainLog) : SitedFieldEmbedding (IteratedFunctionField Θ) F.K := farAt u i (principalPosition x)

theorem farEmb_apply (X : (IteratedFunctionField Θ).Sub ι) : farEmb u i x X = F.limit.point (IteratedFunctionField.atSide Q i (tendsto_shift (principalPosition x) (tendsto_frobOf F)) X) := by rw [farEmb, farAt]; rfl

theorem farEmb_eq {y : F.I → LogLeg} (top : Tendsto (fun n => posn (y n)) F.𝒰 Posn.atTop) (t : Tendsto (fun n => y n - (F.p n).leg.log) F.𝒰 (𝓝 (LogLeg.ofMain x))) (X : (IteratedFunctionField Θ).Sub ι) :
    farEmb u i x X = F.limit.point (IteratedFunctionField.atSide Q i top X) := by
  rw [IteratedFunctionField.atSide_congr Q i top (tendsto_shift (principalPosition x) (tendsto_frobOf F)) (by
    simpa only [sub_add_eq_sub_sub_swap, sub_self, Function.comp_def, map_sub, principalPosition_eq, RayPrime.frob] using ((continuous_toLogPosition.tendsto _).comp t).sub_const (principalPosition x)), farEmb_apply]

theorem farEmb_germ (a : Q.IsFn₂ A) : farEmb u i x (germ Θ _ A) = F.limit.lim fun n => side Θ i A (principalPosition x + (F.p n).frob) := by rw [farEmb_apply, IteratedFunctionField.atSide_germ a]; rfl

theorem farEmb_neutral {Z : L.Sub ι} (n : Neutral Z) : farEmb u i x (germ Θ _ fun _ => Z) = F.limit.lim fun _ => Z := by
  rw [farEmb_apply, IteratedFunctionField.atSide_neutral Q _ _ n, ← ulim_const_eq_ultrapowerDiagonal]; rfl

theorem continuous_farEmb (i) (X : (IteratedFunctionField Θ).Sub ι) : Continuous fun x => farEmb u i x X := by
  simp only [farEmb_apply]; exact F.limit.point.continuous.comp ((IteratedFunctionField.continuous_atSide Q i (tendsto_frobOf F) X).comp continuous_principalPosition)

theorem excMod_farEmb (a : Q.IsFn₂ A) (b : Q.IsFn₂ B) (p : 0 < θ) :
    excMod (θ * c) (farEmb u i x (germ Θ _ A)) (farEmb u i x (germ Θ _ B)) = Q.taylor θ (principalPosition x) (side Θ i A) (side Θ i B) := by
  rw [farEmb_germ u a, farEmb_germ u b, u.excMod_eq (ξ := principalPosition x) (Legs.isGaloisExt_self _) (a.side i).1 (b.side i).1 (by simp) (mul_pos p u.pos),
    mul_div_cancel_right₀ _ u.pos.ne']

theorem red_farEmb_sup {X X' : (IteratedFunctionField Θ).Sub ι} (h : IteratedFunctionField.neutral Θ X) (h' : IteratedFunctionField.neutral Θ X') :
    red (farEmb u i x (X ⊔ X')) = red (farEmb u i x X) ⊔ red (farEmb u i x X') := by
  obtain ⟨⟨Z, n, rfl⟩, Z', n', rfl⟩ := And.intro (IteratedFunctionField.neutral_iff.1 h) (IteratedFunctionField.neutral_iff.1 h')
  rw [Hom.map_sup, farEmb_neutral u n, farEmb_neutral u n']
  have e {θ} (p : 0 < θ) : exc Z Z' = excMod θ (F.limit.lim fun _ => Z) (F.limit.lim fun _ => Z') := by
    simpa [n, n'] using F.limit.tendsto_excMod (fun _ => Z) (fun _ => Z') p
  have a := tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (tendsto_excMod_zero ..) (eventually_nhdsWithin_of_forall fun _ => e)
  have b := tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (tendsto_excMod_atTop ..) ((eventually_gt_atTop 0).mono fun _ => e)
  rw [b, exc, exc, red.rk_eq] at a
  exact red.map_sup_of_rk (sub_left_inj.1 a).le

variable [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} [M : Q.HasMembers Y] {R : S.Realises Y} (s : Setup Θ R)

namespace Setup

theorem embedsAt (x) : F.EmbedsAt R ((farEmb u 0 x).comp s.j) (fun n => .exp (LogLeg.ofMain x) * (F.p n).leg) fun _ => 1 where
  base b := by rw [SitedFieldEmbedding.comp_apply, s.isGround.base b, farEmb_neutral u (R.neutral b)]
  value g m e := by simp only [SitedFieldEmbedding.comp_apply, s.isGround.value ⟨g, e⟩, farEmb_germ u (M.isFn _ m), principalPosition_eq, RayPrime.frob, ← map_add, IteratedFunctionField.side_fn Q, Leg.exp_add, Leg.exp_log, Far.member]

theorem embeds : F.Embeds R ((farEmb u 0 0).comp s.j) := Far.embeds_iff.2 (by simpa only [map_zero, Leg.exp_zero, one_mul] using s.embedsAt u 0)

theorem eq_of_embeds {f} (e : F.Embeds R f) : f = (farEmb u 0 0).comp s.j := (Far.embeds_iff.1 e).unique (Far.embeds_iff.1 (s.embeds u))

theorem act_toLin (m) {X : Ω.Sub ι} (c : S.const X) : (Symmetry.act S m).const (S.const.toLin X) = S.const.toLin (S.act m X) :=
  S.const.incl.eq_iff.1 (by simp [SubField.incl_toLin c, SubField.incl_toLin (S.const_act m c)])

theorem farEmb_zero (x) : (farEmb u 0 x).comp s.j = ((farEmb u 0 0).comp s.j).comp (Symmetry.act S (ratio x)).const :=
  (s.embedsAt u x).unique ((s.embeds u).scale (F.isFar_mul (.exp (LogLeg.ofMain x)) 1) fun c => by rw [SitedFieldEmbedding.comp_apply, act_toLin _ c]; rfl)

theorem farEmb_one (x) : (farEmb u 1 x).comp s.j = ((farEmb u 0 x).comp s.j).comp (Symmetry.mirror S).const := SitedFieldEmbedding.ext fun _ _ X => by
  simpa only [SitedFieldEmbedding.comp_apply, farEmb_apply] using congrArg (fun f : SitedFieldEmbedding _ _ => F.limit.point (f X))
    (s.isGround.atSide_one Q (tendsto_shift (principalPosition x) (tendsto_frobOf F)))

abbrev farSample (i x) : Sample S ((farEmb u i x).comp s.j) :=
  ⟨F.Pt, fun z m => F.value Y.toRules z (onSide i m * ratio x), fun _ _ => R.sites_eq ▸ F.on_member .., fun _ _ => F.rk_member ..⟩

theorem isGeneric (h : ∃ f, F.IsGood R f) (i x) : (s.farSample u i x).IsGeneric F.w := by
  have k {f} {Z : Sample S f (K := F.K)} {w} (h : Z.IsGeneric w) (σ : Symmetry S) {f'} (e : f' = f.comp σ.const) :
      Sample.IsGeneric (f := f') ⟨Z.P, (Z.twist σ).value, (Z.twist σ).on_value, (Z.twist σ).rk_value⟩ w := by subst e; exact h.twist σ
  obtain ⟨f, h⟩ := h
  have z := k h.generic (.act S (ratio x)) (s.eq_of_embeds u h.embeds ▸ s.farEmb_zero u x)
  fin_cases i
  exacts [z, k z (.mirror S) (s.farEmb_one u x)]

end Setup
end RankTwoForms.Heights
