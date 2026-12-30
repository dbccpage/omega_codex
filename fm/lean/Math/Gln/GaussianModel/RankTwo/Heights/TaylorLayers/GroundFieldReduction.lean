import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.NearModuleApproximation
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Basic
import Gln.GaussianModel.RankTwo.Square.Reciprocity.Main
import Gln.GaussianModel.RankTwo.GenericSurface.UltrapowerEmbedding
import Gln.GaussianModel.RankTwo.Heights.PositionBoxes
import Gln.GaussianModel.MaassForms.RichFields.LimitsOfTypes

noncomputable section
namespace RankTwoForms.Heights.Thick
open GaussianFoundations hiding red
open GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Points Filter Topology ValuedField Real
variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {j : SitedFieldEmbedding S.const.lin E}
  {I ι : Type} [Finite ι] {𝒢 : Ground Q R j} {F : Far W} (𝓠 : 𝒢.AtPrime F) {θ : ℝ} {𝒰 : Ultrafilter I} {δ : I → ℝ} {σ : I → LogLeg}

theorem distMod_emb_near {A : Posn → L.Sub ι} (f : Q.IsFn₂ A) (p : 0 < θ) (u) :
    distMod θ (𝓠.emb 0 (𝒢.germ (Square.scale Θ 0 u A))) (near 𝓠 (A u)) = Q.drift (θ / 𝓠.unit) (Square.mirror Θ A) (-u) := by
  have q := div_pos p 𝓠.unit_pos
  have eq {A B : Posn → L.Sub ι} (a : Q.IsFn₂ A) (b : Q.IsFn₂ B) : Q.taylor (θ / 𝓠.unit * exp (-u).1) (-u) A B =
      excMod θ (F.limit.lim fun i => Square.scale Θ u 0 A (0 + (F.p i).frob)) (F.limit.lim fun i => Square.scale Θ u 0 B (0 + (F.p i).frob)) := by
    have has {A : Posn → L.Sub ι} (a : Q.IsFn₂ A) : HasLim fun i => A (0 + (F.p i).frob) := a.sites.elim fun _ h => .of_on h.1 fun _ => h.2 _
    have := has (a.scale u 0); have := has (b.scale u 0)
    have e := a.taylor_scale b u 0 0 (mul_pos q (exp_pos (-u).1))
    rw [mul_left_comm, ← exp_add, ← Prod.fst_add, add_neg_cancel, Prod.fst_zero, exp_zero, mul_one,
      tendsto_nhds_unique (((a.scale u 0).1.tendsto_huge (b.scale u 0).1 q 0).comp 𝓠.tendsto_huge)
        (𝓠.tendsto_reductionRankModulo (fun i => Square.scale Θ u 0 A (0 + (F.p i).frob)) (fun i => Square.scale Θ u 0 B (0 + (F.p i).frob)) q)] at e
    simpa [𝓠.unit_pos.ne'] using e.symm
  have c := Square.IsFn₂.const (Q := Q) (f.mirror.2 (-u))
  rw [Square.drift, eq f.mirror c, eq c f.mirror, 𝓠.emb_germ 0 (f.scale 0 u), map_zero, near_apply, distMod]
  simp [Square.scale, Square.mirror, Θ.tr_tr, Θ.tr_zero, f.mem, neg_add_eq_sub]

theorem far_atLegs [h : Q.HasMembers Y] (V : ValuedProd 𝒰 (fun _ => F.K) δ) (pos : ∀ᶠ i in 𝒰, 0 < δ i) (small : ∀ᶠ i in 𝒰, δ i ≤ 1) (large : Tendsto (σ · |>.1) 𝒰 atTop)
    (t : Tendsto (fun i => (1, .exp (σ i))) 𝒰 genericLegs) {X : Ω.Sub ι} (c : S.const X) :
    red (V.lim fun i => 𝓠.emb 0 (j (S.const.toLin (S.act (.ofLegs 1 (.exp (σ i))) X)))) = far (isTrivial_near 𝓠) V pos (R.atLegs t X) := by
  let y (i) : PPoint S.const F.K := (((𝓠.emb 0).comp j).compPartialFieldEmb S.const.toLin).toPPoint.comp ((S.act (.ofLegs 1 (.exp (σ i)))).toPoint.toPPoint _) fun _ _ _ => S.const_act _
  let x := ((red.comp V.point).toPPoint ⊤).comp (PPoint.ulim 𝒰 y) fun _ _ _ _ => trivial
  refine (x.restrict R.const_eq.ge).eq_adjoin (((far (isTrivial_near 𝓠) V pos).compPartialFieldEmb (R.atLegs t)).restrict R.const_eq.ge) (fun X m => ?_) (fun ⟨g, m⟩ => ?_) (R.const_eq.le c)
  all_goals change red (V.lim fun i => 𝓠.emb 0 (j (S.const.toLin (S.act (.ofLegs 1 (.exp (σ i))) _)))) = far (isTrivial_near 𝓠) V pos (R.atLegs t _)
  · simp only [R.act_base _ m, 𝒢.j_base m, 𝓠.emb_germ _ (.const (Θ.neutral_mem (R.neutral m))), Square.mirror, Θ.tr_neutral _ (R.neutral m), ← near_apply 𝓠, R.atLegs_base t m]
    exact (far_ultralimit_eq_red_lim _ V pos fun _ => R.emb X).symm
  have e (u) : j (S.const.toLin (S.act (.ofLegs 1 (.exp u)) (S.value g.g m g.sheet))) = 𝒢.germ (Square.scale Θ 0 (posn u) (Y.fn g m)) := by
    erw [← map_zero posn, Square.HasMembers.scale_fn Y g m Q 1 (.exp u), ← 𝒢.j_value, S.value_mul]; simp [mul_assoc, ← Lattices.dil_mul, Leg.cls]
  have : HasLim fun i => Y.fn g m (posn (σ i)) := (h.isFn g m).sites.elim fun _ h => .of_on h.1 fun _ => h.2 _
  have : HasLim fun i => 𝓠.emb 0 (j (S.const.toLin (S.act (.ofLegs 1 (.exp (σ i))) (S.value g.g m g.sheet)))) := PPoint.hasLim y (S.const_value g.g m)
  rw [show R.atLegs t (S.value g.g m g.sheet) = ulim 𝒰 fun i => Y.fn g m (posn (σ i)) from (R.atLegs_value t g.g m).trans (congrArg _ (funext fun i => (Y.fn_position g m (.exp (σ i))).symm)), far_ultralimit_eq_red_lim]
  obtain ⟨C, c, drift⟩ := h.drift_le
  have := 𝓠.unit_pos; have := m.mirror.pos 1
  refine dist_le_zero.1 <| le_of_tendsto_of_tendsto (tendsto_distMod_zero ..)
    ((Continuous.tendsto' (f := fun s => C * √(s / 𝓠.unit / m.mirror.scale 1 + 0)) (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds) <|
    eventually_nhdsWithin_of_forall fun s (p : 0 < s) => le_of_tendsto_of_tendsto (V.tendsto_distMod_lim pos _ _ p)
      ((((h.tendsto_count g.mirror m.mirror).comp ((Posn.tendsto_neg_atTop.comp (tendsto_toLogPosition₂ large)).mono_right Posn.atBot_le_cocompact)).const_add _).sqrt.const_mul C) ?_
  filter_upwards [pos, small] with i q l
  grw [e, distMod_emb_near 𝓠 (h.isFn g m) (mul_pos p q), Square.HasMembers.mirror_fn Y g m Q, drift _ _ _ _ (by positivity), l, mul_one]; rfl

end RankTwoForms.Heights.Thick
