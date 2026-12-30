import Gln.GaussianModel.RankTwo.Square.FarImages.ValueOnGraph
import Gln.GaussianModel.RankTwo.Square.Crossings.Defs
import Gln.GaussianModel.RankTwo.BaseField.Covers.Periods
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] [Q.OneOrbit]
  {P : SubField L} {X Y : L.Sub ι} {ε : ℝ}

theorem eventually_excess_val (h : IsGaloisExt Θ.field P) (a : P X) (b : P Y) (e : 0 < ε) : ∀ᶠ x in Q.large, exc X Y - ε < exc (val x.2 X) (val x.2 Y) := by
  by_contra bad
  have := Nonempty.intro Q.O
  have : (cofinite : Filter RayPrime).IsCountablyGenerated := HasCountableBasis.isCountablyGenerated ⟨hasBasis_cofinite, Countable.ofPred_finite⟩
  have : Q.large.IsCountablyGenerated := by unfold large; infer_instance
  obtain ⟨x, t, bad⟩ := exists_seq_forall_of_frequently (not_eventually.1 bad)
  let y := (Point.ulim (hyperfilter ℕ) fun n => point (x n).2).toPPoint P
  have lim {ι : Type} [Finite ι] (X Y : L.Sub ι) : Tendsto (fun n => exc (val (x n).2 X) (val (x n).2 Y)) (hyperfilter ℕ) (𝓝 (exc (y X) (y Y))) :=
    Maass.tendsto_exc_ultralimit (𝒰 := hyperfilter ℕ) (X := fun n => point (x n).2 X) (Y := fun n => point (x n).2 Y)
  clear_value y
  have drop := le_of_tendsto' (lim X Y) fun n => not_lt.1 (bad n)
  have keep {ι : Type} [Finite ι] {X Y : L.Sub ι} (a : Θ.field X) (b : Θ.field Y) : exc X Y ≤ exc (y X) (y Y) := le_of_forall_pos_le_add fun ε e => by
    suffices ∀ᶠ x in Q.large, exc X Y ≤ exc (val x.2 X) (val x.2 Y) + ε from
      ge_of_tendsto ((lim X Y).add_const ε) ((t.mono_left Nat.hyperfilter_le_atTop).eventually this :)
    exact eventually_inf_principal.2 <| (tendsto_comap.eventually ((eventually_place a b e).and (OneOrbit.moved (Q := Q)))).mono
      fun x h u => by
        have := h.1 x.2 (h.2 _ u) (OneOrbit.period u) 0
        rwa [Θ.tr_zero a, Θ.tr_zero b] at this
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := h
  obtain ⟨Ω, _, _, j, τ, k⟩ := (E.facts (rich Θ.constants_le)).extend <| (y.restrict E.le).toPartialFieldEmb fun _ _ X Y a b => by
    have := keep a b; rwa [exc, exc, y.rk_eq (E.le b), sub_le_sub_iff_right] at this
  obtain ⟨g, k⟩ := E.action.conjugate τ.toSitedFieldEmbedding.toPoint (y.push j).toPoint fun _ _ X m => (k (E.fixed_action.le m)).symm
  obtain ⟨X, rfl⟩ := P.exists_incl a
  obtain ⟨Y, rfl⟩ := P.exists_incl b
  have : exc (y (P.incl X)) (y (P.incl Y)) = exc (P.incl X) (P.incl Y) := by
    simpa [τ.exc_apply_apply (E.mem g a) (E.mem g b), (E g).exc_apply_apply a b] using congrArg₂ exc (k X) (k Y)
  linarith

theorem large_le_hugeFor (h : IsGaloisExt Θ.field P) : Q.large ≤ Q.hugeFor P := by
  refine le_inf le_rfl <| le_iInf₂ fun n X => le_iInf₂ fun Y θ => le_iInf fun ⟨a, b, p⟩ => tendsto_iff_comap.1 <| tendsto_order.2
    ⟨fun r l => ?_, fun r l => .of_forall fun _ => (reductionRankModulo_le_excess ..).trans_lt l⟩
  filter_upwards [Q.eventually_excess_val h a b (sub_pos.2 l), mem_inf_of_right (mem_principal_self _)] with x k u
  linarith [Q.excess_val_le_reductionRankModulo X Y u p]

instance : Q.Taylor where
  most m := most_iff.2 (most_le_likely (Q.likely_le_huge m))
  large_le := Q.large_le_hugeFor
  tendsto k a b := tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun y m => Tendsto.mono_left
    (((((a.continuousAt_taylor b m.1 y.2).tendsto.comp tendsto_snd).prodMk_nhds (a.tendsto_taylor_prod b m.1 y.2))).mono_right (nhds_le_uniformity _))
    (prod_mono le_rfl nhdsWithin_le_nhds)
  continuous a b y m := (a.continuousAt_taylor b m.1 y.2).continuousWithinAt
  deep ξ a b := a.taylor_deep b ξ
  value ξ _ a := ⟨a.value_mem ξ, (a.value_eq (a.tendsto_taylorDist ξ)).2⟩

end RankTwoForms.Square
