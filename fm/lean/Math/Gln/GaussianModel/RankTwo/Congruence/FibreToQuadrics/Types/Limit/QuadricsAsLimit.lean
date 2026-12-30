import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.Limit.TubePointLaw
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.Limit.DirectSumProportions
import Gln.GaussianModel.RankTwo.Descent.Modules.FibreRelationLaw
import Gln.GaussianModel.RankTwo.Points.Values.LangtonTheorem

noncomputable section
namespace RankTwoForms.Congruence.Tubes
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent ValuedField Filter Topology MeasureTheory Lin.Sub RankTwoForms.Congruence.Limit

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {R : S.Realises Y} {P : Arithmetic.Path W} {Q : Type} (𝒯 : Tubes P.toFar Y.toRules Q) (B : P.Chosen R (Canonical R)) (V : ValuedProd P.𝒰 𝒯.K fun _ => 1)

theorem allSteady {α : Type} [Finite α] (p : α → _) (m) : P.w.SteadyUnderRelations fun z => blockOf (fun m => 𝒯.emb V (P.value Y.toRules z m)) p m := by
  have σ : P.w.IsSigma Measurable := ⟨fun _ => measurable_const, .add, fun c h => h.const_mul c,
    fun m b t => ⟨measurable_of_tendsto_metrizable m (tendsto_pi_nhds.2 t), P.isLimit_w.tendsto_apply m b t⟩⟩
  refine σ.allSteady fun C φ θ q => ?_
  obtain ⟨C, _, rfl⟩ := V.exists_lim C
  have := 𝒯.tendsto_test V p m φ C q
  exact Loeb.measurable_lim (𝒰 := P.𝒰) (fun i z => ValuedField.test θ φ ((blockOf (𝒯.valueAt i (far (P.p i) z)) p m).prod (C i))) fun _ => this _

theorem steady : (B.Q.map (𝒯.scales V)).Steady B.Q.w := by
  obtain ⟨f, good, rfl⟩ := exists_chosen B
  intro α _ p m
  have := 𝒯.allSteady V p fun a => (m a).mirror * .ofLegs (.exp P.ξ) 1
  dsimp only [blockOf, Symmetry.act_member, Symmetry.mirror_member] at this ⊢
  exact this

structure IsLimit (𝒱 : Valued S ((𝒯.emb V).comp B.f) P.𝒰 𝒯.K 𝒯.w) : Prop where
  filter : 𝒱.l = depths P.𝒰 atTop fun _ => 1
  point : 𝒱.point = V.point
  law {U} : MeasurableSet U → 𝒱.HasLaw (.id _) (𝒯.part · U) (B.Q.map (𝒯.scales V)).toSample (B.Q.w.restrict (B.Q.plane ⁻¹' U))
  near (m) {θ} : 0 < θ → Tendsto (fun i => 𝒯.w i fun z => distMod θ (𝒱.value i z m) (𝒯.mirrored i P.ξ z m)) P.𝒰 (𝓝 0)

theorem exists_isLimit : ∃ 𝒱, 𝒯.IsLimit B V 𝒱 := by
  have gen := (B.Q.map (𝒯.scales V)).generic
  obtain ⟨f, good, rfl⟩ := exists_chosen B
  let π (m : Member) := m.mirror * .ofLegs (.exp P.ξ) 1
  refine ⟨⟨_, tendsto_snd_depths, depths_pos (eventually_gt_atTop 0) (by simp), V.point, V.surjective, fun m X _ => tendsto_deep V m X,
    fun i z m => 𝒯.valueAt i ⟨z.1, (P.p i).leg, 1, 0⟩ (π m), fun _ _ _ => R.sites_eq ▸ 𝒯.on_valueAt .., fun _ _ _ => ((𝒯.world _).rk_eq _).trans (Y.rk_val _),
    fun p g C _ => ?_⟩, rfl, rfl, fun u α ι κ _ _ _ p g m C _ D e θ q => ?_, fun m _ q => 𝒯.honest _ q⟩
  swap
  · obtain rfl : V.lim C = D := e
    exact 𝒯.tendsto_part u (fun i x => ValuedField.test θ m ((blockOf (𝒯.valueAt i x) p (π ∘ g)).prod (C i)))
      (fun x => ValuedField.test θ m ((blockOf (fun m => 𝒯.emb V (x m)) p (π ∘ g)).prod (V.lim C))) (by simp only [test_eq_rk _ _ q]; fun_prop)
      (𝒯.tendsto_test V p (π ∘ g) m C q)
  set Z := ((chosen P good).Q.map (𝒯.scales V)).toSample
  have val := Tracks.sigma fun a => (Z.values_member P.w (g a)).copy (p a)
  set c := exc (Fun.const V.K (V.point (ulim P.𝒰 C))) _
  refine tendsto_depths (v := fun θ => P.w fun z => |excMod θ (V.lim C) (blockOf (Z.value z) p g) - c|) ((eventually_gt_atTop 0).mono fun θ q => ?_) ?_
  · simpa only [mul_one, part, Set.preimage_univ, Weight.restrict_univ, blockOf, Z, π, Function.comp, Symmetry.act_member, Symmetry.mirror_member] using
      𝒯.tendsto_part .univ (fun i x => |excMod θ (C i) (blockOf (𝒯.valueAt i x) p (π ∘ g)) - c|)
      (fun x => |excMod θ (V.lim C) (blockOf (fun m => 𝒯.emb V (x m)) p (π ∘ g)) - c|) (by simp only [excMod_eq_excess _ _ q]; fun_prop) fun z => by
        simpa only [mul_one, lim_block] using ((V.tendsto_excMod_lim (by simp) C (fun i => blockOf (𝒯.valueAt i (z i)) p (π ∘ g)) q).sub_const c).abs
  have zero : (P.w fun z => |exc (V.lim C) (blockOf (Z.value z) p g) - c|) = 0 := (tendsto_ae_iff (by fun_prop)).1 (gen.type.tendsto_excess (Z.values_const _ _) val)
  refine squeeze_zero' (.of_forall fun _ => P.w.nonneg fun _ => abs_nonneg _) ((eventually_gt_atTop 0).mono fun θ q => ?_) (gen.tendsto_loss (Z.values_const _ (V.lim C)) val)
  refine le_of_le_of_eq (P.w.mono' (by fun_prop) (by fun_prop) fun z => (abs_sub_le _ (exc (V.lim C) (blockOf (Z.value z) p g)) _).trans_eq
    (congrArg (· + _) ((abs_sub_comm ..).trans (abs_of_nonneg (sub_nonneg.2 (reducedExcess_le_excess _ _ q)))))) ?_
  rw [P.w.map_add, zero, add_zero]

end RankTwoForms.Congruence.Tubes
