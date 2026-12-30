import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.FixedPointLaw
import Gln.GaussianModel.RankTwo.Heights.Sizes.ExplicitLegs

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Planes Points Filter Topology ValuedField Heights

theorem tendsto_inMean_of_ultra {P : ℕ → Type} {w : ∀ c, Weight (P c)} [∀ c, (w c).IsMean] {u : (Σ c, P c) → ℝ} {l}
    (h : ∀ 𝒱 : Ultrafilter ℕ, ↑𝒱 ≤ (atTop : Filter ℕ) → Tendsto u ((ultrafilterLimitMean 𝒱).bind fun c => (w c).map (Sigma.mk c)).ae l) :
    Tendsto u (Descent.inMean atTop w) l := tendsto_iff_eventually.2 fun q m => Descent.eventually_inMean.2 <| (tendsto_iff_ultrafilter ..).2 fun 𝒱 k => by
  have := (Weight.ae_iff _).1 ((h 𝒱 k).eventually m)
  simp only [Weight.prob_bind, Weight.prob_map] at this
  exact this ▸ tendsto_ultrafilterLimitMean 𝒱 _ (.of_mem fun _ => ⟨Weight.prob_nonneg .., Weight.prob_le_one ..⟩)

variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {j : SitedFieldEmbedding S.const.lin E}
  {𝒢 : Heights.Ground Q R j} {F : Far W} (ℬ : 𝒢.AtPrime F) {𝒩 : Net} {s 𝒜} (h : 𝒩.Serves S Y s 𝒜) (k : F ∈ s)
set_option linter.unusedSectionVars false

theorem emb_value (x m) : ℬ.emb 0 (𝒩.value S j x m) = F.limit.lim fun i => 𝒩.member Y (F.p i).leg x m := ℬ.good.embeds.value ..

include ℬ h k

theorem Net.Serves.generic : TendsToType 𝒩.most (fun _ => (Fun.const E).invOn) (𝒩.value S j) fun m => fn S j (S.member m) := by
  intro α _ p m C c
  rw [Net.most, h.filter]
  refine tendsto_inMean_of_ultra fun 𝒱 l => ?_
  let P : Sample S j := ⟨𝒩.P, 𝒩.value S j, fun _ => (Stable.fixedPt j _).on_value, fun _ => (Stable.fixedPt j _).rk_value⟩
  refine Sample.hasType_push (Q := P) (x := (ℬ.emb 0).toPoint) (y := (SitedFieldEmbedding.id E).toPoint) (f₁ := (ℬ.emb 0).comp j)
    (fun m ε e => (dist_member_le (Y := Y) m e).mono fun u d => .of_forall fun x => ?_) (fun _ => rfl) (fun _ => rfl) (fun m X => ?_)
    (fun T _ o => ?_) (fun T _ => ℬ.good.generic.le_meanRank T fun n X => ?_) p m C c
  · rw [← (ℬ.emb 0).dist_eq, emb_value, emb_value]; exact F.limit.dist_lim_le (.of_forall fun _ => d ..)
  · grw [Lax.map_le, Spec.rk_eq]; rfl
  · rw [Sample.meanRank, pow_of_one _ o]
    simp only [Weight.bind_apply, Weight.map_apply]
    refine (ultrafilterLimitMean_eq (((h.tendsto_rk o).mono_left l).congr fun c => Weight.congr _ fun i => ?_)).le
    let B := T.block (fun g m => S.const.toLin (S.value g m)) fun _ m => S.const.toLin (S.value (𝒩.point c i) m)
    have := (S.const.incl.rk_eq (B.map T.mat)).trans (j.rk_eq _).symm
    simpa only [Hom.map_map, B, Test.map_block, S.const.incl_toLin (S.const_value ..)] using this
  · simp only [Weight.bind_apply, Weight.map_apply]
    refine (ultrafilterLimitMean_eq (Tendsto.mono_left (Metric.tendsto_nhds.2 fun ε e => ?_) l)).symm
    filter_upwards [h.law (fun a => (T.x a).2) h.univ n.cast_add_one_pos (half_pos e)] with c d
    rw [dist_comm, Real.dist_eq]
    simpa [Net.above, P, emb_value] using (d F k T.p X).trans_lt (half_lt_self e)

theorem Net.Serves.isGenericEquidistributed_legs {γ} (g : (F.sample R ((ℬ.emb 0).comp j)).IsGeneric γ) (l : (0 : ℝ) < 1) {t : Finset (SubspacePairCondition Ω)} (u : ∀ q ∈ t, q.U ∈ 𝒜) :
    𝒩.IsGenericEquidistributed (ℬ.legs g l) t := ⟨h.filter.le, h.generic ℬ k, fun p m q n θ o ε e => h.filter ▸ (h.law m (u q n) o e).mono fun c d X => by
  have e x : ℬ.emb 0 (blockOf (𝒩.value S j x) p m) = blockOf (fun m => F.limit.lim fun i => 𝒩.member Y (F.p i).leg x m) p m := by simp [blockOf, emb_value]
  simp only [e]; exact d F k p X⟩

theorem Net.Serves.exists_values : ∃ a : Ω.Sub Unit → 𝒩.P → E.Sub Unit, ∀ A, On (zone 1 ∪ zone 3) A →
    𝒩.Values S j (fn S j A) (a A) ∧ ∀ x, On (zone 1 ∪ zone 3) (a A x) := by
  have main (A : Ω.Sub Unit) (o : On (zone 1 ∪ zone 3) A) : ∃ a, 𝒩.Values S j (fn S j A) a ∧ ∀ x, On (zone 1 ∪ zone 3) (a x) := by
    have (m : Member) : HasLim (𝒩.value S j · m) := .of_on S.countable fun _ => (Stable.fixedPt j _).on_value m
    obtain ⟨a, t⟩ := (h.generic ℬ k).exists_values (X := fn S j A) ((surface_field (S := S) (j := j)).le (fn_mem ..))
    exact (h.generic ℬ k).exists_values_on t ((countable_zone 1).union (countable_zone 3)) ((fn S j).on o)
  choose! a h using main
  exact ⟨a, h⟩

end RankTwoForms.Lift.Near
