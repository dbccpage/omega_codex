import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.Defs
import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.RandomPoints
import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.LatticeLaws
import Gln.GaussianModel.RankTwo.Points.RandomPoints.HaarLaw
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Rescale

noncomputable section
namespace RankTwoForms.Congruence.Tubes
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Topology MeasureTheory Lin.Sub RankTwoForms.Congruence.Rows
open Lattices hiding move Lat

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {Y : Rules W} {Q α ι κ : Type} [Finite α] [Finite ι]
  [Finite κ] (𝒯 : Tubes F Y Q) {U : Set Lattices.Lat} {θ : ℝ}

theorem prob_neighbour (m : MeasurableSet U) (i) : (mean (𝒯.radii i)).prob (neighbour (F.p i) ⁻¹' U) = volume.real U :=
  (mean_neighbour (𝒯.passes.le i) (F.p i) (U.indicator 1) (measurable_const.indicator m) ((Bdd.const 1).indicator U)).trans (integral_indicator_one m)

theorem part_fst (i) (f : G → ℝ) : (𝒯.part i U fun z => f z.1) = (mean (𝒯.radii i)).restrict (neighbour (F.p i) ⁻¹' U) f := by
  rw [Weight.restrict_apply, Weight.restrict_apply]
  exact Weight.congr (mean _) fun g => ultrafilterLimitMean_eq (tendsto_const_nhds (x := (neighbour (F.p i) ⁻¹' U).indicator f g))

theorem mass_part (m : MeasurableSet U) (i) : (𝒯.part i U).mass = volume.real U :=
  (𝒯.part_fst i 1).trans ((Weight.mass_restrict ..).trans (𝒯.prob_neighbour m i))

theorem ae_plane (m : MeasurableSet U) : ∀ᶠ g in (Weight.ulim F.𝒰 fun i => mean (𝒯.radii i)).ae,
    (∀ᶠ i in F.𝒰, neighbour (F.p i) (g i) ∈ U) → F.plane (F.ofBasis g) ∈ U := by
  refine (Weight.ae_iff _).2 <| (Weight.prob_nonneg ..).antisymm' <| le_of_forall_gt_imp_ge_of_dense fun ε e => ?_
  obtain ⟨K, s, c, lt⟩ := m.exists_isCompact_sdiff_lt (μ := volume) (by simp) (ENNReal.ofReal_pos.2 e).ne'
  refine le_trans (Weight.prob_mono _ fun g h => ?_) <| le_of_tendsto' (Weight.tendsto_prob_ulim_eventually F.𝒰 _ fun i g => neighbour (F.p i) g ∈ U \ K) fun i =>
    (𝒯.prob_neighbour (m.diff c.measurableSet) i).trans_le (ENNReal.toReal_le_of_le_ofReal e.le lt.le)
  obtain ⟨u, n⟩ := Classical.not_imp.1 h
  refine u.and (Ultrafilter.eventually_not.2 fun k => n ?_)
  obtain ⟨a, m, t⟩ := c.ultrafilter_le_nhds' (F.𝒰.map fun i => neighbour (F.p i) (g i)) k
  exact s (Set.mem_of_eq_of_mem (Tendsto.congr (fun i => (mk_fromLine (F.p i) (g i) 0).symm) t).limUnder_eq m)

theorem tendsto_part (m : MeasurableSet U) (f : F.I → Problem → ℝ) (Ψ : _ → ℝ) (b : Bdd Ψ)
    (t : ∀ z, Tendsto (fun i => f i (z i)) F.𝒰 (𝓝 (Ψ (F.member Y z)))) :
    Tendsto (fun i => 𝒯.part i U fun z => f i ⟨z.1, (F.p i).leg, 1, 0⟩) F.𝒰 (𝓝 (F.w.restrict (F.plane ⁻¹' U) fun z => Ψ (F.value Y z))) := by
  classical
  have l := Weight.isLimit_ultralimit F.𝒰 fun i => mean (𝒯.radii i)
  have law := (𝒯.passes.isRandom l).apply (fun x => if x.1 ∈ U then Ψ x.2 else 0)
    ((Loeb.measurable_lim (fun i z => f i (far (F.p i) z)) fun _ => t _).ite (F.measurable_plane m) measurable_const)
  convert l.tendsto (f := fun i g => if neighbour (F.p i) g ∈ U then f i ⟨g, (F.p i).leg, 1, 0⟩ else 0)
    (F := fun g => if ∀ᶠ i in F.𝒰, neighbour (F.p i) (g i) ∈ U then Ψ (F.value Y (F.ofBasis g)) else 0) fun g => ?_ using 2 with i
  · exact (𝒯.part_fst i fun g => f i ⟨g, _, 1, 0⟩).trans (Weight.restrict_apply ..)
  · refine (Weight.restrict_apply ..).trans (law.symm.trans (Weight.congr_ae (.ulim F.𝒰 fun i => mean (𝒯.radii i))
      (f := fun g => if F.plane (F.ofBasis g) ∈ U then Ψ (F.value Y (F.ofBasis g)) else 0) ?_))
    filter_upwards [𝒯.ae_plane m, 𝒯.ae_plane m.compl] with g h k
    exact if_congr ⟨fun u => by_contra fun n => k (Ultrafilter.eventually_not.2 n) u, h⟩ rfl rfl
  rw [F.value_fromLine]; split_ifs with h
  exacts [(t _).congr' (h.mono fun i h => by simp [h]), tendsto_const_nhds.congr' ((Ultrafilter.eventually_not.2 h).mono fun i h => by simp [h])]

variable (V : ValuedProd F.𝒰 𝒯.K fun _ => 1)

theorem exists_emb : ∃ σ : SitedFieldEmbedding F.K V.K, IsScalingEmbedding σ 1 ∧
    ∀ {ι : Type} [Finite ι] (X : F.I → L.Sub ι) [HasLim X], σ (F.limit.lim X) = V.lim fun i => 𝒯.world i (X i) := by
  let x := V.point.comp (.uprod F.𝒰 𝒯.world)
  have e {ι : Type} [Finite ι] (X : F.I → L.Sub ι) [HasLim X] : x (ulim F.𝒰 X) = V.lim fun i => 𝒯.world i (X i) := by simp [x, ValuedLimit.lim]
  have test {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X) {θ} (p : 0 < θ) : ValuedField.test θ f (x X) = ValuedField.test θ f (F.limit.point X) := by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    exact e X ▸ V.test_lim_eq ((F.limit.tendsto_test f X p).congr' (𝒯.test.mono fun i h => by simpa using (h θ p f _).symm)) p
  have rank {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X) : rk ((x X).map f) = rk ((F.limit.point X).map f) :=
    tendsto_nhds_unique_of_eventuallyEq (tendsto_test_atTop ..) (tendsto_test_atTop ..) ((eventually_gt_atTop 0).mono fun _ => test f X)
  obtain ⟨z, k⟩ := exists_point_factor F.limit.point x F.limit.surjective fun _ _ _ _ f X => (rank f X).le
  refine ⟨z.toSitedFieldEmbedding fun ι _ A B => ?_, ⟨one_pos, fun f X p => ?_⟩, fun X _ => (k _).trans (e X)⟩
  · obtain ⟨X, h⟩ := F.limit.surjective (A.prod B)
    rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← z.map_prod, ← h, k, rank]
  · obtain ⟨X, rfl⟩ := F.limit.surjective X
    simpa [k] using test f X p

def emb : SitedFieldEmbedding F.K V.K := (𝒯.exists_emb V).choose
theorem scales : IsScalingEmbedding (𝒯.emb V) 1 := (𝒯.exists_emb V).choose_spec.1
theorem emb_lim (X : F.I → L.Sub ι) [HasLim X] : 𝒯.emb V (F.limit.lim X) = V.lim fun i => 𝒯.world i (X i) := (𝒯.exists_emb V).choose_spec.2 X

abbrev valueAt (i) (P : Problem) (m : Member) : (𝒯.K i).Sub Unit := 𝒯.world i (Y.member P m)

theorem on_valueAt (i P m) : On Y.sites (𝒯.valueAt i P m) := (𝒯.world i).on (Y.on _)

variable (p : α → Equiv.Perm Site) (g : α → Member)

theorem lim_block (z : F.I → Problem) : (V.lim fun i => blockOf (𝒯.valueAt i (z i)) p g) = blockOf (fun m => 𝒯.emb V (F.member Y z m)) p g := by
  simp [blockOf, Far.member, emb_lim]

theorem tendsto_test (m : Mat _ κ) (C : ∀ i, (𝒯.K i).Sub ι) [HasLim C] (q : 0 < θ) (z : F.I → Problem) :
    Tendsto (fun i => ValuedField.test θ m ((blockOf (𝒯.valueAt i (z i)) p g).prod (C i))) F.𝒰
      (𝓝 (ValuedField.test θ m ((blockOf (fun m => 𝒯.emb V (F.member Y z m)) p g).prod (V.lim C)))) := by
  rw [← lim_block, ← V.lim_prod]
  simpa only [mul_one, ValuedLimit.lim] using V.tendsto_test m (fun i => (blockOf (𝒯.valueAt i (z i)) p g).prod (C i)) q

end RankTwoForms.Congruence.Tubes
