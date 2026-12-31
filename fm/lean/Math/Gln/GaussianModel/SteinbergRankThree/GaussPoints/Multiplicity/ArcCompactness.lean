import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.Basic
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} {α : Type*} {ι κ : Type} [Finite ι] [Finite κ] {θ : ℝ}

theorem Arc.test_const (w : B.Arc) (f : Mat ι κ) (X : B.κ.Sub ι) (p : 0 < θ) : test θ f (w.j X) = rk (X.map f) := by
  refine le_antisymm ((test_le_rk_map _ _ p).trans ?_) (le_trans ?_ (rk_map_red_le_test _ _ p))
  · rw [← w.j.map_map, w.j.rk_eq]
  · exact (w.centre.j.rk_eq _).ge.trans (congrArg rk (w.centre.j.map_map f X)).le

theorem exists_tendsto_arc_of_unbounded {I : Type} (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (w : I → B.Arc) {c : I → ℝ} (p : ∀ i, 0 < c i) :
    ∃ w₀ : B.Arc, ∀ (A : F.Sub Unit) (Y), ∀ θ > 0,
      Tendsto (fun i => excMod (θ * c i) ((w i).j Y) ((w i).x A)) 𝒰 (𝓝 (excMod θ (w₀.j Y) (w₀.x A))) := by
  obtain ⟨V, -⟩ := exists_valuedProd 𝒰 (fun i => (w i).κ) (.of_forall p)
  have hx (ι) [Finite ι] (X : F.Sub ι) : HasLim fun i => (w i).x X := .point (X := fun _ => X) fun i => (w i).x
  have hj (ι) [Finite ι] (Y : B.κ.Sub ι) : HasLim fun i => (w i).j Y := .point (X := fun _ => Y) fun i => (w i).j.toPoint
  let z := V.point.comp (SitedFieldEmbedding.ulim 𝒰 fun i => (w i).j).toPoint
  have le {ι : Type} [Finite ι] (X Y : B.κ.Sub ι) : rk (X ⊔ Y) ≤ rk (red (z X) ⊔ red (z Y)) := by
    rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod, ← Lax.map_prod]
    exact ge_of_tendsto (tendsto_test_zero _ _) (eventually_mem_nhdsWithin.mono fun _ q =>
      ge_of_tendsto' (V.tendsto_test _ (fun i => (w i).j (X.prod Y)) q) fun i => ((w i).test_const _ _ (mul_pos q (p i))).ge)
  let ζ : B.Pt :=
    { κ := V.K, j := z.toSitedFieldEmbedding fun _ _ X Y => (le X Y).trans ((rk_mono (red.sup_le ..)).trans (red.rk_eq _).le)
      x := V.point.comp (.ulim 𝒰 fun i => (w i).x), const m := congrArg V.lim (funext fun i => (w i).const m) }
  refine ⟨@Arc.mk _ _ _ B ζ V.valued fun X Y => ?_, fun A Y θ q => V.tendsto_excMod_lim (.of_forall p) (fun i => (w i).j Y) (fun i => (w i).x A) q⟩
  change ValuedField.red (z (X ⊔ Y)) = red (z X) ⊔ red (z Y)
  exact (eq_of_le_of_rk_le (sup_le (red.mono (z.mono le_sup_left)) (red.mono (z.mono le_sup_right))) (by simpa using le X Y)).symm

theorem exists_tendsto_arc_scaled (𝒰 : Ultrafilter α) (w : α → B.Arc) {c : α → ℝ} (p : ∀ i, 0 < c i) : ∃ w₀ : B.Arc, ∀ (A : F.Sub Unit) (Y), ∀ θ > 0,
    Tendsto (fun i => excMod (θ * c i) ((w i).j Y) ((w i).x A)) 𝒰 (𝓝 (excMod θ (w₀.j Y) (w₀.x A))) := by
  let f (i) (A : F.Sub Unit) (Y) (θ : ℝ) := excMod (θ * c i) ((w i).j Y) ((w i).x A)
  obtain ⟨𝒱, le⟩ := Ultrafilter.exists_le ((𝒰.map (Set.rangeFactorization f)).toFilter ×ˢ (atTop : Filter ℕ))
  have : Unbounded (𝒱 : Filter (Set.range f × ℕ)) := ⟨_, tendsto_snd.mono_left le⟩
  obtain ⟨w₀, h⟩ := exists_tendsto_arc_of_unbounded 𝒱 (fun i => w (Set.rangeSplitting f i.1)) fun i => p (Set.rangeSplitting f i.1)
  refine ⟨w₀, fun A Y θ q => ?_⟩
  have : Tendsto (fun i : Set.range f => i.1 A Y θ) (𝒱.map Prod.fst) _ :=
    tendsto_map'_iff.2 ((h A Y θ q).congr fun i => congr($(Set.apply_rangeSplitting f i.1) A Y θ))
  rw [show 𝒱.map Prod.fst = 𝒰.map (Set.rangeFactorization f) from Ultrafilter.coe_le_coe.1 (tendsto_fst.mono_left le)] at this
  exact this.comp tendsto_map

theorem exists_tendsto_arc (𝒰 : Ultrafilter α) (w : α → B.Arc) : ∃ w₀ : B.Arc, ∀ (A : F.Sub Unit) (Y), ∀ θ > 0,
    Tendsto (fun i => excMod θ ((w i).j Y) ((w i).x A)) 𝒰 (𝓝 (excMod θ (w₀.j Y) (w₀.x A))) := by
  simpa only [mul_one] using exists_tendsto_arc_scaled 𝒰 w (c := fun _ => 1) fun _ => one_pos

theorem Arc.exists_scaled (w : B.Arc) {c : ℝ} (p : 0 < c) :
    ∃ w₀ : B.Arc, ∀ (A : F.Sub Unit) (Y), ∀ θ > 0, excMod (θ * c) (w.j Y) (w.x A) = excMod θ (w₀.j Y) (w₀.x A) := by
  simpa only [tendsto_const_nhds_iff] using exists_tendsto_arc_scaled (pure ()) (fun _ => w) fun _ => p

end SteinbergRankThree.Gauss.Fibre
