import Gln.GaussianModel.SteinbergRankThree.Picard.HilbertTorsionLimits
import Gln.GaussianModel.SteinbergRankThree.Picard.MatchingNumbers
import Gln.GaussianModel.SteinbergRankThree.Picard.MultiplicityBound
import Gln.GaussianModel.SteinbergRankThree.Picard.BaseChange
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.RescalingLimit
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Relations.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Main

namespace SteinbergRankThree.Picard
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Descent Filter Topology

variable [Datum] {σ : Scale} {K k : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒰 : Ultrafilter ℕ}

theorem RescaledFrameLimit.hasCycles {A : Base 𝔾} (τ : RescaledFrameLimit K 𝒰 A.v) {j} (adic : AdicOver 𝒰 j) (eq : τ.j = A.const.comp j) : HasCycles A := fun r y z pos true => by
  have := τ.torsionFree; have := NeZero.of_pos pos
  replace true : ∀ i, A.IsTrue (Sum.elim y z i) := Sum.forall.2 (forall_and.1 true)
  obtain ⟨𝒱, R, R₀, thin, lim, modules, numbers⟩ := (τ.windows _).exists_limits τ.limitLeafFamily τ.leafy τ.hasRules (true · |>.prim) (true · |>.nef)
  obtain ⟨P, h⟩ := Eventually.choice <| (modules.and (thin ((τ.thin_light 1).and
    ((tendsto_peak_thin.const_mul τ.S₀.bound).eventually_le_const (u := 1) (by simp))))).mono fun β ⟨h, light, fits⟩ =>
      Classical.skolem.1 fun s => ((h s).choose_spec.isModule adic eq A.const_eq light fits).exists_size
  replace lim (s a v) := lim s _ (Frac.broad_pure a v)
  choose Q _ t using fun s v a => exists_tendsto_Icc (P · s v a) _ <|
    (h.and ((lim s a v.toPNat').eventually_le_const (lt_add_one _))).mono fun β k => Set.Icc_subset_Icc_right k.2 ((k.1 s).2 v a).1
  obtain ⟨c, n, narrow⟩ := exists_narrows (Q := Q) numbers fun e θ w => (τ.excess_near e θ w).mono fun v near s =>
    tendsto_nhds_unique_of_eventuallyEq (l := (𝒱 : Filter _)) (f := (P · s v _)) (t ..) (lim ..) <| by
      filter_upwards [h, modules] with β h m
      replace h := ((h s).2 v (edgeLine e θ w)).2
      rw [PNat.coe_toPNat'] at h
      refine h fun ξ ε p => ?_
      obtain ⟨C, l⟩ := (m s).choose_spec.le_add
      obtain ⟨δ, p, small⟩ := exists_pos_mul_lt p (C * ∏ i, (τ.windows _).width (.pure (edgeLine e θ w) v) i ^ 2)
      filter_upwards [near ξ δ p, eventually_degree_le ξ] with N k d
      exact (l _ _ δ (k.mono fun D k => .of_forall fun s => ⟨(τ.frame_eq D s (Frac.near_below d ..)).symm, k s⟩)).trans (by linarith)
  obtain ⟨χ, top, numbers, vertical⟩ := exists_numbers (fun s => .of_tendsto (h.mono fun _ h => (h s).1) (t s)) _ narrow
  exact ⟨c, n, χ, ⟨Relations.bounded top.isLocal, vertical _ _⟩, numbers⟩

variable [Tensor k] [Complete k] [IsRich k] {Z : GaussianFoundations.Flow} {W : Weil Z} {ρ : Action Z k} {𝓜 : Model W ρ} {ξ : SitedFieldEmbedding k K} {𝓗 : Type*}
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {v : 𝔾 → 𝓗}

theorem _root_.SteinbergRankThree.Descent.Base.LaminationFrames.bounded (L : 𝓜.base.LaminationFrames ξ) {B : 𝓜.base.Over} (adic : B.Adic ξ) {S : Smoothing} (e : S.IsEigen v) {s : ℕ → ℝ}
    (top : Tendsto s 𝒰 atTop) : (𝓜.base.kind v).Bounded (𝓜.base.extend (SitedFieldEmbedding.ulim 𝒰 fun n => B.base.comp (ρ (Z.real (s n))))) :=
  e.exists_bound.imp fun _ h C f flat => h C.toBase fun r y z pos t => by
    obtain ⟨A, τ, j, φ, adic, eq, true, dot⟩ := L.exists_rescaling_limit_map adic top f flat
    simpa only [dot _ _ _ (t _).1 (t _).2] using τ.hasCycles adic eq r (φ <| y ·) (φ <| z ·) pos fun i => (t i).imp (true _) (true _)

end SteinbergRankThree.Picard
