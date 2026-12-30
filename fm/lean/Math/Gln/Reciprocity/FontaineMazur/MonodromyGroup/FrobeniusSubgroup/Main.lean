import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Lattice
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.Defs
import Gln.Reciprocity.FontaineMazur.BaseCurve.Limit
import Gln.Reciprocity.FontaineMazur.Extension.Defs
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.FrobeniusSubgroup.ClosedSubgroup
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.FrobeniusSubgroup.FaithfulAction
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frobenius.Main
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.RationalIntegral

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {X Y K : Type} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {𝔪 : Measure X} [IsProbabilityMeasure 𝔪] [𝔪.IsOpenPosMeasure] [MetricSpace Y]
  [Group K] [CompactGroup K] [MulAction K X] [ContinuousSMul K X] [IsIsometricSMul K X] {𝓜 : Filter (Set X → ℝ → G.Sub)}
  {V V' : Frobenius P K} {y : X → ℝ → G.Sub} {q 𝓠 : Filter ℕ}

theorem IsNormal.exists_isCover [IsThick 𝓠] [G.SplitPlaces] (base : G.HasBaseCurve P) (h : IsNormal P 𝓜 𝓠 𝔪 y) (x : X) :
    ∃ (K : Type) (_ : Group K) (_ : CompactGroup K) (V : Frobenius P K), V.IsCover G 𝓠 ∧
      ∃ z : K → ℝ → G.Sub, V.IsCoverFun z ∧ z 1 = y x := by
  obtain ⟨K, _, _, _, _, _, _, full⟩ := exists_isometryGroup X
  obtain ⟨V, moves, -⟩ := exists_frobenius (K := K) base continuous_dist dist_smul (by simp)
    (fun f h => full f (.of_dist_eq h)) h.moving h.relates
  obtain ⟨H, _, _, j, hj, W, near, dense⟩ := V.exists_restrict
  let _ := MulAction.compHom X j
  have : ContinuousSMul H X := MulAction.continuousSMul_compHom hj.continuous
  have : IsIsometricSMul H X := ⟨fun k => isometry_smul X (j k)⟩
  have : FaithfulSMul H X := ⟨fun h => hj.injective (eq_of_smul_eq_smul (α := X) h)⟩
  have moves : W.Moves atTop 𝓜 := .of_push hj (near.moves moves) fun _ _ => rfl
  have cover : W.IsCoverFun y := h.integrates.isCoverFun h.moving moves
    (LipschitzWith.uniformEquicontinuous _ 1 fun u => (h.isometry u).lipschitz) fun x => (h.algebraic x).tame
  have keeps := Frobenius.measurePreserving_of_dense dense fun _ => moves.measurePreserving_of_mem h.moving
  exact ⟨H, _, _, W, ⟨⟨‹_›, fun _ => cover.tendsto_one h.isometry h.algebraic, dense⟩, moves.exists_on_group h.moving keeps⟩,
    _, cover.orbit x, congrArg y (one_smul ..)⟩

end FontaineMazurTheory.Monodromy
