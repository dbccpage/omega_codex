import Gln.Reciprocity.FontaineMazur.BaseCurve.GaussianStairs.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Opposite

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

variable {Λ : DepthSpace} {W W' : Bundle Λ} [W.IsNeutral] {P : PrimeDepths Λ}

omit [W.IsNeutral] in
theorem isOpposite_dual (d : Dual W W') {x y : RealFiltration W.Sub} (h : IsOpposite x y) :
    IsOpposite (d.filt x) (d.filt y) := by
  unfold IsOpposite at *
  rw [← d.filt_coneAdd, h, d.filt_zero]

def Stairs.opposite (S : Stairs W P) (d : Dual W W') : Stairs W' P where
  cone := d.filt '' S.cone
  isSubcone := by
    refine ⟨⟨0, S.isSubcone.zero_mem, d.filt_zero⟩, ?_, ?_⟩
    · rintro a _ ⟨x, hx, rfl⟩; exact ⟨_, S.isSubcone.smul_mem a x hx, d.filt_smul ..⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact ⟨_, S.isSubcone.coneAdd_mem x hx y hy, d.filt_coneAdd ..⟩
  isGaussian := by rintro _ ⟨x, hx, rfl⟩; exact d.isGaussian_filt (S.isGaussian x hx)
  stairs n a b := d.filt (S.stairs n a b)
  stairs_mem n a b := ⟨_, S.stairs_mem n a b, rfl⟩
  inner_stairs := by simp only [d.inner_filt]; exact S.inner_stairs
  exists_opposite h1 h2 h3 h4 h5 h6 := by
    obtain ⟨u, o, mem, opp, ht, h⟩ := S.exists_opposite h1 h2 h3 h4 h5 h6
    exact ⟨u, _, ⟨o, mem, rfl⟩, isOpposite_dual d opp, d.stepHtLE_filt ht, by simpa only [d.inner_filt] using h⟩
  stepHeightLE_stairs h1 h2 h3 h4 := d.stepHtLE_filt (S.stepHeightLE_stairs h1 h2 h3 h4)
  congruentMod_stairs h1 h2 h3 h4 h5 :=
    (d.congruentMod_filt (smul_nonneg (exp_pos _).le (P.nonneg _))).2 (S.congruentMod_stairs h1 h2 h3 h4 h5)
  pairing_stairs h1 h2 h3 h4 h5 := (d.pairing_filt (P.nonneg _) ..).trans_le (S.pairing_stairs h1 h2 h3 h4 h5)
  exists_vertical h1 h2 h3 := by
    obtain ⟨v, hv, v', hv', opp, ht, cong, h⟩ := S.exists_vertical h1 h2 h3
    exact ⟨_, ⟨v, hv, rfl⟩, _, ⟨v', hv', rfl⟩, isOpposite_dual d opp, d.stepHtLE_filt ht,
      fun a => (d.congruentMod_filt (smul_nonneg (exp_pos _).le (P.nonneg _))).2 (cong a),
      by simpa only [d.inner_filt] using h⟩

end FontaineMazurTheory.FirstCurve
