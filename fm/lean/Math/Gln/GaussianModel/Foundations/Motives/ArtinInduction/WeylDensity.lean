import Gln.GaussianModel.Foundations.CompactLieGroups.LieAlgebra
import Gln.GaussianModel.Foundations.Motives.ArtinInduction.FreudenthalIdentity
import Gln.GaussianModel.Foundations.Motives.ArtinInduction.GeometricProgressions

noncomputable section
namespace GaussianFoundations.Motives.Induction
open GaussianFoundations.Lie Set Filter Topology TopologicalSpace
open scoped InnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (g : G) {x : G}

def cartan : Subgroup G := (Subgroup.zpowers g).topologicalClosure

theorem mem_cartan : g ∈ cartan g := subset_closure (Subgroup.mem_zpowers g)

variable [CompactSpace G] [T2Space G] [IsLie G]

theorem metrizable : MetrizableSpace G := Alg.isEmbedding_rep.metrizableSpace

def fixed : Submodule ℝ (Alg G) := (Ad g).toLinearMap.eqLocus .id

theorem mem_fixed {g : G} {X} : X ∈ fixed g ↔ Ad g X = X := Iff.rfl

def Generic : Prop := ∀ X ∈ fixed g, Exp X ∈ cartan g

theorem dense_generic : Dense {g : G | Generic g} := by
  have := metrizable (G := G)
  have o (U) (m : U ∈ countableBasis G) : IsOpen (⋃ k : ℕ, (· ^ k) ⁻¹' U) :=
    isOpen_iUnion fun k => (isOpen_of_mem_countableBasis m).preimage (continuous_pow k)
  refine dense_of_mem_residual (((eventually_countable_ball (countable_countableBasis G)).2 fun U m =>
    residual_of_dense_open (o U m).isLocallyClosed.isOpen_coborder dense_coborder).mono fun g h X e => ?_)
  refine (isBasis_countableBasis G).mem_closure_iff.2 fun U m x => ?_
  have t : Tendsto (fun k : ℕ => g * Exp ((k : ℝ)⁻¹ • X)) atTop (𝓝 g) :=
    ((by fun_prop : Continuous fun t : ℝ => g * Exp (t • X)).tendsto' 0 g (by simp)).comp tendsto_inv_atTop_nhds_zero_nat
  have f : ∃ᶠ k : ℕ in atTop, g ^ k * Exp X ∈ U := (mapClusterPt_one_atTop_pow g).frequently
    (((isOpen_of_mem_countableBasis m).preimage (continuous_mul_const (Exp X))).mem_nhds (by simpa))
  obtain ⟨k, l⟩ := mem_iUnion.1 <| coborder_inter_closure.subset ⟨h U m, mem_closure_of_frequently_of_tendsto
    ((f.and_eventually (eventually_ne_atTop 0)).mono fun k ⟨a, n⟩ => mem_iUnion.2 ⟨k, by
      rwa [mem_preimage, (Ad_eq_iff.1 e _).mul_pow, ← Exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by simpa)]⟩) t⟩
  exact ⟨_, l, Subgroup.npow_mem_zpowers g k⟩

variable {g} in
theorem commute_of_mem {y : G} (m : x ∈ cartan g) (c : Commute g y) : Commute x y :=
  closure_minimal (t := {x | x * y = y * x}) (range_subset_iff.2 c.zpow_left) (isClosed_eq (by fun_prop) (by fun_prop)) m

variable {g} in
theorem Ad_fixed (m : x ∈ cartan g) (X) (h : X ∈ fixed g) : Ad x X = X := Ad_eq_iff.2 fun t => commute_of_mem m (Ad_eq_iff.1 h t)

def across (x : G) : Alg G →L[ℝ] Alg G := Ad x * (1 - (fixed g).starProjection)

def density (x : G) : ℝ := (1 - across g x).det

@[fun_prop] theorem continuous_across : Continuous (across g) := continuous_Ad.mul continuous_const

@[fun_prop] theorem continuous_density : Continuous (density g) := ContinuousLinearMap.continuous_det.comp (by fun_prop)

theorem density_nonneg (x) : 0 ≤ density g x := det_one_sub_nonneg _ fun X => (norm_Ad ..).trans_le <| by
  simpa using (fixed g)ᗮ.norm_starProjection_apply_le X

variable {g} in
theorem across_apply (m : x ∈ cartan g) (X) : across g x X = Ad x X - (fixed g).starProjection X := by
  simp [across, Ad_fixed m]

theorem proj_Ad (X) : (fixed g).starProjection (Ad g X) = (fixed g).starProjection X := by
  simp only [(stdOrthonormalBasis ℝ (fixed g)).starProjection_eq_sum_rankOne, FunLike.coe_sum, Finset.sum_apply,
    InnerProductSpace.rankOne_apply, ← inner_Ad g _ X, Ad_fixed (mem_cartan g) _ (SetLike.coe_mem _)]

theorem proj_across (X) : (fixed g).starProjection (across g g X) = 0 := by
  rw [across_apply (mem_cartan g), map_sub, proj_Ad, Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem ..), sub_self]

theorem density_pos : 0 < density g g := (density_nonneg g g).lt_of_ne' <| det_ne_zero fun X e => by
  have e : across g g X = X := (sub_eq_zero.1 e).symm
  have p := e ▸ proj_across g X
  rw [across_apply (mem_cartan g), p, sub_zero] at e
  rwa [Submodule.starProjection_eq_self_iff.2 (mem_fixed.2 e)] at p

theorem density_mem : (fun k => (density g (g ^ (k + 1)) : ℂ)) ∈ sums := by
  have pow (k : ℕ) : across g (g ^ (k + 1)) = across g g ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k h =>
      rw [pow_succ (across g g), ← h, pow_succ]
      ext X : 1
      change Ad _ _ = Ad _ (across g g X - (fixed g).starProjection (across g g X))
      rw [proj_across, sub_zero, Ad_mul]; rfl
  convert det_mem (Complex.ofRealHom.mapMatrix (mat (across g g))) with k
  rw [density, det_mat, ← Complex.ofRealHom_eq_coe, RingHom.map_det, pow]
  simp only [map_sub, map_one, map_pow]

theorem inner_ad (H X Y : Alg G) : ⟪diff Ad H X, Y⟫_ℝ = -⟪X, diff Ad H Y⟫_ℝ := by
  rw [diff_Ad_apply, diff_Ad_apply, ← inner_lie, ← lie_skew, inner_neg_left]

theorem hasDerivAt_density (H : Alg G) (x : G) :
    HasDerivAt (fun t : ℝ => density g (Exp (t • H) * x)) (-detFDeriv (1 - across g x) (diff Ad H)) 0 := by
  convert hasDerivAt_det (((hasDerivAt_diff continuous_Ad H).mul_const (across g x)).const_sub 1) using 1
  · simp only [density, across, map_mul, mul_assoc]
  have := detDeriv_mul (1 - across g x) (diff Ad H)
  simp only [inner_self_eq_zero_of_skew (inner_ad H), Finset.sum_const_zero, mul_zero, mul_sub, mul_one, map_sub, sub_eq_zero] at this
  simpa using this

end GaussianFoundations.Motives.Induction
