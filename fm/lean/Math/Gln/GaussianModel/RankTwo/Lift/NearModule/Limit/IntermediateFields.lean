import Gln.GaussianModel.RankTwo.Points.Values.Basic
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Reduction
import Gln.GaussianModel.RankTwo.Points.Values.Symmetry

noncomputable section
namespace RankTwoForms.Points.Sample
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Stable

variable {Ω k k₁ k₂ : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [Tensor k₁] [Tensor k₂] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k}
  {f₁ : SitedFieldEmbedding S.const.lin k₁} {f₂ : SitedFieldEmbedding S.const.lin k₂} (Q : Sample S f) (w : Weight Q.P)
set_option linter.unusedSectionVars false

abbrev push (x : Galois.Point k k₁) (f₁ : SitedFieldEmbedding S.const.lin k₁) : Sample S f₁ :=
  ⟨Q.P, fun z m => x (Q.value z m), fun _ _ => x.on (Q.on_value ..), fun _ _ => (x.rk_eq _).trans (Q.rk_value ..)⟩

abbrev HasType : Prop := TendsToType w.ae (fun _ => (Fun.const k).invOn) Q.value fun m => fnOver S f (S.member m)

def meanRank (t : Test) : ℝ := w.pow t.n fun z => rk ((Q.block t z).map t.mat)

theorem meanRank_eq (t) : Q.meanRank w t = (w.map Q.pt).pow t.n (testRank f t) := by rw [pow_map]; rfl

theorem block_push {x : Galois.Point k k₁} (h : ∀ X : S.const.lin.Sub Unit, x (f X) = f₁ X) (t z) : (Q.push x f₁).block t z = x (Q.block t z) := by
  simp only [blockOf, Lax.map_sigma, x.map_perm]
  refine congrArg Lin.Sub.sigma (funext fun a => ?_); dsimp only; cases (t.x a).1 <;> simp [h]

variable {Q w} [w.IsMean]

theorem HasType.meanRank (h : Q.HasType w) (t) : Q.meanRank w t = t.generic S := by
  rw [meanRank_eq, (Q.generic_iff.2 h).pow_eq (isJoint_testRank f t), limitMean_pow_testRank]

theorem HasType.isContinuous (h : Q.HasType w) : Q.IsContinuous w := fun m ε e =>
  (Metric.tendsto_nhds.1 (((fnEmb S f).continuous.comp S.continuous_member).tendsto m) ε e).mono fun u l =>
    (h.tendsto_dist (.gen u) (.gen m)).eventually_le_const l

theorem hasType_push [Complete k₂] {x : Galois.Point k k₁} {y : Galois.Point k k₂} (c : Q.IsContinuous w)
    (hx : ∀ X : S.const.lin.Sub Unit, x (f X) = f₁ X) (hy : ∀ X : S.const.lin.Sub Unit, y (f X) = f₂ X)
    (l : ∀ {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) X, rk ((x X).map m) ≤ rk ((y X).map m))
    (le : ∀ t ∈ countableTests S, t.n = 1 → Q.meanRank w t ≤ t.generic S) (ge : ∀ t ∈ countableTests S, t.generic S ≤ (Q.push x f₁).meanRank w t) :
    (Q.push y f₂).HasType w := by
  refine (generic_iff _).1 (generic_map_of_tests (Q.push y f₂) (fun m ε e => (c m ε e).mono fun _ h => h.mono fun _ => (y.dist_le ..).trans)
    (fun t m o => le_trans ?_ (le t m o)) fun t m _ => (ge t m).trans ?_) <;> refine Weight.mono _ fun z => ?_
  · grw [Q.block_push hy, y.map_le, y.rk_eq]
  · rw [Q.block_push hx, Q.block_push hy]; exact l ..

theorem IsGeneric.le_meanRank [ValuedField k] {Q' : Sample S f} {v} (g : Q'.IsGeneric v) (t : Test)
    (h : ∀ (n : ℕ) C, (v fun z => exc C (redMod (n + 1) (blockOf (Q'.value z) t.p fun a => (t.x a).2))) =
      w fun z => exc C (redMod (n + 1) (blockOf (Q.value z) t.p fun a => (t.x a).2))) : t.generic S ≤ Q.meanRank w t := by
  rw [meanRank_eq, ← limitMean_pow_testRank f]
  refine (Below.trans (below_limitMean_block f _ _) fun C => ?_).mean_le (isJoint_testRank f t)
  have l : _ ≤ w fun z => exc C (blockOf (Q.value z) t.p fun a => (t.x a).2) :=
    le_of_tendsto' ((g.tendsto_excMod (Q'.values_const v C) (Tracks.sigma fun a => (Q'.values_member v (t.x a).2).copy (t.p a))).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)) fun n => by
    simp only [Function.comp, excMod_eq_excess _ _ n.cast_add_one_pos]
    exact (h n _).trans_le (w.mono fun z => (redMod _).excess_spec_le ..)
  rw [limitMean_excess_block]
  simp only [excess_eq_rank_sub_rank_inf₂, Weight.map_apply, Weight.map_sub] at l ⊢
  have := Fintype.ofFinite t.α
  simp [inf_comm, blockOf, Q.rk_value, fnOver] at l ⊢
  linarith

end RankTwoForms.Points.Sample
