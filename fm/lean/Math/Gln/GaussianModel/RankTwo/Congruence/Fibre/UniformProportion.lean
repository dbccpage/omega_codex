import Gln.GaussianModel.RankTwo.Congruence.Fibre.Generation
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ProportionsAndHulls
import Gln.GaussianModel.RankTwo.SecondReduction.Defs
import Gln.GaussianModel.RankTwo.Foundations.Weights.Inequalities

namespace RankTwoForms.Integers.Leaves
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Lin.Sub Planes Points ValuedField Filter Topology Congruence Leaf
variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {Φ : Far W} {𝓜 : Leaves S Y Φ} {O A X} (h : 𝓜.Has O A X) {𝒰 : Ultrafilter ℝ} {Z : 𝓜.E.Sub Unit}
include h

theorem ae_leafShare (u : (𝒰 : Filter ℝ) ≤ atTop) (Z) : (Rows.mean 𝒰 fun g => |X.leafShare (𝓜.down Z) g - Φ.gauss.share (red <| A ·) (𝓜.up Z)|) = 0 :=
  le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε e => (𝓜.share h Z ε e).mean_le u) (Weight.nonneg _ fun _ => abs_nonneg _)

theorem mean_leafShare_mul (u : (𝒰 : Filter ℝ) ≤ atTop) (Z) (f : Lattices.G → ℝ) (b : Bdd f := by fun_prop) :
    (Rows.mean 𝒰 fun g => X.leafShare (𝓜.down Z) g * f g) = Φ.gauss.share (red <| A ·) (𝓜.up Z) * Rows.mean 𝒰 f := by
  have ⟨C, c⟩ := b
  rw [← sub_eq_zero, ← Weight.const_mul, ← Weight.map_sub, ← abs_nonpos_iff]
  refine (Weight.abs_le _).trans (le_of_le_of_eq (Weight.mono _ (g := fun g => C * |X.leafShare (𝓜.down Z) g - Φ.gauss.share (red <| A ·) (𝓜.up Z)|) fun g => ?_) ?_)
  · rw [← sub_mul, abs_mul, mul_comm]; gcongr; exact c g
  · rw [Weight.const_mul, ae_leafShare h u, mul_zero]

theorem share_tubes {𝒱 : Ultrafilter Pt} (u : (𝒰 : Filter ℝ) ≤ atTop) (v : ↑𝒱 ≤ Leaf.generic) (Z) :
    ((Rows.mean 𝒰).prod (ultrafilterLimitMean 𝒱)).share (fun z => X.fn z.1 z.2) (𝓜.down Z) = Φ.gauss.share (red <| A ·) (𝓜.up Z) := by
  rw [Weight.share, Weight.prod_apply]
  simpa [ultrafilterLimitMean_eq ((X.tendsto_leafShare _ _).mono_left v)] using mean_leafShare_mul h u Z fun _ => 1

theorem var_share (o : On 𝓜.line.sitesᶜ Z) : Φ.gauss.var (fun z => exc (𝓜.up Z) (red (A z))) = 0 := by
  obtain ⟨U, l, c, o⟩ := On.exists_countable o
  obtain ⟨σ, fix, d⟩ := exists_copy 𝓜.line.countable (c.union X.countable) (c.union X.countable)
    ((Set.subset_compl_iff_disjoint_left.1 l).union_right X.disjoint)
  have sq {K : Lin} [Tensor K] {Z B : K.Sub Unit} (z : On U Z) (b : On X.sites B) : exc (Z ⊓ perm σ Z) (B ⊔ perm σ B) = exc Z B * exc Z B := by
    rw [excess_inf_sup_of_on_compl₂ (S := U ∪ X.sites) (On.inl z) (On.inr b) (On.mono (On.image (On.inl z) σ) d.subset_compl_left)
      (On.mono (On.image (On.inr b) σ) d.subset_compl_left), Emb.excess_hom_eq]
  have u := Ultrafilter.of_le (atTop : Filter ℝ)
  have v := Ultrafilter.of_le Leaf.generic
  have := share_tubes (𝓜.mul (d.mono Set.subset_union_right (Set.image_mono Set.subset_union_right)) h (𝓜.copy σ fix h)) u v (Z ⊓ perm σ Z)
  have e (z) : red (A z ⊔ perm σ (A z)) = red (A z) ⊔ perm σ (red (A z)) := by
    have a : On (U ∪ X.sites) (A z) := On.inr (𝓜.on_kernel h z)
    rw [red.map_sup_of_indep ⟨_, a, On.mono (On.image a σ) d.subset_compl_left⟩, red.map_perm]
  simp only [Weight.share, Weight.prod_apply, Marked.mul_fn, Marked.copy_fn, Hom.map_inf, SitedFieldEmbedding.map_perm, e, sq (𝓜.down.on o) (X.on_fn ..),
    sq (𝓜.up.on o) (red.on (𝓜.on_kernel h _)), ultrafilterLimitMean_eq (((X.tendsto_leafShare _ _).mul (X.tendsto_leafShare _ _)).mono_left v)] at this
  have one := mean_leafShare_mul h u Z fun _ => 1
  simp only [mul_one] at one
  rw [mean_leafShare_mul h u Z (X.leafShare (𝓜.down Z)), one] at this
  simp [Weight.var_eq, pow_two, ← this, Weight.share]

theorem uniform : Fibre.Uniform 𝓜.up Φ.gauss (red <| A ·) 𝓜.line.sites where
  countable := 𝓜.line.countable
  off z := red.on (On.mono (𝓜.on_kernel h z) X.disjoint.subset_compl_left)
  const o := le_antisymm ((Weight.abs_sub_le_sqrt_var _ _).trans (by simp [var_share h o])) (Weight.nonneg _ fun _ => abs_nonneg _)
  swaps Z R g ε fix e := by
    obtain ⟨Θ, p, a, b⟩ := 𝓜.swaps (𝓜.copy g fix h) (perm g (Z.prod R)) g⁻¹ ε e
    exact ⟨Θ, p, by simpa [← turnEmb_apply p] using a, by simpa using b⟩

end RankTwoForms.Integers.Leaves
