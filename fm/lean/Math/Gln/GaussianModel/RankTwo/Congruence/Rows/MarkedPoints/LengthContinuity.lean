import Gln.GaussianModel.RankTwo.Congruence.Rows.Defs
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SignedVolume

noncomputable section
namespace RankTwoForms.Congruence.Rows
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Lattices Filter Topology Finset

variable {K : Lin} [Tensor K] [ValuedField K] {Q : Type} {A I : G × Q → K.Sub Unit} {H : ℝ}

@[fun_prop] theorem continuous_clip (H) : Continuous (clip H) := by unfold clip; fun_prop

theorem abs_clip_le (h : 0 ≤ H) (x) : |clip H x| ≤ H := by grind [clip]

@[fun_prop] theorem bounded_clip₂ {P : Type*} (H) (f : P → ℝ) : Bdd fun z => clip H (f z) := ⟨|H|, fun _ => by grind [clip]⟩

namespace TubeContinuous
variable {𝒱 : Ultrafilter Q}

theorem const (X : K.Sub Unit) : TubeContinuous 𝒱 fun _ => X := fun _ _ e => by simp [e.le]

protected theorem sup (a : TubeContinuous 𝒱 A) (i : TubeContinuous 𝒱 I) : TubeContinuous 𝒱 fun z => A z ⊔ I z := fun g η e => by
  filter_upwards [a g _ (half_pos e), i g _ (half_pos e)] with h x y
  filter_upwards [x, y] with q x y
  grw [dist_sup_sup, x, y, add_halves]

protected theorem perm (a : TubeContinuous 𝒱 A) (σ) : TubeContinuous 𝒱 fun z => perm σ (A z) := by simpa [TubeContinuous] using a

end TubeContinuous

variable (𝒱 : Ultrafilter Q)

theorem continuous_ultrafilterLimitMean (a : TubeContinuous 𝒱 A) (φ : K.Sub Unit → ℝ) (z : 0 < H) (b : Bdd φ) (l : ∀ X Y, φ X ≤ φ Y + H * dist X Y) :
    Continuous fun g => ultrafilterLimitMean 𝒱 fun q => φ (A (g, q)) :=
  continuous_iff_continuousAt.2 fun g => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ e => (a g _ (div_pos e z)).mono fun _ k =>
    Metric.mem_closedBall.2 <| le_of_tendsto ((tendsto_ultrafilterLimitMean 𝒱 _ (b.comp _)).dist (tendsto_ultrafilterLimitMean 𝒱 _ (b.comp _))) <| k.mono fun q d => by
      grw [(LipschitzWith.of_le_add_mul' H l).dist_le_mul, Real.coe_toNNReal _ z.le, d, mul_div_cancel₀ _ z.ne']

theorem continuous_limitMean_rankModulo (a : TubeContinuous 𝒱 A) (N : K.Sub Unit) : Continuous fun g => ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q)) :=
  continuous_ultrafilterLimitMean 𝒱 a (exc N) one_pos (by fun_prop) fun X Y => by linarith [excess_triangle₄ N Y X, excess_le_dist₂ Y X, dist_comm X Y]

variable {L L' M : K.Mod Unit} {θ : ℝ}

theorem len_sup_sub_mem (w : L ≲ L') (X) : len L (L' ⊔ sub X) ∈ Set.Icc 0 (len L L') := ⟨len_nonneg .., len_mono_right _ le_sup_left⟩

theorem len_sup_sub_le (z : 0 ≤ θ) (l : twist θ L ≤ L') (X Y) : len L (L' ⊔ sub X) ≤ len L (L' ⊔ sub Y) + θ * exc Y X := by
  have a := len_split (Y := L' ⊔ sub X ⊔ L) (sub Y) le_sup_left
  rw [len_sup', add_comm] at a
  rw [← a]
  gcongr ?_ + ?_
  · rw [sup_comm _ L, len_sup_of_le le_sup_left]; exact len_mono_right _ (sup_le_sup_right le_sup_left _)
  · refine (len_le_add_of_inf X z ?_).trans ?_
    · grw [inf_le_left, (twist θ).map_sup, l, twist_le _ z]; simp
    · rw [len_of_le (inf_le_right.trans le_sup_right), zero_add]
      gcongr; exact span_le_iff.2 inf_le_right

theorem continuous_tubeLen (a : TubeContinuous 𝒱 A) (w : L ≲ L' := by within) : Continuous (tubeLen 𝒱 A L L') := by
  obtain ⟨t, z, l⟩ := w.exists_pos
  exact continuous_ultrafilterLimitMean 𝒱 a (fun X => len L (L' ⊔ sub X)) z (.of_mem (len_sup_sub_mem w)) fun X Y => by
    grw [len_sup_sub_le z.le l X Y, excess_le_dist₂, dist_comm]

theorem tubeLen_mem (A : G × Q → K.Sub Unit) (g) (w : L ≲ L' := by within) : tubeLen 𝒱 A L L' g ∈ Set.Icc 0 (len L L') :=
  Weight.mem_Icc _ fun _ => len_sup_sub_mem w _

theorem bdd_tubeLen (A : G × Q → K.Sub Unit) (w : L ≲ L' := by within) : Bdd (tubeLen 𝒱 A L L') := .of_mem (tubeLen_mem 𝒱 A · w)

theorem continuous_tubeExp (a : TubeContinuous 𝒱 A) (w : L ≲ L' := by within) (w' : L' ≲ L := by within) :
    Continuous (tubeExp 𝒱 A L L') := (continuous_tubeLen 𝒱 a w').sub (continuous_tubeLen 𝒱 a w)

theorem bdd_tubeExp (A : G × Q → K.Sub Unit) (w : L ≲ L' := by within) (w' : L' ≲ L := by within) : Bdd (tubeExp 𝒱 A L L') :=
  (bdd_tubeLen 𝒱 A w').sub (bdd_tubeLen 𝒱 A w)

theorem lattice_within_without (Z : Witness M A I θ) (e l) : Z.lattice ≲ Z.without e l :=
  (Within.sup .rfl ((Finset.sup_le fun l _ => Z.le l).trans_within (twist_within ..))).trans_le (le_sup_left.trans le_sup_left)

theorem ultrafilterLimitMean_gain (Z : Witness M A I θ) (e g) : (ultrafilterLimitMean 𝒱 fun q => Z.gain e (A (g, q)) (I (g, q))) =
    ∑ l, tubeLen 𝒱 (fun z => A z ⊔ perm (Z.copy l) (I z)) Z.lattice (Z.without e l) g / e := by
  simp only [Witness.gain, Weight.map_sum, Weight.div_const, tubeLen]

theorem continuous_gain (a : TubeContinuous 𝒱 A) (i : TubeContinuous 𝒱 I) (Z : Witness M A I θ) (e : ℝ) :
    Continuous fun g => ultrafilterLimitMean 𝒱 fun q => Z.gain e (A (g, q)) (I (g, q)) := by
  simp only [ultrafilterLimitMean_gain]
  exact continuous_finsetSum _ fun l _ => (continuous_tubeLen 𝒱 (a.sup (i.perm _)) (lattice_within_without ..)).div_const e

theorem bdd_gain (Z : Witness M A I θ) (e : ℝ) : Bdd fun g => ultrafilterLimitMean 𝒱 fun q => Z.gain e (A (g, q)) (I (g, q)) := by
  simp only [ultrafilterLimitMean_gain]
  exact .sum _ fun l => (bdd_tubeLen 𝒱 _ (lattice_within_without ..)).div_const e

end RankTwoForms.Congruence.Rows
