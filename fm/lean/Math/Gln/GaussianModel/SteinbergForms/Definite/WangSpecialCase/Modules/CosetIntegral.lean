import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Modules.Defs
import Gln.GaussianModel.SteinbergForms.Model.Group

namespace SteinbergForms.Minors.Modules.TranslatedGraphModules
open Maass MeasureTheory Function Definite.Wang

variable {G H : DimGroup} {r : ℕ}

theorem integral_comp (f : OpenHom H G) (φ : (Fin r → G) → ℝ) (z : ∀ g i, g i ∉ Set.range f → φ g = 0) :
    (Integrable (fun u => φ (f ∘ u)) ↔ Integrable φ) ∧ ∫ u, φ (f ∘ u) = ∫ g, φ g := by
  have p := measurePreserving_pi _ _ fun _ : Fin r => show MeasurePreserving f volume (volume.restrict (.range f)) from
    ⟨f.isOpenEmbedding.continuous.measurable, f.comap_volume ▸ f.isOpenEmbedding.measurableEmbedding.map_comap _⟩
  have e := (Topology.IsOpenEmbedding.piMap fun _ : Fin r => f.isOpenEmbedding).measurableEmbedding
  rw [← Measure.restrict_pi_pi] at p
  have s : support φ ⊆ .pi .univ fun _ => .range f := fun g n i _ => not_imp_comm.1 (z g i) n
  exact ⟨(p.integrable_comp_emb e).trans (integrableOn_iff_integrable_of_support_subset s),
    (p.integral_comp e φ).trans (setIntegral_eq_integral_of_forall_compl_eq_zero (support_subset_iff'.1 s))⟩

variable [Datum] {J : Type} [Fintype J] {t : J → Slide} {e : LeafGroup → ℝ}

theorem integral_sum (f : OpenHom G 𝔾) {lift : Gd → G} (onto : ∀ u, f (lift u) = u) {χ : (Fin r → G) → ℝ}
    (int : ∀ j : Fin r → J, Integrable fun u : Fin r → LeafGroup => (∏ i, e (u i)) * χ fun i => lift (LeafGroup.toTranslationGroup (u i) * (t (j i)).h⁻¹)) :
    ∫ g : Fin r → G, (∏ i, Slide.sum t e (f (g i))) * χ g =
      ∑ j : Fin r → J, ∫ u : Fin r → LeafGroup, (∏ i, e (u i)) * χ fun i => lift (LeafGroup.toTranslationGroup (u i) * (t (j i)).h⁻¹) := by
  let φ (j : Fin r → J) (g : Fin r → Gd) := (∏ i, extend LeafGroup.toTranslationGroup e 0 (g i)) * χ fun i => lift (g i * (t (j i)).h⁻¹)
  have a (j) := integral_comp 𝔾c.incl (φ j) fun g i n => mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (extend_apply' _ _ _ n)) _
  have b (j) := integral_comp f (fun g => φ j (g * fun i => (t (j i)).h)) fun _ _ n => (n ⟨_, onto _⟩).elim
  replace a (j) := And.intro ((a j).1.1 (by simpa [φ, 𝔾c.incl, LeafGroup.isOpenEmbedding_groupInclusion.injective.extend_apply] using int j)) (a j).2
  replace b (j) := And.intro ((b j).1.2 ((a j).1.comp_mul_right _)) (((b j).2.trans (integral_mul_right_eq_self ..)).trans (a j).2.symm)
  simp only [φ, Pi.mul_apply, comp_apply, mul_inv_cancel_right, show ∀ g, lift (f g) = g from fun _ => f.isOpenEmbedding.injective (onto _),
    𝔾c.incl, LeafGroup.isOpenEmbedding_groupInclusion.injective.extend_apply] at b
  simp only [Slide.sum, Fintype.prod_sum, Finset.sum_mul]
  exact (integral_finsetSum _ fun j _ => (b j).1).trans (Finset.sum_congr rfl fun j _ => (b j).2)

end SteinbergForms.Minors.Modules.TranslatedGraphModules
