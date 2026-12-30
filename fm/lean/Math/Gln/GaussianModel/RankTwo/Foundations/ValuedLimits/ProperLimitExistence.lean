import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.ResidueField
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct

namespace RankTwoForms.Prevaluation
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
open Maass.Adic (Scalars)

def Given {L : Lin} [Tensor L] (t : Tests L) (C : SubField L) (z : ℝ → Scalars L) : Prop := ∃ ϖ : Prevaluation L, ϖ.const = C ∧ ϖ.power = z ∧
  ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) {θ}, 0 < θ → ϖ.test θ f X = t θ f X

variable {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {F : I → Lin} [∀ i, Tensor (F i)] [∀ i, Complete (F i)] {t : ∀ i, Tests (F i)}
  {C : ∀ i, SubField (F i)} {z : ∀ i, ℝ → Scalars (F i)}

theorem exists_proper_limit (h : ∀ᶠ i in 𝒰, Given (t i) (C i) (z i)) :
    ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (w : Prevaluation K) (x : Galois.Point (FieldUltraproduct 𝒰 F) K), Reduction.Onto x ∧ w.Proper ∧ w.Saturated ∧
      (∀ {ι : Type} [Finite ι] (Y : K.Sub ι), w.const Y ↔ ∃ X, HasLim X ∧ (∀ i, C i (X i)) ∧ x (ulim 𝒰 X) = Y) ∧
      (∀ s, x (ulim 𝒰 fun i => (Scalars.val (z i s)).graph) = (Scalars.val (w s)).graph) ∧
      ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : ∀ i, (F i).Sub ι) [HasLim X] {θ},
        0 < θ → Tendsto (fun i => t i θ f (X i)) 𝒰 (𝓝 (w.test θ f (x (ulim 𝒰 X)))) := by
  obtain ⟨J, m, h⟩ := h.exists_mem
  obtain ⟨𝒱, e⟩ : ∃ 𝒱 : Ultrafilter J, Filter.map Subtype.val (𝒱 : Filter J) = (𝒰 : Filter I) :=
    ⟨𝒰.comap Subtype.val_injective (by simpa), map_comap_of_mem (by simpa)⟩
  have := Unbounded.of_tendsto e.le
  choose ϖ c g test using fun j : J => h j j.2
  obtain ⟨σ, q⟩ := FieldUltraproduct.exists_reindex F e.le
  obtain ⟨K, _, _, w, x, o, p, const, power, same⟩ := (uprod 𝒱 ϖ).exists_proper
  have lift {ι : Type} [Finite ι] (Y : ∀ j : J, (F j).Sub ι) [HasLim Y] :
      ∃ X, HasLim X ∧ σ (ulim 𝒰 X) = ulim 𝒱 Y ∧ ((∀ j : J, C j (Y j)) → ∀ i, C i (X i)) := by
    classical
    obtain ⟨S, n, o⟩ := HasLim.exists_on Y
    have : HasLim (K := F) fun i => if h : i ∈ J then Y ⟨i, h⟩ else ⊥ := .of_on n fun i => by split; exacts [o ⟨i, _⟩, Class.bot _]
    exact ⟨_, this, by rw [q]; simp, fun h i => by split; exacts [h ⟨i, _⟩, Class.bot _]⟩
  refine ⟨K, _, ‹_›, w, ⟨⟨x.toLax.comp σ.toLax, by simp⟩, by simp⟩, fun ι _ Y => ?_, p, fun ι κ _ _ f A B θ p => ?_, fun Y => (const Y).trans ⟨?_, ?_⟩,
    fun s => ?_, fun f X _ θ p => ?_⟩
  · obtain ⟨Y, rfl⟩ := o Y; obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y; obtain ⟨X, -, e, -⟩ := lift Y
    exact ⟨_, congrArg (x ·) e⟩
  · choose u e using o (ι := ι)
    obtain ⟨D, h⟩ := saturated_uprod 𝒱 ϖ f (u ∘ A) (u ∘ B) p
    exact ⟨x D, by simpa only [← same _ _ p, Lax.map_prod, Function.comp, e] using h⟩
  · rintro ⟨_, ⟨Y, _, m, rfl⟩, rfl⟩; obtain ⟨X, l, e, k⟩ := lift Y
    exact ⟨X, l, k fun j => c j ▸ m j, congrArg (x ·) e⟩
  · rintro ⟨X, _, m, rfl⟩
    exact ⟨_, ⟨_, .comp X Subtype.val, fun j => (c j).ge (m j), (q X).symm⟩, rfl⟩
  · rw [← power, uprod_power, val_ultralimitScalar, ← ultralimit_graph, Lax.comp_apply, q]; simp only [g]
  · have := HasLim.comp X (Subtype.val : J → I)
    rw [Lax.comp_apply, q, same _ _ p, ← e, tendsto_map'_iff]
    exact (tendsto_test_uprod 𝒱 ϖ p f _).congr fun j => test j f _ p

end RankTwoForms.Prevaluation
