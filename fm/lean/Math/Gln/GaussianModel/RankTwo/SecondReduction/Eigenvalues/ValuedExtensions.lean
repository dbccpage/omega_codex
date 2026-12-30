import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.PoleLengths
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField
open scoped ENNReal

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ]

namespace ValuedExt

variable (K) in
protected abbrev refl : ValuedExt K := ⟨K, .id K, fun _ _ _ => rfl, fun _ => rfl⟩

variable (V : ValuedExt K)

protected abbrev trans (V' : ValuedExt V.Ω) : ValuedExt K :=
  ⟨V'.Ω, V'.emb.comp V.emb, fun f X p => (V'.test_eq f _ p).trans (V.test_eq f X p), by simp [V.scalar, V'.scalar]⟩

theorem isScalingEmbedding₂ : IsScalingEmbedding V.emb 1 := ⟨one_pos, fun f X p => by rw [mul_one, V.test_eq f X p]⟩

@[simp] theorem poleLen_emb (X : K.Sub (ι ⊕ κ)) : poleLen (V.emb X) = poleLen X := biSup_congr fun _ p => by rw [V.test_eq _ _ p]

@[simp] theorem poleLen_onMap (a : K.Map ι κ) : poleLen (V.emb.onMap a).graph = poleLen a.graph := by rw [← Hom.map_graph, V.poleLen_emb]

@[simp] theorem onMap_scalarMap (t : ℝ) : V.emb.onMap (scalarMap t : K.Map ι ι) = scalarMap t :=
  Lin.Map.graph_injective (by rw [← Hom.map_graph, graph_scalarMap, graph_scalarMap]; simp [scalarRel, V.scalar])

abbrev ofPoint {Ω : Lin} [Tensor Ω] [ValuedField Ω] (x : Galois.Point K Ω)
    (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] {θ : ℝ} (f : Mat ι κ) (X : K.Sub ι), 0 < θ → test θ f (x X) = test θ f X)
    (s : ∀ t, x (scalarGraph t) = scalarGraph t) : ValuedExt K :=
  ⟨Ω, x.toSitedFieldEmbedding fun ι _ X Y => by
    rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod]
    exact le_of_tendsto (tendsto_test_atTop _ _) ((eventually_gt_atTop 0).mono fun θ p => (h _ _ p).ge.trans (test_le_rk_map _ _ p)), h, s⟩

end ValuedExt

theorem exists_valuedLimit {I : Type} (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (K : I → Lin) [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] :
    ∃ V : ValuedLimit 𝒰 K fun i => Tests.of (K i), ∀ s, scalarGraph s = V.lim fun _ => scalarGraph s := by
  obtain ⟨V, e⟩ := exists_valuedProd 𝒰 K (θ := fun _ => 1) (.of_forall fun _ => one_pos)
  exact ⟨V.congr (by simp), fun s => (e s).trans (by simp only [mul_one]; rfl)⟩

theorem exists_unbounded {I : Type} (l : Filter I) [l.NeBot] : ∃ 𝒰 : Ultrafilter (I × ℕ), Unbounded (𝒰 : Filter (I × ℕ)) ∧ Tendsto Prod.fst (𝒰 : Filter (I × ℕ)) l :=
  ⟨.of (l ×ˢ atTop), ⟨_, tendsto_snd.mono_left (Ultrafilter.of_le _)⟩, tendsto_fst.mono_left (Ultrafilter.of_le _)⟩

end RankTwoForms
