import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.Main
import Gln.GaussianModel.SteinbergForms.Model.AbstractVariety

noncomputable section
namespace SteinbergForms.Canonical.Map
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub

theorem abs_test_le {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {θ} (p : 0 < θ) (f : GaussianFoundations.Mat ι κ) (B : K.Sub ι) :
    |test θ f B| ≤ Nat.card ι := (abs_of_nonneg (test_nonneg _ _ p.le)).trans_le ((test_le_rk _ _ p).trans (rk_le_card _))

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Ω : Lin} [Tensor E] [Complete E] [Tensor Ω] [Complete Ω] [IsRich Ω] {𝓕 : Functions G Φ E Ω}
  (𝓜 : 𝓕.Framed) [𝓜.S.Smooth] [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {I : Type} (𝒰 : Ultrafilter I) {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)]
  {Y : ∀ i, Fibre n (K i)} (C : ∀ i, Sections.Covering 𝓜.v (Y i)) (M : I → ℝ)

def Flows : Prop := ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (B : Ω.Sub ι), ∀ ε > 0, ∃ t > 0, ∀ r, ∀ᶠ i in 𝒰,
  rk (B.map f) - ε ≤ (Y i).gauss.mean fun y => test (t * Real.exp r * M i) f (point (C i) y (𝓕.act (𝓕.Fr fun _ => r) B))

variable {𝓜 𝒰 C M}

theorem Flows.tail (h : Flows 𝓜 𝒰 C M) (pos : ∀ i, 0 < M i) (x : Laurent.Op Ω) {ε} (p : 0 < ε) : ∃ t > 0, ∀ (r) (g : ∀ i, (Y i).Pt → (K i).Map Unit Unit),
    (∀ i y, (g i y).graph = point (C i) y (𝓕.act (𝓕.Fr fun _ => r) x.graph)) → ∀ᶠ i in 𝒰, ((Y i).gauss.mean fun y => tail (t * Real.exp r * M i) (g i y)) ≤ ε := by
  obtain ⟨t, z, h⟩ := h .fst x.graph ε p
  refine ⟨t, z, fun r g e => (h r).mono fun i h => ?_⟩
  have z := mul_pos (mul_pos z (Real.exp_pos r)) (pos i)
  rw [show x.graph.map .fst = ⊤ from top_unique fun z _ => mem_map.2 ⟨Sum.elim z fun _ => x (z ()), show x.graph.Rel z _ by simp, by simp⟩] at h
  have := (Y i).gauss.mean.mono (g := fun y => 1 - Map.tail (t * Real.exp r * M i) (g i y)) (fun y => le_sub_iff_add_le'.2 (tail_le_test (g i y) z))
    ⟨_, fun _ => abs_test_le z ..⟩
  rw [Weight.map_sub, mean_const] at this
  simp only [rk_top, Nat.card_unique, Nat.cast_one, ← e] at h; linarith

end SteinbergForms.Canonical.Map
