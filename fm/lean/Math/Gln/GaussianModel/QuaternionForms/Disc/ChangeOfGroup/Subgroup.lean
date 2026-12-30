import Gln.GaussianModel.QuaternionForms.Disc.ChangeOfGroup.Defs
import Gln.GaussianModel.QuaternionForms.Disc.GreenMeasure.Theorems
import Gln.GaussianModel.QuaternionForms.Disc.Equation.Theorems

noncomputable section
namespace QuaternionForms.Change
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {F E D D' : Type} [VField F] [VComplete F] [VField E]
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {π : ScaledHom D' D} {e : Const F →ᵣ 𝒪 E} (Δ : Disc S) {x y : Point e}

theorem lintegral_le_of_inside {μ : Measure D} {Q : Profile D} {r : ℝ≥0∞} (h : ∀ P, P ⋐ Q → ∫⁻ σ, .ofReal (P σ) ∂μ ≤ r) :
    ∫⁻ σ, .ofReal (Q σ) ∂μ ≤ r :=
  ((Profile.lowerSemicontinuous_lintegral μ).isClosed_preimage r).mem_of_frequently_of_tendsto (Q.frequently_inside.mono h) tendsto_id

theorem isClosed_poles (r : ConstResidue F) (x y : Point e) : IsClosed {σ | x = S.move σ y} := by
  by_cases d : y.depth = ∞
  · rw [r.depth_eq_top_iff.1 d]; simp only [ConstResidue.move_origin]; exact isClosed_const
  · exact Subsingleton.isClosed fun σ h τ k => S.move_injective d (h.symm.trans k)

theorem green_eq {ν : Measure D} (d : y.depth ≠ 0) (p : ∀ σ, x = S.move σ y → ν {σ} = ∞) (h : ∀ P, Δ.G P x y = ∫⁻ σ, .ofReal (P σ) ∂ν) :
    Δ.green x y = ν := by
  have := Profile.restrict_eq_restrict (μ := ν) (isClosed_poles (S := S) Δ.residue x y).isOpen_compl (fun K s c => Δ.green_lt_top c s)
    fun P _ => (h P).symm
  ext V m
  by_cases! k : ∃ σ ∈ V, x = S.move σ y
  · obtain ⟨σ, l, k⟩ := k
    rw [measure_mono_top (singleton_subset_iff.2 l) (p σ k), measure_mono_top (singleton_subset_iff.2 l) (Δ.green_pole d k)]
  · rw [← Measure.restrict_eq_self ν (t := {σ | x = S.move σ y}ᶜ) k, this, Measure.restrict_eq_self _ (t := {σ | x = S.move σ y}ᶜ) k]

variable (h : IsOpenEmbedding π)

def sub : Disc (S.comp π h.injective) where
  toSeriesSpace := Δ.toSeriesSpace
  K P := Δ.K ((π.index : ℝ) • P.extend π)
  isKernel _ := Δ.isKernel _
  len_eq P a k := by rw [Δ.len_eq _ k, ← Profile.map_measure h, h.measurableEmbedding.lintegral_map]; rfl
  anti _ _ l := Δ.anti (Profile.smul_mono le_rfl (Profile.extend_mono h l))
  shift_le τ P := by rw [Profile.extend_shift h, ← Profile.shift_smul]; exact Δ.shift_le (π τ) _
  adj_le P := by rw [Profile.extend_adj h, ← Profile.adj_smul]; exact Δ.adj_le _
  binomial_le A f := by rw [Profile.extend_add h, smul_add]; exact Δ.binomial_le _ ((f.extend h).smul _)
  residue := Δ.residue

theorem G_sub (d : x.depth ≠ 0) (d' : y.depth ≠ 0) (Q) :
    (sub Δ h).G Q x y = ∫⁻ σ, .ofReal (Q σ) ∂((π.index : ℝ≥0∞) • (Δ.green x y).comap π) := by
  have k (P : Profile D') : ∫⁻ σ, .ofReal (P σ) ∂((π.index : ℝ≥0∞) • (Δ.green x y).comap π) = Δ.G ((π.index : ℝ) • P.extend π) x y := by
    rw [Δ.G_smul, PreDisc.G, Profile.lintegral_extend h]; simp
  apply le_antisymm <;> refine lintegral_le_of_inside fun P l => ?_ <;> obtain ⟨A, p, q⟩ := l.exists_between <;>
    obtain ⟨f, -, v, s⟩ := (sub Δ h).exists_eqn p () <;> rw [k]
  · exact ((sub Δ h).G_le_len v).trans (Δ.len_le_G s ((q.extend h).smul _) d d')
  · exact (Δ.G_le_len v).trans ((sub Δ h).len_le_G s q d d')

theorem green_sub : (sub Δ h).green x y = (π.index : ℝ≥0∞) • (Δ.green x y).comap π := by
  by_cases! d : x.depth = 0 ∨ y.depth = 0
  · simp [Disc.green_of_depth _ d]
  refine green_eq _ d.2 (fun σ p => ?_) (G_sub Δ h d.1 d.2)
  simp [h.measurableEmbedding.comap_apply, Δ.green_pole (σ := π σ) d.2 p, (π.index_pos h.isOpenMap).ne']

end QuaternionForms.Change
