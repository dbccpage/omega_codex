import Gln.GaussianModel.QuaternionForms.Disc.Comparison.MapsOntoLattices
import Gln.GaussianModel.QuaternionForms.Disc.Comparison.Defs
import Gln.GaussianModel.QuaternionForms.Disc.GreenMeasure.Theorems

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Set Function Filter MeasureTheory
open scoped PowerSeries ENNReal

variable {F F' E D : Type} [VField F] [VField F'] [VField E] [VComplete F] [VComplete F'] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  {S : Scaling F D} {S' : Scaling F' D} {e : Const F →ᵣ 𝒪 E} {x z : Point e} {μ ν : Measure D} {c : Const F →ᵣ 𝒪 F'} {y : Point c} {t : ℝ}

theorem Disc.IsGreen.unique {Δ : Disc S} (h : Δ.IsGreen x z μ) (k : Δ.IsGreen x z ν) : μ = ν := by
  have o : IsOpen {σ | x ≠ S.move σ z} := isOpen_iff_mem_nhds.2 fun σ m => let ⟨s, n, l⟩ := h.finite σ m
    mem_of_superset n fun τ m p => ((measure_mono (singleton_subset_iff.2 m)).trans_lt l).ne (h.pole τ p)
  have r := Profile.restrict_eq_of_conv (μ := μ) o (fun K s c => c.measure_lt_top_of_nhdsWithin fun σ m => (k.finite σ (s m)).inf_of_left)
    fun B P _ => by simpa using (h.crossings B.adj P).symm.trans (k.crossings B.adj P)
  ext s m
  by_cases l : s ⊆ {σ | x ≠ S.move σ z}
  · simpa only [Measure.restrict_eq_self _ l] using congr($r s)
  · obtain ⟨σ, a, b⟩ := not_subset.1 l
    rw [measure_mono_top (singleton_subset_iff.2 a) (h.pole σ (not_not.1 b)), measure_mono_top (singleton_subset_iff.2 a) (k.pole σ (not_not.1 b))]

theorem Disc.IsGreen.eq {Δ : Disc S} (h : Δ.IsGreen x z μ) : Δ.green x z = μ := (Classical.epsilon_spec ⟨μ, h⟩).unique h

structure Disc.Matches (Δ' : Disc S') (Δ : QuaternionForms.Disc S) (y : Point c) (t : ℝ) : Prop where
  onto : Surjective y.hom
  depth : y.depth ≠ 0
  int (σ a) : S'.int σ (y a) = y (S.int σ a)
  chart : ∃ Γ : Chart Δ.toSeriesSpace Δ'.T y, Γ.weight * .ofReal t = 1 ∧ ∀ P : Profile D, (Δ'.jets P).ker = Γ.ker (Δ.K (t • P))

theorem Disc.Matches.isGreen [VComplete E] {Δ' : Disc S'} {Δ : QuaternionForms.Disc S} (h : Δ'.Matches Δ y t) {e' : Const F' →ᵣ 𝒪 E} {x' z' : Point e'}
    (f : ∀ a, x' (y a) = x a) (g : ∀ a, z' (y a) = z a) (d : x.depth ≠ 0) (d' : z.depth ≠ 0) : Δ'.IsGreen x' z' (ENNReal.ofReal t • Δ.green x z) := by
  obtain ⟨Γ, w, j⟩ := h.chart
  have p σ : x' = S'.move σ z' ↔ x = S.move σ z := by simp [Point.ext_iff, h.onto.forall, h.int, f, g]
  refine ⟨fun σ e => ?_, fun σ n => ?_, fun B P => ?_⟩
  · rw [Measure.smul_apply, Δ.green_pole d' ((p σ).1 e)]; exact ENNReal.mul_top (right_ne_zero_of_mul_eq_one w)
  · have o : IsClosed {σ | x = S.move σ z} := by
      simp only [Point.ext_iff, ofPred_forall]
      exact isClosed_iInter fun a => isClosed_eq continuous_const ((z.hom.continuous_depth d').comp (f := (S.int · a))
        (continuous_iff_continuousAt.2 fun σ => 𝒪.tendsto_iff.2 (S.continuous a σ)))
    obtain ⟨V, m, s, c⟩ := local_compact_nhds (o.isOpen_compl.mem_nhds (mt (p σ).2 n))
    exact ⟨V, m, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Δ.green_lt_top c s)⟩
  · have s (x : Point e) P b (a : b ⫫ Δ.frame) := C_mem_stab (Δ.isKernel P) x.hom (e.apart a)
    rw [Γ.kerAt_eq h.depth (Δ.isKernel _) (Δ.exists_X_pow_mem _) (j B) f d, Γ.kerAt_eq h.depth (Δ.isKernel _) (Δ.exists_X_pow_mem _) (j P) g d',
      Submodule.span_union, Submodule.span_eq, Submodule.span_eq, ← (Γ.S.map e.toRingHom).pull_sup (s x (t • B) _ Γ.apart) (s z (t • P) _ Γ.apart),
      Γ.S.gauge_eq e _ Γ.apart fun b a => RIdeal.mem_stab_sup (s _ _ b a) (s _ _ b a), lintegral_smul_measure]
    refine (congrArg (Γ.weight * ·) (Δ.len_crossing d d')).trans ?_
    rw [Profile.adj_smul, Profile.smul_conv, Profile.conv_smul, Δ.G_smul, Δ.G_smul, ← mul_assoc, w, one_mul]; rfl

theorem Disc.Matches.isGreen_id [VComplete E] {Δ' : Disc S} {Δ : QuaternionForms.Disc S} (h : Δ'.Matches Δ (.id F) 1) (d : x.depth ≠ 0) (d' : z.depth ≠ 0) :
    Δ'.IsGreen x z (Δ.green x z) := by simpa using h.isGreen (x' := x) (z' := z) (x := x) (z := z) (fun _ => rfl) (fun _ => rfl) d d'

theorem Disc.Matches.agrees {Δ' : Disc S} {Δ : QuaternionForms.Disc S} (h : Δ'.Matches Δ (.id F) 1) : Δ'.Agrees Δ := fun _ _ _ _ _ _ d d' => (h.isGreen_id d d').eq

end QuaternionForms.DiscComparison
