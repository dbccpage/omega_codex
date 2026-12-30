import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Minimiser
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Basic
import Gln.GaussianModel.RankTwo.Foundations.Weights.Integral
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Lin.Sub Filter Topology

variable {K K' : Lin} {P ι : Type} [Finite ι] {Λ : ℝ} (w : Weight P)

theorem Weight.tendsto_minimiser_left [Ranked K] [Complete K] (N : K.Sub ι) (A : P → K.Sub ι) (p : 0 < Λ) :
    Tendsto (w.minimiser · N A) (𝓝[<] Λ) (𝓝 (w.minimiser Λ N A)) := by
  have e : ∀ᶠ t in 𝓝[<] Λ, t ∈ Set.Ioo 0 Λ := Ioo_mem_nhdsLT p
  have t : Tendsto (w.minimiser · N A) (𝓝[<] Λ) (𝓝 (⨅ t : Set.Ioo 0 Λ, w.minimiser t N A)) := tendsto_iInf_of_eventually
    (fun t => Eventually.mono (Ioo_mem_nhdsLT t.2.2) fun _ s => w.minimiser_anti N A s.1.le t.2.1.le) (e.mono fun t m => iInf_le_of_le ⟨t, m⟩ le_rfl)
  have l := le_iInf fun t : Set.Ioo 0 Λ => w.minimiser_anti N A t.2.2.le t.2.1.le
  generalize ⨅ t : Set.Ioo 0 Λ, w.minimiser t N A = J at t l
  rwa [l.antisymm (IsMinimiser.le_minimiser ⟨le_of_tendsto' t (by simp), ?_⟩)]
  have c : Continuous fun p : ℝ × K.Sub ι => exc N p.2 + p.1 * w.share A p.2 := by fun_prop
  have := (c.tendsto (Λ, J)).comp ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds t)
  exact tendsto_nhds_unique_of_eventuallyEq this (((w.continuous_hull N A).tendsto Λ).mono_left nhdsWithin_le_nhds) (e.mono fun t m => (w.isMinimiser t N A m.1.le).eq)

section
variable [Sited K] [Sited K'] [Complete K] [Complete K'] (σ : SitedFieldEmbedding K K')

theorem exists_shadow (Y : K'.Sub ι) : ∃ E : ℝ → K.Sub ι, Antitone E ∧
    ∀ Z, ∫ t in 0..1, exc (E t) Z ≤ exc Y (σ Z) ∧ ∫ t in 0..1, exc Z (E t) ≤ exc (σ Z) Y := by
  have i := Shadow.lawSupportedIn_ind Y
  have s := Flag.lawSupportedIn_Icc_iff.1 (lawSupportedIn_shadowOver σ i)
  have m := mean_shadowOver σ i
  have l Z := (isShadow_shadowOver σ i).le (σ.range_self Z)
  generalize shadowOver σ (Flag.ind Y) = E at s m l
  have e Z : E.meanOn Z = ∫ t in 0..1, rk (E t ⊓ Z) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine ((E.integrates_meanOn Z).on measurableSet_Ioc fun t => ?_).2.symm
    obtain l | l := le_or_gt t 0
    · simp [l, l.not_gt, top_unique (s.1.ge.trans (E.antitone l))]
    obtain k | k := le_or_gt t 1
    · simp [l, l.not_ge, k]
    · simp [l.not_ge, k.not_ge, s.2 t k]
  refine ⟨E, E.antitone, fun Z => ?_⟩
  replace l := (l Z).trans_eq ((Flag.Map.isEmb_ofEmb σ.toEmb).meanOn ..)
  simp only [Flag.meanOn_ind, ← E.meanOn_top, e, inf_top_eq, Flag.mean_ind] at l m
  have a : Antitone fun t => rk (E t ⊓ Z) := fun _ _ h => rk_mono (inf_le_inf_right _ (E.antitone h))
  have b : Antitone fun t => rk (E t) := fun _ _ h => rk_mono (E.antitone h)
  simp only [excess_eq_rank_sub_rank_inf₂, inf_comm Z, inf_comm (σ Z), intervalIntegral.integral_sub b.intervalIntegrable a.intervalIntegrable,
    intervalIntegral.integral_sub intervalIntegrable_const a.intervalIntegrable, intervalIntegral.integral_const, smul_eq_mul, σ.rk_eq]
  constructor <;> linarith

namespace Weight
variable (N : K.Sub ι) (A : P → K.Sub ι)

@[simp] theorem hull_emb (l : 0 ≤ Λ := by positivity) : w.hull Λ (σ N) (fun z => σ (A z)) = w.hull Λ N A := by
  refine (w.hull_spec_le σ.toSpec N A).antisymm (w.le_hull fun Y => ?_)
  obtain ⟨E, m, h⟩ := exists_shadow σ Y
  have a : IntervalIntegrable (fun t => exc N (E t)) MeasureTheory.volume 0 1 := Monotone.intervalIntegrable fun _ _ p => excess_mono₃ le_rfl (m p)
  have b : IntervalIntegrable (fun t => w.share A (E t)) MeasureTheory.volume 0 1 := Antitone.intervalIntegrable fun _ _ p => w.share_le_share A (m p)
  have c := intervalIntegral.integral_mono zero_le_one intervalIntegrable_const (a.add (b.const_mul Λ)) fun t => w.hull_le Λ N A (E t)
  rw [intervalIntegral.integral_add a (b.const_mul Λ), intervalIntegral.integral_const_mul] at c
  have d : ∫ t in 0..1, w.share A (E t) ≤ w.share (fun z => σ (A z)) Y :=
    (w.integral_of_antitone (f := fun z t => exc (E t) (A z)) (fun _ _ _ p => excess_mono₃ (m p) le_rfl) 0 1).ge.trans <|
      w.mono (fun z => (h _).1) (.of_le (fun _ => intervalIntegral.integral_nonneg zero_le_one (by simp)) fun z => (h _).1)
  grw [d, (h N).2] at c
  simpa using c

variable {w N A} in
theorem IsMinimiser.emb {J} (h : w.IsMinimiser Λ N A J) (σ : SitedFieldEmbedding K K') (l : 0 ≤ Λ := by positivity) : w.IsMinimiser Λ (σ N) (fun z => σ (A z)) (σ J) :=
  ⟨σ.mono h.le, by simp [l, h.eq]⟩

@[simp] theorem deficit_emb (l : 0 ≤ Λ := by positivity) : w.deficit Λ (σ N) (fun z => σ (A z)) = w.deficit Λ N A := by simp [deficit, l]

theorem emb_minimiser (l : 0 ≤ Λ := by positivity) : σ (w.minimiser Λ N A) = w.minimiser Λ (σ N) fun z => σ (A z) := by
  obtain rfl | p := l.eq_or_lt
  · simp
  refine ((w.isMinimiser Λ N A).emb σ).le_minimiser.antisymm (ge_of_tendsto ((σ.continuous.tendsto _).comp (w.tendsto_minimiser_left N A p)) ?_)
  filter_upwards [Ioo_mem_nhdsLT p] with t ⟨a, b⟩ using ((w.isMinimiser t N A).emb σ).le_of_lt (w.isMinimiser Λ _ _) b le_rfl fun _ => le_rfl

theorem emb_relations : σ (w.relations N A) = w.relations (σ N) fun z => σ (A z) := by simp [relations, emb_minimiser]

end Weight
end

variable [Tensor K] [Tensor K'] [Complete K] [Complete K'] (X : Samp K P) (σ : SitedFieldEmbedding K K')

@[simp] theorem Samp.hull_map (l : 0 ≤ Λ := by positivity) : (X.map σ.toPoint).hull w Λ = X.hull w Λ := (hull_sampled _ _ w).trans (w.hull_emb σ _ _)

@[simp] theorem Samp.deficit_map (l : 0 ≤ Λ := by positivity) : (X.map σ.toPoint).deficit w Λ = X.deficit w Λ := by simp [deficit, l]

end RankTwoForms
