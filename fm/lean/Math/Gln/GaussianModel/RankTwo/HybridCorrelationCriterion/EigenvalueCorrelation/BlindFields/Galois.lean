import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.LargeNumbers
import Gln.GaussianModel.Foundations.Existence.Flags.DirectIntegral
import Gln.GaussianModel.Foundations.Galois.Compositum

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation.BlindTypicalPointUltraproduct
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass GaussianFoundations.Flag Filter Topology MeasureTheory
open Remote.Good (chance chance_mem exists_event)

variable {L Ω : Lin} [Tensor L] [Complete L] [Tensor Ω] [Complete Ω] {P : Spins} {α : Type} [Finite α] {y : RankOneConstantFlag Ω} {ε : ℝ}

theorem exists_fixed_test {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {ρ : Action G L} (faithful : ρ.Faithful) (rich : ρ.fixed.Rich) (f : SitedFieldEmbedding L Ω) (h : IsState (P.sites {0}) y) (d : α → ℕ) (Z : α → L.Sub Unit) (e : 0 < ε) :
    ∃ n W, ρ.fixed W ∧ ∃ c > 0, ∀ {M : Lin} [Tensor M] [Complete M] (σ : SitedFieldEmbedding L M) {x}, IsState (P.sites {0}) x →
      (P.statePower y n).meanOn (f W) - c ≤ (P.statePower x n).meanOn (σ W) →
        ∃ g, ∀ a, (P.statePower y (d a)).meanOn (f (Z a)) - ε ≤ (P.statePower x (d a)).meanOn (σ (ρ g (Z a))) := by
  borelize G
  obtain ⟨u, normal⟩ := ρ.exists_normal faithful rich
  have : u.law.IsMulRightInvariant := ⟨fun h => by simpa using congrArg Label.law (normal.image_eq h⁻¹).symm⟩
  have : u.law.inv.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact _ isCompact_univ (by simp)
  have : u.law.IsOpenPosMeasure := u.law.inv_inv ▸ inferInstance
  obtain ⟨k, deg⟩ := Finite.exists_le d
  choose T oT same using fun a => Algebraicity₂.DeFinettiTheory.exists_test P (deg a) (Z a)
  have cont {M : Lin} [Tensor M] (σ : SitedFieldEmbedding L M) (x : RankOneConstantFlag M) X : Continuous fun g => x.meanOn (σ (ρ g X)) := x.continuous_meanOn.comp (σ.continuous.comp (ρ.continuous X))
  let θ a := (P.statePower y k).meanOn (f (T a)) - ε / 2
  let U := {g | ∀ a, θ a ≤ (P.statePower y k).meanOn (f (ρ g (T a)))}
  have pos : 0 < u.law.real U := ENNReal.toReal_pos (u.law.measure_pos_of_mem_nhds (x := 1) <| eventually_all.2 fun a =>
    (cont f _ _).continuousAt.eventually_const_le (by simp [θ, ρ.one_apply, e])).ne' (by simp)
  obtain ⟨n, W, -, event⟩ := exists_event oT θ one_pos (half_pos e) (half_pos (half_pos pos))
  simp only [one_pow, mul_one] at event
  obtain ⟨R, r, w⟩ := exists_on W; obtain ⟨S, s, o⟩ := u.exists_on
  obtain ⟨π, off⟩ := Site.exists_disjoint s (r.union (P.countable_sites (.Iio n)))
  replace w := On.compl (On.inl w) off.symm; replace o := o.copy π
  have mean {M : Lin} [Tensor M] [Complete M] (σ : SitedFieldEmbedding L M) {x} (h : IsState (P.sites {0}) x) :
      (P.statePower x n).meanOn (σ ((u.image (perm π)).integral (ρ · W))) = ∫ g, (P.statePower x n).meanOn (σ (ρ g W)) ∂u.law :=
    have h := P.isState_statePower h n
    ((Existence.Flags.Integral.const (u := (u.image (perm π)).image σ.toEmb) (fun V => σ.on (o V)) (fun t => On.compl (On.inr (h.on t)) off.symm) ⟨0, h.bounded⟩).meanOn_eq
      ((Label.hasIntegral_of_continuous (ρ.continuous W) o fun g => (ρ g).on w).image σ)).2
  refine ⟨n, _, (normal.copy π).fixed_integral o w, _, half_pos (half_pos pos), fun σ x st l => ?_⟩
  rw [mean f h, mean σ st] at l
  obtain ⟨g, best⟩ := exists_integral_le ((cont σ (P.statePower x n) W).integrable_of_hasCompactSupport (μ := u.law) (.of_compactSpace _))
  have markov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun g => (chance_mem h f.toPoint n (ρ g W)).1)
    ((cont f (P.statePower y n) W).integrable_of_hasCompactSupport (μ := u.law) (.of_compactSpace _)) (1 / 2)
  grw [← measureReal_mono (s₁ := U) (s₂ := {g | 1 / 2 ≤ chance P f.toPoint y n (ρ g W)}) fun g m => ((event (f.comp (ρ g)).toPoint h.bounded h.on h.mean).1 m).le] at markov
  refine ⟨g, fun a => le_trans ?_ (((event (σ.comp (ρ g)).toPoint st.bounded st.on st.mean).2 (le_trans ?_ (l.trans best)) a).trans_eq (same a (σ.comp (ρ g)) st))⟩
  · simp only [θ, same a f h]; linarith
  · exact le_sub_iff_add_le.2 (le_trans (by linarith) markov)

theorem exists_galois_test {F : Lin} [Tensor F] [Complete F] [IsRich F] {j : SitedFieldEmbedding F L} (gal : j.range.IsGalois) (f : SitedFieldEmbedding L Ω) (h : IsState (P.sites {0}) y)
    (d : α → ℕ) (Z : α → L.Sub Unit) (e : 0 < ε) : ∃ n W, ∃ c > 0, ∀ {M : Lin} [Tensor M] [Complete M] (σ : SitedFieldEmbedding L M) {x}, IsState (P.sites {0}) x →
      (P.statePower y n).meanOn (f (j W)) - c ≤ (P.statePower x n).meanOn (σ (j W)) →
        ∃ g : SitedFieldEmbedding L L, g.comp j = j ∧ ∀ a, (P.statePower y (d a)).meanOn (f (Z a)) - ε ≤ (P.statePower x (d a)).meanOn (σ (g (Z a))) := by
  obtain ⟨G, _, _, _, _, _, ρ, -, q⟩ := gal
  obtain ⟨E, H, _, _, _, _, _, _, π, ρ', x, l, -, onto, faithful, fix, act⟩ := ρ.exists_small (.sigma Z)
  rw [q] at l fix
  choose T t using fun a => E.exists_incl ((congrArg (E ·) (Lin.Sub.map_pull_sigma Z a)).mp (E.map x))
  obtain ⟨n, W, w, c, c0, k⟩ := exists_fixed_test faithful (fix ▸ (rich_top.image j).preimage (l.trans E.range_incl.ge)) (f.comp E.incl) h d T e
  obtain ⟨W', w⟩ := j.range_apply.1 (fix.le w)
  refine ⟨n, W', c, c0, fun σ x st l => ?_⟩
  obtain ⟨g, k⟩ := onto.exists.1 (k (σ.comp E.incl) st (by rwa [w] at l))
  exact ⟨ρ g, SitedFieldEmbedding.ext fun _ _ X => ρ.fixed_apply.1 (q.ge (j.range_self X)) g, by simpa only [SitedFieldEmbedding.comp_apply, act, t] using k⟩

end RankTwoForms.Hybrid.EigenvalueCorrelation.BlindTypicalPointUltraproduct
