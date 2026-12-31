import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalFactors.VerticalPhase

namespace SteinbergRankThree.Analysis.Standard

open Filter Topology MeasureTheory
open Complex (I)

variable {ι : Type} [Fintype ι]

theorem exists_affine {n : ι → ℝ → ℝ} (c : ∀ i, ∀ᵐ t, ∀ᶠ u in 𝓝 t, ContinuousAt (n i) u)
    (d : Dense {t : ι → ℝ | ∃ C, ∀ᵐ a, ∑ i, n i (t i + a) = C}) (i) : ∃ c m, ∀ᵐ t, n i t = c * t + m := by
  classical
  have b (i) := (c i).mono fun _ h => h.self_of_nhds
  have key (t : ι → ℝ) (a) (h : ∀ i, ContinuousAt (n i) (t i) ∧ ContinuousAt (n i) (a + t i)) : ∑ i, (n i (a + t i) - n i (t i)) = 0 := by
    let N (x : (ι → ℝ) × (ι → ℝ)) := ∑ i, (n i (x.1 i) - n i (x.2 i))
    have m : (fun i => a + t i, t) ∈ closure (N ⁻¹' {0}) := by
      refine d.induction (P := fun t => (fun i => a + t i, t) ∈ closure (N ⁻¹' {0})) (fun t ⟨C, e⟩ => ?_) (isClosed_closure.preimage (by fun_prop)) t
      have e := volume.dense_of_ae e
      simpa [add_comm] using map_mem_closure (f := fun x : ℝ × ℝ => (fun i => t i + x.1, fun i => t i + x.2)) (t := N ⁻¹' {0}) (by fun_prop)
        (e.prod e (a, 0)) fun x ⟨(p : _ = C), (q : _ = C)⟩ => by simp [N, p, q]
    have k : ContinuousAt N (fun i => a + t i, t) := tendsto_finsetSum _ fun i _ =>
      ((h i).2.comp' (f := fun x : (ι → ℝ) × (ι → ℝ) => x.1 i) (x := (fun i => a + t i, t)) (by fun_prop)).sub
        ((h i).1.comp' (f := fun x : (ι → ℝ) × (ι → ℝ) => x.2 i) (x := (fun i => a + t i, t)) (by fun_prop))
    simpa [N] using k.continuousWithinAt.mem_closure m (Set.mapsTo_preimage _ _)
  choose z hz using fun a i => ((b i).and (ae_add (b i) a)).exists
  let δ (a) := n i (a + z a i) - n i (z a i)
  have e {a x} (p : ContinuousAt (n i) x) (q : ContinuousAt (n i) (a + x)) : δ a = n i (a + x) - n i x := by
    have := congr($(key (z a) a (hz a)) - $(key (Function.update (z a) i x) a fun j => by by_cases h : j = i <;> simp [h, p, q, hz]))
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i (by simp +contextual)] at this
    simpa [sub_eq_zero] using this
  let f : ℝ →+ ℝ := .mk' δ fun a a' => by
    obtain ⟨x, p, q, r⟩ := ((b i).and ((ae_add (b i) a').and (ae_add (b i) (a + a')))).exists
    rw [e p q, e p r, e q (add_assoc a a' x ▸ r), add_assoc, sub_add_sub_cancel]
  obtain ⟨x, h⟩ := (c i).exists
  have k : Continuous f := continuous_of_continuousAt_zero f <|
    ((h.self_of_nhds.comp_of_eq (continuous_add_const x).continuousAt (zero_add x)).sub_const (n i x) |> id (α := ContinuousAt (fun a => n i (a + x) - n i x) 0)).congr
      ((((continuous_add_const x).tendsto' 0 x (zero_add x)).eventually h).mono fun a q => (e h.self_of_nhds q).symm)
  refine ⟨f 1, n i x - f 1 * x, (b i).mono fun t q => ?_⟩
  have p : f (t - x) = _ := e h.self_of_nhds (by simpa)
  have := map_real_smul f k (t - x) 1
  simp only [smul_eq_mul, mul_one, sub_add_cancel] at this p
  linarith

theorem exists_exponential {G : ι → ℂ → ℂ} (a : ∀ i, Meromorphic (G i)) (n : ∀ i, Mostly (G i · ≠ 0)) {σ : ℂ}
    (d : Dense {t : ι → ℝ | ∃ C, ∀ᵐ a : ℝ, ‖∏ i, G i (σ + (t i + a : ℝ) * I)‖ = C}) (i) : ∃ c m, ∀ᵐ t : ℝ, ‖G i (σ + t * I)‖ = Real.exp (c * t + m) := by
  have l : Continuous fun t : ℝ => σ + t * I := by fun_prop
  obtain ⟨c, m, e⟩ := exists_affine (n := fun i t => Real.log ‖G i (σ + t * I)‖) (fun i => by
    filter_upwards [(n i).ae σ, Mostly.ae (fun z => (a i z).eventually_analyticAt) σ] with t p q
    filter_upwards [(l.tendsto t).eventually (q.eventually_analyticAt.and (q.continuousAt.eventually_ne p))] with u h
    exact (h.1.continuousAt.comp (x := u) l.continuousAt).norm.log (norm_ne_zero_iff.2 h.2)) (by
    refine d.mono ?_
    rintro t ⟨C, e⟩
    use Real.log C
    filter_upwards [e, eventually_all.2 fun i => ae_add ((n i).ae σ) (t i)] with u e h
    rw [← e, norm_prod, Real.log_prod fun i _ => norm_ne_zero_iff.2 (h i)]) i
  refine ⟨c, m, ?_⟩
  filter_upwards [e, (n i).ae σ] with t e h
  rw [← e, Real.exp_log (norm_pos_iff.2 h)]

end SteinbergRankThree.Analysis.Standard
