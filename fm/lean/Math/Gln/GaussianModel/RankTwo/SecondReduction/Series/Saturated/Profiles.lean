import Gln.GaussianModel.RankTwo.Square.Kernels.Profile
import Gln.GaussianModel.RankTwo.Square.Margins.SmoothProfiles

noncomputable section
namespace RankTwoForms.Square.Saturated
open Filter Topology MeasureTheory Set Real

variable {χ Ψ : Posn → ℝ} {η : ℝ}

theorem thin_induction (p : Profile χ) (q : Profile Ψ) (l : χ ≤ Ψ) (e : 0 < η) {P : (Posn → ℝ) → Prop} (start : P χ)
    (step : ∀ᶠ α in thin, ∀ ψ u, Profile ψ → ψ + shift u α ≤ Ψ → P ψ → P (ψ + shift u α)) : ∃ ψ ≤ Ψ, Profile ψ ∧ P ψ ∧ mass Ψ - mass ψ ≤ η := by
  obtain ⟨δ, d, step⟩ := eventually_thin_iff.1 step
  let G φ := ∃ ψ ≤ φ, Profile ψ ∧ P ψ ∧ mass φ ≤ mass ψ
  have add {φ β} (a : Profile φ) (b : Profile β) (le : φ + β ≤ Ψ) (low : ∀ σ, β σ ≤ δ) (g : G φ) : G (φ + β) := by
    have h (s : Finset Posn) : G (φ + (⋃ u ∈ s, Metric.ball u δ).indicator β) := by
      classical induction s using Finset.induction with
      | empty => simpa [← Pi.zero_def]
      | insert u s _ ih =>
        obtain ⟨ψ, l, p, h, m⟩ := ih
        have o := s.measurableSet_biUnion fun u _ => measurableSet_ball (x := u) (ε := δ)
        rw [Finset.set_biUnion_insert, union_comm]
        generalize ⋃ u ∈ s, Metric.ball u δ = U at *
        have c := b.indicator ((measurableSet_ball (x := u) (ε := δ)).diff o)
        have top := (add_le_add_right (indicator_le_self' (s := U ∪ Metric.ball u δ) fun σ _ => b.nonneg σ) φ).trans le
        rw [← union_sdiff_self, indicator_union_of_disjoint disjoint_sdiff_right, ← Pi.add_def, ← add_assoc] at top ⊢
        have M := mass_add (a.add (b.indicator o)) c
        obtain z | z := c.mass_nonneg.eq_or_lt
        · exact ⟨ψ, le_add_of_le_of_nonneg l c.nonneg, p, h, by linarith⟩
        refine ⟨_, add_le_add_left l _, p.add c, ?_, by linarith [mass_add p c]⟩
        simpa using step (shift (-u) _) ⟨c.shift _, z.trans_eq mass_shift.symm, fun σ => (indicator_le_self' (fun σ _ => b.nonneg σ) _).trans (low _), fun n =>
          le_of_lt (by simpa using (mem_of_indicator_ne_zero n).1)⟩ ψ u p (by simpa using (add_le_add_left l _).trans top) h
    obtain ⟨s, -, cover⟩ := q.compact.elim_nhds_subcover _ fun u _ => Metric.ball_mem_nhds u d
    exact indicator_eq_self (f := β).2 (fun σ n => cover (subset_tsupport _
      ((add_pos_of_nonneg_of_pos (a.1 σ) ((b.1 σ).lt_of_ne' n)).trans_le (le σ)).ne')) ▸ h s
  let f (n : ℕ) σ := min (Ψ σ) (χ σ + n * δ)
  have le n : f n ≤ Ψ := fun _ => min_le_left ..
  have r n : Profile (f n) := q.of_le (q.integrable.1.inf (p.integrable.1.add_const _)) (fun σ => le_min (q.nonneg σ) (add_nonneg (p.nonneg σ) (by positivity))) (le n)
  have g n : G (f n) := by
    induction n with
    | zero => exact (show χ = f 0 by ext σ; simpa [f] using l σ) ▸ ⟨χ, le_rfl, p, start, le_rfl⟩
    | succ n ih => simpa using add (r n) ((r (n + 1)).sub (r n) fun σ => by grind) (by simpa using le _) (fun σ => by simp only [Pi.sub_apply]; grind) ih
  have t : Tendsto (fun n => mass (f n)) atTop (𝓝 (mass Ψ)) := tendsto_integral_of_dominated_convergence Ψ (fun n => (r n).integrable.1) q.integrable
    (fun n => .of_forall fun σ => (norm_of_nonneg ((r n).nonneg σ)).trans_le (le n σ)) (.of_forall fun σ => tendsto_nhds_of_eventually_eq
      (((tendsto_natCast_atTop_atTop.atTop_mul_const d).eventually_ge_atTop (Ψ σ - χ σ)).mono fun n h => min_eq_left (by linarith)))
  obtain ⟨n, h⟩ := (t.eventually_const_le (sub_lt_self _ e)).exists
  obtain ⟨ψ, l, p, k, m⟩ := g n
  exact ⟨ψ, l.trans (le n), p, k, by linarith⟩

theorem exists_gentle_adj (p : Profile χ) (e : 0 < η) : ∃ ψ R M M', Gentle R M ψ ∧ Gentle R M' (adj ψ) ∧ ∫ σ, |χ σ - ψ σ| ≤ η := by
  obtain ⟨φ, q, c, -, d⟩ := p.exists_continuous isOpen_univ (subset_univ _) (half_pos e)
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt (half_pos e) (volume.real (tsupport φ))
  obtain ⟨ψ, R, M, a, le, close⟩ := q.exists_gentle_le c pos
  obtain ⟨M', b⟩ := a.exists_adj
  have m := (isClosed_tsupport φ).measurableSet
  have t := (integrableOn_const (C := δ) (q.compact.measure_ne_top (μ := volume))).integrable_indicator m
  have i := (p.integrable.sub q.integrable).abs
  refine ⟨_, R, M, M', a, b, (integral_mono (p.integrable.sub a.profile.integrable).abs (i.add t) fun σ => ?_).trans ?_⟩
  · refine (abs_sub_le (χ σ) (φ σ) _).trans (add_le_add_right ?_ _)
    rw [abs_of_nonneg (sub_nonneg.2 (le σ))]
    exact le_indicator_apply (fun _ => sub_le_comm.1 (close σ)) fun n => by linarith [image_eq_zero_of_notMem_tsupport n, a.nonneg σ]
  rw [integral_add' i t, integral_indicator_const _ m]
  exact (add_le_add d.le small.le).trans (add_halves η).le

end RankTwoForms.Square.Saturated
