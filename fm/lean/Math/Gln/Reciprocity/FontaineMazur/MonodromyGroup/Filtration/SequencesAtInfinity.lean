import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Defs
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.FamiliesAtInfinity
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Chart

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open scoped NNReal

variable {Λ Λ' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {ι : Type} {c : Scales ι} [c.IsFar]
  {D : c.DepthLimit (fun _ => Λ) Λ'} (L : c.GroundLimit D (fun _ => G) G')

theorem IsFamily.exists_far {x : ℝ → RealFiltration G.Sub} (h : IsFamily x) :
    ∃ x' : ℝ → RealFiltration G'.Sub, IsFamily x' ∧ ∀ u, L.FiltLim (fun i => x (u + log (c.factor i))) (x' u) := by
  obtain ⟨k, height⟩ := h.height
  have height (u : ℝ) : ∀ᶠ i in c.filter, HtLE (x (u + log (c.factor i))) (k * exp u * c.factor i) := by
    simpa only [exp_far_frequency, mul_assoc] using (tendsto_far_frequency c u).eventually height
  choose x' lim using fun u => Scales.BundleLimit.HasFiltLim.of_htLE (A := L.toBundleLimit)
    (fun ε pos => (h.sq ε pos).imp fun _ => (tendsto_far_frequency c u).eventually) (height u)
  exact ⟨x', ⟨fun ε pos => (h.sq ε pos).imp fun R k => .of_forall fun u =>
    (lim u).dist_le ((lim u).truncate R) ((tendsto_far_frequency c u).eventually k),
    k, .of_forall fun u => (lim u).htLE (height u)⟩, lim⟩

theorem IsFineSeq.of_filtLim {Γ : ℕ → Type} [∀ n, Group (Γ n)] [∀ n, Fintype (Γ n)] [∀ n, SheetGroup (Γ n)]
    {law : ∀ n, Cover.FrobeniusLaw (Γ n)} {W : ∀ n, Cover.Places P (law n)} {x : ∀ n, Γ n → ℝ → RealFiltration G.Sub}
    {x' : ∀ n, Γ n → ℝ → RealFiltration G'.Sub} (h : IsFineSeq atTop 𝓠 W x)
    (lim : ∀ n γ u, L.FiltLim (fun i => x n γ (u + log (c.factor i))) (x' n γ u)) :
    IsFineSeq ⊤ 𝓠 (fun n => (W n).map D.hom) x' where
  sq ε pos := (h.sq ε pos).imp fun R k => k.mono fun n k γ => .of_forall fun u =>
    (lim n γ u).dist_le ((lim n γ u).truncate R) ((tendsto_far_frequency c u).eventually (k γ))
  dist_le ε pos := (h.dist_le ε pos).mono fun n k γ => (k γ).imp fun r k => ⟨k.1, .of_forall fun u v hv =>
    (lim n γ u).dist_le (lim n γ v) (((tendsto_far_frequency c u).eventually k.2).mono fun i k =>
      k _ ⟨by linarith [hv.1], by linarith [hv.2]⟩)⟩
  defect_le ε pos := (h.defect_le ε pos).imp fun Q k => ⟨k.1, k.2.mono fun n ⟨θ, hθ, k⟩ => ⟨θ, hθ, k.mono fun p k mem hp γ =>
    .of_forall fun u => by
      have nonneg (g : Γ n) : 0 ≤ (W n).above p {g} := ((W n).chart p).nonneg .of_finite (indicator_nonneg fun _ _ => zero_le_one)
      refine le_of_tendsto (tendsto_finset_sum _ fun g _ => (lim n γ u).tendsto_defect (lim n (g * γ) (u + log p))
        (D.lim_smul_hom (θ * exp u) ((W n).above p {g}))
        (.of_forall fun i => smul_nonneg (mul_nonneg (by positivity) (c.factor_pos i).le) (nonneg g))) ?_
      filter_upwards [(tendsto_far_frequency c u).eventually (k mem hp γ)] with i k
      rw [← Finset.sum_div, div_le_iff₀ (c.factor_pos i)]
      rw [exp_far_frequency, ← mul_assoc θ, add_right_comm] at k
      exact k.trans_eq (by ring)⟩⟩

omit [c.IsFar] in
theorem Grid.filtLim {A : ℕ → ι → G.Sub} {A' : ℕ → G'.Sub} (lim : ∀ k, L.SubLim (A k) (A' k)) (s : ℝ≥0) (a : ℝ) (N : ℕ) :
    L.FiltLim (fun i => gridFilt s a N (A · i)) (gridFilt s a N A') := by
  refine .translate (.smul ?_ s) a
  induction N with
  | zero => exact .zero
  | succ N ih => exact ih.coneAdd (.indicator (lim N))

end FontaineMazurTheory.Monodromy
