import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Cover.FunctionLattice
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.ConstantSubspaces

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {K : Type} [Group K] [CompactGroup K] {V : Frobenius P K}
  {𝓠 : Filter ℕ} {ε : ℝ} {y z : K → ℝ → G.Sub} {ι : Type*} {Y : ι → K → ℝ → G.Sub}

namespace OnCover

open Frobenius

theorem const {S : G.Sub} (h : S.DegGE 0) : V.IsCoverFun fun (_ : K) _ => S := isCoverFun_of_rational (.const h)

theorem bot : V.IsCoverFun fun (_ : K) _ => (⊥ : G.Sub) := isCoverFun_of_rational .bot

theorem top : V.IsCoverFun fun (_ : K) _ => (⊤ : G.Sub) := isCoverFun_of_rational .top

theorem uniform (hy : V.IsCoverFun y) (pos : 0 < ε) : ∀ᶠ θ in 𝓝[>] 0, ∀ κ u, InvariantAt P ∅ ε θ (y κ) u := by
  obtain ⟨r, hr, near⟩ := Metric.uniformEquicontinuous_iff.1 hy.continuous (ε / 3) (by positivity)
  obtain ⟨s, -, finite, cover⟩ := finite_cover_balls_of_compact (isCompact_univ (X := K)) hr
  filter_upwards [finite.eventually_all.2 fun k _ => (tame_iff.1 (hy.tame k) (ε / 3) (by positivity)).eventually] with θ h κ u
  obtain ⟨k, mem, ball⟩ := mem_iUnion₂.1 (cover (mem_univ κ))
  have a := near κ k ball
  have b := near k κ (Metric.mem_ball'.1 ball)
  have h : InvariantAt P ∅ (ε / 3) θ (y k) u := h k mem u
  exact ⟨fun v hv => (dist_triangle4 _ (y k u) (y k v) _).trans (by linarith [a u, b v, h.dist_le v hv]),
    (h.height.of_dist_le (b u).le).mono (by linarith) le_rfl, by simp⟩

theorem exists_dist_le (hy : V.IsCoverFun y) (pos : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ κ κ' u v, dist κ κ' ≤ r → |u - v| ≤ r → dist (y κ u) (y κ' v) ≤ ε := by
  obtain ⟨r, hr, near⟩ := Metric.uniformEquicontinuous_iff.1 hy.continuous (ε / 2) (by positivity)
  obtain ⟨θ, h, hθ⟩ := ((uniform hy (half_pos pos)).and (Ioo_mem_nhdsGT hr)).exists
  refine ⟨θ, hθ.1, fun κ κ' u v a b => ?_⟩
  rw [abs_le] at b
  have : dist (y κ u) (y κ v) ≤ ε / 2 := by
    rcases le_total u v with le | le
    · exact (h κ u).dist_le v ⟨le, by linarith⟩
    · exact (dist_comm ..).trans_le ((h κ v).dist_le u ⟨le, by linarith⟩)
  linarith [dist_triangle (y κ u) (y κ v) (y κ' v), near κ κ' (a.trans_lt hθ.2) v]

variable (h : V.Generates 𝓠)
include h

theorem relVal_eq (hy : V.IsCoverFun y) (hz : V.IsCoverFun z) (κ : K) (u : ℝ) :
    relVal (y κ u) (z κ u) = relVal (y 1 0) (z 1 0) := congrArg₂ (· - ·) (hy.val_eq h κ u) ((hy.inf h hz).val_eq h κ u)

theorem exists_sum {Y : ℕ → K → ℝ → G.Sub} (hY : ∀ i, V.IsCoverFun (Y i)) (N : ℕ) :
    ∃ z : K → ℝ → G.Sub, V.IsCoverFun z ∧ ∀ k < N, ∀ κ u κ' u', dist (Y k κ u) (Y k κ' u') ≤ (N + 1) * dist (z κ u) (z κ' u') ∧
      ∀ δ : Λ, 0 ≤ δ → lengthMod δ (Y k κ u) (Y k κ' u') ≤ (N + 1) * lengthMod δ (z κ u) (z κ' u') := by
  have ne : (N + 1 : ℝ) ≠ 0 := by positivity
  obtain ⟨c⟩ := G.nonempty_cells (w := fun _ : Fin (N + 1) => (N + 1 : ℝ)⁻¹) (fun _ => by positivity) (by simp [ne])
  refine ⟨fun κ u => c.directSum G.tensor fun i => Y i κ u, ?_, fun k lt κ u κ' u' => ⟨?_, fun δ hδ => ?_⟩⟩
  · simp only [Cells.directSum, G.left_eq, G.right_eq]
    exact isCoverFun_iSup h fun i => ((hY _).map _).inf h ((const (c.degGE i)).map _)
  · rw [c.dist_directSum, ← Finset.mul_sum, mul_inv_cancel_left₀ ne]
    exact Finset.single_le_sum (f := fun i : Fin (N + 1) => dist (Y i κ u) (Y i κ' u')) (fun _ _ => dist_nonneg)
      (Finset.mem_univ ⟨k, by omega⟩)
  · rw [c.lengthMod_directSum _ _ _ hδ, ← Finset.mul_sum, mul_inv_cancel_left₀ ne]
    exact Finset.single_le_sum (f := fun i : Fin (N + 1) => lengthMod δ (Y i κ u) (Y i κ' u')) (fun _ _ => lengthMod_nonneg ..)
      (Finset.mem_univ ⟨k, by omega⟩)

end OnCover

end FontaineMazurTheory.Monodromy
