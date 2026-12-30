import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.PairSymmetries
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.Main

namespace FormsAsCovers.Graph
open Grand Grand.𝔸 NumberField Tube Real
variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

variable (n) in
def tropical : Set (Pair n) := {p | Tropical p.chain (graph p.det)}

variable [IsGauss (Fld n)]

theorem mapsTo_move (g h e) : Set.MapsTo (Pair.move g h e) (tropical n) (tropical n) := by
  intro p t k m s
  obtain ⟨k, rfl⟩ := mul_left_surjective g.1 k
  rw [Pair.move_chain, view_smul] at s ⊢
  rw [show position (g.1 * k) = position k + position h.1 by simp [position, e, log_mul, (absDet_pos _).ne'], Pair.move_det, graph_smul p.det_fixed h.2]
  exact t k ((mul_mem_cancel_left g.2).1 m) s

theorem Pair.graph_mirror (p : Pair n) (σ) : graph p.mirror.det σ = exp (-σ) * graph p.det (-σ) := by
  have key {c : Chain (base n)} (f : c.IsFixed) {σ} (z : graph c σ ≠ 0) : graph c σ = exp (-σ) * graph c.fieldMirror (-σ) := by
    obtain ⟨h, m, rfl, s⟩ := exists_frame f z
    obtain ⟨k, m', e, s', d, -⟩ := exists_mirror_frame m s
    rw [graph_position f m s, ← d, ← graph_position f.isFixed_fieldMirror m' s']
    simp [position, e, exp_log (absDet_pos _)]
  by_cases z : graph p.det (-σ) = 0
  · exact (eq_or_ne _ 0).elim (·.trans (by simp [z])) fun z => by simpa using key p.det_fixed.isFixed_fieldMirror z
  · rw [key p.det_fixed z]; simp [← mul_assoc, ← exp_add]

theorem mapsTo_mirror : Set.MapsTo Pair.mirror (tropical n) (tropical n) := by
  intro p t h m s
  obtain ⟨k, m', e, s', d, q⟩ := exists_mirror_frame m s
  rw [show p.mirror.chain.fieldMirror = p.chain by simp] at s' d q
  have x (i) : term (view p.mirror.chain h) i = absDet h * term (view p.chain k) i := by unfold term; linarith [q i]
  have y : graph p.mirror.det (position h) = absDet h * graph p.det (position k) := by rw [p.graph_mirror]; simp [position, e, exp_log (absDet_pos _)]
  have z := absDet_pos h
  exact ⟨by simpa only [x, y, mul_le_mul_iff_right₀ z] using (t k m' s').le,
    by simpa only [x, y, mul_le_mul_iff_right₀ z, mul_lt_mul_iff_right₀ z] using (t k m' s').lt⟩

end FormsAsCovers.Graph
