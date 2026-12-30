import Gln.GaussianModel.Ramanujan.Averaging.LinkedCubes.Defs

namespace RamanujanBound.Average
open Function

variable {s : ℕ} {i l : Fin s} {c d : Corner s} {v : Face s} {σ : Bool}

theorem IsEdge.update_src (h : IsEdge i c d) : update d i true = c := (eq_update_iff.2 ⟨h.src, h.eq⟩).symm
theorem IsEdge.update_tgt (h : IsEdge i c d) : update c i false = d := update_eq_iff.2 ⟨h.tgt.symm, h.eq⟩

protected theorem IsEdge.update (h : IsEdge l c d) (n : l ≠ i) (σ : Bool) : IsEdge l (update c i σ) (update d i σ) :=
  ⟨by simp [n, h.src], by simp [n, h.tgt], fun j m => by simp [update_apply, h.eq j m]⟩

theorem IsEdge.varies (h : IsEdge l c d) (a : v.Has c) (b : v.Has d) : v l = none := by
  have a := a l; have b := b l
  rw [h.src] at a; rw [h.tgt] at b
  rcases e : v l with _ | _ | _ <;> simp [e] at a b ⊢

namespace Link

theorem has_side (h : v i = none) : Face.Has (update v i (some σ)) c ↔ v.Has c ∧ c i = σ := by
  refine ⟨fun a => ⟨fun l => ?_, by simpa [eq_comm] using a i⟩, fun ⟨a, b⟩ l => ?_⟩ <;> obtain rfl | n := eq_or_ne l i
  exacts [by simp [h], by simpa [n] using a l, by simp [b], by simpa [n] using a l]

theorem has_update (h : v.Has c) : Face.Has (update v i (some σ)) (update c i σ) := fun l => by
  obtain rfl | n := eq_or_ne l i
  exacts [by simp, by simpa [n] using h l]

end Link
end RamanujanBound.Average
