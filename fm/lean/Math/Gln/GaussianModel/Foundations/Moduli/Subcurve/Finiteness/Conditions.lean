import Gln.GaussianModel.Foundations.Moduli.Defs
import Gln.GaussianModel.Foundations.Integers.Minimality.Main

namespace GaussianFoundations.Moduli.SmoothCurve
open Lin.Sub Places Galois Integers MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) {ι : Type} [Finite ι] {F : SubField L}

theorem const_of_neutral {X : L.Sub ι} (a : c.Alg X) (n : Neutral X) : c.C X := by
  obtain ⟨y, p, d⟩ := (c.frequently_pure.and_eventually (c.eventually_dom a)).exists
  obtain ⟨v, s, -, p⟩ := nonempty_of_measure_ne_zero p
  have r : rk (X ⊓ y (c.tr s X)) = rk X := by
    simpa [← p.val_eq d] using congrArg rk (val_inf v n (y.neutral (c.tr s X)))
  rw [eq_of_le_of_rk_le (inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left r.ge)) (by simp [d])]
  exact y.const _

variable {c}

theorem Flowing.exists_between (h : c.Flowing F) : ∃ d : ℕ, ∀ {D Y X S : L.Sub Unit} {δ ε η : ℝ}, F D → c.Alg Y → c.Alg X → c.Alg S → 0 < δ → 0 ≤ ε →
    0 < η → Controls D Y X S δ ε → ∃ U, F U ∧ rk U ≤ rk S + (d * ε + η) ∧ exc X U ≤ η := by
  have : c.IsSubfield F.toClass := ⟨⟨F.closed, fun g _ => F.perm_mem g⟩, h.consts_le, h.le⟩
  have : Subsingleton Flow.line.ker := ⟨fun a b => Subtype.ext (Eq.trans (α := ℝ) a.2 b.2.symm)⟩
  obtain ⟨ι, _, B, ξ, b, n⟩ := h.moves
  refine (Minimal.exists_between (c := c.toCurve) (P := F.toClass) h.flow b fun k => n (c.tr_const (c.const_of_neutral (h.le b) k))).imp ?_
  exact fun d k _ _ _ S _ _ _ hD y x s hδ hε hη m => (k hD y x s hδ hε hη m).imp fun U ⟨u, l, l'⟩ => ⟨u, by linarith [rk_le_rk_add_excess U S], l'⟩

theorem Flowing.finiteDegreeCondition_of_flowing (h : c.Flowing F) : FiniteDegreeCondition F c.field := by
  obtain ⟨d, key⟩ := h.exists_between
  exact ⟨d, fun X x η p => by simpa using key F.top x x c.field.bot one_pos (rk_nonneg X) p (by simp [Controls])⟩

theorem Flowing.condB (h : c.Flowing F) : SeparabilityCondition F c.field := fun ε' p => by
  obtain ⟨d, key⟩ := h.exists_between
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt p (d + 1)
  have : 0 ≤ d * ε := by positivity
  exact ⟨ε, e, fun D Y X S hD y x s δ hδ k => (key hD y x s hδ e.le e k).imp fun U ⟨u, l, l'⟩ => ⟨u, by linarith, by linarith⟩⟩

end GaussianFoundations.Moduli.SmoothCurve
