import Gln.GaussianModel.Foundations.Lines.SpecialClasses.SectionRanks
import Gln.GaussianModel.Foundations.Lines.SpecialClasses.Curves

namespace GaussianFoundations.Lines.Special
open Finset
variable {N L F : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' : N} {A : Line L r} {A' : Line L r'} {k l k' l' : Fin 8}
  {a : F → A.Point} {b : F → A'.Point} {φ : A.Point → A.Point} {ψ : A'.Point → A'.Point} {u y : ℝ → L} {X : L} {d w τ c s t : ℝ} {n : ℕ}

theorem excess_coeff_le (hr : r ≠ r') (hu : IsCurve k l φ u) (hy : IsCurve k' l' ψ y) (hτ : 0 < τ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hX : X ≤ below A k l d ⊓ below A' k' l' w) (lies : Lies ({(r, k), (r, l)} ∪ {(r', k'), (r', l')}) X)
    (hc : ∀ α, X ≤ weighted (total ((φ (a α)).step k) ((a α).step l)) (total ((ψ (b α)).step k') ((b α).step l')) τ c) :
    exc ({(r, k), (r, l)} ∪ {(r', k'), (r', l')}) X ((A.tripod k).deg s ⊔ u (s + 1) ⊔ ((A'.tripod k').deg t ⊔ y (t + 1))) ≤
      A.unit * A'.unit * rk {(r, l), (r', l')} (sections l l' a b (d - s) (w - t) τ fun _ => c - (s + 1) - τ * (t + 1)) := by
  have := hu.ne; have := hy.ne; have := hu.lies; have := hy.lies
  have ne : (r, l) ≠ (r', l') := by simp [hr]
  have p : Pair {(r, k), (r, l)} _ _ _ _ := .mk (hu.isCompl_coeff s) (hy.isCompl_coeff t)
  have m := le_sections_sup (K := ⊥) (a := a) (b := b) (c := fun _ => c - (s + 1) - τ * (t + 1)) ne hτ
    (p.le_left (hX.trans inf_le_left) (hu.coeff_below s d)) (p.le_right (hX.trans inf_le_right) (hy.coeff_below t w)) fun α v => by
      refine le_sup_of_le_left ((p.le_sup (le_weighted.1 (hc α) (v + (t + 1))) (hu.coeff_total ..) (hy.coeff_total ..)).trans_eq ?_)
      congr 2 <;> ring
  rw [sup_bot_eq] at m
  have fin := finRank_sections (a := a) (b := b) (d := d - s) (w := w - t) (τ := τ) (c := fun _ => c - (s + 1) - τ * (t + 1)) ne
  generalize sections l l' a b _ _ _ _ = Γ at *
  have e : ({(r, k), (r', k')} ∪ {(r, l), (r', l')} : Set _) = {(r, k), (r, l)} ∪ {(r', k'), (r', l')} := by ext; simp; tauto
  have f : FinRank {(r, k), (r', k')} ((A.tripod k).deg (s + 1) ⊓ (A.tripod k).x s ⊓ ((A'.tripod k').deg (t + 1) ⊓ (A'.tripod k').x t)) :=
    FinRank.mul (S := {(r, k)}) (T := {(r', k')}) (by legs) (by legs)
  rw [exc, ← rank_proj _ p.isCompl]
  refine (rk_mono _ (le_inf proj_le m) (hY := f.mul fin (e := e))).trans_eq ?_
  rw [rk_mul _ _ (e := e) (hX := f.lies), rk_mul {(r, k)} {(r', k')}, rk_of_rank (Graded.rank_piece _ _ hs), rk_of_rank (Graded.rank_piece _ _ ht)]
  simp [A.unit_eq, A'.unit_eq, A.unit_pos.le, A'.unit_pos.le]

theorem finRank_of_below (hr : r ≠ r') (h : (r, k) ≠ (r, l)) (h' : (r', k') ≠ (r', l')) (hX : X ≤ below A k l d ⊓ below A' k' l' w)
    (lies : Lies ({(r, k), (r, l)} ∪ {(r', k'), (r', l')}) X) : FinRank ({(r, k), (r, l)} ∪ {(r', k'), (r', l')}) X :=
  ((Graded.finRank_total _ _ d h).union (Graded.finRank_total _ _ w h') (by legs)).mono hX lies

theorem excess_curve_le [Fintype F] (hr : r ≠ r') (hu : IsCurve k l φ u) (hy : IsCurve k' l' ψ y) (ha : a.Injective) (hτ : 1 ≤ τ)
    (big : τ * (n + 1) ≤ c) (hd : Fintype.card F * c ≤ d) [Nonempty F]
    (hX : X ≤ below A k l d ⊓ below A' k' l' n) (lies : Lies ({(r, k), (r, l)} ∪ {(r', k'), (r', l')}) X)
    (hc : ∀ α, X ≤ weighted (total ((φ (a α)).step k) ((a α).step l)) (total ((ψ (b α)).step k') ((b α).step l')) τ c) :
    exc ({(r, k), (r, l)} ∪ {(r', k'), (r', l')}) X (weighted u y 1 n) ≤ (A.unit * A'.unit) ^ 2 *
      ∑ t ∈ range n, ∑ s ∈ range (n - t), (n - t) * (d - s - Fintype.card F * (c - (s + 1) - τ * (t + 1) - τ * (n - t) / 2)) := by
  have := hu.lies; have := hy.lies
  rw [sum_sigma', mul_sum]
  refine (excess_le_sum ((range n).sigma fun t => range (n - t))
    (fun p => (A.tripod k).deg p.2 ⊔ u (p.2 + 1) ⊔ ((A'.tripod k').deg p.1 ⊔ y (p.1 + 1))) (fun Z _ h => le_weighted.2 fun v => ?_)
    (finRank_of_below hr hu.ne hy.ne hX lies)).trans (sum_le_sum fun ⟨t, s⟩ m => ?_)
  · refine le_of_layers {(r', k'), (r', l')} hy.flag hy.isCompl fun t ht => ?_
    rw [sup_comm]
    refine le_of_layers {(r, k), (r, l)} hu.flag hu.isCompl fun s hs => (h ⟨t, s⟩ ?_).trans_eq (sup_comm ..)
    have : s + t < n := by rify; linarith
    simp; omega
  · have m : (s + t + 1 : ℝ) ≤ n := by simp at m; norm_cast; omega
    have hs := s.cast_nonneg (α := ℝ)
    have q : (1 : ℝ) ≤ Fintype.card F := mod_cast Fintype.card_pos
    refine (excess_coeff_le hr hu hy (by linarith) hs t.cast_nonneg hX lies hc).trans ?_
    refine (mul_le_mul_of_nonneg_left (rk_sections_le (by simp [hr]) ha (by linarith) (by linarith) (fun _ => by nlinarith) ?_)
      (mul_pos A.unit_pos A'.unit_pos).le).trans_eq ?_
    · have : 0 ≤ τ * (t + 1) := by positivity
      rw [sum_const, card_univ, nsmul_eq_mul]; nlinarith
    · rw [defect, sum_const, card_univ, nsmul_eq_mul]; ring

theorem excess_point_le (hr : r ≠ r') (h : (r, k) ≠ (r, l)) (h' : (r', k') ≠ (r', l')) (hτ : 0 < τ) (big : τ * n ≤ c) (z₁ z₂ : A.Point)
    (z₃ z₄ : A'.Point) : exc ({(r, k), (r, l)} ∪ {(r', k'), (r', l')}) (below A k l d ⊓ below A' k' l' n)
      (weighted (total (z₁.step k) (z₂.step l)) (total (z₃.step k') (z₄.step l')) τ c) ≤
      (A.unit * A'.unit) ^ 2 * ∑ t ∈ range n, (c - τ * t) ^ 2 / 2 * (t + 1 / 2) := by
  have hu (t) : IsCompl (below A k l t) (total (z₁.step k) (z₂.step l) t) := (z₁.graded k).isCompl_total (z₂.graded l) h t
  have hy (t) : IsCompl (below A' k' l' t) (total (z₃.step k') (z₄.step l') t) := (z₃.graded k').isCompl_total (z₄.graded l') h' t
  have mono : Monotone (below A' k' l') := monotone_total _ (A'.tripod l').mono
  rw [mul_sum]
  refine (excess_le_sum (range n) (fun t => total (z₁.step k) (z₂.step l) (c - τ * t) ⊔ (below A' k' l' t ⊔ total (z₃.step k') (z₄.step l') (t + 1)))
    (fun Z m h => le_weighted.2 fun v => ?_) (finRank_of_below hr h h' le_rfl (by legs))).trans (sum_le_sum fun t m => ?_)
  · refine le_of_layers {(r', k'), (r', l')} ((z₃.flag k').total (z₄.flag l')) hy fun t ht => ?_
    rcases lt_or_ge t n with e | e
    · exact (h t (mem_range.2 e)).trans (sup_le_sup_right (((z₁.flag k).total (z₂.flag l)).anti (by gcongr)) _)
    · exact m.trans (inf_le_of_right_le (le_sup_of_le_right (le_sup_of_le_left (mono (mod_cast e)))))
  · have m : (t : ℝ) < n := mod_cast mem_range.1 m
    have := A.unit_pos; have := A'.unit_pos
    have e := excess_split' {(r', k'), (r', l')} (total (z₃.step k') (z₄.step l') (t + 1)) (le_top (a := below A' k' l' t))
    rw [corank_of_isCompl _ (hy _), excess_of_disjoint _ ((hy (t + 1)).disjoint.mono_left (mono (show (t : ℝ) ≤ t + 1 by simp))),
      Graded.rank_total _ _ h', Graded.rank_total _ _ h'] at e
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((excess_mono _ (inf_le_inf le_top le_top) le_rfl).trans_eq ?_)
    rw [excess_mul {(r, k), (r, l)} {(r', k'), (r', l')} (e := rfl), corank_of_isCompl _ (hu _), Graded.rank_total _ _ h,
      ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top e.symm, max_eq_left (by nlinarith), max_eq_left (by positivity), max_eq_left (by positivity)]
    simp only [Line.unit_eq]
    rw [← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring

end GaussianFoundations.Lines.Special
