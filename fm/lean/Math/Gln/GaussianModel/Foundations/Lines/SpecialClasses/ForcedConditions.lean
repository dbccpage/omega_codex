import Gln.GaussianModel.Foundations.Lines.SpecialClasses.SectionRanks
import Gln.GaussianModel.Foundations.Lines.SpecialClasses.Curves

namespace GaussianFoundations.Lines.Special
variable {N L F : Type} [CompleteLattice L] [Legs (N × Fin 8) L] [Fintype F] {r r' : N} {A : Line L r} {A' : Line L r'}
  [Infinite A.Point] [Infinite A'.Point] {k l k' l' : Fin 8} {a : F → A.Point} {b : F → A'.Point} {z : A.Point} {z' : A'.Point}
  {u y : F → ℝ → L} {X : L} {n e s t : ℝ} (hr : r ≠ r') (h : k ≠ l) (h' : k' ≠ l') (ha : ∀ β, ∃ α, a α + z = a β ∧ b α + z' = b β)
  (ns : ∀ d w τ c, ¬IsSpecial k k' a b d w τ c) (hu : ∀ α, IsCurve k l (a α * · + z) (u α)) (hy : ∀ α, IsCurve k' l' (b α * · + z') (y α))
  (hX : ∀ α, X ≤ weighted (u α) (y α) 1 n) (he : X ≤ (A.tripod l).x e)
include hr h h' ha ns hu hy hX he

theorem forced_step (pos : s + Fintype.card F / 2 * t < e + Fintype.card F * (n - 2))
    (h₁ : X ≤ total (z.step k) (A.tripod l).x (s - 1) ⊔ total (z'.step k') (A'.tripod l').x t)
    (h₂ : X ≤ total (z.step k) (A.tripod l).x s ⊔ total (z'.step k') (A'.tripod l').x (t - 1)) :
    X ≤ total (z.step k) (A.tripod l).x s ⊔ total (z'.step k') (A'.tripod l').x t := by
  have ne : (r, k) ≠ (r, l) := by simpa
  have ne' : (r', k') ≠ (r', l') := by simpa
  have p : Pair {(r, k), (r, l)} (below A k l s) (total (z.step k) (A.tripod l).x s) (below A' k' l' t) (total (z'.step k') (A'.tripod l').x t) :=
    .mk ((z.graded k).isCompl_total (A.tripod l).1 ne s) ((z'.graded k').isCompl_total (A'.tripod l').1 ne' t)
  have s₁ := p.le_sup h₁ (proj_le_sup.trans (sup_le le_rfl (((z.flag k).total (A.tripod l).flag_x).anti (by simp))))
    ((proj_eq_bot p.right).2 le_rfl).le
  have s₂ := p.le_sup h₂ ((proj_eq_bot p.left).2 le_rfl).le
    (proj_le_sup.trans (sup_le le_rfl (((z'.flag k').total (A'.tripod l').flag_x).anti (by simp))))
  have g := (z.graded k).hom_plane (A.tripod l).1 ne {p | e ≤ p.2}
  rw [Graded.plane_x'] at g
  have x := p.le_left he ((proj_le_self_iff p.left).2 (g s))
  have c α v := p.le_sup (le_weighted.1 (hX α) v)
    ((proj_le_self_iff p.left).2 (by have := (hu α).hom 0; rw [mul_zero, zero_add] at this; exact this _ s))
    ((proj_le_self_iff p.right).2 (by have := (hy α).hom 0; rw [mul_zero, zero_add] at this; exact this _ t)) ((hu α).lies _) ((hy α).lies _).mono
  rw [← proj_eq_bot p.isCompl]
  obtain ⟨b₁, b₂⟩ := le_inf_iff.1 (proj_le (C := below A k l s ⊓ below A' k' l' t) (X := X)
    (K := total (z.step k) (A.tripod l).x s ⊔ total (z'.step k') (A'.tripod l').x t))
  generalize proj _ _ X = Z at *
  have d : Z ≤ (A.tripod k).deg (s - e) := by
    refine le_trans (le_inf ?_ x) (Exact.proj_le {(r, l)} ((A.tripod l).isCompl e).symm.disjoint le_rfl)
    simpa using b₁.trans (below_le_sup ne s (s - e))
  have m := le_sections_sup (K := (A.tripod l).m 1 ⊔ (A'.tripod l').m 1) (a := a) (b := b) (l := k') (c := fun _ => n - 2) (by simp [hr]) one_pos d
    (b₂.trans ((Graded.total_deg_le _ _ t).trans inf_le_left)) fun β v => by
      obtain ⟨α, e₁, e₂⟩ := ha β
      rw [sup_sup_sup_comm]
      refine (c α (v + 1)).trans (sup_le_sup ?_ (by simpa [e₂] using (hy α).box 1 v 1))
      rw [show n - 1 * (v + 1) = n - 2 - 1 * v + 1 by ring]
      simpa [e₁] using (hu α).box 1 (n - 2 - v) 1
  rw [sections_eq_bot ns one_pos (by rw [defect, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith), bot_sup_eq] at m
  rw [sup_bot_eq] at s₁; rw [bot_sup_eq] at s₂
  refine le_bot_iff.1 ((le_inf (le_inf (le_inf b₁ s₁) (le_inf b₂ s₂)) m).trans ?_)
  rw [Exact.prod_inf_sup {(r, k), (r, l)}]
  exact sup_le (inf_le_of_left_le ((A.tripod l).disjoint_strip_snd (z.graded k) ne (sub_sub_cancel s 1).le).le_bot)
    (inf_le_of_right_le ((A'.tripod l').disjoint_strip_snd (z'.graded k') ne' (sub_sub_cancel t 1).le).le_bot)

theorem forced : X ≤ weighted (total (z.step k) (A.tripod l).x) (total (z'.step k') (A'.tripod l').x) (Fintype.card F / 2)
    (e + Fintype.card F * (n - 2) - 1) := by
  suffices ∀ (m : ℕ) (s t : ℝ), s + t ≤ m → s + Fintype.card F / 2 * t < e + Fintype.card F * (n - 2) →
      X ≤ total (z.step k) (A.tripod l).x s ⊔ total (z'.step k') (A'.tripod l').x t from
    le_weighted.2 fun v => this _ _ _ (Nat.le_ceil _) (by linarith)
  intro m
  induction m with
  | zero =>
    intro s t m _
    rcases le_total s 0 with p | p
    · simp [((z.flag k).total (A.tripod l).flag_x).top p]
    · simp [((z'.flag k').total (A'.tripod l').flag_x).top (c := t) (by push_cast at m; linarith)]
  | succ m ih =>
    intro s t le pos
    push_cast at le
    exact forced_step hr h h' ha ns hu hy hX he pos (ih _ _ (by linarith) (by linarith))
      (ih _ _ (by linarith) (by linarith [(Fintype.card F).cast_nonneg (α := ℝ)]))

end GaussianFoundations.Lines.Special
