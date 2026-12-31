import Gln.GaussianModel.FormsAsCovers.Period.GenericModules.Graded

noncomputable section
namespace FormsAsCovers.Period.Pieces
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub MeasureTheory Filter Topology
open GaussianFoundations.Rules (Thin mass)
open Finset
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {Z : Flow} {A : Type} {B : Box Ω Z A} {P'' P' P N' N W : Ω.Sub Unit}
  {φ χ f : Z → ℝ} {E E' : Set Z} {s : Finset A} {σ : Z} {δ ε : ℝ}
variable {τ τ' : Ω.Sub Unit → Ω.Sub Unit → ℝ}

namespace Box
variable (B) in
theorem exists_space {a b : ℝ} (p : 0 ≤ a) (l : a ≤ b) : ∃ W, B.IsSpace W ∧ rk W * b = a := by
  obtain ⟨e, -, -, -, r⟩ := exists_part (mul_one (1 : Op Ω)) (div_nonneg p (p.trans l)) (by simpa using div_le_one_of_le₀ l (p.trans l))
  obtain ⟨g, o⟩ := exists_on_compl B.countable e.range
  exact ⟨_, o, by rw [Emb.rk_eq, Op.rk_range, r]; exact div_mul_cancel_of_imp fun e => by linarith⟩

theorem IsAdditive.self (a : B.IsAdditive τ) (h : B.IsSub P) : τ P P = 0 := by linarith [a.add ⟨h, h, le_rfl⟩ ⟨h, h, le_rfl⟩]

theorem IsAdditive.step (a : B.IsAdditive τ) (h : B.IsSub P) (l : Layer B.ψ δ σ φ χ) :
    τ (P ⊓ B.K χ) P = τ (B.K χ) (P ⊓ B.K φ ⊔ B.K χ) + τ (P ⊓ B.K φ) P := by
  have k := K_anti (B := B) l.left l.right l.left_le
  have u := h.inf (isSub_K l.left l.le'); have v := isSub_K l.right l.le
  rw [← a.iso u v, inf_assoc, inf_eq_right.2 k]
  exact a.add ⟨h.inf v, u, inf_le_inf_left _ k⟩ ⟨u, h, inf_le_left⟩

theorem isAdditive_rk : B.IsAdditive fun P' P => rk P - rk P' := ⟨fun _ _ => by ring, fun {P N} _ _ => by linarith [rk_sup_add_inf P N]⟩

namespace Slices
variable (S : B.Slices δ)

def piece (P : Ω.Sub Unit) (i : ℕ) : Ω.Sub Unit := P ⊓ B.K (S.φ i) ⊔ B.K (S.φ (i + 1))

theorem isMod_K (i) : B.IsMod (B.K (S.φ (i + 1))) (B.K (S.φ i)) :=
  have l := S.layer i; ⟨isSub_K l.right l.le, isSub_K l.left l.le', K_anti l.left l.right l.left_le⟩

theorem piece_le (P i) : S.piece P i ≤ B.K (S.φ i) := sup_le inf_le_right (S.isMod_K i).le

theorem isMod (h : B.IsSub P) (i) : B.IsMod (B.K (S.φ (i + 1))) (S.piece P i) :=
  have k := S.isMod_K i; ⟨k.1, (h.inf k.2).sup k.1, le_sup_right⟩

abbrev graded {P : ℕ → Ω.Sub Unit} (h : ∀ i, B.IsSub (P i)) : B.Graded := .of S.n (fun i => S.isMod (h i) i) fun _ => S.piece_le ..

theorem value_graded (a : B.IsAdditive τ) (h : B.IsSub P) : (S.graded fun _ => h).value τ = τ ⊥ P :=
  .trans (sum_congr rfl fun i _ => eq_sub_of_add_eq (a.step h (S.layer i)).symm) <|
    (sum_range_sub (fun i => τ (P ⊓ B.K (S.φ i)) P) S.n).trans (by simp [S.zero, S.last, a.self h])

end Slices

theorem IsAdditive.eq_sub (a : B.IsAdditive τ) (h : B.IsMod P' P) : τ P' P = τ ⊥ P - τ ⊥ P' := by linarith [a.add ⟨.bot, h.1, bot_le⟩ h]

theorem rk_inf_K (w : B.IsSpace W) (φ) : rk (W ⊓ B.K φ) = rk W * rk (B.K φ) := (On.indep_compl (On.inl (B.on_K φ)) w).symm.rk_inf

theorem IsSub.alike (h : B.IsSub P) (s : Finset A) (pos : 0 < ε) : ∃ (S : B.Slices 1) (W : ℕ → Ω.Sub Unit) (w : ∀ i, B.IsSpace (W i)),
    (S.graded fun _ => h).Alike s ε (S.graded fun i => .of_space (w i)) := by
  obtain ⟨S, l⟩ := B.exists_slices s one_pos (half_pos pos)
  choose W w r using fun i => B.exists_space (sub_nonneg.2 (rk_mono (S.isMod h i).le)) (sub_le_sub_right (rk_mono (S.piece_le P i)) _)
  refine ⟨S, W, w, Graded.alike (σ := S.σ) _ rfl (fun i => ?_) ?_⟩
  · have := isAdditive_rk.step (.of_space (w i)) (S.layer i); have r := r i
    simp only [rk_inf_K (w i), Graded.of_top, Graded.of_bot, Slices.piece] at this r ⊢; linarith
  · refine (sum_le_sum fun i _ => add_le_add (stray_mono (S.piece_le _ i)) (stray_mono (S.piece_le _ i))).trans ?_
    simp only [sum_add_distrib, Graded.of_n, Graded.of_bot]; linarith

theorem Graded.Alike.mono {G H : B.Graded} (h : G.Alike s δ H) {t} (k : t ⊆ s) (l : δ ≤ ε) : G.Alike t ε H :=
  h.imp fun _ h => ⟨h.1, h.2.1, by grw [← l, ← h.2.2, sum_le_sum_of_subset_of_nonneg k fun _ _ _ => norm_nonneg _]⟩

theorem IsAdditive.unique (a : B.IsAdditive τ) (a' : B.IsAdditive τ') (c : B.IsContinuous τ) (c' : B.IsContinuous τ') (d : B.HasDensity τ f)
    (d' : B.HasDensity τ' f) (h : B.IsMod P' P) : τ P' P = τ' P' P := by
  classical
  suffices ∀ {P}, B.IsSub P → τ ⊥ P = τ' ⊥ P by rw [a.eq_sub h, a'.eq_sub h, this h.1, this h.2]
  refine fun {P} h => eq_of_forall_dist_le fun ε pos => ?_
  obtain ⟨s, η, p, c⟩ := c _ (half_pos pos); obtain ⟨s', η', p', c'⟩ := c' _ (half_pos pos)
  obtain ⟨S, W, w, k⟩ := h.alike (s ∪ s') (lt_min p p')
  have e : (S.graded fun i => .of_space (w i)).value τ = (S.graded fun i => .of_space (w i)).value τ' := sum_congr rfl fun i _ => by
    have l := S.layer i; have w := w i
    simp only [Graded.of_top, Graded.of_bot, Slices.piece]
    linarith [a.step (.of_space w) l, a'.step (.of_space w) l, d w l.left (S.continuous _) l.le', d w l.right (S.continuous _) l.le,
      d' w l.left (S.continuous _) l.le', d' w l.right (S.continuous _) l.le]
  have u := abs_le.1 (c _ _ (k.mono (by simp) (by simp))); have v := abs_le.1 (c' _ _ (k.mono (by simp) (by simp)))
  rw [S.value_graded a h] at u; rw [S.value_graded a' h] at v
  rw [Real.dist_eq, abs_le]; constructor <;> linarith

end Box
end FormsAsCovers.Period.Pieces
