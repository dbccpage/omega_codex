import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.LeadingTerms

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {M Y : K.Mod ι} {X C : K.Sub ι} {s t ε : ℝ}

theorem disjoint_red_iff : Disjoint (red X) (red C) ↔ Disjoint X C ∧ lat (X ⊔ C) = lat X ⊔ lat C := by
  refine ⟨fun h => ⟨disjoint_of_red h, lat_sup (red_sup_of_disjoint h)⟩, fun h => ?_⟩
  rw [disjoint_iff, ← red.toSpec.map_inf_iff.2 (by simpa [fib_sup] using congr(fib $(h.2))), h.1.eq_bot, Lax.map_bot]

theorem lat_sup_of_codisjoint (h : Codisjoint (red X) (red C)) : lat X ⊔ lat C = ball 0 :=
  le_antisymm (by simp) (fib_eq_top.1 (by simp [fib_sup, h.eq_top]))

theorem exists_summand (M : K.Mod ι) (A : K.Sub ι) : ∃ C, IsCompl A C ∧ M ⊓ sub A ⊔ M ⊓ sub C = M := by
  obtain ⟨E, -, ⟨b⟩⟩ := exists_basis M
  obtain ⟨D, e, d⟩ := exists_integral_compl (b.relPreimage_le A)
  set X := b.rel.relImage D
  have u : b.up (lat D) = M ⊓ sub X := by simp [lat, X, inf_comm]
  have x : core M ≤ X := b.iso.le_relImage
  have l : D ≤ E := le_sup_right.trans e.le
  have m : b.down M ≤ b.down (sub A ⊓ M ⊔ b.up (lat D)) := by
    rw [b.down_sup (inf_le_right.trans (le_sub_span M)), b.down_inf_self, b.down_up, b.down_sub, ← lat, lat_inf_sub, inf_eq_left.2 l,
      ← lat_sup (red_sup_of_disjoint d), e, b.down_self]
  rw [b.down_le_down_iff, inf_eq_left.2 (le_sub_span M), sup_assoc, sup_eq_left.2 (b.le_up _), u] at m
  have k : b.down (sub X ⊓ sub A) ≤ b.down ⊥ := by
    rw [b.down_inf (by simpa), b.down_sub, b.down_sub, b.iso.relPreimage_relImage, inf_eq_left.2 l, sup_bot_eq, ← Hom.map_inf,
      (disjoint_of_red d).symm.eq_bot]; simp
  rw [b.down_le_down_iff, bot_sup_eq, inf_eq_left.2 (inf_le_left.trans (sub.mono b.iso.relImage_le)), inf_comm, ← Hom.map_inf] at k
  replace k := k.trans (sub_core_le M)
  obtain ⟨B, -, -, z, s, -⟩ := (rich_top (Ω := K)).exists_compl_in (X := A) (N := X) auxiliaryOperator_top trivial
  obtain ⟨C, -, c, i⟩ := (rich_top (Ω := K)).exists_common_compl_ge (Y := fun _ : Unit => A) (D := B) (by simp) (by simp) trivial fun _ => z
  refine ⟨C, i (), le_antisymm (by simp) (m.trans (sup_le (by simp [inf_comm]) ?_))⟩
  rw [← s, Hom.map_sup, inf_comm M, sup_inf_assoc_of_le _ k, inf_comm _ M]
  gcongr ?_ ⊔ _ ⊓ sub ?_; exact le_inf k (by simp)

theorem le_twist_of_rkLead (l : span Y ≤ span M) (h : ∀ s < t, rkLead M s Y ≤ 0) : Y ≤ twist t M := by
  have c := (rkLead_mono M le_rfl (sub_core_le Y)).trans (h _ (sub_one_lt t))
  rw [rkLead_sub, (exc_nonneg ..).ge_iff_eq', excess_eq_zero₂, inf_eq_left.2 ((core_le_span Y).trans l)] at c
  have a := le_of_tendsto (tendsto_rkLead_left M Y t) (eventually_nhdsWithin_of_forall h)
  exact le_twist_iff.2 ((le_of_rkLead (Y := M) (by simpa [freeRk, l, c] using a)).trans (sup_le le_rfl (le_core_iff.1 c)))

theorem le_ball_iff_lead : Y ≤ ball t ↔ ∀ s < t, lead s Y = ⊥ :=
  ⟨fun l _ => lead_eq_bot l, fun h => by simpa using le_twist_of_rkLead (Y := Y) (M := ball 0) (t := t) (by simp) (by simp +contextual [h])⟩

theorem le_ball_of_lead_eq_bot (h : lead t Y = ⊥) : Y ≤ ball t := le_ball_iff_lead.2 fun _ l => eq_bot_mono (monotone_lead Y l.le) h

structure IsStage (t : ℝ) (Y : K.Mod ι) (X : K.Sub ι) : Prop where
  red_eq : red X = lead t Y
  low : twist t (lat X) ≤ Y
  high : Y ≤ Y ⊓ sub X ⊔ ball t

namespace IsStage
variable (h : IsStage t Y X)
include h

theorem le_span : X ≤ span Y := by simpa using span.mono h.low

theorem lead_inf (l : s ≤ t) : lead s (Y ⊓ sub X) = lead s Y := by
  refine (lead_mono le_rfl inf_le_left).antisymm ?_
  obtain rfl | l := l.eq_or_lt
  · exact h.red_eq ▸ red_le_fib (twist_le_iff.1 (le_inf h.low (by simp)))
  · exact lead_le_of_le_sup_ball h.high l

theorem inf_ball (l : s ≤ t) : Y ⊓ ball s ≤ twist s (lat X) ⊔ Y ⊓ ball t := fun x m => by
  obtain ⟨a, p, b, q, rfl⟩ := Lin.Sub.mem_sup.1 (h.high m.1)
  rw [twist_lat]
  exact Lin.Sub.mem_sup.2 ⟨a, ⟨p.2, (add_mem_cancel_right (ball_le_ball l q)).1 m.2⟩, b, ⟨(add_mem_cancel_left (H := Y) p.1).1 m.1, q⟩, rfl⟩

protected theorem trans (k : IsStage s (Y ⊓ sub X) C) (l : s ≤ t) : IsStage s Y C :=
  ⟨k.red_eq.trans (h.lead_inf l), k.low.trans inf_le_left,
    h.high.trans (sup_le (k.high.trans (by gcongr; exact inf_le_left)) (le_sup_of_le_right (ball_le_ball l)))⟩

protected theorem move (g) : IsStage t (move g Y) (perm g X) :=
  ⟨by simp [h.red_eq], by simpa using (move g).mono h.low, by simpa using (move g).mono h.high⟩

end IsStage

theorem exists_smith (i : IsCompl (lead t Y) (red C)) : ∃ X, IsStage t Y X ∧ Y ⊓ sub C ≤ ball t ∧ Y ⊓ sub X ⊔ Y ⊓ sub C = Y := by
  obtain ⟨X, c, e⟩ := exists_summand Y C
  have z : lead t (Y ⊓ sub C) = ⊥ := eq_bot_mono (lead_inf_le ..) (by simp [i.inf_eq_bot])
  have b := le_ball_of_lead_eq_bot z
  have l := lead_sup b (Y ⊓ sub X)
  rw [e, z, bot_sup_eq] at l; rw [sup_comm] at e
  have r : lead t Y = red X := eq_of_le_of_rk_le (l.le.trans ((lead_mono le_rfl inf_le_right).trans (by simp)))
    (by linarith [rk_add_of_isCompl i, rk_add_of_isCompl c, red.rk_eq X, red.rk_eq C])
  exact ⟨X, ⟨r.symm, (twist_le_iff.2 (lat_le_of_fib (by simp) (r.ge.trans l.le))).trans inf_le_left, e.ge.trans (by gcongr _ ⊔ ?_)⟩, b, e⟩

theorem exists_isStage (t : ℝ) (Y : K.Mod ι) : ∃ X, IsStage t Y X :=
  (exists_const_isCompl (lead t Y)).elim fun _ h => (exists_smith h.2).imp fun _ => And.left

theorem exists_stages {e : ℕ → ℝ} (m : Monotone e) (n : ℕ) (Y : K.Mod ι) :
    ∃ X : ℕ → K.Sub ι, Monotone X ∧ (∀ i, X i ≤ span Y) ∧ ∀ i < n, IsStage (e i) Y (X i) := by
  induction n generalizing Y with
  | zero => exact ⟨fun _ => ⊥, monotone_const, by simp⟩
  | succ n ih =>
    obtain ⟨B, h⟩ := exists_isStage (e n) Y
    obtain ⟨X, x, l, k⟩ := ih (Y ⊓ sub B)
    simp only [Hom.map_inf, span_sub, le_inf_iff] at l
    refine ⟨fun i => if i < n then X i else B, fun i j o => by have := x o; grind, by have := h.le_span; grind, fun i o => ?_⟩
    obtain o | rfl := Nat.lt_succ_iff_lt_or_eq.1 o
    · simpa [o] using h.trans (k i o) (m o.le)
    · simpa

theorem exists_smith_form {e : ℕ → ℝ} (m : Monotone e) (l : Y ≤ ball (e 0)) (n : ℕ) : ∃ X : ℕ → K.Sub ι, Monotone X ∧ (∀ i ≤ n, IsStage (e i) Y (X i)) ∧
    Y ≤ ((Finset.range n).sup fun i => twist (e i) (lat (X (i + 1)))) ⊔ Y ⊓ ball (e n) := by
  obtain ⟨X, x, -, h⟩ := exists_stages m (n + 1) Y
  refine ⟨X, x, by grind, ?_⟩
  induction n with
  | zero => simpa
  | succ n ih =>
    refine (ih (by grind)).trans ?_
    grw [(h (n + 1) (by simp)).inf_ball (m n.le_succ), Finset.range_add_one, Finset.sup_insert, ← sup_assoc, sup_comm (Finset.sup ..)]

theorem exists_within_near (l : span Y ≤ span M) (c : core Y ≤ core M) (p : 0 < ε) : ∃ A ≤ span Y, exc (span Y) A < ε ∧ Y ⊓ sub A ≲ M := by
  obtain ⟨E, -, ⟨b⟩⟩ := exists_basis Y
  obtain ⟨t, h⟩ := ((tendsto_rkLead_atTop Y M).eventually_const_lt (sub_lt_self _ p)).exists
  obtain ⟨X, x, e⟩ := exists_lat_le_lead t (b.down M)
  have k : X ≤ E := by simpa using x.trans (b.down_le M)
  rw [← b.rk_lead, ← e, red.rk_eq, inf_eq_right.2 l, excess_of_ge₂ (by simp)] at h
  refine ⟨b.rel.relImage X, b.iso.relImage_le, ?_, t, le_trans (by simp [lat, inf_comm]) ((b.up_mono x).trans ?_)⟩
  · rw [excess_of_ge₂ b.iso.relImage_le, b.iso.rk_relImage, inf_eq_left.2 k, excess_bot₂]; linarith
  · simp [b.up_down, le_core_iff.1 c]

theorem exists_comm_near (l : span Y = span M) (c : core Y = core M) (p : 0 < ε) : ∃ A ≤ span Y, exc (span Y) A < ε ∧ Y ⊓ sub A ≋ M ⊓ sub A := by
  obtain ⟨A, h, a, v⟩ := exists_within_near l.le c.le (half_pos p)
  obtain ⟨B, -, b, w⟩ := exists_within_near l.ge c.ge (half_pos p)
  exact ⟨A ⊓ B, inf_le_left.trans h, by rw [← l] at b; linarith [excess_inf_le₂ (span Y) A B], by rw [Hom.map_inf]; within⟩

end RankTwoForms.ValuedField
