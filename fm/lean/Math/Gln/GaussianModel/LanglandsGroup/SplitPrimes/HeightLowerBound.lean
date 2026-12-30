import Gln.GaussianModel.MaassForms.RichFields.Mixture
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace LanglandsGroupTheory.Split
open GaussianFoundations Maass Finset MeasureTheory

variable {L : Lin} [Ranked L] {β : Type} [Fintype β] (Q : Partition L β) {P : Class L} {h h' : L.Sub Unit → ℝ} {c : β → ℝ} {X : L.Sub Unit}

structure HasSummandSlopeBoundsCost (P : Class L) (h : L.Sub Unit → ℝ) (c : β → ℝ) : Prop where
  mem : Q.In P
  bot : 0 ≤ h ⊥
  step {s : Finset β} {a X} : a ∉ s → P X → X ≤ Q a ⊔ s.sup Q → h (X ⊓ s.sup Q) + c a * exc X (s.sup Q) ≤ h X

open Classical in
noncomputable def event (p : β → Prop) : L.Sub Unit := (univ.filter p).sup Q

theorem event_eq (p : β → Prop) [DecidablePred p] : event Q p = (univ.filter p).sup Q := by unfold event; congr

theorem le_event {p : β → Prop} {a} (m : p a) : Q a ≤ event Q p := le_sup (by simpa)

theorem event_mono {p q : β → Prop} (l : ∀ a, p a → q a) : event Q p ≤ event Q q := sup_mono fun a => by simpa using l a

variable {Q}

theorem HasSummandSlopeBoundsCost.integral_le {R κ m M : ℝ} {f : β → ℝ} (H : HasSummandSlopeBoundsCost Q P h fun a => R + κ * f a) (k : 0 ≤ κ) {p : ℝ → β → Prop}
    (mono : Monotone p) (hp : ∀ a τ, f a < τ → p τ a) (bd : ∀ a, f a ∈ Set.Icc m M) (x : P X) :
    (R + κ * m) * rk X + κ * ∫ τ in m..M, exc X (event Q (p τ)) ≤ h X := by
  classical
  have int (X : L.Sub Unit) (u v) : IntervalIntegrable (fun τ => exc X (event Q (p τ))) volume u v :=
    Antitone.intervalIntegrable fun _ _ l => excess_mono₃ le_rfl (event_mono Q (mono l))
  have l : X ≤ univ.sup Q := by rw [Q.sup_eq]; exact le_top
  generalize (univ : Finset β) = s at l
  induction s using Finset.induction_on_max_value f generalizing X with
  | empty =>
    obtain rfl : X = ⊥ := by simpa using l
    simpa [excess_eq_zero₂.2 bot_le, rk_bot] using H.bot
  | insert a s n top ih =>
    rw [sup_insert] at l
    have h₁ := H.step n x l
    have h₂ := ih (X := X ⊓ s.sup Q) (P.inf x (P.finsetSup fun a _ => H.mem a)) inf_le_right
    have z {Y} (y : Y ≤ X) : ∫ τ in m..M, exc Y (event Q (p τ)) = ∫ τ in m..f a, exc Y (event Q (p τ)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (int Y m (f a)) (int Y (f a) M), add_eq_left,
        intervalIntegral.integral_of_le (bd a).2]
      exact setIntegral_eq_zero_of_forall_eq_zero fun τ t => excess_eq_zero₂.2 <| (y.trans l).trans <|
        sup_le (le_event Q (hp _ _ t.1)) (Finset.sup_le fun b m => le_event Q (hp _ _ ((top b m).trans_lt t.1)))
    have h₃ : ∫ τ in m..f a, exc X (event Q (p τ)) ≤ ∫ τ in m..f a, exc X (s.sup Q) + exc (X ⊓ s.sup Q) (event Q (p τ)) :=
      intervalIntegral.integral_mono_on (bd a).1 (int ..) (intervalIntegrable_const.add (int ..)) fun τ _ => by
        have := excess_triangle₄ X (X ⊓ s.sup Q) (event Q (p τ))
        rwa [excess_of_ge₂ inf_le_left, ← excess_eq_rank_sub_rank_inf₂] at this
    rw [intervalIntegral.integral_add intervalIntegrable_const (int ..), intervalIntegral.integral_const, smul_eq_mul] at h₃
    rw [z inf_le_left] at h₂
    rw [z le_rfl]
    rw [excess_eq_rank_sub_rank_inf₂] at h₁ h₃
    linarith [mul_le_mul_of_nonneg_left h₃ k]

theorem HasSummandSlopeBoundsCost.width_le {R κ : ℝ} (H : HasSummandSlopeBoundsCost Q P h fun a => R + κ * c a) (H' : HasSummandSlopeBoundsCost Q P h' fun a => R + κ * -c a) (k : 0 ≤ κ) (x : P X) :
    2 * R * rk X + κ * ∫ τ, rk X - rk (X ⊓ event Q (τ < c ·)) - rk (X ⊓ event Q (c · ≤ τ)) ≤ h X + h' X := by
  obtain ⟨M, pos, bd⟩ : ∃ M > 0, ∀ a, -M < c a ∧ c a < M := by
    obtain ⟨M, p, l⟩ := (Set.finite_range c).isBounded.exists_pos_norm_lt
    exact ⟨M, p, fun a => abs_lt.1 (l _ ⟨a, rfl⟩)⟩
  have h₁ := H.integral_le (m := -M) (M := M) k (p := fun τ a => c a ≤ τ) (fun _ _ l _ u => u.trans l) (fun _ _ => le_of_lt)
    (fun a => ⟨(bd a).1.le, (bd a).2.le⟩) x
  have h₂ := H'.integral_le (m := -M) (M := M) k (p := fun τ a => -τ < c a) (fun _ _ l _ u => (neg_le_neg l).trans_lt u) (fun _ _ => neg_lt.1)
    (fun a => ⟨by linarith [bd a], by linarith [bd a]⟩) x
  rw [intervalIntegral.integral_comp_neg fun τ => exc X (event Q (τ < c ·)), neg_neg] at h₂
  have top {p : β → Prop} (u : ∀ a, p a) : event Q p = ⊤ := by simp [event, u, Q.sup_eq]
  have bot {p : β → Prop} (u : ∀ a, ¬p a) : event Q p = ⊥ := by simp [event, u]
  have i₁ : IntervalIntegrable (fun τ => exc X (event Q (c · ≤ τ))) volume (-M) M :=
    Antitone.intervalIntegrable fun _ _ l => excess_mono₃ le_rfl (event_mono Q fun _ u => u.trans l)
  have i₂ : IntervalIntegrable (fun τ => exc X (event Q (τ < c ·))) volume (-M) M :=
    Monotone.intervalIntegrable fun _ _ l => excess_mono₃ le_rfl (event_mono Q fun _ => l.trans_lt)
  have e : ∫ τ, rk X - rk (X ⊓ event Q (τ < c ·)) - rk (X ⊓ event Q (c · ≤ τ)) =
      ∫ τ in -M..M, exc X (event Q (c · ≤ τ)) + exc X (event Q (τ < c ·)) - rk X := by
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_eq_integral_of_forall_compl_eq_zero]
    · congr 1; ext τ; simp only [excess_eq_rank_sub_rank_inf₂]; ring
    intro τ t
    rcases le_or_gt τ (-M) with l | l
    · rw [bot fun a => by linarith [bd a], top fun a => by linarith [bd a]]; simp
    · have : M < τ := not_le.1 fun u => t ⟨l, u⟩
      rw [top fun a => by linarith [bd a], bot fun a => by linarith [bd a]]; simp
  rw [e, intervalIntegral.integral_sub (i₁.add i₂) intervalIntegrable_const, intervalIntegral.integral_add i₁ i₂, intervalIntegral.integral_const,
    smul_eq_mul]
  linarith

end LanglandsGroupTheory.Split
