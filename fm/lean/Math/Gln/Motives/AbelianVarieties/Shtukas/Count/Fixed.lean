import Gln.Motives.AbelianVarieties.Shtukas.Count.DitheredReadings
import Gln.Motives.AbelianVarieties.Shtukas.Count.MultiscaleUnionBound
import Gln.Motives.AbelianVarieties.Shtukas.Count.Cells
import Gln.Motives.AbelianVarieties.AlgebraicSystems
import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.FixedIndex
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Count
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Real Equiv

namespace Dither
variable {X α : Type} [AddCommGroup X] {q : α → Setoid X} {B k : ℕ} {η : ℝ} {K : α → ℝ}
  (D : ∀ a, Dither (q a) B η k (K a))

abbrev Sample := X × ∀ a, (D a).E

def blur (a : α) : Setoid (Sample D) := Setoid.ker fun x => x.1 + (D a).v (x.2 a)

def act (x : X) (g : Fin B → Perm (∀ a, (D a).E)) : Perm (Sample D × Fin B) where
  toFun ω := ((ω.1.1 + ω.2.1 • x, g ω.2 ω.1.2), ω.2)
  invFun ω := ((ω.1.1 - ω.2.1 • x, (g ω.2).symm ω.1.2), ω.2)
  left_inv _ := by simp
  right_inv _ := by simp

def plain (x : X) := act D x fun _ => .refl _

def full (x : X) := act D x fun b => .piCongrRight fun a => (D a).turn x b

theorem isReading_blur (a : α) : IsEquipartitionReading₂ (blur D a) :=
  (isChart_pair (f := fun x : Sample D => x.1 + (D a).v (x.2 a)) (g := Prod.snd)
    (Equiv.prodCongrLeft fun e : ∀ a, (D a).E => Equiv.addRight ((D a).v (e a))).bijective).isReading 0

variable [Finite X] [Fintype α] [NeZero B]

theorem ent_le (N : System) (hN : N.Exact) (a : α) {r : Setoid (Fin B)} (h : IsEquipartitionReading₂ r) :
    ent ((blur D a).prod r) ≤ log (Nat.card X) + log B := by
  have p := isReading_blur D a
  rw [← N.size_read_sq (p.prod h), ← N.oplus_read p h, N.size_oplus_sq _ _ hN, N.len_read h, N.size_read_sq p,
    N.size_read_sq h, mul_zero, add_zero, h.ent_eq]
  refine add_le_add (IsEquipartitionReading₂.ent_ker p fun x => ?_).le (log_le_log ?_ ?_)
  · obtain ⟨e⟩ : Nonempty (∀ a, (D a).E) := inferInstance
    exact ⟨(x - (D a).v (e a), e), by simp⟩
  · exact Nat.cast_pos.2 Nat.card_pos
  · simpa using Nat.card_le_card_of_surjective (Quotient.mk r) Quotient.mk_surjective

theorem rare (x : X) (a : α) (r : Setoid (Fin B)) :
    ({ω | ¬ (blur D a).prod r (full D x ω) (plain D ((D a).rounding₂ x) ω)}.ncard : ℝ) ≤ η * Nat.card (Sample D × Fin B) := by
  classical
  let s := piSplitAt a fun a => (D a).E
  let e : Sample D × Fin B ≃ ((X × ∀ j : {j // j ≠ a}, (D j).E) × Fin B) × (D a).E :=
    ⟨fun ω => (((ω.1.1, (s ω.1.2).2), ω.2), (s ω.1.2).1), fun z => ((z.1.1.1, s.symm (z.2, z.1.1.2)), z.1.2),
      fun _ => by simp, fun _ => by simp⟩
  refine ncard_le_of_equiv e _ (fun z => (D a).bad x z.2) fun ω h k => h ⟨?_, r.refl _⟩
  change ω.1.1 + ω.2.1 • x + (D a).v ((D a).turn x ω.2 (ω.1.2 a)) = ω.1.1 + ω.2.1 • (D a).rounding₂ x + (D a).v (ω.1.2 a)
  rw [add_assoc, add_assoc, add_comm (_ • _), add_comm (_ • _)]
  exact congrArg _ k

end Dither

theorem fixed_index (n : ℕ) {ε : ℝ} (hε : 0 < ε) {C : ℕ} (hC : 421 ≤ C) :
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (B : ℕ) [NeZero B] (V T δ η : ℝ), 0 < log B → ε⁻¹ ≤ T → 1 ≤ T →
      log (Fintype.card ι) ≤ T → 0 < δ → δ * (4 * T) ^ C ≤ 1 → 4 * exp (V / 2 - T) ≤ (δ / 8) ^ 2 → 0 ≤ η →
      log (Fintype.card ι) + log B ≤ V * log B → 10000 * √(2 * (η * (V * log B) + 3 * √η)) ≤ √(log B) * δ / 8 →
      ∃ (m : ℕ) (s : Fin (m + 1) → ℝ), (∀ j, 1 ≤ s j) ∧ ∀ {N S : System} {α : Type} [Fintype α] {μ : α → ℝ}
      {Λ : ℝ → Rule N S α} {X : Type} [AddCommGroup X] [Finite X] {q : α → Setoid X} {k : ℕ} {K : α → ℝ},
      ι ≃ X → (∀ a, Dither (q a) B η k (K a)) → N.Exact → S.Exact → IsFlow μ Λ →
      ∃ Ξ : ℕ → Finset X, (∀ i, (Ξ i).Nonempty) ∧
        (∀ i < n, ∀ x ∈ Ξ i, ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (f : Ω → X),
          moved S (slide fun z : Ω × Fin B => f z.1 + z.2.1 • x) (S.oplus (S.oplus 0 (S.whole _ (-((i + 1) / (n + 2)))))
            (blend Λ s X fun a => (N.read (q a) + N.whole X (-1)))) ≤
          2 * √(log B) * (ε + 2 * δ) + 30000 * √(2 * log k)) ∧
        (∑ i ∈ Finset.range n, log (Fintype.card ι / (Ξ i).card)) / (n + 2) ≤
          ∑ a, μ a * K a + 2 * n := by
  intro ι _ _ B _ V T δ η B0 εT T1 hT δ0 δ1 tail η0 hV fano
  obtain ⟨m, s, one, hs⟩ := FiniteCoverTheory.DivisibilityMarkings.Packing.fixed_index n hε hC ι B V T δ η B0 εT T1 hT δ0 δ1 tail η0 hV fano
  exact ⟨m, s, one, fun g D hN hS fl => hs g (fun a => (D a).toAlg) hN.toAlg hS.toAlg fl.toAlg⟩

end ShtukaTheory.Count
