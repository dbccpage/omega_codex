import Gln.GaussianModel.Ramanujan.Pigeonhole.Dephasing

noncomputable section
namespace RamanujanBound
open GaussianFoundations Lin.Sub Finset

variable {L : Lin} {ι κ γ : Type} [Finite ι] [Finite κ] [Finite γ] {β : Type*}

theorem Splits.glue {f : ι → β} {X : L.Sub ι} (h : Splits f X) (x : β → ι → L.M) (m : ∀ b, x b ∈ X) : (fun i => x (f i) i) ∈ X := by
  classical
  have := Fintype.ofFinite ι
  convert sum_mem (t := univ.image f) fun b _ => h {b} _ (m b) using 1
  ext i; simp [Set.indicator_apply]

variable [Ranked L]

namespace Pigeon
variable {A : Type} [AddCommGroup A] [Finite A] (f g : ι → A) (y : GaussianFoundations.Flag (L.Sub ι))

def shifted : GaussianFoundations.Flag (L.Sub (A × ι)) := move (.prodCongrLeft fun i => .addRight (f i)) (rep A y)

def motion : ℝ := normalisedDist (rep A y) (shifted f y)

@[simp] theorem shifted_zero : shifted (0 : ι → A) y = rep A y := by ext; simp [shifted]

theorem normalisedDist_shifted : normalisedDist (shifted f y) (shifted g y) = motion (g - f) y := by
  rw [motion, ← normalisedDist_move (rep A y) _ (.prodCongrLeft fun i => .addRight (f i))]; congr 1
  ext; simp [shifted, add_assoc]

theorem motion_add_sq (h : ∀ a : A, -a = a) : motion (f + g) y ^ 2 ≤ motion f y ^ 2 + motion g y ^ 2 := by
  have := div_le_div_of_nonneg_right (Flag.quadrilateral (shifted 0 y) (shifted f y) (shifted (f + g) y) (shifted g y))
    (Nat.cast_nonneg (Nat.card (A × ι)))
  have n (f : ι → A) : -f = f := funext fun _ => h _
  simp only [add_div, ← normalisedDist_sq, normalisedDist_shifted, sub_zero, add_sub_cancel_left, sub_add_cancel_right, zero_sub] at this
  simp only [sub_eq_add_neg, n, add_comm g] at this; linarith

theorem motion_sum_sq (h : ∀ a : A, -a = a) (s : Finset β) (f : β → ι → A) : motion (∑ b ∈ s, f b) y ^ 2 ≤ ∑ b ∈ s, motion (f b) y ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp [motion]
  | cons a s _ ih => rw [sum_cons, sum_cons]; linarith [motion_add_sq (f a) (∑ b ∈ s, f b) y h]

variable [Complete L]

theorem phase_le_motion : phase f y ≤ motion f y := by
  rw [← phase_rep (κ := A)]
  refine (phase_mono (f := fun p : A × ι => (p.1, p.1 - f p.2)) (by grind) _).trans ((phase_prod_le ..).trans ?_)
  rw [phase_eq_zero fun _ => splits_right _, zero_add]
  exact phase_le fun t => .reindex (by simpa [Equiv.prodCongrLeft] using splits_right _)

theorem motion_le_phase : motion f y ≤ 2 * phase f y := by
  have e : rep A (nearestSplitFlag f y) = shifted f (nearestSplitFlag f y) := Flag.eq_of_le_of_mean_le (fun t x m => by
    simpa [shifted] using fun a => (splits_nearestSplitFlag f y t).glue (fun b i => x (a + b, i)) fun _ => mem_right.1 m _) (by simp [shifted])
  refine (normalisedDist_triangle _ (rep A (nearestSplitFlag f y)) _).trans_eq ?_
  rw [normalisedDist_rep, e, shifted, shifted, normalisedDist_move, normalisedDist_rep, normalisedDist_comm _ y, phase, two_mul]

end Pigeon

variable [Complete L]

open Pigeon in
theorem phase_pi_sq {σ μ : Type} [Finite σ] [Fintype μ] (f : μ → ι → σ → Bool) (y : GaussianFoundations.Flag (L.Sub ι)) :
    phase (fun i l => f l i) y ^ 2 ≤ 4 * ∑ l, phase (f l) y ^ 2 := by
  classical
  let g (l : μ) (i : ι) : μ → σ → ZMod 2 := Pi.single l fun j => (f l i j).toNat
  have inj : ∀ a b : Bool, (a.toNat : ZMod 2) = b.toNat ↔ a = b := by decide
  calc _ ≤ motion (∑ l, g l) y ^ 2 := pow_le_pow_left₀ (by simp)
        ((phase_mono (by simp [g, funext_iff, inj]) y).trans (phase_le_motion ..)) 2
    _ ≤ ∑ l, motion (g l) y ^ 2 := motion_sum_sq y (fun a => by ext; simp) ..
    _ ≤ ∑ l, (2 * phase (f l) y) ^ 2 := sum_le_sum fun l _ => pow_le_pow_left₀ (normalisedDist_nonneg ..)
        ((motion_le_phase ..).trans (by gcongr; exact phase_mono (by simp +contextual [g]) y)) 2
    _ = _ := by norm_num [mul_sum, mul_pow]

theorem phase_rep_equiv (ρ : κ ≃ γ) (f : γ × ι → β) (y : GaussianFoundations.Flag (L.Sub ι)) :
    phase (fun p => f (ρ p.1, p.2)) (rep κ y) = phase f (rep γ y) := by
  conv_rhs => rw [← move_refl y, ← move_rep y ρ, phase_move]
  rfl

theorem phase_rep_snd [Nonempty κ] (f : γ × ι → β) (y : GaussianFoundations.Flag (L.Sub ι)) :
    phase (fun p => f (p.1.2, p.2)) (rep (κ × γ) y) = phase f (rep γ y) := by
  rw [← phase_rep (κ := κ) f, rep_rep, phase_move]; rfl

namespace HardFlag
variable {K : ℝ} {n : ℕ} (H : HardFlag L K n)

theorem phase_bit : phase (fun p => p.1 ∘ H.π p.2) (rep (H.σ → Bool) H.ν) ≤ K / √n := by
  refine le_trans ?_ H.still
  rw [normalisedDist_comm]
  exact (phase_move (question H.π) Prod.fst _).ge.trans (phase_le fun _ => splits_right _)

variable [Nonempty γ]

theorem phase_label (l : γ → H.σ → Bool) : phase (fun p => l p.1 ∘ H.π p.2) (rep γ H.ν) ≤ 2 * (K / √n) := by
  have a := H.phase_bit
  rw [← phase_rep_snd (κ := γ)] at a
  have b := a
  rw [← phase_rep_equiv (.prodComm ..)] at a
  rw [← phase_rep_equiv (κ := (H.σ → Bool) × γ) ⟨fun p => (p.2, fun j => p.1 j ^^ l p.2 j), fun p => (fun j => p.2 j ^^ l p.1 j, p.1),
    fun _ => by simp, fun _ => by simp⟩] at b
  rw [← phase_rep_snd (κ := H.σ → Bool), two_mul]
  refine le_trans (phase_mono ?_ _) ((phase_prod_le ..).trans (add_le_add a b))
  simp +contextual [funext_iff]

theorem phase_reading_le_sqrt [Finite β] {k : ℕ} (c : Nat.card β ≤ 2 ^ k) (l : γ → H.σ → β) :
    phase (fun p => l p.1 ∘ H.π p.2) (rep γ H.ν) ≤ 4 * K * √(k / n) := by
  have := Fintype.ofFinite β
  obtain ⟨e⟩ : Nonempty (β ↪ Fin k → Bool) := Function.Embedding.nonempty_of_card_le (by simpa using c)
  have := (normalisedDist_nonneg ..).trans H.still
  rw [show 4 * K * √(k / n) = 4 * (K / √n) * √k by rw [Real.sqrt_div (by simp)]; ring]
  refine (phase_mono (f := fun p m => (fun j => e (l p.1 j) m) ∘ H.π p.2) (fun p q h => ?_) _).trans
    (le_of_sq_le_sq ((phase_pi_sq ..).trans ?_) (by positivity))
  · exact funext fun i => e.injective (funext fun m => congrFun₂ h m i)
  · calc _ ≤ 4 * ∑ _ : Fin k, (2 * (K / √n)) ^ 2 := by gcongr with m; exacts [phase_nonneg, H.phase_label fun g j => e (l g j) m]
      _ = _ := by simp [mul_pow]; ring

end HardFlag
end RamanujanBound
