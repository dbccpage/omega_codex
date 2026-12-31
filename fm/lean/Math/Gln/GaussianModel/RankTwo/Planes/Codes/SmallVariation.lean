import Gln.GaussianModel.RankTwo.Planes.Shadows.Defs

namespace RankTwoForms.Planes.Shadow.Vary
open GaussianFoundations
variable {α β : Type*} [Preorder α] {h h' : ℝ} {f g k : α → ℝ}

theorem same (f : α → ℝ) : Vary 0 f f := ⟨0, 0, antitone_const, antitone_const, by simp⟩

theorem swap : Vary h f g → Vary h g f
  | ⟨u, v, a, b, e⟩ => ⟨v, u, b, a, fun x => ⟨(e x).2.1, (e x).1, (e x).2.2.symm⟩⟩

theorem weaken : Vary h f g → h ≤ h' → Vary h' f g
  | ⟨u, v, a, b, e⟩, l => ⟨u, v, a, b, fun x => by grind⟩

theorem join : Vary h f g → Vary h' g k → Vary (h + h') f k
  | ⟨u, v, a, b, e⟩, ⟨u', v', a', b', e'⟩ => ⟨_, _, a.add a', b.add b', fun x => by have := e x; have := e' x; grind⟩

theorem divide {c : ℝ} : Vary h f g → 0 ≤ c → Vary (h / c) (f · / c) (g · / c)
  | ⟨u, v, a, b, e⟩, p => ⟨(u · / c), (v · / c), fun _ _ l => div_le_div_of_nonneg_right (a l) p, fun _ _ l => div_le_div_of_nonneg_right (b l) p,
    fun x => ⟨⟨div_nonneg (e x).1.1 p, div_le_div_of_nonneg_right (e x).1.2 p⟩, ⟨div_nonneg (e x).2.1.1 p, div_le_div_of_nonneg_right (e x).2.1.2 p⟩,
      by simp only [← add_div, (e x).2.2]⟩⟩

theorem of_antitone (a : Antitone fun x => g x - f x) (l : ∀ x, g x - f x ∈ Set.Icc 0 h) : Vary h f g :=
  ⟨_, 0, a, antitone_const, fun x => ⟨l x, ⟨le_rfl, (l x).1.trans (l x).2⟩, by simp⟩⟩

theorem of_units (a : Antitone f) (l : ∀ x, f x ∈ Set.Icc 0 h) (c d : ℝ) : Vary (h * |d⁻¹ - c⁻¹|) (f · / c) (f · / d) := by
  wlog o : c⁻¹ ≤ d⁻¹ generalizing c d
  · exact abs_sub_comm d⁻¹ c⁻¹ ▸ (this d c (le_of_not_ge o)).swap
  have o := sub_nonneg.2 o
  refine of_antitone ?_ fun x => ?_ <;> simp only [div_eq_mul_inv, ← mul_sub, abs_of_nonneg o]
  exacts [a.mul_const o, ⟨mul_nonneg (l x).1 o, mul_le_mul_of_nonneg_right (l x).2 o⟩]

variable [Lattice β] [OrderBot β] [RankLattice β] {E E' : α → β} {C C' N : β}

theorem of_le (m : Monotone E) (l : C ≤ C') : Vary (exc C' C) (fun x => exc C (E x)) fun x => exc C' (E x) := by
  have e x : exc C' (E x) - exc C (E x) = exc C' (C ⊔ E x) := by simp only [exc, ← sup_assoc, sup_eq_left.2 l]; ring
  refine of_antitone (fun x y k => ?_) fun x => ?_ <;> simp only [e]
  exacts [excess_mono₃ le_rfl (sup_le_sup_left (m k) _), ⟨exc_nonneg .., excess_mono₃ le_rfl le_sup_left⟩]

theorem of_dist (m : Monotone E) (C C' : β) : Vary (dist C C') (fun x => exc C (E x)) fun x => exc C' (E x) :=
  ((of_le m (le_sup_left (b := C'))).join (of_le m le_sup_right).swap).weaken (by simp [dist_eq_excess_add_excess, exc, sup_comm C' C]; linarith)

theorem of_inf (m : Monotone E) (m' : Monotone E') (e : ∀ x, E x ⊓ N = E' x ⊓ N) (C : β) :
    Vary (exc C N) (fun x => exc C (E x)) fun x => exc C (E' x) := by
  have b Z : exc C N - exc (C ⊓ Z) N ∈ Set.Icc 0 (exc C N) := ⟨sub_nonneg.2 (excess_mono₃ inf_le_left le_rfl), by simp⟩
  refine ⟨fun x => exc C N - exc (C ⊓ E' x) N, fun x => exc C N - exc (C ⊓ E x) N, fun x y l => ?_, fun x y l => ?_, fun x => ⟨b _, b _, ?_⟩⟩
  · exact sub_le_sub_left (excess_mono₃ (inf_le_inf_left _ (m' l)) le_rfl) _
  · exact sub_le_sub_left (excess_mono₃ (inf_le_inf_left _ (m l)) le_rfl) _
  · simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc, e]; ring

end RankTwoForms.Planes.Shadow.Vary
