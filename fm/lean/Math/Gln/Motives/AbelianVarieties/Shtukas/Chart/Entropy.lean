import Gln.Motives.AbelianVarieties.Shtukas.PrimesAndReadings.SpacesOfReadings
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory

variable {Ω α β : Type} [Finite Ω] [Nonempty Ω]

def conditionalEntropy (q q' : Setoid Ω) : ℝ := ent (q ⊓ q') - ent q'

theorem System.dist_read_le (S : System) {q q' : Setoid Ω} (h : IsEquipartitionReading₂ q) (h' : IsEquipartitionReading₂ q') :
    dist (S.read q) (S.read q') ≤ 10000 * √(conditionalEntropy q q' + conditionalEntropy q' q) :=
  (S.dist_read h h').trans_eq <| by rw [conditionalEntropy, conditionalEntropy, inf_comm q']; congr 2; ring

open Classical Finset in
theorem conditionalEntropy_le_gibbs [Fintype Ω] (f : Ω → α) (g : Ω → β) (w : α → β → ℝ) (pos : ∀ a b, 0 < w a b) {K : ℝ}
    (sum : ∀ x, ∑ a ∈ image f {y | g y = g x}, w a (g x) ≤ K) :
    conditionalEntropy (Setoid.ker f) (Setoid.ker g) ≤ K - 1 + (∑ x, -Real.log (w (f x) (g x))) / Nat.card Ω := by
  let n (q : Setoid Ω) (x : Ω) : ℝ := Nat.card {y // q x y}
  have npos (q x) : 0 < n q x := Nat.cast_pos.2 (have : Nonempty {y // q x y} := ⟨x, q.refl x⟩; Nat.card_pos)
  have N : (0 : ℝ) < Nat.card Ω := Nat.cast_pos.2 Nat.card_pos
  have card (q x) (s : Finset Ω) (h : ∀ y, y ∈ s ↔ q x y) : n q x = #s := congrArg (Nat.cast (R := ℝ)) (Nat.subtype_card s h)
  set q := Setoid.ker f ⊓ Setoid.ker g
  have total : ∑ x, n (Setoid.ker g) x * (w (f x) (g x) / n q x) ≤ Nat.card Ω * K := by
    calc _ = ∑ x, ∑ z with g x = g z, w (f x) (g x) / n q x := sum_congr rfl fun x _ => by
            rw [sum_const, nsmul_eq_mul, card _ x {z | g x = g z} (by simp)]
      _ = ∑ z, ∑ x with g x = g z, w (f x) (g x) / n q x := sum_comm' (by simp)
      _ ≤ ∑ _z : Ω, K := sum_le_sum fun z _ => le_of_eq_of_le (sum_image' _ fun x hx => ?_).symm (sum z)
      _ = _ := by simp
    have e : g x = g z := by simpa using hx
    have (y) (hy : y ∈ ({y | g y = g z} : Finset Ω).filter (f · = f x)) :
        n q y = #(({y | g y = g z} : Finset Ω).filter (f · = f x)) := card _ _ _ fun u => by
      change _ ↔ f y = f u ∧ g y = g u
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      grind
    have nx := this x (by simp [e])
    rw [sum_congr rfl (g := fun _ => w (f x) (g z) / n q x), sum_const, nsmul_eq_mul, ← nx, mul_div_cancel₀ _ (npos q x).ne']
    intro y hy
    rw [this y hy, nx, (mem_filter.1 hy).2, (mem_filter.1 (mem_filter.1 hy).1).2]
  have each (x) : Real.log (Nat.card Ω / n q x) - Real.log (Nat.card Ω / n (Setoid.ker g) x) ≤
      n (Setoid.ker g) x * (w (f x) (g x) / n q x) - 1 + -Real.log (w (f x) (g x)) := by
    have a := npos q x; have b := npos (Setoid.ker g) x; have c := pos (f x) (g x)
    have := Real.log_le_sub_one_of_pos (mul_pos b (div_pos c a))
    rw [Real.log_mul b.ne' (div_pos c a).ne', Real.log_div c.ne' a.ne'] at this
    rw [Real.log_div N.ne' a.ne', Real.log_div N.ne' b.ne']
    linarith
  have all := sum_le_sum (s := univ) fun x _ => each x
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, ← Nat.card_eq_fintype_card, nsmul_one] at all
  rw [conditionalEntropy, ent, ent, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← sub_div, div_le_iff₀ N, add_mul,
    div_mul_cancel₀ _ N.ne']
  exact all.trans (by linarith)

open Classical Finset in
omit [Finite Ω] in
private theorem card_image_le_of_ncard_le₂ [Fintype Ω] {f : Ω → α} {g : Ω → β} {m : ℕ} (few : ∀ x, (f '' {y | g y = g x}).ncard ≤ m) :
    (1 : ℝ) ≤ m ∧ ∀ x, (#(image f {y | g y = g x}) : ℝ) ≤ m := by
  have this (x : Ω) : #(image f {y | g y = g x}) ≤ m := by
    rw [← Set.ncard_coe_finset]; simpa only [coe_image, coe_filter_univ] using few x
  obtain ⟨x⟩ := ‹Nonempty Ω›
  exact ⟨Nat.one_le_cast.2 (le_trans (card_pos.2 ⟨f x, mem_image_of_mem _ (by simp)⟩) (this x)), fun x => Nat.cast_le.2 (this x)⟩

theorem conditionalEntropy_le_log (f : Ω → α) (g : Ω → β) {m : ℕ} (few : ∀ x, (f '' {y | g y = g x}).ncard ≤ m) :
    conditionalEntropy (Setoid.ker f) (Setoid.ker g) ≤ Real.log m := by
  have := Fintype.ofFinite Ω
  obtain ⟨one, few⟩ := card_image_le_of_ncard_le₂ few
  refine (conditionalEntropy_le_gibbs f g (fun _ _ => (m : ℝ)⁻¹) (fun _ _ => by positivity) (K := 1) fun x => ?_).trans (by simp)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact div_le_one_of_le₀ (few x) (by positivity)

theorem conditionalEntropy_le_fano (f : Ω → α) (g : Ω → β) (h : β → α) {m : ℕ} {δ : ℝ} (few : ∀ x, (f '' {y | g y = g x}).ncard ≤ m)
    (rare : ({x | f x ≠ h (g x)}.ncard : ℝ) ≤ δ * Nat.card Ω) :
    conditionalEntropy (Setoid.ker f) (Setoid.ker g) ≤ δ * Real.log m + 3 * √δ := by
  classical
  have := Fintype.ofFinite Ω
  obtain ⟨one, few⟩ := card_image_le_of_ncard_le₂ few
  have N : (0 : ℝ) < Nat.card Ω := Nat.cast_pos.2 Nat.card_pos
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans rare) N
  have lm := Real.log_nonneg one
  have key (ε : ℝ) (hε : 0 < ε) : conditionalEntropy (Setoid.ker f) (Setoid.ker g) ≤ ε + δ * (Real.log m + ε⁻¹) := by
    refine (conditionalEntropy_le_gibbs f g (fun a b => if a = h b then 1 else ε / m) (fun _ _ => by positivity) (K := 1 + ε) fun x => ?_).trans ?_
    · refine (Finset.sum_le_sum (g := fun a => (if a = h (g x) then 1 else 0) + ε / m) fun a _ => ?_).trans ?_
      · have : 0 ≤ ε / m := by positivity
        split_ifs <;> linarith
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul]
      refine add_le_add (by split_ifs <;> simp) ((mul_le_mul_of_nonneg_right (few x) (by positivity)).trans_eq ?_)
      field_simp
    rw [add_sub_cancel_left, add_le_add_iff_left, div_le_iff₀ N, mul_right_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right rare (by positivity))
    rw [← Finset.coe_filter_univ, Set.ncard_coe_finset, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases e : f x = h (g x)
    · simp [e]
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hε)
    rw [Real.log_inv] at this
    simp only [e, ↓reduceIte, ne_eq, not_false_eq_true]
    rw [Real.log_div hε.ne' (by positivity)]
    linarith
  rcases hδ.eq_or_lt with rfl | hδ
  · exact le_of_forall_pos_le_add fun ε hε => by simpa using key ε hε
  have s := Real.sqrt_pos.2 hδ
  have e : δ * (√δ)⁻¹ = √δ := Real.div_sqrt
  linarith [key _ s]

namespace System
variable (S : System) {f : Ω → α} {g : Ω → β} {m : ℕ}

theorem dist_read_le_sqrt_log₂ (hf : IsEquipartitionReading₂ (Setoid.ker f)) (hg : IsEquipartitionReading₂ (Setoid.ker g))
    (few : ∀ x, (f '' {y | g y = g x}).ncard ≤ m) (few' : ∀ x, (g '' {y | f y = f x}).ncard ≤ m) :
    dist (S.read (Setoid.ker f)) (S.read (Setoid.ker g)) ≤ 10000 * √(2 * Real.log m) :=
  (S.dist_read_le hf hg).trans <| by gcongr; linarith [conditionalEntropy_le_log f g few, conditionalEntropy_le_log g f few']

theorem dist_read_le_sqrt_log_of_entropy_eq₂ (hf : IsEquipartitionReading₂ (Setoid.ker f)) (hg : IsEquipartitionReading₂ (Setoid.ker g))
    (e : ent (Setoid.ker f) = ent (Setoid.ker g)) (few : ∀ x, (f '' {y | g y = g x}).ncard ≤ m) :
    dist (S.read (Setoid.ker f)) (S.read (Setoid.ker g)) ≤ 10000 * √(2 * Real.log m) := by
  have := conditionalEntropy_le_log f g few
  rw [conditionalEntropy] at this
  exact (S.dist_read hf hg).trans (by gcongr 10000 * √?_; linarith)

theorem dist_read_fano (hf : IsEquipartitionReading₂ (Setoid.ker f)) (hg : IsEquipartitionReading₂ (Setoid.ker g)) (h : β → α) {δ : ℝ}
    (few : ∀ x, (f '' {y | g y = g x}).ncard ≤ m) (rare : ({x | f x ≠ h (g x)}.ncard : ℝ) ≤ δ * Nat.card Ω) :
    dist (S.read (Setoid.ker f)) (S.read (Setoid.ker g)) ≤
      10000 * √(2 * (δ * Real.log m + 3 * √δ) + ent (Setoid.ker g) - ent (Setoid.ker f)) := by
  have := conditionalEntropy_le_fano f g h few rare
  rw [conditionalEntropy] at this
  exact (S.dist_read hf hg).trans (by gcongr 10000 * √?_; linarith)

end System
end ShtukaTheory
