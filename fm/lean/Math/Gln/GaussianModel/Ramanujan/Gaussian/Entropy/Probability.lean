import Gln.GaussianModel.Ramanujan.Gaussian.Entropy.Defs

noncomputable section
namespace RamanujanBound.Entropy
open Function Real
open scoped BigOperators

variable {Ω Ω' α β κ μ ι : Type*} [Fintype Ω] [Fintype Ω']

section
variable (E F : Ω → Prop)

theorem probability_eq_expect [DecidablePred E] : pr E = 𝔼 x, if E x then (1 : ℝ) else 0 := by unfold pr; congr!

theorem probability_eq_card_div : pr E = Nat.card {x // E x} / Fintype.card Ω := by
  classical simp [probability_eq_expect, Fintype.expect_eq_sum_div_card, Fintype.card_subtype]

@[simp] theorem probability_false : pr (fun _ : Ω => False) = 0 := by simp [pr]
@[simp] theorem probability_true [Nonempty Ω] : pr (fun _ : Ω => True) = 1 := by simp [pr]
theorem probability_nonneg : 0 ≤ pr E := by rw [probability_eq_card_div]; positivity

variable {E F} in
theorem probability_mono (h : ∀ x, E x → F x) : pr E ≤ pr F := Finset.expect_le_expect fun x _ => by split_ifs <;> simp_all

theorem probability_le_one : pr E ≤ 1 := by
  cases isEmpty_or_nonempty Ω
  · simp [pr]
  · exact (probability_mono fun _ _ => trivial).trans probability_true.le

variable {E F} in
theorem probability_lt_probability (h : ∀ x, E x → F x) (x) (e : ¬E x) (f : F x) : pr E < pr F :=
  Finset.expect_lt_expect (fun x _ => by split_ifs <;> simp_all) ⟨x, by simp [e, f]⟩

variable {E} in
theorem probability_pos (x) (h : E x) : 0 < pr E := probability_false.ge.trans_lt (probability_lt_probability (by simp) x id h)

theorem probability_not [Nonempty Ω] : pr (¬E ·) = 1 - pr E := by
  rw [← probability_true (Ω := Ω), pr, pr, pr, ← Finset.expect_sub_distrib]
  exact Finset.expect_congr rfl fun x _ => by by_cases h : E x <;> simp [h]

theorem probability_or_le : pr (fun x => E x ∨ F x) ≤ pr E + pr F := by
  rw [pr, pr, pr, ← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun x _ => by split_ifs <;> simp_all

theorem probability_exists_le_sum [Fintype ι] (E : ι → Ω → Prop) : pr (fun x => ∃ i, E i x) ≤ ∑ i, pr (E i) := by
  simp only [pr, ← Finset.expect_sum_comm]
  exact Finset.expect_le_expect fun x _ => by split_ifs <;> simp_all [Finset.Nonempty]

theorem mul_probability_le_expect {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) (a : ℝ) : a * pr (a ≤ f ·) ≤ 𝔼 x, f x := by
  rw [pr, Finset.mul_expect]
  exact Finset.expect_le_expect fun x _ => by split_ifs <;> simp [*]

theorem probability_mul_eq_expect [DecidablePred E] (a : ℝ) : pr E * a = 𝔼 x, if E x then a else 0 := by simp [probability_eq_expect, Finset.expect_mul]

variable {E} in
theorem sum_probability_mul_eq_expect [DecidablePred E] {k : Ω → α} {s : Finset α} (h : ∀ x, E x → k x ∈ s) (g : α → ℝ) :
    ∑ a ∈ s, pr (fun x => k x = a ∧ E x) * g a = 𝔼 x, if E x then g (k x) else 0 := by
  classical
  simp only [probability_mul_eq_expect, ← Finset.expect_sum_comm]
  exact Finset.expect_congr rfl fun x _ => by by_cases e : E x <;> simp [e, h]

variable {E} in
theorem sum_probability_fibre {k : Ω → α} {s : Finset α} (h : ∀ x, E x → k x ∈ s) : ∑ a ∈ s, pr (fun x => k x = a ∧ E x) = pr E := by
  classical simpa only [mul_one, ← probability_eq_expect] using sum_probability_mul_eq_expect h fun _ => 1

theorem Lens.expect_eq [Nonempty Ω'] (l : Lens Ω Ω') (f : Ω → ℝ) : 𝔼 x, f x = 𝔼 x, 𝔼 a, f (l.set a x) := by
  have i : Involutive fun p : Ω × Ω' => (l.set p.2 p.1, l.get p.1) := fun _ => by simp
  simpa [← Finset.univ_product_univ, Finset.expect_product] using
    (Fintype.expect_bijective _ i.bijective (fun p => f (l.set p.2 p.1)) (f ·.1) fun _ => rfl).symm

theorem Lens.probability_eq_expect_lens [Nonempty Ω'] (l : Lens Ω Ω') : pr E = 𝔼 x, pr fun a => E (l.set a x) := l.expect_eq _

theorem probability_pi_eq_prod [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (E : ∀ i, Ω i → Prop) :
    pr (fun x : ∀ i, Ω i => ∀ i, E i (x i)) = ∏ i, pr (E i) := by
  simp [probability_eq_card_div, Nat.card_congr (Equiv.subtypePiEquivPi (p := E)), Nat.card_pi]
end

theorem ent_congr {k : Ω → α} {k' : Ω → β} (e : ∀ x y, k x = k y ↔ k' x = k' y) : ent k = ent k' := by simp only [ent, e]

theorem ent_id : ent (id : Ω → Ω) = logb 2 (Fintype.card Ω) := by cases isEmpty_or_nonempty Ω <;> simp [ent, probability_eq_card_div]

def Uniform (f : Ω → Ω') : Prop := ∀ g : Ω' → ℝ, 𝔼 x, g (f x) = 𝔼 y, g y

namespace Uniform
variable {f : Ω → Ω'} (h : Uniform f) (k : Ω' → α) (k' : Ω' → β)
include h

theorem probability_comp_eq (E : Ω' → Prop) : pr (fun x => E (f x)) = pr E := by unfold pr; rw [← h]

theorem ent_eq : ent (fun x => k (f x)) = ent k := by
  rw [ent, ent, ← h]; congr! 3 with x; exact h.probability_comp_eq (k · = k (f x))

theorem given_eq : given (fun x => k (f x)) (fun x => k' (f x)) = given k k' := congr($(h.ent_eq fun x => (k x, k' x)) - $(h.ent_eq k'))
theorem info_eq : info (fun x => k (f x)) (fun x => k' (f x)) = info k k' := by rw [info, info, h.ent_eq, h.given_eq]
theorem gap_eq : gap (fun x => k (f x)) (fun x => k' (f x)) = gap k k' := by rw [gap, gap, h.given_eq, h.given_eq]
theorem ent_self : ent f = logb 2 (Fintype.card Ω') := (h.ent_eq id).trans ent_id

end Uniform

theorem uniform_iff [Nonempty Ω] {f : Ω → Ω'} : Uniform f ↔ ∀ y, pr (f · = y) = (Fintype.card Ω' : ℝ)⁻¹ := by
  refine ⟨fun h y => (h.probability_comp_eq (· = y)).trans (by simp [probability_eq_card_div]), fun h g => ?_⟩
  rw [Fintype.expect_eq_sum_div_card g, Finset.sum_div]
  simpa [h, inv_mul_eq_div] using (sum_probability_mul_eq_expect (E := fun _ => True) (k := f) (s := .univ) (by simp) g).symm

theorem uniform_equiv (e : Ω ≃ Ω') : Uniform e := fun _ => Fintype.expect_equiv e _ _ fun _ => rfl
theorem uniform_fst [Nonempty Ω'] : Uniform (Prod.fst : Ω × Ω' → Ω) := fun g => by simp [← Finset.univ_product_univ, Finset.expect_product]
theorem uniform_snd [Nonempty Ω] : Uniform (Prod.snd : Ω × Ω' → Ω') := fun g => by simp [← Finset.univ_product_univ, Finset.expect_product]

theorem Lens.uniform [Nonempty Ω] (l : Lens Ω Ω') : Uniform l.get := fun g => by
  have := Nonempty.map l.get ‹_›
  rw [l.expect_eq]; simp

end RamanujanBound.Entropy
