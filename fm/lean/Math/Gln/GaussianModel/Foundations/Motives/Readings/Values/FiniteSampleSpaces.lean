import Mathlib

noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Function Finset
open scoped BigOperators
variable {Ω Ω' α β S : Type} {p q r : Ω → Prop} {f : Ω → α}

def pr (p : Ω → Prop) : ℝ := Nat.card {x // p x} / Nat.card Ω

def Uniform (f : Ω → α) : Prop := ∀ p : α → Prop, pr (fun x => p (f x)) = pr p

theorem prob_nonneg₇ (p : Ω → Prop) : 0 ≤ pr p := by unfold pr; positivity
theorem prob_congr₈ (h : ∀ x, p x ↔ q x) : pr p = pr q := congrArg pr (funext fun x => propext (h x))
@[simp] theorem prob_false₂ : pr (fun _ : Ω => False) = 0 := by simp [pr]
@[simp] theorem prob_single (a : Ω) : pr (· = a) = (Nat.card Ω : ℝ)⁻¹ := by simp [pr]

theorem prob_eq_expect₃ [Fintype Ω] (p : Ω → Prop) [DecidablePred p] : pr p = 𝔼 x, if p x then 1 else 0 := by
  simp [pr, expect_eq_sum_div_card, Fintype.card_subtype]

theorem Uniform.comp {g : α → β} (k : Uniform g) (h : Uniform f) : Uniform fun x => g (f x) := fun p => (h (p <| g ·)).trans (k p)
theorem Uniform.equiv (e : Ω ≃ α) : Uniform e := fun p => by rw [pr, pr, Nat.card_congr e, Nat.card_congr e.subtypeEquivOfSubtype]
theorem Uniform.fibre (h : Uniform f) (a) : pr (f · = a) = (Nat.card α : ℝ)⁻¹ := (h (· = a)).trans (prob_single a)

theorem Uniform.of_comp {g : α → β} (h : Uniform f) (k : Uniform fun x => g (f x)) : Uniform g := fun p => (h (p <| g ·)).symm.trans (k p)

theorem prob_prod₂ (p : Ω → Prop) (q : Ω' → Prop) : pr (fun x : Ω × Ω' => p x.1 ∧ q x.2) = pr p * pr q := by
  simp [pr, Nat.card_congr (Equiv.subtypeProdEquivProd (p := p) (q := q)), mul_div_mul_comm]

theorem prob_pi₃ [Fintype α] (p : α → Ω → Prop) : pr (fun x : α → Ω => ∀ i, p i (x i)) = ∏ i, pr (p i) := by
  simp [pr, Nat.card_congr (Equiv.subtypePiEquivPi (p := p)), Nat.card_pi]

variable [Finite Ω] [Finite Ω']

theorem prob_mono₈ (h : ∀ x, p x → q x) : pr p ≤ pr q := by
  unfold pr; gcongr; exact Nat.card_mono (Set.toFinite _) h

@[simp] theorem prob_true₃ [Nonempty Ω] : pr (fun _ : Ω => True) = 1 := by simp [pr, Nat.card_pos.ne']

theorem prob_pos₅ {x} (h : p x) : 0 < pr p :=
  have : Nonempty Ω := ⟨x⟩; have : Nonempty {x // p x} := ⟨x, h⟩; div_pos (mod_cast Nat.card_pos) (mod_cast Nat.card_pos)

theorem prob_and_add_prob_and_not (p q : Ω → Prop) : pr (fun x => p x ∧ q x) + pr (fun x => p x ∧ ¬q x) = pr p := by
  classical
  have := Fintype.ofFinite Ω
  simp only [prob_eq_expect₃, ← expect_add_distrib]; exact expect_congr rfl fun x _ => by grind

theorem prob_not₄ [Nonempty Ω] (p : Ω → Prop) : pr (¬p ·) = 1 - pr p := by simpa [eq_sub_iff_add_eq'] using prob_and_add_prob_and_not (fun _ => True) p

theorem prob_le_add₄ (h : ∀ x, p x → q x ∨ r x) : pr p ≤ pr q + pr r :=
  prob_and_add_prob_and_not p q ▸ add_le_add (prob_mono₈ (by grind)) (prob_mono₈ (by grind))

theorem sum_prob_fiber [Fintype α] (f : Ω → α) (p : Ω → Prop) : ∑ a, pr (fun x => p x ∧ f x = a) = pr p := by
  classical
  have := Fintype.ofFinite Ω
  simp only [prob_eq_expect₃, ← expect_sum_comm]; exact expect_congr rfl fun x _ => by by_cases h : p x <;> simp [h]

theorem prob_exists_le_sum [Fintype α] (p : α → Ω → Prop) : pr (fun x => ∃ a, p a x) ≤ ∑ a, pr (p a) := by
  simp only [pr, ← sum_div]; gcongr; rw [← Nat.cast_sum, ← Nat.card_sigma, Nat.cast_le]
  exact Nat.card_le_card_of_surjective (fun x => ⟨x.2, x.1, x.2.2⟩) fun ⟨x, a, h⟩ => ⟨⟨a, x, h⟩, rfl⟩

theorem fubini_pr_prod_eq_expect_pr [Fintype α] (p : α × Ω → Prop) : pr p = 𝔼 a, pr fun x => p (a, x) := by
  classical
  have := Fintype.ofFinite Ω
  simp only [prob_eq_expect₃, ← univ_product_univ, expect_product]

theorem markov_mul_pr_le_pr (p : Ω' × Ω → Prop) (c : ℝ) : c * pr (fun a => c < pr fun x => p (a, x)) ≤ pr p := by
  have := Fintype.ofFinite Ω'
  rw [fubini_pr_prod_eq_expect_pr p, prob_eq_expect₃, mul_expect]; gcongr; split_ifs with h <;> simp [prob_nonneg₇, le_of_lt, h]

theorem markov_pr_le_add_pr [Nonempty Ω] [Nonempty Ω'] (p : Ω' × Ω → Prop) {c : ℝ} (h : 0 ≤ c) : pr p ≤ c + pr fun a => c < pr fun x => p (a, x) := by
  have := Fintype.ofFinite Ω'
  rw [fubini_pr_prod_eq_expect_pr p, prob_eq_expect₃, ← sub_le_iff_le_add, ← expect_sub_distrib]
  refine expect_le univ_nonempty fun a _ => ?_
  split_ifs <;> linarith [prob_not₄ fun x => p (a, x), prob_nonneg₇ fun x => ¬p (a, x)]

namespace Uniform

theorem of_fibre [Finite α] (h : ∀ a, pr (f · = a) = (Nat.card α : ℝ)⁻¹) : Uniform f := fun p => by
  have := Fintype.ofFinite α
  rw [← sum_prob_fiber f, ← sum_prob_fiber id p]; refine sum_congr rfl fun a _ => ?_
  rw [prob_congr₈ (q := fun x => p a ∧ f x = a) (by grind), prob_congr₈ (Ω := α) (q := fun x => p a ∧ x = a) (by grind)]
  by_cases k : p a <;> simp [k, h]

theorem fst [Nonempty Ω'] : Uniform (Prod.fst : α × Ω' → α) := fun p => by simpa using prob_prod₂ p fun _ : Ω' => True
theorem snd [Nonempty Ω'] : Uniform (Prod.snd : Ω' × α → α) := fun p => by simpa using prob_prod₂ (fun _ : Ω' => True) p

theorem prod [Finite α] [Finite β] {g : Ω' → β} (h : Uniform f) (k : Uniform g) : Uniform fun x : Ω × Ω' => (f x.1, g x.2) :=
  of_fibre fun a => by simpa [Prod.ext_iff, h.fibre, k.fibre, mul_comm] using prob_prod₂ (f · = a.1) (g · = a.2)

theorem pi [Finite α] [Finite β] (h : Uniform f) : Uniform fun (x : β → Ω) i => f (x i) :=
  have := Fintype.ofFinite β
  of_fibre fun a => by simpa [funext_iff, h.fibre, Nat.card_fun] using prob_pi₃ fun i x => f x = a i

theorem restrict [Nonempty Ω] [Finite β] {e : α → β} (h : Injective e) : Uniform fun (x : β → Ω) i => x (e i) := by
  classical
  have a := fst.comp (equiv (Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) fun _ => Ω))
  have b := (equiv ((Equiv.ofInjective e h).symm.arrowCongr (.refl Ω))).comp a
  exact b

theorem surjective [Finite α] {Ω : Type} {f : Ω → α} (h : Uniform f) : Surjective f := fun a => by
  by_contra! n; exact (prob_pos₅ (p := (· = a)) rfl).ne (by simp only [← h (· = a), n, prob_false₂])

end Uniform

theorem exists_coupling (c : Nat.card Ω = Nat.card Ω') (f : Ω → α) (g : Ω' → α) : ∃ e : Ω ≃ Ω', ∀ a x,
    (pr (f · = a) ≤ pr (g · = a) → f x = a → g (e x) = a) ∧ (pr (g · = a) ≤ pr (f · = a) → g (e x) = a → f x = a) := by
  classical
  have : Nonempty (Ω ≃ Ω') := Finite.card_eq.1 c
  obtain ⟨e, max⟩ := Finite.exists_max (α := Ω ≃ Ω') (β := ℕ) fun e => {x : Ω | f x = g (e x)}.ncard
  have key a x y (hx : f x = a ∧ ¬g (e x) = a) (hy : g (e y) = a ∧ ¬f y = a) : False := by
    have : {z | f z = g (e z)} ⊂ {z | f z = g (e (Equiv.swap x y z))} := by
      refine ⟨fun z (h : f z = g (e z)) => ?_, fun h => hx.2 ((@h x (by simp [hx.1, hy.1])).symm.trans hx.1)⟩
      rwa [Set.mem_ofPred_eq, Equiv.swap_apply_of_ne_of_ne] <;> rintro rfl; exacts [hx.2 (h ▸ hx.1), hy.2 (h ▸ hy.1)]
    exact (Set.ncard_lt_ncard this (Set.toFinite _)).not_ge (by simpa only [Equiv.trans_apply] using max ((Equiv.swap x y).trans e))
  refine ⟨e, fun a x => ?_⟩
  have u := prob_and_add_prob_and_not (f · = a) fun x => g (e x) = a
  have v := prob_and_add_prob_and_not (fun x => g (e x) = a) (f · = a)
  rw [Uniform.equiv e (g · = a), prob_congr₈ fun x => and_comm (b := f x = a)] at v
  constructor <;> intro l h <;> by_contra n
  · have : 0 < pr fun x => f x = a ∧ ¬g (e x) = a := prob_pos₅ (x := x) ⟨h, n⟩
    have : pr (fun x => g (e x) = a ∧ ¬f x = a) ≤ 0 := (prob_mono₈ fun y => key a x y ⟨h, n⟩).trans_eq prob_false₂
    linarith
  · have : 0 < pr fun x => g (e x) = a ∧ ¬f x = a := prob_pos₅ (x := x) ⟨h, n⟩
    have : pr (fun x => f x = a ∧ ¬g (e x) = a) ≤ 0 := (prob_mono₈ fun y k => key a y x k ⟨h, n⟩).trans_eq prob_false₂
    linarith

theorem Uniform.exists_equiv {g : Ω' → α} (h : Uniform f) (k : Uniform g) (c : Nat.card Ω = Nat.card Ω') : ∃ e : Ω ≃ Ω', ∀ x, g (e x) = f x :=
  (exists_coupling c f g).imp fun _ e x => (e _ x).1 (by rw [h.fibre, k.fibre]) rfl

theorem exists_rare [Finite S] [Nonempty Ω'] (c : Nat.card Ω = Nat.card (Ω' × S)) (o : S) (h : pr p ≤ (Nat.card S : ℝ)⁻¹) :
    ∃ e : Ω ≃ Ω' × S, ∀ x, p x → (e x).2 = o :=
  (exists_coupling c p (·.2 = o)).imp fun _ e x => by simpa using (e True x).1 (by simpa [Uniform.snd.fibre])

theorem exists_uniform [Nonempty Ω] [Finite α] {g : Ω → Ω'} {u : Ω' → α} (hf : Uniform f) (hg : Uniform g) (hu : Uniform u) (φ : Ω' → α) :
    ∃ ψ, Uniform ψ ∧ pr (fun x => f x ≠ ψ (g x)) ≤ 2 * pr fun x => f x ≠ φ (g x) := by
  have := Fintype.ofFinite α
  obtain ⟨e, h⟩ := exists_coupling rfl φ u
  have l : pr (fun x => f x = φ (g x)) ≤ pr fun x => φ x = u (e x) := by
    rw [← sum_prob_fiber f, ← sum_prob_fiber φ]; gcongr with a
    obtain l | l := le_total (pr (φ · = a)) (pr (u · = a))
    · rw [← hg]; exact prob_mono₈ fun x => by have := (h a (g x)).1 l; grind
    · refine (prob_mono₈ fun _ => And.right).trans (.trans ?_ (prob_mono₈ (p := fun x => u (e x) = a) fun x => by have := (h a x).2 l; grind))
      rw [hf.fibre, (hu.comp (.equiv e)).fibre]
  refine ⟨_, hu.comp (.equiv e), (prob_le_add₄ (q := fun x => f x ≠ φ (g x)) (r := fun x => φ (g x) ≠ u (e (g x))) (by grind)).trans ?_⟩
  rw [← hg] at l; simp only [Ne, prob_not₄]; linarith

attribute [irreducible] pr

end GaussianFoundations.Motives.Readings.Values
