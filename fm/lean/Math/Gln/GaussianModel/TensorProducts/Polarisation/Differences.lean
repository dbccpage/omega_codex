import Gln.GaussianModel.TensorProducts.Polarisation.DominatedProducts

noncomputable section
namespace GaussianTensorProducts.Polar
open Grand.Limit Finset

variable {X A : Type*}

variable (X) in
structure MaxClosedConvexSet where
  Mem : (X → ℝ) → Prop
  centre : X → ℝ
  mem : Mem centre
  mix {H K : X → ℝ} {t : ℝ} : Mem H → Mem K → 0 ≤ t → t ≤ 1 → Mem fun x => t * H x + (1 - t) * K x
  sup {H K : X → ℝ} : Mem H → Mem K → Mem fun x => max (H x) (K x)

namespace MaxClosedConvexSet
variable (𝒦 : MaxClosedConvexSet X) {S T : Set X} {u v H K : X → ℝ} {Q Q' c : ℝ}

def Diff (S : Set X) (Q : ℝ) (u : X → ℝ) : Prop := 0 ≤ Q ∧ ∃ a b, 𝒦.Mem a ∧ 𝒦.Mem b ∧ ∀ x ∈ S, u x = Q * (a x - b x)

variable {𝒦}

theorem exists_add (a : 𝒦.Mem H) (b : 𝒦.Mem K) (p : 0 ≤ Q) (q : 0 ≤ Q') : ∃ L, 𝒦.Mem L ∧ ∀ x, (Q + Q') * L x = Q * H x + Q' * K x := by
  obtain z | z := (add_nonneg p q).eq_or_lt
  · exact ⟨H, a, by simp [show Q = 0 by linarith, show Q' = 0 by linarith]⟩
  exact ⟨_, 𝒦.mix a b (div_nonneg p z.le) ((div_le_one z).2 (by linarith)), fun x => by field_simp; ring⟩

namespace Diff

theorem of_mem (a : 𝒦.Mem H) (b : 𝒦.Mem K) (z : 0 ≤ Q) (e : ∀ x ∈ S, u x = Q * (H x - K x)) : 𝒦.Diff S Q u := ⟨z, H, K, a, b, e⟩
theorem zero (z : 0 ≤ Q) : 𝒦.Diff S Q fun _ => 0 := of_mem 𝒦.mem 𝒦.mem z (by simp)
theorem congr : 𝒦.Diff S Q u → (∀ x ∈ S, u x = v x) → 𝒦.Diff S Q v | ⟨z, _, _, a, b, e⟩, f => of_mem a b z fun x m => (f x m).symm.trans (e x m)
theorem on : 𝒦.Diff .univ Q u → 𝒦.Diff S Q u | ⟨z, _, _, a, b, e⟩ => of_mem a b z fun x _ => e x trivial
theorem neg : 𝒦.Diff S Q u → 𝒦.Diff S Q fun x => -u x | ⟨z, _, _, a, b, e⟩ => of_mem b a z fun x m => by rw [e x m]; ring

theorem add : 𝒦.Diff S Q u → 𝒦.Diff S Q' v → 𝒦.Diff S (Q + Q') fun x => u x + v x
  | ⟨z, _, _, a, b, e⟩, ⟨z', _, _, a', b', e'⟩ => let ⟨_, p, f⟩ := exists_add a a' z z'; let ⟨_, q, g⟩ := exists_add b b' z z'
    of_mem p q (add_nonneg z z') fun x m => by linear_combination e x m + e' x m - f x + g x

theorem sub (a : 𝒦.Diff S Q u) (b : 𝒦.Diff S Q' v) : 𝒦.Diff S (Q + Q') fun x => u x - v x := a.add b.neg
theorem le (a : 𝒦.Diff S Q u) (l : Q ≤ Q') : 𝒦.Diff S Q' u := by simpa using a.add (zero (sub_nonneg.2 l))

theorem const_mul (h : 𝒦.Diff S Q u) (z : 0 ≤ c) : 𝒦.Diff S (c * Q) fun x => c * u x :=
  let ⟨p, _, _, a, b, e⟩ := h; of_mem a b (mul_nonneg z p) fun x m => by rw [e x m, mul_assoc]

theorem smul (h : 𝒦.Diff S Q u) (c : ℝ) : 𝒦.Diff S (|c| * Q) fun x => c * u x := by
  obtain e | e := abs_choice c
  · exact (h.const_mul (abs_nonneg c)).congr (by simp [e])
  · exact (h.neg.const_mul (abs_nonneg c)).congr (by simp [e])

protected theorem max : 𝒦.Diff S Q u → 𝒦.Diff S Q' v → 𝒦.Diff S (Q + Q') fun x => max (u x) (v x)
  | ⟨z, _, _, a, b, e⟩, ⟨z', _, _, a', b', e'⟩ =>
    let ⟨_, p, f⟩ := exists_add a b' z z'; let ⟨_, q, g⟩ := exists_add b a' z z'; let ⟨_, r, h⟩ := exists_add b b' z z'
    of_mem (𝒦.sup p q) r (add_nonneg z z') fun x m => by
      rw [mul_sub, mul_max_of_nonneg _ _ (add_nonneg z z'), f, g, h, e x m, e' x m, ← max_sub_sub_right]; congr 1 <;> ring

protected theorem min (a : 𝒦.Diff S Q u) (b : 𝒦.Diff S Q' v) : 𝒦.Diff S (Q + Q') fun x => min (u x) (v x) := by
  simpa [max_neg_neg] using (a.neg.max b.neg).neg

theorem pos (a : 𝒦.Diff S Q u) : 𝒦.Diff S Q fun x => max (u x) 0 := by simpa using a.max (zero le_rfl)

theorem exists_univ : 𝒦.Diff S Q u → ∃ v, 𝒦.Diff .univ Q v ∧ ∀ x ∈ S, u x = v x | ⟨p, _, _, h, k, e⟩ => ⟨_, of_mem h k p fun _ _ => rfl, e⟩

theorem clip (a : 𝒦.Diff S Q u) (b : 𝒦.Diff .univ Q' v) (z : ∀ x, 0 ≤ u x) (l : ∀ x, u x ≤ v x) (s : ∀ x ∉ S, v x = 0) : 𝒦.Diff .univ (Q + Q') u :=
  let ⟨_, h, e⟩ := a.exists_univ
  (h.min b).pos.congr fun x _ => by
    by_cases m : x ∈ S
    · rw [← e x m, min_eq_left (l x), max_eq_left (z x)]
    · rw [s x m, max_eq_right (min_le_right ..)]; exact (z x).antisymm (s x m ▸ l x)

end Diff

variable (𝒦) in
def maps : MaxClosedConvexSet (X × ℝ) where
  Mem Φ := (∀ H, 𝒦.Mem H → 𝒦.Mem fun x => Φ (x, H x)) ∧ ∀ x a b, |Φ (x, a) - Φ (x, b)| ≤ |a - b|
  centre x := 𝒦.centre x.1
  mem := ⟨fun _ _ => 𝒦.mem, by simp⟩
  mix {Φ Ψ t} f g z o := ⟨fun H m => 𝒦.mix (f.1 H m) (g.1 H m) z o, fun x a b => by
    have p := abs_le.1 (f.2 x a b); have q := abs_le.1 (g.2 x a b)
    exact abs_le.2 ⟨by nlinarith [p.1, q.1], by nlinarith [p.2, q.2]⟩⟩
  sup f g := ⟨fun H m => 𝒦.sup (f.1 H m) (g.1 H m), fun x a b => (abs_max_sub_max_le_max ..).trans (max_le (f.2 x a b) (g.2 x a b))⟩

theorem mem_const (m : 𝒦.Mem H) : 𝒦.maps.Mem fun x => H x.1 := ⟨fun _ _ => m, by simp⟩
theorem mem_self : 𝒦.maps.Mem fun x => x.2 := ⟨fun _ m => m, by simp⟩

theorem Diff.const : 𝒦.Diff S Q u → 𝒦.maps.Diff (Prod.fst ⁻¹' S) Q fun x => u x.1
  | ⟨z, _, _, a, b, e⟩ => .of_mem (mem_const a) (mem_const b) z fun x => e x.1

theorem exists_fixed {Φ} (f : 𝒦.maps.Mem Φ) {g : X → ℝ} (b : ∀ H K, 𝒦.Mem H → 𝒦.Mem K → ∀ x, |H x - K x| ≤ g x) (k : ℕ) :
    ∃ H θ, 𝒦.Mem H ∧ 𝒦.Mem θ ∧ ∀ x, 2 * H x = 𝒦.centre x + Φ (x, θ x) ∧ |H x - θ x| ≤ g x / 2 ^ k := by
  have step {θ} (m : 𝒦.Mem θ) := exists_add 𝒦.mem (f.1 θ m) zero_le_one zero_le_one
  induction k with
  | zero => obtain ⟨H, m, e⟩ := step 𝒦.mem; exact ⟨H, _, m, 𝒦.mem, fun x => ⟨by linarith [e x], by simpa using b _ _ m 𝒦.mem x⟩⟩
  | succ k ih =>
    obtain ⟨H, θ, m, -, h⟩ := ih
    obtain ⟨K, m', e⟩ := step m
    refine ⟨K, H, m', m, fun x => ⟨by linarith [e x], ?_⟩⟩
    rw [show K x - H x = (Φ (x, H x) - Φ (x, θ x)) / 2 by linarith [e x, (h x).1], abs_div, abs_two, pow_succ, ← div_div]
    grw [f.2, (h x).2]

variable {P : Type} [Divisors P] {𝒦 : MaxClosedConvexSet P} {C D : (P → ℝ) → (P → ℝ) → Prop}

variable (𝒦) in
def Reach (Q : ℝ) (C : (H θ : P → ℝ) → Prop) : Prop :=
  0 ≤ Q ∧ ∃ Φ, 𝒦.maps.Mem Φ ∧ ∀ θ H, 𝒦.Mem θ → IsConvex (fun p => H p - Q * Φ (p, θ p)) → C H θ

variable (𝒦) in
protected class Convex : Prop where
  out {H : P → ℝ} : 𝒦.Mem H → IsConvex H

namespace Reach

theorem mono : 𝒦.Reach Q C → (∀ H θ, 𝒦.Mem θ → C H θ → D H θ) → 𝒦.Reach Q D | ⟨z, Φ, f, h⟩, l => ⟨z, Φ, f, fun θ H m c => l H θ m (h θ H m c)⟩

variable [k : 𝒦.Convex]

theorem convex (z : 0 ≤ Q) : 𝒦.Reach Q fun H _ => IsConvex H :=
  ⟨z, _, mem_const 𝒦.mem, fun _ _ _ c => (c.add ((k.out 𝒦.mem).const_mul z)).congr (by simp)⟩

theorem and : 𝒦.Reach Q C → 𝒦.Reach Q' D → 𝒦.Reach (Q + Q') fun H θ => C H θ ∧ D H θ
  | ⟨z, _, f, h⟩, ⟨z', _, f', h'⟩ => let ⟨Φ, g, e⟩ := exists_add f f' z z'
    ⟨add_nonneg z z', Φ, g, fun θ H m c => ⟨h θ H m ((c.add ((k.out (f'.1 θ m)).const_mul z')).congr fun p => by rw [e]; ring),
      h' θ H m ((c.add ((k.out (f.1 θ m)).const_mul z)).congr fun p => by rw [e]; ring)⟩⟩

theorem le (h : 𝒦.Reach Q C) (l : Q ≤ Q') : 𝒦.Reach Q' C := by simpa using (h.and (convex (sub_nonneg.2 l))).mono fun _ _ _ => And.left

theorem all {s : Finset A} {C : A → (P → ℝ) → (P → ℝ) → Prop} (h : ∀ a ∈ s, 𝒦.Reach Q (C a)) : 𝒦.Reach (#s * Q) fun H θ => ∀ a ∈ s, C a H θ := by
  induction s using cons_induction with
  | empty => exact (convex (by simp)).mono (by simp)
  | cons a s _ ih => simp only [forall_mem_cons, card_cons] at h ⊢; exact (h.1.and (ih h.2)).le (by push_cast; linarith)

end Reach

variable [k : 𝒦.Convex] {u : P × ℝ → ℝ}

theorem Diff.reach : 𝒦.maps.Diff .univ Q u → 𝒦.Reach (2 * Q) fun H θ => Dominates H fun p => u (p, θ p)
  | ⟨z, _, _, a, b, e⟩ => let ⟨Φ, f, g⟩ := exists_add a b z z
    have two := mul_nonneg zero_le_two z
    ⟨two, Φ, f, fun θ _ m c => ⟨(c.add ((k.out (a.1 θ m)).const_mul two)).congr fun p => by linear_combination -e (p, θ p) trivial - g (p, θ p),
      (c.add ((k.out (b.1 θ m)).const_mul two)).congr fun p => by linear_combination e (p, θ p) trivial - g (p, θ p)⟩⟩

theorem Diff.divisor (h : 𝒦.maps.Diff .univ Q u) {θ} (m : 𝒦.Mem θ) : IsDivisor fun p => u (p, θ p) :=
  let ⟨_, _, _, a, b, e⟩ := h; (((k.out (a.1 θ m)).isDivisor.sub (k.out (b.1 θ m)).isDivisor).const_mul Q).congr fun _ => (e _ trivial).symm

theorem Reach.exists_fixed (h : 𝒦.Reach Q C) {M δ : ℝ} (b : ∀ H, 𝒦.Mem H → SizeLE H M) (pos : 0 < δ) :
    ∃ H θ, 𝒦.Mem H ∧ 𝒦.Mem θ ∧ SizeLE (fun p => H p - θ p) δ ∧ C (fun p => 2 * Q * H p) θ := by
  obtain ⟨z, Φ, f, h⟩ := h
  obtain ⟨j, l⟩ := pow_unbounded_of_one_lt ((M + M) / δ) (one_lt_two (α := ℝ))
  obtain ⟨H, θ, m, m', e⟩ := MaxClosedConvexSet.exists_fixed f (fun H K x y => ((b H x).sub (b K y)).abs_le) j
  refine ⟨H, θ, m, m', fun p => (e p).2.trans ?_, h θ _ m' (((k.out 𝒦.mem).const_mul z).congr fun p => by linear_combination -Q * (e p).1)⟩
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right ((div_le_comm₀ (by positivity) pos).2 l.le) (majorant_pos p).le

end MaxClosedConvexSet
end GaussianTensorProducts.Polar
