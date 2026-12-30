import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Rees

namespace SteinbergRankThree.Bundles.Trees
open Half Half.Koszul Finset Filter

variable {R V κ : Type*} [CommRing R] [CommRing V] [Algebra R V] (θ : κ → V) (Z A : ℕ → Submodule R V)

def Graded : Prop := ∀ c k, A k ≤ (A (k + 1)).comap (.mulLeft R (θ c))

def onChart (x : V) (A : ℕ → Submodule R V) (k : ℕ) : Submodule R V where
  carrier := {f | ∀ᶠ j in atTop, x ^ j * f ∈ A (k + j)}
  zero_mem' := by simp
  add_mem' a b := (Eventually.and a b).mono fun _ h => by rw [mul_add]; exact add_mem h.1 h.2
  smul_mem' c _ a := Eventually.mono a fun _ h => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

def Regular [LinearOrder κ] : Prop := ∀ k (f : Finset κ → V), (∀ S, f S ∈ A (k + #S)) → (∀ S, koszul θ f S ∈ Z (k + #S)) →
  ∃ g : Finset κ → V, (∀ S, g S ∈ A (k + #S)) ∧ ∀ S, f S - koszul θ g S ∈ Z (k + #S)

variable {θ Z A} {B I : ℕ → Submodule R V} {k : ℕ}

theorem onChart_mono {x} (l : ∀ k, A k ≤ B k) : onChart x A k ≤ onChart x B k := fun _ h => Eventually.mono h fun _ h => l _ h

theorem Graded.sup (a : Graded θ A) (b : Graded θ B) : Graded θ fun k => A k ⊔ B k := fun c k =>
  sup_le (fun _ h => Submodule.mem_sup_left (a c k h)) fun _ h => Submodule.mem_sup_right (b c k h)

theorem Graded.iSup {α : Sort*} {A : α → ℕ → Submodule R V} (h : ∀ a, Graded θ (A a)) : Graded θ fun k => ⨆ a, A a k := fun c k =>
  iSup_le fun a _ m => Submodule.mem_iSup_of_mem a (h a c k m)

variable [LinearOrder κ]

theorem Graded.koszul (h : Graded θ A) {f : Finset κ → V} (m : ∀ S, f S ∈ A (k + #S)) (S) : koszul θ f S ∈ A (k + #S) := sum_mem fun c i => by
  have := h c _ (m (S.erase c))
  rw [add_assoc, card_erase_add_one i] at this
  obtain e | e := neg_one_pow_eq_or V #{j ∈ S | j < c} <;> simpa [e]

theorem Regular.self : Regular θ Z Z := fun _ _ h _ => ⟨0, by simp, by simpa [koszul_zero]⟩

theorem Regular.sup (a : Regular θ Z A) (b : Regular θ Z B) (i : Regular θ Z I) (u : Graded θ A) (v : Graded θ B) (z : ∀ k, Z k ≤ B k)
    (e : ∀ k, I k = A k ⊓ B k) : Regular θ Z fun k => A k ⊔ B k := fun k f m n => by
  choose x p y q s using fun S => Submodule.mem_sup.1 (m S)
  obtain rfl : x + y = f := funext s
  simp only [koszul_add, Pi.add_apply] at n
  obtain ⟨w, r, t⟩ := i k (koszul θ x) (fun S => (e _).ge ⟨u.koszul p S, (add_mem_cancel_right (v.koszul q S)).1 (z _ (n S))⟩) (by simp [koszul_koszul])
  obtain ⟨g, c, d⟩ := a k (x - w) (fun S => sub_mem (p S) ((e _).le (r S)).1) (by rwa [koszul_sub])
  obtain ⟨g', c', d'⟩ := b k (y + w) (fun S => add_mem (q S) ((e _).le (r S)).2) fun S => by
    convert sub_mem (n S) (t S); rw [koszul_add, Pi.add_apply]; ring
  exact ⟨g + g', fun S => Submodule.add_mem_sup (c S) (c' S), fun S => by convert add_mem (d S) (d' S); simp [koszul_add]; ring⟩

theorem Regular.sup_self (a : Regular θ Z A) (z : Graded θ Z) : Regular θ Z fun k => A k ⊔ Z k := fun k f m n => by
  choose x p y q s using fun S => Submodule.mem_sup.1 (m S)
  obtain rfl : x + y = f := funext s
  simp only [koszul_add, Pi.add_apply, add_sub_right_comm] at n ⊢
  obtain ⟨g, c, d⟩ := a k x p fun S => (add_mem_cancel_right (z.koszul q S)).1 (n S)
  exact ⟨g, fun S => Submodule.mem_sup_left (c S), fun S => add_mem (d S) (q S)⟩

theorem Regular.mem [Fintype κ] (a : Regular θ Z A) (u : Graded θ A) (l : ∀ k, Z k ≤ A k) {F : Set V} (m : ∀ c, ∀ f ∈ F, θ c * f ∈ F)
    (z : ∀ k, ∀ f ∈ F, ∀ g ∈ A k, (∀ c, θ c * (f - g) ∈ Z (k + 1)) → f - g ∈ Z k) {f} (i : f ∈ F) (h : ∀ c, f ∈ onChart (θ c) A k) : f ∈ A k := by
  replace h (c) := Eventually.exists (h c)
  choose n h using h
  induction n using WellFoundedLT.induction generalizing k f with | _ n ind
  by_cases! o : ∃ c, n c = 0
  · exact o.elim fun c e => by simpa [e] using h c
  have p (c) : θ c * f ∈ A (k + 1) := ind (Function.update n c (n c - 1)) (by simp [Nat.pos_of_ne_zero (o c)]) (m c f i) fun b => by
    obtain rfl | e := eq_or_ne b c
    · rw [Function.update_self, ← mul_assoc, pow_sub_one_mul (o b)]; convert h b using 2; grind
    · rw [Function.update_of_ne e, mul_left_comm, add_right_comm]; exact u c _ (h b)
  obtain ⟨g, x, y⟩ := a k (koszul θ (Pi.single ∅ f)) (fun S => sum_mem fun c j => by
    by_cases e : S.erase c = ∅
    · obtain rfl : S = {c} := by rw [← insert_erase j, e]; rfl
      simpa [filter_singleton] using p c
    · simp [e]) (by simp [koszul_koszul])
  exact (Submodule.sub_mem_iff_left _ (x ∅)).1 (l _ (z k f i _ (x ∅) fun c => by simpa [koszul, filter_singleton, mul_sub] using y {c}))

end SteinbergRankThree.Bundles.Trees
