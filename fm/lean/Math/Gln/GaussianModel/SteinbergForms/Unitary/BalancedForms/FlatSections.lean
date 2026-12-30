import Gln.GaussianModel.SteinbergForms.Unitary.BalancedForms.Staircases
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.LinearMap

namespace SteinbergForms.Unitary.Flow

variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] (P : Shape n) (U : Bool → ZMod n → Module.End ℝ E) (K : Bool → ZMod n → Submodule ℝ E)

structure Hops : Prop where
  inv (c k x) : U (!c) k (U c k x) = x
  comm {k l} (c b x) : k ≠ l → k ≠ l + 1 → l ≠ k + 1 → U c k (U b l x) = U b l (U c k x)
  far {k l c b x} : k ≠ l + 1 → l ≠ k + 1 → x ∈ K c k → U b l x ∈ K c k
  braid {k c b x} : U b k (U b (k + 1) x) ∈ K c (k + 1) ↔ x ∈ K c k
  size : ∃ Q : E → ℝ, ∀ k x, Q (U true k x) ≤ Q x ∧ (Q x ≤ Q (U true k x) → x ∈ K false k)
  still {k l x} : x ∈ K false k → (U true k x ∈ K false l ↔ x ∈ K false l)
  free {x} : (∀ k, x ∈ K false k) → x = 0

def flat : Submodule ℝ (Stair P → E) where
  carrier := {φ | ∀ {c k γ δ}, Flip c k γ δ → φ δ = U c k (φ γ)}
  zero_mem' _ := by simp
  add_mem' a b _ _ _ _ f := by simp [a f, b f]
  smul_mem' _ _ a _ _ _ _ f := by simp [a f]

variable {P}

inductive Reach (δ : Stair P) (x : E) : Stair P → E → Prop
  | base : Reach δ x δ x
  | step {c} {k : ℤ} {γ ε : Stair P} {y} : Flip c k γ ε → γ k c < δ k c → Reach δ x ε (U c k y) → Reach δ x γ y

variable {U K} {γ δ ε ζ : Stair P} {b c : Bool} {k l : ℤ} {x y : E} {φ : Stair P → E}

theorem Flip.ne_succ (f : Flip c k γ ε) (g : Flip b l γ ζ) (s : γ k c < δ k c) (t : γ l b < δ l b) : (l : ZMod n) ≠ k + 1 := fun e => by
  replace e : (l : ZMod n) = (k + 1 : ℤ) := by simpa
  have := γ.sub_eq δ e b; have := f.corner; have := δ.le_succ k c; have := γ.sum (k + 1) c; have := δ.sum (k + 1) c
  have := (e ▸ g).corner; rw [add_sub_cancel_right] at this
  obtain rfl | rfl := b.eq_or_eq_not c <;> omega

namespace Hops
variable (h : Hops U K)
include h

theorem reach (r : Reach U δ x γ y) (g : Flip b l γ ζ) (t : γ l b < δ l b) : Reach U δ x ζ (U b l y) := by
  induction r generalizing ζ with
  | base => omega
  | @step c k γ ε y f s r i =>
    by_cases e : (l : ZMod n) = k
    · obtain rfl : b = c := (b.eq_or_eq_not c).resolve_right <| by
        rintro rfl; have := γ.sub_eq δ e !c; have := γ.sum k c; have := δ.sum k c; omega
      rw [e] at g ⊢; rwa [Stair.ext b fun j => (g j).trans (f j).symm]
    have u := f.ne_succ g s t; have v := g.ne_succ f t s
    obtain ⟨η, w⟩ := exists_flip (γ := ε) (k := l) (c := b) (by rw [f.same e, f.same (by simpa [sub_eq_iff_eq_add]), g.corner.1])
      (by rw [f.same e, f.same (by simpa using v.symm), g.corner.2])
    refine .step (c := c) (k := k) (ε := η) (fun j => by rw [w.val, f j, g.val, add_right_comm]) (by rwa [g.same (Ne.symm e)]) ?_
    rw [← h.comm _ _ _ e u v]; exact i w (by rwa [f.same e])

theorem exists_flat (δ : Stair P) (x : E) : ∃ φ ∈ flat P U, φ δ = x := by
  have ex (γ : Stair P) : ∃ y, Reach U δ x γ y := by
    induction γ using δ.toward with
    | base => exact ⟨x, .base⟩
    | step c k γ ε f s r => obtain ⟨y, r⟩ := r; rw [← h.inv (!c) k y, Bool.not_not] at r; exact ⟨_, .step f s r⟩
  have unique {γ y z} (r : Reach U δ x γ y) (s : Reach U δ x γ z) : y = z := by
    induction r generalizing z with
    | base => cases s; rfl; omega
    | step f t _ i => exact Function.LeftInverse.injective (h.inv _ _) (i (h.reach s f t))
  choose φ r using ex
  refine ⟨φ, fun {c k γ ε} f => ?_, unique (r δ) .base⟩
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
  by_cases s : γ k c < δ k c
  · exact unique (r _) (h.reach (r _) f s)
  rw [unique (r _) (h.reach (r _) f.symm (by have := f.self; have := ε.sum k c; have := δ.sum k c; omega))]
  simpa using (h.inv (!c) k _).symm

theorem mem_of_eq (m : φ ∈ flat P U) (s : γ.Straight c k) (t : δ.Straight c k) (e : γ k c = δ k c) (a : φ δ ∈ K c k) : φ γ ∈ K c k := by
  refine Stair.fixing (S := [k - 1, k + 1]) (δ := δ) (Q := (φ · ∈ K c k)) (fun j n => Stair.val_eq (c := c) ?_) a fun b l γ ε f ne i => ?_
  · have := γ.step k c; have := γ.back k c; have := δ.step k c; have := δ.back k c
    unfold Stair.Straight at s t
    obtain rfl | rfl := List.mem_pair.1 n <;> omega
  · rw [m f]; exact h.far (by simpa [sub_eq_iff_eq_add] using ne (k - 1)) (.symm (by simpa using ne (k + 1))) i

theorem mem_of_modEq (m : φ ∈ flat P U) (s : γ.Straight c k) (t : δ.Straight c l) (e : δ l c ≡ γ k c [ZMOD P c]) (a : φ δ ∈ K c l) : φ γ ∈ K c k := by
  choose ε u v w using fun j => t.exists_end j (δ l c)
  have next : Function.Periodic (fun j : ℤ => φ (ε j) ∈ K c j) 1 := fun j => by
    have := P.nontrivial
    have d : _ = _ := u j
    have := v j; have := w j; have := (ε j).step j c; have := (ε j).back j c
    have := (ε j).sum (j - 1) c; have := (ε j).sum j c; have := (ε j).sum (j + 1) c; have := (ε j).sum (j + 1 + 1) c
    obtain ⟨ζ, f⟩ := exists_flip (γ := ε j) (k := j + 1) (c := !c) (by rw [add_sub_cancel_right]; omega) (by omega)
    have := f.self; have := congrFun (f.same (j := j) (by simp)) !c; have := f (j - 1); have := ζ.back j !c
    obtain ⟨η, g⟩ := exists_flip (γ := ζ) (k := j) (c := !c) (by omega) (by omega)
    have ne : ((j + 1 + 1 : ℤ) : ZMod n) ≠ j := fun e => by
      have := (ε j).step_eq (i := j + 1) (j := j - 1) (by simpa [eq_sub_iff_add_eq] using e) c
      rw [sub_add_cancel] at this; omega
    have p : η.Straight c (j + 1) := by
      have := g.self; have := η.sum j c
      rw [Stair.Straight, add_sub_cancel_right, g.same ne, f.same (by simp)]; omega
    have q : η (j + 1) c = ε (j + 1) (j + 1) c := by have := ζ.sum (j + 1) c; rw [v, g.same (by simp)]; omega
    refine propext (.trans ⟨h.mem_of_eq m p (u _) q, h.mem_of_eq m (u _) p q.symm⟩ ?_)
    rw [m g, m f]; push_cast; exact h.braid
  obtain ⟨j, e⟩ := e.symm.dvd
  have all (j : ℤ) := next.int_mul_eq j
  simp only [Int.cast_id, mul_one] at all
  simpa using h.mem_of_eq (γ := γ) (k := k + j * n) m
    (by simpa [Stair.Straight, add_right_comm _ _ (1 : ℤ), add_sub_right_comm, Stair.period, add_right_comm _ _ (2 : ℤ)] using s) (u _)
    (by rw [v, γ.period]; linarith) ((all _).mpr ((all l).mp (h.mem_of_eq m (u l) t (v l) a)))

theorem eq_zero (m : φ ∈ flat P U) (pos : 0 < l) (e : ∀ γ : Stair P, φ (γ.shift l) = φ γ) : φ = 0 := by
  obtain ⟨Q, size⟩ := h.size
  have mono (γ δ : Stair P) (le : ∀ j, γ j true ≤ δ j true) : Q (φ δ) ≤ Q (φ γ) := by
    induction γ using δ.toward with
    | base => rfl
    | step c k γ ε f s i =>
      cases c
      · have := le k; have := γ.sum k true; have := δ.sum k true; rw [Bool.not_true] at *; omega
      exact (i fun j => by have := f j; have := le j; have := γ.sub_eq δ (i := j) (j := k) (c := true); grind).trans (m f ▸ (size ..).1)
  have mem {k γ δ} (f : Flip true k γ δ) : φ γ ∈ K false k :=
    (size ..).2 (by rw [← m f, ← e]; exact mono _ _ fun j => by simp [f j, Stair.shift]; omega)
  refine funext fun γ => h.free (ZMod.intCast_surjective.forall.2 fun k => ?_)
  obtain ⟨δ, _, f⟩ := γ.exists_corner k
  refine Stair.fixing (S := []) (Q := (φ · ∈ K false k)) (by simp) (mem f) fun c l γ ε f _ i => ?_
  cases c
  · exact (h.still (mem f.symm)).1 (m (c := true) f.symm ▸ i)
  · rw [m f]; exact (h.still (mem f)).2 i

end Hops
end SteinbergForms.Unitary.Flow
