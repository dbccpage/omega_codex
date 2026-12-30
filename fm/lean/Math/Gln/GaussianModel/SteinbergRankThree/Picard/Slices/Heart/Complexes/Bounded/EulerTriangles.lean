import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.Bounded.CohomologyRankCondition

namespace SteinbergRankThree.Picard.Slices.Cubes
open Triangles Filter Finset

variable {C ι : Type} [Triangles C] [DecidableEq ι] {A E Q : C}

@[simp] theorem corner_none : (corner ∅ : ι → ℤ) = 0 := by ext; simp [corner]

theorem corner_induction [Fintype ι] {p : (ι → ℤ) → Prop} (h : ∀ k a, p a → (p (-Pi.single k 1 + a) ↔ p (Pi.single k 1 + a))) (a : ι → ℤ)
    (b : ∀ c, (∀ k, (a k = 0 → k ∉ c) ∧ (a k = 1 → k ∈ c)) → p (corner c)) : p a := by
  induction a using (measure fun a : ι → ℤ => ∑ k, (2 * a k - 1).natAbs).wf.induction with | _ a ih
  by_cases! z : ∀ k, a k = 0 ∨ a k = 1
  · convert b {k | a k = 1} (by simp +contextual)
    ext k; obtain e | e := z k <;> simp [corner, e]
  obtain ⟨k, z⟩ := z
  have near t (l : (2 * t - 1).natAbs < (2 * a k - 1).natAbs) : p (Function.update a k t) :=
    ih _ (show ∑ j, (2 * Function.update a k t j - 1).natAbs < ∑ j, (2 * a j - 1).natAbs from
      sum_lt_sum (fun j _ => by by_cases e : j = k <;> simp [e, l.le]) ⟨k, mem_univ _, by simpa⟩) fun c m => b c fun j => by
      by_cases e : j = k
      · simp [e, z]
      · simpa [e] using m j
  have step t (m : p (Function.update a k t)) : p (Function.update a k (-1 + t)) ↔ p (Function.update a k (1 + t)) := by
    convert h k _ m using 2 <;> ext j <;> by_cases e : j = k <;> simp [e]
  obtain l | l := le_total (a k) 0
  · simpa using (step (1 + a k) (near _ (by omega))).2 (near _ (by omega))
  · simpa using (step (-1 + a k) (near _ (by omega))).1 (near _ (by omega))

structure Thick (p : C → Prop) : Prop where
  mid {A E Q : C} : Tri A E Q → p A → p Q → p E
  shift {E : C} : p (shift E) ↔ p E

variable {p : C → Prop}

theorem Thick.right (h : Thick p) (T : Tri A E Q) (a : p A) (e : p E) : p Q := h.mid (rotate.1 T) e (h.shift.2 a)
theorem Thick.left (h : Thick p) (T : Tri A E Q) (e : p E) (q : p Q) : p A := h.shift.1 (h.right (rotate.1 T) e q)

theorem Betti.thick_null (B : Betti C) : Thick fun E => ∀ n, B.r n E = 0 where
  mid T a q n := B.r_eq_zero T (a n) (q n)
  shift := by simp only [B.r_shift]; exact ⟨fun h n => by simpa using h (n - 1), fun h _ => h _⟩

theorem Betti.thick_bdd (B : Betti C) : Thick B.Bdd where
  mid T a q := (a.and q).mono fun _ h => B.r_eq_zero T h.1 h.2
  shift := ⟨fun h => ((sub_left_injective (b := (1 : ℤ))).tendsto_cofinite.eventually h).mono (by simp [B.r_shift]),
    fun h => ((add_left_injective (1 : ℤ)).tendsto_cofinite.eventually h).mono (by simp [B.r_shift])⟩

namespace Loose

variable [AddAction (ι → ℤ) C] (O : Loose C ι)

def Bounded (E : C) : Prop := ∀ a : ι → ℤ, O.Bdd (a +ᵥ E)

theorem thick_bounded : Thick O.Bounded where
  mid T a q n := O.thick_bdd.mid (O.tri n T) (a n) (q n)
  shift := forall_congr' fun a => by rw [← O.shift_vadd, O.thick_bdd.shift]

variable {O} in
theorem Bounded.vadd (h : O.Bounded E) (a : ι → ℤ) : O.Bounded (a +ᵥ E) := fun b => add_vadd b a E ▸ h _

variable [Fintype ι]

include O in
theorem of_corners (h : Thick p) (a : ι → ℤ) (b : ∀ c, (∀ k, (a k = 0 → k ∉ c) ∧ (a k = 1 → k ∈ c)) → p ((corner c : ι → ℤ) +ᵥ E)) : p (a +ᵥ E) := by
  refine corner_induction (p := fun a => p (a +ᵥ E)) (fun k a m => ?_) a b
  obtain ⟨D, S, T⟩ := O.euler k (a +ᵥ E)
  simp only [add_vadd]
  exact ⟨(h.right T · (h.mid S m m)), h.left T (h.mid S m m)⟩

variable {O}

theorem Bounded.cut (h : O.Bounded E) (m : ℤ) : ∃ A Q, O.Bounded A ∧ Tri A E Q ∧ ∀ n, (m < n → O.r n A = 0) ∧ (n ≤ m → O.r n Q = 0) := by
  obtain ⟨A, Q, T, z⟩ := O.cut m E
  refine ⟨A, Q, fun a => O.of_corners O.thick_bdd a fun c _ => ?_, T, by simpa using z ∅⟩
  refine O.thick_bdd.left (O.tri _ T) (h _) ((h (corner c)).mono fun n e => (le_total n m).elim (z c n).2 fun l => ?_)
  exact O.r_eq_zero (rotate.1 (O.tri _ T)) e ((O.r_shift ..).trans ((z c _).1 (by omega)))

theorem Bounded.beilinson (h : O.Bounded E) (k : ι) :
    ∃ A Q, O.Bounded A ∧ Tri A E Q ∧ ∀ a : ι → ℤ, (a k = -1 → ∀ n, O.r n (a +ᵥ A) = 0) ∧ (a k = 0 → ∀ n, O.r n (a +ᵥ Q) = 0) := by
  obtain ⟨A, Q, T, z⟩ := O.halves k ((-Pi.single k 1 : ι → ℤ) +ᵥ E)
  have b : O.Bounded A := fun a => O.of_corners O.thick_bdd a fun c _ => (em (k ∈ c)).elim
    (fun m => O.thick_bdd.left (O.tri _ T) (h.vadd _ _) (.of_forall fun n => (z c n).2 m)) fun m => .of_forall fun n => (z c n).1 m
  have S := O.tri (Pi.single k 1) T
  rw [vadd_neg_vadd] at S
  refine ⟨_, _, b.vadd _, S, fun a => ?_⟩
  simp only [← add_vadd]
  exact ⟨fun e => O.of_corners O.thick_null _ fun c m n => (z c n).1 ((m k).1 (by simp [e])),
    fun e => O.of_corners O.thick_null _ fun c m n => (z c n).2 ((m k).2 (by simp [e]))⟩

end Loose

end SteinbergRankThree.Picard.Slices.Cubes
