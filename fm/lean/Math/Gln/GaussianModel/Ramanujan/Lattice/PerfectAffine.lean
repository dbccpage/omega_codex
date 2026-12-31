import Mathlib.Algebra.Algebra.Pi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring

noncomputable section

namespace RamanujanBound

open Set

structure Affine (k : Type) [Field k] (p : ℕ) (S : Type) where
  [char : CharP k p]
  pts : Set S
  ring : Subalgebra k (S → k)
  congr {f g : S → k} : f ∈ ring → (∀ s ∈ pts, f s = g s) → g ∈ ring
  root {f : S → k} : f ^ p ∈ ring → f ∈ ring
  null {J : Submodule ring (S → k)} {f : S → k} : f ∈ ring → (∀ s ∈ pts, f s ≠ 0 → ∃ g ∈ J, g ∈ ring ∧ g s ≠ 0) →
    ∃ n : ℕ, ∃ g ∈ J, ∀ s ∈ pts, g s = f s ^ n

namespace Affine

variable {k S : Type} [Field k] {p : ℕ} (A : Affine k p S) {f g h : S → k} {T U : Set S}

theorem of_pow {e : ℕ} (m : f ^ p ^ e ∈ A.ring) : f ∈ A.ring := by
  induction e with
  | zero => simpa using m
  | succ e ih => exact ih (A.root (by rwa [← pow_mul]))

theorem const (c : k) : (fun _ => c) ∈ A.ring := A.ring.algebraMap_mem c

theorem null_induction (P : (S → k) → Prop) (m : f ∈ A.ring) (zero : P 0) (add : ∀ g h, P g → P h → P (g + h))
    (mul : ∀ g ∈ A.ring, ∀ h, P h → P (g * h)) (h : ∀ s ∈ A.pts, f s ≠ 0 → ∃ g ∈ A.ring, P g ∧ g s ≠ 0) :
    ∀ᶠ n : ℕ in .atTop, ∃ g, P g ∧ ∀ s ∈ A.pts, g s = f s ^ n := by
  obtain ⟨n, g, a, e⟩ := A.null (J := ⟨⟨⟨{g | P g}, add _ _⟩, zero⟩, fun c _ h => mul c c.2 _ h⟩) m fun s a b =>
    (h s a b).imp fun _ h => ⟨h.2.1, h.1, h.2.2⟩
  filter_upwards [Filter.eventually_ge_atTop n] with l le
  exact ⟨_, mul _ (pow_mem m (l - n)) g a, fun s m => by simp [e s m, ← pow_add, le]⟩

def Closed (T : Set S) : Prop := ∀ s ∈ A.pts, s ∉ T → ∃ f ∈ A.ring, f s ≠ 0 ∧ ∀ t ∈ A.pts, t ∈ T → f t = 0

variable {A}

theorem Closed.congr (c : A.Closed T) (e : ∀ s ∈ A.pts, s ∈ T ↔ s ∈ U) : A.Closed U := fun s m n =>
  (c s m (by rwa [e s m])).imp fun _ h => ⟨h.1, h.2.1, fun t m u => h.2.2 t m ((e t m).2 u)⟩

theorem closed_zeros (m : f ∈ A.ring) : A.Closed {s | f s = 0} := fun _ _ n => ⟨f, m, n, fun _ _ => id⟩

theorem closed_forall {ι : Sort*} {P : ι → S → Prop} (c : ∀ i, A.Closed {s | P i s}) : A.Closed {s | ∀ i, P i s} := fun s m n =>
  let ⟨i, n⟩ := not_forall.1 n; (c i s m n).imp fun _ h => ⟨h.1, h.2.1, fun t m u => h.2.2 t m (u i)⟩

theorem closed_const (P : Prop) : A.Closed {_s | P} := fun _ _ n => ⟨1, one_mem _, one_ne_zero, fun _ _ h => (n h).elim⟩

theorem Closed.inter (c : A.Closed T) (d : A.Closed U) : A.Closed (T ∩ U) :=
  (closed_forall (P := fun b s => s ∈ cond b U T) (Bool.forall_bool.2 ⟨c, d⟩)).congr (by simp)

theorem Closed.union (c : A.Closed T) (d : A.Closed U) : A.Closed (T ∪ U) := fun s m n => by
  obtain ⟨f, a, b, z⟩ := c s m (n <| .inl ·)
  obtain ⟨g, a', b', z'⟩ := d s m (n <| .inr ·)
  exact ⟨f * g, mul_mem a a', mul_ne_zero b b', fun t m u => mul_eq_zero.2 (u.imp (z t m) (z' t m))⟩

theorem closed_biUnion {ι : Type*} {I : Finset ι} {T : ι → Set S} (c : ∀ i ∈ I, A.Closed (T i)) : A.Closed (⋃ i ∈ I, T i) := by
  rw [← Finset.sup_set_eq_biUnion]; exact Finset.sup_induction (closed_const False) (fun _ c _ => c.union) c

theorem eventually_mul_mem (m : h ∈ A.ring) (l : ∀ s ∈ A.pts, h s ≠ 0 → ∃ g ∈ A.ring, g * f ∈ A.ring ∧ g s ≠ 0) :
    ∀ᶠ n : ℕ in .atTop, h ^ n * f ∈ A.ring :=
  (A.null_induction (· * f ∈ A.ring) m (by simp) (fun _ _ a b => add_mul _ _ f ▸ add_mem a b)
    (fun _ a _ b => mul_assoc _ _ f ▸ mul_mem a b) l).mono fun _ ⟨_, a, e⟩ => A.congr a fun s m => by simp [e s m]

theorem of_local (l : ∀ s ∈ A.pts, ∃ g ∈ A.ring, g * f ∈ A.ring ∧ g s ≠ 0) : f ∈ A.ring := by
  simpa using (eventually_mul_mem (one_mem _) fun s m _ => l s m).exists

variable [hp : Fact p.Prime]

variable (A) in
def away (m : h ∈ A.ring) : Affine k p S where
  char := A.char
  pts := {s | s ∈ A.pts ∧ h s ≠ 0}
  ring :=
    { carrier := {f | ∃ n : ℕ, h ^ n * f ∈ A.ring}
      mul_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by convert mul_mem a b using 1; ring⟩
      add_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by convert add_mem (mul_mem (pow_mem m j) a) (mul_mem (pow_mem m i) b) using 1; ring⟩
      algebraMap_mem' c := ⟨0, by simp⟩ }
  congr := fun ⟨n, a⟩ e => ⟨n + 1, A.congr (mul_mem m a) fun s u => by
    by_cases z : h s = 0 <;> simp [z, e s, u]; ring⟩
  root := fun ⟨n, a⟩ => ⟨n, A.root <| by
    convert mul_mem (pow_mem (pow_mem m n) (p - 1)) a using 1
    rw [← mul_assoc, pow_sub_one_mul hp.out.ne_zero, mul_pow]⟩
  null {J f} := fun ⟨i, a⟩ l => by
    obtain ⟨n, g, j, e⟩ := (A.null_induction (· ∈ J) (mul_mem m a) J.zero_mem (fun _ _ => J.add_mem)
      (fun g a _ => J.smul_mem ⟨g, 0, by simpa⟩) fun s u n => by
        obtain ⟨z, -, y⟩ : h s ≠ 0 ∧ h s ^ i ≠ 0 ∧ f s ≠ 0 := by simpa only [Pi.mul_apply, Pi.pow_apply, mul_ne_zero_iff] using n
        obtain ⟨g, j, ⟨n, b⟩, w⟩ := l s ⟨u, z⟩ y
        exact ⟨_, b, J.smul_mem ⟨h ^ n, 0, by simpa using pow_mem m n⟩ j, by simp [z, w]⟩).exists
    refine ⟨n, _, J.smul_mem ⟨h⁻¹ ^ ((i + 1) * n), (i + 1) * n + 1, A.congr m fun s _ => ?_⟩ j, fun s u => ?_⟩
    · by_cases z : h s = 0 <;> simp [z, pow_succ']
    · change (h s)⁻¹ ^ _ * g s = _
      rw [e s u.1, ← mul_assoc, ← pow_succ']; simp [mul_pow, pow_mul, u.2]

theorem le_away (m : h ∈ A.ring) : A.ring ≤ (A.away m).ring := fun _ a => ⟨0, by simpa⟩

theorem inv_mem_away (m : h ∈ A.ring) : h⁻¹ ∈ (A.away m).ring := ⟨2, A.congr m fun s _ => by simp [sq]⟩

variable [IsAlgClosed k]

theorem exists_root (m : f ∈ A.ring) (e : ℕ) : ∃ g ∈ A.ring, g ^ p ^ e = f := by
  choose g h using fun s => IsAlgClosed.exists_pow_nat_eq (f s) (pow_pos hp.out.pos e)
  have : g ^ p ^ e = f := funext h
  exact ⟨g, A.of_pow (this ▸ m), this⟩

theorem Closed.glue (c : A.Closed T) (d : A.Closed U) (a : f ∈ A.ring) (b : g ∈ A.ring) (e : ∀ s ∈ A.pts, s ∈ T → s ∈ U → f s = g s) :
    ∃ h ∈ A.ring, ∀ s ∈ A.pts, (s ∈ T → h s = f s) ∧ (s ∈ U → h s = g s) := by
  have _ := A.char
  have := A.null_induction (fun w => ∃ h ∈ A.ring, ∀ s ∈ A.pts, (s ∈ T → h s = w s) ∧ (s ∈ U → h s = 0)) (sub_mem a b)
    ⟨0, by simp⟩ (fun _ _ ⟨_, a, e⟩ ⟨_, b, e'⟩ => ⟨_, add_mem a b, fun s m => by simp +contextual [e s m, e' s m]⟩)
    (fun _ a _ ⟨_, b, e⟩ => ⟨_, mul_mem a b, fun s m => by simp +contextual [e s m]⟩) fun s m n => by
      by_cases t : s ∈ T
      · obtain ⟨w, a, n, z⟩ := d s m fun u => n (sub_eq_zero.2 (e s m t u))
        exact ⟨w, a, ⟨w, a, fun s m => ⟨fun _ => rfl, z s m⟩⟩, n⟩
      · obtain ⟨w, a, n, z⟩ := c s m t
        exact ⟨w, a, ⟨0, zero_mem _, fun s m => ⟨fun t => (z s m t).symm, fun _ => rfl⟩⟩, n⟩
  obtain ⟨n, w, ⟨_, u, l⟩, e⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt).eventually this).exists
  obtain ⟨h, a, rfl⟩ := exists_root u n
  refine ⟨h + g, add_mem a b, fun s m => ⟨fun t => ?_, fun u => ?_⟩⟩
  · exact add_eq_of_eq_sub (iterateFrobenius_inj k p n (((l s m).1 t).trans (e s m)))
  · simp [pow_eq_zero_iff'.1 ((l s m).2 u : h s ^ _ = 0)]

theorem of_closed {ι : Type*} {I : Finset ι} {T : ι → Set S} (c : ∀ i ∈ I, A.Closed (T i)) (cover : ∀ s ∈ A.pts, ∃ i ∈ I, s ∈ T i)
    (l : ∀ i ∈ I, ∃ g ∈ A.ring, ∀ s ∈ A.pts, s ∈ T i → g s = f s) : f ∈ A.ring := by
  classical
  suffices ∃ g ∈ A.ring, ∀ s ∈ A.pts, s ∈ ⋃ i ∈ I, T i → g s = f s from
    let ⟨_, a, e⟩ := this; A.congr a fun s m => e s m (by simpa using cover s m)
  clear cover
  induction I using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert i I _ ih =>
    rw [Finset.forall_mem_insert] at c l
    obtain ⟨⟨g, a, e⟩, g', a', e'⟩ := And.intro l.1 (ih c.2 l.2)
    obtain ⟨h, b, w⟩ := c.1.glue (closed_biUnion c.2) a a' fun s m t u => (e s m t).trans (e' s m u).symm
    rw [Finset.set_biUnion_insert]
    exact ⟨h, b, fun s m u => u.elim (fun t => ((w s m).1 t).trans (e s m t)) fun t => ((w s m).2 t).trans (e' s m t)⟩

def Closed.sub (c : A.Closed T) : Affine k p S where
  char := A.char
  pts := A.pts ∩ T
  ring :=
    { carrier := {f | ∃ g ∈ A.ring, ∀ s ∈ A.pts, s ∈ T → g s = f s}
      mul_mem' := fun ⟨_, a, e⟩ ⟨_, b, e'⟩ => ⟨_, mul_mem a b, by simp +contextual [e, e']⟩
      add_mem' := fun ⟨_, a, e⟩ ⟨_, b, e'⟩ => ⟨_, add_mem a b, by simp +contextual [e, e']⟩
      algebraMap_mem' c := ⟨_, A.const c, by simp⟩ }
  congr := fun ⟨g, a, e⟩ e' => ⟨g, a, fun s m t => (e s m t).trans (e' s ⟨m, t⟩)⟩
  root := fun ⟨_, b, e⟩ => by
    have _ := A.char
    obtain ⟨g, a, rfl⟩ := exists_root b 1
    exact ⟨g, a, fun s m t => frobenius_inj k p (by simpa [frobenius_def] using e s m t)⟩
  null {J f} := fun ⟨f', a, e⟩ l => by
    obtain ⟨n, _, ⟨g, j, u⟩, v⟩ := (A.null_induction (fun w => ∃ g ∈ J, ∀ s ∈ A.pts, s ∈ T → w s = g s) a ⟨0, J.zero_mem, by simp⟩
      (fun _ _ ⟨_, a, e⟩ ⟨_, b, e'⟩ => ⟨_, J.add_mem a b, by simp +contextual [e, e']⟩)
      (fun g a _ ⟨_, b, e⟩ => ⟨_, J.smul_mem ⟨g, g, a, by simp⟩ b, fun s m t => congr(g s * $(e s m t))⟩) fun s m n => by
        by_cases t : s ∈ T
        · obtain ⟨g, j, ⟨w, b, u⟩, n⟩ := l s ⟨m, t⟩ (e s m t ▸ n)
          exact ⟨w, b, ⟨g, j, u⟩, u s m t ▸ n⟩
        · obtain ⟨w, b, n, z⟩ := c s m t
          exact ⟨w, b, ⟨0, J.zero_mem, z⟩, n⟩).exists
    exact ⟨n, g, j, fun s ⟨m, t⟩ => by rw [← u s m t, v s m, e s m t]⟩

theorem Closed.le_sub (c : A.Closed T) : A.ring ≤ c.sub.ring := fun f a => ⟨f, a, by simp⟩

variable {R : Type} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]

theorem exists_algHom {I : Ideal R} {r : R} (h : r ∉ I.radical) : ∃ x : R →ₐ[k] k, (∀ a ∈ I, x a = 0) ∧ x r ≠ 0 := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  rw [I.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf] at h
  push Not at h
  obtain ⟨M, ⟨l, _⟩, n⟩ := h
  let _ := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ M)
  exact ⟨(IsAlgClosed.lift : R ⧸ M →ₐ[k] k).comp (Ideal.Quotient.mkₐ k M), by simpa [Ideal.Quotient.eq_zero_iff_mem] using ⟨l, n⟩⟩

variable [CharP k p]

variable (p) in
def of (T : Set S) (v : S → R →ₐ[k] k) (onto : ∀ x, ∃ s ∈ T, v s = x) : Affine k p S where
  pts := T
  ring :=
    { carrier := {f | ∃ (e : ℕ) (r : R), ∀ s ∈ T, v s r = f s ^ p ^ e}
      mul_mem' := fun ⟨i, a, e⟩ ⟨j, b, e'⟩ => ⟨i + j, a ^ p ^ j * b ^ p ^ i, fun s m => by simp [e s m, e' s m]; ring⟩
      add_mem' := fun ⟨i, a, e⟩ ⟨j, b, e'⟩ => ⟨i + j, a ^ p ^ j + b ^ p ^ i, fun s m => by simp [e s m, e' s m, add_pow_char_pow]; ring⟩
      algebraMap_mem' c := ⟨0, algebraMap k R c, by simp⟩ }
  congr := fun ⟨i, a, e⟩ e' => ⟨i, a, fun s m => e' s m ▸ e s m⟩
  root := fun ⟨i, a, e⟩ => ⟨i + 1, a, fun s m => by simp [e s m]; ring⟩
  null {J f} := fun ⟨i, a, e⟩ l => by
    have z (r : R) {g} (j : g ∈ J) : (fun s => v s r * g s) ∈ J := J.smul_mem ⟨(v · r), 0, r, by simp⟩ j
    let I : Ideal R := ⟨⟨⟨{r | ∃ g ∈ J, ∀ s ∈ T, v s r = g s}, fun ⟨_, a, e⟩ ⟨_, b, e'⟩ => ⟨_, J.add_mem a b, by simp +contextual [e, e']⟩⟩,
      0, J.zero_mem, by simp⟩, fun r _ ⟨_, j, e⟩ => ⟨_, z r j, by simp +contextual [e]⟩⟩
    obtain ⟨n, g, j, u⟩ : a ∈ I.radical := by
      by_contra h
      obtain ⟨x, z, n⟩ := exists_algHom (k := k) h
      obtain ⟨s, m, rfl⟩ := onto x
      obtain ⟨g, j, ⟨d, r, u⟩, w⟩ := l s m fun h => n (by simp [e s m, h, hp.out.ne_zero])
      refine pow_ne_zero _ w ((u s m).symm.trans (z r ⟨_, J.smul_mem (⟨g, d, r, u⟩ ^ (p ^ d - 1)) j, fun s m => (u s m).trans ?_⟩))
      exact (pow_sub_one_mul (pow_ne_zero _ hp.out.ne_zero) _).symm
    exact ⟨p ^ i * n, g, j, fun s m => by rw [← u s m, map_pow, e s m, pow_mul]⟩

variable (k p R) in
def spec : Affine k p (R →ₐ[k] k) := of p univ id fun x => ⟨x, trivial, rfl⟩

theorem mem_spec {f : (R →ₐ[k] k) → k} : f ∈ (spec k p R).ring ↔ ∃ (e : ℕ) (r : R), ∀ x, x r = f x ^ p ^ e :=
  exists₂_congr fun _ _ => by simp

@[simp] theorem pts_spec : (spec k p R).pts = univ := rfl

end Affine

end RamanujanBound
