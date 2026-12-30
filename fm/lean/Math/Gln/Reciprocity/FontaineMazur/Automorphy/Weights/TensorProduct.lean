import Mathlib

namespace FontaineMazurTheory.Weights

variable {M : Type} [AddCommMonoid M]

def sums (A B : Multiset M) : Multiset M := A.bind fun a => B.map (a + ·)

@[simp] theorem sums_singleton (A : Multiset M) (b : M) : sums A {b} = A.map (· + b) := Multiset.bind_singleton ..

theorem map_sums {N : Type} [AddCommMonoid N] {f g h : M → N} (eq : ∀ a b, h (a + b) = f a + g b) (A B : Multiset M) :
    (sums A B).map h = sums (A.map f) (B.map g) := by
  simp [sums, Multiset.map_bind, Multiset.bind_map, eq]

theorem sum_map_sums {R : Type} [CommSemiring R] {f : M → R} (mul : ∀ a b, f (a + b) = f a * f b) (A B : Multiset M) :
    ((sums A B).map f).sum = (A.map f).sum * (B.map f).sum := by
  simp [sums, Multiset.map_bind, mul, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

theorem exists_eq_of_sum_eq {ι G R : Type} [Fintype ι] [MulOneClass G] [CommRing R] [IsDomain R] [CharZero R] {f g : ι → G →* R}
    (eq : ∀ x, ∑ i, f i x = ∑ i, g i x) (i : ι) : ∃ j, g j = f i := by
  classical
  have same : ∑ i, Finsupp.single (f i) (1 : R) = ∑ i, Finsupp.single (g i) 1 :=
    linearIndependent_monoidHom G R (funext fun x => by simpa using eq x)
  by_contra! no
  have : ∀ j, f j ≠ f i := by simpa [Finsupp.single_apply, no] using DFunLike.congr_fun same (f i)
  exact this i rfl

theorem exists_eq_of_sums [UniqueSums M] {ι : Type} [Fintype ι] (R : (ι → Multiset M) → (ι → Multiset M) → Prop)
    (mul : ∀ {A B A' B'}, R A B → R A' B' → R (fun i => sums (A i) (A' i)) fun i => sums (B i) (B' i))
    (total : ∀ {A B}, R A B → ∑ i, A i = ∑ i, B i) (i : ι) : ∃ j, ∀ A B, R A B → A i = B j := by
  classical
  obtain ⟨P, inj, product⟩ : ∃ P : Multiset M →+ AddMonoidAlgebra ℤ M, Function.Injective P ∧ ∀ A B, P (sums A B) = P A * P B := by
    refine ⟨Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (.single · 1)), fun A B eq => Multiset.ext' fun a => ?_,
      sum_map_sums fun a b => by simp⟩
    have count (A : Multiset M) : (A.map (AddMonoidAlgebra.single · (1 : ℤ))).sum.coeff a = A.count a := by
      induction A using Multiset.induction <;> simp [Multiset.count_cons, Finsupp.single_apply, eq_comm, add_comm, *]
    exact Int.ofNat_inj.1 ((count A).symm.trans ((congrArg (·.coeff a) eq).trans (count B)))
  let S : Submonoid (ι → AddMonoidAlgebra ℤ M × AddMonoidAlgebra ℤ M) :=
    { carrier := {x | x = 1 ∨ ∃ A B, R A B ∧ x = fun i => (P (A i), P (B i))}
      one_mem' := .inl rfl
      mul_mem' := by
        rintro x y (rfl | ⟨A, B, h, rfl⟩) mem
        · rwa [one_mul]
        obtain rfl | ⟨A', B', h', rfl⟩ := mem
        exacts [.inr ⟨A, B, h, mul_one _⟩, .inr ⟨_, _, mul h h', funext fun i => by simp [product]⟩] }
  have : CharZero (AddMonoidAlgebra ℤ M) := (AddMonoidAlgebra.lift ℤ ℤ M 1).toRingHom.charZero
  have : IsDomain (AddMonoidAlgebra ℤ M) := NoZeroDivisors.to_isDomain _
  let f (i : ι) := (Pi.evalMonoidHom _ i).comp S.subtype
  obtain ⟨j, eq⟩ := exists_eq_of_sum_eq (f := fun i => (MonoidHom.fst ..).comp (f i)) (g := fun i => (MonoidHom.snd ..).comp (f i)) (by
    rintro ⟨_, rfl | ⟨A, B, h, rfl⟩⟩
    exacts [rfl, (map_sum P A _).symm.trans ((congrArg P (total h)).trans (map_sum P B _))]) i
  exact ⟨j, fun A B h => inj (DFunLike.congr_fun eq ⟨_, .inr ⟨A, B, h, rfl⟩⟩).symm⟩

def Dominates (A B : Multiset ℤ) : Prop := ∀ s ≤ B, ∃ t ≤ A, t.card = s.card ∧ s.sum ≤ t.sum

theorem Dominates.antisymm {A B : Multiset ℤ} (a : Dominates A B) (b : Dominates B A) : A = B := by
  let g (A : Multiset ℤ) (c : ℤ) := (A.map fun x => (x - c).toNat).sum
  have cons (x A c) : g (x ::ₘ A) c = (x - c).toNat + g A c := by simp [g]
  have le {A B} (a : Dominates A B) c : g B c ≤ g A c := by
    have eq : g B c + (B.filter (c ≤ ·)).card * c = (B.filter (c ≤ ·)).sum := B.induction (by simp [g]) fun x B ih => by
      by_cases k : c ≤ x <;> simp [cons, k, add_mul] <;> omega
    obtain ⟨t, sub, card, sum⟩ := a _ (B.filter_le (c ≤ ·))
    have low : t.sum ≤ g t c + t.card * c := t.induction (by simp) fun x s ih => by simp [cons, add_mul]; omega
    obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.1 sub
    have : g (t + u) c = g t c + g u c := by simp [g]
    rw [card] at low
    omega
  have count (A : Multiset ℤ) c : A.count c + 2 * g A c = g A (c + 1) + g A (c - 1) :=
    A.induction (by simp [g]) fun x A ih => by simp only [cons, Multiset.count_cons]; split_ifs <;> omega
  ext c
  have := count A c
  simp only [fun c => (le b c).antisymm (le a c), ← count] at this
  omega

end FontaineMazurTheory.Weights
