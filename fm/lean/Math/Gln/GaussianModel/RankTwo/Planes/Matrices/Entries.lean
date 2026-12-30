import Gln.GaussianModel.RankTwo.Planes.Matrices.Defs

namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Matrix
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker
variable {τ : Scale} {ι ι' μ μ' : τ → Type} {P P' P'' : (τ → Qbar) → Prop} {x y : τ → Qbar}

namespace SumClosed
variable [SumClosed P]

theorem zero : P fun _ => 0 :=
  long_sum (ι := fun _ => Unit) (s := fun _ => ∅) (f := 0) (.const 0) fun _ h => by simpa using h.exists

theorem ite {p : τ → Prop} [DecidablePred p] (h : (∀ᶠ i in τ.𝒰, p i) → P x) (h' : (∀ᶠ i in τ.𝒰, ¬p i) → P y) : P fun i => if p i then x i else y i :=
  (τ.𝒰.em p).elim (fun e => SumClosed.congr (h e) (e.mono fun _ h => (ite_eq_left h).symm)) fun e => SumClosed.congr (h' e) (e.mono fun _ h => (ite_eq_right h).symm)

theorem sum {α : Type} {s : Finset α} {f : α → τ → Qbar} (h : ∀ a ∈ s, P (f a)) : P fun i => ∑ a ∈ s, f a i :=
  long_sum (s := fun _ => s) (f := fun i a => f a i) (.const _) fun _ e =>
    let ⟨a, m, e⟩ := (Ultrafilter.eventually_exists_mem_iff s.finite_toSet).1 e; SumClosed.congr (h a m) e

theorem add (h : P x) (h' : P y) : P fun i => x i + y i := by simpa using sum (P := P) (s := .univ) (f := ![x, y]) (by simp [h, h'])

theorem sub (h : P x) (h' : P y) : P fun i => x i - y i := by simpa only [sub_eq_add_neg] using add h (neg h')

end SumClosed

variable (P) in
def RingClosed.subring [RingClosed P] : Subring (τ → Qbar) where
  carrier := {x | P x}
  mul_mem' := RingClosed.mul (P := P)
  one_mem' := RingClosed.one (P := P)
  add_mem' := SumClosed.add (P := P)
  zero_mem' := SumClosed.zero (P := P)
  neg_mem' := SumClosed.neg (P := P)

theorem RingClosed.int [RingClosed P] (n : ℤ) : P fun _ => n := intCast_mem (subring P) n

namespace Entries
variable {a a' : ∀ i, Matrix (ι' i) (ι i) Qbar} {b : ∀ i, Matrix (μ' i) (μ i) Qbar}

theorem mono (h : Entries P a) (l : ∀ x, P x → P' x) : Entries P' a := fun _ e => l _ (h e)

theorem entry (h : Entries P a) (u : ∀ i, ι' i) (v : ∀ i, ι i) : P fun i => a i (u i) (v i) := h (.of_forall fun _ => ⟨_, _, rfl⟩)

theorem of_subset (h : Entries P a) (e : ∀ᶠ i in τ.𝒰, ∀ u v, ∃ u' v', a i u' v' = b i u v) : Entries P b :=
  fun _ k => h ((e.and k).mono fun _ ⟨e, u, v, k⟩ => k ▸ e u v)

theorem congr (h : Entries P a) (e : ∀ᶠ i in τ.𝒰, a i = a' i) : Entries P a' := h.of_subset (e.mono fun _ e u v => ⟨u, v, by rw [e]⟩)

theorem submatrix (h : Entries P a) (e : ∀ i, μ' i → ι' i) (f : ∀ i, μ i → ι i) : Entries P fun i => (a i).submatrix (e i) (f i) :=
  h.of_subset (.of_forall fun _ _ _ => ⟨_, _, rfl⟩)

theorem transpose (h : Entries P a) : Entries P fun i => (a i)ᵀ := h.of_subset (.of_forall fun _ _ _ => ⟨_, _, rfl⟩)

theorem or (h : Entries P a) (h' : Entries P b) {x : τ → Qbar} (e : ∀ᶠ i in τ.𝒰, (∃ u v, a i u v = x i) ∨ ∃ u v, b i u v = x i) : P x :=
  (Ultrafilter.eventually_or.1 e).elim (h ·) (h' ·)

theorem fromRows {b : ∀ i, Matrix (μ' i) (ι i) Qbar} (h : Entries P a) (h' : Entries P b) : Entries P fun i => fromRows (a i) (b i) :=
  fun _ e => h.or h' (by simpa using e)

theorem fromCols {b : ∀ i, Matrix (ι' i) (μ i) Qbar} (h : Entries P a) (h' : Entries P b) : Entries P fun i => fromCols (a i) (b i) := by
  simpa [transpose_fromRows] using (h.transpose.fromRows h'.transpose).transpose

theorem fromBlocks {p : ∀ i, Matrix (ι' i) (μ i) Qbar} {q : ∀ i, Matrix (μ' i) (ι i) Qbar} (h : Entries P a) (k : Entries P p) (k' : Entries P q)
    (h' : Entries P b) : Entries P fun i => fromBlocks (a i) (p i) (q i) (b i) := by
  simpa using (h.fromCols k).fromRows (k'.fromCols h')

theorem sigma {α : Type} [Finite α] {ι' : α → τ → Type} {a : ∀ i, Matrix (Σ k, ι' k i) (ι i) Qbar}
    (h : ∀ k, Entries P fun i => (a i).submatrix (Sigma.mk k) id) : Entries P a := fun _ e =>
  let ⟨k, e⟩ := Ultrafilter.eventually_exists_iff.1 (e.mono fun _ => Sigma.exists.1); h k e

theorem rows {α : Type} [Finite α] {a : ∀ i, Matrix (α × ι' i) (ι i) Qbar} (h : ∀ k, Entries P fun i => (a i).submatrix (k, ·) id) : Entries P a :=
  fun _ e => let ⟨k, e⟩ := Ultrafilter.eventually_exists_iff.1 (e.mono fun _ => Prod.exists.1); h k e

theorem kronecker [SumClosed P''] (h : Entries P a) (h' : Entries P' b) (m : ∀ x y, P x → P' y → P'' fun i => x i * y i) :
    Entries P'' fun i => a i ⊗ₖ b i := fun x e => by
  obtain ⟨f, e⟩ := (e.mono fun i ⟨u, v, e⟩ => (⟨(a i u.1 v.1, b i u.2 v.2), ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, e⟩ :
    ∃ p : Qbar × Qbar, (∃ u v, a i u v = p.1) ∧ (∃ u v, b i u v = p.2) ∧ p.1 * p.2 = x i)).choice
  exact SumClosed.congr (m _ _ (h (e.mono fun _ h => h.1)) (h' (e.mono fun _ h => h.2.1))) (e.mono fun _ h => h.2.2)

theorem mul_of [SumClosed P''] [∀ i, Fintype (ι i)] {b : ∀ i, Matrix (ι i) (μ i) Qbar} (h : Entries P a) (h' : Entries P' b)
    (p : τ.Poly fun i => Fintype.card (ι i)) (m : ∀ x y, P x → P' y → P'' fun i => x i * y i) : Entries P'' fun i => a i * b i := fun x e => by
  obtain ⟨f, e⟩ := (skolem (α := fun i => ι i → Qbar) (P := fun i f => ∑ w, f w = x i ∧ ∀ w, ∃ u v, (a i ⊗ₖ b i) u v = f w)).1
    (e.mono fun i ⟨u, v, e⟩ => ⟨fun w => a i u w * b i w v, e, fun w => ⟨(u, w), (w, v), rfl⟩⟩)
  exact SumClosed.congr (SumClosed.long_sum (f := f) p fun _ k => h.kronecker h' m ((e.and k).mono fun _ ⟨e, w, _, k⟩ => k ▸ e.2 w)) (e.mono fun _ h => h.1)

theorem smul_of [SumClosed P''] (h : P x) (h' : Entries P' a) (m : ∀ x y, P x → P' y → P'' fun i => x i * y i) : Entries P'' fun i => x i • a i := fun y e => by
  obtain ⟨f, e⟩ := (e.mono fun i ⟨u, v, e⟩ => (⟨_, ⟨u, v, rfl⟩, e⟩ : ∃ z, (∃ u v, a i u v = z) ∧ x i * z = y i)).choice
  exact SumClosed.congr (m _ _ h (h' (e.mono fun _ h => h.1))) (e.mono fun _ h => h.2)

section
variable [SumClosed P]

theorem of_fun {α : Type} [Nonempty α] (f : τ → α → Qbar) (p : τ → α → Prop) (e : ∀ᶠ i in τ.𝒰, ∀ u v, ∃ k, p i k ∧ f i k = a i u v)
    (h : ∀ k : τ → α, (∀ᶠ i in τ.𝒰, p i (k i)) → P fun i => f i (k i)) : Entries P a := fun x k => by
  obtain ⟨k, e⟩ := ((e.and k).mono fun i ⟨e, u, v, k⟩ => (k ▸ e u v : ∃ k, p i k ∧ f i k = x i)).choice
  exact SumClosed.congr (h k (e.mono fun _ h => h.1)) (e.mono fun _ h => h.2)

theorem of_nat {m n : τ → ℕ} (f : τ → ℕ → ℕ → Qbar)
    (h : ∀ u v : τ → ℕ, (∀ᶠ i in τ.𝒰, u i < m i) → (∀ᶠ i in τ.𝒰, v i < n i) → P fun i => f i (u i) (v i)) :
    Entries P fun i => Matrix.of fun (u : Fin (m i)) (v : Fin (n i)) => f i u v :=
  of_fun (α := ℕ × ℕ) (fun i k => f i k.1 k.2) (fun i k => k.1 < m i ∧ k.2 < n i) (.of_forall fun _ u v => ⟨(u, v), ⟨u.2, v.2⟩, rfl⟩)
    fun _ e => h _ _ (e.mono fun _ h => h.1) (e.mono fun _ h => h.2)

theorem of_eq (h : P x) (e : ∀ᶠ i in τ.𝒰, ∀ u v, a i u v = x i) : Entries P a :=
  fun _ k => SumClosed.congr h ((e.and k).mono fun _ ⟨e, u, v, k⟩ => (e u v).symm.trans k)

@[simp] theorem zero : Entries P fun i => (0 : Matrix (ι' i) (ι i) Qbar) := of_eq SumClosed.zero (by simp)

theorem of_entries (h : Entries P a) (e : ∀ᶠ i in τ.𝒰, ∀ u v, b i u v = 0 ∨ ∃ u' v', a i u' v' = b i u v) : Entries P b := fun _ k =>
  (zero (ι' := μ') (ι := μ)).or h ((e.and k).mono fun _ ⟨e, u, v, k⟩ => k ▸ (e u v).imp_left fun h => ⟨u, v, h.symm⟩)

theorem neg (h : Entries P a) : Entries P fun i => -a i := fun x e => by
  simpa using SumClosed.neg (h (x := fun i => -x i) (by simpa [neg_eq_iff_eq_neg] using e))

theorem add (h : Entries P a) (h' : Entries P a') : Entries P fun i => a i + a' i := fun x e => by
  obtain ⟨f, e⟩ := (e.mono fun i ⟨u, v, e⟩ => (⟨_, ⟨u, v, rfl⟩, u, v, eq_sub_of_add_eq' e⟩ : ∃ z, (∃ u v, a i u v = z) ∧ ∃ u v, a' i u v = x i - z)).choice
  simpa using SumClosed.add (h (e.mono fun _ h => h.1)) (h' (e.mono fun _ h => h.2))

theorem sub (h : Entries P a) (h' : Entries P a') : Entries P fun i => a i - a' i := by simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum {α : Type*} {s : Finset α} {a : α → ∀ i, Matrix (ι' i) (ι i) Qbar} (h : ∀ k ∈ s, Entries P (a k)) : Entries P fun i => ∑ k ∈ s, a k i := by
  simpa only [Finset.sum_fn] using Finset.sum_induction a (Entries P) (fun _ _ => add) zero h

theorem scalar [∀ i, DecidableEq (ι i)] (h : P x) : Entries P fun i => x i • (1 : Matrix (ι i) (ι i) Qbar) :=
  (of_eq (a := fun i => .of fun _ _ : Unit => x i) h (by simp)).of_entries (.of_forall fun i u v => by by_cases e : u = v <;> simp [e])

end

variable [RingClosed P]

theorem of_zero_one (h : ∀ i u v, a i u v = 0 ∨ a i u v = 1) : Entries P a :=
  (of_eq (a := fun _ => .of fun _ _ : Unit => 1) RingClosed.one (by simp)).of_entries (.of_forall fun i u v => by simpa [eq_comm] using h i u v)

@[simp] theorem one [∀ i, DecidableEq (ι i)] : Entries P fun i => (1 : Matrix (ι i) (ι i) Qbar) := by simpa using scalar (ι := ι) (RingClosed.one (P := P))

theorem mul [∀ i, Fintype (ι i)] {b : ∀ i, Matrix (ι i) (μ i) Qbar} (h : Entries P a) (h' : Entries P b) (p : τ.Poly fun i => Fintype.card (ι i)) :
    Entries P fun i => a i * b i := h.mul_of h' p fun _ _ => RingClosed.mul

theorem smul (h' : Entries P a) (h : P x) : Entries P fun i => x i • a i := smul_of h h' fun _ _ => RingClosed.mul

end Entries
end RankTwoForms.Planes
