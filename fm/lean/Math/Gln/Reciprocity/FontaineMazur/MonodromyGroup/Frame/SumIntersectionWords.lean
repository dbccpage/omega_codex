import Gln.Reciprocity.FontaineMazur.Ground.Product.RunningMeans

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

inductive Word (α : Type*)
  | var (a : α)
  | bot
  | top
  | sup (Φ Ψ : Word α)
  | inf (Φ Ψ : Word α)

namespace Word

variable {α β L M : Type*} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M] (Φ : Word α) {x y : α → L}

@[simp] def eval : Word α → (α → L) → L
  | var a, x => x a
  | bot, _ => ⊥
  | top, _ => ⊤
  | sup Φ Ψ, x => Φ.eval x ⊔ Ψ.eval x
  | inf Φ Ψ, x => Φ.eval x ⊓ Ψ.eval x

@[simp] def letters : Word α → List α
  | var a => [a]
  | bot | top => []
  | sup Φ Ψ | inf Φ Ψ => Φ.letters ++ Ψ.letters

@[simp] def bind : Word α → (α → Word β) → Word β
  | var a, f => f a
  | bot, _ => bot
  | top, _ => top
  | sup Φ Ψ, f => sup (Φ.bind f) (Ψ.bind f)
  | inf Φ Ψ, f => inf (Φ.bind f) (Ψ.bind f)

@[simp] theorem eval_bind (f : α → Word β) (x : β → L) : (Φ.bind f).eval x = Φ.eval fun a => (f a).eval x := by
  induction Φ <;> simp [*]

theorem map_eval (f : BoundedLatticeHom L M) (x : α → L) : f (Φ.eval x) = Φ.eval fun a => f (x a) := by
  induction Φ <;> simp [*]

theorem eval_apply {ι : Type*} (x : α → ι → L) (i : ι) : Φ.eval x i = Φ.eval fun a => x a i := by
  induction Φ <;> simp [*]

theorem eval_rel {r : L → M → Prop} {y : α → M} (bot : r ⊥ ⊥) (top : r ⊤ ⊤)
    (sup : ∀ {a b c d}, r a b → r c d → r (a ⊔ c) (b ⊔ d)) (inf : ∀ {a b c d}, r a b → r c d → r (a ⊓ c) (b ⊓ d))
    (h : ∀ a ∈ Φ.letters, r (x a) (y a)) : r (Φ.eval x) (Φ.eval y) := by
  induction Φ with
  | var a => exact h a (by simp)
  | bot => exact bot
  | top => exact top
  | sup _ _ i j => exact sup (i fun a ha => h a (by simp [ha])) (j fun a ha => h a (by simp [ha]))
  | inf _ _ i j => exact inf (i fun a ha => h a (by simp [ha])) (j fun a ha => h a (by simp [ha]))

theorem eval_induction {p : L → Prop} (bot : p ⊥) (top : p ⊤) (sup : ∀ {a b}, p a → p b → p (a ⊔ b))
    (inf : ∀ {a b}, p a → p b → p (a ⊓ b)) (h : ∀ a ∈ Φ.letters, p (x a)) : p (Φ.eval x) :=
  Φ.eval_rel (r := fun a _ => p a) (y := x) bot top sup inf h

theorem eval_congr (h : ∀ a ∈ Φ.letters, x a = y a) : Φ.eval x = Φ.eval y :=
  Φ.eval_rel (r := Eq) rfl rfl (congrArg₂ _) (congrArg₂ _) h

theorem dist_eval_le [MetricLattice L] {ε : ℝ} (h : ∀ a ∈ Φ.letters, dist (x a) (y a) ≤ ε) :
    dist (Φ.eval x) (Φ.eval y) ≤ Φ.letters.length * ε := by
  induction Φ with
  | var a => simpa using h
  | bot => simp
  | top => simp
  | sup _ _ i j =>
    simpa [add_mul] using (dist_sup_sup_le_add _ _ _ _).trans
      (add_le_add (i fun a ha => h a (by simp [ha])) (j fun a ha => h a (by simp [ha])))
  | inf _ _ i j =>
    simpa [add_mul] using (dist_inf_inf_le_add _ _ _ _).trans
      (add_le_add (i fun a ha => h a (by simp [ha])) (j fun a ha => h a (by simp [ha])))

protected def atLeast (V : ℕ → Word α) : (n j : ℕ) → Word α
  | 0, j => if j = 0 then top else bot
  | n + 1, j => sup (Word.atLeast V n j) (inf (Word.atLeast V n (j - 1)) (V n))

@[simp] theorem eval_atLeast (V : ℕ → Word α) (x : α → L) (n j : ℕ) :
    (Word.atLeast V n j).eval x = atLeast (fun k => (V k).eval x) n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [Word.atLeast, atLeast]
  | succ n ih => simp [Word.atLeast, atLeast_succ, ih]

end Word

end FontaineMazurTheory.Monodromy
