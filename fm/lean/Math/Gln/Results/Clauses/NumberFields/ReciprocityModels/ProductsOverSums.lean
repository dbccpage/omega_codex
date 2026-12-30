import Mathlib

set_option autoImplicit false

open Filter

namespace MainClauses.ArithmeticGeometry.Model

theorem hasProd_finprod {ι : Type} {f : ι → ℂ} (h : ∀ᶠ i in cofinite, f i = 1) : HasProd f (∏ᶠ i, f i) :=
  have h : Function.HasFiniteMulSupport f := h
  tprod_eq_finprod (L := SummationFilter.unconditional ι) h ▸ (multipliable_of_hasFiniteMulSupport h).hasProd

theorem eventually_sum {α β : Type} [Finite β] {p : α ⊕ β → Prop} (h : ∀ᶠ a in cofinite, p (.inl a)) : ∀ᶠ v in cofinite, p v := by
  refine ((Set.Finite.image Sum.inl h).union (Set.finite_range Sum.inr)).subset ?_
  rintro (a | b) n
  exacts [.inl ⟨a, n, rfl⟩, .inr ⟨b, rfl⟩]

theorem hasProd_sum {α β : Type} [Fintype β] {f : α ⊕ β → ℂ} {a : ℂ} (h : HasProd (f ∘ Sum.inl) a) : HasProd f (a * ∏ b, f (.inr b)) :=
  h.sum (hasProd_fintype (f ∘ Sum.inr))

end MainClauses.ArithmeticGeometry.Model
