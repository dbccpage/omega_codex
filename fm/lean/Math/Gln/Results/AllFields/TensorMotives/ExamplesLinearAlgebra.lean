import Mathlib

set_option autoImplicit false

open TensorProduct DirectSum

namespace MainClauses.ArithmeticGeometry.Chow.Tensor.Example

variable {F : Type} (K : Type) {A V X Y : Type} [Field F] [Field K] [Algebra F K] [AddCommMonoid A] [Module F A] [AddCommMonoid V] [Module F V]
  [AddCommMonoid X] [Module F X] [AddCommMonoid Y] [Module F Y]

noncomputable abbrev form (t : V →ₗ[F] F) : K ⊗[F] V →ₗ[K] K := (AlgebraTensorModule.rid F K K).toLinearMap ∘ₗ t.baseChange K

theorem form_line {t : V →ₗ[F] F} {ι : A →ₗ[F] V} {u : A} (one : t (ι u) = 1) (span : ∀ x, x = t x • ι u) :
    form K t (ι.baseChange K (1 ⊗ₜ u)) = 1 ∧ ∀ x, x = form K t x • ι.baseChange K (1 ⊗ₜ u) := by
  refine ⟨by simp [one], fun x => ?_⟩
  induction x with
  | add x y hx hy => rw [map_add, add_smul, ← hx, ← hy]
  | tmul a x => exact (congrArg (a ⊗ₜ ·) (span x)).trans (by simp [smul_tmul'])

theorem form_parts {t : V →ₗ[F] F} {r : X →ₗ[F] F} {s : Y →ₗ[F] F} {p : V →ₗ[F] X} {q : V →ₗ[F] Y} {i : X →ₗ[F] V} {j : Y →ₗ[F] V} (h₁ : p ∘ₗ i = .id) (h₂ : q ∘ₗ i = 0)
    (h₃ : p ∘ₗ j = 0) (h₄ : q ∘ₗ j = .id) (h₅ : i ∘ₗ p + j ∘ₗ q = .id) (hr : t ∘ₗ i = r) (hs : t ∘ₗ j = s) :
    Function.Bijective ((p.baseChange K).prod (q.baseChange K)) ∧ ∀ x, form K t x = form K r (p.baseChange K x) + form K s (q.baseChange K x) := by
  have e (x) : i.baseChange K (p.baseChange K x) + j.baseChange K (q.baseChange K x) = x := by
    simpa [LinearMap.baseChange_comp] using LinearMap.congr_fun (congrArg (LinearMap.baseChange K) h₅) x
  refine ⟨Function.bijective_iff_has_inverse.2 ⟨fun z => i.baseChange K z.1 + j.baseChange K z.2, e, fun z => Prod.ext ?_ ?_⟩, fun x => ?_⟩
  · simp [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h₁, h₃]
  · simp [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h₂, h₄]
  · exact (congrArg (form K t) (e x).symm).trans (by simp [← hr, ← hs, LinearMap.baseChange_comp])

variable {K}

theorem sum_scalar {E : Type} {I : Type*} [Field E] [CharZero E] [CharZero F] (j : E →+* K) {u : I → V →ₗ[F] V} {q : I → ℚ} (h : ∀ c, u c = (q c : F) • .id) (p : I →₀ E) :
    (p.sum fun c a => j a • (u c).baseChange K) = j (p.sum fun c a => a * q c) • .id := by
  rw [Finsupp.sum, Finsupp.sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h, LinearMap.baseChange_smul, LinearMap.baseChange_id, map_mul, mul_smul, map_ratCast, ← algebraMap_smul K (q c : F), map_ratCast]

theorem finrank_two (V : ℕ → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] {a b : ℕ} (ne : a ≠ b) (e : V a ≃ₗ[F] V b) (one : Module.finrank F (V b) = 1)
    (zero : ∀ i, i ≠ a → i ≠ b → Subsingleton (V i)) : Module.finrank F (⨁ i, V i) = 2 := by
  have := Module.finite_of_finrank_eq_succ one
  have := Module.Finite.equiv e.symm
  have bij : Function.Bijective ((component F ℕ V a).prod (component F ℕ V b)) := by
    refine ⟨fun x y h => ext_component F fun i => ?_, fun z => ⟨lof F ℕ V a z.1 + lof F ℕ V b z.2, by simp [component.of, ne, ne.symm]⟩⟩
    by_cases ha : i = a
    · exact ha ▸ congrArg Prod.fst h
    by_cases hb : i = b
    · exact hb ▸ congrArg Prod.snd h
    · exact (zero i ha hb).elim _ _
  rw [(LinearEquiv.ofBijective _ bij).finrank_eq, Module.finrank_prod, e.finrank_eq, one]

end MainClauses.ArithmeticGeometry.Chow.Tensor.Example
