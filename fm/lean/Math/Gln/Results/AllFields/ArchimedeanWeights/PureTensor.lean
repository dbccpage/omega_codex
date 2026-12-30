import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.RestrictedTensorProducts.Main

set_option autoImplicit false

open NumberField Matrix Filter PiTensorProduct
open scoped Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Types
open RamanujanSelberg (G)
open AutomorphicRepresentation (Rep UnitaryMatrices rt)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding IrreducibleGKModule HasNonzeroGKModuleMap Components)

theorem tprod_ne {ι : Type} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] {y : ∀ i, Y i} (h : ∀ i, y i ≠ 0) : PiTensorProduct.tprod ℂ y ≠ 0 := fun z => by
  choose l hl using fun i => Module.Projective.exists_dual_eq_one ℂ (h i)
  obtain ⟨L, hL, -⟩ := FlathDecomposition.result.1 ι ℂ Y y (fun x => ∏ᶠ i, l i (x i)) fun x hx i => by
    have e (a) : ∏ᶠ k, l k (Function.update x i a k) = l i a * ∏ᶠ (k) (_ : k ≠ i), l k (x k) := by
      rw [← mul_finprod_cond_ne i (((eventually_cofinite.1 hx).insert i).subset fun k m => by_contra fun c => ?_), Function.update_self]
      · exact congrArg _ (finprod_congr fun k => finprod_congr fun n => by rw [Function.update_of_ne n])
      · rw [Set.mem_insert_iff, not_or, Set.mem_ofPred_eq, not_not] at c
        exact m ((congrArg _ ((Function.update_of_ne c.1 ..).trans c.2)).trans (hl k))
    exact ⟨fun a b => by rw [e, e, e, map_add, add_mul], fun c a => by rw [e, e, map_smul, smul_mul_assoc]⟩
  have := hL y 0 (.of_forall fun _ => rfl) z.symm
  simp [hl] at this

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def Has {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* G F n) (π : Rep F n) (R : GL (Fin n) 𝕜 → ℂ → Prop) : Prop :=
  ∃ c : IrreducibleGKModule 𝕜 n, HasNonzeroGKModuleMap j π.W π.V c.N c.Q ∧ ∃ f : c.Q, f.1 ∉ c.N ∧ ∀ κ a, R κ a → rt κ f.1 = a • f.1

theorem joint {π : Rep F n} (o : π.W = ⊥) {R : RealPlace F → _ → ℂ → Prop} {S : ComplexPlace F → _ → ℂ → Prop}
    (r : ∀ w, Has (realPlaceEmbedding₂ w) π (R w)) (s : ∀ w, Has (complexPlaceAdelicEmbedding w) π (S w)) : ∃ ψ ∈ π.V, ψ ≠ 0 ∧
    (∀ w, ∀ κ ∈ UnitaryMatrices n ℝ, ∀ a, R w κ a → rt (realPlaceEmbedding₂ w κ) ψ = a • ψ) ∧ ∀ w, ∀ κ ∈ UnitaryMatrices n ℂ, ∀ a, S w κ a → rt (complexPlaceAdelicEmbedding w κ) ψ = a • ψ := by
  obtain ⟨-, ⟨c₀, h₀⟩, fa⟩ := (FlathDecomposition.result.2 F).1 n π
  choose cr mr fr nr er using r
  choose cc mc fc nc ec using s
  let c : Components F n := ⟨c₀.fin, cr, cc⟩
  obtain ⟨⟨e, he⟩, pr, -⟩ := (fa c).2 ⟨h₀.1, mr, mc⟩
  obtain ⟨T, P⟩ := pr e he
  have ex (v) : ∃ x : c.V (.inl v), x ≠ 0 ∧ (e (.inl v) ≠ 0 → x = e (.inl v)) := by
    by_cases z : e (.inl v) = 0
    · obtain ⟨x, hx⟩ := @exists_ne _ (FlathDecomposition.localFin F n v (c₀.fin v)).1.1 0
      exact ⟨x, hx, fun q => (q z).elim⟩
    · exact ⟨_, z, fun _ => rfl⟩
  choose x nx hx using ex
  let y : ∀ p, c.V p := fun p => match p with
    | .inl v => x v
    | .inr (.inl w) => Submodule.mkQ _ (fr w)
    | .inr (.inr w) => Submodule.mkQ _ (fc w)
  have ae : ∀ᶠ p in cofinite, y p = e p := eventually_cofinite.2 ((((eventually_cofinite.1 he).image Sum.inl).union (Set.finite_range Sum.inr)).subset (by
    rintro (v | w) m
    · exact .inl ⟨v, fun q => m (hx v q.1), rfl⟩
    · exact .inr ⟨w, rfl⟩))
  have ne : ∀ p, y p ≠ 0 := by
    rintro (v | w | w)
    · exact nx v
    · exact fun q => nr w ((Submodule.Quotient.mk_eq_zero ((cr w).N.submoduleOf (cr w).Q)).1 q)
    · exact fun q => nc w ((Submodule.Quotient.mk_eq_zero ((cc w).N.submoduleOf (cc w).Q)).1 q)
  have m : PiTensorProduct.tprod ℂ y ∈ FlathDecomposition.restricted e := Submodule.subset_span ⟨y, ae, rfl⟩
  have k {_ : DecidableEq (FlathDecomposition.Place F)} {p x x'} {a : ℂ} {A : (G F n → ℂ) → G F n → ℂ} (h : T (PiTensorProduct.tprod ℂ (Function.update y p x')) -
      A (T (PiTensorProduct.tprod ℂ (Function.update y p x))) ∈ π.W) (b : x = y p) (b' : x' = a • x) : A (T (PiTensorProduct.tprod ℂ y)) = a • T (PiTensorProduct.tprod ℂ y) := by
    rwa [b', b, MultilinearMap.map_update_smul, Function.update_eq_self, map_smul, o, Submodule.mem_bot, sub_eq_zero, eq_comm] at h
  exact ⟨T (PiTensorProduct.tprod ℂ y), P.onto.le (Submodule.mem_sup_left ⟨_, m, rfl⟩), fun z => tprod_ne ne (P.injective _ m (z ▸ π.W.zero_mem)),
    fun w κ q a h => k (A := FlathDecomposition.act (realPlaceEmbedding₂ w) (.inl ⟨κ, q⟩)) (P.real w _ (fr w) (a • fr w) y ae (er w κ a h).symm) rfl rfl,
    fun w κ q a h => k (A := FlathDecomposition.act (complexPlaceAdelicEmbedding w) (.inl ⟨κ, q⟩)) (P.complex w _ (fc w) (a • fc w) y ae (ec w κ a h).symm) rfl rfl⟩

end MainClauses.ArithmeticGeometry.Congruence.Types
