import Gln.Results.AllFields.RestrictedTensorProducts.Steps

set_option autoImplicit false

open NumberField Filter Matrix PiTensorProduct Module
open scoped TensorProduct Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.FlathDecomposition
open RamanujanSelberg AutomorphicRepresentation
open LocalCorrespondence (lf)
open LanglandsQuotient (IsGKSubmodule)

namespace Transp
theorem step {X : Type} [AddCommGroup X] [Module ℂ X] {W W' : Submodule ℂ X} {T : X →ₗ[ℂ] X} (h : ∀ f ∈ W, T f ∈ W') {x y z : X}
    (h1 : x - y ∈ W) (h2 : T y - z ∈ W') : T x - z ∈ W' := by
  have := W'.add_mem (h _ h1) h2
  rwa [map_sub, sub_add_sub_cancel] at this

section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem maps_of {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (W V : Submodule ℂ (H → ℂ)) (c : IrreducibleGKModule 𝕜 n)
    (S : Subquotient₂ c.N c.Q →ₗ[ℂ] H → ℂ) (h0 : ∃ y, S y ∉ W) (hV : ∀ y, S y ∈ V)
    (he : ∀ o (f f' : c.Q), f'.1 = act (.id _) o f.1 → S (Submodule.mkQ _ f') - act j o (S (Submodule.mkQ _ f)) ∈ W) :
    HasNonzeroGKModuleMap j W V c.N c.Q := by
  obtain ⟨T, hT⟩ := (S ∘ₗ (c.N.submoduleOf c.Q).mkQ).exists_extend
  have t : ∀ f (hf : f ∈ c.Q), T f = S (Submodule.mkQ _ ⟨f, hf⟩) := fun f hf => LinearMap.congr_fun hT ⟨f, hf⟩
  refine ⟨T, ?_, fun f hf => ?_, fun f hf => ⟨?_, fun o => ?_⟩⟩
  · obtain ⟨y, hy⟩ := h0
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ y
    refine ⟨f.1, f.2, ?_⟩
    rw [t f.1 f.2]
    exact hy
  · have z : (c.N.submoduleOf c.Q).mkQ ⟨f, c.irr.2.2.1.le hf⟩ = 0 := (Submodule.Quotient.mk_eq_zero _).2 hf
    rw [t f (c.irr.2.2.1.le hf), z, map_zero]
    exact W.zero_mem
  · rw [t f hf]
    exact hV _
  · have h1 : act (.id _) o f ∈ c.Q := by
      rcases o with k | X
      · exact (c.irr.2.1 f hf).1 k.1 k.2
      · exact (c.irr.2.1 f hf).2 X
    rw [t _ h1, t f hf]
    exact he o ⟨f, hf⟩ ⟨_, h1⟩ rfl

variable {F : Type} [Field F] [NumberField F]

theorem along {π π' : Rep F n} {T : AdelicFunction F n →ₗ[ℂ] AdelicFunction F n} (hV : ∀ f ∈ π.V, T f ∈ π'.V)
    (hW : ∀ f ∈ π.V, (T f ∈ π'.W ↔ f ∈ π.W))
    (hK : ∀ f ∈ π.V, ∀ k ∈ UnitaryMatrices n (InfiniteAdeleSpace F), T (rt (jArch k) f) - rt (jArch k) (T f) ∈ π'.W) (j : GL (Fin n) 𝕜 →* G F n)
    (hk : ∀ k ∈ UnitaryMatrices n 𝕜, ∃ κ ∈ UnitaryMatrices n (InfiniteAdeleSpace F), j k = jArch κ) (hl : ∀ f ∈ π.V, ∀ X, T (lie j X f) - lie j X (T f) ∈ π'.W) :
    (∀ M, π.Receives j M → π'.Receives j M) ∧
      ∀ N Q, IsGKSubmodule Q → N ≤ Q → HasNonzeroGKModuleMap j π.W π.V N Q → HasNonzeroGKModuleMap j π'.W π'.V N Q := by
  have h0 : ∀ f ∈ π.W, T f ∈ π'.W := fun f hf => (hW f (π.irr.2.2.1.le hf)).2 hf
  have h1 : ∀ f ∈ π.V, ∀ k ∈ UnitaryMatrices n 𝕜, T (rt (j k) f) - rt (j k) (T f) ∈ π'.W := fun f hf k h => by
    obtain ⟨κ, hκ, e⟩ := hk k h
    rw [e]
    exact hK f hf κ hκ
  constructor
  · rintro M ⟨S, ⟨f, hf, hn⟩, h⟩
    exact ⟨T ∘ₗ S, ⟨f, hf, fun d => hn ((hW _ (h f hf).1).1 d)⟩, fun f hf => ⟨hV _ (h f hf).1,
      fun k hk => step h0 ((h f hf).2.1 k hk) (h1 _ (h f hf).1 k hk), fun X => step h0 ((h f hf).2.2 X) (hl _ (h f hf).1 X)⟩⟩
  · rintro N Q - - ⟨S, ⟨f, hf, hn⟩, hN, h⟩
    refine ⟨T ∘ₗ S, ⟨f, hf, fun d => hn ((hW _ (h f hf).1).1 d)⟩, fun f hf => h0 _ (hN f hf),
      fun f hf => ⟨hV _ (h f hf).1, fun o => step h0 ((h f hf).2 o) ?_⟩⟩
    rcases o with k | X
    · exact h1 _ (h f hf).1 k.1 k.2
    · exact hl _ (h f hf).1 X
end

theorem transport (hR : Restrict) : Transport := by
  rintro F _ _ n π π' ⟨T, hT, h⟩
  have hV : ∀ f ∈ π.V, T f ∈ π'.V := fun f hf => hT.le (Submodule.mem_sup_left ⟨f, hf, rfl⟩)
  have h0 : ∀ f ∈ π.W, T f ∈ π'.W := fun f hf => (h f (π.irr.2.2.1.le hf)).1.2 hf
  refine ⟨?_, fun w => ⟨fun e => ?_, fun e c => ?_⟩⟩
  · rintro v σ ⟨S, ⟨y, hy⟩, hS⟩
    refine ⟨T ∘ₗ S, ⟨y, fun d => hy ((h _ (hS y).1).1.1 d)⟩, fun y => ⟨hV _ (hS y).1, fun g => step h0 ((hS y).2 g) ?_⟩⟩
    obtain ⟨k, e, -⟩ := (hR F n).1 v g
    rw [← e]
    exact (h _ (hS y).1).2.2.2 k
  · exact along hV (fun f hf => (h f hf).1) (fun f hf => (h f hf).2.2.1) _ (((hR F n).2.1 w).1 e)
      fun f hf => ((h f hf).2.1 w).1 e
  · exact along hV (fun f hf => (h f hf).1) (fun f hf => (h f hf).2.2.1) _ (((hR F n).2.1 w).2 e c)
      fun f hf => ((h f hf).2.1 w).2 e c

theorem ofProduct (hR : Restrict) : OfProduct := by
  intro F _ _ n π c e T h
  have hV : ∀ y, (∀ᶠ p in cofinite, y p = e p) → T (tprod ℂ y) ∈ π.V := fun y hy =>
    h.onto.le (Submodule.mem_sup_left ⟨_, Submodule.subset_span ⟨y, hy, rfl⟩, rfl⟩)
  obtain ⟨y, hy, hn⟩ : ∃ y, (∀ᶠ p in cofinite, y p = e p) ∧ T (tprod ℂ y) ∉ π.W := by
    by_contra d
    refine π.irr.2.2.1.not_ge (h.onto.ge.trans (sup_le (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)) le_rfl))
    rintro _ ⟨y, hy, rfl⟩
    exact by_contra fun q => d ⟨y, hy, q⟩
  have up : ∀ p (z : c.V p), ∀ᶠ q in cofinite, Function.update y p z q = e q := fun p z => by
    filter_upwards [hy, Filter.eventually_cofinite_ne p] with q h1 h2
    rw [Function.update_of_ne h2, h1]
  let S : ∀ p, c.V p →ₗ[ℂ] AdelicFunction F n := fun p => T ∘ₗ (tprod ℂ (s := fun p => c.V p)).toLinearMap y p
  have s : ∀ p z, S p z = T (tprod ℂ (Function.update y p z)) := fun _ _ => rfl
  have s0 : ∀ p, ∃ z, S p z ∉ π.W := fun p => ⟨y p, by rw [s, Function.update_eq_self]; exact hn⟩
  have sV : ∀ p z, S p z ∈ π.V := fun p z => hV _ (up p z)
  refine ⟨fun v => ⟨S (.inl v), s0 (.inl v), fun z => ⟨sV (.inl v) z, fun g => ?_⟩⟩,
    fun w => maps_of _ _ _ _ (S (.inr (.inl w))) (s0 (.inr (.inl w))) (sV (.inr (.inl w))) fun o f f' q => h.real w o f f' y hy q,
    fun w => maps_of _ _ _ _ (S (.inr (.inr w))) (s0 (.inr (.inr w))) (sV (.inr (.inr w))) fun o f f' q => h.complex w o f f' y hy q⟩
  have u1 : ∀ p (z : c.V p), Function.update y p z p = z := fun p z => Function.update_self p z y
  have u2 : ∀ p q (z : c.V p), q ≠ p → Function.update y p z q = y q := fun p q z d => Function.update_of_ne d z y
  obtain ⟨k, q, hk⟩ := (hR F n).1 v g
  rw [← q]
  refine h.finite k _ (Function.update y (.inl v) z) (Function.update y (.inl v) ((c.fin v).π g z)) (up _ _) hk
    (fun u => ?_) fun w => ?_
  · have r : ∀ (a b : GL (Fin n) (u.adicCompletion F)) (x x' : (c.fin u).V), a = b → x = x' →
        (c.fin u).π a x = (c.fin u).π b x' := fun a b x x' h1 h2 => by rw [h1, h2]
    by_cases d : u = v
    · subst d
      exact (u1 (.inl u) _).trans (r _ _ _ _ (Pi.mulSingle_eq_same (M := fun v : Pl F => GL (Fin n) (v.adicCompletion F)) u g) (u1 (.inl u) z)).symm
    · have d' : (Sum.inl u : Place F) ≠ .inl v := fun x => d (Sum.inl.inj x)
      exact (u2 (.inl v) (.inl u) _ d').trans ((r _ _ _ _ (Pi.mulSingle_eq_of_ne (M := fun v : Pl F => GL (Fin n) (v.adicCompletion F)) d g) (u2 (.inl v) (.inl u) z d')).trans
        (LinearMap.congr_fun (map_one (c.fin u).π) _)).symm
  · exact (u2 (.inl v) (.inr w) _ Sum.inr_ne_inl).trans (u2 (.inl v) (.inr w) z Sum.inr_ne_inl).symm
end Transp

theorem asTransport : AsTransport := fun h => ⟨Transp.transport h, Transp.ofProduct h⟩

end MainClauses.ArithmeticGeometry.FlathDecomposition
