import Gln.Results.AllFields.RestrictedTensorProducts.Steps

set_option autoImplicit false

open NumberField Filter Matrix Module
open scoped TensorProduct Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.FlathDecomposition
open RamanujanSelberg AutomorphicRepresentation
open LanglandsQuotient (IsGKSubmodule)

namespace Factor
section
variable {O X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
  {a : O → End ℂ X} {b : O → End ℂ Y} {c : O → End ℂ Z}

theorem map_top (s : Simple b) {f : X →ₗ[ℂ] Y} (h : IsEquivariant₂ a b f) (U : Submodule ℂ X) (st : ∀ o, ∀ x ∈ U, a o x ∈ U)
    (ne : ¬ U ≤ LinearMap.ker f) : U.map f = ⊤ := by
  refine (s.2 (U.map f) ?_).resolve_left fun e => ne (LinearMap.le_ker_iff_map.2 e)
  rintro o _ ⟨x, hx, rfl⟩
  exact ⟨_, st o x hx, h o x⟩

theorem ker_stable {f : X →ₗ[ℂ] Y} (h : IsEquivariant₂ a b f) : ∀ o, ∀ x ∈ LinearMap.ker f, a o x ∈ LinearMap.ker f := fun o x hx => by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [h, hx, map_zero]

theorem factor (s : Simple c) {f : X →ₗ[ℂ] Y} {g : X →ₗ[ℂ] Z} (hf : IsEquivariant₂ a b f) (hg : IsEquivariant₂ a c g) (f0 : f ≠ 0) (g0 : g ≠ 0)
    (le : LinearMap.ker g ≤ LinearMap.ker f) : Occurs c b := by
  have on : LinearMap.range g = ⊤ := by
    rw [LinearMap.range_eq_map]
    exact map_top s hg ⊤ (fun _ _ _ => trivial) fun e => g0 (LinearMap.ker_eq_top.1 (top_le_iff.1 e))
  obtain ⟨r, hr⟩ := g.exists_rightInverse_of_surjective on
  have e : ∀ x, f (r (g x)) = f x := fun x => by
    have : r (g x) - x ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hr (g x)
    have := le this
    rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
  refine ⟨f ∘ₗ r, fun z => f0 (LinearMap.ext fun x => (e x).symm.trans (LinearMap.congr_fun z (g x))), fun o z => ?_⟩
  obtain ⟨x, rfl⟩ := LinearMap.range_eq_top.1 on z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hg, e, e, hf]

theorem symm (sa : Simple a) (sb : Simple b) (h : Occurs a b) : Occurs b a := by
  obtain ⟨g, g0, hg⟩ := h
  have := sa.1
  refine factor sb (f := LinearMap.id) (fun _ _ => rfl) hg (one_ne_zero (α := End ℂ X)) g0 ?_
  rw [(sa.2 _ (ker_stable hg)).resolve_right fun e => g0 (LinearMap.ker_eq_top.1 e)]
  exact bot_le

theorem same (sb : Simple b) (sc : Simple c) (one : ∀ U U' : Submodule ℂ X, (∀ o, ∀ x ∈ U, a o x ∈ U) → (∀ o, ∀ x ∈ U', a o x ∈ U') →
    U ≠ ⊤ → U' ≠ ⊤ → U ⊔ U' ≠ ⊤) (h : Occurs a b) (h' : Occurs a c) : Occurs c b := by
  obtain ⟨f, f0, hf⟩ := h
  obtain ⟨g, g0, hg⟩ := h'
  refine factor sc hf hg f0 g0 (by_contra fun ne => one _ _ (ker_stable hg) (ker_stable hf) (fun e => g0 (LinearMap.ker_eq_top.1 e))
    (fun e => f0 (LinearMap.ker_eq_top.1 e)) ?_)
  rw [← Submodule.comap_map_eq, map_top sb hf _ (ker_stable hg) ne, Submodule.comap_top]
end

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem stable_iff {N : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} : IsGKSubmodule N ↔ ∀ o, ∀ f ∈ N, act (.id _) o f ∈ N :=
  ⟨fun h o f hf => o.rec (fun k => (h f hf).1 k.1 k.2) fun X => (h f hf).2 X,
    fun h f hf => ⟨fun k hk => h (.inl ⟨k, hk⟩) f hf, fun X => h (.inr X) f hf⟩⟩

theorem stable_bot : IsGKSubmodule (⊥ : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) := by
  rintro f (rfl : f = 0)
  exact ⟨fun _ _ => rfl, fun X => funext fun g => by simp [lie]⟩

theorem isMod (c : IrreducibleGKModule 𝕜 n) : IsMod c.Q := ⟨c.irr.2.1, c.smooth⟩
end Factor
open Factor

theorem compose : Compose := by
  rintro 𝕜 _ n H _ j W V N M c hW ⟨S, ⟨f, hf, f0⟩, SN, hS⟩ ⟨T, ⟨g, hg, g0⟩, TN, hT⟩
  have ker : c.Q ⊓ W.comap T = c.N := by
    refine (c.irr.2.2.2 (c.Q ⊓ W.comap T) (stable_iff.2 fun o u hu => ⟨stable_iff.1 c.irr.2.1 o u hu.1, ?_⟩)
      (fun u hu => ⟨c.irr.2.2.1.le hu, TN u hu⟩) inf_le_left).resolve_right fun e => g0 (e.ge hg).2
    have := W.add_mem ((hT u hu.1).2 o) (hW o _ hu.2)
    rwa [sub_add_cancel] at this
  refine ⟨T ∘ₗ S, ⟨f, hf, fun h => f0 (ker.le ⟨(hS f hf).1, h⟩)⟩, fun u hu => TN _ (SN u hu),
    fun u hu => ⟨(hT _ (hS u hu).1).1, fun o => ?_⟩⟩
  have := W.add_mem (TN _ ((hS u hu).2 o)) ((hT _ (hS u hu).1).2 o)
  rwa [map_sub, sub_add_sub_cancel] at this

theorem asQuotient : AsQuotient := by
  intro hL hT
  refine ⟨compose, fun 𝕜 _ n c c' h => ?_, fun 𝕜 _ n c c' M P hP ⟨R, RP, _, hR⟩ ⟨A, AP, hA⟩ h h' => ?_⟩
  all_goals
    obtain ⟨b, hb⟩ := (hL 𝕜 n).1 _ _ (isMod c) c.irr.1 c.irr.2.2.1.le
    obtain ⟨b', hb'⟩ := (hL 𝕜 n).1 _ _ (isMod c') c'.irr.1 c'.irr.2.2.1.le
    have s := ((hL 𝕜 n).2 c b hb).1
    have s' := ((hL 𝕜 n).2 c' b' hb').1
    refine (hT 𝕜 n _ _ _ _ _ _ b b' c.irr.2.2.1.le c'.irr.2.2.1.le hb hb').2 ?_
  · exact Factor.symm s s' ((hT 𝕜 n _ _ _ _ _ _ b' b c'.irr.2.2.1.le c.irr.2.2.1.le hb' hb).1 h)
  obtain ⟨a, ha⟩ := (hL 𝕜 n).1 ⊥ P hP stable_bot bot_le
  have h₁ : HasNonzeroGKModuleMap (.id _) c.N c.Q ⊥ P := by
    obtain ⟨T, ⟨f, hf, f0⟩, -, hT⟩ := h
    subst AP
    obtain ⟨g, hg, rfl⟩ := hf
    refine ⟨T ∘ₗ A, ⟨g, hg, f0⟩, ?_, fun u hu => ⟨(hT _ ⟨u, hu, rfl⟩).1, fun o => ?_⟩⟩
    · rintro u (rfl : u = 0)
      rw [map_zero]
      exact zero_mem _
    · have e : A (act (.id _) o u) = act (.id _) o (A u) := o.rec (fun k => (hA u hu).1 k.1 k.2) fun X => (hA u hu).2 X
      rw [LinearMap.comp_apply, e]
      exact (hT _ ⟨u, hu, rfl⟩).2 o
  have up : ∀ U : Submodule ℂ (Subquotient₂ ⊥ P), (∀ o, ∀ x ∈ U, a o x ∈ U) → U ≠ ⊤ → ∀ f : P, Submodule.mkQ _ f ∈ U → f.1 ∈ R := by
    intro U st ne f hf
    refine hR ((U.comap (Submodule.mkQ _)).map P.subtype) ⟨?_, fun le => ne (top_le_iff.1 fun x _ => ?_)⟩ (stable_iff.2 ?_) ⟨f, hf, rfl⟩
    · rintro _ ⟨u, -, rfl⟩
      exact u.2
    · obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨u', hu', e⟩ := le u.2
      obtain rfl : u' = u := Subtype.ext e
      exact hu'
    · rintro o _ ⟨u, hu, rfl⟩
      obtain ⟨m, e⟩ := ha o u
      exact ⟨⟨_, m⟩, show Submodule.mkQ _ _ ∈ U from e ▸ st o _ hu, rfl⟩
  refine same s s' (fun U U' st st' ne ne' top => RP.2 fun f hf => ?_)
    ((hT 𝕜 n _ _ _ _ _ _ b a c.irr.2.2.1.le bot_le hb ha).1 h₁) ((hT 𝕜 n _ _ _ _ _ _ b' a c'.irr.2.2.1.le bot_le hb' ha).1 h')
  obtain ⟨x, hx, x', hx', e⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := Submodule.mkQ _ (⟨f, hf⟩ : P))))
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
  have e' : x' = Submodule.mkQ _ (⟨f, hf⟩ - u) := by rw [map_sub, ← e, add_sub_cancel_left]
  have := R.add_mem (up U st ne u hx) (up U' st' ne' _ (e' ▸ hx'))
  simpa using this

theorem asProject : AsProject := by
  intro hI hL hT hG F _ _ n π
  obtain ⟨a, ha, J⟩ := hG F n π
  have key : ∀ (p : Place F) (Y Z : Type) [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z] (b : Op n p → End ℂ Y)
      (d : Op n p → End ℂ Z), Simple b → Occurs b (a p) → Occurs d (a p) → Occurs d b := by
    rintro p Y Z _ _ _ _ b d s o ⟨f, f0, hf⟩
    obtain ⟨I, E, hE⟩ := hI _ _ _ _ a p b J s o
    by_contra no
    refine f0 (LinearMap.ext fun z => E.injective (Finsupp.ext fun i => ?_))
    have : Finsupp.lapply i ∘ₗ E.toLinearMap ∘ₗ f = 0 := by_contra fun ne => no ⟨_, ne, fun o z => by
      show E (f (d o z)) i = b o (E (f z) i)
      rw [hf, hE]⟩
    simpa using LinearMap.congr_fun this z
  have le := π.irr.2.2.1.le
  refine ⟨fun w c N Q hQ hN NQ h h' => ?_, fun w c N Q hQ hN NQ h h' => ?_⟩
  all_goals
    obtain ⟨b, hb⟩ := (hL _ n).1 _ _ (isMod c) c.irr.1 c.irr.2.2.1.le
    obtain ⟨d, hd⟩ := (hL _ n).1 _ _ hQ hN NQ
    refine (hT _ n _ _ _ _ _ _ b d c.irr.2.2.1.le NQ hb hd).2 ?_
  · exact key (.inr (.inl w)) _ _ b d ((hL _ n).2 c b hb).1 ((hT _ n _ _ _ _ _ _ _ b le c.irr.2.2.1.le (ha (.inr (.inl w))) hb).1 h)
      ((hT _ n _ _ _ _ _ _ _ d le NQ (ha (.inr (.inl w))) hd).1 h')
  · exact key (.inr (.inr w)) _ _ b d ((hL _ n).2 c b hb).1 ((hT _ n _ _ _ _ _ _ _ b le c.irr.2.2.1.le (ha (.inr (.inr w))) hb).1 h)
      ((hT _ n _ _ _ _ _ _ _ d le NQ (ha (.inr (.inr w))) hd).1 h')

end MainClauses.ArithmeticGeometry.FlathDecomposition
