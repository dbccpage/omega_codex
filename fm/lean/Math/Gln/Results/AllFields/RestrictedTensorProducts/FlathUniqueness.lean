import Gln.Results.AllFields.RestrictedTensorProducts.Steps

set_option autoImplicit false

open NumberField Filter Matrix PiTensorProduct Module
open scoped TensorProduct Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.FlathDecomposition
open RamanujanSelberg AutomorphicRepresentation
open LocalCorrespondence (lf)
open LanglandsQuotient (IsGKSubmodule)

namespace DeterminedAux
section
variable {O Z : Type} [AddCommGroup Z] [Module ℂ Z] {W V : Submodule ℂ Z}

theorem mk_eq (f g : V) : (W.submoduleOf V).mkQ f = (W.submoduleOf V).mkQ g ↔ f.1 - g.1 ∈ W :=
  Submodule.Quotient.eq (W.submoduleOf V)

theorem mk_zero (f : V) : (W.submoduleOf V).mkQ f = 0 ↔ f.1 ∈ W :=
  Submodule.Quotient.mk_eq_zero (W.submoduleOf V)

variable (W V) in
theorem exists_section : ∃ s : Subquotient₂ W V →ₗ[ℂ] V, ∀ x, (W.submoduleOf V).mkQ (s x) = x := by
  obtain ⟨s, hs⟩ := (W.submoduleOf V).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  exact ⟨s, fun x => LinearMap.congr_fun hs x⟩

theorem induces_sub {D : O → Z → Z} {A : O → End ℂ (Subquotient₂ W V)} (h : Induces W V D A) (o : O) (f g : V)
    (e : (W.submoduleOf V).mkQ g = A o ((W.submoduleOf V).mkQ f)) : g.1 - D o f.1 ∈ W := by
  obtain ⟨m, q⟩ := h o f
  exact (mk_eq g ⟨D o f.1, m⟩).1 (e.trans q)

theorem exists_linearMap_agree_mod {D : O → Z → Z} {A : O → End ℂ (Subquotient₂ W V)} (h : Induces W V D A) (hWV : W ≤ V) (o : O) :
    ∃ B : Z →ₗ[ℂ] Z, (∀ f ∈ V, B f - D o f ∈ W) ∧ ∀ f ∈ W, B f = 0 := by
  obtain ⟨s, hs⟩ := exists_section W V
  obtain ⟨q, hq⟩ := LinearMap.exists_extend (W.submoduleOf V).mkQ
  have hq' : ∀ f : V, q f.1 = (W.submoduleOf V).mkQ f := fun f => LinearMap.congr_fun hq f
  refine ⟨V.subtype ∘ₗ s ∘ₗ A o ∘ₗ q, fun f hf => ?_, fun f hf => ?_⟩
  · exact induces_sub h o ⟨f, hf⟩ (s (A o (q f))) ((hs _).trans (congrArg (A o) (hq' ⟨f, hf⟩)))
  · have : q f = 0 := (hq' ⟨f, hWV hf⟩).trans ((mk_zero ⟨f, hWV hf⟩).2 hf)
    simp only [LinearMap.comp_apply, this, map_zero]

variable {M : Type} [AddCommGroup M] [Module ℂ M] {W' V' : Submodule ℂ Z}

def Rel (R : Submodule ℂ M) (T T' : M →ₗ[ℂ] Z) (W W' : Submodule ℂ Z) (φ ψ : Z) : Prop := ∃ t ∈ R, φ - T t ∈ W ∧ ψ - T' t ∈ W'

theorem mem_of {R : Submodule ℂ M} {T : M →ₗ[ℂ] Z} (on : R.map T ⊔ W = V) {t : M} (ht : t ∈ R) {φ : Z} (h : φ - T t ∈ W) : φ ∈ V := by
  rw [← on]
  exact Submodule.mem_sup.2 ⟨T t, ⟨t, ht, rfl⟩, _, h, add_sub_cancel _ _⟩

theorem exists_of {R : Submodule ℂ M} {T : M →ₗ[ℂ] Z} (on : R.map T ⊔ W = V) {φ : Z} (h : φ ∈ V) : ∃ t ∈ R, φ - T t ∈ W := by
  rw [← on] at h
  obtain ⟨_, ⟨t, ht, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 h
  exact ⟨t, ht, by rwa [add_sub_cancel_left]⟩

theorem graph {R : Submodule ℂ M} {T T' : M →ₗ[ℂ] Z} (on : R.map T ⊔ W = V) (inj : ∀ t ∈ R, T t ∈ W → t = 0)
    (on' : R.map T' ⊔ W' = V') (inj' : ∀ t ∈ R, T' t ∈ W' → t = 0) : ∃ U : Z →ₗ[ℂ] Z, V.map U ⊔ W' = V' ∧
    (∀ f ∈ V, (U f ∈ W' ↔ f ∈ W) ∧ Rel R T T' W W' f (U f)) ∧ ∀ φ ψ, Rel R T T' W W' φ ψ → U φ - ψ ∈ W' := by
  have ker : LinearMap.ker (W.mkQ ∘ₗ T ∘ₗ R.subtype) = ⊥ := LinearMap.ker_eq_bot'.2 fun t z =>
    Subtype.ext (inj t.1 t.2 ((Submodule.Quotient.mk_eq_zero W).1 z))
  obtain ⟨σ, hσ⟩ := LinearMap.exists_leftInverse_of_injective _ ker
  obtain ⟨U, hU⟩ : ∃ U : Z →ₗ[ℂ] Z, ∀ t ∈ R, ∀ φ, φ - T t ∈ W → U φ = T' t := by
    refine ⟨T' ∘ₗ R.subtype ∘ₗ σ ∘ₗ W.mkQ, fun t ht φ h => ?_⟩
    have e1 : W.mkQ φ = W.mkQ (T t) := (Submodule.Quotient.eq W).2 h
    have e2 : σ (W.mkQ (T t)) = ⟨t, ht⟩ := LinearMap.congr_fun hσ ⟨t, ht⟩
    exact congrArg (fun u : R => T' u.1) ((congrArg σ e1).trans e2)
  have z : ∀ (N : Submodule ℂ Z) (u : Z), u - u ∈ N := fun N u => by rw [sub_self]; exact zero_mem _
  refine ⟨U, ?_, fun f hf => ?_, ?_⟩
  · rw [← on']
    congr 1
    refine le_antisymm ?_ ?_
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨t, ht, h⟩ := exists_of on hf
      exact ⟨t, ht, (hU t ht f h).symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨T t, mem_of on ht (z _ _), hU t ht _ (z _ _)⟩
  · obtain ⟨t, ht, h⟩ := exists_of on hf
    refine ⟨⟨fun q => ?_, fun q => ?_⟩, t, ht, h, by rw [hU t ht f h]; exact z _ _⟩
    · rw [hU t ht f h] at q
      rwa [inj' t ht q, map_zero, sub_zero] at h
    · rw [hU 0 (zero_mem _) f (by rwa [map_zero, sub_zero]), map_zero]
      exact zero_mem _
  · rintro φ ψ ⟨t, ht, h, h'⟩
    rw [hU t ht φ h, ← neg_sub]
    exact neg_mem h'

theorem step {B : Z →ₗ[ℂ] Z} {D : Z → Z} (h1 : ∀ f ∈ V, B f - D f ∈ W) (h2 : ∀ f ∈ W, B f = 0) {φ u u' : Z} (hφ : φ ∈ V)
    (h : φ - u ∈ W) (h' : u' - B u ∈ W) : D φ - u' ∈ W := by
  have e : B φ = B u := by rw [← sub_eq_zero, ← map_sub]; exact h2 _ h
  have := neg_mem (add_mem (h1 φ hφ) h')
  rw [e] at this
  convert this using 1
  abel

theorem closed {S : Set M} {T T' : M →ₗ[ℂ] Z} (on : (Submodule.span ℂ S).map T ⊔ W = V) (on' : (Submodule.span ℂ S).map T' ⊔ W' = V')
    {D : O → Z → Z} {A : O → End ℂ (Subquotient₂ W V)} {A' : O → End ℂ (Subquotient₂ W' V')} (h : Induces W V D A) (h' : Induces W' V' D A') (o : O)
    (gen : ∀ t ∈ S, ∃ t' ∈ S, T t' - D o (T t) ∈ W ∧ T' t' - D o (T' t) ∈ W') {φ ψ : Z}
    (r : Rel (Submodule.span ℂ S) T T' W W' φ ψ) : Rel (Submodule.span ℂ S) T T' W W' (D o φ) (D o ψ) := by
  obtain ⟨B, b1, b2⟩ := exists_linearMap_agree_mod h (le_sup_right.trans on.le) o
  obtain ⟨B', b1', b2'⟩ := exists_linearMap_agree_mod h' (le_sup_right.trans on'.le) o
  have z : ∀ (N : Submodule ℂ Z) (u : Z), u - u ∈ N := fun N u => by rw [sub_self]; exact zero_mem _
  have all : ∀ t ∈ Submodule.span ℂ S, ∃ t' ∈ Submodule.span ℂ S, T t' - B (T t) ∈ W ∧ T' t' - B' (T' t) ∈ W' := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨t', ht', p, p'⟩ := gen t ht
      refine ⟨t', Submodule.subset_span ht', ?_, ?_⟩
      · have := sub_mem p (b1 _ (mem_of on (Submodule.subset_span ht) (z _ _)))
        rwa [sub_sub_sub_cancel_right] at this
      · have := sub_mem p' (b1' _ (mem_of on' (Submodule.subset_span ht) (z _ _)))
        rwa [sub_sub_sub_cancel_right] at this
    | zero => exact ⟨0, zero_mem _, by simp, by simp⟩
    | add t u _ _ p q =>
      obtain ⟨t', ht', p, p'⟩ := p
      obtain ⟨u', hu', q, q'⟩ := q
      refine ⟨t' + u', add_mem ht' hu', ?_, ?_⟩
      · rw [map_add, map_add, map_add, add_sub_add_comm]; exact add_mem p q
      · rw [map_add, map_add, map_add, add_sub_add_comm]; exact add_mem p' q'
    | smul r t _ p =>
      obtain ⟨t', ht', p, p'⟩ := p
      refine ⟨r • t', Submodule.smul_mem _ r ht', ?_, ?_⟩
      · rw [map_smul, map_smul, map_smul, ← smul_sub]; exact Submodule.smul_mem _ r p
      · rw [map_smul, map_smul, map_smul, ← smul_sub]; exact Submodule.smul_mem _ r p'
  obtain ⟨t, ht, p, p'⟩ := r
  obtain ⟨t', ht', q, q'⟩ := all t ht
  exact ⟨t', ht', step b1 b2 (mem_of on ht p) p q, step b1' b2' (mem_of on' ht p') p' q'⟩
end

theorem act_mem {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {Q : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} (h : IsGKSubmodule Q) (o) (f : Q) :
    act (.id _) o f.1 ∈ Q := by
  rcases o with k | X
  · exact (h f.1 f.2).1 k.1 k.2
  · exact (h f.1 f.2).2 X

theorem pure (hR : Restrict) {F : Type} [Field F] [NumberField F] {n : ℕ} (c : Components F n) (e y : ∀ p, c.V p)
    (hy : ∀ᶠ p in cofinite, y p = e p) (p : Place F) (o : Op n p) : ∃ u : c.V p, ∀ (π : Rep F n) T, c.IsProduct π e T →
      T (tprod ℂ (Function.update y p u)) - globalOperatorAction p o (T (tprod ℂ y)) ∈ π.W := by
  rcases p with v | w | w
  · obtain ⟨h, e1, e2⟩ := (hR F n).1 v o
    refine ⟨(c.fin v).π o (y (.inl v)), fun π T H => ?_⟩
    have := H.finite h _ y (Function.update y (.inl v) ((c.fin v).π o (y (.inl v)))) hy e2 (fun v' => by
      by_cases q : v' = v
      · subst q
        exact (Function.update_self (β := fun p => c.V p) (.inl v') _ y).trans (congrArg (fun g => (c.fin v').π g (y (.inl v')))
          (Pi.mulSingle_eq_same (M := fun v : Pl F => GL (Fin n) (v.adicCompletion F)) v' o).symm)
      · refine (Function.update_of_ne (β := fun p => c.V p) (fun r => q (Sum.inl_injective r)) _ y).trans
          (Eq.trans ?_ (congrArg (fun g => (c.fin v').π g (y (.inl v')))
            (Pi.mulSingle_eq_of_ne (M := fun v : Pl F => GL (Fin n) (v.adicCompletion F)) q o).symm))
        exact (LinearMap.congr_fun (map_one (c.fin v').π) _).symm) fun w => Function.update_of_ne Sum.inr_ne_inl _ _
    rw [e1] at this
    exact this
  · obtain ⟨f, hf⟩ := ((c.re w).N.submoduleOf (c.re w).Q).mkQ_surjective (y (.inr (.inl w)))
    refine ⟨((c.re w).N.submoduleOf (c.re w).Q).mkQ ⟨_, act_mem (c.re w).irr.2.1 o f⟩, fun π T H => ?_⟩
    have := H.real w o f ⟨_, act_mem (c.re w).irr.2.1 o f⟩ y hy rfl
    rw [hf, Function.update_eq_self] at this
    exact this
  · obtain ⟨f, hf⟩ := ((c.co w).N.submoduleOf (c.co w).Q).mkQ_surjective (y (.inr (.inr w)))
    refine ⟨((c.co w).N.submoduleOf (c.co w).Q).mkQ ⟨_, act_mem (c.co w).irr.2.1 o f⟩, fun π T H => ?_⟩
    have := H.complex w o f ⟨_, act_mem (c.co w).irr.2.1 o f⟩ y hy rfl
    rw [hf, Function.update_eq_self] at this
    exact this

end DeterminedAux
open DeterminedAux

theorem asDetermined : AsDetermined := by
  intro _ hR hGen hG F _ _ n π π' c e T T' H H'
  obtain ⟨a, ha, -⟩ := hG F n π
  obtain ⟨a', ha', -⟩ := hG F n π'
  obtain ⟨U, u1, u2, u3⟩ := graph H.onto H.injective H'.onto H'.injective
  have key := hGen F n (DeterminedAux.Rel (restricted e) T T' π.W π'.W) fun φ ψ r => by
    refine ⟨?_, ?_, fun p o => closed H.onto H'.onto (ha p) (ha' p) o ?_ r⟩
    · obtain ⟨t, ht, q, -⟩ := r
      exact (π.aut _ (mem_of H.onto ht q)).toSmFin
    · obtain ⟨t, ht, -, q⟩ := r
      exact (π'.aut _ (mem_of H'.onto ht q)).toSmFin
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨u, hu⟩ := DeterminedAux.pure hR c e y hy p o
      refine ⟨_, ⟨Function.update y p u, ?_, rfl⟩, hu π T H, hu π' T' H'⟩
      exact (hy.and (eventually_cofinite_ne p)).mono fun i q => (Function.update_of_ne q.2 _ _).trans q.1
  refine ⟨U, u1, fun f hf => ?_⟩
  obtain ⟨k1, k2, k3⟩ := key f (U f) (u2 f hf).2
  exact ⟨(u2 f hf).1, fun w => ⟨fun i X => u3 _ _ ((k1 w).1 i X), fun i hi X => u3 _ _ ((k1 w).2 i hi X)⟩,
    fun k hk => u3 _ _ (k2 k hk), fun h => u3 _ _ (k3 h)⟩

end MainClauses.ArithmeticGeometry.FlathDecomposition
