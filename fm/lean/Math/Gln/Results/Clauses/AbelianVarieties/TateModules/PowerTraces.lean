import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms.VTraces
open NumberField Matrix Polynomial
open scoped Classical

theorem charpoly_dvd {k : Type} [Field k] {n N : ℕ} (t : Matrix (Fin n) (Fin n) k) (F : Matrix (Fin N) (Fin N) k)
    (j : (Fin n → k) →ₗ[k] (Fin N → k)) (hj : Function.Injective j) (h : ∀ x, j (t *ᵥ x) = F *ᵥ j x) : t.charpoly ∣ F.charpoly := by
  obtain ⟨Q, hQ⟩ := (LinearMap.range j).exists_isCompl
  let e : ((Fin n → k) × Q) ≃ₗ[k] (Fin N → k) :=
    ((LinearEquiv.ofInjective j hj).prodCongr (LinearEquiv.refl k Q)).trans (Submodule.prodEquivOfIsCompl _ _ hQ)
  have he : ∀ x, e (x, 0) = j x := fun x => by simp [e]
  let b := ((Pi.basisFun k (Fin n)).prod (Module.finBasis k Q)).map e
  have hb : ∀ a i, LinearMap.toMatrix b b (Matrix.toLin' F) i (Sum.inl a) =
      ((Pi.basisFun k (Fin n)).prod (Module.finBasis k Q)).repr (t *ᵥ Pi.single a 1, 0) i := by
    intro a i
    have h1 : b (Sum.inl a) = j (Pi.single a 1) := by
      rw [← he]
      simp only [b, Module.Basis.map_apply]
      congr 1
      ext <;> simp
    rw [LinearMap.toMatrix_apply, h1, Matrix.toLin'_apply, ← h, ← he]
    simp only [b, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [← Matrix.charpoly_toLin' F, ← LinearMap.charpoly_toMatrix _ b, ← Matrix.fromBlocks_toBlocks (LinearMap.toMatrix b b (Matrix.toLin' F))]
  have h21 : (LinearMap.toMatrix b b (Matrix.toLin' F)).toBlocks₂₁ = 0 := by
    ext i a
    simp [Matrix.toBlocks₂₁, hb]
  have h11 : (LinearMap.toMatrix b b (Matrix.toLin' F)).toBlocks₁₁ = t := by
    ext i a
    simp [Matrix.toBlocks₁₁, hb]
  rw [h21, h11, Matrix.charpoly_fromBlocks_zero₂₁]
  exact dvd_mul_right _ _

theorem trace_proj {k : Type} [Field k] {n d N : ℕ} (t : Matrix (Fin n) (Fin n) k) (F π : Matrix (Fin N) (Fin N) k)
    (j : (Fin d → Fin n → k) →ₗ[k] (Fin N → k)) (hj : Function.Injective j) (h : ∀ x, j (fun a => t *ᵥ x a) = F *ᵥ j x)
    (hπ : π * π = π) (hr : ∀ y, y ∈ Set.range j ↔ π *ᵥ y = y) : (π * F).trace = d * t.trace := by
  obtain ⟨s, hs⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hj)
  have hs' : ∀ x, s (j x) = x := fun x => LinearMap.congr_fun hs x
  let t' : (Fin d → Fin n → k) →ₗ[k] (Fin d → Fin n → k) :=
    ∑ a, (LinearMap.single k (fun _ : Fin d => Fin n → k) a) ∘ₗ (Matrix.toLin' t ∘ₗ LinearMap.proj a)
  have ht' : ∀ x, t' x = fun a => t *ᵥ x a := by
    intro x
    funext c
    simp [t', Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]
  have htr : LinearMap.trace k _ t' = d * t.trace := by
    simp only [t', map_sum]
    rw [Finset.sum_congr rfl (g := fun _ => t.trace)]
    · simp
    · intro a _
      rw [LinearMap.trace_comp_comm', ← Matrix.trace_toLin'_eq]
      congr 1
      refine LinearMap.ext fun x => ?_
      simp
  have h1 : Matrix.toLin' (F * π) = j ∘ₗ (t' ∘ₗ s ∘ₗ Matrix.toLin' π) := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, hx⟩ := (hr (π *ᵥ y)).2 (by rw [Matrix.mulVec_mulVec, hπ])
    simp only [Matrix.toLin'_apply, LinearMap.comp_apply, ← Matrix.mulVec_mulVec, ← hx, hs', ht', h]
  have h2 : (t' ∘ₗ s ∘ₗ Matrix.toLin' π) ∘ₗ j = t' := by
    refine LinearMap.ext fun x => ?_
    simp only [Matrix.toLin'_apply, LinearMap.comp_apply, (hr (j x)).1 ⟨x, rfl⟩, hs']
  rw [Matrix.trace_mul_comm, ← Matrix.trace_toLin'_eq, h1, LinearMap.trace_comp_comm', h2, htr]

theorem trace_cast {E k : Type} [Field E] [NumberField E] [Field k] [CharZero k] [IsAlgClosed k] (a : E) :
    ((Algebra.trace ℚ E a : ℚ) : k) = ∑ ψ : E →+* k, ψ a := by
  have := trace_eq_sum_embeddings k (K := ℚ) (L := E) (x := a)
  rw [eq_ratCast] at this
  rw [this]
  exact Fintype.sum_equiv (RingHom.equivRatAlgHom E k).symm _ _ fun _ => rfl

theorem dedekind {E k I : Type} [Field E] [NumberField E] [Field k] [CharZero k] [IsAlgClosed k] (u : I → E)
    (hu : ∀ a, ∃ (m : ℕ) (e : I), 0 < m ∧ m • a = u e) (τ : I → ℤ) (x : (E →+* k) → k) (hx : ∀ e, ∑ ψ : E →+* k, ψ (u e) * x ψ = τ e) :
    (∃ c, ∀ e, Algebra.trace ℚ E (u e * c) = τ e) ∧ ∀ c, (∀ e, Algebra.trace ℚ E (u e * c) = τ e) → ∀ ψ, x ψ = ψ c := by
  constructor
  · obtain ⟨s, hs⟩ := (Algebra.linearMap ℚ k).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (algebraMap ℚ k).injective)
    let g : E →ₗ[ℚ] k := ∑ ψ : E →+* k, x ψ • ψ.toRatAlgHom.toLinearMap
    refine ⟨((Algebra.traceForm ℚ E).toDual (traceForm_nondegenerate ℚ E)).symm (s ∘ₗ g), fun e => ?_⟩
    rw [mul_comm, ← Algebra.traceForm_apply, LinearMap.BilinForm.apply_toDual_symm_apply]
    have h1 : g (u e) = Algebra.linearMap ℚ k (τ e) := by
      simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Algebra.linearMap_apply, eq_ratCast, Rat.cast_intCast, ← hx]
      exact Finset.sum_congr rfl fun ψ _ => mul_comm _ _
    rw [LinearMap.comp_apply, h1]
    exact LinearMap.congr_fun hs _
  · intro c hc ψ
    have li : LinearIndependent k (fun f : E →+* k => (f : E → k)) :=
      (linearIndependent_monoidHom E k).comp (fun f : E →+* k => f.toMonoidHom)
        fun _ _ e => RingHom.ext (DFunLike.congr_fun e :)
    refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 li (fun f => x f - f c) ?_ ψ)
    funext a
    obtain ⟨m, e, hm, he⟩ := hu a
    have h1 := hx e
    have h2 : ∑ f : E →+* k, f (u e * c) = τ e := by rw [← trace_cast, hc, Rat.cast_intCast]
    have hm' : (m : k) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    apply mul_left_cancel₀ hm'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.mul_sum]
    rw [← sub_self (τ e : k)]
    nth_rewrite 1 [← h1]
    rw [← h2, ← Finset.sum_sub_distrib, ← he]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [nsmul_eq_mul, map_mul, map_natCast]
    ring

theorem part_trace (hE : St_eigenspaces) {E k I : Type} [Field E] [NumberField E] [Field k] [CharZero k] [IsAlgClosed k] {M N n d : ℕ}
    (z : E →ₐ[ℚ] Matrix (Fin M) (Fin M) ℚ) (u : I → E) (hu : ∀ a, ∃ (m : ℕ) (e : I), 0 < m ∧ m • a = u e)
    (C : Matrix (Fin N) (Fin M) k) (C' : Matrix (Fin M) (Fin N) k) (hC : C * C' = 1) (hC' : C' * C = 1)
    (F : Matrix (Fin N) (Fin N) k) (τ : I → ℤ) (hτ : ∀ e, (C * (z (u e)).map (Rat.castHom k) * C' * F).trace = τ e)
    (ψ : E →+* k) (t : Matrix (Fin n) (Fin n) k) (j : (Fin d → Fin n → k) →ₗ[k] (Fin N → k)) (hj : Function.Injective j)
    (h : ∀ x, j (fun a => t *ᵥ x a) = F *ᵥ j x)
    (hr : ∀ y, y ∈ Set.range j ↔ ∀ e, (C * (z (u e)).map (Rat.castHom k) * C') *ᵥ y = ψ (u e) • y) :
    (∃ c, ∀ e, Algebra.trace ℚ E (u e * c) = τ e) ∧ ∀ c, (∀ e, Algebra.trace ℚ E (u e * c) = τ e) → d * t.trace = ψ c := by
  obtain ⟨-, π, -, hmul, hz, hπ⟩ := hE E k M z
  obtain ⟨h1, h2⟩ := dedekind u hu τ (fun φ : E →+* k => (C * π φ * C' * F).trace) fun e => by
    rw [← hτ, hz]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  refine ⟨h1, fun c hc => ?_⟩
  rw [← h2 c hc ψ]
  have inj : ∀ y y' : Fin M → k, C *ᵥ y = C *ᵥ y' ↔ y = y' := fun y y' =>
    ⟨fun hy => by simpa [Matrix.mulVec_mulVec, hC'] using congrArg (C' *ᵥ ·) hy, fun hy => by rw [hy]⟩
  refine (trace_proj t F _ j hj h ?_ fun y => ?_).symm
  · calc C * π ψ * C' * (C * π ψ * C') = C * (π ψ * (C' * C) * π ψ) * C' := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hC', Matrix.mul_one, hmul, ite_eq_left rfl]
  · obtain ⟨w, rfl⟩ : ∃ w, y = C *ᵥ w := ⟨C' *ᵥ y, by rw [Matrix.mulVec_mulVec, hC, Matrix.one_mulVec]⟩
    have key : ∀ X : Matrix (Fin M) (Fin M) k, (C * X * C') *ᵥ (C *ᵥ w) = C *ᵥ (X *ᵥ w) := fun X => by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hC', Matrix.mul_one]
    rw [hr, key, inj, ← (hπ ψ).2]
    simp only [key, ← Matrix.mulVec_smul, inj, part, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    refine ⟨fun H a => ?_, fun H e => H _⟩
    obtain ⟨m, e, hm, he⟩ := hu a
    have hm' : (m : k) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have H' := H e
    have hzm : (z (m • a)).map (Rat.castHom k) = (m : k) • (z a).map (Rat.castHom k) := by
      rw [map_nsmul]
      ext
      simp only [Matrix.map_apply, Matrix.smul_apply]
      simp
    rw [← he, hzm, map_nsmul, Matrix.smul_mulVec, nsmul_eq_mul, mul_smul] at H'
    exact smul_right_injective _ hm' H'

end MainClauses.AbelianCuspForms.VTraces
