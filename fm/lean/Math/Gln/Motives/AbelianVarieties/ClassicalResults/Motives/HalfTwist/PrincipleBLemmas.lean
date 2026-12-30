import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.HalfTwist₂.PrincipleBLemmas
open ShtukaTheory.Abelian Polynomial

variable {ι K K' : Type} [Field K] [Field K'] {P Q R : ι → K}

theorem symm (h : Same P Q) : Same Q P := by
  obtain ⟨h0, c, rfl⟩ := h
  have hc : c ≠ 0 := by rintro rfl; simp at h0
  exact ⟨by rintro rfl; simp at h0, c⁻¹, by rw [inv_smul_smul₀ hc]⟩

theorem trans (h : Same P Q) (h' : Same Q R) : Same P R := by
  obtain ⟨h0, c, rfl⟩ := h
  obtain ⟨-, c', rfl⟩ := h'
  exact ⟨h0, c * c', smul_smul _ _ _⟩

theorem map (f : K →+* K') (h : Same P Q) : Same (f ∘ P) (f ∘ Q) := by
  obtain ⟨h0, c, rfl⟩ := h
  refine ⟨fun e => h0 (funext fun i => f.injective ?_), f c, funext fun i => by simp⟩
  simpa using congrFun e i

theorem cross (h : Same P Q) (i j : ι) : P i * Q j = P j * Q i := by
  obtain ⟨-, c, rfl⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem of_cross (hP : P ≠ 0) (hQ : Q ≠ 0) (h : ∀ i j, P i * Q j = P j * Q i) : Same P Q := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hQ
  have hj : Q j ≠ 0 := hj
  refine ⟨hP, P j / Q j, funext fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hj, h]

theorem map_iff (f : K ≃+* K') : Same (f ∘ P) (f ∘ Q) ↔ Same P Q := by
  refine ⟨fun h => ?_, map f.toRingHom⟩
  have := map f.symm.toRingHom h
  simpa [Function.comp_def] using this

theorem smul_iff {k k' : K} (hk : k ≠ 0) (hk' : k' ≠ 0) : Same (k • P) (k' • Q) ↔ Same P Q := by
  have a {P : ι → K} {k : K} (hk : k ≠ 0) (h : P ≠ 0) : Same (k • P) P := ⟨smul_ne_zero hk h, k, rfl⟩
  constructor
  · intro h
    exact trans (symm (a hk (right_ne_zero_of_smul h.1))) (trans h (a hk' (right_ne_zero_of_smul (symm h).1)))
  · intro h
    exact trans (a hk h.1) (trans h (symm (a hk' (symm h).1)))

theorem finite_conj {C L : Type} [Field C] [Field L] [Algebra C L] (s : Set L) {x : L} (hx : IsAlgebraic (Algebra.adjoin C s) x) :
    {y | ∃ e : L →+* L, (∀ c, e (algebraMap C L c) = algebraMap C L c) ∧ (∀ a ∈ s, e a = a) ∧ e x = y}.Finite := by
  obtain ⟨p, hp, hx⟩ := hx
  refine (p.rootSet_finite L).subset ?_
  rintro _ ⟨e, h1, h2, rfl⟩
  have h3 (a : L) (ha : a ∈ Algebra.adjoin C s) : e a = a := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact h2 a ha
    | algebraMap c => exact h1 c
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | mul a b _ _ ha hb => rw [map_mul, ha, hb]
  let e' : L →ₐ[Algebra.adjoin C s] L := { e with commutes' := fun a => h3 a a.2 }
  refine mem_rootSet.2 ⟨hp, ?_⟩
  have := aeval_algHom_apply e' x p
  rw [hx, map_zero] at this
  exact this

theorem fld_algebraic {g : ℕ} {D : Datum g} (F : Fld D) (x : F.L) : IsAlgebraic (Algebra.adjoin ℂ (F.s : Set F.L)) x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := F.frac x
  rw [div_eq_mul_inv]
  exact (F.integral a ha).isAlgebraic.mul (IsAlgebraic.inv_iff.2 (F.integral b hb).isAlgebraic)

theorem up_one {g : ℕ} : up (1 : GL (HomologyBasisIndex g) ℤ_[2]) = 1 := Matrix.map_one _ rfl rfl

theorem up_mul {g : ℕ} (u v : GL (HomologyBasisIndex g) ℤ_[2]) : up (u * v) = up u * up v := Matrix.map_mul (f := PadicInt.Coe.ringHom)

end AbelianMotives.ClassicalResults₂.HalfTwist₂.PrincipleBLemmas
