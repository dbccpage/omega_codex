import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.Defs

noncomputable section

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {A : Type} [CommRing A]

namespace HullSplit

theorem mk_eq_zero {B : Type} [CommRing B] {f : B} (hf : IsIdempotentElem f) (x : B) :
    Ideal.Quotient.mk (Ideal.span {1 - f}) x = 0 ↔ f * x = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    linear_combination (-c) * hf.eq
  · intro h
    exact ⟨x, by linear_combination h⟩

theorem injective_away {C : Type} [CommRing C] (D : Type) [CommRing D] [Algebra C D] {q : C} [IsLocalization.Away q D]
    (tf : ∀ x : C, q * x = 0 → x = 0) : Function.Injective (algebraMap C D) :=
  IsLocalization.injective D (M := Submonoid.powers q) <| Submonoid.powers_le.2 <|
    mem_nonZeroDivisors_iff.2 ⟨tf, fun x hx => tf x (by rw [mul_comm, hx])⟩

theorem eq_zero_of_pow_mul_eq_zero_of_regular₂ {C : Type} [CommRing C] {q : C} (tf : ∀ x : C, q * x = 0 → x = 0) (m : ℕ) (x : C) (h : q ^ m * x = 0) : x = 0 := by
  induction m with
  | zero => simpa using h
  | succ m ih => exact ih (tf _ (by linear_combination h))

def piece (B : Type) [CommRing B] [Algebra A B] (e : A) :
    (A ⧸ Ideal.span {1 - e}) →ₐ[A] B ⧸ Ideal.span {1 - algebraMap A B e} :=
  Ideal.quotientMapₐ _ (Algebra.ofId A B) <| by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_comap.2 (Ideal.subset_span (by simp))

theorem piece_mk (B : Type) [CommRing B] [Algebra A B] (e a : A) :
    piece B e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a) := rfl

theorem piece_injective {B : Type} [CommRing B] [Algebra A B] (inj : Function.Injective (algebraMap A B)) {e : A}
    (he : IsIdempotentElem e) : Function.Injective (piece B e) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [piece_mk, mk_eq_zero (he.map _), ← map_mul, map_eq_zero_iff _ inj] at hx
  exact (mk_eq_zero he a).2 hx

theorem piece_range {B : Type} [CommRing B] [Algebra A B] (ic : ∀ b : B, IsIntegral A b → ∃ a, algebraMap A B a = b) {e : A}
    (he : IsIdempotentElem e) (x : B ⧸ Ideal.span {1 - algebraMap A B e}) (hx : IsIntegral A x) : ∃ a, piece B e a = x := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hf : IsIdempotentElem (algebraMap A B e) := he.map _
  have hb : Ideal.Quotient.mk (Ideal.span {1 - algebraMap A B e}) (algebraMap A B e * b) = Ideal.Quotient.mk _ b := by
    rw [← sub_eq_zero, ← map_sub, mk_eq_zero hf]
    linear_combination b * hf.eq
  obtain ⟨q, hq, h0⟩ := hx
  have h1 : algebraMap A B e * Polynomial.aeval (algebraMap A B e * b) q = 0 := by
    rw [← mk_eq_zero hf]
    have := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ A (Ideal.span {1 - algebraMap A B e})) (algebraMap A B e * b) q
    simp only [Ideal.Quotient.mkₐ_eq_mk] at this
    rw [← this, hb, Polynomial.aeval_def]
    exact h0
  obtain ⟨a, ha⟩ := ic (algebraMap A B e * b) ⟨Polynomial.X * q, Polynomial.monic_X.mul hq, by
    rw [← Polynomial.aeval_def, map_mul, Polynomial.aeval_X]
    linear_combination b * h1⟩
  exact ⟨Ideal.Quotient.mk _ a, by rw [piece_mk, ha, hb]⟩

theorem closure_pieces {B G : Type} [CommRing B] [CommRing G] [Algebra A B] [Algebra B G] [Algebra A G] [IsScalarTower A B G]
    (inj : Function.Injective (algebraMap A B)) (ic : ∀ b : B, IsIntegral A b → ∃ a, algebraMap A B a = b)
    {n : ℕ} (f : Fin n → B) (hf : ∀ i, IsIdempotentElem (f i)) (Φ : G ≃ₐ[B] ∀ i, B ⧸ Ideal.span {1 - f i}) :
    ∃ e : Fin n → A, (∀ i, IsIdempotentElem (e i)) ∧ Nonempty (integralClosure A G ≃ₐ[A] ∀ i, A ⧸ Ideal.span {1 - e i}) := by
  have hi : ∀ i, IsIntegral A (f i) := fun i =>
    ⟨Polynomial.X * (Polynomial.X - Polynomial.C 1), Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1), by
      simp [mul_sub, (hf i).eq]⟩
  choose e he using fun i => ic _ (hi i)
  obtain rfl : f = fun i => algebraMap A B (e i) := funext fun i => (he i).symm
  have hE : ∀ i, IsIdempotentElem (e i) := fun i => inj (by rw [map_mul]; exact (hf i).eq)
  let φ : (∀ i, A ⧸ Ideal.span {1 - e i}) →ₐ[A] ∀ i, B ⧸ Ideal.span {1 - algebraMap A B (e i)} :=
    Pi.algHom _ _ fun i => (piece B (e i)).comp (Pi.evalAlgHom A _ i)
  have hφ : ∀ x i, φ x i = piece B (e i) (x i) := fun _ _ => rfl
  let Ψ := Φ.restrictScalars A
  let ψ : (∀ i, A ⧸ Ideal.span {1 - e i}) →ₐ[A] integralClosure A G :=
    (Ψ.symm.toAlgHom.comp φ).codRestrict _ fun x => (Algebra.IsIntegral.isIntegral (R := A) x).map _
  have hψ : ∀ x, (ψ x : G) = Ψ.symm (φ x) := fun _ => rfl
  refine ⟨e, hE, ⟨(AlgEquiv.ofBijective ψ ⟨fun x x' h => ?_, fun g => ?_⟩).symm⟩⟩
  · have h1 : φ x = φ x' := Ψ.symm.injective (by rw [← hψ, ← hψ, h])
    exact funext fun i => piece_injective inj (hE i) (by rw [← hφ, ← hφ, h1])
  · have hg : IsIntegral A (g : G) := g.2
    choose x hx using fun i => piece_range ic (hE i) (Ψ g i) ((hg.map Ψ.toAlgHom).map (Pi.evalAlgHom A _ i))
    refine ⟨x, Subtype.ext ?_⟩
    rw [hψ, AlgEquiv.symm_apply_eq]
    exact funext fun i => by rw [hφ, hx]

end HullSplit

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
