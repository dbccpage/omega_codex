import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.TwistDefs

noncomputable section

open TensorProduct

universe u v

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Torus

theorem exists_tensor {Z A O R : Type} [CommRing Z] [CommRing A] [CommRing O] [CommRing R] [Algebra Z A] [Algebra Z O] [Algebra Z R]
    (f : A →ₐ[Z] O) (hf : Function.Surjective f) (I : Ideal A) (hI : I = RingHom.ker f) (m n : ℕ) (ι : Type) [Fintype ι] :
    ∃ e : (A ⧸ I) ⊗[Z] (ι → R ⧸ Ideal.span {(m : R) ^ n}) ≃+ (ι → (O ⊗[Z] R) ⧸ Ideal.span {(m : O ⊗[Z] R) ^ n}),
      (∀ (a : A) x, e (a • x) = (f a ⊗ₜ[Z] (1 : R)) • e x) ∧
        ∀ (r : ι → R) J, e (1 ⊗ₜ fun J => Ideal.Quotient.mk _ (r J)) J = Ideal.Quotient.mk _ ((1 : O) ⊗ₜ[Z] r J) := by
  classical
  subst hI
  have hJ : (Ideal.span {(m : R) ^ n}).map (Algebra.TensorProduct.includeRight (A := O) (R := Z)) =
      Ideal.span {(m : O ⊗[Z] R) ^ n} := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  let e₁ := TensorProduct.congr (Ideal.quotientKerAlgEquivOfSurjective hf).toLinearEquiv
    (LinearEquiv.refl Z (ι → R ⧸ Ideal.span {(m : R) ^ n}))
  let e₂ := TensorProduct.piRight Z Z O fun _ : ι => R ⧸ Ideal.span {(m : R) ^ n}
  let e₃ := (Algebra.TensorProduct.tensorQuotientEquiv (R := Z) Z R O (Ideal.span {(m : R) ^ n})).trans
    (Ideal.quotientEquivAlgOfEq Z hJ)
  let e := (e₁.trans e₂).trans (LinearEquiv.piCongrRight fun _ : ι => e₃.toLinearEquiv)
  have key : ∀ (a : A) (r : ι → R) J, e (Ideal.Quotient.mk _ a ⊗ₜ fun J => Ideal.Quotient.mk _ (r J)) J =
      Ideal.Quotient.mk _ (f a ⊗ₜ[Z] r J) := fun _ _ _ => rfl
  refine ⟨e.toAddEquiv, fun a x => ?_, fun r J => (key 1 r J).trans (by rw [map_one])⟩
  change e (a • x) = _ • e x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | tmul b v =>
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    choose r hr using fun J => Ideal.Quotient.mk_surjective (v J)
    obtain rfl : (fun J => Ideal.Quotient.mk _ (r J)) = v := funext hr
    funext J
    refine (key (a * b) r J).trans ?_
    rw [Pi.smul_apply, key]
    change _ = Ideal.Quotient.mk _ ((f a ⊗ₜ[Z] (1 : R)) * (f b ⊗ₜ[Z] r J))
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul]

theorem exists_tensor' {Z A O R : Type} [CommRing Z] [CommRing A] [CommRing O] [CommRing R] [Algebra Z A] [Algebra Z O] [Algebra Z R]
    (f : A →+* O) (hz : ∀ z, algebraMap Z O z = f (algebraMap Z A z)) (hf : Function.Surjective f) (I : Ideal A)
    (hI : I = RingHom.ker f) (φ : A →+* O ⊗[Z] R) (hφ : ∀ a, φ a = Algebra.TensorProduct.includeLeftRingHom (f a)) (m n : ℕ)
    (ι : Type) [Fintype ι] :
    ∃ e : (A ⧸ I) ⊗[Z] (ι → R ⧸ Ideal.span {(m : R) ^ n}) ≃+ (ι → (O ⊗[Z] R) ⧸ Ideal.span {(m : O ⊗[Z] R) ^ n}),
      (∀ (a : A) x, e (a • x) = φ a • e x) ∧ ∀ (r : ι → R) J, e (1 ⊗ₜ fun J => Ideal.Quotient.mk _ (r J)) J =
        Ideal.Quotient.mk _ ((Algebra.TensorProduct.includeRight : R →ₐ[Z] O ⊗[Z] R).toRingHom (r J)) := by
  obtain ⟨e, h₁, h₂⟩ := exists_tensor (R := R) (⟨f, fun z => (hz z).symm⟩ : A →ₐ[Z] O) hf I hI m n ι
  exact ⟨e, fun a x => by rw [hφ]; exact h₁ a x, h₂⟩

variable {p : ℕ} [Fact p.Prime] {Γ A : Type} [CommRing A] [Algebra ℤ_[p] A] {S : Setting p Γ A}

theorem tw_of (N : SemilinearOperatorModule.{u} S) (j : ℤ) (k : ℕ) {B : Type} [CommRing B] (φ : A →+* B) (E : Type) [AddCommGroup E] [Module ℤ_[p] E]
    {m : ℕ} (kill : ∀ x : E, (p : ℤ_[p]) ^ m • x = 0) {M : Type} [AddCommGroup M] [Module B M] {H : Type v} [AddCommGroup H]
    [Module B H] (e : (A ⧸ S.I) ⊗[ℤ_[p]] E ≃+ M) (he : ∀ (a : A) x, e (a • x) = φ a • e x) (Ψ : M →ₗ[B] H)
    (inj : ∀ y, Ψ y = 0 → (p : B) ^ k • y = 0) (surj : ∀ z, ∃ y, Ψ y = (p : B) ^ k • z) (b : H ≃+ N.X)
    (hb : ∀ (a : A) x, b (φ a • x) = a • b x) (t : Γ → H → H) (ht : ∀ g x, b (t g x) = N.act g (b x))
    (eig : ∀ g x, ∃ y, Ψ (e (1 ⊗ₜ x)) = y ∧ t g y = φ (S.c g j) • y) : N.IsHodgeTateTwistUpTo j k := by
  have hp : φ ((p : A) ^ k) = (p : B) ^ k := by rw [map_pow, map_natCast]
  refine ⟨ModuleCat.of _ E,
    { toFun x := b (Ψ (e x))
      map_add' x y := by simp only [map_add]
      map_smul' a x := by rw [he, map_smul, hb]; rfl }, ⟨m, kill⟩, ⟨fun x hx => ?_, fun y => ?_⟩, fun g x => ?_⟩
  · refine e.injective ?_
    rw [he, hp, map_zero]
    exact inj _ (b.map_eq_zero_iff.1 hx)
  · obtain ⟨z, hz⟩ := surj (b.symm y)
    refine ⟨e.symm z, ?_⟩
    change b (Ψ (e (e.symm z))) = _
    rw [e.apply_symm_apply, hz, ← hp, hb, b.apply_symm_apply]
  · change N.act g (b (Ψ (e (1 ⊗ₜ x)))) = S.c g j • b (Ψ (e (1 ⊗ₜ x)))
    obtain ⟨y, h₁, h₂⟩ := eig g x
    rw [h₁, ← ht, h₂, hb]

theorem kill_pi {R : Type} [CommRing R] [Algebra ℤ_[p] R] (ι : Type) (n : ℕ) (x : ι → R ⧸ Ideal.span {(p : R) ^ n}) :
    (p : ℤ_[p]) ^ n • x = 0 := by
  funext J
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x J)
  rw [Pi.smul_apply, ← hr]
  change Ideal.Quotient.mk _ ((p : ℤ_[p]) ^ n • r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Algebra.smul_def, map_pow, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Torus
