import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Defs

noncomputable section
namespace ShtukaTheory.Abelian.Reference.Approx.Tangent
open MvPolynomial Module TensorProduct

section Domain
variable {A M : Type} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]

theorem finrank_fibre (K : Type) [Field K] [Algebra A K] [Module.Finite A M] [Projective A M] :
    finrank K (K ⊗[A] M) = finrank A M := by
  have := rankAtStalk_baseChange (R := A) (M := M) (⊥ : PrimeSpectrum K)
  rw [rankAtStalk_eq_finrank_of_free, rankAtStalk_eq] at this
  exact this.trans (Ideal.finrank_fiber_eq_finrank _)

variable [Algebra ℚ A] [Module ℚ M] (D : Derivation ℚ A M)

omit [IsDomain A] in
theorem aeval_mem {σ : Type} {N : Submodule A M} {x : σ → A} (h : ∀ i, D (x i) ∈ N) (f : MvPolynomial σ ℚ) : D (aeval x f) ∈ N := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g a b => simpa using add_mem a b
  | mul_X f i a => simpa using add_mem (N.smul_mem _ (h i)) (N.smul_mem _ a)

theorem mem_torsion {P : Polynomial A} {a : A} (ne : P ≠ 0) (c : ∀ n, D (P.coeff n) = 0) (root : P.eval a = 0) :
    D a ∈ Submodule.torsion A M := by
  have : CharZero A := algebraRat.charZero A
  induction n : P.natDegree using Nat.strong_induction_on generalizing P with | _ _ ih =>
  by_cases z : P.derivative.eval a = 0
  · have pos := (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root ne root)).ne'
    exact ih _ (n ▸ Polynomial.natDegree_derivative_lt pos) (fun e => pos (Polynomial.derivative_eq_zero.1 e))
      (fun n => by simp [Polynomial.coeff_derivative, c]) z rfl
  · refine ⟨⟨_, mem_nonZeroDivisors_of_ne_zero z⟩, Eq.trans ?_ ((congrArg D root).trans D.map_zero)⟩
    rw [Submonoid.mk_smul, Polynomial.derivative_eval, Polynomial.eval_eq_sum]
    simp [Polynomial.sum_def, Finset.sum_smul, c, mul_smul, Nat.cast_smul_eq_nsmul]

theorem finrank_kaehler_le {m e : ℕ} {I} {h : Fin e → MvPolynomial (Fin m) ℚ} (H : Integral I h) [Algebra.FiniteType ℚ A]
    {x : Fin m → A} (hx : IsCommonZero I x) (s : Function.Surjective (aeval (R := ℚ) x)) : finrank A Ω[A⁄ℚ] ≤ e := by
  let d := KaehlerDifferential.D ℚ A
  let N := Submodule.span A (Set.range fun j => d (through h 0 x (.inl j)))
  let D := N.mkQ.compDer d
  have t (k) : D (x k) ∈ Submodule.torsion A _ := by
    obtain ⟨P, monic, root⟩ := H k
    refine mem_torsion D (monic.map _).ne_zero (fun n => ?_) ((Polynomial.eval_map ..).trans (root A (through h 0 x) x ⟨hx, rfl⟩))
    rw [Polynomial.coeff_map]
    refine (Submodule.Quotient.mk_eq_zero N).2 (aeval_mem d ?_ _)
    rintro (j | j)
    exacts [Submodule.subset_span ⟨j, rfl⟩, by simp [through]]
  have top : ⊤ ≤ (Submodule.torsion A _).comap N.mkQ := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le, Set.range_subset_iff, s.forall]
    exact aeval_mem D t
  have : finrank A (Ω[A⁄ℚ] ⧸ N) = 0 := finrank_eq_zero_iff_isTorsion.2 (by rintro ⟨w⟩; exact top (x := w) trivial)
  rw [← N.finrank_quotient_add_finrank, this, zero_add]
  exact (finrank_range_le_card _).trans_eq (Fintype.card_fin e)

theorem finrank_le_kaehler {m : ℕ} {K : Type} [Field K] [Algebra ℚ K] [Algebra.Smooth ℚ A] (φ : A →ₐ[ℚ] K) (y : Fin m → A)
    (T : Submodule K (Fin m → K))
    (H : ∀ ξ ∈ T, ∃ l : A →ₗ[ℚ] K, (∀ a b, l (a * b) = φ a * l b + φ b * l a) ∧ ∀ k, l (y k) = ξ k) :
    finrank K T ≤ finrank A Ω[A⁄ℚ] := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower ℚ A K := .of_algHom φ
  let Ψ : Dual K (K ⊗[A] Ω[A⁄ℚ]) →ₗ[K] Fin m → K := .pi fun k => Dual.eval _ _ (1 ⊗ₜ KaehlerDifferential.D ℚ A (y k))
  have le : T ≤ LinearMap.range Ψ := fun ξ t => by
    obtain ⟨l, mul, hl⟩ := H ξ t
    exact ⟨(Derivation.mk' l mul).liftKaehlerDifferential.liftBaseChange K, funext fun k => by simp [Ψ, hl]⟩
  refine (Submodule.finrank_mono le).trans (Ψ.finrank_range_le.trans ?_)
  rw [Subspace.dual_finrank_eq, finrank_fibre]

end Domain

theorem finrank_tangent_le {m e} {I} {h : Fin e → MvPolynomial (Fin m) ℚ} [Ideal.IsPrime I]
    [Algebra.Smooth ℚ (MvPolynomial (Fin m) ℚ ⧸ I)] (H : Integral I h) {K : Type} [Field K] [Algebra ℚ K] {x : Fin m → K}
    (hx : IsCommonZero I x) (T : Submodule K (Fin m → K)) (hT : ∀ ξ ∈ T, ∀ f ∈ I, ∑ k, aeval x (pderiv k f) * ξ k = 0) :
    finrank K T ≤ e := by
  let A := MvPolynomial (Fin m) ℚ ⧸ I
  let y (k) : A := Ideal.Quotient.mk I (X k)
  have hy : aeval y = Ideal.Quotient.mkₐ ℚ I := (aeval_unique (Ideal.Quotient.mkₐ ℚ I)).symm
  have := finrank_kaehler_le H (x := y) (fun f i => by rw [hy]; exact Ideal.Quotient.eq_zero_iff_mem.2 i)
    (by rw [hy]; exact Ideal.Quotient.mk_surjective)
  refine (finrank_le_kaehler (Ideal.Quotient.liftₐ I (aeval x) hx) y T fun ξ t => ?_).trans this
  obtain ⟨l, hl⟩ : ∃ l : MvPolynomial (Fin m) ℚ →ₗ[ℚ] K, ∀ f, l f = ∑ k, aeval x (pderiv k f) * ξ k :=
    ⟨∑ k, .mulRight ℚ (ξ k) ∘ₗ (aeval x).toLinearMap ∘ₗ (pderiv k).toLinearMap, by simp⟩
  refine ⟨(I.restrictScalars ℚ).liftQ l fun f i => (hl f).trans (hT ξ t f i), ?_,
    fun k => (hl (X k)).trans (by simp [Pi.single_apply, apply_ite (aeval x)])⟩
  rintro ⟨f⟩ ⟨g⟩
  change l (f * g) = aeval x f * l g + aeval x g * l f
  simp [hl, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

end ShtukaTheory.Abelian.Reference.Approx.Tangent
