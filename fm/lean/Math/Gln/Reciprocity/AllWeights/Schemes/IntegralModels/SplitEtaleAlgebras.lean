import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.Defs

noncomputable section

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

namespace Split

variable {A : Type} [CommRing A]

theorem etale_prod (B C : Type) [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] [Algebra.Etale A B] [Algebra.Etale A C] :
    Algebra.Etale A (B × C) := by
  let F : Fin 2 → CommAlgCat.{0} A := ![CommAlgCat.of A B, CommAlgCat.of A C]
  have : ∀ i, Algebra.Etale A (F i) := Fin.forall_fin_two.2 ⟨‹Algebra.Etale A B›, ‹Algebra.Etale A C›⟩
  have e : (∀ i, F i) ≃ₐ[A] F 0 × F 1 := AlgEquiv.ofRingEquiv (f := RingEquiv.piFinTwo fun i => F i) fun _ => rfl
  exact Algebra.Etale.of_equiv e

theorem etale_quot {e : A} (he : IsIdempotentElem e) : Algebra.Etale A (A ⧸ Ideal.span {1 - e}) :=
  have := IsLocalization.Away.quotient_of_isIdempotentElem he
  .of_isLocalizationAway e

theorem rank_quot_pos {e : A} (he : IsIdempotentElem e) (q : PrimeSpectrum A) (h : 1 - e ∈ q.asIdeal) :
    0 < Module.rankAtStalk (R := A) (A ⧸ Ideal.span {1 - e}) q := by
  have := etale_quot he
  rw [Module.rankAtStalk_pos_iff_mem_support, Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
  exact (Ideal.span_singleton_le_iff_mem _).2 h

def consEquiv {n : ℕ} (I : Fin (n + 1) → Ideal A) : (∀ i, A ⧸ I i) ≃ₐ[A] (A ⧸ I 0) × ∀ i : Fin n, A ⧸ I i.succ :=
  AlgEquiv.ofBijective ((Pi.evalAlgHom A _ 0).prod (Pi.algHom A _ fun i : Fin n => Pi.evalAlgHom A _ i.succ))
    (Fin.consEquiv fun i => A ⧸ I i).symm.bijective

variable {B : Type} [CommRing B] [Algebra A B] [Module.Finite A B] [Algebra.Etale A B]

theorem exists_section (h : HasSections A) : ∃ e : A, IsIdempotentElem e ∧
    (∀ q : PrimeSpectrum A, Module.rankAtStalk B q ≠ 0 → 1 - e ∈ q.asIdeal) ∧ Nonempty (B →ₐ[A] A ⧸ Ideal.span {1 - e}) := by
  have := Module.FinitePresentation.of_finite_of_finitePresentation A B
  obtain ⟨e, he, hz⟩ := PrimeSpectrum.isClopen_iff_zeroLocus.1
    ((Module.isLocallyConstant_rankAtStalk (R := A) (M := B)).isClopen_fiber 0)
  have hz' (q : PrimeSpectrum A) : Module.rankAtStalk B q = 0 ↔ e ∈ q.asIdeal := by
    simpa using Set.ext_iff.1 hz q
  have := etale_quot he.one_sub
  have := etale_prod (A := A) B (A ⧸ Ideal.span {1 - (1 - e)})
  obtain ⟨s⟩ := h (B × A ⧸ Ideal.span {1 - (1 - e)}) (by
    rw [← PrimeSpectrum.rankAtStalk_pos_iff_comap_surjective]
    intro q
    rw [Module.rankAtStalk_prod, Pi.add_apply]
    by_cases hq : Module.rankAtStalk B q = 0
    · have := rank_quot_pos he.one_sub q (by simpa using (hz' q).1 hq)
      omega
    · omega)
  refine ⟨e, he, fun q hq => (q.isPrime.mem_or_mem (x := e) (y := 1 - e) (by simp [he.mul_one_sub_self])).resolve_left
    fun h' => hq ((hz' q).2 h'), ⟨AlgHom.ofLinearMap
      ((Ideal.Quotient.mkₐ A _).toLinearMap ∘ₗ s.toLinearMap ∘ₗ LinearMap.inl A _ _) ?_ fun x y => ?_⟩⟩
  · have h0 : e * s (0, 1) = 0 := by
      rw [← smul_eq_mul, ← map_smul, ← map_zero s]
      refine congrArg s (Prod.ext (smul_zero _) ?_)
      change e • (1 : A ⧸ Ideal.span {1 - (1 - e)}) = 0
      rw [← Algebra.algebraMap_eq_smul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (by simp)
    have h1 : s (1, 0) + s (0, 1) = 1 := by
      rw [← map_add]
      exact (congrArg s (Prod.ext (add_zero _) (zero_add _))).trans (map_one s)
    change Ideal.Quotient.mk _ (s (1, 0)) = Ideal.Quotient.mk _ 1
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨-s (0, 1), by linear_combination h1 - h0⟩
  · change Ideal.Quotient.mk _ (s (x * y, 0)) = Ideal.Quotient.mk _ (s (x, 0)) * Ideal.Quotient.mk _ (s (y, 0))
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, mul_zero]

omit [Module.Finite A B] in
theorem exists_factor {C : Type} [CommRing C] [Algebra A C] [Algebra.Etale A C] (f : B →ₐ[A] C) (hf : Function.Surjective f) :
    ∃ ε : B, IsIdempotentElem ε ∧ Nonempty (B ≃ₐ[A] C × B ⧸ Ideal.span {1 - ε}) := by
  let := f.toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq' f.comp_algebraMap.symm
  obtain ⟨ε, hε, hfε⟩ :=
    (Ideal.isIdempotentElem_iff_of_fg _ (Algebra.FinitePresentation.ker_fG_of_surjective f hf)).mp
      ((Algebra.FormallyEtale.iff_of_surjective hf).mp (.of_restrictScalars (R := A)))
  exact ⟨ε, hε, ⟨(AlgEquiv.prodQuotientOfIsIdempotentElem (R := A) hε hε.one_sub (by simp) hε.mul_one_sub_self).trans
    (.prodCongr (((Ideal.span {ε}).quotientEquivAlgOfEq A hfε.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hf)) .refl)⟩⟩

theorem pieces (h : HasSections A) (n : ℕ) (hn : ∀ q : PrimeSpectrum A, Module.rankAtStalk B q ≤ n) :
    ∃ e : Fin n → A, (∀ i, IsIdempotentElem (e i)) ∧ Nonempty (B ≃ₐ[A] ∀ i, A ⧸ Ideal.span {1 - e i}) := by
  induction n generalizing B with
  | zero =>
    have : Subsingleton B := (Module.rankAtStalk_eq_zero_iff_subsingleton (R := A)).1 (funext fun q => Nat.le_zero.1 (hn q))
    exact ⟨Fin.elim0, fun i => i.elim0, ⟨AlgEquiv.ofBijective (Pi.algHom A _ fun i => i.elim0)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩⟩
  | succ n ih =>
    obtain ⟨e, he, hq, ⟨f⟩⟩ := exists_section (B := B) h
    have := etale_quot he
    obtain ⟨ε, hε, ⟨g⟩⟩ := exists_factor f fun x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨algebraMap A B a, f.commutes a⟩
    have := etale_quot hε
    have : Algebra.Etale A (B ⧸ Ideal.span {1 - ε}) := .comp A B _
    obtain ⟨e', he', ⟨g'⟩⟩ := ih (B := B ⧸ Ideal.span {1 - ε}) fun q => by
      have h1 := congrFun (Module.rankAtStalk_eq_of_equiv g.toLinearEquiv) q
      rw [Module.rankAtStalk_prod, Pi.add_apply] at h1
      have h2 := hn q
      by_cases h0 : Module.rankAtStalk B q = 0
      · omega
      · have := rank_quot_pos he q (hq q h0)
        omega
    exact ⟨Fin.cons e e', Fin.forall_fin_succ.2 ⟨he, he'⟩, ⟨(g.trans (.prodCongr .refl g')).trans
      (consEquiv fun i => Ideal.span {1 - (Fin.cons e e' : Fin (n + 1) → A) i}).symm⟩⟩

end Split

theorem HasSections.exists_pieces {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B] [Algebra.Etale A B]
    (h : HasSections A) : ∃ (n : ℕ) (e : Fin n → A), (∀ i, IsIdempotentElem (e i)) ∧
      Nonempty (B ≃ₐ[A] ∀ i, A ⧸ Ideal.span {1 - e i}) := by
  have := Module.FinitePresentation.of_finite_of_finitePresentation A B
  obtain ⟨n, hn⟩ := (Module.isLocallyConstant_rankAtStalk (R := A) (M := B)).range_finite.bddAbove
  exact ⟨n, Split.pieces h n fun q => hn ⟨q, rfl⟩⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
