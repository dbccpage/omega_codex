import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Reductions

noncomputable section

namespace SteinbergForms.Leaf.Rigid

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Topology
open MvPolynomial (aeval)

variable {R A E ι : Type} [CommRing R] [CommRing A] [CommRing E] [IsDomain E] [Finite ι]

open AlgebraicIndependent in
theorem exchange [Nontrivial R] [Algebra R E] {x : ι → E} (h : AlgebraicIndependent R x) {s : Set E} (k : ∀ i, IsAlgebraic (Algebra.adjoin R s) (x i)) :
    ∃ y : ι → E, (∀ i, y i ∈ s) ∧ AlgebraicIndependent R y := by
  have := (faithfulSMul_iff_algebraMap_injective R E).2 h.algebraMap_injective
  obtain ⟨I, l, i, e⟩ := Matroid.le_eRk_iff.1 <| (Matroid.Indep.encard_le_eRk_of_subset (M := matroid R E) h.to_subtype_range
    (Set.range_subset_iff.2 fun i => matroid_closure_eq.ge (k i))).trans_eq (Matroid.eRk_closure_eq _ s)
  have := (Set.finite_range x).finite_of_encard_le e.le |>.to_subtype
  obtain ⟨f⟩ := Finite.card_eq.1 ((Nat.card_range_of_injective h.injective).symm.trans (congrArg ENat.toNat e.symm : Set.ncard _ = I.ncard))
  exact ⟨(f ·), fun i => l (f i).2, (matroid_indep_iff.1 i).comp f f.injective⟩

variable (R) in
theorem exists_field [Algebra R A] (M : Submonoid A) (h : 0 ∉ M) : ∃ (E : Type) (_ : Field E) (_ : Algebra R E) (ψ : A →ₐ[R] E), ∀ a ∈ M, ψ a ≠ 0 :=
  let ⟨P, _, _, d⟩ := (⊥ : Ideal A).exists_le_prime_disjoint M (by simpa)
  ⟨P.ResidueField, _, _, IsScalarTower.toAlgHom .., fun _ m e => Set.disjoint_right.1 d m (Ideal.algebraMap_residueField_eq_zero.1 e)⟩

variable [SteinbergRankThree.Datum] [IsDomain R] [Algebra R A] [Algebra.FiniteType R A]

omit [Finite ι] in
theorem independent_option {q Q : Ideal A} [q.IsPrime] [Q.IsPrime] (l : q ≤ Q) (c : ↑ℓ ∈ q) {a} (m : a ∈ Q) (o : a ∉ q) {x : ι → A}
    (h : ∀ F : MvPolynomial ι ℤ, F.map (Int.castRingHom (ZMod ℓ)) ≠ 0 → aeval x F ∉ Q) :
    ∀ F : MvPolynomial (Option ι) ℤ, F.map (Int.castRingHom (ZMod ℓ)) ≠ 0 → aeval (Option.elim · a x) F ∉ q := by
  have C (q : Ideal A) [q.IsPrime] (c : ↑ℓ ∈ q) : CharP (A ⧸ q) ℓ := (CharP.charP_iff_prime_eq_zero Fact.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 c)
  have := C q c; have := C Q (l c); let := ZMod.algebra (A ⧸ q) ℓ; let := ZMod.algebra (A ⧸ Q) ℓ
  simp only [← Ideal.Quotient.eq_zero_iff_mem, map_aeval_int] at h m o ⊢
  let φ : A ⧸ q →ₐ[ZMod ℓ] A ⧸ Q := ⟨Ideal.Quotient.factor l, RingHom.congr_fun (Subsingleton.elim ((Ideal.Quotient.factor l).comp (algebraMap ..)) _)⟩
  have h : AlgebraicIndependent (ZMod ℓ) (φ ∘ fun i => x i) := independent_iff.2 (by convert! h)
  convert! independent_iff.1 (((h.of_comp φ).option_iff_transcendental a).2 fun i => ?_) with F _ i
  · cases i <;> rfl
  obtain ⟨⟨r, i⟩, p, d⟩ := i.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero o)
  obtain ⟨F, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval ..).le i
  obtain rfl := h.eq_zero_of_aeval_eq_zero F ((MvPolynomial.comp_aeval_apply _ φ F).symm.trans (zero_dvd_iff.1 (m ▸ map_dvd φ d)))
  simp [Subtype.ext_iff] at p

theorem exists_independent (q : Ideal A) [q.IsPrime] (l : ↑ℓ ∈ q) {h} (o : h ∉ q) (H : ∀ Q : Ideal A, Q.IsPrime → ↑ℓ ∈ Q → h ∉ Q → q ≤ Q)
    (T : ∀ a ∉ q, ∃ y : ι → A, ∀ (F : MvPolynomial ι R) (m : ℕ), a ^ m * aeval y F = 0 → F = 0) :
    ∃ x : ι → A, ∀ F : MvPolynomial ι ℤ, F.map (Int.castRingHom (ZMod ℓ)) ≠ 0 → aeval x F ∉ q := by
  let π := Ideal.Quotient.mk q
  have : CharP (A ⧸ q) ℓ := (CharP.charP_iff_prime_eq_zero Fact.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 l)
  let := ZMod.algebra (A ⧸ q) ℓ
  obtain ⟨κ, x, b⟩ := exists_isTranscendenceBasis' (ZMod ℓ) (A ⧸ q)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left x
  suffices ∃ f : ι → κ, f.Injective from let ⟨f, i⟩ := this; ⟨x ∘ f, fun F p m => independent_iff.1 (b.1.comp f i) F p <| by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_aeval_int] at m; convert! m⟩
  let B := Algebra.adjoin R (.range x)
  have : Algebra.FiniteType B A := .of_restrictScalars_finiteType R ..
  have : Algebra.QuasiFiniteAt B q := .of_isOpen_singleton_fiber ⟨q, ‹_›⟩ ⟨_, (PrimeSpectrum.basicOpen h).2, Set.eq_singleton_iff_unique_mem.2 ⟨o, fun ⟨Q, e⟩ m => by
    have e (b : B) : b.1 ∈ Q.1 ↔ b.1 ∈ q := SetLike.ext_iff.1 (congrArg PrimeSpectrum.asIdeal e) b
    have L := H _ Q.2 ((e ℓ).2 l) m
    refine Subtype.ext (PrimeSpectrum.ext (L.antisymm' fun a m => by_contra fun n => ?_))
    obtain ⟨r, p, c, d⟩ := (b.isAlgebraic.1 (π a)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.1 n))
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨u, i, k⟩ : r.1 ∈ B.toSubring.map π := (Subring.closure_le (t := B.toSubring.map π)).2 (Set.union_subset
      (Set.range_subset_iff.2 (ZMod.natCast_zmod_surjective.forall.2 fun n => by rw [map_natCast]; exact natCast_mem (B.toSubring.map π) n))
      (Set.range_subset_iff.2 fun i => ⟨_, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩)) (Algebra.mem_adjoin_iff.1 r.2)
    exact p (Subtype.ext (k.symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 ((e ⟨u, i⟩).1 ((Q.1.sub_mem_iff_left (Q.1.mul_mem_right c m)).1 (L (Ideal.Quotient.eq.1 (k.trans d))))))))⟩⟩
  obtain ⟨r, o, i, z⟩ := Algebra.zariskisMainProperty_iff.1 (.of_finiteType (R := B) q)
  obtain ⟨y, T⟩ := T r o
  obtain ⟨E, _, _, ψ, n⟩ := exists_field R (.powers r ⊔ (nonZeroDivisors (MvPolynomial ι R)).map (aeval y)) fun m => by
    obtain ⟨_, ⟨m, rfl⟩, _, ⟨F, p, rfl⟩, e⟩ := Submonoid.mem_sup.1 m
    exact nonZeroDivisors.ne_zero p (T F m e)
  have I {a : A} (i : IsIntegral B a) : IsAlgebraic (B.map ψ) (ψ a) := (i.map_of_comp_eq (ψ.subalgebraMap B).toRingHom ψ.toRingHom rfl).isAlgebraic
  rw [AlgHom.map_adjoin, ← Set.range_comp] at I
  obtain ⟨w, m, k⟩ := exchange (x := (ψ <| y ·)) (algebraicIndependent_iff.2 fun F e => by_contra fun p =>
    n _ (Submonoid.mem_sup_right ⟨F, mem_nonZeroDivisors_of_ne_zero p, rfl⟩) ((MvPolynomial.comp_aeval_apply ..).trans e)) fun j =>
      let ⟨m, k⟩ := z (y j); .of_mul (mem_nonZeroDivisors_of_ne_zero (n _ (Submonoid.mem_sup_left ⟨m, rfl⟩))) (I (i.pow m)) (map_mul ψ .. ▸ I k)
  choose f e using m
  exact ⟨f, fun i j h => k.injective (by rw [← e, h, e])⟩

end SteinbergForms.Leaf.Rigid
