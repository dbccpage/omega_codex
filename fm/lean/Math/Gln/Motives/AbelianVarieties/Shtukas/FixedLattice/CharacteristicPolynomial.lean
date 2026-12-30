import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.OrdinaryFrobenius
import Gln.Motives.AbelianVarieties.Weights.Representation.Eigenvalues

noncomputable section
set_option linter.unusedSectionVars false
namespace ShtukaTheory.Speed
open Polynomial Module Weights.Rep TensorProduct

section Rat
variable {R : Type*} [CommRing R] {x y : R}

theorem IsRat.int (n : ℤ) : IsRat (n : R) := ⟨1, n, one_ne_zero, by simp⟩

theorem IsRat.add : IsRat x → IsRat y → IsRat (x + y)
  | ⟨m, n, h, e⟩, ⟨m', n', h', e'⟩ => ⟨m * m', m' * n + m * n', mul_ne_zero h h', by
    push_cast; linear_combination m' * e + m * e'⟩

theorem IsRat.mul : IsRat x → IsRat y → IsRat (x * y)
  | ⟨m, n, h, e⟩, ⟨m', n', h', e'⟩ => ⟨m * m', n * n', mul_ne_zero h h', by push_cast; rw [← e, ← e']; ring⟩

theorem IsRat.of_mul {k : ℤ} (hk : k ≠ 0) : IsRat (k * x) → IsRat x
  | ⟨m, n, h, e⟩ => ⟨m * k, n, mul_ne_zero h hk, by push_cast; rw [← e]; ring⟩

end Rat

theorem sub_dvd_aeval {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {x y : A} (h : Commute x y) (p : R[X]) :
    x - y ∣ aeval x p - aeval y p := by
  induction p using Polynomial.induction_on' with
  | add p q a b => simpa [add_sub_add_comm] using dvd_add a b
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, ← mul_sub, Algebra.commutes]
    exact (h.sub_dvd_pow_sub_pow n).mul_right _

theorem esymm_mem {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) {s : Multiset K}
    (h : ∀ j : ℕ, (s.map (· ^ j)).sum ∈ S) (n : ℕ) : s.esymm n ∈ S := by
  classical
  let f : s → K := fun x => x
  have e : Finset.univ.val.map f = s := Multiset.map_univ_coe s
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Multiset.esymm]
  have := congrArg (MvPolynomial.aeval f) (MvPolynomial.mul_esymm_eq_sum s ℚ n)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, e] at this
  have k : (n : K) * s.esymm n ∈ S := by
    rw [this]
    refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (sum_mem fun a ha => mul_mem
      (mul_mem (pow_mem (neg_mem (one_mem _)) _) (ih _ (Finset.mem_filter.1 ha).2)) ?_)
    have := h a.2
    rw [← e, Multiset.map_map] at this
    simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
    exact this
  simpa [Algebra.smul_def, hn] using S.smul_mem k (n : ℚ)⁻¹

def ones (q : ℕ) (g : ℤ[X]) : ℕ := (g.map (Int.castRingHom (ZMod q))).rootMultiplicity 1

section Ones
variable {q : ℕ} {f g : ℤ[X]}

theorem ones_mul (hq : q.Prime) (hf : f.Monic) (hg : g.Monic) : ones q (f * g) = ones q f + ones q g := by
  have := Fact.mk hq
  rw [ones, Polynomial.map_mul]
  exact rootMultiplicity_mul ((hf.map _).mul (hg.map _)).ne_zero

theorem ones_le (hq : q.Prime) (hf : f.Monic) : ones q f ≤ f.natDegree := by
  have := Fact.mk hq
  rw [ones, ← count_roots, ← hf.natDegree_map (Int.castRingHom (ZMod q))]
  exact (Multiset.count_le_card _ _).trans (card_roots' _)

theorem ones_pow (hq : q.Prime) (hf : f.Monic) (m : ℕ) : ones q (f ^ m) = m * ones q f := by
  induction m with
  | zero => simpa using ones_le hq monic_one
  | succ m ih => rw [pow_succ, ones_mul hq (hf.pow _) hf, ih]; ring

end Ones

variable {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [Free R M] [Module.Finite R M]
  {A B : End R M}

theorem charpoly_dvd_pow {p : R[X]} (h : aeval A p = 0) : A.charpoly ∣ p ^ finrank R M := by
  let b := Module.finBasis R M
  let f : End R M →ₐ[R] Matrix _ _ R[X] := (Algebra.ofId R R[X]).mapMatrix.comp (LinearMap.toMatrixAlgEquiv b).toAlgHom
  let g : R[X] →ₐ[R] Matrix (Fin (finrank R M)) (Fin (finrank R M)) R[X] := IsScalarTower.toAlgHom R R[X] _
  obtain ⟨G, e⟩ := sub_dvd_aeval (x := g X) (y := f A) (Algebra.commutes _ _) p
  rw [aeval_algHom_apply, aeval_algHom_apply, h, map_zero, sub_zero, aeval_X_left_apply] at e
  refine ⟨G.det, ?_⟩
  rw [← A.charpoly_toMatrix b, Matrix.charpoly, ← Matrix.det_mul]
  refine Eq.trans ?_ (congrArg Matrix.det e)
  simp [g, Matrix.algebraMap_eq_diagonal]

variable [CharZero R]

def IsChar (A : End R M) (χ : ℤ[X]) : Prop := χ.map (algebraMap ℤ R) = A.charpoly

variable {χ : ℤ[X]}

theorem IsChar.monic (h : IsChar A χ) : χ.Monic :=
  monic_of_injective (f := algebraMap ℤ R) Int.cast_injective (h ▸ A.charpoly_monic)

theorem IsChar.natDegree (h : IsChar A χ) : χ.natDegree = finrank R M := by
  rw [← h.monic.natDegree_map (algebraMap ℤ R), h, A.charpoly_natDegree]

theorem IsChar.dvd (h : IsChar A χ) {p : ℤ[X]} (e : aeval A p = 0) : χ ∣ p ^ finrank R M := by
  rw [← map_dvd_map (algebraMap ℤ R) Int.cast_injective h.monic, h, Polynomial.map_pow]
  exact charpoly_dvd_pow (by rwa [aeval_map_algebraMap])

theorem IsChar.trace (h : IsChar A χ) : LinearMap.trace R M A = (-χ.nextCoeff : ℤ) := by
  let b := Module.finBasis R M
  rw [LinearMap.trace_eq_matrix_trace R b, Matrix.trace_eq_neg_charpoly_nextCoeff, A.charpoly_toMatrix, ← h,
    nextCoeff_map (f := algebraMap ℤ R) Int.cast_injective]
  simp

variable (R) in
abbrev FractionAlgebraicClosure₂ := AlgebraicClosure (FractionRing R)

theorem cl_injective : Function.Injective (algebraMap R (FractionAlgebraicClosure₂ R)) := by
  rw [IsScalarTower.algebraMap_eq R (FractionRing R)]
  exact (RingHom.injective (algebraMap (FractionRing R) _)).comp (IsFractionRing.injective _ _)

instance : CharZero (FractionAlgebraicClosure₂ R) := charZero_of_injective_algebraMap (cl_injective (R := R))

abbrev up : End R M →ₐ[R] End (FractionAlgebraicClosure₂ R) (FractionAlgebraicClosure₂ R ⊗[R] M) := End.baseChangeHom R (FractionAlgebraicClosure₂ R) M

theorem charpoly_up : (up A).charpoly = A.charpoly.map (algebraMap R (FractionAlgebraicClosure₂ R)) := A.charpoly_baseChange _

theorem up_aeval (p : ℤ[X]) : up (aeval A p) = aeval (up A) (p.map (algebraMap ℤ (FractionAlgebraicClosure₂ R))) := by
  rw [aeval_def, aeval_def, eval₂_map]
  exact (hom_eval₂ p _ (up (R := R) (M := M)).toRingHom A).trans (congrArg (eval₂ · _ p) (Subsingleton.elim _ _))

theorem exists_isChar (hi : IsIntegral ℤ A) (ht : ∀ n : ℕ, IsRat (LinearMap.trace R M (A ^ n))) : ∃ χ, IsChar A χ := by
  suffices A.charpoly ∈ lifts (algebraMap ℤ R) from this
  rw [lifts_iff_coeff_lifts]
  intro n
  rcases lt_or_ge (finrank R M) n with hn | hn
  · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rwa [A.charpoly_natDegree]), map_zero]⟩
  obtain ⟨p, hp, e⟩ := hi
  have int : IsIntegral ℤ (A.charpoly.coeff n) := isIntegral_coeff_of_dvd _ _ (hp.pow (finrank R M)) A.charpoly_monic
    (by rw [Polynomial.map_pow]; exact charpoly_dvd_pow (by rwa [aeval_map_algebraMap])) n
  have rat : algebraMap R (FractionAlgebraicClosure₂ R) (A.charpoly.coeff n) ∈ (⊥ : Subalgebra ℚ (FractionAlgebraicClosure₂ R)) := by
    have := coeff_charpoly (up A) (Nat.sub_le _ n)
    rw [Module.finrank_baseChange, Nat.sub_sub_self hn, charpoly_up, coeff_map] at this
    rw [this]
    refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (esymm_mem _ (fun j => ?_) _)
    obtain ⟨m, k, hm, e⟩ := ht j
    rw [← eigs_pow, ← trace_eq_sum, ← map_pow]
    refine ⟨k / m, Eq.trans ?_ (LinearMap.trace_baseChange (A ^ j) (FractionAlgebraicClosure₂ R)).symm⟩
    have := congrArg (algebraMap R (FractionAlgebraicClosure₂ R)) e
    simp only [map_mul, map_intCast] at this
    simp [← this, hm]
  obtain ⟨c, hc : algebraMap ℚ _ c = _⟩ := rat
  have : IsIntegral ℤ c := int.imp fun g ⟨a, b⟩ => ⟨a, (algebraMap ℚ (FractionAlgebraicClosure₂ R)).injective <| by
    rw [hom_eval₂, hc, map_zero, ← map_zero (algebraMap R (FractionAlgebraicClosure₂ R)), ← b, hom_eval₂]
    exact congrArg (eval₂ · _ g) (Subsingleton.elim _ _)⟩
  obtain ⟨k, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨k, cl_injective (by simpa using hc)⟩

theorem IsChar.trace_ones (h : IsChar A χ) {q : ℕ} (hq : q.Prime) (hB : IsIntegral ℤ B) (e : A * A - A = q * B) :
    ∃ n : ℤ, LinearMap.trace R M A = n ∧ n ≡ ones q χ [ZMOD q] := by
  refine ⟨_, h.trace, ?_⟩
  have := Fact.mk hq
  obtain ⟨p, hp, e'⟩ := hB
  have d := h.dvd (p := (p.scaleRoots q).comp (X * X - X)) (by
    rw [aeval_comp]
    simp only [map_sub, map_mul, aeval_X, e]
    simpa using scaleRoots_aeval_eq_zero (r := (q : ℤ)) e')
  let f := Int.castRingHom (ZMod q)
  replace d : χ.map f ∣ (X * (X - C 1)) ^ (p.natDegree * finrank R M) := by
    have := map_dvd f d
    rw [Polynomial.map_pow, Polynomial.map_comp, map_scaleRoots _ _ _ (by simp [hp.leadingCoeff])] at this
    simpa [(hp.map f).leadingCoeff, hp.natDegree_map, pow_mul, mul_sub] using this
  have s : (χ.map f).Splits := ((Splits.X.mul (.X_sub_C 1)).pow _).of_dvd
    ((monic_X.mul (monic_X_sub_C 1)).pow _).ne_zero d
  rw [← ZMod.intCast_eq_intCast_iff]
  have k := s.nextCoeff_eq_neg_sum_roots_of_monic (h.monic.map f)
  rw [nextCoeff_map_eq_of_isUnit_leadingCoeff f (by simp [h.monic.leadingCoeff])] at k
  push_cast
  rw [show (χ.nextCoeff : ZMod q) = _ from k, neg_neg, Multiset.sum_eq_nsmul_single 1, ones, count_roots, nsmul_one]
  intro z hz r
  have := (isRoot_of_mem_roots r).dvd d
  simp only [IsRoot, eval_pow, eval_mul, eval_sub, eval_X, eval_C] at this
  exact (mul_eq_zero.1 (eq_zero_of_pow_eq_zero this)).resolve_right (sub_ne_zero.2 hz)

def IsGeometricallySemisimple (A : End R M) : Prop := (up A).IsSemisimple

theorem IsGeometricallySemisimple.add (c : Commute A B) (h : IsGeometricallySemisimple A) (k : IsGeometricallySemisimple B) : IsGeometricallySemisimple (A + B) := by
  rw [IsGeometricallySemisimple, map_add]; exact .add_of_commute (c.map up) h k

theorem IsGeometricallySemisimple.mul (c : Commute A B) (h : IsGeometricallySemisimple A) (k : IsGeometricallySemisimple B) : IsGeometricallySemisimple (A * B) := by
  rw [IsGeometricallySemisimple, map_mul]; exact .mul_of_commute (c.map up) h k

theorem IsGeometricallySemisimple.aeval (h : IsGeometricallySemisimple A) (p : ℤ[X]) : IsGeometricallySemisimple (aeval A p) := by
  rw [IsGeometricallySemisimple, up_aeval]; exact End.IsSemisimple.aeval h _

theorem IsGeometricallySemisimple.of_separable {p : ℤ[X]} (hp : (p.map (Int.castRingHom ℚ)).Separable) (e : Polynomial.aeval A p = 0) : IsGeometricallySemisimple A := by
  refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := p.map (algebraMap ℤ (FractionAlgebraicClosure₂ R))) ?_
    (by rw [← up_aeval, e, map_zero])
  have := (hp.map (f := algebraMap ℚ (FractionAlgebraicClosure₂ R))).squarefree
  rwa [Polynomial.map_map, Subsingleton.elim ((algebraMap ℚ (FractionAlgebraicClosure₂ R)).comp _) (algebraMap ℤ (FractionAlgebraicClosure₂ R))] at this

theorem IsGeometricallySemisimple.int (n : ℤ) : IsGeometricallySemisimple (n : End R M) :=
  .of_separable (p := X - C n) (by simpa using separable_X_sub_C (x := (n : ℚ))) (by simp)

instance : Module.Flat R (FractionAlgebraicClosure₂ R) := .trans R (FractionRing R) _

theorem IsGeometricallySemisimple.eq_zero (h : IsGeometricallySemisimple A) {n : ℕ} (e : A ^ n = 0) : A = 0 := by
  have : FaithfulSMul R (FractionAlgebraicClosure₂ R) := (faithfulSMul_iff_algebraMap_injective _ _).2 cl_injective
  have k : up A = 0 := End.eq_zero_of_isNilpotent_isSemisimple ⟨n, by rw [← map_pow, e, map_zero]⟩ h
  ext x
  exact Module.Flat.tensorProduct_mk_injective R M (FractionAlgebraicClosure₂ R) (by simpa using! congrArg (· (1 ⊗ₜ x)) k)

theorem finrank_range_le_up (A : End R M) : finrank R A.range ≤ finrank (FractionAlgebraicClosure₂ R) (up A).range := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (le_refl (finrank R A.range))
  have k := Module.Flat.linearIndependent_one_tmul (S := FractionAlgebraicClosure₂ R) (hv.map' _ A.range.ker_subtype)
  have mem (j) : (1 : FractionAlgebraicClosure₂ R) ⊗ₜ[R] (v j).1 ∈ (up A).range := by
    obtain ⟨x, e⟩ := (v j).2
    exact ⟨1 ⊗ₜ x, by rw [← e]; rfl⟩
  simpa using (LinearIndependent.of_comp (v := fun j => (⟨_, mem j⟩ : (up A).range)) (up A).range.subtype
    k).fintype_card_le_finrank

theorem finrank_range_add_le {K V : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {A : End K V} (s : A.IsSemisimple) {g : K[X]} {m : ℕ} (d : g ^ m ∣ A.charpoly) :
    finrank K (aeval A g).range + m * g.natDegree ≤ finrank K V := by
  classical
  have b := (aeval A g).finrank_range_add_finrank_ker
  suffices m * g.natDegree ≤ finrank K (aeval A g).ker by omega
  rw [← End.eigenspace_zero, ← (s.aeval g).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    LinearMap.finrank_maxGenEigenspace_eq, ← count_roots, ← eigs, eigs_aeval]
  have le : (g ^ m).roots ≤ eigs A := roots.le_of_dvd A.charpoly_monic.ne_zero d
  refine le_trans ?_ (Multiset.count_le_of_le _ (Multiset.map_le_map le))
  rw [Multiset.count_eq_card.2, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, natDegree_pow]
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  exact (eq_zero_of_pow_eq_zero ((eval_pow m).symm.trans (isRoot_of_mem_roots hx))).symm

theorem IsChar.finrank_range (h : IsChar A χ) (s : IsGeometricallySemisimple A) {f : ℤ[X]} {m : ℕ} (hf : f.Monic) (d : f ^ m ∣ χ) :
    finrank R (aeval A f).range + m * f.natDegree ≤ finrank R M := by
  have := finrank_range_add_le (A := up A) s (g := f.map (algebraMap ℤ (FractionAlgebraicClosure₂ R))) (m := m) (by
    rw [charpoly_up, ← h, Polynomial.map_map, Subsingleton.elim (RingHom.comp _ _) (algebraMap ℤ (FractionAlgebraicClosure₂ R)),
      ← Polynomial.map_pow]
    exact Polynomial.map_dvd _ d)
  rw [Module.finrank_baseChange, hf.natDegree_map, ← up_aeval] at this
  exact (Nat.add_le_add_right (finrank_range_le_up _) _).trans this

end ShtukaTheory.Speed
