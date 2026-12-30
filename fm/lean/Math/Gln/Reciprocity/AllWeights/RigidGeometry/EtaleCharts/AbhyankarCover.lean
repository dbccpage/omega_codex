import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.Defs
import Gln.Reciprocity.AllWeights.RigidGeometry.EtaleCharts.JacobianCriterion

set_option maxHeartbeats 200000

noncomputable section

open MvPolynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

namespace Abhyankar

theorem splits_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {f : A →+* B} {g : B →+* C}
    (hf : Splits f) (hg : Splits g) : Splits (g.comp f) := by
  obtain ⟨π, h1, h2⟩ := hf
  obtain ⟨ρ, k1, k2⟩ := hg
  exact ⟨π.comp ρ, by simp [h1, k1], fun a x => by simp [k2, h2]⟩

theorem splits_of_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {f : A →+* B} (g : B →+* C)
    (h : Splits (g.comp f)) : Splits f := by
  obtain ⟨π, h1, h2⟩ := h
  refine ⟨π.comp g.toAddMonoidHom, by simpa using h1, fun a x => ?_⟩
  simpa using h2 a (g x)

theorem monic_poly {A : Type} [CommRing A] {n : ℕ} (hn : 0 < n) (c : A) :
    (Polynomial.X ^ (n + 1) + (1 - Polynomial.C c * Polynomial.X) : Polynomial A).Monic := by
  refine Polynomial.monic_X_pow_add (lt_of_le_of_lt (b := 1) ?_ ?_)
  · compute_degree!
  · exact_mod_cast Nat.succ_lt_succ hn

theorem exists_root {A : Type} [CommRing A] {n : ℕ} (hn : 0 < n) (c : A) :
    ∃ (B : Type) (_ : CommRing B) (f : A →+* B), Splits f ∧ ∃ t : B, t * (f c - t ^ n) = 1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · exact ⟨A, inferInstance, RingHom.id A, ⟨AddMonoidHom.id A, rfl, fun _ _ => rfl⟩, 0, Subsingleton.elim _ _⟩
  have hg := monic_poly hn c
  set g : Polynomial A := Polynomial.X ^ (n + 1) + (1 - Polynomial.C c * Polynomial.X) with hdef
  have hd : (1 : Polynomial A).degree < g.degree := by
    have : (1 - Polynomial.C c * Polynomial.X : Polynomial A).degree < (Polynomial.X ^ (n + 1) : Polynomial A).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (b := 1) ?_ ?_
      · compute_degree!
      · exact_mod_cast Nat.succ_lt_succ hn
    rw [hdef, Polynomial.degree_add_eq_left_of_degree_lt this, Polynomial.degree_X_pow, Polynomial.degree_one]
    exact_mod_cast Nat.succ_pos n
  refine ⟨AdjoinRoot g, inferInstance, AdjoinRoot.of g,
    ⟨((Polynomial.lcoeff A 0).comp (AdjoinRoot.modByMonicHom hg)).toAddMonoidHom, ?_, fun a x => ?_⟩,
    AdjoinRoot.root g, ?_⟩
  · have : AdjoinRoot.modByMonicHom hg 1 = 1 := by
      rw [← map_one (AdjoinRoot.mk g), AdjoinRoot.modByMonicHom_mk, (Polynomial.modByMonic_eq_self_iff hg).2 hd]
    simp [this]
  · have : AdjoinRoot.of g a * x = a • x := (Algebra.smul_def a x).symm
    rw [this]
    exact ((Polynomial.lcoeff A 0).comp (AdjoinRoot.modByMonicHom hg)).map_smul a x
  · have h0 : Polynomial.eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g)
        (Polynomial.X ^ (n + 1) + (1 - Polynomial.C c * Polynomial.X)) = 0 := AdjoinRoot.eval₂_root g
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_one, Polynomial.eval₂_C, Polynomial.eval₂_X] at h0
    linear_combination -h0

theorem exists_roots {A : Type} [CommRing A] {n : ℕ} (hn : 0 < n) (d : ℕ) (c : Fin d → A) :
    ∃ (B : Type) (_ : CommRing B) (f : A →+* B), Splits f ∧ ∀ j, ∃ t : B, t * (f (c j) - t ^ n) = 1 := by
  induction d with
  | zero => exact ⟨A, inferInstance, RingHom.id A, ⟨AddMonoidHom.id A, rfl, fun _ _ => rfl⟩, fun j => j.elim0⟩
  | succ d ih =>
    obtain ⟨B, _, f, hf, ht⟩ := ih fun j => c j.succ
    obtain ⟨C, _, g, hg, hs⟩ := exists_root hn (f (c 0))
    refine ⟨C, inferInstance, g.comp f, splits_comp hf hg, fun j => ?_⟩
    refine Fin.cases hs (fun j => ?_) j
    obtain ⟨t, ht⟩ := ht j
    exact ⟨g t, by simpa using congrArg g ht⟩

theorem prod_one_add {A ι : Type} [CommRing A] (q : A) (a : ι → A) (s : Finset ι) :
    ∃ w, ∏ j ∈ s, (1 + q * a j) = 1 + q * w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j s hj ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨a j + w + q * a j * w, by rw [Finset.prod_insert hj, hw]; ring⟩

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] {d : ℕ}

theorem etale_near {u i : Fin d → R} (hi : ∀ j, i j * u j = 1) (h : (aeval (R := k) u).toRingHom.Etale) {n : ℕ}
    (hn : 0 < n) : ∃ w : R, ((algebraMap R (Localization.Away ((n : R) * (1 + n * w)))).comp
      (aeval (R := k) fun j => u j ^ n + i j).toRingHom).Etale := by
  obtain ⟨D, hD⟩ := exists_derivations h
  obtain ⟨w, hw⟩ := prod_one_add (n : R) (fun j => -u j ^ (n + 1)) Finset.univ
  refine ⟨w, etale_of_jacobian h D hD _ ((n : R) * (1 + n * w)) _ ?_⟩
  have hM : (Matrix.of fun l j => D l (u j ^ n + i j)) =
      Matrix.diagonal fun j => -i j ^ 2 * (1 + (n : R) * -u j ^ (n + 1)) := by
    ext l j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Matrix.of_apply, map_add, Derivation.leibniz_pow, (D l).leibniz_of_mul_eq_one (hi j), hD,
      Matrix.diagonal_apply]
    split_ifs with e
    · subst e
      simp only [Nat.add_sub_cancel, smul_eq_mul, mul_one, nsmul_eq_mul]
      linear_combination (-((m + 1 : ℕ) : R) * u l ^ m * (1 + i l * u l)) * hi l
    · simp
  rw [hM, Matrix.det_diagonal, Finset.prod_mul_distrib, hw, map_mul]
  refine IsUnit.mul (IsUnit.map _ ?_) ?_
  · exact IsUnit.prod_univ_iff.2 fun j => ((IsUnit.of_mul_eq_one _ (hi j)).pow 2).neg
  · have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away ((n : R) * (1 + n * w))) ((n : R) * (1 + n * w))
    rw [map_mul] at this
    exact isUnit_of_mul_isUnit_right this

variable [Algebra (MvPolynomial (Fin d) k) R] [IsScalarTower k (MvPolynomial (Fin d) k) R]

theorem aeval_eq : (aeval (R := k) fun j => algebraMap (MvPolynomial (Fin d) k) R (X j)).toRingHom =
    algebraMap (MvPolynomial (Fin d) k) R := by
  have : (aeval (R := k) fun j => algebraMap (MvPolynomial (Fin d) k) R (X j)) =
      IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k) R := MvPolynomial.algHom_ext fun j => by simp
  rw [this]; rfl

variable [IsLocalization.Away (∏ j, X j : MvPolynomial (Fin d) k) R]

theorem integral {i : Fin d → R} (hi : ∀ j, i j * algebraMap (MvPolynomial (Fin d) k) R (X j) = 1) {n : ℕ}
    (hn : 0 < n) :
    (aeval (R := k) fun j => algebraMap (MvPolynomial (Fin d) k) R (X j) ^ n + i j).toRingHom.IsIntegral := by
  set f := (aeval (R := k) fun j => algebraMap (MvPolynomial (Fin d) k) R (X j) ^ n + i j).toRingHom with hf
  have hX : ∀ j, f (X j) = algebraMap (MvPolynomial (Fin d) k) R (X j) ^ n + i j := fun j => by simp [hf]
  have hC : ∀ a, f (C a) = algebraMap (MvPolynomial (Fin d) k) R (C a) := fun a => by
    simp [hf, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d) k) R]
  have hu : ∀ j, f.IsIntegralElem (algebraMap (MvPolynomial (Fin d) k) R (X j)) := fun j => by
    refine ⟨_, monic_poly hn (X j), ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_one, Polynomial.eval₂_C, Polynomial.eval₂_X, hX]
    linear_combination -hi j
  have ha : ∀ a, f.IsIntegralElem (algebraMap (MvPolynomial (Fin d) k) R a) := fun a => by
    induction a using MvPolynomial.induction_on with
    | C a => rw [← hC]; exact f.isIntegralElem_map
    | add a b ha hb => rw [map_add]; exact ha.add f hb
    | mul_X a j ha => rw [map_mul]; exact ha.mul f (hu j)
  have hI : ∀ j, f.IsIntegralElem (i j) := fun j => by
    have := (f.isIntegralElem_map (x := X j)).sub f (ha (X j ^ n))
    simpa [hX] using this
  have hP : f.IsIntegralElem (∏ j, i j) :=
    Finset.prod_induction _ _ (fun a b ha hb => ha.mul f hb) f.isIntegralElem_one fun j _ => hI j
  have hPn : ∀ m, f.IsIntegralElem ((∏ j, i j) ^ m) := fun m => by
    induction m with
    | zero => simpa using f.isIntegralElem_one
    | succ m ih => rw [pow_succ]; exact ih.mul f hP
  have h1 : (∏ j, i j) * algebraMap (MvPolynomial (Fin d) k) R (∏ j, X j) = 1 := by
    rw [map_prod, ← Finset.prod_mul_distrib]; simp [hi]
  intro x
  obtain ⟨m, a, hx⟩ := IsLocalization.Away.surj (∏ j, X j : MvPolynomial (Fin d) k) x
  have : x = algebraMap (MvPolynomial (Fin d) k) R a * (∏ j, i j) ^ m := by
    rw [← hx, mul_assoc, ← mul_pow, mul_comm _ (∏ j, i j), h1, one_pow, mul_one]
  rw [this]
  exact (ha a).mul f (hPn m)

theorem splits {i : Fin d → R} (hi : ∀ j, i j * algebraMap (MvPolynomial (Fin d) k) R (X j) = 1) {n : ℕ}
    (hn : 0 < n) :
    Splits (aeval (R := k) fun j => algebraMap (MvPolynomial (Fin d) k) R (X j) ^ n + i j).toRingHom := by
  obtain ⟨B, _, f, hf, ht⟩ := exists_roots hn d (X : Fin d → MvPolynomial (Fin d) k)
  choose t ht using ht
  have hunit : IsUnit (eval₂Hom (f.comp C) t (∏ j, X j : MvPolynomial (Fin d) k)) := by
    rw [map_prod]
    exact IsUnit.prod_univ_iff.2 fun j => by simpa using IsUnit.of_mul_eq_one _ (ht j)
  let g : R →+* B := IsLocalization.Away.lift _ hunit
  have hg : ∀ a, g (algebraMap (MvPolynomial (Fin d) k) R a) = eval₂Hom (f.comp C) t a :=
    fun a => IsLocalization.Away.lift_eq _ hunit a
  refine splits_of_comp g ?_
  convert hf
  refine MvPolynomial.ringHom_ext (fun a => ?_) fun j => ?_
  · simp [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d) k) R, hg]
  · have h1 : g (i j) * t j = 1 := by simpa [hg] using congrArg g (hi j)
    have h2 : t j ^ n + g (i j) = f (X j) := by
      linear_combination (f (X j) - t j ^ n) * h1 - g (i j) * ht j
    simpa [hg] using h2

end Abhyankar

theorem exists_torus (d : ℕ) : ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℤ_[p] R) (u z : Fin d → R),
    (∀ j, IsUnit (u j)) ∧ (aeval (R := ℤ_[p]) u).toRingHom.Etale ∧
      NearFinite p (aeval (R := ℤ_[p]) z).toRingHom ∧ Splits (aeval (R := ℤ_[p]) z).toRingHom := by
  let P := MvPolynomial (Fin d) ℤ_[p]
  let R := Localization.Away (∏ j, X j : P)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hu : ∀ j, IsUnit (algebraMap P R (X j)) := fun j => by
    have := IsLocalization.Away.algebraMap_isUnit (S := R) (∏ j, X j : P)
    rw [map_prod] at this
    exact IsUnit.prod_univ_iff.1 this j
  choose i hi using fun j => (hu j).exists_left_inv
  have het : (aeval (R := ℤ_[p]) fun j => algebraMap P R (X j)).toRingHom.Etale := by
    rw [Abhyankar.aeval_eq, RingHom.etale_algebraMap]
    exact Algebra.Etale.of_isLocalizationAway (∏ j, X j : P)
  have hft : (aeval (R := ℤ_[p]) fun j => algebraMap P R (X j) ^ p + i j).toRingHom.FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ_[p] P) ?_
    rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, RingHom.finiteType_algebraMap]
    infer_instance
  refine ⟨R, inferInstance, inferInstance, fun j => algebraMap P R (X j), fun j => algebraMap P R (X j) ^ p + i j,
    hu, het, ⟨hft, ?_, Abhyankar.etale_near hi het hp⟩, Abhyankar.splits hi hp⟩
  exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp
    ((Abhyankar.integral hi hp).to_finite hft)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
