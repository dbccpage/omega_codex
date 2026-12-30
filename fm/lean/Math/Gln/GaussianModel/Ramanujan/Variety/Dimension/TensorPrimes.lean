import Gln.GaussianModel.Ramanujan.Variety.Dimension.Catenary

noncomputable section
namespace RamanujanBound.Dim
open Function Algebra.TensorProduct
open scoped TensorProduct
variable (k : Type) [Field k] {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

theorem flat_of_injective {K : Type} [Field K] {φ : A →+* K} (h : Injective φ) : φ.Flat := by
  have := h.isDomain
  convert (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat (FractionRing A) (nonZeroDivisors A))).comp
    (.of_isField (Field.toIsField _) (IsFractionRing.lift h))
  ext; simp

theorem eq_zero_of_flat [IsDomain A] {φ : A →+* B} (h : φ.Flat) {Q : Ideal B} (min : Q ∈ minimalPrimes B) {a : A} (m : φ a ∈ Q) : a = 0 := by
  algebraize [φ]
  refine by_contra fun n => (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes min).notMem_of_mem_left m ?_
  exact mem_nonZeroDivisors_iff_left.2 fun b z => (Module.Flat.isSMulRegular_of_isRegular (M := B) (.of_ne_zero n)).right_eq_zero_of_smul z

variable (p : Ideal A) (q : Ideal B) [p.IsPrime] [q.IsPrime]

abbrev toFields : A ⊗[k] B →ₐ[k] p.ResidueField ⊗[k] q.ResidueField := map (IsScalarTower.toAlgHom ..) (IsScalarTower.toAlgHom ..)

theorem toFields_mem (Q : Ideal (p.ResidueField ⊗[k] q.ResidueField)) [Q.IsPrime] :
    (∀ a, toFields k p q (a ⊗ₜ 1) ∈ Q ↔ a ∈ p) ∧ ∀ b, toFields k p q (1 ⊗ₜ b) ∈ Q ↔ b ∈ q :=
  ⟨fun a => by simpa using SetLike.ext_iff.1 (Q.comap includeLeftRingHom).eq_bot_of_prime (algebraMap A _ a),
    fun b => by simpa using SetLike.ext_iff.1 (Q.comap includeRight).eq_bot_of_prime (algebraMap B _ b)⟩

theorem exists_prime_tensor : ∃ Q : Ideal (A ⊗[k] B), Q.IsPrime ∧ (∀ a, a ⊗ₜ 1 ∈ Q ↔ a ∈ p) ∧ ∀ b, 1 ⊗ₜ b ∈ Q ↔ b ∈ q := by
  obtain ⟨Q, _⟩ := Ideal.exists_maximal (p.ResidueField ⊗[k] q.ResidueField)
  exact ⟨Q.comap (toFields k p q), inferInstance, toFields_mem k p q Q⟩

theorem exists_prime_tensor_le (P : Ideal (A ⊗[k] B)) (_ : P.IsPrime) (hp : ∀ a ∈ p, a ⊗ₜ 1 ∈ P) (hq : ∀ b ∈ q, 1 ⊗ₜ b ∈ P) :
    ∃ Q ≤ P, Q.IsPrime ∧ ((∀ a, a ⊗ₜ 1 ∈ Q ↔ a ∈ p) ∧ ∀ b, 1 ⊗ₜ b ∈ Q ↔ b ∈ q) ∧
      ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [IsDomain (R ⊗[k] S)] (α : R →ₐ[k] A) (β : S →ₐ[k] B),
        (∀ r, α r ∈ p → r = 0) → (∀ s, β s ∈ q → s = 0) → ∀ t, map α β t ∈ Q → t = 0 := by
  have inj : Injective (map (IsScalarTower.toAlgHom k (A ⧸ p) p.ResidueField) (IsScalarTower.toAlgHom k (B ⧸ q) q.ResidueField)) :=
    TensorProduct.map_injective_of_flat_flat _ _ (IsFractionRing.injective (A ⧸ p) _) (IsFractionRing.injective (B ⧸ q) _)
  obtain ⟨Q', -, _, l⟩ := Ideal.exists_ideal_comap_le_prime (f := (toFields k p q).toRingHom) P ⊥ fun t (h : toFields k p q t = 0) => by
    have := (map_ker (Ideal.Quotient.mkₐ k p) (Ideal.Quotient.mkₐ k q) Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective).le
      (show t ∈ _ from inj (by rw [map_zero, ← h, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]; rfl))
    refine SetLike.le_def.1 (sup_le (Ideal.map_le_iff_le_comap.2 fun a m => ?_) (Ideal.map_le_iff_le_comap.2 fun b m => ?_)) this
    exacts [hp a (Ideal.Quotient.eq_zero_iff_mem.1 m), hq b (Ideal.Quotient.eq_zero_iff_mem.1 m)]
  obtain ⟨Q, min, l'⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := Q'))
  have := min.1.1
  refine ⟨Q.comap (toFields k p q), fun _ m => l (l' m), inferInstance, toFields_mem k p q Q, @fun R S _ _ _ _ _ α β a b t m => ?_⟩
  have flat := RingHom.Flat.tensorProductMap (f := (IsScalarTower.toAlgHom k A p.ResidueField).comp α)
    (g := (IsScalarTower.toAlgHom k B q.ResidueField).comp β) (flat_of_injective ((injective_iff_map_eq_zero _).2 (by simpa using a)))
    (flat_of_injective ((injective_iff_map_eq_zero _).2 (by simpa using b)))
  rw [Algebra.TensorProduct.map_comp] at flat
  exact eq_zero_of_flat flat min m

variable {k} in
theorem tensor_mul_ne_zero [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain B] {u v : A ⊗[k] B} (hu : u ≠ 0) (hv : v ≠ 0) : u * v ≠ 0 := by
  let b := Module.Free.chooseBasis k B
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 ((basis A b).repr.map_ne_zero_iff.2 hu)
  obtain ⟨j, hj⟩ := DFunLike.ne_iff.1 ((basis A b).repr.map_ne_zero_iff.2 hv)
  obtain ⟨m, -, _, n⟩ := exists_maximal k (P := ⊥) (mul_ne_zero hi hj)
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  obtain ⟨φ, n⟩ : ∃ φ : A →ₐ[k] k, φ ((basis A b).repr u i * (basis A b).repr v j) ≠ 0 :=
    ⟨(IsAlgClosed.lift : A ⧸ m →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m), (map_ne_zero (IsAlgClosed.lift : A ⧸ m →ₐ[k] k)).2 (mt Ideal.Quotient.eq_zero_iff_mem.1 n)⟩
  let ψ := productMap ((Algebra.ofId k B).comp φ) (.id k B)
  have e (t i) : φ ((basis A b).repr t i) = b.repr (ψ t) i := by
    induction t with
    | tmul a c => simp [ψ, ← Algebra.smul_def]
    | _ => simp only [map_add, map_zero, Finsupp.add_apply, Finsupp.zero_apply, *]
  intro z
  obtain z | z := mul_eq_zero.1 (show ψ u * ψ v = 0 by rw [← map_mul, z, map_zero]) <;> simp [e, z] at n

variable (A B) in
theorem isDomain_tensor [IsAlgClosed k] [IsDomain A] [IsDomain B] : IsDomain (A ⊗[k] B) := by
  have : NoZeroDivisors (A ⊗[k] B) := ⟨fun {u v} z => by
    obtain ⟨C, fg, l⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite {u, v} (Set.toFinite _)
    obtain ⟨t, rfl⟩ := Module.Finite.iff_fg.1 fg
    have := Algebra.FiniteType.adjoin_of_finite (R := k) t.finite_toSet
    let ι := map (Algebra.adjoin k (t : Set A)).val (.id k B)
    have inj : Injective ι := TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective injective_id
    have mem (w) (m : w ∈ ({u, v} : Set _)) : ∃ c, ι c = w := (l m).elim fun c e =>
      ⟨(Submodule.inclusion (Algebra.span_le_adjoin k (t : Set A))).rTensor B c, (LinearMap.rTensor_comp_apply ..).symm.trans e⟩
    obtain ⟨u, rfl⟩ := mem u (by simp)
    obtain ⟨v, rfl⟩ := mem v (by simp)
    rw [← map_mul] at z
    simp only [map_eq_zero_iff ι inj] at z ⊢
    contrapose! z
    exact tensor_mul_ne_zero z.1 z.2⟩
  exact NoZeroDivisors.to_isDomain _

variable (A B) in
theorem isDomain_fractions_tensor (σ : Type) [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A] [IsFractionRing (MvPolynomial σ k) A]
    [IsDomain B] : IsDomain (A ⊗[k] B) := by
  let R := MvPolynomial σ k
  have : IsDomain (R ⊗[k] B) := ((Algebra.TensorProduct.comm k R B).toMulEquiv.trans (MvPolynomial.algebraTensorAlgEquiv k B).toMulEquiv).isDomain
  have := IsLocalization.isDomain_of_le_nonZeroDivisors ((R ⊗[k] B) ⊗[R] A) (M := Algebra.algebraMapSubmonoid (R ⊗[k] B) (nonZeroDivisors R))
    (map_le_nonZeroDivisors_of_injective (algebraMap R (R ⊗[k] B)) (includeLeft_injective (S := k) (algebraMap k B).injective) le_rfl)
  exact ((cancelBaseChange k R R A B).symm.trans (Algebra.TensorProduct.comm ..)).toMulEquiv.isDomain

end RamanujanBound.Dim
