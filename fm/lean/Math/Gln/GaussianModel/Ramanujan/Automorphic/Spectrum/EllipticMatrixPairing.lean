import Gln.GaussianModel.Ramanujan.Statement

namespace RamanujanBound.Cusp.Spectrum
open Matrix IsLocalRing RamanujanBound.Statement
variable {n : ℕ}

theorem exists_irreducible (κ : Type) [Field κ] [Finite κ] (n : ℕ) :
    ∃ A : Matrix (Fin n) (Fin n) κ, ∀ R, R * R = R → R * A = R * A * R → R = 0 ∨ R = 1 := by
  obtain rfl | _ := eq_zero_or_neZero n
  · exact ⟨0, fun _ _ _ => .inl (Subsingleton.elim ..)⟩
  have := Fact.mk (CharP.prime_ringChar κ)
  let L := FiniteField.Extension κ (ringChar κ) n
  let b := Module.finBasisOfFinrankEq κ L (FiniteField.finrank_extension ..)
  obtain ⟨x, gen⟩ := IsCyclic.exists_monoid_generator (α := Lˣ)
  refine ⟨Algebra.leftMulMatrix b x, fun R idem e => ?_⟩
  have all (y : L) : R * Algebra.leftMulMatrix b y = R * Algebra.leftMulMatrix b y * R := by
    obtain rfl | ⟨y, rfl⟩ := GroupWithZero.eq_zero_or_unit y
    · simp
    obtain ⟨m, rfl⟩ := gen y
    induction m with
    | zero => simp [idem]
    | succ m ih => dsimp only at ih ⊢; rw [pow_succ, Units.val_mul, map_mul, ← mul_assoc, ih, mul_assoc _ R, mul_assoc _ _ R, ← e]
  refine or_iff_not_imp_right.2 fun ne => ?_
  obtain ⟨u, ne⟩ := not_forall.1 (mt ext_iff_mulVec.2 (sub_ne_zero.2 ne))
  obtain ⟨y, e⟩ := b.equivFun.surjective ((R - 1) *ᵥ u)
  refine ext_iff_mulVec.2 (b.equivFun.surjective.forall.2 fun w => ?_)
  rw [← div_mul_cancel₀ w (b := y) (by rintro rfl; simp [← e] at ne), b.equivFun_apply, ← Algebra.leftMulMatrix_mulVec_repr, ← b.equivFun_apply, e,
    mulVec_mulVec, mulVec_mulVec, mul_sub_one, ← all, sub_self, zero_mulVec, zero_mulVec]

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]

theorem exists_projection (M : Matrix (Fin n) (Fin n) O) : ∃ R : Matrix (Fin n) (Fin n) O, M * R = M ∧ ∀ X : Matrix (Fin n) (Fin n) O, M * X = 0 → R * X = 0 := by
  obtain ⟨M, rfl⟩ := LinearMap.toMatrixAlgEquiv'.surjective M
  obtain ⟨s, e⟩ := M.rangeRestrict.exists_rightInverse_of_surjective M.range_rangeRestrict
  refine ⟨LinearMap.toMatrixAlgEquiv' (s ∘ₗ M.rangeRestrict), ?_, LinearMap.toMatrixAlgEquiv'.surjective.forall.2 fun X => ?_⟩
  · rw [← map_mul]; exact congrArg _ (LinearMap.ext fun x => congr(($e (M.rangeRestrict x)).1))
  · simp only [← map_mul, EmbeddingLike.map_eq_zero_iff]
    exact fun h => LinearMap.ext fun x => (congrArg s (Subtype.ext (LinearMap.congr_fun h x) : M.rangeRestrict (X x) = 0)).trans s.map_zero

variable (O) in
theorem exists_integral {Q : Matrix (Fin n) (Fin n) K} (h : Q * Q = Q) :
    ∃ R, R * R = R ∧ Q * (algebraMap O K).mapMatrix R = Q ∧ (algebraMap O K).mapMatrix R * Q = (algebraMap O K).mapMatrix R := by
  obtain ⟨d, i⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) fun p : Fin n × Fin n => Q p.1 p.2
  choose M e using i
  obtain ⟨M, e⟩ : ∃ M, (algebraMap O K).mapMatrix M = d.1 • Q := ⟨of M.curry, Matrix.ext fun i j => e (i, j)⟩
  obtain ⟨R, a, b⟩ := exists_projection M
  have : Module.IsTorsionFree O (Matrix (Fin n) (Fin n) K) := inferInstanceAs (Module.IsTorsionFree O (Fin n → Fin n → K))
  have inj := smul_right_injective (Matrix (Fin n) (Fin n) K) (nonZeroDivisors.ne_zero d.2)
  have f : (algebraMap O K).mapMatrix (M - d.1 • 1) = d.1 • (Q - 1) := by
    rw [map_sub, e, smul_sub]; congr 1; ext; simp [one_apply, Algebra.algebraMap_eq_smul_one]
  refine ⟨R, by simpa [mul_sub, a, sub_eq_zero] using b (R - 1), inj ?_, inj (sub_eq_zero.1 ?_)⟩
  · simpa only [map_mul, e, smul_mul_assoc] using congrArg (algebraMap O K).mapMatrix a
  · have := congrArg (algebraMap O K).mapMatrix <| b (M - d.1 • 1) <|
      (map_eq_zero_iff (algebraMap O K).mapMatrix (map_injective (IsFractionRing.injective O K))).1 (by rw [map_mul, e, f]; simp [mul_sub, h])
    rwa [map_mul, f, mul_smul_comm, mul_sub_one, smul_sub, map_zero] at this

theorem eq_one_of_residue {R : Matrix (Fin n) (Fin n) O} (h : IsIdempotentElem R) (e : (residue O).mapMatrix R = 1) : R = 1 :=
  (IsIdempotentElem.iff_eq_one_of_isUnit (by rw [isUnit_iff_isUnit_det, ← isUnit_map_iff (residue O), RingHom.map_det, e]; simp)).1 h

variable (O K n) in
theorem exists_elliptic [Finite (ResidueField O)] : ∃ A : Matrix (Fin n) (Fin n) O, ∀ Q : Matrix (Fin n) (Fin n) K, Q * Q = Q → Q ≠ 0 → Q ≠ 1 →
    ∃ X, (A * X).trace = 1 ∧ Q * (algebraMap O K).mapMatrix X = 0 ∧ (algebraMap O K).mapMatrix X * Q = (algebraMap O K).mapMatrix X := by
  obtain ⟨A, irr⟩ := exists_irreducible (ResidueField O) n
  obtain ⟨A, rfl⟩ : ∃ B, (residue O).mapMatrix B = A := residue_surjective.comp_left.comp_left A
  refine ⟨A, fun Q h zero one => ?_⟩
  obtain ⟨R, idem, a, b⟩ := exists_integral O h
  obtain ⟨i, j, u⟩ : ∃ i j, IsUnit ((R * A * (1 - R)) i j) := by
    by_contra! h
    have : (residue O).mapMatrix (R * A * (1 - R)) = 0 := Matrix.ext fun i j => (residue_eq_zero_iff _).2 (h i j)
    simp only [mul_one_sub, map_sub, map_mul, sub_eq_zero] at this
    obtain e | e := irr _ (by rw [← map_mul, idem]) this
    · obtain rfl : R = 0 := by simpa using eq_one_of_residue (.one_sub idem) (by rw [map_sub, e]; simp)
      simp [zero.symm] at a
    · simp [eq_one_of_residue idem e, one] at b
  refine ⟨(1 - R) * (single j i u.unit⁻¹.1 * R), ?_, ?_, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, trace_mul_cycle, ← mul_assoc, trace_mul_single]; simp
  · rw [map_mul, ← mul_assoc, map_sub, map_one, mul_one_sub, a, sub_self, zero_mul]
  · simp only [map_mul, mul_assoc, b]

variable (O K n) in
theorem exists_unipotent [Finite (ResidueField O)] : ∃ A : Matrix (Fin n) (Fin n) O, ∀ k, 0 < k → k < n → ∀ (g : GL (Fin n) K) y, ∃ s X,
    (g⁻¹ * unipotent k s * g).1 - 1 = X ∧ (g⁻¹ * unipotent k s * g)⁻¹.1 - 1 = -X ∧ ((algebraMap O K).mapMatrix A * X).trace = y ∧
      ∀ i j, ∃ x, X i j = y * algebraMap O K x := by
  refine (exists_elliptic n O K).imp fun A h k a b g y => ?_
  let D : Matrix (Fin n) (Fin n) K := diagonal fun i => if k ≤ i then 1 else 0
  obtain ⟨c, conj⟩ : ∃ c : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix _ _ K, ∀ X, c X = g⁻¹.1 * X * g.1 :=
    ⟨MulSemiringAction.toAlgEquiv _ _ (ConjAct.toConjAct g⁻¹), fun _ => rfl⟩
  obtain ⟨X, tr, left, right⟩ := h (c D) (by rw [← map_mul]; simp +contextual [D])
    (fun e => by simpa [D] using congr($((map_eq_zero_iff c c.injective).1 e) ⟨k, b⟩ ⟨k, b⟩))
    fun e => by simpa [D, a.ne'] using congr($((map_eq_one_iff c c.injective).1 e) ⟨0, a.trans b⟩ ⟨0, a.trans b⟩)
  obtain ⟨Z, e⟩ := c.surjective ((algebraMap O K).mapMatrix X)
  simp only [← e, ← map_mul, EmbeddingLike.map_eq_zero_iff, c.injective.eq_iff] at left right
  have block : (of fun i j : Fin n => if i < k ∧ k ≤ j then y * Z i j else 0) = y • Z := Matrix.ext fun i j => by
    have a := congr($left i j)
    have b := congr($right i j)
    simp [D] at a b ⊢; grind
  refine ⟨fun i j => y * Z i j, y • c Z, ?_, ?_, ?_, fun i j => ⟨X i j, by rw [e]; rfl⟩⟩
  · rw [Units.val_mul, Units.val_mul, ← conj, ← map_one c, ← map_sub, ← map_smul, ← block]; exact congrArg c (add_sub_cancel_left ..)
  · rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc, Units.val_mul, Units.val_mul, ← conj, ← map_one c, ← map_sub, ← map_smul,
      ← map_neg, ← block]
    exact congrArg c (sub_sub_cancel_left ..)
  · rw [mul_smul_comm, trace_smul, e, ← map_mul, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, tr]; simp

end RamanujanBound.Cusp.Spectrum
