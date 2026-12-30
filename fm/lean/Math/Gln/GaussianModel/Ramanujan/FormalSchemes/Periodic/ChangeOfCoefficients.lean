import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.Main

namespace RamanujanBound.Formal.Periodic
open TensorProduct Function Filter

def Tame {A : Type*} [Mul A] (F : A → A) : Prop := ∀ w a b, w = b * F w * a → ∃ x, F w * a * x * (b * F w) = F w

variable {R A B O K : Type} [Ring R] [Ring A] [Ring B] [CommRing O] [CommRing K] {p : ℕ} [Fact p.Prime]

theorem Tame.of_retract {F : A → A} {G : B → B} (h : Tame G) (φ : A →+* B) (u v : B) (c : ∀ z, φ (F z) = u * G (φ z) * v) (E : B → A)
    (one : E 1 = 1) (mul : ∀ a x b, E (φ a * x * φ b) = a * E x * b) : Tame F := fun w a b e => by
  obtain ⟨x, k⟩ := h (φ w) (v * φ a) (φ b * u) (by simpa only [map_mul, c, mul_assoc] using congrArg φ e)
  have : φ (F w * a) * x * φ (b * F w) = φ (F w) * 1 * φ 1 := by simpa [c, mul_assoc] using congrArg (u * · * v) k
  exact ⟨E x, by rw [← mul, this, mul, one]; simp⟩

theorem Tame.of_equiv {F : A → A} {G : B → B} (h : Tame G) (φ : A ≃+* B) (c : ∀ z, φ (F z) = G (φ z)) : Tame F :=
  h.of_retract (φ : A →+* B) 1 1 (by simpa) φ.symm (by simp) (by simp)

variable (R) in
noncomputable def lift (φ : A →+* B) : R ⊗[ℤ] A →+* R ⊗[ℤ] B := (Algebra.TensorProduct.map (.id ℤ R) φ.toIntAlgHom).toRingHom

@[simp] theorem lift_tmul (φ : A →+* B) (r : R) (a : A) : lift R φ (r ⊗ₜ a) = r ⊗ₜ φ a := rfl

theorem lift_frob [CharP O p] [CharP K p] (φ : O →+* K) (z : R ⊗[ℤ] O) : lift R φ (frob p R O z) = frob p R K (lift R φ z) := by
  induction z <;> simp_all

variable (R p) in
theorem lift_injective [CharP O p] [CharP K p] {φ : O →+* K} (h : Injective φ) : Injective (lift R φ) := by
  let := ZMod.algebra O p
  let := ZMod.algebra K p
  obtain ⟨g, e⟩ := (φ.toAddMonoidHom.toZModLinearMap p).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  have e : ∀ x, g (φ x) = x := LinearMap.congr_fun e
  exact LeftInverse.injective (g := g.toAddMonoidHom.toIntLinearMap.lTensor R) fun z => by induction z <;> simp [*]

variable (R) in
noncomputable def scalar : O →+* R ⊗[ℤ] O := Algebra.TensorProduct.includeRight.toRingHom

theorem scalar_apply (c : O) : scalar R c = 1 ⊗ₜ c := rfl

theorem lift_scalar (φ : O →+* K) (c : O) : lift R φ (scalar R c) = scalar R (φ c) := rfl

theorem commute_scalar (c : O) (z : R ⊗[ℤ] O) : Commute z (scalar R c) := by
  induction z with
  | tmul => simp [Commute, SemiconjBy, scalar_apply, mul_comm]
  | add _ _ a b => exact a.add_left b

theorem exists_denominator [IsDomain K] (φ : O →+* K) (h : ∀ f, ∃ c n, φ c ≠ 0 ∧ φ c * f = φ n) (z : R ⊗[ℤ] K) :
    ∃ c n, φ c ≠ 0 ∧ lift R φ n = scalar R (φ c) * z := by
  induction z with
  | tmul r f => obtain ⟨c, n, a, e⟩ := h f; exact ⟨c, r ⊗ₜ n, a, by simp [scalar_apply, e]⟩
  | add _ _ a b =>
    obtain ⟨⟨c, n, a, e⟩, c', n', a', e'⟩ := And.intro a b
    refine ⟨c * c', scalar R c' * n + scalar R c * n', by simp [a, a'], ?_⟩
    simp only [map_add, map_mul, lift_scalar, e, e', mul_add, ← mul_assoc, (commute_scalar (φ c) (scalar R (φ c'))).eq]

variable (n : Type) [Fintype n] [DecidableEq n]

theorem exists_matrix_equivs (Z : Type) [CommRing Z] [Algebra Z A] [Algebra Z B] :
    ∃ (e : Matrix n n A ⊗[Z] B ≃+* Matrix n n (A ⊗[Z] B)) (e' : A ⊗[Z] Matrix n n B ≃+* Matrix n n (A ⊗[Z] B)),
      (∀ M b i j, e (M ⊗ₜ b) i j = M i j ⊗ₜ b) ∧ ∀ a M i j, e' (a ⊗ₜ M) i j = a ⊗ₜ M i j :=
  ⟨(((Algebra.TensorProduct.congr (.refl (R := Z)) (Matrix.uniqueAlgEquiv (m := Unit)).symm).trans (Matrix.kroneckerTMulAlgEquiv n Unit Z Z A B)).trans
      (Matrix.reindexAlgEquiv Z _ (.prodPUnit n))).toRingEquiv,
    (((Algebra.TensorProduct.congr (Matrix.uniqueAlgEquiv (m := Unit) (R := Z)).symm .refl).trans (Matrix.kroneckerTMulAlgEquiv Unit n Z Z A B)).trans
      (Matrix.reindexAlgEquiv Z _ (.punitProd n))).toRingEquiv, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

variable (O) [CharP O p]

theorem exists_element [IsRankRing R] (hp : (p : R) = 0) : ∃ (S : Type) (_ : Ring S) (_ : IsRankRing S) (_ : (p : S) = 0)
    (e : Matrix n n (R ⊗[ℤ] O) ≃+* S ⊗[ℤ] O), ∀ w, e (w.map (frob p R O)) = frob p S O (e w) := by
  obtain ⟨e, -, h, -⟩ := exists_matrix_equivs (A := R) (B := O) n ℤ
  obtain ⟨S, _, r, z, e, f, h⟩ : ∃ (S : Type) (_ : Ring S) (_ : IsRankRing S) (_ : (p : S) = 0) (e : S ⊗[ℤ] O ≃+* Matrix n n (R ⊗[ℤ] O))
      (f : S → Matrix n n R), ∀ M b i j, e (M ⊗ₜ b) i j = f M i j ⊗ₜ b :=
    ⟨Matrix n n R, _, inferInstance, by rw [← map_natCast (Matrix.scalar n), hp, map_zero], e, id, h⟩
  refine ⟨S, _, r, z, e.symm, e.surjective.forall.2 fun w => ?_⟩
  rw [e.symm_apply_apply, e.symm_apply_eq]
  ext i j; induction w <;> simp_all

variable (R) in
theorem exists_matrix_right : ∃ e : R ⊗[ℤ] Matrix n n O ≃+* Matrix n n (R ⊗[ℤ] O), ∀ a M i j, e (a ⊗ₜ M) i j = a ⊗ₜ M i j :=
  let ⟨_, e, _, h⟩ := exists_matrix_equivs (A := R) (B := O) n ℤ; ⟨e, h⟩

theorem tame_of_separable (F K : Type) [Field F] [Field K] [CharP F p] [CharP K p] [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K]
    (h : ∀ (S : Type) [Ring S] [IsRankRing S], (p : S) = 0 → Tame (frob p S F)) [IsRankRing R] (hp : (p : R) = 0) : Tame (frob p R K) := by
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) F K) := ⟨_, ⟨Module.finBasis F K⟩⟩
  suffices ∃ (B : Type) (_ : Ring B) (G : B →+* B) (φ : K →+* B) (u v : B) (E : B →+ K), Tame (lift R G) ∧
      (∀ f, φ (f ^ p) = u * G (φ f) * v) ∧ E 1 = 1 ∧ ∀ a x b, E (φ a * x * φ b) = a * E x * b by
    obtain ⟨B, _, G, φ, u, v, E, t, c, one, mul⟩ := this
    refine t.of_retract (lift R φ) (1 ⊗ₜ u) (1 ⊗ₜ v) (fun z => ?_) (E.toIntLinearMap.lTensor R)
      (by simp [Algebra.TensorProduct.one_def, one]) fun a x b => ?_
    · induction z <;> simp [-map_pow, mul_add, add_mul, *]
    induction a with
    | add _ _ a b => simp only [map_add, add_mul, a, b]
    | tmul => induction x with
      | add _ _ a b => simp only [map_add, mul_add, add_mul, a, b]
      | tmul => induction b with
        | add _ _ a b => simp only [map_add, mul_add, a, b]
        | tmul => simp [mul]
  let b' := b.mapPowExpCharPowOfIsSeparable p 1
  have hb (i) : b' i = b i ^ p := by simp [b', Module.Basis.mapPowExpCharPowOfIsSeparable]
  have rep (f : K) : ⇑(b'.repr (f ^ p)) = fun i => b.repr f i ^ p := by
    conv_lhs => rw [← b.sum_repr f, sum_pow_char]
    simp only [smul_pow, ← hb, b'.repr_sum_self]
  obtain ⟨t, comm, one⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.1 (.of_isSeparable F K)
  let E (X : Module.End F K) (t : K ⊗[F] K) : K := LinearMap.mul' F K (X.lTensor K t)
  have left (X a t) : E (Algebra.lmul F K a * X) t = a * E X t := by induction t <;> simp_all [E, mul_add, mul_left_comm]
  have right (X a t) : E (X * Algebra.lmul F K a) t = E X t * a + E X ((1 ⊗ₜ a - a ⊗ₜ 1) * t) := by
    induction t with
    | tmul => simp [E, sub_mul]; ring
    | add _ _ a b => simp only [E, mul_add, map_add] at a b ⊢; rw [a, b]; ring
  have lin (a) : Matrix.toLinAlgEquiv b (Algebra.leftMulMatrix b a) = Algebra.lmul F K a := Matrix.toLin_toMatrix b b _
  refine ⟨Matrix (Fin n) (Fin n) F, inferInstance, (frobenius F p).mapMatrix, (Algebra.leftMulMatrix b).toRingHom, b.toMatrix b', b'.toMatrix b,
    .mk' (fun X => E (Matrix.toLinAlgEquiv b X) t) (by simp [E]), ?_, fun f => ?_, ?_, fun a x c => ?_⟩
  · obtain ⟨S, _, _, z, e, c⟩ := exists_element F (Fin n) hp
    obtain ⟨e', c'⟩ := exists_matrix_right R F (Fin n)
    have (B : Type) [Ring B] (G : B →+* B) (f : B → Matrix (Fin n) (Fin n) F) (e' : R ⊗[ℤ] B ≃+* Matrix (Fin n) (Fin n) (R ⊗[ℤ] F))
        (c' : ∀ a M i j, e' (a ⊗ₜ M) i j = a ⊗ₜ f M i j) (g : ∀ M i j, f (G M) i j = f M i j ^ p) : Tame (lift R G) :=
      ((h S z).of_equiv e c).of_equiv e' fun w => by
        ext i j
        induction w with
        | add _ _ a b => simp [a, b]
        | _ => simp [c', g]
    exact this _ _ id e' c' fun _ _ _ => rfl
  · refine (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b b' b b' _).symm.trans ?_
    congr 2; ext i j
    simp [-map_pow, LinearMap.toMatrix_apply, hb, ← mul_pow, rep, Algebra.leftMulMatrix_eq_repr_mul, frobenius_def]
  · simpa [E, Module.End.one_eq_id, ← Algebra.TensorProduct.lmul'_toLinearMap] using one
  · change E (Matrix.toLinAlgEquiv b (Algebra.leftMulMatrix b a * x * Algebra.leftMulMatrix b c)) t = a * E _ t * c
    rw [map_mul, map_mul, lin, lin, right, left, comm]; simp [E]

end RamanujanBound.Formal.Periodic
