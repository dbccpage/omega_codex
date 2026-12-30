import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.ShortHomomorphisms
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Basic

noncomputable section
namespace ShtukaTheory.Abelian.Order.Lifts
open Matrix Polynomial

variable {ℓ : ℕ} [Fact ℓ.Prime] {g g' : ℕ} {X : Family ℓ g} {Y : Family ℓ g'}

structure Models (X : Family ℓ g) (z : Fin X.m → ℂ) (f : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) (A : Pol (HomologyBasisIndex g)) : Prop where
  unit : IsUnit f
  complex (a) : X.period z (intMat ℝ f *ᵥ A.J *ᵥ a) = Complex.I • X.period z (intMat ℝ f *ᵥ a)
  length (a) : ‖X.period z (intMat ℝ f *ᵥ a)‖ ^ 2 = A.len a

theorem exists_equiv (X : Family ℓ g) (z) {f : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} (u : IsUnit f) :
    ∃ P : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin g), ∀ a, X.period z (intMat ℝ f *ᵥ a) = P a :=
  ⟨((intMat ℝ f).toLinearEquiv' (int_unit u).invertible).trans (X.period z), fun _ => rfl⟩

theorem ext_dot {ι : Type} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℝ} (h : ∀ a b, b ⬝ᵥ M *ᵥ a = a ⬝ᵥ N *ᵥ b) : Mᵀ = N := by
  ext i j; simpa using h (Pi.single i 1) (Pi.single j 1)

theorem exists_models (B : X.Basic) {z} (hz : X.IsPointOfBase z) {f} (u : IsUnit f) : ∃ A, Models X z f A := by
  obtain ⟨ψ, det, im⟩ := B.principal hz
  obtain ⟨P, hP⟩ := exists_equiv X z u
  obtain ⟨J, hJ⟩ : ∃ J : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℝ, ∀ a, P (J *ᵥ a) = Complex.I • P a :=
    ⟨LinearMap.toMatrix' (P.symm.toLinearMap ∘ₗ (Complex.I • P.toLinearMap)), fun a => by simp⟩
  have form (a b) : a ⬝ᵥ intMat ℝ (-(fᵀ * ψ * f)) *ᵥ b = -(inner ℂ (P a) (P b)).im := by
    rw [← hP, ← hP, im, mulVec_mulVec, Pol.dot_eq, int_neg, int_mul, int_mul, neg_mulVec, dotProduct_neg, mul_assoc]; rfl
  have re (a b) : (J *ᵥ a) ⬝ᵥ intMat ℝ (-(fᵀ * ψ * f)) *ᵥ b = (inner ℂ (P a) (P b)).re := by
    rw [form, hJ, inner_smul_left]; simp
  have sq (a) : (inner ℂ (P a) (P a)).re = ‖P a‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  refine ⟨⟨-(fᵀ * ψ * f), J, ?_, int_inj (R := ℝ) (ext_dot fun a b => ?_), .of_dotProduct_mulVec_pos ?_ fun a ha => ?_⟩,
    u, by simpa only [hP] using hJ, fun a => by rw [hP, ← sq, ← re]; rfl⟩
  · rw [← isUnit_iff_isUnit_det]
    exact ((((isUnit_transpose f).2 u).mul ((isUnit_iff_isUnit_det ψ).2 (det ▸ isUnit_one))).mul u).neg
  · refine (form b a).trans ?_
    rw [int_neg, neg_mulVec, dotProduct_neg, form, ← inner_conj_symm, Complex.conj_im]
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact ext_dot fun a b => by rw [← Pol.dot_eq, ← Pol.dot_eq, re, re, ← inner_conj_symm, Complex.conj_re]
  · rw [star_trivial, ← Pol.dot_eq, re, sq]
    exact pow_pos (norm_pos_iff.2 (P.map_ne_zero_iff.2 ha)) 2

theorem models_lift {h c₀} {w : Weil h c₀} {D : DeligneModule g w.p w.P w.j} {v e x f} (L : X.IsLift D v e x f) :
    Models X (e ∘ x) f (pol D) := ⟨L.unit, L.similar.complex, fun a => (L.similar.length a).trans (one_mul _)⟩

variable {A : Pol (HomologyBasisIndex g)} {B : Pol (HomologyBasisIndex g')} {x : Fin X.m → Qbar} {y : Fin Y.m → Qbar} {e : Qbar →+* ℂ}
  {f : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} {f' : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g') ℤ}

theorem Models.isHomAt (a : Models X (e ∘ x) f A) (b : Models Y (e ∘ y) f' B) {u₀ u} (h : A.Hom B (intMat ℝ u₀))
    (eq : u * (X.betti x e * intMat ℤ_[ℓ] f) = Y.betti y e * intMat ℤ_[ℓ] f' * intMat ℤ_[ℓ] u₀) :
    X.IsHomAt Y x y e ‖A.intMatrixToEuclidean B u₀‖ u := by
  obtain ⟨P, hP⟩ := exists_equiv X (e ∘ x) a.unit
  obtain ⟨Q, hQ⟩ := exists_equiv Y (e ∘ y) b.unit
  obtain ⟨k, hk⟩ := a.unit.exists_right_inv
  let L := Q.toLinearMap ∘ₗ toLin' (intMat ℝ u₀) ∘ₗ P.symm.toLinearMap
  have hL (t) : L (P t) = Q (intMat ℝ u₀ *ᵥ t) := by simp [L]
  have hI (t) : L (Complex.I • t) = Complex.I • L t := by
    obtain ⟨t, rfl⟩ := P.surjective t
    rw [hL, ← hP, ← a.complex, hP, hL, ← hQ, ← hQ, ← b.complex, mulVec_mulVec t, ← h, ← mulVec_mulVec]
  let L' : EuclideanSpace ℂ (Fin g) →ₗ[ℂ] EuclideanSpace ℂ (Fin g') := ⟨⟨L, map_add L⟩, fun c t => by
    rw [← Complex.re_add_im c]
    simp only [add_smul, mul_smul, Complex.coe_smul, L.map_add, L.map_smul, hI, RingHom.id_apply]⟩
  refine ⟨f' * u₀ * k, L'.toContinuousLinearMap, ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun t => ?_,
    fun t => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := P.surjective t
    refine le_of_sq_le_sq (a := ‖L (P t)‖) ?_ (by positivity)
    rw [hL, ← hP, ← hQ, mul_pow, a.length, b.length]
    exact A.len_le B _ _
  · have := hL (intMat ℝ k *ᵥ t)
    simp only [← hP, ← hQ, mulVec_mulVec, ← int_mul, hk, int_one, one_mulVec, ← Matrix.mul_assoc] at this
    exact this
  · simp only [int_mul, ← Matrix.mul_assoc, ← eq]
    rw [Matrix.mul_assoc _ (intMat _ f), ← int_mul, hk, int_one, Matrix.mul_one]

theorem Models.of_isHomAt (a : Models X (e ∘ x) f A) (b : Models Y (e ∘ y) f' B) {c u} (h : X.IsHomAt Y x y e c u) :
    ∃ u₀, A.Hom B (intMat ℝ u₀) ∧ ‖A.intMatrixToEuclidean B u₀‖ ^ 2 ≤ Fintype.card (HomologyBasisIndex g) * c ^ 2 ∧
      u * (X.betti x e * intMat ℤ_[ℓ] f) = Y.betti y e * intMat ℤ_[ℓ] f' * intMat ℤ_[ℓ] u₀ := by
  obtain ⟨t, L, le, hL, eq⟩ := h
  obtain ⟨k, hk⟩ := b.unit.exists_right_inv
  have key : f' * (k * (t * f)) = t * f := by rw [← Matrix.mul_assoc, hk, Matrix.one_mul]
  have per (s) : Y.period (e ∘ y) (intMat ℝ f' *ᵥ intMat ℝ (k * (t * f)) *ᵥ s) = L (X.period (e ∘ x) (intMat ℝ f *ᵥ s)) := by
    rw [mulVec_mulVec, ← int_mul, key, int_mul, ← mulVec_mulVec, ← hL]
  refine ⟨k * (t * f), ext_iff_mulVec.2 fun s => mulVec_injective_of_isUnit (int_unit b.unit) ((Y.period (e ∘ y)).injective ?_),
    Pol.norm_sq_le (f := intMat ℝ _) fun s => ?_, ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, b.complex, per, per, a.complex, map_smul]
  · rw [← a.length, ← b.length, per, ← mul_pow]
    gcongr
    exact L.le_of_opNorm_le le _
  · rw [← Matrix.mul_assoc, eq, Matrix.mul_assoc, Matrix.mul_assoc, ← int_mul, ← int_mul, key]

def InR (F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) (s : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : Prop :=
  PadicInt.Coe.ringHom.mapMatrix s ∈ Algebra.adjoin ℚ_[ℓ] {intMat ℚ_[ℓ] F}

theorem map_int {R S : Type} [Ring R] [Ring S] (φ : R →+* S) (F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) :
    φ.mapMatrix (intMat R F) = intMat S F := by ext; simp

theorem coe_inj : Function.Injective ((PadicInt.Coe.ringHom (p := ℓ)).mapMatrix (m := HomologyBasisIndex g)) :=
  Matrix.map_injective Subtype.val_injective

theorem InR.commute {F} {s t : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]} (h : InR F s) (c : Commute t (intMat ℤ_[ℓ] F)) : Commute t s :=
  .of_map coe_inj (Algebra.commute_of_mem_adjoin_singleton_of_commute h (by simpa only [map_int] using c.map (PadicInt.Coe.ringHom (p := ℓ)).mapMatrix))

theorem InR.commute' {F} {s t : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]} (h : InR F s) (k : InR F t) : Commute t s :=
  h.commute (k.commute rfl).symm

theorem map_mem_adjoin {K L : Type} [Field K] [Field L] (φ : K →+ L) {F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} {a}
    (h : a ∈ Algebra.adjoin K {intMat K F}) : a.map φ ∈ Algebra.adjoin L {intMat L F} := by
  obtain ⟨q, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ h
  rw [aeval_eq_sum_range, ← φ.mapMatrix_apply, map_sum]
  refine sum_mem fun k _ => ?_
  convert Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton L (intMat L F)) k) (φ (q.coeff k)) using 1
  rw [← int_pow, ← int_pow]
  ext
  simp only [AddMonoidHom.mapMatrix_apply, map_apply, Matrix.smul_apply, smul_eq_mul, ← zsmul_eq_mul', map_zsmul]

theorem rat_mem {F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} {a} (h : (Rat.castHom ℝ).mapMatrix a ∈ Algebra.adjoin ℝ {intMat ℝ F}) :
    (Rat.castHom ℚ_[ℓ]).mapMatrix a ∈ Algebra.adjoin ℚ_[ℓ] {intMat ℚ_[ℓ] F} := by
  obtain ⟨π, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  convert map_mem_adjoin ((Rat.castHom ℚ_[ℓ]).toAddMonoidHom.comp π.toAddMonoidHom) h using 1
  ext i j
  exact congrArg Rat.cast (LinearMap.congr_fun e (a i j)).symm

theorem exists_factors {p P j} {D : DeligneModule g p P j} {v σ} (hg : 0 < g) (Ba : X.Basic) (hp : 0 < p)
    (L : X.IsLift D v e x f) (plain : Plain P σ) :
    ∃ a a' s s' : (HomologyBasisIndex g × HomologyBasisIndex g) × HomologyBasisIndex g × HomologyBasisIndex g → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ], ∑ k, s k * s' k = 1 ∧ ∑ k, a' k * a k = 1 ∧
      ∑ k, a k * a' k = 1 ∧ ∀ k, InR D.F (s k) ∧ InR D.F (s' k) ∧
      X.IsHomAt X (σ ∘ x) x e (factorBound (Fintype.card (HomologyBasisIndex g)) p) (a' k) ∧
      a' k * (X.gal σ x * (X.betti x e * intMat ℤ_[ℓ] f)) = X.betti x e * intMat ℤ_[ℓ] f * s k ∧
      X.IsHomAt X x (σ ∘ x) e (factorBound (Fintype.card (HomologyBasisIndex g)) p) (a k) ∧
      a k * (X.betti x e * intMat ℤ_[ℓ] f) = X.gal σ x * (X.betti x e * intMat ℤ_[ℓ] f) * s' k := by
  have : Nonempty (HomologyBasisIndex g) := ⟨.inl ⟨0, hg⟩⟩
  obtain ⟨A, mA⟩ := exists_models Ba (L.on.map e) L.unit
  obtain ⟨B, mB⟩ := exists_models Ba ((L.on.gal σ).map e) isUnit_one
  obtain ⟨θ, c, I, I', q, unit, sim, hI, hI', prod, tate⟩ := L.conjugate σ plain
  have ud := (isUnit_iff_isUnit_det θ).1 unit
  let r := (Rat.castHom ℝ).mapMatrix (m := HomologyBasisIndex g)
  have hJ : A.J = aeval (intMat ℝ D.F) j := ext_iff_mulVec.2 fun a =>
    mulVec_injective_of_isUnit (int_unit L.unit) ((X.period _).injective ((mA.complex a).trans (L.similar.complex a).symm))
  have len (a) : A.len a = (aeval (intMat ℝ D.F) j *ᵥ a) ⬝ᵥ intMat ℝ D.ψ *ᵥ a := by
    rw [← mA.length, L.similar.length, one_mul]
  have hF : A.Hom A (intMat ℝ D.F) := by rw [Pol.Hom, hJ]; exact aeval_semiconj rfl _
  have hθ : A.Hom B (r θ) := ext_iff_mulVec.2 fun a => (X.period (e ∘ σ ∘ x)).injective (by
    have := mB.complex (r θ *ᵥ a)
    simp only [int_one, one_mulVec] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec, this, hJ]
    exact (sim.complex a).symm)
  obtain ⟨a, a', sum, H⟩ := A.exists_factors B (p := p) (c := c) (θ' := r θ⁻¹) (by exact_mod_cast hp) hF
    (hF.similar fun a => by
      rw [len, len, mulVec_mulVec, aeval_semiconj rfl, ← mulVec_mulVec, mulVec_mulVec a (intMat ℝ D.ψ), Pol.dot_eq,
        ← int_transpose, ← int_mul, ← int_mul, ← mul_assoc, D.similitude, int_nsmul, smul_mulVec, dotProduct_smul, nsmul_eq_mul])
    hθ (hθ.similar fun a => by rw [← mB.length, int_one, one_mulVec, len]; exact sim.length a)
    (by rw [← map_mul, mul_nonsing_inv _ ud, map_one]) fun Q hQ => by
      rw [← map_one r]
      refine Submodule.mul_induction_on (C := fun x => r x ∈ Q) (prod ▸ Subalgebra.one_mem _ : 1 ∈ I * I')
        (fun a ha a' ha' => ?_) fun _ _ a b => map_add r _ _ ▸ Q.add_mem a b
      obtain ⟨m, u, e⟩ := hI a ha
      obtain ⟨m', u', e'⟩ := hI' a' ha'
      rw [map_mul]
      exact hQ (r a) (map_mem_adjoin (Rat.castHom ℝ).toAddMonoidHom m) (r a') (map_mem_adjoin (Rat.castHom ℝ).toAddMonoidHom m')
        u u' (by rw [← map_mul, e, map_int]) (by rw [← map_mul, e', map_int])
  obtain ⟨T, hT⟩ := (Ba.isUnit_betti L.on e).mul (int_unit L.unit)
  obtain ⟨T', hT'⟩ := Ba.isUnit_betti (L.on.gal σ) e
  obtain ⟨S, hS⟩ := T'⁻¹.isUnit.mul ((Ba.isUnit_gal L.on σ).mul T.isUnit)
  have gal : X.gal σ x * T = T' * S := by rw [hS, Units.mul_inv_cancel_left]
  let k := (PadicInt.Coe.ringHom (p := ℓ)).mapMatrix (m := HomologyBasisIndex g)
  let l := (Rat.castHom ℚ_[ℓ]).mapMatrix (m := HomologyBasisIndex g)
  let R := Algebra.adjoin ℚ_[ℓ] {intMat ℚ_[ℓ] D.F}
  have qR : aeval (intMat ℚ_[ℓ] D.F) q ∈ R := aeval_mem_adjoin_singleton _ _
  have kS : k S = l θ * aeval (intMat ℚ_[ℓ] D.F) q := (T'.isUnit.map k).mul_left_cancel (by
    rw [← map_mul, ← gal, hT, hT', ← mul_assoc, ← mul_assoc]; exact tate)
  have inv : k S⁻¹.val * l θ * aeval (intMat ℚ_[ℓ] D.F) q = 1 := by rw [mul_assoc, ← kS, ← map_mul, S.inv_mul, map_one]
  have iR : k S⁻¹.val * l θ ∈ R := by
    obtain ⟨y, e⟩ := LinearMap.surjective_of_injective (f := LinearMap.mulLeft ℚ_[ℓ] (⟨_, qR⟩ : R)) (fun x y e =>
      Subtype.ext ((IsUnit.of_mul_eq_one_right _ inv).mul_left_cancel (congrArg Subtype.val e))) 1
    exact left_inv_eq_right_inv inv (congrArg Subtype.val e) ▸ y.2
  have s1 (n) : InR D.F (intMat ℤ_[ℓ] (a' n) * S.val) := by
    have := R.mul_mem (rat_mem (a := intMat ℚ (a' n) * θ) (by rw [map_mul, map_int]; exact (H n).2.1)) qR
    rwa [map_mul, map_int, mul_assoc, ← kS, ← map_int PadicInt.Coe.ringHom (a' n), ← map_mul] at this
  have s2 (n) : InR D.F (S⁻¹.val * intMat ℤ_[ℓ] (a n)) := by
    have := R.mul_mem iR (rat_mem (a := θ⁻¹ * intMat ℚ (a n)) (by rw [map_mul, map_int]; exact (H n).1.1))
    rwa [mul_assoc, ← map_mul, mul_nonsing_inv_cancel_left _ _ ud, map_int, ← map_int PadicInt.Coe.ringHom (a n), ← map_mul] at this
  have one : ∑ n, intMat ℤ_[ℓ] (a' n) * intMat ℤ_[ℓ] (a n) = 1 := by simp only [← int_mul, ← int_sum, sum, int_one]
  have one' : ∑ n, intMat ℤ_[ℓ] (a' n) * S.val * (S⁻¹.val * intMat ℤ_[ℓ] (a n)) = 1 := by
    simpa only [mul_assoc, Units.mul_inv_cancel_left] using one
  have one'' : ∑ n, intMat ℤ_[ℓ] (a n) * intMat ℤ_[ℓ] (a' n) = 1 := by
    simp only [fun n => ((s2 n).commute' (s1 n)).eq] at one'
    simpa only [Finset.mul_sum, Finset.sum_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using
      congrArg (S.val * · * S⁻¹.val) one'
  refine ⟨fun n => T' * intMat ℤ_[ℓ] (a n) * T⁻¹.val, fun n => T * intMat ℤ_[ℓ] (a' n) * T'⁻¹.val, _, _, one', ?_, ?_, fun n =>
    ⟨s1 n, s2 n, (mB.isHomAt mA (H n).2.2.1 ?_).mono (H n).2.2.2, ?_, (mA.isHomAt mB (H n).1.2.1 ?_).mono (H n).1.2.2, ?_⟩⟩
  · simpa only [Finset.mul_sum, Finset.sum_mul, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, mul_one] using
      congrArg (T.val * · * T⁻¹.val) one
  · simpa only [Finset.mul_sum, Finset.sum_mul, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, mul_one] using
      congrArg (T'.val * · * T'⁻¹.val) one''
  all_goals
    simp only [← hT, ← hT', gal, int_one, mul_one]
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left, Units.inv_mul, mul_one]

end ShtukaTheory.Abelian.Order.Lifts
