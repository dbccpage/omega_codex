import Mathlib
import Gln.Reciprocity.RegularWeight.Families.Monodromy.Statement
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.DiagonalHypersurfaceVanishing
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.TransportToPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.CommonPrime
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.PadicRootsOfUnity
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.WildInertia
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
section

open Matrix
open scoped Classical
noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation.AlternatingMatrixDeterminant

theorem alt_det {F : Type} [Field F] (h2 : (2 : F) = 0) (n : ℕ) (hn : Odd n)
    (J : Matrix (Fin n) (Fin n) F) (hs : Jᵀ = J) (hd : ∀ i, J i i = 0) : J.det = 0 := by
  let K : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) := Matrix.of fun i j =>
    if i < j then MvPolynomial.X (i, j) else if j < i then -MvPolynomial.X (j, i) else 0
  have hK : Kᵀ = -K := by
    ext i j
    simp only [K, transpose_apply, of_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.2 h.le]
    · subst h; simp
    · simp [h, not_lt.2 h.le]
  have h1 : K.det = -K.det := by
    have := congrArg Matrix.det hK
    rwa [det_transpose, det_neg, Fintype.card_fin, hn.neg_one_pow, neg_one_mul] at this
  have h0 : K.det = 0 := by
    have h3 : (2 : MvPolynomial (Fin n × Fin n) ℤ) * K.det = 0 := by
      rw [two_mul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h two_ne_zero
    · exact h
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom F) (fun p : Fin n × Fin n => J p.1 p.2)
  have hneg : ∀ a : F, -a = a := by
    intro a; rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
  have hJ : φ.mapMatrix K = J := by
    ext i j
    simp only [RingHom.mapMatrix_apply, map_apply, K, of_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp [h, φ]
    · subst h; simp [hd]
    · have := congrFun (congrFun hs i) j
      simp only [transpose_apply] at this
      simp [h, not_lt.2 h.le, φ, hneg, this]
  rw [← hJ, ← RingHom.map_det, h0, map_zero]

end DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation.AlternatingMatrixDeterminant
end
end
section

open Matrix
open scoped Classical
noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation.MatrixBilinearFormNondegenerate

variable {F : Type} [Field F] {n : ℕ}

def matrixBilinearForm (J : Matrix (Fin n) (Fin n) F) : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F := Matrix.toLinearMap₂' F J

theorem matrixBilinearForm_apply (J : Matrix (Fin n) (Fin n) F) (x y : Fin n → F) : matrixBilinearForm J x y = x ⬝ᵥ (J *ᵥ y) :=
  by simp [matrixBilinearForm, Matrix.toLinearMap₂'_apply']

theorem matrixBilinearForm_symm {J : Matrix (Fin n) (Fin n) F} (hs : Jᵀ = J) (x y : Fin n → F) :
    matrixBilinearForm J x y = matrixBilinearForm J y x := by
  rw [matrixBilinearForm_apply, matrixBilinearForm_apply, dotProduct_comm, ← vecMul_transpose, hs, dotProduct_mulVec]

def Orth (J : Matrix (Fin n) (Fin n) F) (k : ℕ) (v : ℕ → Fin n → F) : Prop :=
  ∀ i < k, ∀ j < k, matrixBilinearForm J (v i) (v j) = if i = j then 1 else 0

theorem orth_mono {J : Matrix (Fin n) (Fin n) F} {k : ℕ} {v : ℕ → Fin n → F} (h : Orth J (k + 1) v) :
    Orth J k v := fun i hi j hj => h i (by omega) j (by omega)

theorem orth_ext {J : Matrix (Fin n) (Fin n) F} (hs : Jᵀ = J) {k : ℕ} {v : ℕ → Fin n → F} {x : Fin n → F}
    (h : Orth J k v) (hx : ∀ i < k, matrixBilinearForm J (v i) x = 0) (hxx : matrixBilinearForm J x x = 1) :
    Orth J (k + 1) (Function.update v k x) := by
  intro i hi j hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · rw [Function.update_of_ne hi.ne, Function.update_of_ne hj.ne]; exact h i hi j hj
  · rw [Function.update_of_ne hi.ne, Function.update_self, hx i hi, if_neg hi.ne]
  · rw [Function.update_of_ne hj.ne, Function.update_self, matrixBilinearForm_symm hs, hx j hj, if_neg hj.ne']
  · rw [Function.update_self, hxx, if_pos rfl]

theorem kernel_vec (J : Matrix (Fin n) (Fin n) F) {k : ℕ} (hk : k < n) (v : ℕ → Fin n → F) :
    ∃ w : Fin n → F, w ≠ 0 ∧ ∀ i < k, matrixBilinearForm J (v i) w = 0 := by
  let M : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => if i.val < k then (v i.val ᵥ* J) j else 0
  have hM : M.det = 0 := det_eq_zero_of_row_eq_zero ⟨k, hk⟩ (fun j => by simp [M])
  obtain ⟨w, hw, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hM
  refine ⟨w, hw, fun i hi => ?_⟩
  have := congrFun hMw ⟨i, by omega⟩
  rw [matrixBilinearForm_apply, dotProduct_mulVec]
  simpa [M, mulVec, hi] using this

theorem nondeg {J : Matrix (Fin n) (Fin n) F} (hd : J.det ≠ 0) {w : Fin n → F} (hw : w ≠ 0) :
    ∃ y, matrixBilinearForm J w y ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  apply hd
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨w, hw, ?_⟩
  ext j
  have := h (Pi.single j 1)
  rw [matrixBilinearForm_apply, dotProduct_mulVec] at this
  simpa using this

end DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation.MatrixBilinearFormNondegenerate
end
end
section

open Matrix
open scoped Classical
noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation.OrthonormalBasisExtension
open DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation.MatrixBilinearFormNondegenerate

variable {F : Type} [Field F] {n : ℕ}

theorem proj_vec {J : Matrix (Fin n) (Fin n) F} (hs : Jᵀ = J) {k : ℕ} {v : ℕ → Fin n → F} (h : Orth J k v)
    (y : Fin n → F) : ∃ y', (∀ i < k, matrixBilinearForm J (v i) y' = 0) ∧
      ∀ w, (∀ i < k, matrixBilinearForm J (v i) w = 0) → matrixBilinearForm J w y' = matrixBilinearForm J w y := by
  refine ⟨y - ∑ i ∈ Finset.range k, matrixBilinearForm J (v i) y • v i, fun j hj => ?_, fun w hw => ?_⟩
  · rw [map_sub, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [Finset.sum_congr rfl (fun i hi => by rw [h j hj i (Finset.mem_range.1 hi)])]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hj), sub_self]
  · rw [map_sub, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [Finset.sum_eq_zero (fun i hi => by rw [matrixBilinearForm_symm hs w, hw i (Finset.mem_range.1 hi), mul_zero]),
      sub_zero]

theorem scale_vec {J : Matrix (Fin n) (Fin n) F} (hsq : ∀ x : F, ∃ y, y * y = x) {x : Fin n → F}
    (hx : matrixBilinearForm J x x ≠ 0) : ∃ c : F, matrixBilinearForm J (c • x) (c • x) = 1 := by
  obtain ⟨s, hs⟩ := hsq (matrixBilinearForm J x x)
  have hs0 : s ≠ 0 := by rintro rfl; exact hx (by rw [← hs, zero_mul])
  refine ⟨s⁻¹, ?_⟩
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← hs]; field_simp

theorem ext_one {J : Matrix (Fin n) (Fin n) F} (hs : Jᵀ = J) (hsq : ∀ x : F, ∃ y, y * y = x) {k : ℕ}
    {v : ℕ → Fin n → F} (h : Orth J k v) {x : Fin n → F} (hx : ∀ i < k, matrixBilinearForm J (v i) x = 0)
    (hxx : matrixBilinearForm J x x ≠ 0) : ∃ v', Orth J (k + 1) v' := by
  obtain ⟨c, hc⟩ := scale_vec hsq hxx
  exact ⟨_, orth_ext hs h (fun i hi => by rw [map_smul, hx i hi, smul_zero]) hc⟩

end DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation.OrthonormalBasisExtension
end
end
section

open Matrix
open scoped Classical
noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation.CharTwoSymmetricOddForm
open DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation.MatrixBilinearFormNondegenerate DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation.OrthonormalBasisExtension

variable {F : Type} [Field F] {n : ℕ}

theorem step {J : Matrix (Fin n) (Fin n) F} (h2 : (2 : F) = 0) (hsq : ∀ x : F, ∃ y, y * y = x) (hs : Jᵀ = J)
    (hd : J.det ≠ 0) {m : ℕ} (hm : m + 1 < n) {v : ℕ → Fin n → F} (h : Orth J (m + 1) v) :
    ∃ v', Orth J (m + 2) v' := by
  obtain ⟨w, hw0, hw⟩ := kernel_vec J hm v
  obtain ⟨y, hy⟩ := nondeg hd hw0
  obtain ⟨z, hz, hwz⟩ := proj_vec hs h y
  have hwz' : matrixBilinearForm J w z ≠ 0 := by rw [hwz w hw]; exact hy
  by_cases ha : matrixBilinearForm J w w ≠ 0
  · exact ext_one hs hsq h hw ha
  by_cases hb : matrixBilinearForm J z z ≠ 0
  · exact ext_one hs hsq h hz hb
  rw [not_not] at ha hb
  set c := matrixBilinearForm J w z
  let w2 := c⁻¹ • z
  have e1 : matrixBilinearForm J w w2 = 1 := by simp [w2, c, hwz']
  have e2 : matrixBilinearForm J w2 w2 = 0 := by simp [w2, hb]
  have e3 : ∀ i < m + 1, matrixBilinearForm J (v i) w2 = 0 := fun i hi => by simp [w2, hz i hi]
  let p := v m
  have hpp : matrixBilinearForm J p p = 1 := by rw [h m (by omega) m (by omega), if_pos rfl]
  have hpw : matrixBilinearForm J p w = 0 := hw m (by omega)
  have hwp : matrixBilinearForm J w p = 0 := by rw [matrixBilinearForm_symm hs, hpw]
  have hpw2 : matrixBilinearForm J p w2 = 0 := e3 m (by omega)
  have hw2p : matrixBilinearForm J w2 p = 0 := by rw [matrixBilinearForm_symm hs, hpw2]
  have o1 : Orth J (m + 1) (Function.update v m (p + w)) := by
    refine orth_ext hs (orth_mono h) (fun i hi => ?_) ?_
    · rw [map_add, h i (by omega) m (by omega), if_neg hi.ne, hw i (by omega), add_zero]
    · simp only [map_add, LinearMap.add_apply, hpp, hpw, hwp, ha, add_zero]
  show ∃ v', Orth J (m + 1 + 1) v'
  refine ⟨Function.update (Function.update v m (p + w)) (m + 1) (p + w2), orth_ext hs o1 (fun i hi => ?_) ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [Function.update_of_ne hi.ne, map_add, h i (by omega) m (by omega), if_neg hi.ne, e3 i (by omega),
        add_zero]
    · rw [Function.update_self]
      simp only [map_add, LinearMap.add_apply, hpp, hpw2, hwp, e1, add_zero, zero_add]
      rw [one_add_one_eq_two, h2]
  · simp only [map_add, LinearMap.add_apply, hpp, hpw2, hw2p, e2, add_zero]

theorem base {J : Matrix (Fin n) (Fin n) F} (h2 : (2 : F) = 0) (hsq : ∀ x : F, ∃ y, y * y = x) (hs : Jᵀ = J)
    (hd : J.det ≠ 0) (hn : Odd n) : ∃ v, Orth J 1 v := by
  have : ∃ i, J i i ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hd (AlternatingMatrixDeterminant.alt_det h2 n hn J hs hc)
  obtain ⟨i, hi⟩ := this
  have hx : matrixBilinearForm J (Pi.single i 1) (Pi.single i 1) ≠ 0 := by
    rw [matrixBilinearForm_apply]; simpa [mulVec, dotProduct, Pi.single_apply] using hi
  exact ext_one hs hsq (k := 0) (v := fun _ => 0) (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _)) hx

theorem sym_odd (h2 : (2 : F) = 0) (hsq : ∀ x : F, ∃ y, y * y = x) (hn : Odd n)
    (J : Matrix (Fin n) (Fin n) F) (hs : Jᵀ = J) (hd : J.det ≠ 0) : ∃ A : Matrix (Fin n) (Fin n) F,
      A * J * Aᵀ = 1 := by
  have key : ∀ k, k + 1 ≤ n → ∃ v, Orth J (k + 1) v := by
    intro k
    induction k with
    | zero => intro _; exact base h2 hsq hs hd hn
    | succ m ih =>
      intro hm
      obtain ⟨v, hv⟩ := ih (by omega)
      exact step h2 hsq hs hd (by omega) hv
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by obtain ⟨r, hr⟩ := hn; omega⟩
  obtain ⟨v, hv⟩ := key k le_rfl
  refine ⟨Matrix.of fun i : Fin (k + 1) => v i.val, ?_⟩
  ext i j
  rw [mul_mul_apply, transpose_transpose, one_apply]
  have := hv i.val i.isLt j.val j.isLt
  rw [matrixBilinearForm_apply] at this
  show v i.val ⬝ᵥ J *ᵥ v j.val = _
  rw [this]
  by_cases hij : i = j
  · simp [hij]
  · rw [if_neg hij, if_neg (fun e => hij (Fin.ext e))]

end DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation.CharTwoSymmetricOddForm
end
end
section

open Matrix
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation
namespace CharTwoFixedField

def fixF (f : ℕ) : Subfield (kl 2) where
  carrier := {x | x ^ (2 ^ f) = x}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [add_pow_char_pow, ha, hb]
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_pow, ha, hb]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [CharTwo.neg_eq, ha]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [inv_pow, ha]

theorem sq_fix (f : ℕ) (hf : 0 < f) (x : fixF f) : ∃ y : fixF f, y * y = x := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hx : (x : kl 2) ^ (2 ^ (g + 1)) = x := x.2
  refine ⟨⟨(x : kl 2) ^ (2 ^ g), ?_⟩, ?_⟩
  · show ((x : kl 2) ^ (2 ^ g)) ^ (2 ^ (g + 1)) = (x : kl 2) ^ (2 ^ g)
    rw [← pow_mul, mul_comm, pow_mul, hx]
  · apply Subtype.ext
    show (x : kl 2) ^ (2 ^ g) * (x : kl 2) ^ (2 ^ g) = x
    rw [← pow_add, ← two_mul, ← pow_succ', hx]

theorem two_fix (f : ℕ) : (2 : fixF f) = 0 := by
  apply Subtype.ext
  simp [CharTwo.two_eq_zero]

end CharTwoFixedField

open CharTwoFixedField in
theorem symOdd2_holds : SymOdd2 := by
  intro n f J hn hf hJ hs hd
  let S := fixF f
  let J' : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => ⟨J i j, hJ i j⟩
  have hmap : S.subtype.mapMatrix J' = J := by ext; rfl
  have hs' : J'ᵀ = J' := by
    ext i j; exact congrFun (congrFun hs i) j
  have hd' : J'.det ≠ 0 := by
    intro h0; apply hd; rw [← hmap, ← RingHom.map_det, h0, map_zero]
  obtain ⟨A', hA'⟩ := CharTwoSymmetricOddForm.sym_odd (two_fix f) (sq_fix f hf) hn J' hs' hd'
  refine ⟨S.subtype.mapMatrix A', fun i j => (A' i j).2, ?_⟩
  have := congrArg S.subtype.mapMatrix hA'
  rw [map_mul, map_mul, map_one, hmap] at this
  rw [← this]
  congr 1

end DeRhamReciprocity.MonodromyResidualImage.FiniteGaloisQuotientRepresentation

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.HeckeCharacterEvaluation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R DworkFamily.M

def HeckeCharacterUnitValue : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (N s e : ℕ),
  0 < N → ¬ p ∣ N → 2 ≤ s → e.Prime → e ∣ N → e ≠ 2 →
  ∃ (P : Ideal Zb) (φ : G) (z : kl p), P.IsMaximal ∧ (p : Zb) ∉ P ∧ (N : Zb) ∉ P ∧
    IsFrob (AutomorphyLiftingStatement.cyc N) P φ ∧ z ^ e = 1 ∧ z ≠ 1 ∧
    ∀ a : Fin s → ZMod N, DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.Adm a →
      (DworkFamily.M.rs p (j (fermatJacobiTwistedCount N s a P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))) = z ^ (DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.phi N e s a).val ∨
       DworkFamily.M.rs p (j (fermatJacobiTwistedCount N s a P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))) = - z ^ (DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.phi N e s a).val)

def TwistingHeckeOfUnitValue : Prop := HeckeCharacterUnitValue → DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.HeckeCharacterCongruentPhi

end DeRhamReciprocity.MonodromyResidualImage.HeckeCharacterEvaluation
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R DworkFamily.M

def Cos (N p c : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun t => Nat.Coprime t N ∧ ∃ k : ℕ, (t : ZMod N) = c * p ^ k)

def CosSum (N e s p : ℕ) (a : Fin s → ZMod N) (c : ℕ) : ZMod e :=
  ∑ t ∈ Cos N p c, (DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.wt N s a (t : ZMod N) : ZMod e) * (t : ZMod e)⁻¹

def UnitEval : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (N e : ℕ) (ζ : Qb),
  0 < N → ¬ p ∣ N → e ∣ N → ζ ^ e = 1 → ∀ c : ℕ, c.Coprime N → ∃ w ∈ Gal (AutomorphyLiftingStatement.cyc N),
    ∀ (s : ℕ) (a : Fin s → ZMod N), 2 ≤ s → DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.Adm a →
      ((J.th N s a w : Ol p) : Ql p) =
        j ζ ^ (-(∑ t ∈ Cos N p c, ((DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.wt N s a (t : ZMod N) : ℤ) - 1) * (((t : ZMod e)⁻¹).val : ℤ)))

def CosEq : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (N s e : ℕ) (a a' : Fin s → ZMod N),
  0 < N → ¬ p ∣ N → 2 ≤ s → DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.Adm a → DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.Adm a' → e.Prime → e ∣ N → e ≠ 2 →
  (∀ g ∈ Gal (AutomorphyLiftingStatement.cyc N), residue (Ol p) (J.th N s a g : Ol p) = residue (Ol p) (J.th N s a' g : Ol p)) →
  ∀ c : ℕ, c.Coprime N → CosSum N e s p a c = CosSum N e s p a' c

def RootRed : Prop := UnitEval → CosEq

def CosPart : Prop := ∀ (N e s p : ℕ) (a a' : Fin s → ZMod N), 0 < N → p.Prime → ¬ p ∣ N → e.Prime → e ∣ N →
  (∀ c : ℕ, c.Coprime N → CosSum N e s p a c = CosSum N e s p a' c) →
  DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.phi N e s a = DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.phi N e s a'

theorem twistingHecke_of_unitEval_rootRed_cosPart (U : UnitEval) (R : RootRed) (C : CosPart) : DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.HeckeCharacterCongruentPhi := by
  intro p _ j J N s e a a' N0 pN s2 ha ha' eP eN e2 hres
  exact C N e s p a a' N0 Fact.out pN eP eN (R U p j J N s e a a' N0 pN s2 ha ha' eP eN e2 hres)

end DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums
end
end
section

open scoped Classical

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums
namespace PowerCosetPartition

theorem mem_cos {N p c t : ℕ} : t ∈ Cos N p c ↔ t < N ∧ Nat.Coprime t N ∧ ∃ k : ℕ, (t : ZMod N) = c * p ^ k := by
  simp [Cos]

theorem pow_tot {N p : ℕ} (pN : Nat.Coprime p N) : ((p : ZMod N)) ^ Nat.totient N = 1 := by
  have h := congrArg Units.val (ZMod.pow_totient (ZMod.unitOfCoprime p pN))
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at h
  exact h

theorem self_mem {N p t : ℕ} (ht : t < N) (hc : Nat.Coprime t N) : t ∈ Cos N p t :=
  mem_cos.2 ⟨ht, hc, 0, by simp⟩

theorem cos_eq {N p c t : ℕ} (pN : Nat.Coprime p N) (ht : t ∈ Cos N p c) : Cos N p t = Cos N p c := by
  obtain ⟨-, -, k, hk⟩ := mem_cos.1 ht
  ext i
  rw [mem_cos, mem_cos]
  refine ⟨fun ⟨h1, h2, m, hm⟩ => ⟨h1, h2, m + k, ?_⟩, fun ⟨h1, h2, m, hm⟩ => ⟨h1, h2, m + (Nat.totient N - 1) * k, ?_⟩⟩
  · rw [hm, hk, pow_add]; ring
  · have h0 : (c : ZMod N) = t * (p : ZMod N) ^ ((Nat.totient N - 1) * k) := by
      rw [hk, mul_assoc, ← pow_add]
      have hpos : 0 < Nat.totient N := Nat.totient_pos.2 (by omega)
      have e1 : k + (Nat.totient N - 1) * k = Nat.totient N * k := by
        obtain ⟨q, hq⟩ : ∃ q, Nat.totient N = q + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
        rw [hq, Nat.add_sub_cancel]; ring
      rw [e1, pow_mul, pow_tot pN, one_pow, mul_one]
    rw [hm, h0, pow_add]; ring


theorem split {N p : ℕ} (pc : Nat.Coprime p N) {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ t ∈ (Finset.range N).filter (fun t => Nat.Coprime t N), g t =
      ∑ S ∈ ((Finset.range N).filter (fun t => Nat.Coprime t N)).image (Cos N p), ∑ t ∈ S, g t := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Cos N p)
    (t := ((Finset.range N).filter (fun t => Nat.Coprime t N)).image (Cos N p)) (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hS
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [← h3]
    exact self_mem h1 h2
  · intro hi
    obtain ⟨h1, h2, -⟩ := mem_cos.1 hi
    exact ⟨⟨h1, h2⟩, cos_eq pc hi⟩

theorem cos_part : CosPart := by
  intro N e s p a a' N0 pp pN eP eN h
  have pc : Nat.Coprime p N := (Nat.Prime.coprime_iff_not_dvd pp).2 pN
  unfold DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.phi
  rw [split pc, split pc]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hS
  exact h c (Finset.mem_filter.1 hc).2

end PowerCosetPartition
end DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.R DworkFamily.M

def IsEmbeddingExponentCoset (N p c : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (P : Ideal Zb) : Prop :=
  ∀ σ : Qb →+* Ql p, (∀ x : Zb, (x : Qb) ∈ cyc N → (x ∈ P ↔ ‖σ x‖ < 1)) ↔
    (DworkFamily.Z.tOf N σ j).val ∈ DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums.Cos N p c

def CosetIsPrimeExponentSet : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (N c : ℕ), 0 < N → ¬ p ∣ N → c.Coprime N →
  ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P ∧ IsEmbeddingExponentCoset N p c j P

def RecEx : Prop := ∀ (N : ℕ) [NumberField (cyc N)] (P : Ideal Zb) (hP : P.IsMaximal) (z : cyc N), z ≠ 0 →
  ∃ w : (AutomorphicRepresentationsGL.ptk (cyc N) P hP).W,
    ((WeilDeligneTheory.weilReciprocityMap (AutomorphicRepresentationsGL.ptk (cyc N) P hP) w : (AutomorphicRepresentationsGL.ptk (cyc N) P hP).K)) = algebraMap (AutomorphicRepresentationsGL.ptk (cyc N) P hP).k (AutomorphicRepresentationsGL.ptk (cyc N) P hP).K z

def LocEv : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (N e c : ℕ) [NumberField (cyc N)]
  (ζ : Qb) (hz : ζ ∈ cyc N) (P : Ideal Zb) (hP : P.IsMaximal), 0 < N → ¬ p ∣ N → e ∣ N → ζ ^ e = 1 →
  (p : Zb) ∈ P → IsEmbeddingExponentCoset N p c j P → ∀ w : (AutomorphicRepresentationsGL.ptk (cyc N) P hP).W,
    ((WeilDeligneTheory.weilReciprocityMap (AutomorphicRepresentationsGL.ptk (cyc N) P hP) w : (AutomorphicRepresentationsGL.ptk (cyc N) P hP).K)) =
      algebraMap (AutomorphicRepresentationsGL.ptk (cyc N) P hP).k (AutomorphicRepresentationsGL.ptk (cyc N) P hP).K ⟨ζ, hz⟩ →
    ∀ (s : ℕ) (a : Fin s → ZMod N), 2 ≤ s → DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.Adm a →
      ((J.th N s a (w : G) : Ol p) : Ql p) =
        j ζ ^ (-(∑ t ∈ DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums.Cos N p c,
          ((DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.wt N s a (t : ZMod N) : ℤ) - 1) * (((t : ZMod e)⁻¹).val : ℤ)))


def LocalCharacterValueAtRootOfUnity : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (N : ℕ) [NumberField (cyc N)]
  (ι : Ql p ≃+* ℂ) (ζ : Qb) (hz : ζ ∈ cyc N) (P : Ideal Zb) (hP : P.IsMaximal), 0 < N → ¬ p ∣ N → ζ ^ N = 1 →
  (p : Zb) ∈ P → ∀ w : (AutomorphicRepresentationsGL.ptk (cyc N) P hP).W,
    ((WeilDeligneTheory.weilReciprocityMap (AutomorphicRepresentationsGL.ptk (cyc N) P hP) w : (AutomorphicRepresentationsGL.ptk (cyc N) P hP).K)) =
      algebraMap (AutomorphicRepresentationsGL.ptk (cyc N) P hP).k (AutomorphicRepresentationsGL.ptk (cyc N) P hP).K ⟨ζ, hz⟩ →
  ∀ (s : ℕ) (a : Fin s → ZMod N), 2 ≤ s → DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.Adm a → ∃ f : (cyc N →+* ℂ) → ℤ,
    (∀ τ : Qb →+* Ql p, f (ι.toRingHom.comp (τ.comp (algebraMap (cyc N) Qb))) = DworkFamily.Z.wt N s a (DworkFamily.Z.tOf N τ j)) ∧
    ((J.th N s a (w : G) : Ol p) : Ql p) = ∏ τ : cyc N →+* ℂ,
      (WeilDeligneTheory.R.lAt (ι.symm.toRingHom.comp τ) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ _ (WeilDeligneTheory.weilReciprocityMap (AutomorphicRepresentationsGL.ptk (cyc N) P hP) w)) : Ql p) ^ (-f τ)

def CycEv : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (N e c : ℕ) [NumberField (cyc N)]
  (ι : Ql p ≃+* ℂ) (ζ : Qb) (hz : ζ ∈ cyc N) (P : Ideal Zb) (hP : P.IsMaximal), 0 < N → ¬ p ∣ N → e ∣ N →
  ζ ^ e = 1 → (p : Zb) ∈ P → IsEmbeddingExponentCoset N p c j P → ∀ u : (AutomorphicRepresentationsGL.ptk (cyc N) P hP).Kˣ,
    (u : (AutomorphicRepresentationsGL.ptk (cyc N) P hP).K) = algebraMap (AutomorphicRepresentationsGL.ptk (cyc N) P hP).k (AutomorphicRepresentationsGL.ptk (cyc N) P hP).K ⟨ζ, hz⟩ →
  ∀ (s : ℕ) (a : Fin s → ZMod N), 2 ≤ s → DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.Adm a → ∀ f : (cyc N →+* ℂ) → ℤ,
    (∀ τ : Qb →+* Ql p, f (ι.toRingHom.comp (τ.comp (algebraMap (cyc N) Qb))) = DworkFamily.Z.wt N s a (DworkFamily.Z.tOf N τ j)) →
    ∏ τ : cyc N →+* ℂ, (WeilDeligneTheory.R.lAt (ι.symm.toRingHom.comp τ) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ _ u) : Ql p) ^ (-f τ) =
      j ζ ^ (-(∑ t ∈ DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums.Cos N p c,
          ((DeRhamReciprocity.MonodromyResidualImage.TwistingGaloisCharacter.wt N s a (t : ZMod N) : ℤ) - 1) * (((t : ZMod e)⁻¹).val : ℤ)))

theorem locEv_of (hA : LocalCharacterValueAtRootOfUnity) (hC : CycEv) : LocEv := by
  intro p _ j J N e c _ ζ hz P hP N0 pN eN he hpP hlab w hw s a s2 ha
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota p
  have hzN : ζ ^ N = 1 := by obtain ⟨k, rfl⟩ := eN; rw [pow_mul, he, one_pow]
  obtain ⟨f, hf, hth⟩ := hA p j J N ι ζ hz P hP N0 pN hzN hpP w hw s a s2 ha
  rw [hth]
  exact hC p j N e c ι ζ hz P hP N0 pN eN he hpP hlab _ hw s a s2 ha f hf

theorem unitEval_of' (hL : CosetIsPrimeExponentSet) (hR : RecEx) (hE : LocEv) : DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums.UnitEval := by
  intro p _ j J N e ζ N0 pN eN hz c hc
  have : NumberField (cyc N) := { to_finiteDimensional := AutomorphyLiftingStatement.fd_cyc N0 }
  obtain ⟨P, hP, hpP, hlab⟩ := hL p j N c N0 pN hc
  have hzN : ζ ^ N = 1 := by obtain ⟨k, rfl⟩ := eN; rw [pow_mul, hz, one_pow]
  have hmem : ζ ∈ cyc N := IntermediateField.subset_adjoin ℚ _ hzN
  have hne : (⟨ζ, hmem⟩ : cyc N) ≠ 0 := by
    intro h
    have h0 : ζ = 0 := congrArg Subtype.val h
    have e0 : e ≠ 0 := by rintro rfl; simp at eN; omega
    rw [h0, zero_pow e0] at hz; exact zero_ne_one hz
  obtain ⟨w, hw⟩ := hR N P hP ⟨ζ, hmem⟩ hne
  refine ⟨(w : G), AutomorphyLiftingStatement.loc_le (WeilDeligneTheory.weilGroup_le_loc w.2), fun s a s2 ha => ?_⟩
  exact hE p j J N e c ζ hmem P hP N0 pN eN hz hpP hlab w hw s a s2 ha

end DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents

namespace DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
theorem unitEval_of (hL : CosetIsPrimeExponentSet) (hR : RecEx) (hA : LocalCharacterValueAtRootOfUnity) (hC : CycEv) : DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums.UnitEval :=
  unitEval_of' hL hR (locEv_of hA hC)
end DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
namespace CyclotomicLocalArtin

theorem loc_a : LocalCharacterValueAtRootOfUnity := by
  intro p _ j J N _ ι ζ hz P hP N0 pN hzN hpP w hw s a s2 ha
  have hr := J.rep N s a N0 pN s2 ha.1 ha.2
  have hd : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∃ M, PadicHodge.deRhamWithHodgeTateWeights 1 p (cyc N) Q (PolarisedDeformation.c1 (J.th N s a)) M :=
    fun Q hQ hpQ => (J.cris N s a Q N0 pN s2 ha.1 ha.2 hQ hpQ).2.imp fun M h => h.1
  obtain ⟨η, b, ν, hrc, hwt, hν, hνθ⟩ := PolarisedDeformation.quotientKrullDim.setup ι (J.th N s a) hr hd
  have hunr := PolarisedDeformation.quotientKrullDim.unr_of_cris hν hνθ hP hpP (J.cris N s a P N0 pN s2 ha.1 ha.2 hP hpP).1
  have hA := LocalCoefficients.alg_of_wt hwt
  refine ⟨b, fun τ => DworkFamily.Z.key_wt j J a N0 pN s2 ha.1 ha.2 ι η b hrc hA τ, ?_⟩
  have hwG : (w : G) ∈ Gal (cyc N) := AutomorphyLiftingStatement.loc_le (WeilDeligneTheory.weilGroup_le_loc w.2)
  have hl := hν.loc P hP w
  rw [hνθ _ hwG] at hl
  rw [hl]
  have h1 : η.loc _ (WeilDeligneTheory.weilReciprocityMap (AutomorphicRepresentationsGL.ptk (cyc N) P hP) w) = 1 := by
    apply hunr
    have hy : ((WeilDeligneTheory.weilReciprocityMap (AutomorphicRepresentationsGL.ptk (cyc N) P hP) w : (AutomorphicRepresentationsGL.ptk (cyc N) P hP).K)) ^ N = 1 := by
      rw [hw, ← map_pow]
      have : (⟨ζ, hz⟩ : cyc N) ^ N = 1 := Subtype.ext (by simpa using hzN)
      erw [this, map_one]
    have h2 := congrArg norm hy
    rw [norm_pow, norm_one] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) N0.ne').1 h2
  rw [h1]
  simp

end CyclotomicLocalArtin
end DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
namespace CyclotomicReciprocityExistence

theorem rec_ex : RecEx := by
  intro N _ P hP z hz
  have h0 : algebraMap (AutomorphicRepresentationsGL.ptk (cyc N) P hP).k (AutomorphicRepresentationsGL.ptk (cyc N) P hP).K z ≠ 0 :=
    (map_ne_zero _).2 hz
  obtain ⟨w, hw⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity (AutomorphicRepresentationsGL.ptk (cyc N) P hP) (Units.mk0 _ h0)
  exact ⟨w, by rw [hw]; rfl⟩

end CyclotomicReciprocityExistence
end DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
namespace CyclotomicFrobeniusAction

lemma exists_act {M a : ℕ} (hM : 0 < M) (ha : a.Coprime M) :
    ∃ g : G, ∀ z : Qb, z ^ M = 1 → g z = z ^ a := by
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero ((M : ℕ) : Qb) := ⟨Nat.cast_ne_zero.2 hM.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb M
  have hζa : IsPrimitiveRoot (ζ ^ a) M := hζ.pow_of_coprime a ha
  have hmin : minpoly ℚ (ζ ^ a) = minpoly ℚ ζ := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hM, ← Polynomial.cyclotomic_eq_minpoly_rat hζa hM]
  obtain ⟨g, hg⟩ := IsConjRoot.exists_algEquiv (K := ℚ) (L := Qb) (x := ζ ^ a) (y := ζ) hmin
  refine ⟨g, fun z hz => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, hg, ← pow_mul, ← pow_mul, mul_comm]

lemma act_pow {M : ℕ} (hM : 0 < M) (g : G) :
    ∃ a : ℕ, a.Coprime M ∧ ∀ z : Qb, z ^ M = 1 → g z = z ^ a := by
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb M
  have h1 : IsPrimitiveRoot (g ζ) M := hζ.map_of_injective (f := g) g.injective
  obtain ⟨i, -, e1⟩ := hζ.eq_pow_of_pow_eq_one h1.pow_eq_one
  refine ⟨i, (hζ.pow_iff_coprime hM i).1 (by rw [e1]; exact h1), fun z hz => ?_⟩
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, ← e1, ← pow_mul, ← pow_mul, mul_comm]

lemma zmod_of_pow {M a b : ℕ} (hM : 0 < M) (h : ∀ z : Qb, z ^ M = 1 → z ^ a = z ^ b) :
    (a : ZMod M) = b := by
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb M
  have e := h ζ hζ.pow_eq_one
  rw [pow_eq_pow_mod a hζ.pow_eq_one, pow_eq_pow_mod b hζ.pow_eq_one] at e
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (hζ.pow_inj (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) e)

lemma pow_of_zmod {M a b : ℕ} {z : Qb} (hz : z ^ M = 1) (h : (a : ZMod M) = b) : z ^ a = z ^ b := by
  rw [pow_eq_pow_mod a hz, pow_eq_pow_mod b hz, (ZMod.natCast_eq_natCast_iff' _ _ _).1 h]

lemma nat_not_mem {p N : ℕ} (hp : p.Prime) (pN : ¬ p ∣ N) {P : Ideal Zb} (hP : P.IsMaximal)
    (hpP : (p : Zb) ∈ P) : (N : Zb) ∉ P := fun h => by
  have hc : Nat.Coprime p N := (Nat.Prime.coprime_iff_not_dvd hp).2 pN
  obtain ⟨u, v, e⟩ := (Nat.isCoprime_iff_coprime.2 hc).map (Int.castRingHom Zb)
  simp only [map_natCast] at e
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ h)))

lemma frob_act {p N : ℕ} (hp : p.Prime) (pN : ¬ p ∣ N) {P : Ideal Zb} [hP : P.IsMaximal]
    (hpP : (p : Zb) ∈ P) : ∃ φ : G, IsFrob (⊥ : Fld) P φ ∧ ∀ z : Qb, z ^ N = 1 → φ z = z ^ p := by
  have : NumberField (⊥ : Fld) := { to_finiteDimensional := inferInstance }
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob (⊥ : Fld) P
  refine ⟨φ, hφ, fun z hz => ?_⟩
  have h := WeilDeligneTheory.frob_root (nat_not_mem hp pN hP hpP) hz hφ
  rwa [show GaloisComparison.qq (⊥ : Fld) P = p from AutomorphyLiftingStatement.card_bot hp hP hpP] at h

lemma pow_act {φ : G} {N p : ℕ} (h : ∀ z : Qb, z ^ N = 1 → φ z = z ^ p) (k : ℕ) :
    ∀ z : Qb, z ^ N = 1 → (φ ^ k) z = z ^ (p ^ k) := by
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    rw [pow_succ, AlgEquiv.mul_apply, h z hz, ih _ (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]),
      ← pow_mul, pow_succ, mul_comm]

end CyclotomicFrobeniusAction
end DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
namespace CyclotomicDecompositionGroup
open CyclotomicFrobeniusAction

lemma smul_fix {N : ℕ} {d : G} (hd : d ∈ Gal (cyc N)) {x : Zb} (hx : (x : Qb) ∈ cyc N) : d • x = x :=
  NumberField.RingOfIntegers.ext (mem_Gal.1 hd _ hx)

lemma smul_prime (g : G) (P : Ideal Zb) [P.IsPrime] : (g • P).IsPrime := by
  rw [Ideal.pointwise_smul_eq_comap]; infer_instance

lemma kf_mpr {p N : ℕ} (hp : p.Prime) (pN : ¬ p ∣ N) {P : Ideal Zb} [hP : P.IsMaximal]
    (hpP : (p : Zb) ∈ P) {h₁ h₂ : G} {a₁ a₂ : ℕ} (e₁ : ∀ z : Qb, z ^ N = 1 → h₁ z = z ^ a₁)
    (e₂ : ∀ z : Qb, z ^ N = 1 → h₂ z = z ^ a₂) {k : ℕ} (hk : (a₂ : ZMod N) = a₁ * p ^ k) :
    ∀ x : Zb, (x : Qb) ∈ cyc N → (h₁ • x ∈ P ↔ h₂ • x ∈ P) := by
  have : NumberField (⊥ : Fld) := { to_finiteDimensional := inferInstance }
  obtain ⟨φ, hφ, eφ⟩ := frob_act hp pN hpP
  have hD : φ ^ k ∈ Dec P := pow_mem (CharactersWithLocalConditions.frob_Dec hφ) k
  have hd : (φ ^ k * h₁)⁻¹ * h₂ ∈ Gal (cyc N) := by
    refine mem_Gal_cyc.2 fun z hz => ?_
    have key : (φ ^ k * h₁) (((φ ^ k * h₁)⁻¹ * h₂) z) = (φ ^ k * h₁) z := by
      rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, e₂ z hz, AlgEquiv.mul_apply, e₁ z hz,
        pow_act eφ k _ (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]), ← pow_mul]
      exact pow_of_zmod hz (by push_cast; exact hk)
    exact (φ ^ k * h₁).injective key
  intro x hx
  have e : h₂ • x = φ ^ k • (h₁ • x) := by
    calc h₂ • x = ((φ ^ k * h₁) * ((φ ^ k * h₁)⁻¹ * h₂)) • x := by rw [mul_inv_cancel_left]
      _ = φ ^ k • (h₁ • x) := by rw [mul_smul, smul_fix hd hx, mul_smul]
  rw [e]
  have h3 := Ideal.smul_mem_pointwise_smul_iff (a := φ ^ k) (S := P) (x := h₁ • x)
  rw [show φ ^ k • P = P from hD] at h3
  exact h3.symm

lemma kf_mp {p N : ℕ} (hp : p.Prime) (hN : 0 < N) (pN : ¬ p ∣ N) {P : Ideal Zb} [hP : P.IsMaximal]
    (hpP : (p : Zb) ∈ P) {h₁ h₂ : G} {a₁ a₂ : ℕ} (e₁ : ∀ z : Qb, z ^ N = 1 → h₁ z = z ^ a₁)
    (e₂ : ∀ z : Qb, z ^ N = 1 → h₂ z = z ^ a₂)
    (H : ∀ x : Zb, (x : Qb) ∈ cyc N → (h₁ • x ∈ P ↔ h₂ • x ∈ P)) :
    ∃ k : ℕ, (a₂ : ZMod N) = a₁ * p ^ k := by
  have : NumberField (cyc N) := { to_finiteDimensional := AutomorphyLiftingStatement.fd_cyc hN }
  have : NumberField (⊥ : Fld) := { to_finiteDimensional := inferInstance }
  obtain ⟨φ, hφ, eφ⟩ := frob_act hp pN hpP
  have : (h₁⁻¹ • P).IsPrime := smul_prime _ P
  have : (h₂⁻¹ • P).IsPrime := smul_prime _ P
  have hu : (h₁⁻¹ • P).under (𝓞 (cyc N)) = (h₂⁻¹ • P).under (𝓞 (cyc N)) := by
    ext y
    simp only [Ideal.under_def, Ideal.mem_comap]
    rw [Ideal.mem_inv_pointwise_smul_iff, Ideal.mem_inv_pointwise_smul_iff]
    exact H _ (y : cyc N).2
  obtain ⟨n, hn, e⟩ := CharactersWithLocalConditions.trans_primes (cyc N) (h₁⁻¹ • P) (h₂⁻¹ • P) hu
  have hD : h₂ * n * h₁⁻¹ ∈ Dec P := by
    show (h₂ * n * h₁⁻¹) • P = P
    rw [mul_smul, mul_smul, ← e, ← mul_smul, mul_inv_cancel, one_smul]
  obtain ⟨j, i, hi, m, hm, hd⟩ := CharactersWithLocalConditions.cyc (cyc N) bot_le hφ (AutomorphyLiftingStatement.Gal_bot _) hD
  have hz : ∀ z : Qb, z ^ N = 1 → z ^ a₂ = z ^ (a₁ * p ^ j) := fun z hz => by
    have hz1 : (z ^ a₁) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
    have hi' : i (z ^ a₁) = z ^ a₁ := by
      obtain ⟨y, hy1, hy⟩ := LocalLiftingRing.B.root_int hN hz1
      rw [← hy1]
      exact congrArg (fun t : Zb => (t : Qb)) (CharactersWithLocalConditions.inertia_smul_rootOfUnity₃ (nat_not_mem hp pN hP hpP) hy hi.1)
    have c1 : (h₂ * n * h₁⁻¹) (h₁ z) = z ^ a₂ := by
      rw [← AlgEquiv.mul_apply, inv_mul_cancel_right, AlgEquiv.mul_apply, mem_Gal_cyc.1 hn z hz, e₂ z hz]
    have c2 : (h₂ * n * h₁⁻¹) (h₁ z) = z ^ (a₁ * p ^ j) := by
      rw [hd, e₁ z hz, AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Gal_cyc.1 hm _ hz1, hi',
        pow_act eφ j _ hz1, ← pow_mul]
    exact c1.symm.trans c2
  refine ⟨j, ?_⟩
  rw [zmod_of_pow hN hz]
  push_cast; ring

end CyclotomicDecompositionGroup
end DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
namespace CyclotomicPrimeCosets
open CyclotomicFrobeniusAction CyclotomicDecompositionGroup

lemma smul_max (g : G) (P : Ideal Zb) [hP : P.IsMaximal] : (g • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)

lemma exponent_mul_label_eq_one {p N : ℕ} [Fact p.Prime] (hN : 0 < N) (j σ : Qb →+* Ql p) {ρ : G} (hρ : ∀ x, j (ρ x) = σ x)
    {r : ℕ} (er : ∀ z : Qb, z ^ N = 1 → ρ z = z ^ r) : (r : ZMod N) * DworkFamily.Z.tOf N σ j = 1 := by
  have : NeZero N := ⟨hN.ne'⟩
  have hex : ∃ t : ZMod N, ∀ z : Qb, z ^ N = 1 → j z = σ z ^ t.val := by
    have hu : IsUnit (r : ZMod N) := by
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
      have h1 : IsPrimitiveRoot (ρ ζ) N := hζ.map_of_injective (f := ρ) ρ.injective
      rw [er ζ hζ.pow_eq_one, hζ.pow_iff_coprime hN] at h1
      exact (ZMod.isUnit_iff_coprime r N).2 h1
    refine ⟨(r : ZMod N)⁻¹, fun z hz => ?_⟩
    rw [← hρ, er z hz, ← map_pow, ← pow_mul]
    congr 1
    refine (pow_one z).symm.trans (pow_of_zmod hz ?_)
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hu]
  have ht : DworkFamily.Z.tOf N σ j = hex.choose := dif_pos hex
  have hs := hex.choose_spec
  rw [← ht] at hs
  have e := zmod_of_pow hN (a := 1) (b := r * (DworkFamily.Z.tOf N σ j).val) fun z hz => by
    apply j.injective
    rw [pow_one, hs z hz, ← hρ, er z hz, ← map_pow, ← pow_mul]
  rw [Nat.cast_one] at e
  rw [e]; push_cast; rw [ZMod.natCast_zmod_val]

lemma coset_inv {N p c c' r : ℕ} (hN : 0 < N) (hp : p.Coprime N) (t : ZMod N) (hrt : (r : ZMod N) * t = 1)
    (hcc : (c : ZMod N) * c' = 1) :
    (∃ k : ℕ, (r : ZMod N) = c' * p ^ k) ↔ t.val ∈ DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums.Cos N p c := by
  have : NeZero N := ⟨hN.ne'⟩
  have hφ : ((p : ZMod N)) ^ N.totient = 1 := by
    have := (Nat.ModEq.pow_totient hp)
    rw [← ZMod.natCast_eq_natCast_iff] at this
    simpa using this
  have tp := Nat.totient_pos.2 hN
  have hm : ∀ k : ℕ, (p : ZMod N) ^ (k * (N.totient - 1)) * (p : ZMod N) ^ k = 1 := fun k => by
    rw [← pow_add, show k * (N.totient - 1) + k = N.totient * k by
      rw [mul_comm N.totient, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel tp], pow_mul, hφ, one_pow]
  have hu : IsUnit t := IsUnit.of_mul_eq_one_right _ hrt
  simp only [DeRhamReciprocity.MonodromyResidualImage.PowerCosetSums.Cos, Finset.mem_filter, Finset.mem_range, ZMod.natCast_zmod_val]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨ZMod.val_lt t, (ZMod.isUnit_iff_coprime t.val N).1 (by rwa [ZMod.natCast_zmod_val]), k * (N.totient - 1), ?_⟩
    linear_combination (-t * (p : ZMod N) ^ (k * (N.totient - 1)) * (p : ZMod N) ^ k) * hcc + (-t) * hm k +
      (-(c : ZMod N) * (p : ZMod N) ^ (k * (N.totient - 1)) * t) * hk + ((c : ZMod N) * (p : ZMod N) ^ (k * (N.totient - 1))) * hrt
  · rintro ⟨-, -, k, hk⟩
    refine ⟨k * (N.totient - 1), ?_⟩
    linear_combination (-(r : ZMod N) * (p : ZMod N) ^ (k * (N.totient - 1)) * (p : ZMod N) ^ k) * hcc + (-(r : ZMod N)) * hm k +
      (-(c' : ZMod N) * (p : ZMod N) ^ (k * (N.totient - 1)) * (r : ZMod N)) * hk + ((c' : ZMod N) * (p : ZMod N) ^ (k * (N.totient - 1))) * hrt

theorem cosetIsPrimeExponentSet_holds : CosetIsPrimeExponentSet := by
  intro p _ j N c hN pN hc
  have hp : p.Prime := Fact.out
  have : NeZero N := ⟨hN.ne'⟩
  have hpN : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd hp).2 pN
  obtain ⟨P₀, hP₀, hpP₀, hind⟩ := (PadicHodge.trans p).ind j
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime c hc
  set c' : ℕ := ((u⁻¹ : (ZMod N)ˣ) : ZMod N).val with hc'd
  have hc' : c'.Coprime N := ZMod.val_coe_unit_coprime u⁻¹
  have hcc : (c : ZMod N) * c' = 1 := by
    rw [hc'd, ZMod.natCast_zmod_val, show (c : ZMod N) = (u : ZMod N) from rfl, Units.mul_inv]
  obtain ⟨g₀, hg₀⟩ := exists_act hN hc'
  refine ⟨g₀⁻¹ • P₀, smul_max _ P₀, ?_, fun σ => ?_⟩
  · rw [Ideal.mem_inv_pointwise_smul_iff]
    rwa [show g₀ • (p : Zb) = (p : Zb) from map_natCast (MulSemiringAction.toRingHom G Zb g₀) p]
  obtain ⟨ρ, hρ⟩ := WeilDeligneTheory.S.emb_rel' j σ
  obtain ⟨r, -, er⟩ := act_pow hN ρ
  have hA : (∀ x : Zb, (x : Qb) ∈ cyc N → (x ∈ g₀⁻¹ • P₀ ↔ ‖σ x‖ < 1)) ↔
      ∀ x : Zb, (x : Qb) ∈ cyc N → (g₀ • x ∈ P₀ ↔ ρ • x ∈ P₀) := by
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    rw [Ideal.mem_inv_pointwise_smul_iff, hind (ρ • x)]
    exact Iff.rfl.trans (by rw [← hρ]; rfl)
  rw [hA, ← coset_inv hN hpN _ (exponent_mul_label_eq_one hN j σ hρ er) hcc]
  exact ⟨fun H => kf_mp hp hN pN hpP₀ hg₀ er H, fun ⟨k, hk⟩ => kf_mpr hp pN hpP₀ hg₀ er hk⟩

end CyclotomicPrimeCosets
end DeRhamReciprocity.MonodromyResidualImage.CyclotomicEmbeddingExponents
end
end
