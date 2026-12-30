import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.IsomorphismInvariance
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Substatements
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace SemistableCompatibility
namespace UnramifiedFrobeniusNormOne
variable {p : ℕ} [Fact p.Prime]
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem th_mul {θ : G → (Ol p)ˣ} {H : Subgroup G} (hr : IsHom H (c1 θ)) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    θ (a * b) = θ a * θ b := by
  have h := congrArg (fun M : GL (Fin 1) (Ol p) => (M : Matrix (Fin 1) (Fin 1) (Ol p)) 0 0) (hr a ha b hb)
  simp [TensorProductLifting.dg] at h
  exact Units.ext h

theorem th_one {θ : G → (Ol p)ˣ} {g : G} (h : c1 θ g = 1) : θ g = 1 := by
  have := congrArg (fun X : GL (Fin 1) (Ol p) => X.val 0 0) h
  apply Units.ext
  simpa [PolarisedDeformation.c1, TensorProductLifting.dg] using this

theorem th_pow {θ : G → (Ol p)ˣ} {H : Subgroup G} (hr : IsHom H (c1 θ)) {a : G} (ha : a ∈ H) :
    ∀ n : ℕ, θ (a ^ n) = θ a ^ n
  | 0 => by
    have h1 := th_mul hr (one_mem H) (one_mem H)
    simpa using h1
  | n + 1 => by rw [pow_succ, th_mul hr (pow_mem ha n) ha, th_pow hr ha n, pow_succ]

theorem frob_split {N K : Fld} [FiniteDimensional ℚ N] [FiniteDimensional ℚ K] {Q : Ideal Zb} [Q.IsMaximal]
    (hNK : N ≤ K) {φ : G} (hφ : IsFrob K Q φ) : ∃ (f : ℕ) (ψ i : G), 0 < f ∧
      IsFrob N Q ψ ∧ i ∈ Ine Q ⊓ Gal N ∧ φ = ψ ^ f * i := by
  obtain ⟨f, hf0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ hNK Q
  obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob N Q
  have hi := (WeilDeligneTheory.isDeg_iff hψ).1 (WeilDeligneTheory.isDeg_sub hNK hf (WeilDeligneTheory.frob_iff.1 hφ))
  refine ⟨f, ψ, _, hf0, hψ, hi, ?_⟩
  rw [mul_one, zpow_natCast, mul_inv_cancel_left]

theorem frob_same {k : Fld} [FiniteDimensional ℚ k] {Q : Ideal Zb} [Q.IsMaximal] {θ : G → (Ol p)ˣ} (hr : IsHom (Gal k) (c1 θ))
    (hu : Unram k Q (c1 θ)) {ψ ψ' : G} (h : IsFrob k Q ψ) (h' : IsFrob k Q ψ') : θ ψ' = θ ψ := by
  have hi := (WeilDeligneTheory.isDeg_iff h).1 (WeilDeligneTheory.frob_iff.1 h')
  rw [zpow_one] at hi
  have e : ψ' = ψ * (ψ⁻¹ * ψ') := by group
  rw [e, th_mul hr h.1 (Subgroup.mem_inf.1 hi).2, th_one (hu _ hi), mul_one]

theorem nrm_pow (ι : Ql p ≃+* ℂ) (u : (Ol p)ˣ) (n : ℕ) :
    ‖ι (((u ^ n : (Ol p)ˣ) : Ol p) : Ql p)‖ = ‖ι ((u : Ol p) : Ql p)‖ ^ n := by
  simp [Units.val_pow_eq_pow_val, map_pow, norm_pow]

theorem frob_norm (ι : Ql p ≃+* ℂ) {k : Fld} [FiniteDimensional ℚ k] {Q : Ideal Zb} [Q.IsMaximal]
    {θ : G → (Ol p)ˣ} (hr : IsHom (Gal k) (c1 θ)) (hu : Unram k Q (c1 θ)) (hW : DeRhamReciprocity.F.ChW ι k Q θ 0)
    {K : Fld} (hkK : k ≤ K) [FiniteDimensional ℚ K] {φ : G} (hφ : IsFrob K Q φ) :
    ‖ι ((θ φ : Ol p) : Ql p)‖ = 1 := by
  obtain ⟨N, hkN, fN, -, hN⟩ := hW
  haveI := fN
  obtain ⟨φN, hφN⟩ := WeilDeligneTheory.ex_frob N Q
  obtain ⟨f', ψ', i', hf', hψ', hi', e'⟩ := frob_split hkN hφN
  obtain ⟨f, ψ, i, hf, hψ, hi, e⟩ := frob_split hkK hφ
  have val : ∀ (ψ₀ i₀ : G) (n : ℕ), IsFrob k Q ψ₀ → i₀ ∈ Ine Q ⊓ Gal k → θ (ψ₀ ^ n * i₀) = θ ψ₀ ^ n :=
    fun ψ₀ i₀ n h hi => by
      rw [th_mul hr (pow_mem h.1 n) (Subgroup.mem_inf.1 hi).2, th_one (hu _ hi), mul_one, th_pow hr h.1]
  have h1 := hN φN hφN
  rw [e', val _ _ _ hψ' hi', nrm_pow] at h1
  have h0 : (GaloisComparison.qq N Q : ℝ) ^ (-((0 : ℤ) : ℝ) / 2) = 1 := by simp
  rw [h0] at h1
  have h2 : ‖ι ((θ ψ' : Ol p) : Ql p)‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hf'.ne').1 h1
  rw [e, val _ _ _ hψ hi, nrm_pow, frob_same hr hu hψ' hψ, h2, one_pow]

end UnramifiedFrobeniusNormOne
end SemistableCompatibility
end
end
section

open scoped Matrix
open Polynomial

noncomputable section
namespace SemistableCompatibility.SymmetricPowerTransposeRelation
open PhiModuleTheory.G.SymmetricPowerMatrixProperties

variable {F : Type} [Field F]

def inverseBinomialDiagonal (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) F := Matrix.diagonal fun j => ((k.choose j.val : F))⁻¹

def TrRel (k : ℕ) (x : Matrix (Fin 2) (Fin 2) F) : Prop :=
  (DeRhamReciprocity.F.symMat k x)ᵀ * inverseBinomialDiagonal k = inverseBinomialDiagonal k * DeRhamReciprocity.F.symMat k xᵀ

theorem tr_mul (k : ℕ) (x y : Matrix (Fin 2) (Fin 2) F) (hx : TrRel k x) (hy : TrRel k y) : TrRel k (x * y) := by
  unfold TrRel at *
  have h1 : (DeRhamReciprocity.F.symMat k (x * y))ᵀ * inverseBinomialDiagonal k = (DeRhamReciprocity.F.symMat k y)ᵀ * ((DeRhamReciprocity.F.symMat k x)ᵀ * inverseBinomialDiagonal k) := by
    rw [symMat_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h1, hx, ← Matrix.mul_assoc, hy, Matrix.mul_assoc, ← symMat_mul, Matrix.transpose_mul]

theorem tr_diag (k : ℕ) (D : Fin 2 → F) : TrRel k (Matrix.diagonal D) := by
  have hD : D = ![D 0, D 1] := by ext i; fin_cases i <;> rfl
  unfold TrRel inverseBinomialDiagonal
  rw [Matrix.diagonal_transpose, hD, symMat_diag, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext j; ring

theorem coeff_lin_pow (c : F) (m l : ℕ) : ((1 + C c * X) ^ m).coeff l = c ^ l * m.choose l := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have h : ∀ x ∈ Finset.range (m + 1), ((C c * X) ^ x * 1 ^ (m - x) * (m.choose x : F[X])).coeff l =
      if l = x then c ^ x * m.choose x else 0 := by
    intro x _
    rw [one_pow, mul_one, mul_pow, ← C_pow, ← Polynomial.C_eq_natCast, mul_comm, ← mul_assoc, ← C_mul,
      coeff_C_mul_X_pow]
    split_ifs <;> simp [mul_comm]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [Finset.mem_range, not_lt] at h
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem sym_up (k : ℕ) (c : F) (i j : Fin (k + 1)) :
    DeRhamReciprocity.F.symMat k !![1, c; 0, 1] i j = c ^ (j.val - i.val) * (j.val.choose i.val : F) := by
  rw [symMat_apply, show firstColumnLinearForm !![(1 : F), c; 0, 1] = 1 by simp [firstColumnLinearForm],
    show secondColumnLinearForm !![(1 : F), c; 0, 1] = X + C c by simp [secondColumnLinearForm]; ring, one_pow, one_mul, coeff_X_add_C_pow]

theorem sym_lo (k : ℕ) (c : F) (i j : Fin (k + 1)) : DeRhamReciprocity.F.symMat k !![1, 0; c, 1] i j =
    if j.val ≤ i.val then c ^ (i.val - j.val) * ((k - j.val).choose (i.val - j.val) : F) else 0 := by
  rw [symMat_apply, show firstColumnLinearForm !![(1 : F), 0; c, 1] = 1 + C c * X by simp [firstColumnLinearForm],
    show secondColumnLinearForm !![(1 : F), 0; c, 1] = X by simp [secondColumnLinearForm], coeff_mul_X_pow', coeff_lin_pow]

theorem choose_ne [CharZero F] (k : ℕ) (i : Fin (k + 1)) : (k.choose i.val : F) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.lt_succ_iff.1 i.2)).ne'

theorem tr_up [CharZero F] (k : ℕ) (c : F) : TrRel k !![1, c; 0, 1] := by
  have ht : (!![(1 : F), c; 0, 1])ᵀ = !![1, 0; c, 1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  unfold TrRel inverseBinomialDiagonal
  rw [ht]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, sym_up, sym_lo]
  have hi := choose_ne (F := F) k i
  have hj := choose_ne (F := F) k j
  split_ifs with h
  · have key := Nat.choose_mul (n := k) h
    have key' : (k.choose i.val : F) * (i.val.choose j.val) = k.choose j.val * ((k - j.val).choose (i.val - j.val)) := by
      exact_mod_cast key
    field_simp
    linear_combination (c ^ (i.val - j.val)) * key'
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem tr_lo [CharZero F] (k : ℕ) (c : F) : TrRel k !![1, 0; c, 1] := by
  have ht : (!![(1 : F), 0; c, 1])ᵀ = !![1, c; 0, 1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  unfold TrRel inverseBinomialDiagonal
  rw [ht]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, sym_up, sym_lo]
  have hi := choose_ne (F := F) k i
  have hj := choose_ne (F := F) k j
  split_ifs with h
  · have key := Nat.choose_mul (n := k) h
    have key' : (k.choose j.val : F) * (j.val.choose i.val) = k.choose i.val * ((k - i.val).choose (j.val - i.val)) := by
      exact_mod_cast key
    field_simp
    linear_combination (-c ^ (j.val - i.val)) * key'
  · rw [Nat.choose_eq_zero_of_lt (show j.val < i.val by omega)]; simp

theorem transposeRel_transvection [CharZero F] (k : ℕ) (t : Matrix.TransvectionStruct (Fin 2) F) : TrRel k t.toMatrix := by
  obtain ⟨i, j, hij, c⟩ := t
  simp only [Matrix.TransvectionStruct.toMatrix]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · have e : Matrix.transvection (0 : Fin 2) 1 c = !![1, c; 0, 1] := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.transvection]
    simpa [e] using tr_up k c
  · have e : Matrix.transvection (1 : Fin 2) 0 c = !![1, 0; c, 1] := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.transvection]
    simpa [e] using tr_lo k c
  · exact absurd rfl hij

theorem tr_all [CharZero F] (k : ℕ) (x : Matrix (Fin 2) (Fin 2) F) : TrRel k x :=
  Matrix.diagonal_transvection_induction (TrRel k) x (fun D _ => tr_diag k D) (transposeRel_transvection k) (tr_mul k)

theorem symMat_smul' (k : ℕ) (l : F) (x : Matrix (Fin 2) (Fin 2) F) :
    DeRhamReciprocity.F.symMat k (l • x) = l ^ k • DeRhamReciprocity.F.symMat k x := by
  have hl : (fun _ : Fin 2 => l) = ![l, l] := by ext i; fin_cases i <;> rfl
  rw [Matrix.smul_eq_diagonal_mul, symMat_mul, hl, symMat_diag, Matrix.smul_eq_diagonal_mul]
  congr 2; ext j
  rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 j.2)]

theorem sym_pair [CharZero F] (k : ℕ) (X x y : Matrix (Fin 2) (Fin 2) F) (l : F) (h : xᵀ * X * y = l • X) :
    (DeRhamReciprocity.F.symMat k x)ᵀ * (inverseBinomialDiagonal k * DeRhamReciprocity.F.symMat k X) * DeRhamReciprocity.F.symMat k y = l ^ k • (inverseBinomialDiagonal k * DeRhamReciprocity.F.symMat k X) := by
  rw [← Matrix.mul_assoc, tr_all k x, Matrix.mul_assoc, Matrix.mul_assoc, ← symMat_mul, ← symMat_mul,
    ← Matrix.mul_assoc, h, symMat_smul', Matrix.mul_smul]

theorem sym_symm [CharZero F] (k : ℕ) (X : Matrix (Fin 2) (Fin 2) F) (e : F) (h : Xᵀ = e • X) :
    (inverseBinomialDiagonal k * DeRhamReciprocity.F.symMat k X)ᵀ = e ^ k • (inverseBinomialDiagonal k * DeRhamReciprocity.F.symMat k X) := by
  have hb : (inverseBinomialDiagonal k : Matrix (Fin (k + 1)) (Fin (k + 1)) F)ᵀ = inverseBinomialDiagonal k := Matrix.diagonal_transpose _
  rw [Matrix.transpose_mul, hb, tr_all k X, h, symMat_smul', Matrix.mul_smul]

theorem sym_inv [CharZero F] (k : ℕ) (X : Matrix (Fin 2) (Fin 2) F) (h : X.det ≠ 0) :
    ∃ Q, inverseBinomialDiagonal k * DeRhamReciprocity.F.symMat k X * Q = 1 := by
  refine ⟨DeRhamReciprocity.F.symMat k X⁻¹ * Matrix.diagonal fun j : Fin (k + 1) => (k.choose j.val : F), ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (DeRhamReciprocity.F.symMat k X), ← symMat_mul,
    Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.2 h), symMat_one, Matrix.one_mul, inverseBinomialDiagonal,
    Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]; congr 1; ext j
  exact inv_mul_cancel₀ (choose_ne k j)

end SemistableCompatibility.SymmetricPowerTransposeRelation
end
end
section

open scoped Matrix

noncomputable section
namespace SemistableCompatibility.TensorMatrix

variable {F : Type} [Field F] {s D : ℕ} {k : Fin s → ℕ} (e : Fin D ≃ ∀ t, Fin (k t + 1))

def tensorMatrix₃ (P : ∀ t, Matrix (Fin (k t + 1)) (Fin (k t + 1)) F) : Matrix (Fin D) (Fin D) F :=
  fun u v => ∏ t, P t (e u t) (e v t)

theorem sum_prod (f : ∀ t, Fin (k t + 1) → F) : ∑ a : Fin D, ∏ t, f t (e a t) = ∏ t, ∑ i, f t i := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Equiv.sum_comp e (fun x => ∏ t, f t (x t))

theorem tensorMatrix_mul₂ (P Q : ∀ t, Matrix (Fin (k t + 1)) (Fin (k t + 1)) F) :
    tensorMatrix₃ e P * tensorMatrix₃ e Q = tensorMatrix₃ e (fun t => P t * Q t) := by
  ext u v
  simp only [tensorMatrix₃, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact sum_prod e (fun t i => P t (e u t) i * Q t i (e v t))

theorem tensorMatrix_transpose (P : ∀ t, Matrix (Fin (k t + 1)) (Fin (k t + 1)) F) :
    (tensorMatrix₃ e P)ᵀ = tensorMatrix₃ e (fun t => (P t)ᵀ) := rfl

theorem tensorMatrix_smul (c : Fin s → F) (P : ∀ t, Matrix (Fin (k t + 1)) (Fin (k t + 1)) F) :
    tensorMatrix₃ e (fun t => c t • P t) = (∏ t, c t) • tensorMatrix₃ e P := by
  ext u v
  simp only [tensorMatrix₃, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

theorem tensorMatrix_one₂ : tensorMatrix₃ e (fun t => (1 : Matrix (Fin (k t + 1)) (Fin (k t + 1)) F)) = 1 := by
  ext u v
  simp only [tensorMatrix₃, Matrix.one_apply]
  by_cases h : u = v
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ := not_forall.1 (fun hc => h (e.injective (funext hc)))
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

theorem zpow_sum' {ι : Type} (a : F) (ha : a ≠ 0) (n : ι → ℤ) (S : Finset ι) :
    a ^ (∑ t ∈ S, n t) = ∏ t ∈ S, a ^ n t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert t S ht ih => rw [Finset.sum_insert ht, Finset.prod_insert ht, zpow_add₀ ha, ih]

end SemistableCompatibility.TensorMatrix
end
end
section

namespace SemistableCompatibility.OddDigitLabels

theorem digits_inj (b : ℕ) : ∀ (s : ℕ) (f g : Fin s → ℕ), (∀ t, f t < b) → (∀ t, g t < b) →
    ∑ t, f t * b ^ (t : ℕ) = ∑ t, g t * b ^ (t : ℕ) → f = g := by
  intro s
  induction s with
  | zero => intro f g _ _ _; funext t; exact t.elim0
  | succ s ih =>
    intro f g hf hg h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at h
    have e1 : ∀ (u : Fin (s + 1) → ℕ), ∑ t : Fin s, u t.succ * (b ^ (t : ℕ) * b) =
        b * ∑ t : Fin s, u t.succ * b ^ (t : ℕ) := fun u => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [e1, e1] at h
    have h0 : f 0 = g 0 := by
      have := congrArg (· % b) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at this
      exact this
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (hf 0)
    rw [h0] at h
    have h1 := Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h)
    have := ih (fun t => f t.succ) (fun t => g t.succ) (fun t => hf _) (fun t => hg _) h1
    funext t
    refine Fin.cases h0 (fun t => ?_) t
    exact congrFun this t


open CharactersWithLocalConditions AutomorphyLiftingStatement

def oddBase (n : ℕ) : ℕ := 2 * n + 1

def labelOfOddPower (n s : ℕ) (t : ℕ) : ℤ := ((s * (oddBase n) ^ t + 1) / 2 : ℕ)

theorem two_mul_oddLabel_eq {n s : ℕ} (hs : Odd s) (t : ℕ) : 2 * labelOfOddPower n s t = (s : ℤ) * (oddBase n : ℤ) ^ t + 1 := by
  have ho : Odd (s * oddBase n ^ t) := hs.mul (Odd.pow ⟨n, rfl⟩)
  have he : Even (s * oddBase n ^ t + 1) := ho.add_one
  have : 2 * ((s * oddBase n ^ t + 1) / 2) = s * oddBase n ^ t + 1 := Nat.two_mul_div_two_of_even he
  unfold labelOfOddPower
  exact_mod_cast this

theorem summand {n s : ℕ} (hs : Odd s) (k x : ℕ) (t : ℕ) :
    ((k : ℤ) - (x : ℤ)) * labelOfOddPower n s t + (x : ℤ) * (1 - labelOfOddPower n s t) =
      k * labelOfOddPower n s t - (s : ℤ) * ((x : ℤ) * (oddBase n : ℤ) ^ t) := by
  have := two_mul_oddLabel_eq (n := n) hs t
  linear_combination (-(x : ℤ)) * this

theorem symmetricProductWeights_oddLabel_nodup {p : ℕ} [Fact p.Prime] {n s : ℕ} (hs : Odd s) (j : Qb →+* Ql p) :
    (DeRhamReciprocity.F.symPowerProductWeights₂ 0 (fun (t : Fin (n - 1)) (_ : Qb →+* Ql p) => labelOfOddPower n s t) (fun t _ => 1 - labelOfOddPower n s t)
      (fun t => t.val + 1) j).Nodup := by
  unfold DeRhamReciprocity.F.symPowerProductWeights₂
  refine Multiset.Nodup.map (fun x y hxy => ?_) Finset.univ.nodup
  simp only [summand hs, Finset.sum_sub_distrib, ← Finset.mul_sum] at hxy
  have hs0 : (s : ℤ) ≠ 0 := by have := hs.pos; omega
  have h1 : ∑ t : Fin (n - 1), ((x t : ℕ) : ℤ) * (oddBase n : ℤ) ^ (t : ℕ) =
      ∑ t : Fin (n - 1), ((y t : ℕ) : ℤ) * (oddBase n : ℤ) ^ (t : ℕ) :=
    mul_left_cancel₀ hs0 (by linarith)
  have h2 : ∑ t : Fin (n - 1), (x t : ℕ) * oddBase n ^ (t : ℕ) =
      ∑ t : Fin (n - 1), (y t : ℕ) * oddBase n ^ (t : ℕ) := by
    exact_mod_cast h1
  have hb : ∀ (z : ∀ t : Fin (n - 1), Fin (t.val + 1 + 1)) t, (z t : ℕ) < oddBase n := fun z t => by
    have := (z t).isLt; have := t.isLt; unfold oddBase; omega
  have := digits_inj (oddBase n) (n - 1) (fun t => (x t : ℕ)) (fun t => (y t : ℕ)) (hb x) (hb y) h2
  funext t
  exact Fin.ext (congrFun this t)

theorem symPowerProductWeights₂_dvd {p : ℕ} [Fact p.Prime] {n s : ℕ} (hs : Odd s) (j : Qb →+* Ql p) :
    ∀ w ∈ DeRhamReciprocity.F.symPowerProductWeights₂ 0 (fun (t : Fin (n - 1)) (_ : Qb →+* Ql p) => labelOfOddPower n s t) (fun t _ => 1 - labelOfOddPower n s t)
      (fun t => t.val + 1) j, ∀ w' ∈ DeRhamReciprocity.F.symPowerProductWeights₂ 0 (fun (t : Fin (n - 1)) (_ : Qb →+* Ql p) => labelOfOddPower n s t)
      (fun t _ => 1 - labelOfOddPower n s t) (fun t => t.val + 1) j, (s : ℤ) ∣ w - w' := by
  intro w hw w' hw'
  unfold DeRhamReciprocity.F.symPowerProductWeights₂ at hw hw'
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hw
  obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hw'
  simp only [summand hs, Finset.sum_sub_distrib, ← Finset.mul_sum, Pi.zero_apply, zero_add]
  rw [sub_sub_sub_cancel_left, ← mul_sub]
  exact dvd_mul_right _ _

theorem oddLabel_add_one_sub_and_wOk {p : ℕ} [Fact p.Prime] {n s : ℕ} (hs : Odd s) (K : Fld) (t : ℕ) :
    (fun (_ : Qb →+* Ql p) => labelOfOddPower n s t) ≠ (fun _ => 1 - labelOfOddPower n s t) ∧
      (∀ _j : Qb →+* Ql p, labelOfOddPower n s t + (1 - labelOfOddPower n s t) = 1) ∧
      AutomorphyLifting.X.IsConjugateSymmetricWeights K 1 (fun (_ : Qb →+* Ql p) => ({labelOfOddPower n s t, 1 - labelOfOddPower n s t} : Multiset ℤ)) := by
  refine ⟨fun h => ?_, fun _ => by ring, fun τ => ⟨fun _ _ => rfl, fun _ _ _ => ?_⟩⟩
  · obtain ⟨j⟩ : Nonempty (Qb →+* Ql p) := ⟨(IsAlgClosed.lift (R := ℚ) (S := Qb) (M := Ql p)).toRingHom⟩
    have e := congrFun h j
    have := two_mul_oddLabel_eq (n := n) hs t
    have hb : (0 : ℤ) < (oddBase n : ℤ) := by unfold oddBase; push_cast; omega
    have : (0 : ℤ) < (s : ℤ) * (oddBase n : ℤ) ^ t := mul_pos (by have := hs.pos; omega) (pow_pos hb t)
    omega
  · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, sub_sub_cancel]
    exact Multiset.cons_swap _ _ _

theorem sum_nodup {A B : Multiset ℤ} {s : ℕ} (hA : A.Nodup) (hB : B.Nodup)
    (sp : ∀ x ∈ A, ∀ y ∈ A, x - y < s) (dv : ∀ w ∈ B, ∀ w' ∈ B, (s : ℤ) ∣ w - w') :
    (A.bind fun a => B.map (a + ·)).Nodup := by
  rw [Multiset.nodup_bind]
  refine ⟨fun a _ => hB.map fun x y h => by simpa using h, hA.pairwise fun a ha b hb hab => ?_⟩
  show Disjoint _ _
  rw [Multiset.disjoint_left]
  intro z hz hz'
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨w', hw', e⟩ := Multiset.mem_map.1 hz'
  obtain ⟨c, hc⟩ := dv w' hw' w hw
  have h1 := sp a ha b hb
  have h2 := sp b hb a ha
  have : a - b = (s : ℤ) * c := by linarith
  have hc0 : c = 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · have : (s : ℤ) * c ≤ -(s : ℤ) := by nlinarith
      linarith
    · exact h
    · have : (s : ℤ) ≤ (s : ℤ) * c := by nlinarith
      linarith
  exact hab (by rw [hc0] at this; linarith)

end SemistableCompatibility.OddDigitLabels
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity
namespace SymmetricIrreducibleChain
variable {p n : ℕ} [Fact p.Prime]

theorem chain_le' {K L : Fld} (h : Chain K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ h2 ih => exact ih.trans h2.1

omit [Fact p.Prime] in
theorem mu_up' {K L : Fld} (h : ContainsTwoPRootsOfUnity p K) (le : K ≤ L) : ContainsTwoPRootsOfUnity p L := fun z hz => le (h z hz)

theorem deRhamWeights_of_le₂ (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {K L : Fld} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} (fL : FiniteDimensional ℚ L)
    (le : K ≤ L) (h : DrW K μ r) : DrW L μ r := fun P hP hp =>
  PadicHodge.deRham_restrict_iso hL fL (loc_mono le) ⟨1, fun h _ => by simp⟩ (h P hP hp)

theorem symT_of_le {K L : Fld} {r : Rep n (Ol p)} (le : K ≤ L) (h : ConjugateMonodromyAgrees K r) : ConjugateMonodromyAgrees L r := by
  intro c hc P hP hp
  obtain ⟨N, X, fN, hN⟩ := h c hc P hP hp
  exact ⟨N, X, fN, fun g hg => hN g ⟨⟨hg.1.1, Gal_anti le hg.1.2⟩, hg.2⟩⟩

theorem irreducible_of_irreducible_extension {L M : Fld} {r : Rep n (Ol p)} (le : L ≤ M) (h : IsIrreducibleOnCyclotomicTower M r) : IsIrreducibleOnCyclotomicTower L r :=
  RestrictionToExtension.spans_up (fun g hg => ⟨g, ⟨Gal_anti le hg.1, hg.2⟩, rfl⟩) h

end SymmetricIrreducibleChain
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
namespace GeometricDeRham
variable {p n : ℕ} [Fact p.Prime]

theorem isRep_decompositionGroup {K : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} (h : IsRep (Gal K) r) : IsRep (loc K P) r := by
  have hle : loc K P ≤ Gal K := inf_le_right
  exact ⟨fun a ha b hb => h.1 a (hle ha) b (hle hb), h.2.mono fun _ hx => hle hx⟩

theorem deRhamWeights_of_geometric {K : Fld} (fK : FiniteDimensional ℚ K) {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} (hr : IsRep (Gal K) r)
    (hG : RegularReciprocity.Geo .dR K μ (gen r)) : DrW K μ r := fun P hP hp =>
  ⟨⟨fK, hP, hp, isRep_decompositionGroup hr⟩, fun j hj => (hG.loc P hP hp).2 j hj⟩

theorem geoDr' : SharedTransferHypotheses → ∀ (p n : ℕ) [Fact p.Prime] (μ : HodgeTateWeightFamily p) (K : Fld) (ρ : DworkFamily.St.Rep p n) (r : Rep n (Ol p)),
    1 < n → Fd K → RegularReciprocity.St.RegGeom .dR K μ ρ → RegularReciprocity.St.IrrInf K ρ → IsRep (Gal K) r → RegularReciprocity.St.Iso K ρ (gen r) →
    AutomorphyLifting.UnrAe K r ∧ DrW K μ r ∧ DworkFamily.IsRegularHodgeTate n μ ∧ IsIrreducibleOnCyclotomicTower K r := by
  intro T p n _ μ K ρ r hn hK hreg hirr hr hiso
  have fK : FiniteDimensional ℚ K := hK.1.fd
  obtain ⟨b1, -⟩ := T.brG p n K fK
  obtain ⟨X, hX⟩ := hiso
  have hG : RegularReciprocity.Geo .dR K μ (gen r) :=
    T.win.hodge.iso p n .dR K μ ρ (gen r) fK ⟨X, hX⟩ (RegularReciprocity.regGeom_iff.1 hreg).1
  exact ⟨((b1 r).2.1).2 hG.unr, deRhamWeights_of_geometric fK hr hG, fun j => hreg.reg j,
    ((b1 r).2.2.2.2.1 (by omega) hr).2 (RegularCrystallineDictionary.irrInf_iso X hX hirr)⟩

end GeometricDeRham
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
namespace PolarizedDeRham
variable {p n : ℕ} [Fact p.Prime]

theorem wPolDr' : SharedTransferHypotheses → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p) (K : Fld) (ρ : DworkFamily.St.Rep p n)
    (r : Rep n (Ol p)), 1 < n → Fd K → RegularReciprocity.St.RegGeom .dR K μ ρ → RegularReciprocity.St.IrrInf K ρ → RegularReciprocity.clsPol p n ι μ K ρ →
    IsRep (Gal K) r → RegularReciprocity.St.Iso K ρ (gen r) → AutomorphyLifting.X.IsConjugateSymmetricWeights K (AutomorphyLifting.E.hf n) μ ∧ IsSymmetricallyPolarised K (AutomorphyLifting.E.hf n) r := by
  intro T p n _ ι μ K ρ r hn hK hreg hirr hcls hr hiso
  have fK : FiniteDimensional ℚ K := hK.1.fd
  obtain ⟨b1, -⟩ := T.brG p n K fK
  obtain ⟨-, hdr, -, -⟩ := GeometricDeRham.geoDr' T p n μ K ρ r hn hK hreg hirr hr hiso
  obtain ⟨X, hX⟩ := hiso
  have hP0 : RegularReciprocity.IsSymmetricPairingPolarised K (gen r) := PolarisationIsoInvariance.polarised_of_conj hK X hX hcls
  have hps : IsSymmetricallyPolarised K (AutomorphyLifting.E.hf n) r := ((b1 r).2.2.2.2.2.2.1).2 hP0
  have hirr' : Irr (Gal K) (gen r) := ((b1 r).2.2.1).2 fun V hV =>
    RegularCrystallineDictionary.irrInf_iso X hX hirr V fun g hg _ v hv => hV g hg v hv
  have := fK
  have : NumberField K := ⟨⟩
  have hpl := PolarisedDeformation.kc.pol_of hK.1 hr (CrystallinePolarisedWeights.conjSelfDual_of_isSymmetricallyPolarised hps)
  exact ⟨AutomorphyLifting.X.wtEx p n K r μ (by omega) hK.1 hr hirr' hpl fun P hP hp => hdr P hP hp, hps⟩

end PolarizedDeRham
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
namespace ExtendedDeRham
variable {p n : ℕ} [Fact p.Prime]

theorem symMon_ext {K : Fld} (fK : FiniteDimensional ℚ K) {ρ : DworkFamily.St.Rep p n}
    (h : ∀ a ∈ RegularReciprocity.GalP K, ∀ b ∈ RegularReciprocity.GalP K, ρ (a * b) = ρ a * ρ b) : RegularReciprocity.St.SymMon K ρ := by
  intro c hc P hP hp
  have cG : c ∈ RegularReciprocity.GalP K := Subgroup.mem_sup_right (Subgroup.subset_closure hc)
  have oG : 1 ∈ RegularReciprocity.GalP K := one_mem _
  have h1 : ρ 1 = 1 := by
    have e := h 1 oG 1 oG
    rw [one_mul] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  have cc : c * c = 1 := PolarisationIsoInvariance.complexConj_mul_self₄ (by obtain ⟨φ, e⟩ := hc; exact ⟨φ, fun z => by rw [e z]; rfl⟩)
  have hcc : ρ c * ρ c = 1 := by rw [← h c cG c cG, cc, h1]
  have hinv : (ρ c)⁻¹ = ρ c := inv_eq_of_mul_eq_one_right hcc
  refine ⟨K, le_rfl, fK, ρ c, fun g hg => ?_⟩
  have gK : g ∈ Gal K := (Subgroup.mem_inf.1 hg).2
  have gG : g ∈ RegularReciprocity.GalP K := Subgroup.mem_sup_left gK
  rw [h _ (mul_mem cG gG) c cG, h c cG g gG, hinv]

theorem wOk_of_deRham (T : SharedTransferHypotheses) {ι : Ql p ≃+* ℂ} {μ : HodgeTateWeightFamily p} {K : Fld} (hK : Fd K) {ρ : DworkFamily.St.Rep p n}
    (hG : RegularReciprocity.Geo .dR K μ ρ) {w : ℤ} (hw : ∀ j j' : Qb →+* Ql p, (∀ x, ι (j' x) = star (ι (j x))) →
      μ j' = (μ j).map (w - ·)) : AutomorphyLifting.X.IsConjugateSymmetricWeights K w μ := by
  have fK : FiniteDimensional ℚ K := hK.1.fd
  have up : ∀ τ : Qb →+* Ql p, ∀ g ∈ Gal K, μ (τ.comp (g : Qb →+* Qb)) = μ τ := fun τ g hg =>
    (T.win.hodge.uniq p n .dR .dR K μ μ ρ fK hG hG).2 _ τ fun x hx => by
      show τ (g x) = τ x
      rw [mem_Gal.1 hg x hx]
  intro τ
  refine ⟨up τ, fun s hs hs' => ?_⟩
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj (ι.toRingHom.comp τ)
  have cm := hK.1
  have hcK : c ∉ Gal K := cm.cx c ⟨_, hc⟩
  have hcF : c ∈ Gal (kp K) := PolarisedDeformation.kb.conj_mem ⟨_, hc⟩
  have hh : c⁻¹ * s ∈ Gal K := cm.two _ (inv_mem hcF) _ hs (fun h => hcK (inv_mem_iff.1 h)) hs'
  have e : τ.comp (s : Qb →+* Qb) = (τ.comp (c : Qb →+* Qb)).comp ((c⁻¹ * s : G) : Qb →+* Qb) := by
    ext x
    show τ (s x) = τ (c ((c⁻¹ * s) x))
    rw [AlgEquiv.mul_apply, ← AlgEquiv.mul_apply c c⁻¹, mul_inv_cancel, AlgEquiv.one_apply]
  rw [e, up _ _ hh]
  exact hw τ _ fun x => by simpa using hc x

theorem wExtDr' : SharedTransferHypotheses → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p) (K : Fld) (ρ : DworkFamily.St.Rep p n)
    (r : Rep n (Ol p)), 1 < n → Fd K → RegularReciprocity.St.RegGeom .dR K μ ρ → RegularReciprocity.St.IrrInf K ρ → RegularReciprocity.clsExt p n ι μ K ρ →
    IsRep (Gal K) r → RegularReciprocity.St.Iso K ρ (gen r) → ∃ e : ℤ, AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ ∧ ConjugateMonodromyAgrees K r := by
  intro T p n _ ι μ K ρ r hn hK hreg hirr hcls hr hiso
  obtain ⟨⟨w, hw⟩, hext⟩ := hcls
  obtain ⟨Y, hY⟩ := hiso
  exact ⟨w, wOk_of_deRham T hK (RegularReciprocity.regGeom_iff.1 hreg).1 hw,
    CrystallineSymmetricMonodromy.conjugateMonodromyAgrees_of_conj hK Y hY (symMon_ext hK.1.fd hext)⟩

end ExtendedDeRham
end SemistableCompatibility
end
end
