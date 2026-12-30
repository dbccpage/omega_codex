import Mathlib
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.LefschetzShift
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.WeightSpaces
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.ChangeOfWeightLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.Twist
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.UltrametricPerturbation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.BlockSums
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
section

open scoped Matrix
open Module.End

namespace SemistableCompatibility.Sl2TripleEigenspaces
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
variable {E F H : Matrix (Fin n) (Fin n) K}

theorem H_F (hHF : H * F - F * H = -((2 : K) • F)) {c : K} {v : Fin n → K} (hv : H *ᵥ v = c • v) :
    H *ᵥ (F *ᵥ v) = (c - 2) • (F *ᵥ v) := by
  have e : H * F = F * H - (2 : K) • F := by rw [sub_eq_add_neg, ← hHF]; abel
  rw [Matrix.mulVec_mulVec, e, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul,
    Matrix.smul_mulVec, sub_smul]

theorem H_E (hHE : H * E - E * H = (2 : K) • E) {c : K} {v : Fin n → K} (hv : H *ᵥ v = c • v) :
    H *ᵥ (E *ᵥ v) = (c + 2) • (E *ᵥ v) := by
  have e : H * E = E * H + (2 : K) • E := by rw [← hHE]; abel
  rw [Matrix.mulVec_mulVec, e, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul,
    Matrix.smul_mulVec, add_smul]

theorem H_mulVec_F_pow (hHF : H * F - F * H = -((2 : K) • F)) {c : K} {v : Fin n → K} (hv : H *ᵥ v = c • v)
    (s : ℕ) : H *ᵥ (F ^ s *ᵥ v) = (c - 2 * s) • (F ^ s *ᵥ v) := by
  induction s with
  | zero => simpa using hv
  | succ s ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, H_F hHF ih]; push_cast; congr 1; ring

theorem E_mulVec_F_pow_succ (hEF : E * F - F * E = H) (hHF : H * F - F * H = -((2 : K) • F)) {c : K}
    {v : Fin n → K} (hv : H *ᵥ v = c • v) (s : ℕ) :
    E *ᵥ (F ^ (s + 1) *ᵥ v) = F ^ (s + 1) *ᵥ (E *ᵥ v) + (((s : K) + 1) * (c - s)) • (F ^ s *ᵥ v) := by
  have e : E * F = F * E + H := by rw [← hEF]; abel
  induction s with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Matrix.one_mulVec, Nat.cast_zero, sub_zero, one_mul]
    rw [Matrix.mulVec_mulVec, e, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv]
  | succ s ih =>
    have h1 : E *ᵥ (F ^ (s + 1 + 1) *ᵥ v) = F *ᵥ (E *ᵥ (F ^ (s + 1) *ᵥ v)) + H *ᵥ (F ^ (s + 1) *ᵥ v) := by
      have m : E * F ^ (s + 1 + 1) = F * (E * F ^ (s + 1)) + H * F ^ (s + 1) := by
        rw [pow_succ' F (s + 1), ← Matrix.mul_assoc, e, Matrix.add_mul, Matrix.mul_assoc]
      simp only [Matrix.mulVec_mulVec, m, Matrix.add_mulVec]
    rw [h1, ih, H_mulVec_F_pow hHF hv, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    rw [add_assoc, ← add_smul]
    congr 2; push_cast; ring

theorem inj_core (hEF : E * F - F * E = H) (hHE : H * E - E * H = (2 : K) • E)
    (hHF : H * F - F * H = -((2 : K) • F)) :
    ∀ m k : ℕ, ∀ v : Fin n → K, H *ᵥ v = (k : K) • v → E ^ m *ᵥ v = 0 → F ^ k *ᵥ v = 0 → v = 0 := by
  intro m
  induction m with
  | zero => intro k v _ h _; simpa using h
  | succ m ih =>
    intro k v hv hm hk
    have hk1 : F ^ (k + 1) *ᵥ v = 0 := by rw [pow_succ', ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_zero]
    have hk2 : F ^ (k + 1 + 1) *ᵥ v = 0 := by rw [pow_succ', ← Matrix.mulVec_mulVec, hk1, Matrix.mulVec_zero]
    have hEv : E *ᵥ v = 0 := by
      refine ih (k + 2) (E *ᵥ v) ?_ ?_ ?_
      · rw [H_E hHE hv]; push_cast; rfl
      · rw [Matrix.mulVec_mulVec, ← pow_succ]; exact hm
      · have := E_mulVec_F_pow_succ hEF hHF hv (k + 1)
        rw [hk2, hk1, Matrix.mulVec_zero, smul_zero, add_zero] at this
        exact this.symm
    have key : ∀ t : ℕ, t ≤ k → F ^ (k - t) *ᵥ v = 0 := by
      intro t
      induction t with
      | zero => intro _; simpa using hk
      | succ t iht =>
        intro ht
        have h1 := iht (by omega)
        obtain ⟨s, hs⟩ : ∃ s, k - t = s + 1 := ⟨k - t - 1, by omega⟩
        rw [hs] at h1
        have := E_mulVec_F_pow_succ hEF hHF hv s
        rw [h1, hEv, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add] at this
        have hc : ((s : K) + 1) * ((k : K) - s) ≠ 0 := by
          refine mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero s) ?_
          rw [sub_ne_zero]; exact_mod_cast (show k ≠ s by omega)
        rw [show k - (t + 1) = s by omega]
        exact (smul_eq_zero.1 this.symm).resolve_left hc
    simpa using key k le_rfl

theorem mem_eig {c : K} {x : Fin n → K} : x ∈ eigenspace (Matrix.toLin' H) c ↔ H *ᵥ x = c • x := by
  rw [mem_eigenspace_iff, Matrix.toLin'_apply]

theorem inj_of (hEF : E * F - F * E = H) (hHE : H * E - E * H = (2 : K) • E)
    (hHF : H * F - F * H = -((2 : K) • F)) (hE : IsNilpotent E) (k : ℕ) {x : Fin n → K}
    (hx : x ∈ eigenspace (Matrix.toLin' H) (k : K)) (h0 : F ^ k *ᵥ x = 0) : x = 0 := by
  obtain ⟨m, hm⟩ := hE
  exact inj_core hEF hHE hHF m k x (mem_eig.1 hx) (by rw [hm, Matrix.zero_mulVec]) h0

theorem maps_of (hHF : H * F - F * H = -((2 : K) • F)) (k : ℕ) {x : Fin n → K}
    (hx : x ∈ eigenspace (Matrix.toLin' H) (k : K)) : F ^ k *ᵥ x ∈ eigenspace (Matrix.toLin' H) (-(k : K)) := by
  rw [mem_eig, H_mulVec_F_pow hHF (mem_eig.1 hx)]; congr 1; ring

theorem bij (hEF : E * F - F * E = H) (hHE : H * E - E * H = (2 : K) • E)
    (hHF : H * F - F * H = -((2 : K) • F)) (hE : IsNilpotent E) (hF : IsNilpotent F) (k : ℕ) :
    Set.BijOn (fun x => F ^ k *ᵥ x) (eigenspace (Matrix.toLin' H) (k : K))
      (eigenspace (Matrix.toLin' H) (-(k : K))) := by
  have hEF' : F * E - E * F = -H := by rw [← hEF]; abel
  have hHE' : -H * F - F * -H = (2 : K) • F := by
    rw [Matrix.neg_mul, Matrix.mul_neg, ← neg_sub', hHF, neg_neg]
  have hHF' : -H * E - E * -H = -((2 : K) • E) := by
    rw [Matrix.neg_mul, Matrix.mul_neg, ← neg_sub', hHE]
  have eqv : ∀ c : K, eigenspace (Matrix.toLin' (-H)) c = eigenspace (Matrix.toLin' H) (-c) := by
    intro c; ext x; rw [mem_eig, mem_eig, Matrix.neg_mulVec, neg_smul, neg_eq_iff_eq_neg]
  have mF : ∀ x ∈ eigenspace (Matrix.toLin' H) (k : K), Matrix.toLin' (F ^ k) x ∈
      eigenspace (Matrix.toLin' H) (-(k : K)) := fun x hx => by
    rw [Matrix.toLin'_apply]; exact maps_of hHF k hx
  have mE : ∀ x ∈ eigenspace (Matrix.toLin' H) (-(k : K)), Matrix.toLin' (E ^ k) x ∈
      eigenspace (Matrix.toLin' H) (k : K) := fun x hx => by
    rw [Matrix.toLin'_apply, ← neg_neg (k : K), ← eqv]; rw [← eqv] at hx; exact maps_of hHF' k hx
  let fF := ((Matrix.toLin' (F ^ k)).domRestrict (eigenspace (Matrix.toLin' H) (k : K))).codRestrict
    (eigenspace (Matrix.toLin' H) (-(k : K))) (fun x => mF x.1 x.2)
  let fE := ((Matrix.toLin' (E ^ k)).domRestrict (eigenspace (Matrix.toLin' H) (-(k : K)))).codRestrict
    (eigenspace (Matrix.toLin' H) (k : K)) (fun x => mE x.1 x.2)
  have iF : Function.Injective fF := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : F ^ k *ᵥ x.1 = 0 := by
      have := congrArg Subtype.val hx
      change Matrix.toLin' (F ^ k) x.1 = 0 at this; rwa [Matrix.toLin'_apply] at this
    exact Subtype.ext (inj_of hEF hHE hHF hE k x.2 h0)
  have iE : Function.Injective fE := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : E ^ k *ᵥ x.1 = 0 := by
      have := congrArg Subtype.val hx
      change Matrix.toLin' (E ^ k) x.1 = 0 at this; rwa [Matrix.toLin'_apply] at this
    have hx2 : x.1 ∈ eigenspace (Matrix.toLin' (-H)) (k : K) := by rw [eqv]; exact x.2
    exact Subtype.ext (inj_of hEF' hHE' hHF' hF k hx2 h0)
  have d := le_antisymm (LinearMap.finrank_le_finrank_of_injective iF)
    (LinearMap.finrank_le_finrank_of_injective iE)
  have sF : Function.Surjective fF := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).1 iF
  refine ⟨fun x hx => maps_of hHF k hx, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · have := iF (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext (by change Matrix.toLin' (F ^ k) x = Matrix.toLin' (F ^ k) y; rw [Matrix.toLin'_apply, Matrix.toLin'_apply]; exact hxy))
    exact congrArg Subtype.val this
  · obtain ⟨x, hx⟩ := sF ⟨y, hy⟩
    refine ⟨x.1, x.2, ?_⟩
    have := congrArg Subtype.val hx
    change Matrix.toLin' (F ^ k) x.1 = y at this; rwa [Matrix.toLin'_apply] at this

end SemistableCompatibility.Sl2TripleEigenspaces
end
section

open scoped Matrix
open Module.End

namespace SemistableCompatibility.KroneckerVector
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {n m : ℕ}

def kv (a : Fin n → K) (b : Fin m → K) : Fin (n * m) → K :=
  fun r => a (finProdFinEquiv.symm r).1 * b (finProdFinEquiv.symm r).2

theorem kronecker_mulVec_vecTensor (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin m) (Fin m) K) (a : Fin n → K)
    (b : Fin m → K) : SemistableCompatibility.reindexedKronecker₂ A B *ᵥ kv a b = kv (A *ᵥ a) (B *ᵥ b) := by
  funext r
  simp only [SemistableCompatibility.reindexedKronecker₂, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, kv]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply]; ring

theorem vecTensor_add_left (a a' : Fin n → K) (b : Fin m → K) : kv (a + a') b = kv a b + kv a' b := by
  funext r; simp [kv, add_mul]
theorem vecTensor_add_right (a : Fin n → K) (b b' : Fin m → K) : kv a (b + b') = kv a b + kv a b' := by
  funext r; simp [kv, mul_add]
theorem vecTensor_smul_left (c : K) (a : Fin n → K) (b : Fin m → K) : kv (c • a) b = c • kv a b := by
  funext r; simp [kv, mul_assoc]
theorem vecTensor_smul_right (c : K) (a : Fin n → K) (b : Fin m → K) : kv a (c • b) = c • kv a b := by
  funext r; simp [kv]; ring
theorem vecTensor_zero_left (b : Fin m → K) : kv (0 : Fin n → K) b = 0 := by funext r; simp [kv]
theorem vecTensor_zero_right (a : Fin n → K) : kv a (0 : Fin m → K) = 0 := by funext r; simp [kv]

theorem vecTensor_single_single (r : Fin (n * m)) :
    kv (Pi.single (finProdFinEquiv.symm r).1 (1 : K)) (Pi.single (finProdFinEquiv.symm r).2 (1 : K)) =
      Pi.single r 1 := by
  funext r'
  simp only [kv, Pi.single_apply]
  by_cases h1 : r' = r
  · subst h1; simp
  · have : finProdFinEquiv.symm r' ≠ finProdFinEquiv.symm r := finProdFinEquiv.symm.injective.ne h1
    rw [Ne, Prod.ext_iff] at this
    rw [if_neg h1]
    split_ifs <;> simp_all

theorem matrix_ext_of_mulVec_vecTensor {A B : Matrix (Fin (n * m)) (Fin (n * m)) K}
    (h : ∀ a b, A *ᵥ kv a b = B *ᵥ kv a b) : A = B := by
  apply Matrix.toLin'.injective
  refine (Pi.basisFun K (Fin (n * m))).ext fun r => ?_
  rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, ← vecTensor_single_single]
  exact h _ _

theorem kronecker_mul_kronecker₂ (A C : Matrix (Fin n) (Fin n) K) (B D : Matrix (Fin m) (Fin m) K) :
    SemistableCompatibility.reindexedKronecker₂ A B * SemistableCompatibility.reindexedKronecker₂ C D = SemistableCompatibility.reindexedKronecker₂ (A * C) (B * D) :=
  matrix_ext_of_mulVec_vecTensor fun a b => by
    rw [← Matrix.mulVec_mulVec, kronecker_mulVec_vecTensor, kronecker_mulVec_vecTensor, kronecker_mulVec_vecTensor, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]

theorem kronecker_fin_sub_left (A A' : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin m) (Fin m) K) :
    SemistableCompatibility.reindexedKronecker₂ (A - A') B = SemistableCompatibility.reindexedKronecker₂ A B - SemistableCompatibility.reindexedKronecker₂ A' B :=
  matrix_ext_of_mulVec_vecTensor fun a b => by
    rw [Matrix.sub_mulVec, kronecker_mulVec_vecTensor, kronecker_mulVec_vecTensor, kronecker_mulVec_vecTensor, Matrix.sub_mulVec, sub_eq_add_neg,
      vecTensor_add_left, ← neg_one_smul K (A' *ᵥ a), vecTensor_smul_left, neg_one_smul, ← sub_eq_add_neg]

theorem kronecker_fin_sub_right (A : Matrix (Fin n) (Fin n) K) (B B' : Matrix (Fin m) (Fin m) K) :
    SemistableCompatibility.reindexedKronecker₂ A (B - B') = SemistableCompatibility.reindexedKronecker₂ A B - SemistableCompatibility.reindexedKronecker₂ A B' :=
  matrix_ext_of_mulVec_vecTensor fun a b => by
    rw [Matrix.sub_mulVec, kronecker_mulVec_vecTensor, kronecker_mulVec_vecTensor, kronecker_mulVec_vecTensor, Matrix.sub_mulVec, sub_eq_add_neg,
      vecTensor_add_right, ← neg_one_smul K (B' *ᵥ b), vecTensor_smul_right, neg_one_smul, ← sub_eq_add_neg]

theorem kronecker_smul_left₂ (c : K) (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin m) (Fin m) K) :
    SemistableCompatibility.reindexedKronecker₂ (c • A) B = c • SemistableCompatibility.reindexedKronecker₂ A B :=
  matrix_ext_of_mulVec_vecTensor fun a b => by
    rw [Matrix.smul_mulVec, kronecker_mulVec_vecTensor, kronecker_mulVec_vecTensor, Matrix.smul_mulVec, vecTensor_smul_left]

theorem kronecker_smul_right₂ (c : K) (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin m) (Fin m) K) :
    SemistableCompatibility.reindexedKronecker₂ A (c • B) = c • SemistableCompatibility.reindexedKronecker₂ A B :=
  matrix_ext_of_mulVec_vecTensor fun a b => by
    rw [Matrix.smul_mulVec, kronecker_mulVec_vecTensor, kronecker_mulVec_vecTensor, Matrix.smul_mulVec, vecTensor_smul_right]

theorem kronecker_zero_left (B : Matrix (Fin m) (Fin m) K) : SemistableCompatibility.reindexedKronecker₂ (0 : Matrix (Fin n) (Fin n) K) B = 0 :=
  matrix_ext_of_mulVec_vecTensor fun a b => by rw [kronecker_mulVec_vecTensor, Matrix.zero_mulVec, Matrix.zero_mulVec, vecTensor_zero_left]

theorem kronecker_zero_right (A : Matrix (Fin n) (Fin n) K) : SemistableCompatibility.reindexedKronecker₂ A (0 : Matrix (Fin m) (Fin m) K) = 0 :=
  matrix_ext_of_mulVec_vecTensor fun a b => by rw [kronecker_mulVec_vecTensor, Matrix.zero_mulVec, Matrix.zero_mulVec, vecTensor_zero_right]

theorem kronecker_one_one : SemistableCompatibility.reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) K) (1 : Matrix (Fin m) (Fin m) K) = 1 :=
  matrix_ext_of_mulVec_vecTensor fun a b => by rw [kronecker_mulVec_vecTensor, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]

end SemistableCompatibility.KroneckerVector
end
section

open scoped Matrix
open Module.End SemistableCompatibility.KroneckerVector

namespace SemistableCompatibility.KroneckerNilpotentBijective
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {n m : ℕ}

theorem kronecker_fin_neg_left (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin m) (Fin m) K) :
    SemistableCompatibility.reindexedKronecker₂ (-A) B = -SemistableCompatibility.reindexedKronecker₂ A B := by
  rw [← neg_one_smul K A, kronecker_smul_left₂, neg_one_smul]

theorem kronecker_fin_neg_right (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin m) (Fin m) K) :
    SemistableCompatibility.reindexedKronecker₂ A (-B) = -SemistableCompatibility.reindexedKronecker₂ A B := by
  rw [← neg_one_smul K B, kronecker_smul_right₂, neg_one_smul]

theorem commutator_kronecker_sum (A B : Matrix (Fin n) (Fin n) K) (A' B' : Matrix (Fin m) (Fin m) K) :
    (SemistableCompatibility.reindexedKronecker₂ A 1 + SemistableCompatibility.reindexedKronecker₂ 1 A') * (SemistableCompatibility.reindexedKronecker₂ B 1 + SemistableCompatibility.reindexedKronecker₂ 1 B') - (SemistableCompatibility.reindexedKronecker₂ B 1 + SemistableCompatibility.reindexedKronecker₂ 1 B') * (SemistableCompatibility.reindexedKronecker₂ A 1 + SemistableCompatibility.reindexedKronecker₂ 1 A') =
      SemistableCompatibility.reindexedKronecker₂ (A * B - B * A) 1 + SemistableCompatibility.reindexedKronecker₂ 1 (A' * B' - B' * A') := by
  simp only [add_mul, mul_add, kronecker_mul_kronecker₂, Matrix.mul_one, Matrix.one_mul, kronecker_fin_sub_left, kronecker_fin_sub_right]
  abel

theorem kronecker_one_pow (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    SemistableCompatibility.reindexedKronecker₂ A (1 : Matrix (Fin m) (Fin m) K) ^ k = SemistableCompatibility.reindexedKronecker₂ (A ^ k) 1 := by
  induction k with
  | zero => rw [pow_zero, pow_zero, kronecker_one_one]
  | succ k ih => rw [pow_succ, ih, kronecker_mul_kronecker₂, Matrix.mul_one, ← pow_succ]

theorem one_kronecker_pow (A : Matrix (Fin m) (Fin m) K) (k : ℕ) :
    SemistableCompatibility.reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) K) A ^ k = SemistableCompatibility.reindexedKronecker₂ 1 (A ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, kronecker_one_one]
  | succ k ih => rw [pow_succ, ih, kronecker_mul_kronecker₂, Matrix.mul_one, ← pow_succ]

theorem nil_T {A : Matrix (Fin n) (Fin n) K} {A' : Matrix (Fin m) (Fin m) K} (h : IsNilpotent A)
    (h' : IsNilpotent A') : IsNilpotent (SemistableCompatibility.reindexedKronecker₂ A 1 + SemistableCompatibility.reindexedKronecker₂ 1 A') := by
  have c : Commute (SemistableCompatibility.reindexedKronecker₂ A (1 : Matrix (Fin m) (Fin m) K)) (SemistableCompatibility.reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) K) A') := by
    show _ * _ = _ * _
    rw [kronecker_mul_kronecker₂, kronecker_mul_kronecker₂, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  exact c.isNilpotent_add ⟨k, by rw [kronecker_one_pow, hk, kronecker_zero_left]⟩
    ⟨k', by rw [one_kronecker_pow, hk', kronecker_zero_right]⟩

variable [CharZero K]

theorem tens_bij {E F H : Matrix (Fin n) (Fin n) K} {E' F' H' : Matrix (Fin m) (Fin m) K}
    (r1 : E * F - F * E = H) (r2 : H * E - E * H = (2 : K) • E) (r3 : H * F - F * H = -((2 : K) • F))
    (s1 : E' * F' - F' * E' = H') (s2 : H' * E' - E' * H' = (2 : K) • E')
    (s3 : H' * F' - F' * H' = -((2 : K) • F')) (nE : IsNilpotent E) (nF : IsNilpotent F)
    (nE' : IsNilpotent E') (nF' : IsNilpotent F') (k : ℕ) :
    Set.BijOn (fun x => (SemistableCompatibility.reindexedKronecker₂ F 1 + SemistableCompatibility.reindexedKronecker₂ 1 F') ^ k *ᵥ x)
      (eigenspace (Matrix.toLin' (SemistableCompatibility.reindexedKronecker₂ H 1 + SemistableCompatibility.reindexedKronecker₂ 1 H')) (k : K))
      (eigenspace (Matrix.toLin' (SemistableCompatibility.reindexedKronecker₂ H 1 + SemistableCompatibility.reindexedKronecker₂ 1 H')) (-(k : K))) := by
  refine SemistableCompatibility.Sl2TripleEigenspaces.bij ?_ ?_ ?_ (nil_T nE nE') (nil_T nF nF') k
  · rw [commutator_kronecker_sum, r1, s1]
  · rw [commutator_kronecker_sum, r2, s2, kronecker_smul_left₂, kronecker_smul_right₂, smul_add]
  · rw [commutator_kronecker_sum, r3, s3, kronecker_fin_neg_left, kronecker_fin_neg_right, kronecker_smul_left₂, kronecker_smul_right₂, smul_add, neg_add]

end SemistableCompatibility.KroneckerNilpotentBijective
end
section

open scoped Matrix
open Module.End SemistableCompatibility.KroneckerVector

namespace SemistableCompatibility.KroneckerWeightSpace
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {n m : ℕ}

def vecTensorRightLinear (b : Fin m → K) : (Fin n → K) →ₗ[K] (Fin (n * m) → K) where
  toFun a := kv a b
  map_add' a a' := vecTensor_add_left a a' b
  map_smul' c a := vecTensor_smul_left c a b

def vecTensorLeftLinear (a : Fin n → K) : (Fin m → K) →ₗ[K] (Fin (n * m) → K) where
  toFun b := kv a b
  map_add' b b' := vecTensor_add_right a b b'
  map_smul' c b := vecTensor_smul_right c a b

def Wsp (V : ℤ → Submodule K (Fin n → K)) (V' : ℤ → Submodule K (Fin m → K)) (k : ℤ) :
    Submodule K (Fin (n * m) → K) :=
  Submodule.span K {v | ∃ i j a b, i + j = k ∧ a ∈ V i ∧ b ∈ V' j ∧ v = kv a b}

variable {V : ℤ → Submodule K (Fin n → K)} {V' : ℤ → Submodule K (Fin m → K)}

theorem Wsp_le {k : ℤ} {T : Submodule K (Fin (n * m) → K)}
    (h : ∀ i j a b, i + j = k → a ∈ V i → b ∈ V' j → kv a b ∈ T) : Wsp V V' k ≤ T := by
  rw [Wsp, Submodule.span_le]
  rintro v ⟨i, j, a, b, hk, ha, hb, rfl⟩
  exact h i j a b hk ha hb

theorem Wsp_eig {H : Matrix (Fin n) (Fin n) K} {H' : Matrix (Fin m) (Fin m) K}
    (hH : ∀ j, ∀ x ∈ V j, H *ᵥ x = (j : K) • x) (hH' : ∀ j, ∀ x ∈ V' j, H' *ᵥ x = (j : K) • x) (k : ℤ) :
    Wsp V V' k ≤ eigenspace (Matrix.toLin' (SemistableCompatibility.reindexedKronecker₂ H 1 + SemistableCompatibility.reindexedKronecker₂ 1 H')) (k : K) :=
  Wsp_le fun i j a b hk ha hb => by
    rw [mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.add_mulVec, kronecker_mulVec_vecTensor, kronecker_mulVec_vecTensor, hH i a ha,
      hH' j b hb, Matrix.one_mulVec, Matrix.one_mulVec, vecTensor_smul_left, vecTensor_smul_right, ← add_smul, ← hk]
    push_cast; rfl

theorem Wsp_top (tV : iSup V = ⊤) (tV' : iSup V' = ⊤) : (⨆ k, Wsp V V' k) = ⊤ := by
  set S := ⨆ k, Wsp V V' k
  have key : ∀ a b, kv a b ∈ S := by
    intro a b
    have ha : a ∈ ⨆ i, V i := by rw [tV]; trivial
    refine Submodule.iSup_induction V (motive := fun a => kv a b ∈ S) ha ?_ (by rw [vecTensor_zero_left]; exact S.zero_mem)
      (fun x y hx hy => by rw [vecTensor_add_left]; exact S.add_mem hx hy)
    intro i a ha
    have hb : b ∈ ⨆ j, V' j := by rw [tV']; trivial
    refine Submodule.iSup_induction V' (motive := fun b => kv a b ∈ S) hb ?_
      (by rw [vecTensor_zero_right]; exact S.zero_mem) (fun x y hx hy => by rw [vecTensor_add_right]; exact S.add_mem hx hy)
    intro j b hb
    exact (le_iSup (fun k => Wsp V V' k) (i + j)) (Submodule.subset_span ⟨i, j, a, b, rfl, ha, hb, rfl⟩)
  refine eq_top_iff.2 ?_
  rw [← (Pi.basisFun K (Fin (n * m))).span_eq, Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  rw [Pi.basisFun_apply, ← vecTensor_single_single]
  exact key _ _

variable [CharZero K]

theorem Wsp_eq {H : Matrix (Fin n) (Fin n) K} {H' : Matrix (Fin m) (Fin m) K}
    (hH : ∀ j, ∀ x ∈ V j, H *ᵥ x = (j : K) • x) (hH' : ∀ j, ∀ x ∈ V' j, H' *ᵥ x = (j : K) • x)
    (tV : iSup V = ⊤) (tV' : iSup V' = ⊤) (k : ℤ) :
    Wsp V V' k = eigenspace (Matrix.toLin' (SemistableCompatibility.reindexedKronecker₂ H 1 + SemistableCompatibility.reindexedKronecker₂ 1 H')) (k : K) := by
  have hI : iSupIndep fun k : ℤ => eigenspace (Matrix.toLin' (SemistableCompatibility.reindexedKronecker₂ H 1 + SemistableCompatibility.reindexedKronecker₂ 1 H')) (k : K) :=
    (eigenspaces_iSupIndep _).comp Int.cast_injective
  exact congrFun ((hI.le_iff_eq_of_iSup_eq_top (Wsp_top tV tV')).1 fun k => Wsp_eig hH hH' k) k

end SemistableCompatibility.KroneckerWeightSpace
end
section

open scoped Matrix
open PadicHodge Module.End SemistableCompatibility.KroneckerVector SemistableCompatibility.KroneckerWeightSpace

namespace SemistableCompatibility.KroneckerLefschetz
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

theorem kv_mem_maxGenEigenspace_kronecker {Φ : Matrix (Fin n) (Fin n) (Qp p)} {Φ' : Matrix (Fin m) (Fin m) (Qp p)} {α β : Qp p}
    {a : Fin n → Qp p} {b : Fin m → Qp p} (ha : a ∈ maxGenEigenspace (Matrix.toLin' Φ) α)
    (hb : b ∈ maxGenEigenspace (Matrix.toLin' Φ') β) :
    kv a b ∈ maxGenEigenspace (Matrix.toLin' (SemistableCompatibility.reindexedKronecker₂ Φ Φ')) (α * β) := by
  have c : Commute (Matrix.toLin' (SemistableCompatibility.reindexedKronecker₂ Φ (1 : Matrix (Fin m) (Fin m) (Qp p))))
      (Matrix.toLin' (SemistableCompatibility.reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) (Qp p)) Φ')) :=
    PhiModuleTheory.G.ProductPurity.lin_comm (by rw [kronecker_mul_kronecker₂, kronecker_mul_kronecker₂, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul])
  have e : Matrix.toLin' (SemistableCompatibility.reindexedKronecker₂ Φ (1 : Matrix (Fin m) (Fin m) (Qp p))) *
      Matrix.toLin' (SemistableCompatibility.reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) (Qp p)) Φ') = Matrix.toLin' (SemistableCompatibility.reindexedKronecker₂ Φ Φ') := by
    rw [← (show SemistableCompatibility.reindexedKronecker₂ Φ (1 : Matrix (Fin m) (Fin m) (Qp p)) * SemistableCompatibility.reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) (Qp p)) Φ' =
      SemistableCompatibility.reindexedKronecker₂ Φ Φ' by rw [kronecker_mul_kronecker₂, Matrix.mul_one, Matrix.one_mul])]
    exact (Matrix.toLin'_mul _ _).symm
  rw [← e]
  refine PhiModuleTheory.G.ProductPurity.max_mul c α β (Submodule.mem_inf.2 ⟨?_, ?_⟩)
  · rw [PhiModuleTheory.G.WeightSpaceShift.mem_maxGenEigenspace_toLin_iff] at ha ⊢
    obtain ⟨k, hk⟩ := ha
    refine ⟨k, ?_⟩
    have : SemistableCompatibility.reindexedKronecker₂ Φ (1 : Matrix (Fin m) (Fin m) (Qp p)) - α • 1 = SemistableCompatibility.reindexedKronecker₂ (Φ - α • 1) 1 := by
      rw [kronecker_fin_sub_left, kronecker_smul_left₂, kronecker_one_one]
    rw [this, SemistableCompatibility.KroneckerNilpotentBijective.kronecker_one_pow, kronecker_mulVec_vecTensor, hk, vecTensor_zero_left]
  · rw [PhiModuleTheory.G.WeightSpaceShift.mem_maxGenEigenspace_toLin_iff] at hb ⊢
    obtain ⟨k, hk⟩ := hb
    refine ⟨k, ?_⟩
    have : SemistableCompatibility.reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) (Qp p)) Φ' - β • 1 = SemistableCompatibility.reindexedKronecker₂ 1 (Φ' - β • 1) := by
      rw [kronecker_fin_sub_right, kronecker_smul_right₂, kronecker_one_one]
    rw [this, SemistableCompatibility.KroneckerNilpotentBijective.one_kronecker_pow, kronecker_mulVec_vecTensor, hk, vecTensor_zero_right]

theorem kv_mem_weightSpace_kronecker (ι : Qp p ≃+* ℂ) {Φ : Matrix (Fin n) (Fin n) (Qp p)} {Φ' : Matrix (Fin m) (Fin m) (Qp p)}
    {c c' : ℝ} {a : Fin n → Qp p} {b : Fin m → Qp p} (ha : a ∈ weightSpace₃ ι Φ c) (hb : b ∈ weightSpace₃ ι Φ' c') :
    kv a b ∈ weightSpace₃ ι (SemistableCompatibility.reindexedKronecker₂ Φ Φ') (c * c') := by
  have s1 : ∀ β : Qp p, ‖ι β‖ ^ 2 = c' → ∀ y ∈ maxGenEigenspace (Matrix.toLin' Φ') β,
      weightSpace₃ ι Φ c ≤ (weightSpace₃ ι (SemistableCompatibility.reindexedKronecker₂ Φ Φ') (c * c')).comap (vecTensorRightLinear y) := fun β hβ y hy =>
    iSup₂_le fun α (hα : ‖ι α‖ ^ 2 = c) x hx => by
      rw [Submodule.mem_comap]
      exact PhiModuleTheory.G.GenEigenspaceWeightBound.gE_le_wt ι _ (by rw [map_mul, norm_mul, mul_pow, hα, hβ]) (kv_mem_maxGenEigenspace_kronecker hx hy)
  have s2 : weightSpace₃ ι Φ' c' ≤ (weightSpace₃ ι (SemistableCompatibility.reindexedKronecker₂ Φ Φ') (c * c')).comap (vecTensorLeftLinear a) :=
    iSup₂_le fun β (hβ : ‖ι β‖ ^ 2 = c') y hy => by
      rw [Submodule.mem_comap]; exact s1 β hβ y hy ha
  exact s2 hb

theorem inj_pow {Q : ℝ} (hQ : 1 < Q) (w : ℤ) : Function.Injective fun i : ℤ => Q ^ (w + i) := fun a b e => by
  have := zpow_right_injective₀ (by linarith : 0 < Q) hQ.ne' e
  simpa using this

theorem lefschetz_weightSpaces_of_purePair (ι : Qp p ≃+* ℂ) {q : Qp p} (hq : 1 < ‖ι q‖) {w : ℤ} {Φ N : Matrix (Fin n) (Fin n) (Qp p)}
    (hN : Φ * N = q⁻¹ • (N * Φ)) (hP : PurePair ι ‖ι q‖ w Φ N) :
    SemistableCompatibility.GradedLefschetzSplitting.GradedLefschetzData (fun j : ℤ => weightSpace₃ ι Φ (‖ι q‖ ^ (w + j))) N where
  ind := (PhiModuleTheory.G.GenEigenspaceWeightBound.wt_indep ι Φ).comp (inj_pow hq w)
  top := hP.1
  sh _ _ hx := PhiModuleTheory.G.MonodromyWeightShift.N_shift hq hN hx
  lefschetzBijOn k := PhiModuleTheory.G.MonodromyWeightShift.bij hP k

end SemistableCompatibility.KroneckerLefschetz
end
section

open scoped Matrix
open PadicHodge Module.End SemistableCompatibility.KroneckerVector SemistableCompatibility.KroneckerWeightSpace

namespace SemistableCompatibility.PureKroneckerProduct
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

theorem purePair_kronecker (ι : Qp p ≃+* ℂ) {q : Qp p} (hq : 1 < ‖ι q‖) {w w' : ℤ}
    {Φ N : Matrix (Fin n) (Fin n) (Qp p)} {Φ' N' : Matrix (Fin m) (Fin m) (Qp p)}
    (hN : Φ * N = q⁻¹ • (N * Φ)) (hN' : Φ' * N' = q⁻¹ • (N' * Φ')) (hP : PurePair ι ‖ι q‖ w Φ N)
    (hP' : PurePair ι ‖ι q‖ w' Φ' N') :
    PurePair ι ‖ι q‖ (w + w') (SemistableCompatibility.reindexedKronecker₂ Φ Φ') (SemistableCompatibility.reindexedKronecker₂ N 1 + SemistableCompatibility.reindexedKronecker₂ 1 N') := by
  have L := SemistableCompatibility.KroneckerLefschetz.lefschetz_weightSpaces_of_purePair ι hq hN hP
  have L' := SemistableCompatibility.KroneckerLefschetz.lefschetz_weightSpaces_of_purePair ι hq hN' hP'
  obtain ⟨E, H, r1, r2, r3, nE, nF, hH⟩ := SemistableCompatibility.NilpotentSlTwoTriple.sl2 L
  obtain ⟨E', H', s1, s2, s3, nE', nF', hH'⟩ := SemistableCompatibility.NilpotentSlTwoTriple.sl2 L'
  have hQ0 : ‖ι q‖ ≠ 0 := (zero_lt_one.trans hq).ne'
  have eqW : ∀ k : ℤ, Wsp (fun j : ℤ => weightSpace₃ ι Φ (‖ι q‖ ^ (w + j))) (fun j : ℤ => weightSpace₃ ι Φ' (‖ι q‖ ^ (w' + j))) k =
      weightSpace₃ ι (SemistableCompatibility.reindexedKronecker₂ Φ Φ') (‖ι q‖ ^ (w + w' + k)) :=
    PhiModuleTheory.G.GenEigenspaceWeightBound.wt_eq (fun k : ℤ => ‖ι q‖ ^ (w + w' + k)) (SemistableCompatibility.KroneckerLefschetz.inj_pow hq (w + w')) _
      (fun k => Wsp_le fun i j a b hk ha hb => by
        have := SemistableCompatibility.KroneckerLefschetz.kv_mem_weightSpace_kronecker ι ha hb
        rwa [← zpow_add₀ hQ0, show w + i + (w' + j) = w + w' + k by omega] at this)
      (Wsp_top L.top L'.top)
  have eqE := Wsp_eq hH hH' L.top L'.top
  refine ⟨?_, fun k => ?_⟩
  · simp_rw [← eqW]; exact Wsp_top L.top L'.top
  · have b := SemistableCompatibility.KroneckerNilpotentBijective.tens_bij r1 r2 r3 s1 s2 s3 nE nF nE' nF' k
    rw [← eqW (k : ℤ), show w + w' - (k : ℤ) = w + w' + (-(k : ℤ)) by ring, ← eqW (-(k : ℤ)), eqE, eqE]
    push_cast; exact b

end SemistableCompatibility.PureKroneckerProduct

namespace SemistableCompatibility
theorem pureTensorProduct_of_weilDeligneLaws {p : ℕ} [Fact p.Prime] (hW : SemistableCompatibility.T.WeilDeligneLaws p) : SemistableCompatibility.T.PureTensorProduct p := by
  intro ι w w' n n' H ρ ρ' τ hT ⟨r, N, hr, hP⟩ ⟨r', N', hr', hP'⟩
  refine ⟨fun g => reindexedKronecker₂ (r g) (r' g), reindexedKronecker₂ N 1 + reindexedKronecker₂ 1 N', hW.tens n n' H ρ ρ' τ r N r' N' hT hr hr', ?_⟩
  intro g hg f hf hd
  have s := (hW.str n H ρ r N hr).2.2.2.1 g hg 0 f hd
  have s' := (hW.str n' H ρ' r' N' hr').2.2.2.1 g hg 0 f hd
  have hp : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have conv : ∀ {k : ℕ} {Φ M : Matrix (Fin k) (Fin k) (Qp p)},
      (p : Qp p) ^ f • (Φ * M) = (p : Qp p) ^ 0 • (M * Φ) → Φ * M = ((p : Qp p) ^ f)⁻¹ • (M * Φ) := by
    intro k Φ M h
    rw [pow_zero, one_smul] at h
    rw [← h, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hp), one_smul]
  have key : ‖ι ((p : Qp p) ^ f)‖ = (p : ℝ) ^ f := by
    rw [map_pow, map_natCast, norm_pow, Complex.norm_natCast]
  have hq : 1 < ‖ι ((p : Qp p) ^ f)‖ := by
    rw [key]; exact one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) hf.ne'
  have P1 := hP g hg f hf hd
  have P2 := hP' g hg f hf hd
  rw [← key] at P1 P2
  have := SemistableCompatibility.PureKroneckerProduct.purePair_kronecker ι hq (conv s) (conv s') P1 P2
  rwa [key] at this
end SemistableCompatibility
end
section

open scoped Matrix

noncomputable section
namespace SemistableCompatibility.I.RankTwoMonodromyRestriction

section lin
variable {F : Type} [Field F]

theorem sq_zero (N : Matrix (Fin 2) (Fin 2) F) (h : IsNilpotent N) : N * N = 0 := by
  have h1 : N.charpoly = Polynomial.X ^ 2 := by
    have := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
    rw [Fintype.card_fin] at this
    exact sub_eq_zero.1 this.eq_zero
  have h2 := Matrix.aeval_self_charpoly N
  rw [h1] at h2
  simpa [sq] using h2

def jordanBlockTwo₂ (F : Type) [Field F] : Matrix (Fin 2) (Fin 2) F := !![0, 1; 0, 0]

theorem jordanBlock_two_map_eq_jF : (jordanBlock₂ 2).map (Int.castRingHom F) = jordanBlockTwo₂ F := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jordanBlock₂, jordanBlockTwo₂]

theorem jF_ne_zero : jordanBlockTwo₂ F ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [jordanBlockTwo₂] at this

theorem exists_conj_jordanBlock_of_sq_eq_zero (N : Matrix (Fin 2) (Fin 2) F) (h0 : N * N = 0) (hN : N ≠ 0) :
    ∃ Z : GL (Fin 2) F, jordanBlockTwo₂ F * Z.val = Z.val * N := by
  have e00 := congrFun (congrFun h0 0) 0
  have e01 := congrFun (congrFun h0 0) 1
  have e10 := congrFun (congrFun h0 1) 0
  have e11 := congrFun (congrFun h0 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at e00 e01 e10 e11
  by_cases hb : N 0 1 = 0
  · have ha : N 0 0 = 0 := by rw [hb, zero_mul, add_zero] at e00; exact mul_self_eq_zero.1 e00
    have hd : N 1 1 = 0 := by rw [hb, mul_zero, zero_add] at e11; exact mul_self_eq_zero.1 e11
    have hc : N 1 0 ≠ 0 := by
      intro hc; apply hN; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; N 1 0, 0] ?_, ?_⟩
    · simp [Matrix.det_fin_two, hc]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [jordanBlockTwo₂, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hd]
  · refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; N 0 0, N 0 1] ?_, ?_⟩
    · simp [Matrix.det_fin_two, hb]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [jordanBlockTwo₂, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | linear_combination e00 | linear_combination -e00 | linear_combination e01 | linear_combination -e01
end lin

section wd
variable {p : ℕ} [Fact p.Prime]
open PadicHodge

theorem tyL_jordanBlock_of_isWD_ne_zero (hW : SemistableCompatibility.T.WeilDeligneLaws p) {H : Subgroup (Γ p)} {ρ : LRep p 2} {r : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)}
    {N : Matrix (Fin 2) (Fin 2) (Qp p)} (h : IsWeilDeligneRepOf H ρ r N) (hN : N ≠ 0) : TyL (jordanBlock₂ 2) H ρ := by
  obtain ⟨Z, hZ⟩ := exists_conj_jordanBlock_of_sq_eq_zero N (sq_zero N (hW.str 2 H ρ r N h).1) hN
  have h' := hW.conj 2 H ρ r N Z⁻¹ h
  have e : (Z⁻¹)⁻¹.val * N * (Z⁻¹).val = jordanBlockTwo₂ (Qp p) := by
    calc (Z⁻¹)⁻¹.val * N * (Z⁻¹).val = Z.val * N * (Z⁻¹).val := by rw [inv_inv]
      _ = jordanBlockTwo₂ _ * Z.val * (Z⁻¹).val := by rw [hZ]
      _ = jordanBlockTwo₂ _ := by rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  rw [e] at h'
  exact ⟨_, by rw [jordanBlock_two_map_eq_jF]; exact h'⟩

theorem not_jordanBlock_type_of_monodromy_zero (hW : SemistableCompatibility.T.WeilDeligneLaws p) {H : Subgroup (Γ p)} {ρ : LRep p 2} {r : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)}
    (h0 : IsWeilDeligneRepOf H ρ r 0) (h1 : TyL (jordanBlock₂ 2) H ρ) : False := by
  obtain ⟨r', h1⟩ := h1
  rw [jordanBlock_two_map_eq_jF] at h1
  obtain ⟨Y, hY, -⟩ := hW.uq 2 H ρ r 0 r' _ h0 h1
  apply jF_ne_zero (F := Qp p)
  calc jordanBlockTwo₂ _ = jordanBlockTwo₂ _ * Y.val * (Y⁻¹).val := by
        rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    _ = 0 := by rw [hY, Matrix.mul_zero, Matrix.zero_mul]

theorem wd_res {H H' : Subgroup (Γ p)} {ρ : LRep p 2} {r : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)}
    {N : Matrix (Fin 2) (Fin 2) (Qp p)} (hH' : IsOpen (H' : Set (Γ p))) (hle : H' ≤ H) (h : IsWeilDeligneRepOf H ρ r N) :
    IsWeilDeligneRepOf H' ρ (fun g => r (1⁻¹ * g * 1)) N :=
  ((local_admissibility_laws p).res 2 H H' ρ ρ 1 1 hH' (fun g hg => by simpa using hle hg) (fun g _ => by simp)).2.2.2.2 r N h

theorem tyL_jordanBlock_restrict {H H' : Subgroup (Γ p)} {ρ : LRep p 2} (hH' : IsOpen (H' : Set (Γ p))) (hle : H' ≤ H)
    (h : TyL (jordanBlock₂ 2) H ρ) : TyL (jordanBlock₂ 2) H' ρ := by
  obtain ⟨r, h⟩ := h
  exact ⟨_, wd_res hH' hle h⟩
end wd
end SemistableCompatibility.I.RankTwoMonodromyRestriction
end
end
section

open scoped Matrix
open PadicHodge

noncomputable section

namespace SemistableCompatibility
namespace RankTwoDualPurity
variable {p : ℕ} [Fact p.Prime]

def contragredientTwo (ρ : LRep p 2) : LRep p 2 := fun g => ⟨((ρ g)⁻¹.val)ᵀ, (ρ g).valᵀ,
    by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩

theorem det_rel (hW : SemistableCompatibility.T.WeilDeligneLaws p) {H : Subgroup (Γ p)} {ρ : LRep p 2}
    {r : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)} {N : Matrix (Fin 2) (Fin 2) (Qp p)} (h : IsWeilDeligneRepOf H ρ r N)
    (hdet : ∀ g ∈ H, (ρ g).val.det * ((epsL g : (Qp p)ˣ) : Qp p) = 1) {g : Γ p} (hg : g ∈ H) {f : ℕ}
    (hd : Deg g 0 f) : ∃ Y : GL (Fin 2) (Qp p),
      ((p : Qp p) ^ ((1 : ℤ) * PhiModuleTheory.G.WeilGroupDegree.weilDegree g) • r g) * Y.val = Y.val * (r g)⁻¹ᵀ := by
  have h1 := hW.dual 2 H ρ (contragredientTwo ρ) r N (fun g _ => rfl) h
  have h2 : IsWeilDeligneRepOf H (fun g => DeRhamReciprocity.N.CurveWithPrescribedPoles.RankTwoDualAdjugate.quarterTurnGL (Qp p) * ρ (1⁻¹ * g * 1) *
      (DeRhamReciprocity.N.CurveWithPrescribedPoles.RankTwoDualAdjugate.quarterTurnGL (Qp p))⁻¹) (fun g => r (1⁻¹ * g * 1)) N :=
    PadicHodge.W.wd_res h.1.1 (fun g hg => by simpa using hg) (fun g _ => rfl) h
  have h3 := PhiModuleTheory.G.wdTwist p 2 H _ (contragredientTwo ρ) 1 _ N (fun g hg => by
      show ((ρ g)⁻¹.val)ᵀ = ((epsL g ^ (1 : ℤ) : (Qp p)ˣ) : Qp p) •
        ((DeRhamReciprocity.N.CurveWithPrescribedPoles.RankTwoDualAdjugate.quarterTurnGL _).val * (ρ (1⁻¹ * g * 1)).val * (DeRhamReciprocity.N.CurveWithPrescribedPoles.RankTwoDualAdjugate.quarterTurnGL (Qp p))⁻¹.val)
      rw [DeRhamReciprocity.N.CurveWithPrescribedPoles.RankTwoDualAdjugate.dual_eq (ρ g) _ (hdet g hg), DeRhamReciprocity.N.CurveWithPrescribedPoles.RankTwoDualAdjugate.quarterTurnGL_val,
        DeRhamReciprocity.N.CurveWithPrescribedPoles.RankTwoDualAdjugate.quarterTurnGL_inv_val, zpow_one, inv_one, one_mul, mul_one]) h2
  obtain ⟨Y, -, hY⟩ := hW.uq 2 H (contragredientTwo ρ) _ _ _ _ h1 h3
  exact ⟨Y, by simpa using hY g hg ⟨0, f, hd⟩⟩


theorem p_ne : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem det_sq (hW : SemistableCompatibility.T.WeilDeligneLaws p) {H : Subgroup (Γ p)} {ρ : LRep p 2}
    {r : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)} {N : Matrix (Fin 2) (Fin 2) (Qp p)} (h : IsWeilDeligneRepOf H ρ r N)
    (hdet : ∀ g ∈ H, (ρ g).val.det * ((epsL g : (Qp p)ˣ) : Qp p) = 1) {g : Γ p} (hg : g ∈ H) {f : ℕ}
    (hd : Deg g 0 f) : (r g).det ^ 2 = ((p : Qp p) ^ f) ^ 2 := by
  obtain ⟨Y, hY⟩ := det_rel hW h hdet hg hd
  have hu : IsUnit (r g) := (hW.str 2 H ρ r N h).2.1 g hg ⟨0, f, hd⟩
  have hD : (r g).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  have hYd : Y.val.det ≠ 0 := (Matrix.isUnits_det_units Y).ne_zero
  have hc : (p : Qp p) ^ ((1 : ℤ) * PhiModuleTheory.G.WeilGroupDegree.weilDegree g) = ((p : Qp p) ^ f)⁻¹ := by
    rw [PhiModuleTheory.G.WeilGroupDegree.weilDegree_eq_sub hd]; simp [zpow_neg]
  rw [hc] at hY
  have e := congrArg Matrix.det hY
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Matrix.det_transpose, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', Fintype.card_fin] at e
  have e2 : ((p : Qp p) ^ f)⁻¹ ^ 2 * (r g).det = (r g).det⁻¹ := mul_right_cancel₀ hYd (by rw [e]; ring)
  have hq : ((p : Qp p) ^ f) ≠ 0 := pow_ne_zero _ p_ne
  field_simp at e2
  linear_combination e2

theorem det_norm (hW : SemistableCompatibility.T.WeilDeligneLaws p) (ι : Qp p ≃+* ℂ) {H : Subgroup (Γ p)} {ρ : LRep p 2}
    {r : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)} {N : Matrix (Fin 2) (Fin 2) (Qp p)} (h : IsWeilDeligneRepOf H ρ r N)
    (hdet : ∀ g ∈ H, (ρ g).val.det * ((epsL g : (Qp p)ˣ) : Qp p) = 1) {g : Γ p} (hg : g ∈ H) {f : ℕ}
    (hd : Deg g 0 f) : ‖ι (r g).det‖ = (p : ℝ) ^ f := by
  have e := congrArg (fun x => ‖ι x‖) (det_sq hW h hdet hg hd)
  simp only [map_pow, map_natCast, norm_pow, Complex.norm_natCast] at e
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 e

end RankTwoDualPurity
end SemistableCompatibility

namespace SemistableCompatibility
namespace RankTwoDualPurity
variable {p : ℕ} [Fact p.Prime]

theorem jordanBlock_two_map_ne_zero : (SemistableCompatibility.jordanBlock₂ 2).map (Int.castRingHom (Qp p)) ≠ 0 := by
  rw [PhiModuleTheory.G.SymmetricPowerHodgeTate.jblk_two_map_eq]
  intro h
  have := congrFun (congrFun h 0) 1
  simp at this

theorem exists_open_pureL_one_of_monodromy_ne_zero (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) (ι : Qp p ≃+* ℂ) {H₀ : Subgroup (Γ p)} {ρ : LRep p 2}
    {r : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)} {N : Matrix (Fin 2) (Fin 2) (Qp p)}
    (ho : IsOpen (H₀ : Set (Γ p))) (hr : IsWeilDeligneRepOf H₀ ρ r N) (hN0 : N ≠ 0)
    (hdet : ∀ g ∈ H₀, (ρ g).val.det * ((epsL g : (Qp p)ˣ) : Qp p) = 1) :
    ∃ H : Subgroup (Γ p), H ≤ H₀ ∧ IsOpen (H : Set (Γ p)) ∧ SemistableCompatibility.IsWeilDelignePure ι 1 H ρ := by
  obtain ⟨U, hUo, hU⟩ := (hW.str 2 H₀ ρ r _ hr).2.2.2.2
  have hHo : IsOpen ((H₀ ⊓ U : Subgroup (Γ p)) : Set (Γ p)) := ho.inter hUo
  have hr1 := PhiModuleTheory.G.GenericityFromPurity₂.wd_res hr inf_le_left hHo
  obtain ⟨g₀, hg₀, f₀, hf₀, hd₀⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open hHo
  have hn : ‖ι (r g₀).det‖ = ((p : ℝ) ^ f₀) ^ (1 : ℤ) := by
    rw [zpow_one]; exact RankTwoDualPurity.det_norm hW ι hr1 (fun g hg => hdet g hg.1) hg₀ hd₀
  exact ⟨_, inf_le_left, hHo, ((PhiModuleTheory.G.purityLaws_of_weilDeligneLaws p hN hW).two ι 1 _ ρ r _ f₀ g₀ hr1 hN0
    (fun g hg hd => hU g hg.2 hg.1 hd) hg₀ hf₀ hd₀ hn).1⟩

theorem pure_two (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) (ι : Qp p ≃+* ℂ) {H₀ : Subgroup (Γ p)} {ρ : LRep p 2}
    (ho : IsOpen (H₀ : Set (Γ p))) (hT : SemistableCompatibility.TyL (SemistableCompatibility.jordanBlock₂ 2) H₀ ρ)
    (hdet : ∀ g ∈ H₀, (ρ g).val.det * ((epsL g : (Qp p)ˣ) : Qp p) = 1) :
    ∃ H : Subgroup (Γ p), H ≤ H₀ ∧ IsOpen (H : Set (Γ p)) ∧ SemistableCompatibility.IsWeilDelignePure ι 1 H ρ := by
  obtain ⟨r, hr⟩ := hT
  exact exists_open_pureL_one_of_monodromy_ne_zero hN hW ι ho hr jordanBlock_two_map_ne_zero hdet

end RankTwoDualPurity
end SemistableCompatibility

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility.I.KummerCocycleJordanBlock
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

def zq (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* Qp p := (algebraMap ℚ_[p] (Qp p)).comp PadicInt.Coe.ringHom

theorem padicIntEmbedding_apply₂ (c : ℤ_[p]) : zq p c = (c : Qp p) := rfl

theorem pullL_dual_val (j : Qb →+* Ql p) (ρ : Rep 2 ℤ_[p]) (γ : Γ p) :
    (localPullbackRep j (EllipticTateModule.du ρ) γ).val = (((ρ (res j γ))⁻¹.val)ᵀ).map (zq p) := by
  ext a b
  simp [localPullbackRep, gen, EllipticTateModule.du, EllipticTateModule.zO, zq]

theorem epsL_eq_zq_ez (j : Qb →+* Ql p) (γ : Γ p) :
    ((epsL γ : (Qp p)ˣ) : Qp p) = zq p (EllipticTateModule.ez p (res j γ) : ℤ_[p]) := by
  rw [← eps_res j γ]
  rfl

def rq (j : Qb →+* Ql p) (ρ : Rep 2 ℤ_[p]) : LRep p 2 := fun γ =>
  Matrix.GeneralLinearGroup.map (zq p) (ρ (res j γ))

theorem pullL_du_eq_transpose_inv_rq (j : Qb →+* Ql p) (ρ : Rep 2 ℤ_[p]) (γ : Γ p) :
    (localPullbackRep j (EllipticTateModule.du ρ) γ).val = ((rq j ρ γ)⁻¹.val)ᵀ := by
  rw [pullL_dual_val, rq, ← map_inv]
  rfl

theorem rq_eq_transpose_inv_pullL_du (j : Qb →+* Ql p) (ρ : Rep 2 ℤ_[p]) (γ : Γ p) :
    (rq j ρ γ).val = ((localPullbackRep j (EllipticTateModule.du ρ) γ)⁻¹.val)ᵀ := by
  have h : (localPullbackRep j (EllipticTateModule.du ρ) γ).val * (rq j ρ γ).valᵀ = 1 := by
    rw [pullL_du_eq_transpose_inv_rq, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]
  rw [Matrix.coe_units_inv, Matrix.inv_eq_right_inv h, Matrix.transpose_transpose]

theorem rep_conj {H : Subgroup (Γ p)} {ρ ρ' : LRep p 2} (X : GL (Fin 2) (Qp p))
    (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) (ha : IsRepL H ρ) : IsRepL H ρ' := by
  obtain ⟨h0, h1, h2⟩ := ha
  refine ⟨h0, fun a ha b hb => ?_, ?_⟩
  · rw [h _ (H.mul_mem ha hb), h a ha, h b hb, h1 a ha b hb]; group
  · have : ContinuousOn (fun g => X.val * (ρ g).val * (X⁻¹).val) (H : Set (Γ p)) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn h2
    refine this.congr fun g hg => ?_
    rw [h g hg]; rfl

theorem rep_loc {M : Fld} {W : WeierstrassCurve Qb} {e} {ρ : Rep 2 ℤ_[p]} {P : Ideal Zb} {j : Qb →+* Ql p}
    (hO : EllipticTateModule.IsEllipticCurveOver M W) (hρ : EllipticTateModule.Tate M W e ρ) (hj : Ind j P) : IsRepL (localGaloisComap j M P) (localPullbackRep j (EllipticTateModule.du ρ)) := by
  have h := (((EllipticTateModule.L.existenceProperty M W hO).2.2.2.2 p).2 e ρ hρ).2.1
  have hle : loc M P ≤ Gal M := inf_le_right
  exact ((trans p).rep 2 P j M (EllipticTateModule.du ρ) hj hO.fd).1 ⟨fun a ha b hb => h.1 a (hle ha) b (hle hb),
    h.2.mono fun x hx => hle hx⟩

theorem rep_inf {H K : Subgroup (Γ p)} {ρ : LRep p 2} (hH : IsOpen (H : Set (Γ p))) (hK : IsRepL K ρ) :
    IsRepL (H ⊓ K) ρ :=
  ⟨by rw [Subgroup.coe_inf]; exact hH.inter hK.1, fun a ha b hb => hK.2.1 a ha.2 b hb.2,
    hK.2.2.mono fun _ hx => hx.2⟩

theorem conj_rq_val_eq_kummer_matrix (j : Qb →+* Ql p) (ρ : Rep 2 ℤ_[p]) (X : GL (Fin 2) ℤ_[p]) (c : ℤ_[p]) (γ : Γ p)
    (h : (X * ρ (res j γ) * X⁻¹).val = !![(EllipticTateModule.ez p (res j γ) : ℤ_[p]), c; 0, 1]) :
    (Matrix.GeneralLinearGroup.map (zq p) X * rq j ρ γ * (Matrix.GeneralLinearGroup.map (zq p) X)⁻¹).val =
      !![((epsL γ : (Qp p)ˣ) : Qp p), (c : Qp p); 0, 1] := by
  have e1 : (Matrix.GeneralLinearGroup.map (zq p) X * rq j ρ γ * (Matrix.GeneralLinearGroup.map (zq p) X)⁻¹).val
      = (X * ρ (res j γ) * X⁻¹).val.map (zq p) := by
    rw [rq, ← map_inv, ← map_mul, ← map_mul]; rfl
  rw [e1, h, epsL_eq_zq_ez j γ]
  ext a b; fin_cases a <;> fin_cases b <;> simp [padicIntEmbedding_apply₂]

theorem neg_transpose_jordanBlock_two_ne_zero : -((jordanBlock₂ 2).map (Int.castRingHom (Qp p)))ᵀ ≠ 0 := by
  rw [RankTwoMonodromyRestriction.jordanBlock_two_map_eq_jF]; intro h
  have := congrFun (congrFun h 1) 0
  simp [RankTwoMonodromyRestriction.jordanBlockTwo₂] at this

end SemistableCompatibility.I.KummerCocycleJordanBlock
end
end
