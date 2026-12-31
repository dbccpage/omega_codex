import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.AllPlaces
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.NilpotentSkew
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.InducedIrreducible
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.FieldExtension
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.DualSemisimplePolarisation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.GrothendieckMonodromy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.RankTwoDeterminant
section
open scoped Classical
noncomputable section
namespace NonPolarizableAndCovers.DistinctWeightDifferences
open NonPolarizableAndCovers.DifferenceEntryParts

theorem mem_map_univ {n : ℕ} (a : Fin n → ℤ) (i : Fin n) : a i ∈ Finset.univ.val.map a :=
  Multiset.mem_map.2 ⟨i, (Finset.mem_val ▸ Finset.mem_univ _), rfl⟩

theorem inj_of_nodup {n : ℕ} {a : Fin n → ℤ} (h : (Finset.univ.val.map a).Nodup) : Function.Injective a := by
  intro i k e
  by_contra hne
  have := (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).1 h i ((Finset.mem_val ▸ Finset.mem_univ _)) k
    ((Finset.mem_val ▸ Finset.mem_univ _)) e
  exact hne this

theorem difF_cast_of_difM {C : Type*} [Field C] [CharZero C] {n : ℕ} {a : Fin n → ℤ} {M : Multiset ℤ} (hle : Finset.univ.val.map a ≤ M)
    (hD : HasDistinctDifferences M) : InjectiveDistinctDifferences (fun i => (a i : C)) := by
  have hnd : (Finset.univ.val.map a).Nodup := Multiset.nodup_of_le hle hD.1
  have hinj := inj_of_nodup hnd
  have hm : ∀ i, a i ∈ M := fun i => Multiset.mem_of_le hle (mem_map_univ a i)
  refine ⟨fun i k e => hinj (Int.cast_injective e), fun i k i' k' hik e => ?_⟩
  have e' : a i - a k = a i' - a k' := by simp only at e; exact_mod_cast e
  have h1 := hD.2 _ (hm i) _ (hm k) _ (hm i') _ (hm k') (fun h => hik (hinj h)) e'
  have hi : i = i' := hinj h1
  subst hi
  exact ⟨rfl, hinj (by linarith)⟩

theorem pair_inj {n m : ℕ} {a : Fin n → ℤ} {b : Fin m → ℤ}
    (hD : HasDistinctDifferences (Finset.univ.val.map a + Finset.univ.val.map b)) {i i' : Fin n} {k k' : Fin m}
    (e : a i + b k = a i' + b k') : i = i' ∧ k = k' := by
  obtain ⟨hna, hnb, hdis⟩ := Multiset.nodup_add.1 hD.1
  have ha := inj_of_nodup hna
  have hb := inj_of_nodup hnb
  by_cases h : a i = a i'
  · exact ⟨ha h, hb (by linarith)⟩
  · exfalso
    have h1 := hD.2 (a i) (Multiset.mem_add.2 (Or.inl (mem_map_univ a i))) (a i')
      (Multiset.mem_add.2 (Or.inl (mem_map_univ a i'))) (b k') (Multiset.mem_add.2 (Or.inr (mem_map_univ b k')))
      (b k) (Multiset.mem_add.2 (Or.inr (mem_map_univ b k))) h (by linarith)
    exact Multiset.disjoint_left.1 hdis (mem_map_univ a i) (h1 ▸ mem_map_univ b k')

theorem sym_inj {n : ℕ} {a : Fin n → ℤ} (hD : HasDistinctDifferences (Finset.univ.val.map a)) {i k i' k' : Fin n}
    (e : a i + a k = a i' + a k') : (i = i' ∧ k = k') ∨ (i = k' ∧ k = i') := by
  have ha := inj_of_nodup hD.1
  have hm : ∀ i, a i ∈ Finset.univ.val.map a := mem_map_univ a
  by_cases h : a i = a i'
  · exact Or.inl ⟨ha h, ha (by linarith)⟩
  · have h1 := hD.2 _ (hm i) _ (hm i') _ (hm k') _ (hm k) h (by linarith)
    exact Or.inr ⟨ha h1, ha (by linarith)⟩

end NonPolarizableAndCovers.DistinctWeightDifferences
end
end
section
open scoped Matrix Classical
open Matrix
noncomputable section
namespace NonPolarizableAndCovers.SymAltSurjection
variable {K : Type} [Field K] {n : ℕ}

def eS (a : ILe n) : Matrix (Fin n) (Fin n) K := single a.1.1 a.1.2 1 + if a.1.1 = a.1.2 then 0 else single a.1.2 a.1.1 1
def eA (a : ILt n) : Matrix (Fin n) (Fin n) K := single a.1.1 a.1.2 1 - single a.1.2 a.1.1 1

def symmetricMatrixSubmodule : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {Z | Zᵀ = Z}
  add_mem' {X Y} hX hY := by simp only [Set.mem_ofPred_eq, transpose_add] at *; rw [hX, hY]
  zero_mem' := transpose_zero
  smul_mem' c X hX := by simp only [Set.mem_ofPred_eq, transpose_smul] at *; rw [hX]
def alternatingMatrixSubmodule : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {Z | Zᵀ = -Z}
  add_mem' {X Y} hX hY := by simp only [Set.mem_ofPred_eq, transpose_add] at *; rw [hX, hY, neg_add]
  zero_mem' := by simp
  smul_mem' c X hX := by simp only [Set.mem_ofPred_eq, transpose_smul] at *; rw [hX, smul_neg]

def upperEntryLinearMap (a : ILe n) : Matrix (Fin n) (Fin n) K →ₗ[K] K where
  toFun M := M a.1.1 a.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def strictUpperEntryLinearMap (a : ILt n) : Matrix (Fin n) (Fin n) K →ₗ[K] K where
  toFun M := M a.1.1 a.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eS_mem_symmetricMatrixSubmodule (a : ILe n) : (eS a : Matrix (Fin n) (Fin n) K) ∈ symmetricMatrixSubmodule := by
  change (eS a)ᵀ = eS a
  unfold eS
  split_ifs with h
  · rw [add_zero, transpose_single, h]
  · rw [transpose_add, transpose_single, transpose_single, add_comm]

theorem eA_mem_alternatingMatrixSubmodule (a : ILt n) : (eA a : Matrix (Fin n) (Fin n) K) ∈ alternatingMatrixSubmodule := by
  change (eA a)ᵀ = -eA a
  unfold eA
  rw [transpose_sub, transpose_single, transpose_single, neg_sub]

theorem single_at (i k x y : Fin n) : (single i k (1 : K)) x y = if i = x ∧ k = y then 1 else 0 := rfl

theorem entS_eS (v u : ILe n) : upperEntryLinearMap v (eS u : Matrix (Fin n) (Fin n) K) = if v = u then 1 else 0 := by
  obtain ⟨⟨v1, v2⟩, hv⟩ := v
  obtain ⟨⟨u1, u2⟩, hu⟩ := u
  simp only at hv hu
  change ((single u1 u2 (1 : K) + if u1 = u2 then 0 else single u2 u1 1 : Matrix (Fin n) (Fin n) K)) v1 v2 =
    if (⟨(v1, v2), hv⟩ : ILe n) = ⟨(u1, u2), hu⟩ then 1 else 0
  have e : ((⟨(v1, v2), hv⟩ : ILe n) = ⟨(u1, u2), hu⟩) ↔ (u1 = v1 ∧ u2 = v2) := by
    rw [Subtype.mk.injEq, Prod.mk.injEq]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩
  rw [if_congr e rfl rfl, Matrix.add_apply, single_at]
  by_cases h3 : u1 = u2
  · rw [if_pos h3, Matrix.zero_apply, add_zero]
  · have h4 : ¬(u2 = v1 ∧ u1 = v2) := by
      rintro ⟨rfl, rfl⟩
      exact h3 (le_antisymm hu hv)
    rw [if_neg h3, single_at, if_neg h4, add_zero]

theorem entA_eA (v u : ILt n) : strictUpperEntryLinearMap v (eA u : Matrix (Fin n) (Fin n) K) = if v = u then 1 else 0 := by
  obtain ⟨⟨v1, v2⟩, hv⟩ := v
  obtain ⟨⟨u1, u2⟩, hu⟩ := u
  simp only at hv hu
  change ((single u1 u2 (1 : K) - single u2 u1 1 : Matrix (Fin n) (Fin n) K)) v1 v2 =
    if (⟨(v1, v2), hv⟩ : ILt n) = ⟨(u1, u2), hu⟩ then 1 else 0
  have e : ((⟨(v1, v2), hv⟩ : ILt n) = ⟨(u1, u2), hu⟩) ↔ (u1 = v1 ∧ u2 = v2) := by
    rw [Subtype.mk.injEq, Prod.mk.injEq]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩
  have h4 : ¬(u2 = v1 ∧ u1 = v2) := by
    rintro ⟨rfl, rfl⟩
    exact absurd (hu.trans hv) (lt_irrefl _)
  rw [if_congr e rfl rfl, Matrix.sub_apply, single_at, single_at, if_neg h4, sub_zero]

theorem eq_zero_of_symmetric_of_upperEntry_eq_zero (x : Matrix (Fin n) (Fin n) K) (hx : x ∈ symmetricMatrixSubmodule) (h : ∀ v : ILe n, upperEntryLinearMap v x = 0) : x = 0 := by
  change xᵀ = x at hx
  ext i k
  rcases le_total i k with hik | hki
  · exact h ⟨(i, k), hik⟩
  · rw [← hx, transpose_apply]; exact h ⟨(k, i), hki⟩

theorem eq_zero_of_alternating_of_strictUpperEntry_eq_zero [CharZero K] (x : Matrix (Fin n) (Fin n) K) (hx : x ∈ alternatingMatrixSubmodule) (h : ∀ v : ILt n, strictUpperEntryLinearMap v x = 0) :
    x = 0 := by
  change xᵀ = -x at hx
  ext i k
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact h ⟨(i, k), hik⟩
  · have := congrFun (congrFun hx i) i
    simp only [transpose_apply, Matrix.neg_apply] at this
    simp only [Matrix.zero_apply]
    have h2 : (2 : K) * x i i = 0 := by rw [two_mul]; nth_rewrite 1 [this]; ring
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  · have := congrFun (congrFun hx i) k
    simp only [transpose_apply, Matrix.neg_apply] at this
    have h1 : x k i = 0 := h ⟨(k, i), hki⟩
    rw [Matrix.zero_apply, ← neg_eq_zero, ← this, h1]

theorem conj_ent (M : Matrix (Fin n) (Fin n) K) (i k x y : Fin n) :
    (M * single i k (1 : K) * Mᵀ) x y = M x i * M y k := by
  simp [Matrix.mul_apply, single, ite_and, Finset.sum_ite_eq, mul_comm]

theorem entS_mul_eS_mul_transpose (M : Matrix (Fin n) (Fin n) K) (c b : ILe n) : upperEntryLinearMap c (M * eS b * Mᵀ) = NonPolarizableAndCovers.symM M c b := by
  change (M * eS b * Mᵀ : Matrix (Fin n) (Fin n) K) c.1.1 c.1.2 = _
  unfold eS NonPolarizableAndCovers.symM
  by_cases h : b.1.1 = b.1.2
  · rw [if_pos h, if_pos h, add_zero, add_zero, conj_ent]
  · rw [if_neg h, if_neg h, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, conj_ent, conj_ent]

theorem entA_mul_eA_mul_transpose (M : Matrix (Fin n) (Fin n) K) (c b : ILt n) : strictUpperEntryLinearMap c (M * eA b * Mᵀ) = NonPolarizableAndCovers.altSquareMatrix M c b := by
  change (M * eA b * Mᵀ : Matrix (Fin n) (Fin n) K) c.1.1 c.1.2 = _
  unfold eA NonPolarizableAndCovers.altSquareMatrix
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, conj_ent, conj_ent]

section phi
variable {m : ℕ}

def symmetricMatrixOfCoords (e : ILe n ≃ Fin m) : (Fin m → K) →ₗ[K] Matrix (Fin n) (Fin n) K :=
  ∑ b, (LinearMap.proj (e b)).smulRight (eS b)
def alternatingMatrixOfCoords (e : ILt n ≃ Fin m) : (Fin m → K) →ₗ[K] Matrix (Fin n) (Fin n) K :=
  ∑ b, (LinearMap.proj (e b)).smulRight (eA b)

theorem symmetricMatrixOfCoords_apply (e : ILe n ≃ Fin m) (v : Fin m → K) : symmetricMatrixOfCoords e v = ∑ b, v (e b) • eS b := by
  simp [symmetricMatrixOfCoords]
theorem alternatingMatrixOfCoords_apply (e : ILt n ≃ Fin m) (v : Fin m → K) : alternatingMatrixOfCoords e v = ∑ b, v (e b) • eA b := by
  simp [alternatingMatrixOfCoords]

theorem upperEntry_symmetricMatrixOfCoords (e : ILe n ≃ Fin m) (v : Fin m → K) (c : ILe n) : upperEntryLinearMap c (symmetricMatrixOfCoords e v) = v (e c) := by
  rw [symmetricMatrixOfCoords_apply, map_sum]
  simp only [map_smul, entS_eS, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem strictUpperEntry_alternatingMatrixOfCoords (e : ILt n ≃ Fin m) (v : Fin m → K) (c : ILt n) : strictUpperEntryLinearMap c (alternatingMatrixOfCoords e v) = v (e c) := by
  rw [alternatingMatrixOfCoords_apply, map_sum]
  simp only [map_smul, entA_eA, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem symmetricMatrixOfCoords_mem (e : ILe n ≃ Fin m) (v : Fin m → K) : symmetricMatrixOfCoords e v ∈ symmetricMatrixSubmodule := by
  rw [symmetricMatrixOfCoords_apply]; exact symmetricMatrixSubmodule.sum_mem fun b _ => symmetricMatrixSubmodule.smul_mem _ (eS_mem_symmetricMatrixSubmodule b)
theorem alternatingMatrixOfCoords_mem (e : ILt n ≃ Fin m) (v : Fin m → K) : alternatingMatrixOfCoords e v ∈ alternatingMatrixSubmodule := by
  rw [alternatingMatrixOfCoords_apply]; exact alternatingMatrixSubmodule.sum_mem fun b _ => alternatingMatrixSubmodule.smul_mem _ (eA_mem_alternatingMatrixSubmodule b)

theorem mul_mul_transpose_mem_symmetric {M X : Matrix (Fin n) (Fin n) K} (h : X ∈ symmetricMatrixSubmodule) : M * X * Mᵀ ∈ symmetricMatrixSubmodule := by
  change (M * X * Mᵀ)ᵀ = _
  change Xᵀ = X at h
  rw [transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]
theorem mul_mul_transpose_mem_alternating {M X : Matrix (Fin n) (Fin n) K} (h : X ∈ alternatingMatrixSubmodule) : M * X * Mᵀ ∈ alternatingMatrixSubmodule := by
  change (M * X * Mᵀ)ᵀ = _
  change Xᵀ = -X at h
  rw [transpose_mul, transpose_mul, transpose_transpose, h, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

theorem symmetricMatrixOfCoords_symM_mulVec (e : ILe n ≃ Fin m) (M : Matrix (Fin n) (Fin n) K) (v : Fin m → K) :
    symmetricMatrixOfCoords e (reindex e e (NonPolarizableAndCovers.symM M) *ᵥ v) = M * symmetricMatrixOfCoords e v * Mᵀ := by
  have h1 := symmetricMatrixOfCoords_mem e (reindex e e (NonPolarizableAndCovers.symM M) *ᵥ v)
  have h2 := mul_mul_transpose_mem_symmetric (M := M) (symmetricMatrixOfCoords_mem e v)
  refine sub_eq_zero.1 (eq_zero_of_symmetric_of_upperEntry_eq_zero _ (Submodule.sub_mem _ h1 h2) fun c => ?_)
  rw [map_sub, upperEntry_symmetricMatrixOfCoords, symmetricMatrixOfCoords_apply, Finset.mul_sum, Finset.sum_mul, map_sum, sub_eq_zero]
  simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, entS_mul_eS_mul_transpose, smul_eq_mul, mulVec, dotProduct, reindex_apply,
    submatrix_apply, Equiv.symm_apply_apply]
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply, mul_comm]

theorem alternatingMatrixOfCoords_altM_mulVec (e : ILt n ≃ Fin m) (M : Matrix (Fin n) (Fin n) K) (v : Fin m → K) [CharZero K] :
    alternatingMatrixOfCoords e (reindex e e (NonPolarizableAndCovers.altSquareMatrix M) *ᵥ v) = M * alternatingMatrixOfCoords e v * Mᵀ := by
  have h1 := alternatingMatrixOfCoords_mem e (reindex e e (NonPolarizableAndCovers.altSquareMatrix M) *ᵥ v)
  have h2 := mul_mul_transpose_mem_alternating (M := M) (alternatingMatrixOfCoords_mem e v)
  refine sub_eq_zero.1 (eq_zero_of_alternating_of_strictUpperEntry_eq_zero _ (Submodule.sub_mem _ h1 h2) fun c => ?_)
  rw [map_sub, strictUpperEntry_alternatingMatrixOfCoords, alternatingMatrixOfCoords_apply, Finset.mul_sum, Finset.sum_mul, map_sum, sub_eq_zero]
  simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, entA_mul_eA_mul_transpose, smul_eq_mul, mulVec, dotProduct, reindex_apply,
    submatrix_apply, Equiv.symm_apply_apply]
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply, mul_comm]

theorem eq_zero_of_symmetricMatrixOfCoords_eq_zero (e : ILe n ≃ Fin m) {v : Fin m → K} (h : symmetricMatrixOfCoords e v = 0) : v = 0 := by
  ext x
  have := upperEntry_symmetricMatrixOfCoords e v (e.symm x)
  rw [h, map_zero, Equiv.apply_symm_apply] at this
  exact this.symm
theorem eq_zero_of_alternatingMatrixOfCoords_eq_zero (e : ILt n ≃ Fin m) {v : Fin m → K} (h : alternatingMatrixOfCoords e v = 0) : v = 0 := by
  ext x
  have := strictUpperEntry_alternatingMatrixOfCoords e v (e.symm x)
  rw [h, map_zero, Equiv.apply_symm_apply] at this
  exact this.symm

theorem symmetricMatrixOfCoords_upperEntry (e : ILe n ≃ Fin m) {Z : Matrix (Fin n) (Fin n) K} (h : Z ∈ symmetricMatrixSubmodule) :
    symmetricMatrixOfCoords e (fun x => upperEntryLinearMap (e.symm x) Z) = Z := by
  have h1 := symmetricMatrixOfCoords_mem e (fun x => upperEntryLinearMap (e.symm x) Z)
  refine sub_eq_zero.1 (eq_zero_of_symmetric_of_upperEntry_eq_zero _ (Submodule.sub_mem _ h1 h) fun c => ?_)
  rw [map_sub, upperEntry_symmetricMatrixOfCoords, Equiv.symm_apply_apply, sub_self]
theorem alternatingMatrixOfCoords_strictUpperEntry [CharZero K] (e : ILt n ≃ Fin m) {Z : Matrix (Fin n) (Fin n) K} (h : Z ∈ alternatingMatrixSubmodule) :
    alternatingMatrixOfCoords e (fun x => strictUpperEntryLinearMap (e.symm x) Z) = Z := by
  have h1 := alternatingMatrixOfCoords_mem e (fun x => strictUpperEntryLinearMap (e.symm x) Z)
  refine sub_eq_zero.1 (eq_zero_of_alternating_of_strictUpperEntry_eq_zero _ (Submodule.sub_mem _ h1 h) fun c => ?_)
  rw [map_sub, strictUpperEntry_alternatingMatrixOfCoords, Equiv.symm_apply_apply, sub_self]

end phi

end NonPolarizableAndCovers.SymAltSurjection
end
end
section
open scoped Classical
noncomputable section
namespace NonPolarizableAndCovers
namespace PowerSumGroupRing
open RegularReciprocity RegularReciprocity.St

def grpOf (s : Multiset ℂ) : AddMonoidAlgebra ℤ ℂ := (s.map fun x => AddMonoidAlgebra.single x (1 : ℤ)).sum

theorem grp_add (s t : Multiset ℂ) : grpOf (s + t) = grpOf s + grpOf t := by simp [grpOf]

theorem grp_zero : grpOf 0 = 0 := by simp [grpOf]

theorem grp_cons (a : ℂ) (s : Multiset ℂ) : grpOf (a ::ₘ s) = AddMonoidAlgebra.single a 1 + grpOf s := by simp [grpOf]

theorem grp_apply (s : Multiset ℂ) (x : ℂ) : (grpOf s).coeff x = (s.count x : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp [grpOf]
  | cons a s ih =>
    rw [grp_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Multiset.count_cons,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : a = x
    · subst h; simp; ring
    · simp [h, Ne.symm h]

theorem grp_inj {s t : Multiset ℂ} (h : grpOf s = grpOf t) : s = t := by
  ext x
  have := congrArg (fun f => AddMonoidAlgebra.coeff f x) h
  simp only [grp_apply] at this
  exact_mod_cast this

theorem grp_map_add (a : ℂ) (t : Multiset ℂ) : grpOf (t.map (a + ·)) = AddMonoidAlgebra.single a 1 * grpOf t := by
  induction t using Multiset.induction_on with
  | empty => simp [grpOf]
  | cons b t ih =>
    rw [Multiset.map_cons, grp_cons, grp_cons, ih, mul_add, AddMonoidAlgebra.single_mul_single, one_mul]

theorem grpOf_sumM_eq_mul (s t : Multiset ℂ) : grpOf (pairwiseSums s t) = grpOf s * grpOf t := by
  induction s using Multiset.induction_on with
  | empty => simp [pairwiseSums, grpOf]
  | cons a s ih =>
    have e : pairwiseSums (a ::ₘ s) t = t.map (a + ·) + pairwiseSums s t := by simp [pairwiseSums]
    rw [e, grp_add, ih, grp_map_add, grp_cons, add_mul]

theorem square {h u v : Multiset ℂ} (hc : Multiset.card h = Multiset.card u + Multiset.card v)
    (e : pairwiseSums h h + pairwiseSums u u = pairwiseSums h u + pairwiseSums h u + pairwiseSums v v) : h = u + v := by
  have e' := congrArg grpOf e
  simp only [grp_add, grpOf_sumM_eq_mul] at e'
  have hz : (grpOf h - grpOf u - grpOf v) * (grpOf h - grpOf u + grpOf v) = 0 := by linear_combination e'
  rcases mul_eq_zero.1 hz with h1 | h1
  · exact grp_inj (by rw [grp_add]; linear_combination h1)
  · have e2 : h + v = u := grp_inj (by rw [grp_add]; linear_combination h1)
    have hc2 := congrArg Multiset.card e2
    rw [Multiset.card_add] at hc2
    have hv : v = 0 := Multiset.card_eq_zero.1 (by omega)
    subst hv
    simpa using e2

theorem difM_of_sepT {M : Multiset ℤ} (h : IsSeparatedProgressionFree M) : HasDistinctDifferences M := by
  obtain ⟨⟨hnd, hs⟩, h3⟩ := h
  refine ⟨hnd, fun a ha b hb c hc d hd hab e => ?_⟩
  by_cases had : a = d
  · subst had
    have := h3 b hb c hc a ha (by omega)
    subst this; omega
  by_cases hbc : b = c
  · subst hbc
    have := h3 a ha d hd b hb (by omega)
    omega
  have hA : ({a, d} : Multiset ℤ) ≤ M := by
    rw [Multiset.le_iff_subset (by simp [had])]
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hB : ({b, c} : Multiset ℤ) ≤ M := by
    rw [Multiset.le_iff_subset (by simp [hbc])]
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have := hs _ _ hA hB (by simp) (by simp; omega)
  have hm : a ∈ ({b, c} : Multiset ℤ) := this ▸ (by simp)
  simp at hm
  omega

theorem difM_of_le {s M : Multiset ℤ} (hle : s ≤ M) (h : HasDistinctDifferences M) : HasDistinctDifferences s :=
  ⟨Multiset.nodup_of_le hle h.1, fun a ha b hb c hc d hd => h.2 a (Multiset.mem_of_le hle ha) b (Multiset.mem_of_le hle hb)
    c (Multiset.mem_of_le hle hc) d (Multiset.mem_of_le hle hd)⟩

theorem nodup_sumM {s t : Multiset ℤ} (h : HasDistinctDifferences (s + t)) : (pairwiseSums s t).Nodup := by
  obtain ⟨hnd, hd⟩ := h
  obtain ⟨hs, ht, hst⟩ := Multiset.nodup_add.1 hnd
  unfold pairwiseSums
  rw [Multiset.nodup_bind]
  refine ⟨fun a _ => ht.map (add_right_injective a), ?_⟩
  refine Multiset.Nodup.pairwise (fun a ha a' ha' hne => ?_) hs
  show Disjoint _ _
  rw [Multiset.disjoint_left]
  intro x hx hx'
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨y', hy', e⟩ := Multiset.mem_map.1 hx'
  have := hd a (by simp [ha]) a' (by simp [ha']) y' (by simp [hy']) y (by simp [hy]) hne (by omega)
  subst this
  exact Multiset.disjoint_left.1 hst ha hy'

theorem two_le_sum {I : Type} [Fintype I] (ν : I → Multiset ℤ) {a b : I} (hab : a ≠ b) : ν a + ν b ≤ ∑ i, ν i := by
  rw [← Finset.sum_pair hab]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem powerSum_mulM (s t : Multiset ℂ) (N : ℕ) :
    ((mulM s t).map (· ^ N)).sum = (s.map (· ^ N)).sum * (t.map (· ^ N)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [mulM]
  | cons a s ih =>
    have e : mulM (a ::ₘ s) t = t.map (a * ·) + mulM s t := by simp [mulM]
    rw [e, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_map, Multiset.map_cons, Multiset.sum_cons, add_mul]
    congr 1
    simp only [Function.comp_def, mul_pow]
    rw [Multiset.sum_map_mul_left]

theorem powerSum_mul_left (s : Multiset ℂ) (c : ℂ) (N : ℕ) :
    (s.map fun z => (c * z) ^ N).sum = c ^ N * (s.map (· ^ N)).sum := by
  simp only [mul_pow]
  rw [Multiset.sum_map_mul_left]

end PowerSumGroupRing
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
noncomputable section
namespace NonPolarizableAndCovers
namespace StrongIrreducibilityTrace
open RegularReciprocity RegularReciprocity.St DworkFamily.St RegularReciprocity.World

variable {W : World} {p n : ℕ} [Fact p.Prime] {k : Fld}

theorem strIrr_irrInf (B : Basic) (hk : IsFiniteOverRat k) {ρ : Rep p n} (hn : 0 < n) (hρ : IsRep k ρ) (h : StrIrr k ρ) :
    IrrInf k ρ := by
  obtain ⟨K', m, d, x, σ, hfd, hle, -, hm, -, hσi, hind⟩ := B.cliff p n k ρ hk hn hρ (h k le_rfl hk)
  exact InducedIrreducibility.irrInf_of_ind B k K' hle x σ ρ hm hσi hind (h K' hle hfd)

theorem trace_conj_eq_of_pairing {s : Ql p} {χ : AbsGaloisRat → Ql p} {ρ : Rep p n} (hρ : IsRep k ρ) (h : IsPolarisedOfSign k s χ ρ) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c)
    {g : AbsGaloisRat} (hg : g ∈ Gal k) : trc ρ (c * g * c) = χ g * trc ρ g⁻¹ := by
  obtain ⟨X, -, hX⟩ := h c hc
  have e := hX g hg
  have e2 : (ρ (c * g * c)).val = χ g • (X⁻¹.val * ((ρ g)⁻¹.val)ᵀ * X.val) := by
    have h1 : X⁻¹.val * ((ρ g)⁻¹.val)ᵀ * ((ρ g).valᵀ * X.val * (ρ (c * g * c)).val) = (ρ (c * g * c)).val := by
      calc X⁻¹.val * ((ρ g)⁻¹.val)ᵀ * ((ρ g).valᵀ * X.val * (ρ (c * g * c)).val)
          = X⁻¹.val * (((ρ g).val * (ρ g)⁻¹.val)ᵀ) * X.val * (ρ (c * g * c)).val := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = (ρ (c * g * c)).val := by rw [Units.mul_inv, Matrix.transpose_one, Matrix.mul_one, Units.inv_mul, Matrix.one_mul]
    rw [← h1, e, Matrix.mul_smul]
  unfold trc
  rw [e2, Matrix.trace_smul, Matrix.trace_mul_cycle, Units.mul_inv, Matrix.one_mul, Matrix.trace_transpose,
    PolarisationCharacter.rep_inv hρ hg, smul_eq_mul]

theorem pol_of_polS {χ : AbsGaloisRat → Ql p} {ρ : Rep p n} (h : IsPolarisedOfSign k 1 χ ρ) : Pol k ρ :=
  ⟨χ, fun c hc => by
    obtain ⟨X, hXs, hX⟩ := h c hc
    exact ⟨X, by rw [hXs, one_smul], hX⟩⟩

theorem polTr_sq (B : Basic) {ι : Ql p ≃+* ℂ} {w : ℤ} {η : AbsGaloisRat → ℂˣ} {s : Ql p} {ρ : Rep p n} (hρ : IsRep k ρ)
    (h : IsPolarisedOfSign k s (fun g => (eps p g ^ (-w) * ι.symm (η g)) ^ 2) ρ) : PolTr k ι (w + w) (η * η) ρ := by
  intro c hc g hg
  rw [trace_conj_eq_of_pairing hρ h hc hg, neg_add, zpow_add₀ (AlmostEverywhereUntwisting.eps_ne B g)]
  simp only [Pi.mul_apply, Units.val_mul, map_mul]
  ring

theorem wt_of_pol (Kc : W.Calc) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A : W.I k} {w w' : ℤ} {η : AbsGaloisRat → ℂˣ} {ρ : Rep p n}
    (hr : IsRep k ρ) (hu : IsUnramifiedAlmostEverywhere k ρ) (h : FrobeniusSatakeMatch ι A w ρ) (hn : 0 < n) (ht : IsTemperedAlmostEverywhere₂ A) (hη : IsConstantSignCharacter k η)
    (hp : PolTr k ι w' η ρ) : w' = w :=
  (((Kc.m k hk p ι n A w ρ hr hu).2 h).2.2.2.2.2.2.2.2.2 w' η hη hn ht hp).1

theorem rep_pow {ρ : Rep p n} (hρ : IsRep k ρ) {g : AbsGaloisRat} (hg : g ∈ Gal k) : ∀ N : ℕ, ρ (g ^ N) = ρ g ^ N
  | 0 => by simpa using GrothendieckMonodromy₂.rep_one hρ
  | N + 1 => by rw [pow_succ, hρ.1 _ (pow_mem hg N) _ hg, rep_pow hρ hg N, pow_succ]

theorem satI_sum {I : Type} [Fintype I] (A : I → W.I k) (P : Ideal Zb) : satI (∑ i, A i) P = ∑ i, satI (A i) P := by
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp [satI]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; simp [satI, Multiset.add_bind]

theorem infI_sum {I : Type} [Fintype I] (A : I → W.I k) (J : Qb →+* ℂ) : isobaricInfinityType (∑ i, A i) J = ∑ i, isobaricInfinityType (A i) J := by
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp [isobaricInfinityType]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; simp [isobaricInfinityType, Multiset.add_bind]

theorem satI_ite (b : Prop) [Decidable b] (A : W.I k) (P : Ideal Zb) : satI (if b then A else 0) P = if b then satI A P else 0 := by
  split_ifs <;> simp [satI]

theorem infI_ite (b : Prop) [Decidable b] (A : W.I k) (J : Qb →+* ℂ) : isobaricInfinityType (if b then A else 0) J = if b then isobaricInfinityType A J else 0 := by
  split_ifs <;> simp [isobaricInfinityType]

theorem mt_zero_rank_zero (ι : Ql p ≃+* ℂ) (w : ℤ) (ρ : Rep p 0) : FrobeniusSatakeMatch ι (0 : W.I k) w ρ :=
  AlmostEverywhereUntwisting.ae_all fun P _ f _ => by
    simp [satI, Matrix.charpoly, Matrix.det_isEmpty]

end StrongIrreducibilityTrace
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace FontaineMazurPairForm
open RegularReciprocity RegularReciprocity.St DworkFamily.St RegularReciprocity.World

variable {W : World} {p : ℕ} [Fact p.Prime]

def signMultiplier (ι : Ql p ≃+* ℂ) (w : ℤ) (η : AbsGaloisRat → ℂˣ) : AbsGaloisRat → Ql p := fun g => eps p g ^ (-w) * ι.symm (η g)

theorem geo_deRham_of_potentiallyCrystalline (H : Hodge) {K : Fld} (hfd : IsFiniteOverRat K) {m : ℕ} {ν : HTw p} {σ : Rep p m} (h : Geo .pcr K ν σ) :
    Geo .dR K ν σ := (H.kind p m .pcr K ν σ hfd).2 h

theorem fontaineMazur_form_weights (B : Basic) (Kc : W.Calc) {K : Fld} (hK : IsCMNumberField₂ K)
    (hFM : W.FontaineMazur₂ .pcr IsCMNumberField₂ fun p n _ ι μ F ρ => IrrInf F ρ ∧ Pol F ρ) {ι : Ql p ≃+* ℂ} {w : ℤ} {η : AbsGaloisRat → ℂˣ}
    (hη : IsConstantSignCharacter K η) {m : ℕ} {τ : Rep p m} {ν : HTw p} (hm : 0 < m) (hreg : RegGeom .pcr K ν τ) (hi : StrIrr K τ)
    (hp : IsPolarisedOfSign K 1 (fun g => signMultiplier ι w η g ^ 2) τ) :
    ∃ π : W.C K, FrobeniusSatakeMatch ι {π} (w + w) τ ∧ ∀ j : Qb →+* Ql p,
      isobaricInfinityType ({π} : W.I K) (ι.toRingHom.comp j) = (ν j).map fun x : ℤ => (((w + w : ℤ) : ℂ) / 2 - x) := by
  have hN := DihedralCase.nice_of_niceC hK
  have hfd := AlmostEverywhereUntwisting.nice_fin hN
  obtain ⟨π, w', hmt, hwt⟩ := hFM p m K ι ν τ hK hm hreg
    ⟨StrongIrreducibilityTrace.strIrr_irrInf B hfd hm hreg.rep hi, StrongIrreducibilityTrace.pol_of_polS hp⟩
  have hw : w + w = w' := StrongIrreducibilityTrace.wt_of_pol Kc hN hreg.rep hreg.unr hmt hm
    (AlmostEverywhereUntwisting.tempered_of_algebraic Kc hN (EndomorphismWeights.algebraic_of_weights_singleton hwt)) (AlmostEverywhereUntwisting.sgn_mul B hη hη) (StrongIrreducibilityTrace.polTr_sq B hreg.rep hp)
  subst hw
  exact ⟨π, hmt, hwt⟩

theorem pairForm (B : Basic) (H : Hodge) (Kc : W.Calc) {K : Fld} (hK : IsCMNumberField₂ K)
    (hFM : W.FontaineMazur₂ .pcr IsCMNumberField₂ fun p n _ ι μ F ρ => IrrInf F ρ ∧ Pol F ρ) (hTen : TensorIrreducibility) (hSq : SqA)
    {ι : Ql p ≃+* ℂ} {w : ℤ} {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter K η) {da db : ℕ} {σa : Rep p da} {σb : Rep p db}
    {νa νb : HTw p} (ha : Geo .pcr K νa σa) (hb : Geo .pcr K νb σb) (hda : 0 < da) (hdb : 0 < db)
    (hsa : StrIrr K σa) (hsb : StrIrr K σb) (hpa : IsPolarisedOfSign K (-1) (signMultiplier ι w η) σa) (hpb : IsPolarisedOfSign K (-1) (signMultiplier ι w η) σb)
    (hdif : ∀ j, HasDistinctDifferences (νa j + νb j)) :
    ∃ (τ : Rep p (da * db)) (T : W.I K), (∀ g ∈ Gal K, trc τ g = trc σa g * trc σb g) ∧ IsRep K τ ∧ IsUnramifiedAlmostEverywhere K τ ∧
      FrobeniusSatakeMatch ι T (w + w) τ ∧ ∀ j : Qb →+* Ql p,
        isobaricInfinityType T (ι.toRingHom.comp j) = (pairwiseSums (νa j) (νb j)).map fun x : ℤ => (((w + w : ℤ) : ℂ) / 2 - x) := by
  have hN := DihedralCase.nice_of_niceC hK
  have hfd := AlmostEverywhereUntwisting.nice_fin hN
  obtain ⟨⟨τ, hτ⟩, h2⟩ := (B.ops p da K σa hfd ha.rep).1 db σb hb.rep
  obtain ⟨hτr, hτt, hτu⟩ := h2 τ hτ
  have hgeo := H.tens p da db .pcr K νa νb σa σb τ hfd hτ ha hb
  have hreg : RegGeom .pcr K (fun j => pairwiseSums (νa j) (νb j)) τ :=
    regGeom_iff.2 ⟨hgeo, fun j => PowerSumGroupRing.nodup_sumM (hdif j)⟩
  obtain ⟨j0⟩ := DihedralCase.emb_ex p
  have hstr : StrIrr K τ := (hTen p da K σa νa j0 hfd (geo_deRham_of_potentiallyCrystalline H hfd ha) hsa).2 db σb νb τ (geo_deRham_of_potentiallyCrystalline H hfd hb) hsb
    (hdif j0) hτ
  have polarization_condition := (hSq p da K σa hK ha.rep).2 db σb τ (-1) (signMultiplier ι w η) hτ (Or.inr rfl) hpa hpb
  obtain ⟨π, hmt, hinf⟩ := fontaineMazur_form_weights B Kc hK hFM hη (Nat.mul_pos hda hdb) hreg hstr polarization_condition
  exact ⟨τ, {π}, hτt, hτr, hτu ha.unr hb.unr, hmt, hinf⟩

end FontaineMazurPairForm
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace SquareAndPlusSignForms
open RegularReciprocity RegularReciprocity.St DworkFamily.St RegularReciprocity.World FontaineMazurPairForm

variable {W : World} {p : ℕ} [Fact p.Prime]

theorem pos_of_sym {da a : ℕ} (hda : 0 < da) {H : Subgroup AbsGaloisRat} {σ : Rep p da} {S : Rep p a} (h : IsSym H σ S) : 0 < a := by
  obtain ⟨e, -⟩ := h
  have x : Fin a := e ⟨(⟨0, hda⟩, ⟨0, hda⟩), le_rfl⟩
  exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact x.elim0

theorem sqForm (B : Basic) (H : Hodge) (HPc : GeometricSummands .pcr) (Kc : W.Calc) {K : Fld} (hK : IsCMNumberField₂ K)
    (hFM : W.FontaineMazur₂ .pcr IsCMNumberField₂ fun p n _ ι μ F ρ => IrrInf F ρ ∧ Pol F ρ) (hTen : TensorIrreducibility) (hSq : SqA)
    {ι : Ql p ≃+* ℂ} {w : ℤ} {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter K η) {da : ℕ} {σa : Rep p da} {νa : HTw p}
    (ha : Geo .pcr K νa σa) (hda : 0 < da) (hsa : StrIrr K σa) {s : Ql p} (hs : s = 1 ∨ s = -1)
    (hpa : IsPolarisedOfSign K s (signMultiplier ι w η) σa) (hdif : ∀ j, HasDistinctDifferences (νa j)) :
    ∃ (τ : Rep p (da * da)) (T : W.I K), (∀ g ∈ Gal K, trc τ g = trc σa g * trc σa g) ∧ IsRep K τ ∧ IsUnramifiedAlmostEverywhere K τ ∧
      FrobeniusSatakeMatch ι T (w + w) τ ∧ ∀ j : Qb →+* Ql p,
        isobaricInfinityType T (ι.toRingHom.comp j) = (pairwiseSums (νa j) (νa j)).map fun x : ℤ => (((w + w : ℤ) : ℂ) / 2 - x) := by
  have hN := DihedralCase.nice_of_niceC hK
  have hfd := AlmostEverywhereUntwisting.nice_fin hN
  obtain ⟨⟨τ, hτ⟩, h2⟩ := (B.ops p da K σa hfd ha.rep).1 da σa ha.rep
  obtain ⟨hτr, hτt, hτu⟩ := h2 τ hτ
  have hτu' := hτu ha.unr ha.unr
  have hgeo := H.tens p da da .pcr K νa νa σa σa τ hfd hτ ha ha
  obtain ⟨a', b', S, A, hS, hA, hSr, hAr, hsum, polarization_condition, hnd⟩ := (hSq p da K σa hK ha.rep).1
  have hsumτ := hsum τ hτ
  obtain ⟨ν', hν'⟩ := HPc p (da * da) K Bool _ _ τ _ hfd hsumτ hgeo
  have hsumGeo := H.sum p (da * da) .pcr K Bool _ ν' τ _ hfd hsumτ hν'
  have huniq := (H.uniq p (da * da) .pcr .pcr K _ _ τ hfd hsumGeo hgeo).1
  have hνs : ∀ j, ν' true j + ν' false j = pairwiseSums (νa j) (νa j) := fun j => by
    have := congrFun huniq j
    simpa [Fintype.sum_bool] using this
  have hgS : Geo .pcr K (ν' true) S := hν' true
  have hgA : Geo .pcr K (ν' false) A := hν' false
  have hnd' := hnd νa (ν' true) (ν' false) (geo_deRham_of_potentiallyCrystalline H hfd ha) hdif (geo_deRham_of_potentiallyCrystalline H hfd hgS) (geo_deRham_of_potentiallyCrystalline H hfd hgA)
  obtain ⟨j0⟩ := DihedralCase.emb_ex p
  have hT1 := (hTen p da K σa νa j0 hfd (geo_deRham_of_potentiallyCrystalline H hfd ha) hsa).1 (hdif j0)
  obtain ⟨hpS, hpA⟩ := polarization_condition s (signMultiplier ι w η) hs hpa
  have ha' := pos_of_sym hda hS
  obtain ⟨πS, hmS, hiS⟩ := fontaineMazur_form_weights B Kc hK hFM hη ha' (regGeom_iff.2 ⟨hgS, fun j => (hnd' j).1⟩) (hT1.1 a' S hS) hpS
  obtain ⟨FA, hmA, hiA⟩ : ∃ FA : W.I K, FrobeniusSatakeMatch ι FA (w + w) A ∧ ∀ j : Qb →+* Ql p,
      isobaricInfinityType FA (ι.toRingHom.comp j) = (ν' false j).map fun x : ℤ => (((w + w : ℤ) : ℂ) / 2 - x) := by
    rcases Nat.eq_zero_or_pos b' with h0 | hb
    · subst h0
      refine ⟨0, StrongIrreducibilityTrace.mt_zero_rank_zero ι _ A, fun j => ?_⟩
      have hc := hgA.card j
      rw [Multiset.card_eq_zero] at hc
      simp [hc, isobaricInfinityType]
    · obtain ⟨πA, h1, h2⟩ := fontaineMazur_form_weights B Kc hK hFM hη hb (regGeom_iff.2 ⟨hgA, fun j => (hnd' j).2⟩) (hT1.2 b' A hA hb) hpA
      exact ⟨{πA}, h1, h2⟩
  have hmt := (Kc.s K hN p ι (da * da) (w + w) τ Bool (fun x => cond x a' b')
    (fun x => match x with | true => S | false => A) (fun x => match x with | true => ({πS} : W.I K) | false => FA)
    hτr hτu' (fun x => by cases x; exact ⟨hAr, hgA.unr, hmA⟩; exact ⟨hSr, hgS.unr, hmS⟩)).2 fun g hg =>
    (((B.bn p (da * da) K τ hfd hτr).2.2.2.2 Bool _ _ hsumτ).2.2.1 g hg).1
  rw [Fintype.sum_bool] at hmt
  refine ⟨τ, {πS} + FA, hτt, hτr, hτu', hmt, fun j => ?_⟩
  rw [DihedralCase.infinityType_add, hiS j, hiA j, ← Multiset.map_add, hνs j]

theorem plusForm (B : Basic) (H : Hodge) (Kc : W.Calc) {K : Fld} (hK : IsCMNumberField₂ K)
    (hFM : W.FontaineMazur₂ .pcr IsCMNumberField₂ fun p n _ ι μ F ρ => IrrInf F ρ ∧ Pol F ρ)
    {ι : Ql p ≃+* ℂ} {w : ℤ} {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter K η) {da : ℕ} {σa : Rep p da} {νa : HTw p}
    (ha : Geo .pcr K νa σa) (hda : 0 < da) (hsa : StrIrr K σa) (hpt : PolTr K ι w η σa)
    (hpa : IsPolarisedOfSign K 1 (signMultiplier ι w η) σa) (hnd : ∀ j, (νa j).Nodup) :
    ∃ π : W.C K, FrobeniusSatakeMatch ι {π} w σa ∧ ∀ j : Qb →+* Ql p,
      isobaricInfinityType ({π} : W.I K) (ι.toRingHom.comp j) = (νa j).map fun x : ℤ => ((w : ℂ) / 2 - x) := by
  have hN := DihedralCase.nice_of_niceC hK
  have hfd := AlmostEverywhereUntwisting.nice_fin hN
  obtain ⟨π, w', hmt, hwt⟩ := hFM p da K ι νa σa hK hda (regGeom_iff.2 ⟨ha, hnd⟩)
    ⟨StrongIrreducibilityTrace.strIrr_irrInf B hfd hda ha.rep hsa, StrongIrreducibilityTrace.pol_of_polS hpa⟩
  have hw : w = w' := StrongIrreducibilityTrace.wt_of_pol Kc hN ha.rep ha.unr hmt hda
    (AlmostEverywhereUntwisting.tempered_of_algebraic Kc hN (EndomorphismWeights.algebraic_of_weights_singleton hwt)) hη hpt
  subst hw
  exact ⟨π, hmt, hwt⟩

end SquareAndPlusSignForms
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace FrobeniusTraceFormIdentity
open RegularReciprocity RegularReciprocity.St DworkFamily.St RegularReciprocity.World

variable {W : World} {p : ℕ} [Fact p.Prime]

theorem key_alg {I : Type} [Fintype I] (pl : I → Prop) (t : I → ℂ) {c : ℂ} (hc : c ≠ 0) (xP : ℂ) (xA : I → ℂ)
    (xB : I → I → ℂ) (hP : c * xP = ∑ a, t a) (hA : ∀ a, pl a → c * xA a = t a)
    (hB : ∀ a b, ¬pl a → ¬pl b → (c * c) * xB a b = t a * t b) :
    xP * xP + (∑ a, if pl a then xA a else 0) * (∑ a, if pl a then xA a else 0) =
      xP * (∑ a, if pl a then xA a else 0) + xP * (∑ a, if pl a then xA a else 0) +
        ∑ a, ∑ b, if ¬pl a ∧ ¬pl b then xB a b else 0 := by
  have e1 : c * (∑ a, if pl a then xA a else 0) = ∑ a, if pl a then t a else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · exact hA a h
    · simp
  have e2 : (c * c) * (∑ a, ∑ b, if ¬pl a ∧ ¬pl b then xB a b else 0) =
      (∑ a, if ¬pl a then t a else 0) * (∑ b, if ¬pl b then t b else 0) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases ha : pl a <;> by_cases hb : pl b <;> simp [ha, hb, hB a b]
  have e3 : ∑ a, t a = (∑ a, if pl a then t a else 0) + ∑ a, if ¬pl a then t a else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : pl a <;> simp [ha]
  rw [e3] at hP
  apply mul_left_cancel₀ (mul_ne_zero hc hc)
  set Y := ∑ a, if pl a then xA a else 0
  set Z := ∑ a, ∑ b, if ¬pl a ∧ ¬pl b then xB a b else 0
  set Sp := ∑ a, if pl a then t a else 0
  set Sm := ∑ a, if ¬pl a then t a else 0
  linear_combination (c * xP - c * Y + Sm) * hP - (c * xP - c * Y + Sm) * e1 - e2

theorem ps_sum {I : Type} [Fintype I] (s : I → Multiset ℂ) (N : ℕ) :
    ((∑ a, s a).map (· ^ N)).sum = ∑ a, ((s a).map (· ^ N)).sum := by
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | insert i s' hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.map_add, Multiset.sum_add, ih]

theorem ps_ite (b : Prop) [Decidable b] (s : Multiset ℂ) (N : ℕ) :
    ((if b then s else 0).map (· ^ N)).sum = if b then (s.map (· ^ N)).sum else 0 := by
  split_ifs <;> simp

theorem trace_pow_eq_trc_pow {m : ℕ} {K : Fld} {R : Rep p m} (hR : IsRep K R) {f : AbsGaloisRat} (hf : f ∈ Gal K) (N : ℕ) :
    ((R f⁻¹) ^ N).val.trace = trc R (f⁻¹ ^ N) := by
  rw [trc, StrongIrreducibilityTrace.rep_pow hR (inv_mem hf) N, Units.val_pow_eq_pow_val]

theorem form_identity_of_frobenius_traces (B : Basic) (L : W.Laws) (Kc : W.Calc) {K : Fld} (hN : Nice K) {ι : Ql p ≃+* ℂ} {w : ℤ} {n : ℕ}
    {ρ : Rep p n} (hρ : IsRep K ρ) {I : Type} [Fintype I] {d : I → ℕ} {σ : ∀ a, Rep p (d a)}
    (hsum : IsSum (Gal K) ρ σ) (pl : I → Prop) {Pp : W.I K} (hP : FrobeniusSatakeMatch ι Pp w ρ) (Fa : I → W.I K)
    (hFa : ∀ a, pl a → FrobeniusSatakeMatch ι (Fa a) w (σ a)) (τ : ∀ a b, Rep p (d a * d b)) (hτ : ∀ a b, IsRep K (τ a b))
    (hτt : ∀ a b, ∀ g ∈ Gal K, trc (τ a b) g = trc (σ a) g * trc (σ b) g) (Fb : I → I → W.I K)
    (hFb : ∀ a b, ¬pl a → ¬pl b → FrobeniusSatakeMatch ι (Fb a b) (w + w) (τ a b)) {T1 T2 T3 : W.I K} (h1 : IsSatakeTensor₂ Pp Pp T1)
    (h2 : IsSatakeTensor₂ (∑ a, if pl a then Fa a else 0) (∑ a, if pl a then Fa a else 0) T2)
    (h3 : IsSatakeTensor₂ Pp (∑ a, if pl a then Fa a else 0) T3) :
    T1 + T2 = T3 + T3 + ∑ a, ∑ b, if ¬pl a ∧ ¬pl b then Fb a b else 0 := by
  have hfd := AlmostEverywhereUntwisting.nice_fin hN
  have hbn := (B.bn p n K ρ hfd hρ).2.2.2.2 I d σ hsum
  have hA : ∀ a, AEv fun P => pl a → ∀ f, IsFrob K P f → ∀ N : ℤ, ι ((σ a f⁻¹) ^ N).val.trace =
      ((satI (Fa a) P).map fun z => ((Real.sqrt (qN K P) : ℂ) ^ w * z) ^ N).sum := fun a => by
    by_cases h : pl a
    · exact AlmostEverywhereUntwisting.ae_mono (AlmostEverywhereUntwisting.trace_frobenius_zpow_of_matches B Kc hN (hFa a h)) fun P _ h' _ => h'
    · exact AlmostEverywhereUntwisting.ae_all fun P _ h' => absurd h' h
  have hB : ∀ x : I × I, AEv fun P => ¬pl x.1 → ¬pl x.2 → ∀ f, IsFrob K P f → ∀ N : ℤ,
      ι ((τ x.1 x.2 f⁻¹) ^ N).val.trace =
      ((satI (Fb x.1 x.2) P).map fun z => ((Real.sqrt (qN K P) : ℂ) ^ (w + w) * z) ^ N).sum := fun x => by
    by_cases h : ¬pl x.1 ∧ ¬pl x.2
    · exact AlmostEverywhereUntwisting.ae_mono (AlmostEverywhereUntwisting.trace_frobenius_zpow_of_matches B Kc hN (hFb x.1 x.2 h.1 h.2)) fun P _ h' _ _ => h'
    · exact AlmostEverywhereUntwisting.ae_all fun P _ h1 h2 => absurd ⟨h1, h2⟩ h
  have hz := fun X : W.I K => ((Kc.a K hN).1 X).1
  refine L.smo K hN _ _ (AlmostEverywhereUntwisting.ae_mono (AlmostEverywhereUntwisting.ae_and (AlmostEverywhereUntwisting.ae_and (AlmostEverywhereUntwisting.trace_frobenius_zpow_of_matches B Kc hN hP)
    (AlmostEverywhereUntwisting.ae_and (AlmostEverywhereDual.almostEvery_forall_fintype hA) (AlmostEverywhereDual.almostEvery_forall_fintype hB)))
    (AlmostEverywhereUntwisting.ae_and (AlmostEverywhereUntwisting.ae_and h1 (AlmostEverywhereUntwisting.ae_and h2 h3)) (AlmostEverywhereUntwisting.ae_and (hz (T1 + T2)) (hz (T3 + T3 + ∑ a, ∑ b, if ¬pl a ∧ ¬pl b then Fb a b else 0)))))
    fun P hP' ⟨⟨eP, eA, eB⟩, ⟨t1, t2, t3⟩, ⟨_, _, z1⟩, ⟨_, _, z2⟩⟩ => ?_)
  obtain ⟨f, hf⟩ := ((B.frob K hfd).1 P hP').2.2.2.1
  have hs := DeterminantFrobeniusWeight.sqrt_gt B hfd hP'
  set c : ℂ := (Real.sqrt (qN K P) : ℂ) ^ w with hcdef
  have hc0 : c ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (show Real.sqrt (qN K P) ≠ 0 by linarith))
  have hcc : (Real.sqrt (qN K P) : ℂ) ^ (w + w) = c * c :=
    zpow_add₀ (by exact_mod_cast (show Real.sqrt (qN K P) ≠ 0 by linarith)) w w
  refine (B.ms.1 _ _ z1 z2 fun N hN0 => ?_)
  set t : I → ℂ := fun a => ι (trc (σ a) (f⁻¹ ^ N))
  have hg : f⁻¹ ^ N ∈ Gal K := pow_mem (inv_mem hf.1) N
  have kP : c ^ N * ((satI Pp P).map (· ^ N)).sum = ∑ a, t a := by
    have e := eP f hf N
    simp only [zpow_natCast] at e
    rw [← PowerSumGroupRing.powerSum_mul_left, ← e, trace_pow_eq_trc_pow hρ hf.1, (hbn.2.2.1 _ hg).1, map_sum]
  have kA : ∀ a, pl a → c ^ N * ((satI (Fa a) P).map (· ^ N)).sum = t a := fun a ha => by
    have e := eA a ha f hf N
    simp only [zpow_natCast] at e
    rw [← PowerSumGroupRing.powerSum_mul_left, ← e, trace_pow_eq_trc_pow (hbn.1 a) hf.1]
  have kB : ∀ a b, ¬pl a → ¬pl b → (c ^ N * c ^ N) * ((satI (Fb a b) P).map (· ^ N)).sum = t a * t b :=
    fun a b ha hb => by
      have := eB (a, b) ha hb f hf N
      dsimp only at this
      simp only [zpow_natCast, hcc] at this
      rw [← mul_pow, ← PowerSumGroupRing.powerSum_mul_left, ← this, trace_pow_eq_trc_pow (hτ a b) hf.1, hτt a b _ hg, map_mul]
  have key := key_alg pl t (pow_ne_zero N hc0) _ _ _ kP kA kB
  rw [AlmostEverywhereUntwisting.satake_isobaric_add, AlmostEverywhereUntwisting.satake_isobaric_add, AlmostEverywhereUntwisting.satake_isobaric_add, t1, t2, t3, StrongIrreducibilityTrace.satI_sum, StrongIrreducibilityTrace.satI_sum]
  simp only [StrongIrreducibilityTrace.satI_sum, StrongIrreducibilityTrace.satI_ite, Multiset.map_add, Multiset.sum_add, PowerSumGroupRing.powerSum_mulM, ps_sum, ps_ite]
  exact key

end FrobeniusTraceFormIdentity
end NonPolarizableAndCovers
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace SplitSumAlgebraicity
open RegularReciprocity RegularReciprocity.St DworkFamily.St RegularReciprocity.World PowerSumGroupRing

variable {W : World} {p : ℕ} [Fact p.Prime] {k : Fld}

theorem sepT_map_sub_left {M : Multiset ℤ} (h : IsSeparatedProgressionFree M) (w : ℤ) : IsSeparatedProgressionFree (M.map (w - ·)) := by
  refine ⟨PolarisedWeightSummands.separatedMultiset_map_sub h.1 w, fun a ha b hb c hc e => ?_⟩
  obtain ⟨a0, ha0, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨b0, hb0, rfl⟩ := Multiset.mem_map.1 hb
  obtain ⟨c0, hc0, rfl⟩ := Multiset.mem_map.1 hc
  have := h.2 a0 ha0 b0 hb0 c0 hc0 (by omega)
  rw [this]

def multisetToAddMonoidAlgebraHom : Multiset ℂ →+ AddMonoidAlgebra ℤ ℂ where
  toFun := grpOf
  map_zero' := grp_zero
  map_add' := grp_add

theorem sumM_sum_ite {I : Type} [Fintype I] (q : I → Prop) [DecidablePred q] (x : I → Multiset ℂ) :
    (∑ a, ∑ b, if q a ∧ q b then pairwiseSums (x a) (x b) else 0) =
      pairwiseSums (∑ a, if q a then x a else 0) (∑ a, if q a then x a else 0) := by
  apply grp_inj
  rw [grpOf_sumM_eq_mul]
  change multisetToAddMonoidAlgebraHom _ = multisetToAddMonoidAlgebraHom _ * multisetToAddMonoidAlgebraHom _
  rw [map_sum, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : q a <;> by_cases hb : q b <;> simp [ha, hb, multisetToAddMonoidAlgebraHom, grpOf_sumM_eq_mul, grp_zero]

theorem map_sum_ite {I : Type} [Fintype I] (q : I → Prop) [DecidablePred q] (s : I → Multiset ℤ) (f : ℤ → ℂ) :
    (∑ a, if q a then (s a).map f else 0) = (∑ a, if q a then s a else 0).map f := by
  rw [show (∑ a, if q a then s a else 0).map f = Multiset.mapAddMonoidHom f (∑ a, if q a then s a else 0) from rfl,
    map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : q a <;> simp [ha]

theorem split_sum {I : Type} [Fintype I] (q : I → Prop) [DecidablePred q] (s : I → Multiset ℤ) :
    (∑ a, if q a then s a else 0) + (∑ a, if ¬q a then s a else 0) = ∑ a, s a := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : q a <;> simp [ha]

theorem alg_of_inf {ι : Ql p ≃+* ℂ} {X : W.I k} {w : ℤ} {ν : HTw p}
    (h : ∀ j : Qb →+* Ql p, isobaricInfinityType X (ι.toRingHom.comp j) = (ν j).map fun m : ℤ => (w : ℂ) / 2 - m) : Alg X w := by
  intro J z hz
  have := h (ι.symm.toRingHom.comp J)
  have e : ι.toRingHom.comp (ι.symm.toRingHom.comp J) = J := by ext; simp
  rw [e] at this
  rw [this] at hz
  obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hz
  exact ⟨m, rfl⟩

end SplitSumAlgebraicity
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace ExactWeights
open RegularReciprocity RegularReciprocity.St DworkFamily.St RegularReciprocity.World PowerSumGroupRing FontaineMazurPairForm

theorem exactWeightsConclusion : EndWeightsImplication := by
  intro W ⟨B, H, HPc, L, Kc⟩ hStronglyIrreduciblePolarisedSum hSignIndependentOfConjugation hSq hTen hFM p _ n F ι π w μ ρ hF hrk hAlg hReg hPolA hSS hMt hGeo hSep
  have hN : Nice F := DihedralCase.nice_of_niceC hF
  have hfd := AlmostEverywhereUntwisting.nice_fin hN
  have hρ := hGeo.rep
  obtain ⟨η, hη, hpf⟩ := hPolA trivial
  have polarization_condition := AlmostEverywhereUntwisting.polTr_of B Kc hN hρ hMt hη hpf
  have hsepT : ∀ j, IsSeparatedProgressionFree (μ j) := by
    intro j
    obtain ⟨c, hc⟩ := B.cm.1
    rcases hSep c hc j with h | h
    · exact h
    · rw [PolarisedWeightSummands.wPol B H hN hGeo hSS hη polarization_condition hc j] at h
      have := SplitSumAlgebraicity.sepT_map_sub_left h w
      rwa [PolarisedWeightSummands.map_sub_invol] at this
  have hdifμ : ∀ j, HasDistinctDifferences (μ j) := fun j => difM_of_sepT (hsepT j)
  have hpure := DeterminantFrobeniusWeight.rootNorm hMt (AlmostEverywhereUntwisting.tempered_of_algebraic Kc hN hAlg)
  obtain ⟨K, r, dd, σ, hK, hFK, hsum, hσ⟩ := hStronglyIrreduciblePolarisedSum p n F ι w η μ ρ hF hSS ((H.kind p n .pcr F μ ρ hfd).2 hGeo)
    (fun j => (hsepT j).1) hη polarization_condition hpure
  have hNK := DihedralCase.nice_of_niceC hK
  have hfdK := AlmostEverywhereUntwisting.nice_fin hNK
  have hGeoK := H.res p n .pcr F K μ ρ hfdK hFK hGeo
  obtain ⟨ν, hν⟩ := HPc p n K (Fin r) dd μ ρ σ hfdK hsum hGeoK
  have hsumGeo := H.sum p n .pcr K (Fin r) dd ν ρ σ hfdK hsum hν
  have hνμ : ∀ j, ∑ i, ν i j = μ j := fun j => congrFun (H.uniq p n .pcr .pcr K _ _ ρ hfdK hsumGeo hGeoK).1 j
  have hρK := hGeoK.rep
  have hηK := ExtensionStableClasses.sgnUp B hη hFK hfdK
  have hdifν : ∀ a j, HasDistinctDifferences (ν a j) := fun a j =>
    difM_of_le (by rw [← hνμ j]; exact PolarisedWeightSummands.part_le (fun i => ν i j) a) (hdifμ j)
  have hdif2 : ∀ a b, a ≠ b → ∀ j, HasDistinctDifferences (ν a j + ν b j) := fun a b hab j =>
    difM_of_le (by rw [← hνμ j]; exact two_le_sum (fun i => ν i j) hab) (hdifμ j)
  have hsg : ∀ a, ∃ s : Ql p, (s = 1 ∨ s = -1) ∧ IsPolarisedOfSign K s (signMultiplier ι w η) (σ a) := fun a =>
    hSignIndependentOfConjugation p (dd a) K ι w η (σ a) hK (hσ a).2.1 ((hσ a).2.2.1 K le_rfl hfdK) hηK (hσ a).2.2.2
  choose s hs hps using hsg
  have hm1 : ∀ a, ¬ s a = 1 → s a = -1 := fun a h => (hs a).resolve_left h
  have hplus : ∀ a, ∃ X : W.I K, s a = 1 → FrobeniusSatakeMatch ι X w (σ a) ∧ ∀ j : Qb →+* Ql p,
      isobaricInfinityType X (ι.toRingHom.comp j) = (ν a j).map fun x : ℤ => ((w : ℂ) / 2 - x) := by
    intro a
    by_cases h : s a = 1
    · obtain ⟨πa, h1, h2⟩ := SquareAndPlusSignForms.plusForm B H Kc hK hFM hηK (hν a) (hσ a).1 (hσ a).2.2.1 (hσ a).2.2.2
        (h ▸ hps a) fun j => (hdifν a j).1
      exact ⟨{πa}, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Fa hFa using hplus
  have hminus : ∀ a b, ∃ (τ : Rep p (dd a * dd b)) (X : W.I K), IsRep K τ ∧
      (∀ g ∈ Gal K, trc τ g = trc (σ a) g * trc (σ b) g) ∧ (¬ s a = 1 → ¬ s b = 1 → FrobeniusSatakeMatch ι X (w + w) τ ∧
        ∀ j : Qb →+* Ql p, isobaricInfinityType X (ι.toRingHom.comp j) =
          (pairwiseSums (ν a j) (ν b j)).map fun x : ℤ => (((w + w : ℤ) : ℂ) / 2 - x)) := by
    intro a b
    by_cases h : ¬ s a = 1 ∧ ¬ s b = 1
    · rcases eq_or_ne a b with rfl | hab
      · obtain ⟨τ, X, h1, h2, h3, h4, h5⟩ := SquareAndPlusSignForms.sqForm B H HPc Kc hK hFM hTen hSq hηK (hν a) (hσ a).1
          (hσ a).2.2.1 (hs a) (hps a) (hdifν a)
        exact ⟨τ, X, h2, h1, fun _ _ => ⟨h4, h5⟩⟩
      · obtain ⟨τ, X, h1, h2, h3, h4, h5⟩ := pairForm B H Kc hK hFM hTen hSq hηK (hν a) (hν b) (hσ a).1 (hσ b).1
          (hσ a).2.2.1 (hσ b).2.2.1 (hm1 a h.1 ▸ hps a) (hm1 b h.2 ▸ hps b) (hdif2 a b hab)
        exact ⟨τ, X, h2, h1, fun _ _ => ⟨h4, h5⟩⟩
    · obtain ⟨⟨τ, hτ⟩, h2⟩ := (B.ops p (dd a) K (σ a) hfdK (hσ a).2.1).1 (dd b) (σ b) (hσ b).2.1
      obtain ⟨h3, h4, -⟩ := h2 τ hτ
      exact ⟨τ, 0, h3, h4, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose τ Fb hτr hτt hFb using hminus
  obtain ⟨A', hBC⟩ := L.bc F K hN hNK hFK {π}
  have hmtK : FrobeniusSatakeMatch ι A' w ρ := (((Kc.m F hN p ι n {π} w ρ hρ hGeo.unr).2 hMt).2.2.2.1 K A' hNK hFK).1 hBC
  have hinf : ∀ J, isobaricInfinityType A' J = isobaricInfinityType ({π} : W.I F) J := L.baseChangeInput F K hN hNK hFK {π} A' hBC
  have htA : IsTemperedAlmostEverywhere₂ A' := AlmostEverywhereUntwisting.tempered_of_algebraic Kc hNK (fun J z hz => hAlg J z (by rw [← hinf J]; exact hz))
  have hAfi : ∀ j : Qb →+* Ql p, isobaricInfinityType (∑ a, if s a = 1 then Fa a else 0) (ι.toRingHom.comp j) =
      (∑ a, if s a = 1 then ν a j else 0).map fun x : ℤ => ((w : ℂ) / 2 - x) := fun j => by
    rw [StrongIrreducibilityTrace.infI_sum, ← SplitSumAlgebraicity.map_sum_ite]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [StrongIrreducibilityTrace.infI_ite]
    split_ifs with h
    · exact (hFa a h).2 j
    · rfl
  have htAf := AlmostEverywhereUntwisting.tempered_of_algebraic Kc hNK (SplitSumAlgebraicity.alg_of_inf hAfi)
  obtain ⟨T1, h1⟩ := L.ten K hNK A' A' htA
  obtain ⟨T2, h2⟩ := L.ten K hNK _ _ htAf
  obtain ⟨T3, h3⟩ := L.ten K hNK A' (∑ a, if s a = 1 then Fa a else 0) htA
  have heq := FrobeniusTraceFormIdentity.form_identity_of_frobenius_traces B L Kc hNK hρK hsum (fun a => s a = 1) hmtK Fa (fun a h => (hFa a h).1) τ hτr hτt Fb
    (fun a b ha hb => (hFb a b ha hb).1) h1 h2 h3
  intro j
  have hBi : isobaricInfinityType (∑ a, ∑ b, if ¬s a = 1 ∧ ¬s b = 1 then Fb a b else 0) (ι.toRingHom.comp j) =
      pairwiseSums ((∑ a, if ¬s a = 1 then ν a j else 0).map fun x : ℤ => ((w : ℂ) / 2 - x))
        ((∑ a, if ¬s a = 1 then ν a j else 0).map fun x : ℤ => ((w : ℂ) / 2 - x)) := by
    rw [StrongIrreducibilityTrace.infI_sum, ← SplitSumAlgebraicity.map_sum_ite, ← SplitSumAlgebraicity.sumM_sum_ite]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [StrongIrreducibilityTrace.infI_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [StrongIrreducibilityTrace.infI_ite]
    split_ifs with h
    · rw [(hFb a b h.1 h.2).2 j, SymmetricSquareCase.pairwiseSums_map (fun x : ℤ => (w : ℂ) / 2 - x)
        (fun x : ℤ => (((w + w : ℤ) : ℂ) / 2 - x)) fun x y => by push_cast; ring]
    · rfl
  have e := congrArg (fun X => isobaricInfinityType X (ι.toRingHom.comp j)) heq
  simp only [DihedralCase.infinityType_add] at e
  rw [L.tensorInfinityType₂ K hNK _ _ _ h1, L.tensorInfinityType₂ K hNK _ _ _ h2, L.tensorInfinityType₂ K hNK _ _ _ h3, hBi, hAfi j] at e
  have huv : (∑ a, if s a = 1 then ν a j else 0).map (fun x : ℤ => ((w : ℂ) / 2 - x)) +
      (∑ a, if ¬s a = 1 then ν a j else 0).map (fun x : ℤ => ((w : ℂ) / 2 - x)) =
      (μ j).map fun x : ℤ => ((w : ℂ) / 2 - x) := by
    rw [← Multiset.map_add, SplitSumAlgebraicity.split_sum (fun a => s a = 1) fun a => ν a j, hνμ j]
  have hcard : Multiset.card (isobaricInfinityType A' (ι.toRingHom.comp j)) =
      Multiset.card ((∑ a, if s a = 1 then ν a j else 0).map (fun x : ℤ => ((w : ℂ) / 2 - x))) +
      Multiset.card ((∑ a, if ¬s a = 1 then ν a j else 0).map (fun x : ℤ => ((w : ℂ) / 2 - x))) := by
    rw [← Multiset.card_add, huv, Multiset.card_map, hGeo.card j, ((Kc.a K hNK).1 A').2.1 _,
      AlmostEverywhereUntwisting.isobaric_rank_eq_of_matches Kc hNK hρK hGeoK.unr hmtK]
  rw [← hinf, square hcard e, huv]

end ExactWeights
end NonPolarizableAndCovers
end
end
section
namespace NonPolarizableAndCovers

theorem exactWeightsConclusion_holds : NonPolarizableAndCovers.EndWeightsImplication := ExactWeights.exactWeightsConclusion

end NonPolarizableAndCovers
end
