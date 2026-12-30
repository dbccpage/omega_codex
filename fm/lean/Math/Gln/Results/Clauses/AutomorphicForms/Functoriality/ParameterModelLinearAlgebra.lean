import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.SemisimpleDecomposition
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HaarMean
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Polynomial Finset
open scoped Nat

noncomputable section
namespace MainClauses.ArithmeticGeometry.FunctorialOperations.Model
open LocalLanglandsTheory TotallyRealAndCMFunctoriality IsobaricReciprocityDirectSums IsobaricReciprocityDirectSums.SemiLin

theorem sym_mem {α : Type} (A : Subalgebra ℂ (α → ℂ)) (g : α → Mat 2) (h : ∀ i j, (fun a => g a i j) ∈ A) (k i j) :
    (fun a => symPowerMatrix k (g a) i j) ∈ A := by
  have mul (p q : α → ℂ[X]) (hp : ∀ i, (fun a => (p a).coeff i) ∈ A) (hq : ∀ i, (fun a => (q a).coeff i) ∈ A) (i) :
      (fun a => (p a * q a).coeff i) ∈ A := by
    have e : (fun a => (p a * q a).coeff i) = ∑ z ∈ antidiagonal i, (fun a => (p a).coeff z.1) * fun a => (q a).coeff z.2 := by
      funext a
      simp only [coeff_mul, Finset.sum_apply, Pi.mul_apply]
    exact e ▸ sum_mem fun z _ => mul_mem (hp _) (hq _)
  have pow (p : α → ℂ[X]) (hp : ∀ i, (fun a => (p a).coeff i) ∈ A) (n : ℕ) : ∀ i, (fun a => (p a ^ n).coeff i) ∈ A := by
    induction n with
    | zero => exact fun i => A.algebraMap_mem ((1 : ℂ[X]).coeff i)
    | succ n ih => simpa only [pow_succ] using mul _ _ ih hp
  have lin (u v : α → ℂ) (hu : u ∈ A) (hv : v ∈ A) (i) : (fun a => (C (u a) + C (v a) * X).coeff i) ∈ A := by
    have e : (fun a => (C (u a) + C (v a) * X).coeff i) = (1 : ℂ[X]).coeff i • u + (X : ℂ[X]).coeff i • v := by
      funext a
      rw [← mul_one (C (u a)), coeff_add, coeff_C_mul, coeff_C_mul, mul_comm, mul_comm (v a)]
      rfl
    exact e ▸ add_mem (A.smul_mem hu _) (A.smul_mem hv _)
  exact mul _ _ (pow _ (lin _ _ (h 0 0) (h 1 0)) _) (pow _ (lin _ _ (h 0 1) (h 1 1)) _) i

theorem exp_eq {n K : ℕ} {A : Mat n} (h : A ^ K = 0) : NormedSpace.exp A = ∑ m ∈ range K, (m ! : ℂ)⁻¹ • A ^ m := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  exact tsum_eq_sum fun m hm => by rw [pow_eq_zero_of_le (not_lt.1 (mt mem_range.2 hm)) h, smul_zero]

theorem map_exp {n m : ℕ} (f : Mat n →ₐ[ℂ] Mat m) {A : Mat n} (h : IsNilpotent A) : f (NormedSpace.exp A) = NormedSpace.exp (f A) := by
  obtain ⟨K, h⟩ := h
  rw [exp_eq h, exp_eq (K := K) (by rw [← map_pow, h, map_zero])]
  simp only [map_sum, map_smul, map_pow]

theorem symN_pow_apply (k m : ℕ) : ∀ i j : Fin (k + 1), (symPowerDerivation k E2 ^ m) i j = if j.val = i.val + m then (j.val.descFactorial m : ℂ) else 0 := by
  induction m with
  | zero => exact fun i j => by simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ m ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply]
    simp only [symPowerDerivation_nilpotent_apply, ih]
    by_cases h : j.val = i.val + (m + 1)
    · rw [ite_eq_left h, sum_eq_single ⟨i.val + 1, by omega⟩ (fun l _ hl => by rw [ite_eq_right fun e => hl (Fin.ext e), zero_mul]) (by simp),
        ite_eq_left rfl, ite_eq_left (by simp only; omega), Nat.descFactorial_succ, Nat.cast_mul, show j.val - m = i.val + 1 by omega]
    · rw [ite_eq_right h]
      refine sum_eq_zero fun l _ => ?_
      by_cases e : l.val = i.val + 1
      · rw [ite_eq_right (c := j.val = _) (by omega), mul_zero]
      · rw [ite_eq_right e, zero_mul]

theorem symM_unipotent_eq_exp (k : ℕ) (t : ℂ) : symPowerMatrix k !![1, t; 0, 1] = NormedSpace.exp (t • symPowerDerivation k E2) := by
  rw [exp_eq (K := k + 1) (by rw [_root_.smul_pow, symPowerDerivation_pow_succ_eq_zero, smul_zero])]
  ext i j
  have e : symPowerMatrix k !![1, t; 0, 1] i j = t ^ (j.val - i.val) * (j.val.choose i.val : ℂ) := by
    rw [← coeff_X_add_C_pow, add_comm X]
    simp [symPowerMatrix]
  rw [e, Matrix.sum_apply]
  simp only [_root_.smul_pow, Matrix.smul_apply, symN_pow_apply, smul_eq_mul]
  by_cases h : i.val ≤ j.val
  · rw [sum_eq_single (j.val - i.val) (fun l _ hl => by rw [ite_eq_right (by omega), mul_zero, mul_zero]) (fun hl => (hl (mem_range.2 (by omega))).elim),
      ite_eq_left (by omega), Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm h, Nat.cast_mul]
    have : ((j.val - i.val)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (not_le.1 h), Nat.cast_zero, mul_zero]
    exact (sum_eq_zero fun l _ => by rw [ite_eq_right (by omega), mul_zero, mul_zero]).symm

theorem topologicalGroup : IsTopologicalGroup SU2 where
  continuous_mul := continuous_induced_rng.2 ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  continuous_inv := continuous_induced_rng.2 continuous_subtype_val.star

theorem compactSpace : CompactSpace SU2 :=
  isCompact_iff_compactSpace.1 ((isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset
    (isClosed_unitary.inter (isClosed_eq (f := fun A : Mat 2 => (id A).det) continuous_id.matrix_det continuous_const))
    fun _ h i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary h.1 i j))

variable {r k : ℕ} {n : Fin k → ℕ} (D : Split ℂ r n)

def block : (∀ i, Mat (n i)) →ₐ[ℂ] Mat r := .ofLinearMap
  ⟨⟨fun M => ∑ i, D.s i * M i * D.p i, fun M M' => by simp only [Pi.add_apply, Matrix.mul_add, Matrix.add_mul, sum_add_distrib]⟩,
    fun c M => by simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sum, RingHom.id_apply]⟩
  (by simpa using D.sum) fun M M' => by
    change ∑ i, D.s i * (M * M') i * D.p i = (∑ i, D.s i * M i * D.p i) * ∑ i, D.s i * M' i * D.p i
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_assoc (D.s i * M i), (on_sum D M' i).1, Pi.mul_apply]
    simp only [Matrix.mul_assoc]

theorem on_block (M : ∀ i, Mat (n i)) : D.IsMatrixDirectSum (block D M) M := on_sum D M

theorem nil_pi {M : ∀ i, Mat (n i)} (h : ∀ i, IsNilpotent (M i)) : IsNilpotent M := by
  choose K hK using h
  exact ⟨univ.sup K, funext fun i => pow_eq_zero_of_le (le_sup (mem_univ i)) (hK i)⟩

theorem block_exp {M : ∀ i, Mat (n i)} (h : IsNilpotent M) : block D (fun i => NormedSpace.exp (M i)) = NormedSpace.exp (block D M) := by
  obtain ⟨K, h⟩ := h
  have e : (fun i => NormedSpace.exp (M i)) = ∑ m ∈ range K, (m ! : ℂ)⁻¹ • M ^ m := funext fun i => by
    rw [exp_eq (congrFun h i), Finset.sum_apply]
    rfl
  rw [e, exp_eq (K := K) (by rw [← map_pow, h, map_zero])]
  simp only [map_sum, map_smul, map_pow]

theorem block_mem {α : Type} (A : Subalgebra ℂ (α → ℂ)) (M : α → ∀ i, Mat (n i)) (h : ∀ i a b, (fun g => M g i a b) ∈ A) (a b) :
    (fun g => block D (M g) a b) ∈ A := by
  have e : (fun g => block D (M g) a b) = ∑ i, ∑ v, ∑ u, (D.s i a u * D.p i v b) • fun g => M g i u v := by
    funext g
    change (∑ i, D.s i * M g i * D.p i) a b = _
    simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_right_comm]
  exact e ▸ sum_mem fun i _ => sum_mem fun v _ => sum_mem fun u _ => A.smul_mem (h i u v) _

def Reducible {G : Type} (T : G → Mat r) : Prop := ∀ W, Stable T W → ∃ W', Stable T W' ∧ IsCompl W W'

theorem reducible_block {G : Type} (M : G → ∀ i, Mat (n i)) (h : ∀ i, Reducible fun g => M g i) : Reducible fun g => block D (M g) := fun W st => by
  have hs (g i v) : block D (M g) *ᵥ D.s i *ᵥ v = D.s i *ᵥ M g i *ᵥ v := by rw [mulVec_mulVec, mulVec_mulVec, (on_block D _ i).2]
  have sup {U U'} (a : Stable (fun g => block D (M g)) U) (b : Stable (fun g => block D (M g)) U') : Stable (fun g => block D (M g)) (U ⊔ U') := fun g v hv => by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
    exact mulVec_add _ y z ▸ Submodule.add_mem_sup (a g y hy) (b g z hz)
  have key (t : Finset (Fin k)) : ∃ W', Stable (fun g => block D (M g)) W' ∧ Disjoint W W' ∧ ∀ i ∈ t, ∀ v, D.s i *ᵥ v ∈ W ⊔ W' := by
    induction t using Finset.induction_on with
    | empty => exact ⟨⊥, fun g v hv => by simp [(Submodule.mem_bot ℂ).1 hv], disjoint_bot_right, by simp⟩
    | insert i t _ ih =>
      obtain ⟨W', a, b, c⟩ := ih
      obtain ⟨U, d, e⟩ := h i ((W ⊔ W').comap (D.s i).mulVecLin) fun g v hv => by
        change D.s i *ᵥ M g i *ᵥ v ∈ W ⊔ W'
        exact hs g i v ▸ sup st a g _ hv
      refine ⟨W' ⊔ U.map (D.s i).mulVecLin, sup a ?_, b.disjoint_sup_right_of_disjoint_sup_left (Submodule.disjoint_def.2 ?_), fun j hj v => ?_⟩
      · rintro g _ ⟨u, hu, rfl⟩
        exact ⟨_, d g u hu, (hs g i u).symm⟩
      · rintro _ hv ⟨u, hu, rfl⟩
        rw [Submodule.disjoint_def.1 e.disjoint u hv hu, map_zero]
      · rw [← sup_assoc]
        obtain rfl | hj := mem_insert.1 hj
        · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (e.sup_eq_top.ge (Submodule.mem_top (x := v)))
          exact mulVec_add _ y z ▸ Submodule.add_mem_sup hy ⟨z, hz, rfl⟩
        · exact Submodule.mem_sup_left (c j hj v)
  obtain ⟨W', a, b, c⟩ := key univ
  exact ⟨W', a, b, codisjoint_iff_le_sup.2 fun v _ => sum_mulVec_eq D v ▸ sum_mem fun i hi => c i hi _⟩

end MainClauses.ArithmeticGeometry.FunctorialOperations.Model
