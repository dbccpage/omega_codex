import Gln.GaussianModel.Ramanujan.Labels.RankRings
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

namespace RamanujanBound.Labels

open TensorProduct Polynomial Filter Topology

variable {F K A B : Type} [Field F] [CommRing K] [Algebra F K] [Ring A] [Algebra F A] [Ring B] [Algebra F B]

def coef (f : K →ₗ[F] F) : K ⊗[F] A →ₗ[F] A := TensorProduct.lift (LinearMap.lsmul F A ∘ₗ f)

@[simp] theorem coef_tmul (f : K →ₗ[F] F) (b : K) (a : A) : coef f (b ⊗ₜ a) = f b • a := rfl

theorem coef_mul (f : K →ₗ[F] F) (x : K ⊗[F] A) (a : A) : coef f (x * 1 ⊗ₜ a) = coef f x * a := by
  induction x <;> simp_all [add_mul]

variable (K) in
abbrev ext (φ : A →ₐ[F] B) : K ⊗[F] A →ₐ[K] K ⊗[F] B := Algebra.TensorProduct.map (.id K K) φ

theorem coef_ext (f : K →ₗ[F] F) (φ : A →ₐ[F] B) (x : K ⊗[F] A) : coef f (ext K φ x) = φ (coef f x) := by
  induction x <;> simp_all

theorem sum_coef {ι : Type} [Fintype ι] (b : Module.Basis ι F K) (x : K ⊗[F] A) : ∑ i, b i ⊗ₜ coef (b.coord i) x = x := by
  induction x with
  | tmul c a => simp only [coef_tmul, ← smul_tmul, ← sum_tmul]; simp
  | add x y h k => simp [tmul_add, Finset.sum_add_distrib, h, k]

def NearUnit (ν : RankFn A) (ε : ℝ) (x : K ⊗[F] A) : Prop := ∃ u, IsUnit u ∧ ∀ f, ν (coef f (x - u)) ≤ ε

theorem NearUnit.mono {ν : RankFn A} {ε δ} {x : K ⊗[F] A} (h : NearUnit ν ε x) (l : ε ≤ δ) : NearUnit ν δ x :=
  h.imp fun _ h => ⟨h.1, fun f => (h.2 f).trans l⟩

def HasCommutingMatrixRings (ν : RankFn A) (S : Set A) : Prop :=
  ∀ s : Finset A, ∀ ε > 0, ∃ (m : ℕ) (φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ →+* A),
    (∀ M, φ M ∈ S ∧ ∀ x ∈ s, Commute (φ M) x) ∧ ν (φ (.single (.last m) (.last m) 1)) ≤ ε

def shiftMat (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := .of fun i j => if i.1 = j + 1 then 1 else 0

theorem exists_companion [Nontrivial K] (m : ℕ) (b : K) : ∃ C : Matrix (Fin (m + 1)) (Fin (m + 1)) K,
    IsNilpotent (C - algebraMap K _ b) ∧ ∀ i, ∀ j ≠ .last m, C i j = shiftMat m i j := by
  let P := AdjoinRoot.powerBasis' ((monic_X_sub_C b).pow (m + 1))
  have d : P.dim = m + 1 := by simp [P, (monic_X_sub_C b).natDegree_pow]
  obtain ⟨v, e⟩ : ∃ v : Module.Basis (Fin (m + 1)) K _, ∀ i, v i = P.gen ^ i.1 := ⟨P.basis.reindex (finCongr d), by simp⟩
  refine ⟨Algebra.leftMulMatrix v P.gen, ?_, fun i j n => ?_⟩
  · rw [← (Algebra.leftMulMatrix v).commutes, ← map_sub]
    exact .map ⟨m + 1, (map_pow (AdjoinRoot.mk _) (X - C b) _).symm.trans AdjoinRoot.mk_self⟩ _
  · have l := Fin.val_lt_last n
    rw [Algebra.leftMulMatrix_eq_repr_mul, e, ← pow_succ', ← e ⟨j + 1, by omega⟩]
    simp [shiftMat, Finsupp.single_apply, Fin.ext_iff, eq_comm]

theorem exists_finset_commute (x : K ⊗[F] A) : ∃ s : Finset A, ∀ a, (∀ y ∈ s, Commute a y) → Commute (1 ⊗ₜ a) x := by
  classical
  induction x with
  | tmul b y => exact ⟨{y}, fun a h => (Commute.all ..).tmul (h y (by simp))⟩
  | add x y h k =>
    obtain ⟨s, h⟩ := h; obtain ⟨t, k⟩ := k
    exact ⟨s ∪ t, fun a c => (h a (by grind)).add_right (k a (by grind))⟩

theorem NearUnit.shift [Nontrivial K] {ν : RankFn A} {ε} {x y : K ⊗[F] A} {b : K} (h : NearUnit ν ε (x + b • y)) :
    ∃ s : Finset A, ∀ (m : ℕ) (φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ →+* A), (∀ M, ∀ x ∈ s, Commute (φ M) x) →
      NearUnit ν (ε + ν (φ (.single (.last m) (.last m) 1))) (x + 1 ⊗ₜ φ (shiftMat m) * y) := by
  classical
  obtain ⟨u, unit, near⟩ := h
  obtain ⟨s, hs⟩ := exists_finset_commute u
  obtain ⟨t, ht⟩ := exists_finset_commute y
  refine ⟨s ∪ t, fun m φ c => ?_⟩
  let Ψ := Algebra.TensorProduct.lift (Algebra.ofId K (K ⊗[F] A)) (Algebra.TensorProduct.includeRight.toRingHom.comp φ).toIntAlgHom
    fun _ _ => Algebra.commute_algebraMap_left ..
  let Φ := Ψ.toRingHom.comp (matrixEquivTensor (Fin (m + 1)) ℤ K).toRingHom
  have val (a : K) (M) : Φ (a • M.map (algebraMap ℤ K)) = a ⊗ₜ φ M := by
    rw [← matrixEquivTensor_apply_symm]; simp [Φ, Ψ, -matrixEquivTensor_apply_symm]
  have comm {w : K ⊗[F] A} (h : ∀ M, Commute (1 ⊗ₜ φ M) w) (N) : Commute (Φ N) w := by
    change Commute (Ψ (matrixEquivTensor _ ℤ K N)) w
    induction matrixEquivTensor _ ℤ K N with
    | tmul a M => exact (Algebra.commute_algebraMap_left a w).mul_left (h M)
    | add _ _ h k => rw [map_add]; exact h.add_left k
  have cu := comm fun M => hs _ fun x m => c M x (by simp [m])
  have cy := comm fun M => ht _ fun x m => c M x (by simp [m])
  obtain ⟨C, nil, hC⟩ := exists_companion m b
  let Z := (shiftMat m).map (algebraMap ℤ K)
  refine ⟨u + Φ (C - algebraMap K _ b) * y, ?_, fun f => ?_⟩
  · obtain ⟨u, rfl⟩ := unit
    have := (((cy _).mul_right (cu _).units_inv_right).isNilpotent_mul_right (nil.map Φ)).isUnit_one_add.mul u.isUnit
    simpa only [add_mul, one_mul, mul_assoc, Units.inv_mul, mul_one] using this
  have e : Z - C = (Z - C) * (1 : K) • (Matrix.single (.last m) (.last m) 1).map (algebraMap ℤ K) := by
    rw [Matrix.map_single]; ext i j; by_cases n : j = .last m
    · simp [n]
    · simp [n, hC i j n, Z]
  have hb : Φ (algebraMap K _ b) = b ⊗ₜ 1 := by simpa [Algebra.algebraMap_eq_smul_one] using val b 1
  have hz : Φ Z = 1 ⊗ₜ φ (shiftMat m) := by simpa only [one_smul] using val 1 (shiftMat m)
  have : x + 1 ⊗ₜ φ (shiftMat m) * y - (u + Φ (C - algebraMap K _ b) * y) = x + b • y - u + y * Φ (Z - C) := by
    rw [← (cy _).eq, map_sub, map_sub, hb, hz, Algebra.smul_def, show algebraMap K (K ⊗[F] A) b = b ⊗ₜ 1 from rfl]; noncomm_ring
  rw [this, e, map_mul, val, ← mul_assoc, map_add, coef_mul]
  exact (ν.add_le ..).trans (add_le_add (near f) (ν.mul_le_right ..))

section

variable {T : Type} {K : T → Type} [∀ l, CommRing (K l)] [∀ l, Nontrivial (K l)] [∀ l, Algebra F (K l)] {ν : RankFn A} {S : Set A}

theorem HasCommutingMatrixRings.general (h : HasCommutingMatrixRings ν S) (t : Finset T) {J : Type} (s : Finset J) (y : ∀ l, J → K l ⊗[F] A) (b : ∀ l, J → K l)
    (x : ∀ l, K l ⊗[F] A) (ε : T → ℝ) (near : ∀ l ∈ t, NearUnit ν (ε l) (x l + ∑ j ∈ s, b l j • y l j)) {δ : ℝ} (pos : 0 < δ) :
    ∃ z : J → A, (∀ j ∈ s, z j ∈ S) ∧ ∀ l ∈ t, NearUnit ν (ε l + δ) (x l + ∑ j ∈ s, 1 ⊗ₜ z j * y l j) := by
  classical
  induction s using Finset.induction generalizing x ε δ with
  | empty => exact ⟨0, by simp, fun l m => by simpa using (near l m).mono (le_add_of_nonneg_right pos.le)⟩
  | insert j s n ih =>
    simp only [Finset.sum_insert n, add_comm (b _ j • _), ← add_assoc] at near
    choose! w hw using fun l m => (near l m).shift
    obtain ⟨m, φ, c, small⟩ := h (t.biUnion w) _ (half_pos pos)
    obtain ⟨z, mem, hz⟩ := ih (fun l => x l + 1 ⊗ₜ φ (shiftMat m) * y l j) (fun l => ε l + δ / 2)
      (fun l k => by
        rw [add_right_comm]
        exact (hw l k m φ fun M a i => (c M).2 a (Finset.mem_biUnion.2 ⟨l, k, i⟩)).mono (by linarith)) (half_pos pos)
    refine ⟨Function.update z j (φ (shiftMat m)), by grind, fun l k => ?_⟩
    rw [Finset.sum_insert n, Finset.sum_congr rfl fun i m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m n)]]
    simpa [add_assoc] using hz l k

theorem HasCommutingMatrixRings.exists_general (h : HasCommutingMatrixRings ν S) (t : Finset T) {G : Type} [AddCommMonoid G] (y : ∀ l, G →+ K l ⊗[F] A)
    (mul : ∀ z ∈ S, ∀ g, ∃ g', ∀ l, y l g' = 1 ⊗ₜ z * y l g) (ε : T → ℝ)
    (near : ∀ l ∈ t, ∃ x ∈ Submodule.span (K l) (.range (y l)), NearUnit ν (ε l) x) {δ : ℝ} (pos : 0 < δ) :
    ∃ g, ∀ l ∈ t, NearUnit ν (ε l + δ) (y l g) := by
  classical
  simp only [Finsupp.mem_span_range_iff_exists_finsupp, exists_exists_eq_and] at near
  choose! b hb using near
  choose! act e using mul
  obtain ⟨z, mem, hz⟩ := h.general t (t.biUnion fun l => (b l).support) (fun l => y l) (fun l => b l) 0 ε (fun l m => by
    have := hb l m
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun l => (b l).support) m) _ (by simp)] at this
    simpa using this) pos
  refine ⟨∑ g ∈ t.biUnion fun l => (b l).support, act (z g) g, fun l m => ?_⟩
  rw [map_sum, Finset.sum_congr rfl fun g m => e _ (mem g m) g l]
  simpa using hz l m

end

end RamanujanBound.Labels
