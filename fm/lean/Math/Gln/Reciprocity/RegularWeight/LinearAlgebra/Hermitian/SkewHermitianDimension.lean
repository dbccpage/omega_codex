import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.PairMorphismsTransfer
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.NewtonIdentities
section
open Matrix Module
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace WeightedShifting
namespace SkewHermitianDimension
variable {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem star_rat (q : ℚ) : star (q : K) = q := by simp
variable (K ι) in
def skewHermitianSubmodule₂ : Submodule ℚ (Matrix ι ι K) where
  carrier := {B | Bᴴ = -B}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *; rw [conjTranspose_add, ha, hb, neg_add]
  zero_mem' := by simp
  smul_mem' c B hB := by
    simp only [Set.mem_ofPred_eq] at *
    ext i j
    have e := congrFun (congrFun hB i) j
    simp only [conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply] at e ⊢
    rw [Rat.smul_def, Rat.smul_def, star_mul', star_rat, e, mul_neg]
variable (K ι) in
def hrm : Submodule ℚ (Matrix ι ι K) where
  carrier := {B | Bᴴ = B}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *; rw [conjTranspose_add, ha, hb]
  zero_mem' := by simp
  smul_mem' c B hB := by
    simp only [Set.mem_ofPred_eq] at *
    ext i j
    have e := congrFun (congrFun hB i) j
    simp only [conjTranspose_apply, Matrix.smul_apply] at e ⊢
    rw [Rat.smul_def, Rat.smul_def, star_mul', star_rat, e]
variable (K ι) in
def dif : Matrix ι ι K →ₗ[ℚ] Matrix ι ι K where
  toFun B := B - Bᴴ
  map_add' a b := by rw [conjTranspose_add]; abel
  map_smul' c B := by
    ext i j
    simp only [Matrix.sub_apply, conjTranspose_apply, Matrix.smul_apply, RingHom.id_apply]
    rw [Rat.smul_def, Rat.smul_def, Rat.smul_def, star_mul', star_rat, mul_sub]
def matrixScalarMul (ξ : K) : Matrix ι ι K →ₗ[ℚ] Matrix ι ι K where
  toFun B := ξ • B
  map_add' a b := smul_add ξ a b
  map_smul' c B := by simp only [RingHom.id_apply]; exact (smul_comm c ξ B).symm
theorem matrixScalarMul_injective {ξ : K} (hξ : ξ ≠ 0) : Function.Injective (matrixScalarMul (ι := ι) ξ) := fun a b h => by
  have h' : ξ • a = ξ • b := h
  exact smul_right_injective _ hξ h'
theorem range_dif : LinearMap.range (dif K ι) = skewHermitianSubmodule₂ K ι := by
  apply le_antisymm
  · rintro _ ⟨B, rfl⟩
    show (B - Bᴴ)ᴴ = -(B - Bᴴ)
    rw [conjTranspose_sub, conjTranspose_conjTranspose, neg_sub]
  · intro C hC
    have hC' : Cᴴ = -C := hC
    refine ⟨(1 / 2 : ℚ) • C, ?_⟩
    show (1 / 2 : ℚ) • C - ((1 / 2 : ℚ) • C)ᴴ = C
    ext i j
    have e := congrFun (congrFun hC' i) j
    simp only [Matrix.sub_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply] at e ⊢
    rw [Rat.smul_def, Rat.smul_def, star_mul', star_rat, e]; push_cast; ring
theorem ker_dif : LinearMap.ker (dif K ι) = hrm K ι := by
  ext B
  show B - Bᴴ = 0 ↔ Bᴴ = B
  rw [sub_eq_zero, eq_comm]
theorem finrank_hermitian_eq_finrank_skewHermitian {ξ : K} (hξ : ξ ≠ 0) (hs : star ξ = -ξ) :
    finrank ℚ (hrm K ι) = finrank ℚ (skewHermitianSubmodule₂ K ι) := by
  have h1 : (hrm K ι).map (matrixScalarMul ξ) ≤ skewHermitianSubmodule₂ K ι := by
    rintro _ ⟨B, hB, rfl⟩
    have hB' : Bᴴ = B := hB
    show (ξ • B)ᴴ = -(ξ • B)
    rw [conjTranspose_smul, hB', hs, neg_smul]
  have h2 : (skewHermitianSubmodule₂ K ι).map (matrixScalarMul ξ) ≤ hrm K ι := by
    rintro _ ⟨B, hB, rfl⟩
    have hB' : Bᴴ = -B := hB
    show (ξ • B)ᴴ = ξ • B
    rw [conjTranspose_smul, hB', hs, neg_smul, smul_neg, neg_neg]
  have e1 := (Submodule.equivMapOfInjective _ (matrixScalarMul_injective (ι := ι) hξ) (hrm K ι)).finrank_eq
  have e2 := (Submodule.equivMapOfInjective _ (matrixScalarMul_injective (ι := ι) hξ) (skewHermitianSubmodule₂ K ι)).finrank_eq
  exact le_antisymm (e1.trans_le (Submodule.finrank_mono h1)) (e2.trans_le (Submodule.finrank_mono h2)).ge
theorem two_mul_finrank_skewHermitian {ξ : K} (hξ : ξ ≠ 0) (hs : star ξ = -ξ) :
    2 * finrank ℚ (skewHermitianSubmodule₂ K ι) = Fintype.card ι ^ 2 * finrank ℚ K := by
  have h := LinearMap.finrank_range_add_finrank_ker (dif K ι)
  rw [range_dif, ker_dif, finrank_hermitian_eq_finrank_skewHermitian hξ hs, Module.finrank_matrix] at h
  rw [sq, ← h]; ring
theorem den (B : Matrix ι ι K) : ∃ m : ℕ, 0 < m ∧ ∀ i j, IsIntegral ℤ ((m : K) * B i j) := by
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ ℚ (L := K) (Finset.univ.image fun q : ι × ι => B q.1 q.2)
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun i j => ?_⟩
  have h := hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
  rw [zsmul_eq_mul] at h
  rcases Int.natAbs_eq y with e | e
  · have e' : ((y.natAbs : ℕ) : K) = (y : K) := by conv_rhs => rw [e]
                                                   exact (Int.cast_natCast _).symm
    rw [e']; exact h
  · have e' : ((y.natAbs : ℕ) : K) = -(y : K) := by conv_rhs => rw [e]
                                                    rw [Int.cast_neg, neg_neg, Int.cast_natCast]
    rw [e', neg_mul]; exact h.neg
def toO (L : AddSubgroup (Matrix ι ι K)) (h2 : ∀ B ∈ L, ∀ i j, IsIntegral ℤ (B i j)) :
    L →+ Matrix ι ι (NumberField.RingOfIntegers K) where
  toFun B := Matrix.of fun i j => ⟨B.1 i j, h2 B.1 B.2 i j⟩
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
theorem toIntegralMatrices_injective (L : AddSubgroup (Matrix ι ι K)) (h2 : ∀ B ∈ L, ∀ i j, IsIntegral ℤ (B i j)) :
    Function.Injective (toO L h2) := fun a b h => by
  apply Subtype.ext; ext i j
  have := congrArg (fun M : Matrix ι ι (NumberField.RingOfIntegers K) => (M i j : K)) h
  exact this
end SkewHermitianDimension
end WeightedShifting
end
end
section
open Matrix Module
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace WeightedShifting
namespace SkewHermitianLattice
open SkewHermitianDimension
variable {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem span_eq (L : AddSubgroup (Matrix ι ι K)) (h1 : ∀ B ∈ L, Bᴴ = -B)
    (h3 : ∀ B : Matrix ι ι K, Bᴴ = -B → (∀ i j, IsIntegral ℤ (B i j)) → ∃ n : ℕ, 0 < n ∧ n • B ∈ L)
    {κ : Type} [Fintype κ] (b : Basis κ ℤ L) :
    Submodule.span ℚ (Set.range fun i => ((b i : L) : Matrix ι ι K)) = skewHermitianSubmodule₂ K ι := by
  refine le_antisymm (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h1 _ (b i).2)) fun B hB => ?_
  have hB' : Bᴴ = -B := hB
  obtain ⟨m, hm, hmi⟩ := den B
  obtain ⟨n, hn, hL⟩ := h3 (m • B) (by rw [conjTranspose_nsmul, hB', smul_neg])
    (fun i j => by rw [Matrix.smul_apply, nsmul_eq_mul]; exact hmi i j)
  have hx := congrArg Subtype.val (b.sum_repr ⟨n • m • B, hL⟩)
  simp only [AddSubgroup.val_finsetSum, AddSubgroup.coe_zsmul] at hx
  have e : ((n * m : ℕ) : ℚ) • B = ∑ i, ((b.repr ⟨n • m • B, hL⟩ i : ℤ) : ℚ) • ((b i : L) : Matrix ι ι K) := by
    rw [Nat.cast_smul_eq_nsmul, mul_smul]
    simp only [Int.cast_smul_eq_zsmul]
    exact hx.symm
  have hmem : ((n * m : ℕ) : ℚ) • B ∈ Submodule.span ℚ (Set.range fun i => ((b i : L) : Matrix ι ι K)) := by
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hne : ((n * m : ℕ) : ℚ) ≠ 0 := by positivity
  have := Submodule.smul_mem _ ((n * m : ℕ) : ℚ)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
theorem lat (L : AddSubgroup (Matrix ι ι K)) (h1 : ∀ B ∈ L, Bᴴ = -B) (h2 : ∀ B ∈ L, ∀ i j, IsIntegral ℤ (B i j))
    (h3 : ∀ B : Matrix ι ι K, Bᴴ = -B → (∀ i j, IsIntegral ℤ (B i j)) → ∃ n : ℕ, 0 < n ∧ n • B ∈ L) :
    Nonempty (Basis (Fin (finrank ℚ (skewHermitianSubmodule₂ K ι))) ℤ L) := by
  have : Module.Finite ℤ L := Module.Finite.of_injective (toO L h2).toIntLinearMap (toIntegralMatrices_injective L h2)
  have : IsAddTorsionFree L := ⟨fun n hn a c h => by
    apply Subtype.ext; ext i j
    have e := congrFun (congrFun (congrArg Subtype.val h) i) j
    simp only [AddSubgroup.coe_nsmul, Matrix.smul_apply, nsmul_eq_mul] at e
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hn) e⟩
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ L
  have hli : LinearIndependent ℤ fun i => ((b i : L) : Matrix ι ι K) :=
    b.linearIndependent.map' L.subtype.toIntLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hliQ := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hli
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = finrank ℚ (skewHermitianSubmodule₂ K ι) := by
    rw [← span_eq L h1 h3 b, finrank_span_eq_card hliQ]
  exact ⟨b.reindex (Fintype.equivFinOfCardEq hcard)⟩
theorem lat_d {ξ : K} (hξ : ξ ≠ 0) (hs : star ξ = -ξ) (d : ℕ) (hd : 2 * d = Fintype.card ι ^ 2 * finrank ℚ K)
    (L : AddSubgroup (Matrix ι ι K)) (h1 : ∀ B ∈ L, Bᴴ = -B) (h2 : ∀ B ∈ L, ∀ i j, IsIntegral ℤ (B i j))
    (h3 : ∀ B : Matrix ι ι K, Bᴴ = -B → (∀ i j, IsIntegral ℤ (B i j)) → ∃ n : ℕ, 0 < n ∧ n • B ∈ L) :
    Nonempty (Basis (Fin d) ℤ L) := by
  have e := two_mul_finrank_skewHermitian (ι := ι) hξ hs
  have : finrank ℚ (skewHermitianSubmodule₂ K ι) = d := by omega
  rw [← this]; exact lat L h1 h2 h3
end SkewHermitianLattice
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace BaseChangeEquivalence
open scoped Matrix
def uM {R A Ti V : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype Ti] (f : R →+* ℂ) (ev : A →+* ℂ)
    (hev : ∀ c, ev (algebraMap R A c) = f c) (q : Matrix V Ti ℂ) : (Ti → A) →ₛₗ[f] (V → ℂ) where
  toFun v := q *ᵥ (fun x => ev (v x))
  map_add' v v' := by
    have : (fun x => ev ((v + v') x)) = (fun x => ev (v x)) + (fun x => ev (v' x)) := by
      funext x; simp
    rw [this, Matrix.mulVec_add]
  map_smul' c v := by
    have : (fun x => ev ((c • v) x)) = f c • (fun x => ev (v x)) := by
      funext x; simp [Algebra.smul_def, hev]
    rw [this, Matrix.mulVec_smul]
theorem evalMulVecMap_apply {R A Ti V : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype Ti] (f : R →+* ℂ) (ev : A →+* ℂ)
    (hev : ∀ c, ev (algebraMap R A c) = f c) (q : Matrix V Ti ℂ) (v : Ti → A) :
    uM f ev hev q v = q *ᵥ (fun x => ev (v x)) := rfl
def phi {Z I0 Ti : Type} [Fintype Ti] {V : I0 → Type} (q : ∀ j, Matrix (V j) Ti ℂ) :
    (Z → Ti → ℂ) →ₗ[ℂ] (∀ i : Z × I0, V i.2 → ℂ) :=
  LinearMap.pi fun i => (Matrix.mulVecLin (q i.2)).comp (LinearMap.proj i.1)
theorem phi_apply {Z I0 Ti : Type} [Fintype Ti] {V : I0 → Type} (q : ∀ j, Matrix (V j) Ti ℂ) (f : Z → Ti → ℂ)
    (i : Z × I0) : phi q f i = q i.2 *ᵥ f i.1 := rfl
theorem phi_bij {Z I0 Ti : Type} [Fintype Ti] {V : I0 → Type} (q : ∀ j, Matrix (V j) Ti ℂ)
    (h : Function.Bijective (fun (v : Ti → ℂ) j => q j *ᵥ v)) : Function.Bijective (phi (Z := Z) q) := by
  constructor
  · intro f f' hff
    funext z
    apply h.1
    funext j
    exact congrFun hff (z, j)
  · intro g
    choose f hf using fun z : Z => h.2 (fun j => g (z, j))
    refine ⟨f, ?_⟩
    funext i
    exact congrFun (hf i.1) i.2
theorem linearIndependent_and_span_top_baseChange {Z I0 Ti ι : Type} [Fintype Ti] {V : I0 → Type} (q : ∀ j, Matrix (V j) Ti ℂ)
    (h : Function.Bijective (fun (v : Ti → ℂ) j => q j *ᵥ v)) (G : ι → Z → Ti → ℂ)
    (hl : LinearIndependent ℂ G) (hs : Submodule.span ℂ (Set.range G) = ⊤) :
    LinearIndependent ℂ (fun m (i : Z × I0) => q i.2 *ᵥ G m i.1) ∧
      Submodule.span ℂ (Set.range fun m (i : Z × I0) => q i.2 *ᵥ G m i.1) = ⊤ := by
  have hb := phi_bij (Z := Z) q h
  have e1 : (fun m (i : Z × I0) => q i.2 *ᵥ G m i.1) = (phi q) ∘ G := by
    funext m i; rfl
  rw [e1]
  refine ⟨hl.map' _ (LinearMap.ker_eq_bot.mpr hb.1), ?_⟩
  rw [Set.range_comp, Submodule.span_image, hs, Submodule.map_top, LinearMap.range_eq_top.mpr hb.2]
theorem eqv_calc {R A Ti V : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype Ti] [Fintype V] (f : R →+* ℂ)
    (ev : A →+* ℂ) (hev : ∀ c, ev (algebraMap R A c) = f c) (q : Matrix V Ti ℂ) (W : Matrix Ti Ti R)
    (ρ : Matrix V V ℂ) (hq : q * W.map f = ρ * q) (t : A) (n : ℕ) (v : Ti → A) :
    uM f ev hev q (fun i => t ^ n * ∑ i', algebraMap R A (W i i') * v i') = (ev t) ^ n • (ρ *ᵥ uM f ev hev q v) := by
  rw [evalMulVecMap_apply, evalMulVecMap_apply]
  have e1 : (fun x => ev (t ^ n * ∑ i', algebraMap R A (W x i') * v i')) = (ev t) ^ n • (W.map f *ᵥ fun x => ev (v x)) := by
    funext x
    simp [Matrix.mulVec, dotProduct, map_sum, hev, Matrix.map_apply]
  rw [e1, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hq, ← Matrix.mulVec_mulVec]
end BaseChangeEquivalence
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace NontrivialRootsOfUnity
open Polynomial
open scoped BigOperators
abbrev geometricSumPoly (R : Type) [CommRing R] (n : ℕ) : R[X] := ∑ i ∈ Finset.range n, (X : R[X]) ^ i
def nontrivialRootsOfUnity₂ (n : ℕ) : Finset ℂ := (nthRootsFinset n (1 : ℂ)).erase 1
theorem mem_nontrivialRootsOfUnity {n : ℕ} (hn : 0 < n) {z : ℂ} : z ∈ nontrivialRootsOfUnity₂ n ↔ z ^ n = 1 ∧ z ≠ 1 := by
  rw [nontrivialRootsOfUnity₂, Finset.mem_erase, mem_nthRootsFinset hn]
  tauto
theorem card_nontrivialRootsOfUnity {n : ℕ} (hn : 0 < n) : (nontrivialRootsOfUnity₂ n).card = n - 1 := by
  have h1 : (1 : ℂ) ∈ nthRootsFinset n (1 : ℂ) := (mem_nthRootsFinset hn _).mpr (one_pow n)
  rw [nontrivialRootsOfUnity₂, Finset.card_erase_of_mem h1, (Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset]
theorem geom_eval {R : Type} [CommRing R] (f : R →+* ℂ) {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ∈ nontrivialRootsOfUnity₂ n) :
    (geometricSumPoly R n).eval₂ f z = 0 := by
  rw [mem_nontrivialRootsOfUnity hn] at hz
  simp only [geometricSumPoly, eval₂_finsetSum, eval₂_X_pow]
  rw [geom_sum_eq hz.2, hz.1, sub_self, zero_div]
theorem natDeg_geom {R : Type} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 0 < n) : (geometricSumPoly R n).natDegree = n - 1 := by
  have hm : (geometricSumPoly R n).Monic := monic_geom_sum_X hn.ne'
  have h1 : (X - C (1 : R)).Monic := monic_X_sub_C 1
  have e : geometricSumPoly R n * (X - C 1) = X ^ n - C 1 := by
    rw [geometricSumPoly, map_one, geom_sum_mul]
  have := congrArg natDegree e
  rw [hm.natDegree_mul h1, natDegree_X_sub_C, natDegree_X_pow_sub_C] at this
  omega
def evalAtRootOfUnity {R : Type} [CommRing R] (f : R →+* ℂ) {n : ℕ} (hn : 0 < n) (z : nontrivialRootsOfUnity₂ n) : AdjoinRoot (geometricSumPoly R n) →+* ℂ :=
  AdjoinRoot.lift f z.1 (geom_eval f hn z.2)
theorem evalRootOfUnity_algebraMap {R : Type} [CommRing R] (f : R →+* ℂ) {n : ℕ} (hn : 0 < n) (z : nontrivialRootsOfUnity₂ n) (c : R) :
    evalAtRootOfUnity f hn z (algebraMap R _ c) = f c := by
  rw [evalAtRootOfUnity, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
theorem evalRootOfUnity_of {R : Type} [CommRing R] (f : R →+* ℂ) {n : ℕ} (hn : 0 < n) (z : nontrivialRootsOfUnity₂ n) (c : R) :
    evalAtRootOfUnity f hn z (AdjoinRoot.of _ c) = f c := by
  rw [evalAtRootOfUnity, AdjoinRoot.lift_of]
theorem evalAtRootOfUnity_root {R : Type} [CommRing R] (f : R →+* ℂ) {n : ℕ} (hn : 0 < n) (z : nontrivialRootsOfUnity₂ n) :
    evalAtRootOfUnity f hn z (AdjoinRoot.root _) = z.1 := by
  rw [evalAtRootOfUnity, AdjoinRoot.lift_root]
theorem mem_span_ev {R : Type} [CommRing R] (f : R →+* ℂ) {n : ℕ} (hn : 0 < n) {Ix : Type} [Fintype Ix] {m : ℕ}
    (bs : Module.Basis (Fin m) R (Ix → AdjoinRoot (geometricSumPoly R n))) (v : Ix → AdjoinRoot (geometricSumPoly R n)) :
    (fun (z : nontrivialRootsOfUnity₂ n) (x : Ix) => evalAtRootOfUnity f hn z (v x)) ∈
      Submodule.span ℂ (Set.range fun j (z : nontrivialRootsOfUnity₂ n) (x : Ix) => evalAtRootOfUnity f hn z (bs j x)) := by
  have e : (fun (z : nontrivialRootsOfUnity₂ n) (x : Ix) => evalAtRootOfUnity f hn z (v x)) =
      ∑ j, f (bs.repr v j) • (fun (z : nontrivialRootsOfUnity₂ n) (x : Ix) => evalAtRootOfUnity f hn z (bs j x)) := by
    conv_lhs => rw [← bs.sum_repr v]
    funext z x
    simp [Finset.sum_apply, Algebra.smul_def, map_sum, evalRootOfUnity_of]
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
theorem delta_mem {R : Type} [CommRing R] (f : R →+* ℂ) {n : ℕ} (hn : 0 < n) {Ix : Type} [Fintype Ix] [DecidableEq Ix]
    {m : ℕ} (bs : Module.Basis (Fin m) R (Ix → AdjoinRoot (geometricSumPoly R n))) (z0 : nontrivialRootsOfUnity₂ n) (x0 : Ix) :
    (fun (z : nontrivialRootsOfUnity₂ n) (x : Ix) => if z = z0 ∧ x = x0 then (1 : ℂ) else 0) ∈
      Submodule.span ℂ (Set.range fun j (z : nontrivialRootsOfUnity₂ n) (x : Ix) => evalAtRootOfUnity f hn z (bs j x)) := by
  set P : ℂ[X] := ∏ y ∈ (nontrivialRootsOfUnity₂ n).erase z0.1, (X - C y) with hP
  have hev : ∀ z : nontrivialRootsOfUnity₂ n, P.eval z.1 = if z = z0 then P.eval z0.1 else 0 := by
    intro z
    split_ifs with h
    · rw [h]
    · rw [hP, eval_prod]
      apply Finset.prod_eq_zero (i := z.1)
      · exact Finset.mem_erase.mpr ⟨fun h' => h (Subtype.ext h'), z.2⟩
      · simp
  have hc : P.eval z0.1 ≠ 0 := by
    rw [hP, eval_prod, Finset.prod_ne_zero_iff]
    intro y hy
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm
  have e : (fun (z : nontrivialRootsOfUnity₂ n) (x : Ix) => if z = z0 ∧ x = x0 then (1 : ℂ) else 0) = (P.eval z0.1)⁻¹ •
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i •
        (fun (z : nontrivialRootsOfUnity₂ n) (x : Ix) => evalAtRootOfUnity f hn z ((Pi.single x0 ((AdjoinRoot.root (geometricSumPoly R n)) ^ i) : Ix → AdjoinRoot (geometricSumPoly R n)) x)) := by
    funext z x
    have h1 : ∀ i, evalAtRootOfUnity f hn z ((Pi.single x0 ((AdjoinRoot.root (geometricSumPoly R n)) ^ i) : Ix → AdjoinRoot (geometricSumPoly R n)) x) = if x = x0 then z.1 ^ i else 0 := by
      intro i
      by_cases hx : x = x0
      · subst hx; simp [map_pow, evalAtRootOfUnity_root]
      · simp [hx]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h1]
    by_cases hx : x = x0
    · simp only [hx, if_true, and_true]
      rw [← eval_eq_sum_range, hev z]
      split_ifs <;> simp [hc]
    · simp [hx]
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem_span_ev f hn bs _))
theorem span_top {R : Type} [CommRing R] (f : R →+* ℂ) {n : ℕ} (hn : 0 < n) {Ix : Type} [Fintype Ix] [DecidableEq Ix]
    {m : ℕ} (bs : Module.Basis (Fin m) R (Ix → AdjoinRoot (geometricSumPoly R n))) :
    Submodule.span ℂ (Set.range fun j (z : nontrivialRootsOfUnity₂ n) (x : Ix) => evalAtRootOfUnity f hn z (bs j x)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have e : g = ∑ z0, ∑ x0, g z0 x0 • (fun (z : nontrivialRootsOfUnity₂ n) (x : Ix) => if z = z0 ∧ x = x0 then (1 : ℂ) else 0) := by
    funext z x
    simp [Finset.sum_apply, ite_and]
  rw [e]
  exact Submodule.sum_mem _ fun z0 _ => Submodule.sum_mem _ fun x0 _ => Submodule.smul_mem _ _ (delta_mem f hn bs z0 x0)
theorem lin_ind {R : Type} [CommRing R] [Nontrivial R] (f : R →+* ℂ) {n : ℕ} (hn : 0 < n) {Ix : Type} [Fintype Ix]
    [DecidableEq Ix] {m : ℕ} (bs : Module.Basis (Fin m) R (Ix → AdjoinRoot (geometricSumPoly R n))) :
    LinearIndependent ℂ (fun j (z : nontrivialRootsOfUnity₂ n) (x : Ix) => evalAtRootOfUnity f hn z (bs j x)) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank (span_top f hn bs).ge
  have hm : (geometricSumPoly R n).Monic := monic_geom_sum_X hn.ne'
  have e1 := bs.indexEquiv (Pi.basis fun _ : Ix => (AdjoinRoot.powerBasis' hm).basis)
  rw [Fintype.card_congr e1, Module.finrank_pi_fintype, Fintype.card_sigma]
  simp [Module.finrank_fintype_fun_eq_card, AdjoinRoot.powerBasis'_dim, natDeg_geom hn, card_nontrivialRootsOfUnity hn, Finset.sum_const,
    mul_comm]
end NontrivialRootsOfUnity
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting.AnnihilatingPolynomialProduct
open ArithmeticGroupCohomology.HochschildSerrePairMaps ArithmeticGroupCohomology.HochschildSerreNaturality
variable {T Γ : Type} [CommRing T] [Group Γ] (N : Subgroup Γ) [N.Normal] {φ : Γ →* Γ} (hφ : ∀ x ∈ N, φ x ∈ N)
theorem aeval_prod_mem_range_inflation (n : ℕ) : ∀ (P : ℕ → Polynomial T) (M : Rep T Γ) (f : EquivariantRepMap φ M M),
    (∀ b c, b + 1 + c = n → ∀ x, Polynomial.aeval ((qPair N hφ f (b + 1)).coh c) (P (b + 1)) x = 0) →
    ∀ x, Polynomial.aeval (f.coh n) (∏ b ∈ Finset.range n, P (b + 1)) x ∈ LinearMap.range ((inflationRepMap N M).coh n) := by
  induction n with
  | zero => exact fun P M f _ x => inf_surj N M _
  | succ n ih =>
    intro P M f h x
    obtain ⟨y, rfl⟩ := ((dimensionShiftShortExact M).ex1 n x).1 (groupCohomology_coind_succ_eq_zero M n _)
    obtain ⟨a, ha⟩ := ih (fun b => P (b + 1)) (shift M) (shPair f) (fun b c e z =>
      coh_inj (cohomologyQuotientConnecting N (dimensionShiftShortExact M) (b + 1)) ⟨dimensionShift_res_connecting_injective N M b, dimensionShift_res_connecting_surjective N M (b + 1)⟩ c _ (by
        rw [aeval_semi _ _ _ (cohomologyQuotientConnecting_naturality N hφ f (b + 1) c)]
        exact h (b + 1) c (by omega) _)) y
    rw [Finset.prod_range_succ', mul_comm, ← aeval_semi _ _ _ (dimensionShift_connecting_naturality f n), map_mul, Module.End.mul_apply, ← ha,
      ← aeval_semi _ _ _ (inf_nat N hφ (shPair f) n)]
    refine lowStep N M n _ ?_
    rw [aeval_semi _ _ _ (cohomologyQuotientConnecting_naturality N hφ f 0 n)]
    exact h 0 n (by omega) _
theorem aeval_prod_cohomology_eq_zero (P : ℕ → Polynomial T) (n : ℕ) (M : Rep T Γ) (f : EquivariantRepMap φ M M)
    (h : ∀ b ≤ n, ∀ x, Polynomial.aeval ((qPair N hφ f b).coh (n - b)) (P b) x = 0) (x) :
    Polynomial.aeval (f.coh n) (∏ b ∈ Finset.range (n + 1), P b) x = 0 := by
  obtain ⟨a, ha⟩ := aeval_prod_mem_range_inflation N hφ n P M f (fun b c e z => by
    obtain rfl : c = n - (b + 1) := by omega
    exact h (b + 1) (by omega) z) x
  rw [Finset.prod_range_succ', mul_comm, map_mul, Module.End.mul_apply, ← ha, ← aeval_semi _ _ _ (inf_nat N hφ f n)]
  exact (congrArg _ (by simpa using h 0 n.zero_le a)).trans (map_zero _)
end WeightedShifting.AnnihilatingPolynomialProduct
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting.PolynomialActionCohomology
open ArithmeticGroupCohomology.HochschildSerrePairMaps ArithmeticGroupCohomology.HochschildSerreNaturality
variable {T G : Type} [CommRing T] [Group G]
theorem cohAdd {A B : Rep T G} (ψ ψ₁ ψ₂ : EquivariantRepMap (MonoidHom.id G) A B) (e : ∀ v, ψ.l v = ψ₁.l v + ψ₂.l v) (c : ℕ) (x) :
    ψ.coh c x = ψ₁.coh c x + ψ₂.coh c x := by
  have h1 : cochainsMap (MonoidHom.id G) ψ.hom = cochainsMap (MonoidHom.id G) ψ₁.hom + cochainsMap (MonoidHom.id G) ψ₂.hom := by
    ext i y z
    simp
    exact e _
  have h2 := HomologicalComplex.homologyMap_add (cochainsMap (MonoidHom.id G) ψ₁.hom) (cochainsMap (MonoidHom.id G) ψ₂.hom) c
  rw [← h1] at h2
  exact congr($(h2).hom x)
theorem cohSmul {A : Rep T G} (ψ : EquivariantRepMap (MonoidHom.id G) A A) (a : T) (e : ∀ v, ψ.l v = a • v) (c : ℕ) (x) :
    ψ.coh c x = a • x := by
  have h1 : cochainsMap (MonoidHom.id G) ψ.hom = a • 𝟙 _ := by
    ext i y z
    simp
    exact e _
  have h3 : (HomologicalComplex.shortComplexFunctor (ModuleCat T) (ComplexShape.up ℕ) c).map (a • 𝟙 (inhomogeneousCochains A)) =
      a • 𝟙 _ := by
    ext <;> rfl
  have h2 : HomologicalComplex.homologyMap (a • 𝟙 (inhomogeneousCochains A)) c = a • 𝟙 _ := by
    unfold HomologicalComplex.homologyMap
    rw [h3, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
    rfl
  rw [← h1] at h2
  exact congr($(h2).hom x)
def aevalEquivariantEnd {A : Rep T G} (u : EquivariantRepMap (MonoidHom.id G) A A) (p : Polynomial T) : EquivariantRepMap (MonoidHom.id G) A A :=
  ⟨Polynomial.aeval u.l p, fun g x => (aeval_semi (A.ρ g) u.l u.l (fun v => (u.h g v).symm) p x).symm⟩
theorem polyCoh {A : Rep T G} (u : EquivariantRepMap (MonoidHom.id G) A A) (c : ℕ) (p : Polynomial T) (x) :
    Polynomial.aeval (u.coh c) p x = (aevalEquivariantEnd u p).coh c x := by
  induction p using Polynomial.induction_on generalizing x with
  | C a =>
    rw [Polynomial.aeval_C]
    exact (cohSmul _ a (fun v => by simp [aevalEquivariantEnd]) c x).symm
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq]
    exact (cohAdd _ _ _ (fun v => by simp [aevalEquivariantEnd]) c x).symm
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, ih, Polynomial.aeval_X]
    exact coh_comp u (aevalEquivariantEnd u (Polynomial.C a * Polynomial.X ^ n)) (aevalEquivariantEnd u (Polynomial.C a * Polynomial.X ^ n * Polynomial.X))
      (fun _ => rfl) (fun v => by simp only [aevalEquivariantEnd, map_mul, Module.End.mul_apply, Polynomial.aeval_X]) c x
theorem polyZero (g : G →* G) (hg : ∀ x, g x = x) {A : Rep T G} (u : EquivariantRepMap g A A) (p : Polynomial T)
    (hp : ∀ v, Polynomial.aeval u.l p v = 0) (c : ℕ) (x) : Polynomial.aeval (u.coh c) p x = 0 := by
  obtain rfl : g = MonoidHom.id G := MonoidHom.ext hg
  rw [polyCoh]
  exact (cohSmul _ 0 (fun v => by simp [aevalEquivariantEnd, hp]) c x).trans (zero_smul _ _)
end WeightedShifting.PolynomialActionCohomology
end
end
section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.ComposableArrows HomologicalComplex
  HomologicalComplex.HomologySequence
noncomputable section
namespace WeightedShifting
namespace GroupCohomologyFiveLemma
section cx
variable {T : Type} [CommRing T] {S₁ S₂ : ShortComplex (CochainComplex (ModuleCat T) ℕ)} (φ : S₁ ⟶ S₂)
  (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
include hS₁ hS₂

theorem epi_mid (i : ℕ) (h₁ : Epi (homologyMap φ.τ₁ i)) (h₃ : Epi (homologyMap φ.τ₃ i))
    (h₄ : Mono (homologyMap φ.τ₁ (i + 1))) : Epi (homologyMap φ.τ₂ i) := by
  have hr : (ComplexShape.up ℕ).Rel i (i + 1) := rfl
  exact epi_of_epi_of_epi_of_mono'' (k := 0) (by omega) (composableArrows₅_exact hS₁ i (i + 1) hr)
    (composableArrows₅_exact hS₂ i (i + 1) hr) (mapComposableArrows₅ φ hS₁ hS₂ i (i + 1) hr) 0 1 2 3
    rfl rfl rfl rfl h₁ h₃ h₄

theorem mono_succ (i : ℕ) (h₁ : Epi (homologyMap φ.τ₃ i)) (h₂ : Mono (homologyMap φ.τ₁ (i + 1)))
    (h₃ : Mono (homologyMap φ.τ₃ (i + 1))) : Mono (homologyMap φ.τ₂ (i + 1)) := by
  have hr : (ComplexShape.up ℕ).Rel i (i + 1) := rfl
  exact mono_of_epi_of_mono_of_mono'' (k := 2) (by omega) (composableArrows₅_exact hS₁ i (i + 1) hr)
    (composableArrows₅_exact hS₂ i (i + 1) hr) (mapComposableArrows₅ φ hS₁ hS₂ i (i + 1) hr) 2 3 4 5
    rfl rfl rfl rfl h₁ h₂ h₃

theorem mono_zero (h₁ : Mono (homologyMap φ.τ₁ 0)) (h₃ : Mono (homologyMap φ.τ₃ 0)) :
    Mono (homologyMap φ.τ₂ 0) := by
  have hf : Mono (homologyMap S₂.f 0) := by
    have := hS₂.mono_f
    exact mono_homologyMap_of_mono_of_not_rel S₂.f 0 (by intro j hj; simp at hj)
  have e₁ := (hS₁.homology_exact₂ 0).moduleCat_range_eq_ker
  have c₁ : homologyMap S₁.f 0 ≫ homologyMap φ.τ₂ 0 = homologyMap φ.τ₁ 0 ≫ homologyMap S₂.f 0 := by
    simp only [← homologyMap_comp, φ.comm₁₂]
  have c₂ : homologyMap S₁.g 0 ≫ homologyMap φ.τ₃ 0 = homologyMap φ.τ₂ 0 ≫ homologyMap S₂.g 0 := by
    simp only [← homologyMap_comp, φ.comm₂₃]
  rw [ModuleCat.mono_iff_injective] at hf h₁ h₃ ⊢
  refine (injective_iff_map_eq_zero (homologyMap φ.τ₂ 0).hom).2 fun x hx => ?_
  have hg : (homologyMap S₁.g 0).hom x = 0 := by
    apply h₃
    have := congrArg (fun f => f.hom x) c₂
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [this, hx, map_zero, map_zero]
  have hm : x ∈ LinearMap.range (homologyMap S₁.f 0).hom := by
    have : x ∈ LinearMap.ker (homologyMap S₁.g 0).hom := hg
    simpa [e₁] using this
  obtain ⟨y, rfl⟩ := hm
  have hy : (homologyMap φ.τ₁ 0).hom y = 0 := by
    apply hf
    have := congrArg (fun f => f.hom y) c₁
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [← this, hx, map_zero]
  have : y = 0 := h₁ (by rw [hy, map_zero])
  rw [this, map_zero]
end cx

theorem bij_mid {T G : Type} [CommRing T] [Group G] {X Y : ShortComplex (Rep T G)} (hX : X.ShortExact)
    (hY : Y.ShortExact) (F : X ⟶ Y)
    (h₁ : ∀ n, Function.Bijective (groupCohomology.map (MonoidHom.id G) F.τ₁ n).hom)
    (h₃ : ∀ n, Function.Bijective (groupCohomology.map (MonoidHom.id G) F.τ₃ n).hom) (n : ℕ) :
    Function.Bijective (groupCohomology.map (MonoidHom.id G) F.τ₂ n).hom := by
  let φ := (groupCohomology.cochainsFunctor T G).mapShortComplex.map F
  have hS₁ := groupCohomology.map_cochainsFunctor_shortExact hX
  have hS₂ := groupCohomology.map_cochainsFunctor_shortExact hY
  have m₁ : ∀ i, Mono (homologyMap φ.τ₁ i) := fun i => (ModuleCat.mono_iff_injective _).2 (h₁ i).1
  have m₃ : ∀ i, Mono (homologyMap φ.τ₃ i) := fun i => (ModuleCat.mono_iff_injective _).2 (h₃ i).1
  have p₁ : ∀ i, Epi (homologyMap φ.τ₁ i) := fun i => (ModuleCat.epi_iff_surjective _).2 (h₁ i).2
  have p₃ : ∀ i, Epi (homologyMap φ.τ₃ i) := fun i => (ModuleCat.epi_iff_surjective _).2 (h₃ i).2
  have hm : Mono (homologyMap φ.τ₂ n) := by
    cases n with
    | zero => exact mono_zero φ hS₁ hS₂ (m₁ 0) (m₃ 0)
    | succ i => exact mono_succ φ hS₁ hS₂ i (p₃ i) (m₁ _) (m₃ _)
  have he : Epi (homologyMap φ.τ₂ n) := epi_mid φ hS₁ hS₂ n (p₁ n) (p₃ n) (m₁ _)
  exact ⟨(ModuleCat.mono_iff_injective _).1 hm, (ModuleCat.epi_iff_surjective _).1 he⟩
end GroupCohomologyFiveLemma
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace SubrepresentationDescent
variable {S Γ Q N : Type} [CommRing S] [Group Γ] [Group Q] [AddCommGroup N] [Module S N] (ρ : Representation S Γ N)

def restrictToStableSubmodule (P : Submodule S N) (hP : ∀ γ, ∀ v ∈ P, ρ γ v ∈ P) : Representation S Γ P where
  toFun γ := (ρ γ).restrict (hP γ)
  map_one' := LinearMap.ext fun v => Subtype.ext (by simp)
  map_mul' x y := LinearMap.ext fun v => Subtype.ext (by simp)

theorem restrictToStableSubmodule_val (P : Submodule S N) (hP : ∀ γ, ∀ v ∈ P, ρ γ v ∈ P) (γ : Γ) (v : P) :
    ((restrictToStableSubmodule ρ P hP γ v : P) : N) = ρ γ v := rfl

variable (P R : Submodule S N) (hP : ∀ γ, ∀ v ∈ P, ρ γ v ∈ P) (hR : ∀ γ, ∀ v ∈ R, ρ γ v ∈ R)

def subquotientRep : Representation S Γ (R ⧸ P.comap R.subtype) where
  toFun γ := Submodule.mapQ _ _ (restrictToStableSubmodule ρ R hR γ) fun v hv => hP γ _ hv
  map_one' := by
    apply Submodule.linearMap_qext
    ext v
    simp
  map_mul' x y := by
    apply Submodule.linearMap_qext
    ext v
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, map_mul, Module.End.mul_apply]
    rfl

theorem subquotientRep_mk (γ : Γ) (v : R) :
    subquotientRep ρ P R hP hR γ (Submodule.Quotient.mk v) = Submodule.Quotient.mk (restrictToStableSubmodule ρ R hR γ v) := rfl

theorem subquotientRep_eq_one_of_sub_mem (γ : Γ) (h : ∀ v ∈ R, ρ γ v - v ∈ P) : subquotientRep ρ P R hP hR γ = 1 := by
  apply Submodule.linearMap_qext
  ext v
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Module.End.one_apply]
  rw [subquotientRep_mk, Submodule.Quotient.eq]
  exact h v.1 v.2

variable (π : Γ →* Q) (htr : ∀ γ, π γ = 1 → ∀ v ∈ R, ρ γ v - v ∈ P)
include htr

theorem subquotientRep_eq_of_map_eq {γ γ' : Γ} (h : π γ = π γ') : subquotientRep ρ P R hP hR γ = subquotientRep ρ P R hP hR γ' := by
  have e : γ' = γ * (γ⁻¹ * γ') := by group
  have h1 : π (γ⁻¹ * γ') = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
  rw [e, map_mul, subquotientRep_eq_one_of_sub_mem ρ P R hP hR _ (htr _ h1), mul_one]

def descendedSubquotientRep (hπ : Function.Surjective π) : Representation S Q (R ⧸ P.comap R.subtype) where
  toFun m := subquotientRep ρ P R hP hR (Function.surjInv hπ m)
  map_one' := by
    rw [subquotientRep_eq_of_map_eq ρ P R hP hR π htr (γ' := 1) (by rw [Function.surjInv_eq hπ, map_one]), map_one]
  map_mul' x y := by
    rw [← map_mul]
    exact subquotientRep_eq_of_map_eq ρ P R hP hR π htr (by rw [map_mul, Function.surjInv_eq hπ, Function.surjInv_eq hπ, Function.surjInv_eq hπ])

theorem descendedSubquotientRep_map (hπ : Function.Surjective π) (γ : Γ) :
    descendedSubquotientRep ρ P R hP hR π htr hπ (π γ) = subquotientRep ρ P R hP hR γ :=
  subquotientRep_eq_of_map_eq ρ P R hP hR π htr (Function.surjInv_eq hπ _)
end SubrepresentationDescent
end WeightedShifting
end
end
section
open scoped Classical
noncomputable section
namespace WeightedShifting.UnipotentInertiaStatements
def UnipotenceTracePolynomials : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N : ℕ), ∃ Q : ℕ → MvPolynomial ℕ K,
  ∀ A : Matrix (Fin N) (Fin N) K, (IsNilpotent (A - 1) ↔ ∀ i, MvPolynomial.eval (fun j => (A ^ j).trace) (Q i) = 0)
def CharpolyFactorTracePolynomials : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N n : ℕ) (κ : Fin n → K),
  ∃ Q : ℕ → MvPolynomial (ℕ ⊕ Fin (n + 1)) K, ∀ (A : Matrix (Fin N) (Fin N) K) (u : Fin (n + 1) → K), (∀ i, u i ≠ 0) →
    ((∏ i : Fin n, (Polynomial.X - Polynomial.C (κ i * u i.succ / u i.castSucc))) ∣ A.charpoly ↔
      ∀ k, MvPolynomial.eval (Sum.elim (fun j => (A ^ j).trace) u) (Q k) = 0)
end WeightedShifting.UnipotentInertiaStatements
end
end
section
open scoped Classical
open Polynomial
noncomputable section
namespace WeightedShifting.ParameterExtensionRoots

lemma roots_fin (s : Multiset ℂ) : ∃ (k : ℕ) (f : Fin k → ℂ), k = Multiset.card s ∧
    ∏ j, (X - C (f j)) = (s.map fun a => X - C a).prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, Fin.elim0, by simp, by simp⟩
  | cons a t ih =>
    obtain ⟨k, f, hk, hf⟩ := ih
    refine ⟨k + 1, Fin.cons a f, by simp [hk], ?_⟩
    rw [Fin.prod_univ_succ, Multiset.map_cons, Multiset.prod_cons]
    simp only [Fin.cons_zero, Fin.cons_succ, hf]

lemma ext_beta {n m : ℕ} (hm : m = n + n) (c : ℂ) (hc : c ≠ 0) (α : Fin m → ℂ) (hα : ∀ i, α i ≠ 0) (Hp : ℂ[X])
    (hmon : Hp.Monic) (hdeg : Hp.natDegree = m) (h0 : Hp.eval 0 ≠ 0)
    (hd : (∏ i : Fin n, (X - C (c * α (Fin.castLE (by omega) i)))) ∣ Hp) :
    ∃ β : Fin m → ℂ, (∀ i, β i ≠ 0) ∧ Hp = ∏ i, (X - C (c * β i)) ∧ ∀ i : Fin m, (i : ℕ) < n → β i = α i := by
  subst hm
  set P := ∏ i : Fin n, (X - C (c * α (Fin.castLE (by omega) i))) with hP
  obtain ⟨G, hG⟩ := hd
  have hPm : P.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hPd : P.natDegree = n := by
    rw [hP, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C]
    simp
  have hGm : G.Monic := hPm.of_mul_monic_left (hG ▸ hmon)
  have hGd : G.natDegree = n := by
    have := hPm.natDegree_mul hGm
    rw [← hG, hdeg, hPd] at this; omega
  have hspl : G = (G.roots.map fun a => X - C a).prod := (IsAlgClosed.splits G).eq_prod_roots_of_monic hGm
  have hcard : Multiset.card G.roots = n := by
    have := congrArg natDegree hspl
    rw [natDegree_multiset_prod_X_sub_C_eq_card, hGd] at this
    exact this.symm
  obtain ⟨k, ρ, hk, hρ⟩ := roots_fin G.roots
  obtain rfl : k = n := hk.trans hcard
  have hGρ : G = ∏ j, (X - C (ρ j)) := hspl.trans hρ.symm
  have hρ0 : ∀ j, ρ j ≠ 0 := by
    intro j h
    have hdv : (X - C (ρ j)) ∣ Hp := by
      rw [hG, hGρ]
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) P
    obtain ⟨K', hK⟩ := hdv
    apply h0
    rw [hK, eval_mul, eval_sub, eval_X, eval_C, h, sub_zero, zero_mul]
  refine ⟨Fin.append (fun i : Fin k => α (Fin.castAdd k i)) (fun j => ρ j / c), ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hα _
    · rw [Fin.append_right]; exact div_ne_zero (hρ0 j) hc
  · rw [hG, hGρ, Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.append_left]; rfl
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fin.append_right, mul_div_cancel₀ _ hc]
  · intro i hi
    have e : i = Fin.castAdd k ⟨i, hi⟩ := Fin.ext rfl
    rw [e, Fin.append_left]
end WeightedShifting.ParameterExtensionRoots
end
end
section
open scoped Classical
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.InertiaUnipotentCharpoly
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {N : ℕ}

lemma tr_sub_pow (A : Matrix (Fin N) (Fin N) K) (k : ℕ) : ((A - 1) ^ k).trace =
    ∑ j ∈ Finset.range (k + 1), ((-1 : K) ^ (k - j) * (k.choose j : K)) * (A ^ j).trace := by
  have e : A - 1 = A + algebraMap K (Matrix (Fin N) (Fin N) K) (-1) := by
    rw [map_neg, map_one, sub_eq_add_neg]
  rw [e, (Algebra.commute_algebraMap_right (-1 : K) A).add_pow, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_pow, ← map_natCast (algebraMap K (Matrix (Fin N) (Fin N) K)), mul_assoc, ← map_mul,
    ← Algebra.commutes, ← Algebra.smul_def, Matrix.trace_smul, smul_eq_mul]

def lin (k : ℕ) : MvPolynomial ℕ K :=
  ∑ j ∈ Finset.range (k + 1), MvPolynomial.C ((-1 : K) ^ (k - j) * (k.choose j : K)) * MvPolynomial.X j

lemma eval_lin (A : Matrix (Fin N) (Fin N) K) (k : ℕ) :
    MvPolynomial.eval (fun j => (A ^ j).trace) (lin k) = ((A - 1) ^ k).trace := by
  simp [lin, tr_sub_pow]

def qn (K : Type) [Field K] (N i : ℕ) : MvPolynomial ℕ K :=
  if 1 ≤ i ∧ i ≤ N then MvPolynomial.bind₁ lin (UnitarySimilitudeShimura.IdempotentLifting₂.E K i) else 0

lemma eval_trace_pow_eq_charpoly_sub_one_coeff (A : Matrix (Fin N) (Fin N) K) {i : ℕ} (hi : 1 ≤ i ∧ i ≤ N) :
    MvPolynomial.eval (fun j => (A ^ j).trace) (qn K N i) = (-1) ^ i * (A - 1).charpoly.coeff (N - i) := by
  rw [qn, if_pos hi]
  change MvPolynomial.aeval (fun j => (A ^ j).trace) (MvPolynomial.bind₁ lin (UnitarySimilitudeShimura.IdempotentLifting₂.E K i)) = _
  rw [MvPolynomial.aeval_bind₁, UnitarySimilitudeShimura.Cg.charpoly_coeff_eq_eval_trace_pow _ hi.2, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul]
  change MvPolynomial.eval _ _ = _
  congr 2
  funext k
  exact eval_lin A k

lemma nil_iff (M : Matrix (Fin N) (Fin N) K) : IsNilpotent M ↔ M.charpoly = X ^ N := by
  constructor
  · intro h
    have := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
    rw [Fintype.card_fin, sub_eq_zero] at this
    exact this
  · intro h
    refine ⟨N, ?_⟩
    have := Matrix.aeval_self_charpoly M
    rwa [h, map_pow, aeval_X] at this

lemma charpoly_eq_X_pow_iff_coeff (M : Matrix (Fin N) (Fin N) K) : M.charpoly = X ^ N ↔ ∀ i, 1 ≤ i ∧ i ≤ N → M.charpoly.coeff (N - i) = 0 := by
  constructor
  · intro h i hi
    rw [h, coeff_X_pow, if_neg (by omega)]
  · intro h
    ext j
    rw [coeff_X_pow]
    rcases lt_trichotomy j N with hj | rfl | hj
    · rw [if_neg hj.ne, show j = N - (N - j) by omega]
      exact h _ ⟨by omega, by omega⟩
    · have := M.charpoly_monic.leadingCoeff
      rw [Polynomial.leadingCoeff, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
      rw [this, if_pos rfl]
    · rw [if_neg hj.ne', coeff_eq_zero_of_natDegree_lt]
      rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem unipotenceTracePolynomials_holds : WeightedShifting.UnipotentInertiaStatements.UnipotenceTracePolynomials := by
  intro K _ _ _ N
  refine ⟨qn K N, fun A => ?_⟩
  rw [nil_iff, charpoly_eq_X_pow_iff_coeff]
  constructor
  · intro h i
    by_cases hi : 1 ≤ i ∧ i ≤ N
    · rw [eval_trace_pow_eq_charpoly_sub_one_coeff A hi, h i hi, mul_zero]
    · simp [qn, if_neg hi]
  · intro h i hi
    have := h i
    rw [eval_trace_pow_eq_charpoly_sub_one_coeff A hi] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (by norm_num))
end WeightedShifting.InertiaUnipotentCharpoly
end
end
section
open scoped Classical
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.CharpolyDivisibility
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

abbrev TracePowerVariables (n : ℕ) : Type := ℕ ⊕ Fin (n + 1)
def sm (K : Type) [Field K] (n : ℕ) : Submonoid (MvPolynomial (TracePowerVariables n) K) :=
  Submonoid.closure (Set.range fun i : Fin n => (MvPolynomial.X (Sum.inr i.castSucc) : MvPolynomial (TracePowerVariables n) K))
abbrev Lc (K : Type) [Field K] (n : ℕ) : Type := Localization (sm K n)
def hg (K : Type) [Field K] (N n : ℕ) : Polynomial (MvPolynomial (TracePowerVariables n) K) :=
  ∑ i ∈ Finset.range (N + 1), monomial (N - i) (MvPolynomial.C ((-1 : K) ^ i) * MvPolynomial.rename Sum.inl (UnitarySimilitudeShimura.IdempotentLifting₂.E K i))
def pg (K : Type) [Field K] (n : ℕ) (κ : Fin n → K) : Polynomial (Lc K n) :=
  ∏ i : Fin n, (X - C (algebraMap (MvPolynomial (TracePowerVariables n) K) (Lc K n) (MvPolynomial.C (κ i)) * IsLocalization.mk' (Lc K n)
    (MvPolynomial.X (Sum.inr i.succ)) (⟨MvPolynomial.X (Sum.inr i.castSucc), Submonoid.subset_closure ⟨i, rfl⟩⟩ : sm K n)))
def rg (K : Type) [Field K] (N n : ℕ) (κ : Fin n → K) : Polynomial (Lc K n) :=
  (hg K N n).map (algebraMap (MvPolynomial (TracePowerVariables n) K) (Lc K n)) %ₘ pg K n κ

lemma monic_pg (n : ℕ) (κ : Fin n → K) : (pg K n κ).Monic := by
  unfold pg; exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _

lemma charpoly_eq {N n : ℕ} (Mx : Matrix (Fin N) (Fin N) K) (u : Fin (n + 1) → K) :
    Mx.charpoly = (hg K N n).map (MvPolynomial.eval (Sum.elim (fun j => (Mx ^ j).trace) u)) := by
  rw [hg, Polynomial.map_sum]
  simp only [Polynomial.map_monomial, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_rename, Sum.elim_comp_inl]
  conv_lhs => rw [Mx.charpoly.as_sum_range' (N + 1) (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega),
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show N + 1 - 1 - i = N - i by omega, UnitarySimilitudeShimura.Cg.charpoly_coeff_eq_eval_trace_pow Mx hi']

theorem charpolyFactorTracePolynomials_holds : WeightedShifting.UnipotentInertiaStatements.CharpolyFactorTracePolynomials := by
  intro K _ _ _ N n κ
  choose x hx using fun k => IsLocalization.surj (sm K n) ((rg K N n κ).coeff k)
  refine ⟨fun k => (x k).1, fun Mx u hu => ?_⟩
  set y : TracePowerVariables n → K := Sum.elim (fun j => (Mx ^ j).trace) u with hy
  have hU0 : ∀ s ∈ sm K n, IsUnit (MvPolynomial.eval y s) := by
    intro s hs
    rw [sm] at hs
    induction hs using Submonoid.closure_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      simpa [y] using (hu i.castSucc).isUnit
    | one => simp
    | mul z w _ _ h1 h2 => rw [map_mul]; exact h1.mul h2
  have hU : ∀ s : sm K n, IsUnit (MvPolynomial.eval y (s : MvPolynomial (TracePowerVariables n) K)) := fun s => hU0 s.1 s.2
  set L := IsLocalization.lift (S := Lc K n) hU with hL
  have hm : ∀ i : Fin n, L (IsLocalization.mk' (Lc K n) (MvPolynomial.X (Sum.inr i.succ) : MvPolynomial (TracePowerVariables n) K)
      (⟨MvPolynomial.X (Sum.inr i.castSucc), Submonoid.subset_closure ⟨i, rfl⟩⟩ : sm K n)) = u i.succ / u i.castSucc := by
    intro i
    rw [hL, IsLocalization.lift_mk'_spec]
    simp only [y, MvPolynomial.eval_X, Sum.elim_inr]
    rw [mul_div_cancel₀ _ (hu _)]
  have hP : (pg K n κ).map L = ∏ i : Fin n, (X - C (κ i * u i.succ / u i.castSucc)) := by
    rw [pg, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_mul, hL, IsLocalization.lift_eq, ← hL, hm,
      MvPolynomial.eval_C, mul_div_assoc]
  have hH : ((hg K N n).map (algebraMap (MvPolynomial (TracePowerVariables n) K) (Lc K n))).map L = Mx.charpoly := by
    rw [Polynomial.map_map, hL, IsLocalization.lift_comp, charpoly_eq Mx u]
  have key : (rg K N n κ).map L = Mx.charpoly %ₘ ∏ i : Fin n, (X - C (κ i * u i.succ / u i.castSucc)) := by
    rw [rg, map_modByMonic _ (monic_pg n κ), hH, hP]
  rw [← modByMonic_eq_zero_iff_dvd (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _), ← key, Polynomial.ext_iff]
  simp only [coeff_map, coeff_zero]
  refine forall_congr' fun k => ?_
  have e := congrArg L (hx k)
  rw [map_mul, hL, IsLocalization.lift_eq, IsLocalization.lift_eq, ← hL] at e
  rw [← e]
  constructor
  · intro h; rw [h, zero_mul]
  · intro h; exact (mul_eq_zero.1 h).resolve_right (hU _).ne_zero
end WeightedShifting.CharpolyDivisibility
end
end
