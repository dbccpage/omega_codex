import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LatticeLevels
import Gln.GaussianModel.Ramanujan.Automorphic.HeckeLatticeSums
import Gln.GaussianModel.Ramanujan.Primitive.LatticeCount
import Gln.GaussianModel.SteinbergForms.Statement.Forms

noncomputable section
namespace SteinbergForms.Crossing
open NumberField GaussianFoundations.Ideles Matrix Finset
open RamanujanBound.Statement (maximalCompact heckeMatrix)
open SteinbergRankThree.Statement (hecke)
open scoped MatrixGroups

variable [Base]

theorem exists_cosets {v : Place F} {ϖ : (v.adicCompletion F)ˣ} (h : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → maximalCompact n v), Fintype.card ι = ∑ i ∈ range n, pnorm v ^ i ∧ ∀ φ : _ → ℂ,
      (∀ x, ∀ k ∈ maximalCompact n v, φ (x * k) = φ x) → hecke (maximalCompact n v) (heckeMatrix ϖ 1) φ = ∑ i, φ ((k i).1 * heckeMatrix ϖ 1) := by
  have c := RamanujanBound.Cusp.finsum_eq_heckeOp (n := n) (j := 1) (v := v) (φ := fun _ => 1) (fun _ _ _ => rfl) h (Nat.le_add_left ..) 1
  rw [RamanujanBound.Cusp.heckeOp, sum_const, RamanujanBound.Lat.card_down_eq_qBinom, RamanujanBound.qBinom_one, RamanujanBound.Cusp.residues_eq, nsmul_one] at c
  set O := MulAction.orbit (maximalCompact n v) (QuotientGroup.mk (heckeMatrix ϖ 1) : _ ⧸ maximalCompact n v)
  have fin : O.Finite := by_contra fun i => by
    rw [finsum_mem_eq_zero_of_infinite (by rwa [Function.support_const one_ne_zero, Set.inter_univ]), eq_comm, Nat.cast_eq_zero, sum_range_succ'] at c; simp at c
  have := fin.fintype
  choose k e using fun x : O => x.2
  refine ⟨O, this, k, ?_, fun φ i => ?_⟩
  · rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, sum_const, nsmul_one] at c; exact Nat.cast_injective c
  · rw [hecke, ← finsum_set_coe_eq_finsum_mem O, finsum_eq_sum_of_fintype]
    refine sum_congr rfl fun x _ => ?_
    obtain ⟨u, o⟩ := QuotientGroup.mk_out_eq_mul (maximalCompact n v) ((k x).1 * heckeMatrix ϖ 1)
    rw [← i (_ * _) _ u.2, ← o]; exact congr(φ $(e x).out).symm

variable (K : Type) [NormedField K] [IsUltrametricDist K]

def integralMat : Submonoid (Mat K) where
  carrier := {a | ∀ i j, ‖a i j‖ ≤ 1}
  one_mem' i j := by rw [one_apply]; split <;> simp
  mul_mem' a b i j := by
    rw [Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => (norm_mul_le_of_le (a i k) (b k j)).trans (one_mul 1).le

def integralGL : Subgroup (GL (Fin n) K) := (integralMat K).units

variable {K}

theorem norm_det_integral {k} (h : k ∈ integralGL K) : ‖k.1.det‖ = 1 := by
  refine (Split.det_le h.1).antisymm ?_
  have e : ‖k.1.det‖ * ‖k⁻¹.1.det‖ = 1 := by rw [← norm_mul, ← det_mul, k.mul_inv]; simp
  exact e ▸ mul_le_of_le_one_right (norm_nonneg _) (Split.det_le h.2)

omit [IsUltrametricDist K] in
theorem val_heckeMatrix (u : Kˣ) (j) : (heckeMatrix (n := n) u j).1 = diagonal fun i : Fin n => if i < j then u.1 else 1 :=
  congrArg diagonal (funext fun _ => apply_ite Units.val ..)

theorem exists_special {k} (h : k ∈ integralGL K) (ϖ : Kˣ) : ∃ (a : SL(n, K)) (b : _), a.toGL ∈ integralGL K ∧ b ∈ integralGL K ∧
    k * heckeMatrix ϖ 1 = a.toGL * heckeMatrix ϖ 1 * b := by
  let b := heckeMatrix (n := n) k.det 1
  have i (u : Kˣ) (e : ‖u.1‖ = 1) : (heckeMatrix (n := n) u 1).1 ∈ integralMat K := fun i j => by
    rw [val_heckeMatrix, diagonal_apply]; split_ifs <;> simp [e]
  have inv : b⁻¹ = heckeMatrix k⁻¹.det 1 := inv_eq_of_mul_eq_one_right <| Units.ext <| by
    rw [Units.val_mul, val_heckeMatrix, val_heckeMatrix, diagonal_mul_diagonal, Units.val_one, ← diagonal_one, map_inv]
    congr 1; ext; split <;> simp only [Units.mul_inv, mul_one]
  have mem : b ∈ integralGL K := ⟨i _ (norm_det_integral h), show b⁻¹.1 ∈ integralMat K from inv ▸ i _ (norm_det_integral (inv_mem h))⟩
  have d : b.det = k.det := Units.ext (by simp [b, val_heckeMatrix])
  have c : heckeMatrix ϖ 1 * b = b * heckeMatrix ϖ 1 := Units.ext (by simp only [b, Units.val_mul, val_heckeMatrix, diagonal_mul_diagonal, mul_comm])
  obtain ⟨a, e⟩ : ∃ a : SL(n, K), a.toGL = k * b⁻¹ := ⟨⟨(k * b⁻¹).1, congrArg Units.val (show (k * b⁻¹).det = 1 by simp [d])⟩, Units.ext rfl⟩
  exact ⟨a, b, e ▸ mul_mem h (inv_mem mem), mem, by rw [e, mul_assoc, c]; group⟩

omit [IsUltrametricDist K] in
theorem exists_conj (σ : Mat K →ₙ+* Mat K) (h : ∀ x, σ (scalar _ x) = scalar _ x) : ∃ c : GL (Fin n) K, ∀ m, σ m = c.1 * m * c⁻¹.1 := by
  let a : Mat K →ₐ[K] Mat K := { σ with map_one' := by simpa using h 1, commutes' := h }
  have i := a.toRingHom.injective
  let b := AlgEquiv.ofBijective a ⟨i, LinearMap.surjective_of_injective (f := a.toLinearMap) i⟩
  obtain ⟨T, e⟩ := ((toLinAlgEquiv'.symm.trans b).trans toLinAlgEquiv').eq_linearEquivConjAlgEquiv
  refine ⟨Units.map (toLinAlgEquiv' (R := K) (n := Fin n)).symm.toMonoidHom (LinearMap.GeneralLinearGroup.ofLinearEquiv T), fun m => toLinAlgEquiv'.injective ?_⟩
  have e := congr($e (toLinAlgEquiv' m))
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at e
  rw [map_mul, map_mul]
  erw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  exact e

theorem exists_scalar_mul_mem {c : GL (Fin n) K} (h : ∀ i j k l, ‖c⁻¹.1 i j‖ * ‖c.1 k l‖ ≤ 1) : ∃ d ∈ integralGL K, ∀ m, c.1 * m * c⁻¹.1 = d.1 * m * d⁻¹.1 := by
  obtain ⟨⟨k, l⟩, m⟩ := Finite.exists_max fun x : _ × _ => ‖c.1 x.1 x.2‖
  have z : c.1 k l ≠ 0 := fun z => c.ne_zero (Matrix.ext fun i j => by simpa [z] using m (i, j))
  refine ⟨⟨(c.1 k l)⁻¹ • c.1, c.1 k l • c⁻¹.1, by simp [z, -coe_units_inv], by simp [z, -coe_units_inv]⟩, ⟨fun i j => ?_, fun i j => ?_⟩, by simp [z, -coe_units_inv]⟩
  · simpa [inv_mul_le_one₀ (norm_pos_iff.2 z)] using m (i, j)
  · simpa [mul_comm, -coe_units_inv] using h i j k l

theorem exists_conj_integral {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {e : Split B FullAdeleRing K} {v} (a : e.IsAt v) (b : e.Integral) (σ : Mat K →ₙ+* Mat K)
    (h : ∀ x, σ (scalar _ x) = scalar _ x) (int : ∀ d, ∃ m ∈ integralMat K, σ m = e.mat (Alg.of _ (basisD B d))) : ∃ c ∈ integralGL K, ∀ m, σ m = c.1 * m * c⁻¹.1 := by
  obtain ⟨c, h⟩ := exists_conj σ h
  choose m int o using int
  simp only [h] at o ⊢
  refine exists_scalar_mul_mem fun i j k l => ?_
  have x := ((b 1 (.single j k 1)).2 fun _ _ => by rw [single_apply]; split <;> simp).2
  have := congrArg (fun x => c⁻¹.1 * e.mat x * c.1) (Alg.sum_coord (e.single (.single j k 1)))
  simp only [map_sum, e.mat_smul, ← o, e.mat_single, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.inv_mul,
    mul_one, Units.inv_mul_cancel_left] at this
  rw [← norm_mul, show c⁻¹.1 i j * c.1 k l = (c⁻¹.1 * (Matrix.single j k 1 * c.1) : Mat K) i l by simp [Matrix.mul_apply, single_apply, ite_and],
    ← this, Matrix.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
  rw [Matrix.smul_apply, norm_smul, a]
  exact (mul_le_of_le_one_right (norm_nonneg _) (int ..)).trans (by simpa using x d v)

end SteinbergForms.Crossing
