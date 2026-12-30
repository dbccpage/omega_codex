import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CanonicalWeight
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SteinbergFormLemmas

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups Pointwise
open Function Set Filter Hs

variable [Datum]

theorem spread_congr_left {x y : Hs} (h : spread x y = 1) (z) : spread x z = spread y z :=
  le_antisymm (by simpa [h] using spread_triangle x y z) (by simpa [spread_comm y x, h] using spread_triangle y x z)

theorem spread_congr_right {x y : Hs} (h : spread x y = 1) (z) : spread z x = spread z y := by
  rw [spread_comm, spread_congr_left h, spread_comm]

theorem rotationAt_eq_rot : rotationAt ℓ = rot := rfl

def Vertex : Type := GL (Fin 3) ℚ_[ℓ] ⧸ MulAction.stabilizer (GL (Fin 3) ℚ_[ℓ]) (region Hs 0)

namespace Vertex

instance : MulAction (GL (Fin 3) ℚ_[ℓ]) Vertex := inferInstanceAs (MulAction _ (_ ⧸ _))
instance instDecidableEq : DecidableEq Vertex := Classical.decEq _

def origin : Vertex := QuotientGroup.mk 1

def corner (s : GL (Fin 3) ℚ_[ℓ]) (k : Fin 3) : Vertex := (s * rotationAt ℓ ^ k.1) • origin

@[irreducible] def pt (v : Vertex) : Hs := (Quotient.out v : GL (Fin 3) ℚ_[ℓ]) • exists_vertex.some

@[irreducible] def type (v : Vertex) : ZMod 3 := (Quotient.out v : GL (Fin 3) ℚ_[ℓ]).1.det.valuation

variable {u v w : Vertex} {y z : Hs} {s t : GL (Fin 3) ℚ_[ℓ]} (γ : GL (Fin 3) ℚ_[ℓ])

theorem out_smul_origin (v : Vertex) : (Quotient.out v : GL (Fin 3) ℚ_[ℓ]) • origin = v :=
  (congrArg QuotientGroup.mk (mul_one _)).trans (Quotient.out_eq v)

theorem exists_smul_origin (v) : ∃ γ : GL (Fin 3) ℚ_[ℓ], γ • origin = v := ⟨_, out_smul_origin v⟩

theorem smul_origin_iff_mem (h : z ∈ region Hs 0) : s • origin = origin ↔ s • z ∈ region Hs 0 := by
  refine (SetLike.ext_iff.1 (MulAction.stabilizer_quotient (MulAction.stabilizer (GL (Fin 3) ℚ_[ℓ]) (region Hs 0))) s).trans
    ⟨fun e : _ = _ => e ▸ smul_mem_smul_set h, fun m => Set.ext fun y => ?_⟩
  rw [mem_smul_set_iff_inv_smul_mem, ← spread_eq_one_of_mem h, ← spread_eq_one_of_mem m, ← spread_smul s, smul_inv_smul]

theorem spread_pt_origin (h : y ∈ region Hs 0) : spread (pt (γ • origin)) (γ • y) = 1 := by
  rw [← spread_smul γ⁻¹, inv_smul_smul, spread_eq_one_of_mem h, pt, ← mul_smul, ← smul_origin_iff_mem exists_vertex.some_mem,
    mul_smul, out_smul_origin, inv_smul_smul]

theorem pt_origin_mem : pt origin ∈ region Hs 0 :=
  (spread_eq_one_of_mem exists_vertex.some_mem).1 (by simpa using spread_pt_origin 1 exists_vertex.some_mem)

theorem isVertex_pt (v) : (pt v).IsVertex := by rw [pt]; exact (isVertex_of_mem exists_vertex.some_mem).smul _

theorem spread_pt_smul (v) : spread (pt (γ • v)) (γ • pt v) = 1 := by
  obtain ⟨s, rfl⟩ := exists_smul_origin v
  rw [← mul_smul, spread_congr_left (spread_pt_origin _ pt_origin_mem), mul_smul, spread_smul, spread_comm, spread_pt_origin _ pt_origin_mem]

theorem spread_pt_eq_one : spread (pt u) (pt v) = 1 ↔ u = v := by
  obtain ⟨s, rfl⟩ := exists_smul_origin u
  obtain ⟨t, rfl⟩ := exists_smul_origin v
  rw [spread_congr_left (spread_pt_smul ..), spread_congr_right (spread_pt_smul ..), ← spread_smul t⁻¹, inv_smul_smul,
    spread_eq_one_of_mem pt_origin_mem, ← mul_smul, ← smul_origin_iff_mem pt_origin_mem, mul_smul, inv_smul_eq_iff]

theorem pt_mem_region_zero : pt v ∈ region Hs 0 ↔ v = origin := by rw [← spread_pt_eq_one, spread_eq_one_of_mem pt_origin_mem]

theorem finite_pt_mem (R) : {v | pt v ∈ region Hs R}.Finite := by
  obtain ⟨F, h⟩ := exists_finset_vertices R
  refine (F.finite_toSet.image (·⁻¹ • origin)).subset fun v m => ?_
  obtain ⟨γ, f, k⟩ := h _ m (isVertex_pt v)
  exact ⟨γ, f, inv_smul_eq_iff.2 (pt_mem_region_zero.1 ((mem_region_congr (spread_pt_smul ..)).2 k)).symm⟩

instance : Countable Vertex := countable_univ_iff.1 <|
  (countable_iUnion fun R => (finite_pt_mem R).countable).mono fun v _ => mem_iUnion.2 (exists_region (pt v))

theorem smul_origin_iff : s • origin = origin ↔ ∃ c, ‖s.1.det‖₊ = c ^ 3 ∧ ∀ i j, ‖s i j‖₊ ≤ c := by
  rw [smul_origin_iff_mem pt_origin_mem, smul_mem_region_zero pt_origin_mem]

theorem mem_maximalAt_iff_origin : s ∈ maximalAt ℓ ↔ s • origin = origin ∧ ‖s.1.det‖ = 1 := by
  rw [mem_maximalAt, smul_origin_iff]
  refine and_congr_left fun d => ?_
  rw [show ‖s.1.det‖₊ = 1 from NNReal.eq d]
  refine ⟨fun h => ⟨1, by simp, h⟩, fun ⟨c, e, h⟩ => ?_⟩
  obtain rfl : c = 1 := (pow_eq_one_iff_of_nonneg (by simp) three_ne_zero).1 e.symm
  exact h

@[simp] theorem scalar_smul (c : ℚ_[ℓ]ˣ) (v : Vertex) : Matrix.GeneralLinearGroup.scalar (Fin 3) c • v = v := by
  obtain ⟨s, rfl⟩ := exists_smul_origin v
  rw [← mul_smul, Matrix.GeneralLinearGroup.scalar_commute, mul_smul, smul_left_cancel_iff, smul_origin_iff]
  exact ⟨‖c.1‖₊, by simp, fun i j => by by_cases h : i = j <;> simp [h]⟩

theorem exists_maximalAt (h : s • origin = origin) : ∃ k ∈ maximalAt ℓ, ∃ c, s = k * .scalar _ c := by
  obtain ⟨r, d, l⟩ := smul_origin_iff.1 h
  obtain ⟨⟨i, j⟩, m⟩ := Finite.exists_max fun p : Fin 3 × Fin 3 => ‖s p.1 p.2‖₊
  have e : ‖s.1.det‖₊ = ‖s i j‖₊ ^ 3 := le_antisymm
    (by simpa using det_mul_le (m := s.1) (w := 1) (r := fun _ => ‖s i j‖₊) fun a b => by simpa using m (a, b)) (by grw [d, l])
  have n : s i j ≠ 0 := fun n => (det_pos s).ne' (by simp [e, n])
  refine ⟨s * .scalar _ (Units.mk0 _ n)⁻¹, mem_maximalAt_iff_origin.2 ⟨by rw [mul_smul, scalar_smul, h], ?_⟩, .mk0 _ n, by simp⟩
  have e : ‖s.1.det‖ = ‖s i j‖ ^ 3 := congrArg NNReal.toReal e
  rw [Units.val_mul, Matrix.det_mul, norm_mul, e]
  simp [-map_inv, n]

theorem isOpen_stabilizer (v : Vertex) : IsOpen {γ : GL (Fin 3) ℚ_[ℓ] | γ • v = v} := by
  obtain ⟨s, rfl⟩ := exists_smul_origin v
  have := Subgroup.isOpen_mono (H₂ := MulAction.stabilizer _ origin) (fun k m => (mem_maximalAt_iff_origin.1 m).1) (isOpen_maximalAt (p := ℓ))
  convert this.preimage (f := (s⁻¹ * · * s)) (by fun_prop)
  ext; simp [mul_smul, inv_smul_eq_iff]

theorem valuation_det_mul (s t : GL (Fin 3) ℚ_[ℓ]) : (s * t).1.det.valuation = s.1.det.valuation + t.1.det.valuation := by
  rw [Units.val_mul, Matrix.det_mul, Padic.valuation_mul s.det_ne_zero t.det_ne_zero]

theorem type_smul_origin : type (γ • origin) = γ.1.det.valuation := by
  obtain ⟨k, m, c, e⟩ := exists_maximalAt (s := γ⁻¹ * Quotient.out (γ • origin)) (by rw [mul_smul, out_smul_origin, inv_smul_smul])
  have d := (mem_maximalAt.1 m).2
  rw [Padic.norm_eq_zpow_neg_valuation k.det_ne_zero, zpow_eq_one_iff_right₀ (by simp) (mod_cast (Fact.out : ℓ.Prime).ne_one), neg_eq_zero] at d
  rw [type, inv_mul_eq_iff_eq_mul.1 e, valuation_det_mul, valuation_det_mul, d]
  simp [show (3 : ZMod 3) = 0 from rfl]

@[simp] theorem type_origin : type origin = 0 := by simpa using type_smul_origin 1

theorem type_smul (v) : type (γ • v) = γ.1.det.valuation + type v := by
  obtain ⟨s, rfl⟩ := exists_smul_origin v
  rw [← mul_smul, type_smul_origin, type_smul_origin, valuation_det_mul, Int.cast_add]

theorem type_corner (s k) : type (corner s k) = s.1.det.valuation + k.1 := by
  rw [corner, type_smul_origin, valuation_det_mul]; simp [det_rotationAt]

theorem smul_corner (s k) : γ • corner s k = corner (γ * s) k := by simp [corner, mul_smul]

theorem corner_eq_smul (s k) : corner s k = s • corner 1 k := by rw [smul_corner, mul_one]

theorem corner_zero (s) : corner s 0 = s • origin := by simp [corner]

theorem corner_rotation (s k) : corner (s * rotationAt ℓ) k = corner s (k + 1) := by
  rw [corner, mul_assoc, ← pow_succ']
  fin_cases k <;> simp [corner, rotationAt_pow_three, mul_smul]

theorem corner_rotation_pow (s) (j k : Fin 3) : corner (s * rotationAt ℓ ^ j.1) k = corner s (k + j) := by
  fin_cases j <;> simp [pow_two, ← mul_assoc, corner_rotation, add_assoc]

theorem type_corner_injective (s) : Injective (type ∘ corner s) := fun j k h => by
  simp only [comp, type_corner, add_right_inj] at h
  revert j k; decide

theorem corner_injective (s) : Injective (corner s) := (type_corner_injective s).of_comp

theorem conj_mem_maximalAt (h : s ∈ maximalAt ℓ) : γ⁻¹ * s * γ ∈ maximalAt ℓ ↔ s • γ • origin = γ • origin := by
  rw [mem_maximalAt_iff_origin, mul_smul, mul_smul, inv_smul_eq_iff, Units.val_mul, Units.val_mul, Matrix.det_units_conj',
    and_iff_left (mem_maximalAt.1 h).2]

theorem corner_one_iff (h : s ∈ maximalAt ℓ) : corner s 1 = corner 1 1 ↔ ‖s.1 0 1‖ < 1 ∧ ‖s.1 0 2‖ < 1 := by
  rw [← conj_rotationAt_mem_maximalAt h, conj_mem_maximalAt _ h]; simp [corner, mul_smul]

theorem corner_two_iff (h : s ∈ maximalAt ℓ) : corner s 2 = corner 1 2 ↔ ‖s.1 0 2‖ < 1 ∧ ‖s.1 1 2‖ < 1 := by
  have e := conj_mem_maximalAt (rotationAt ℓ ^ 2) h
  obtain ⟨l, d⟩ := mem_maximalAt.1 h
  rw [mem_maximalAt, and_iff_left (by rwa [Units.val_mul, Units.val_mul, Matrix.det_units_conj']),
    show (rotationAt ℓ ^ 2)⁻¹ * s * rotationAt ℓ ^ 2 = (rotationAt ℓ)⁻¹ * ((rotationAt ℓ)⁻¹ * s * rotationAt ℓ) * rotationAt ℓ by
      simp only [pow_two, mul_inv_rev, mul_assoc], val_conj_rotationAt, val_conj_rotationAt] at e
  simpa [corner, mul_smul, Fin.forall_fin_succ, l, NeZero.ne ℓ, -norm_div, -norm_mul, norm_div_prime_le, mul_div_cancel₀,
    (norm_prime_mul_lt.2 (l _ _)).le] using e.symm

theorem corner_eq_one_iff (h : s ∈ maximalAt ℓ) : corner s = corner 1 ↔ s ∈ iwahoriAt ℓ := by
  have : corner s 0 = corner 1 0 := by simp [corner_zero, (mem_maximalAt_iff_origin.1 h).1]
  simp [mem_iwahoriAt, h, funext_iff, Fin.forall_fin_succ, this, corner_one_iff h, corner_two_iff h]
  tauto

theorem corner_mul_scalar (s c) : corner (s * .scalar _ c) = corner s := by ext; simp [corner, mul_smul]

theorem corner_eq_iff : corner s = corner t ↔ ∃ k ∈ iwahoriAt ℓ, ∃ c, t = s * k * .scalar _ c := by
  refine ⟨fun h => ?_, ?_⟩
  · have e : corner (s⁻¹ * t) = corner 1 := by ext; rw [← smul_corner, ← h, smul_corner, inv_mul_cancel]
    obtain ⟨k, m, c, q⟩ := exists_maximalAt (s := s⁻¹ * t) (by simpa [corner_zero] using congrFun e 0)
    rw [q, corner_mul_scalar, corner_eq_one_iff m] at e
    exact ⟨k, e, c, by rw [mul_assoc, ← q, mul_inv_cancel_left]⟩
  · rintro ⟨k, m, c, rfl⟩
    ext; rw [corner_mul_scalar, ← smul_corner, (corner_eq_one_iff (iwahoriAt_le m)).2 m, ← corner_eq_smul]

end Vertex
end SteinbergRankThree.Half
