import Gln.GaussianModel.RankTwo.Statement
import Gln.GaussianModel.Foundations.Ideles.Adeles

noncomputable section
namespace Automorphic.Example
open NumberField Matrix.GeneralLinearGroup RankTwoForms.Statement
open GaussianFoundations.Ideles hiding real level
open scoped AdeleRing MatrixGroups

def real : 𝔸[ℚ] →+* ℝ := (Pi.evalRingHom (fun _ => ℝ) ⟨Rat.infinitePlace, IsTotallyReal.isReal _⟩).comp ((RingHom.fst _ _).comp arch)

def rat : ℚ →+* 𝔸[ℚ] := algebraMap ℚ _

@[simp] theorem real_rat (a : ℚ) : real (rat a) = a := eq_ratCast (real.comp rat) a

@[fun_prop] theorem continuous_real : Continuous real := by
  rw [real, RingHom.coe_comp, RingHom.coe_comp]; exact .comp (_root_.continuous_apply _) (.comp continuous_fst continuous_arch)

theorem real_congr {x y : 𝔸[ℚ]} (h : x.1 = y.1) : real x = real y := by
  have : arch x = arch y := congrArg (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).toRingHom h
  simp only [real, RingHom.comp_apply, this]

theorem exists_int {a : ℚ} (h : rat a ∈ integral ℚ) : ∃ n : ℤ, n = a :=
  IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_iff.2 fun v => ev_algebraMap v a ▸ h v)

def whole : Subring (Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) := (integral ℚ).matrix

variable {A : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]} {g u : GL (Fin 2) 𝔸[ℚ]}

theorem mem_whole : A ∈ whole ↔ ∀ i j, A i j ∈ integral ℚ := .rfl

theorem det_mem (h : A ∈ whole) : A.det ∈ integral ℚ := by
  rw [Matrix.det_fin_two]; exact sub_mem (mul_mem (h 0 0) (h 1 1)) (mul_mem (h 0 1) (h 1 0))

def reduced : Subgroup (GL (Fin 2) 𝔸[ℚ]) := whole.toSubmonoid.units ⊓ (Matrix.GLPos (Fin 2) ℝ).comap (map real)

theorem det_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : GL (Fin 2) R) : (map f g).1.det = f g.1.det := (f.map_det _).symm

theorem mem_reduced : u ∈ reduced ↔ u.1 ∈ whole ∧ u⁻¹.1 ∈ whole ∧ 0 < real u.1.det := by rw [← det_map, ← and_assoc]; rfl

theorem reduced_of_det (h : u.1 ∈ whole) (d : ∀ v, ‖ev v u.1.det‖ = 1) (p : 0 < real u.1.det) : u ∈ reduced := by
  refine mem_reduced.2 ⟨h, fun i j => ?_, p⟩
  rw [coe_inv, Matrix.inv_def, ← val_det_apply, Ring.inverse_unit, Matrix.adjugate_fin_two]
  refine (integral ℚ).mul_mem (fun v => by rw [ev_inv, norm_inv, val_det_apply, d, inv_one]) ?_
  fin_cases i <;> fin_cases j <;> simp [mem_whole.1 h]

theorem norm_det (h : u ∈ reduced) (v) : ‖ev v u.1.det‖ = 1 := by
  obtain ⟨a, b, -⟩ := mem_reduced.1 h
  have := det_mem b v
  rw [← val_det_apply, map_inv, ev_inv, norm_inv, inv_le_one₀ (norm_ev_pos ..)] at this
  exact (det_mem a v).antisymm this

theorem isOpen_reduced : IsOpen (reduced : Set (GL (Fin 2) 𝔸[ℚ])) := by
  have : IsOpen (whole : Set (Matrix (Fin 2) (Fin 2) 𝔸[ℚ])) := isOpen_integral.matrix
  rw [show (reduced : Set (GL (Fin 2) 𝔸[ℚ])) = {u | _} from Set.ext fun _ => mem_reduced]
  exact (this.preimage Units.continuous_val).and ((this.preimage Units.continuous_coe_inv).and
    (isOpen_lt continuous_const (continuous_real.comp Units.continuous_val.matrix_det)))

theorem modular_reduced (s : SL(2, ℤ)) : map rat (s.mapGL ℚ) ∈ reduced := by
  have : (map rat (s.mapGL ℚ)).1.det = 1 := by rw [det_map, ← val_det_apply, s.det_mapGL]; exact map_one rat
  apply reduced_of_det (mem_whole.2 (by simp)) <;> rw [this] <;> simp

theorem exists_modular {γ : GL (Fin 2) ℚ} (h : map rat γ ∈ reduced) : ∃ s : SL(2, ℤ), s.mapGL ℚ = γ := by
  obtain ⟨a, b, p⟩ := mem_reduced.1 h
  choose s e using fun i j => exists_int (a := γ i j) (a i j)
  obtain ⟨n, k⟩ := exists_int (det_map rat γ⁻¹ ▸ det_mem b)
  have d : γ.1.det = (Matrix.of s).det := by simp [Matrix.det_fin_two, e]
  refine ⟨⟨.of s, Int.eq_one_of_mul_eq_one_right (b := n) ?_ (Int.cast_injective (α := ℚ) ?_)⟩, ext e⟩
  · rw [det_map, real_rat, d] at p; exact_mod_cast p.le
  · rw [Int.cast_mul, ← d, k, ← Matrix.det_mul, γ.mul_inv, Matrix.det_one, Int.cast_one]

theorem exists_smaller (h : g.1 ∈ whole) (n : g⁻¹.1 ∉ whole) : ∃ γ : GL (Fin 2) ℚ, (map rat γ * g).1 ∈ whole ∧ γ.1.det ∈ Set.Ioo 0 1 := by
  choose X m using fun i j => exists_add_integral (g⁻¹.1 i j)
  let Y : Matrix (Fin 2) (Fin 2) ℚ := .of fun i j => Int.fract (X i j)
  have m : g⁻¹.1 + Y.map rat ∈ whole := mem_whole.2 fun i j => by
    change g⁻¹.1 i j + rat (X i j - ⌊X i j⌋) ∈ _
    rw [map_sub, map_intCast, ← add_sub_assoc]; exact sub_mem (m i j) (intCast_mem ..)
  have w := mul_mem m h
  rw [add_mul, g.inv_mul, add_mem_cancel_left (one_mem _)] at w
  obtain ⟨i, j, z⟩ : ∃ i j, Y i j ≠ 0 := by
    contrapose! n; simpa only [show Y = 0 from Matrix.ext n, Matrix.map_zero _ (map_zero rat), add_zero] using m
  have d : (Matrix.updateRow 1 j (Y i)).det = Y i j := by fin_cases j <;> simp [Matrix.det_fin_two]
  refine ⟨mkOfDetNeZero _ (d ▸ z), mem_whole.2 fun k l => ?_, Set.mem_of_eq_of_mem d ⟨(Int.fract_nonneg _).lt_of_ne' z, Int.fract_lt_one _⟩⟩
  change ∑ x, rat (Matrix.updateRow 1 j (Y i) k x) * g.1 x l ∈ _
  obtain rfl | e := eq_or_ne k j
  · rw [Matrix.updateRow_self]; exact w i l
  · simpa [e, Matrix.one_apply] using mem_whole.1 h k l

theorem exists_reduced_of_whole {N : ℕ} (z : N ≠ 0) (b : N * g⁻¹.1.det ∈ integral ℚ) (γ : GL (Fin 2) ℚ)
    (h : (map rat γ * g).1 ∈ whole) (p : 0 < real (map rat γ * g).1.det) : ∃ γ, map rat γ * g ∈ reduced := by
  have k {γ : GL (Fin 2) ℚ} (h : (map rat γ * g).1 ∈ whole) : ∃ n : ℕ, n = |γ.1.det| * N := by
    have := mul_mem (det_mem h) b
    rw [mul_left_comm, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel_right, det_map, ← map_natCast rat, ← map_mul] at this
    obtain ⟨n, e⟩ := exists_int this
    exact ⟨n.natAbs, by simp [Nat.cast_natAbs, e, abs_mul, mul_comm]⟩
  obtain ⟨n, e⟩ := k h
  induction n using Nat.strong_induction_on generalizing γ with | _ n ih
  by_cases i : (map rat γ * g)⁻¹.1 ∈ whole
  · exact ⟨γ, mem_reduced.2 ⟨h, i, p⟩⟩
  obtain ⟨δ, w, q, l⟩ := exists_smaller h i
  rw [← mul_assoc, ← map_mul] at w
  obtain ⟨m, o⟩ := k w
  refine ih m (Nat.cast_lt (α := ℚ) |>.1 ?_) _ w ?_ o
  · have := γ.det_ne_zero
    rw [o, e, Units.val_mul, Matrix.det_mul, abs_mul, abs_of_pos q, mul_assoc]; exact mul_lt_of_lt_one_left (by positivity) l
  · rw [map_mul, mul_assoc, Units.val_mul, Matrix.det_mul, map_mul, det_map, real_rat]; positivity

theorem exists_reduced (g : GL (Fin 2) 𝔸[ℚ]) : ∃ γ, ∃ u ∈ reduced, g = map rat γ * u := by
  obtain ⟨N, z, b⟩ := exists_nat_mul_integral g⁻¹.1.det
  choose M n m using fun i : Fin 2 × Fin 2 => exists_nat_mul_integral (g.1 i.1 i.2)
  obtain ⟨K, o, w⟩ : ∃ K : ℕ, K ≠ 0 ∧ ∀ i j, K * g.1 i j ∈ integral ℚ := ⟨∏ i, M i, Finset.prod_ne_zero_iff.2 fun i _ => n i, fun i j => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (i, j)), Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem ..) (m (i, j))⟩
  obtain ⟨ε, p⟩ : ∃ ε : ℤ, 0 < ε * real g.1.det := (det_map real g ▸ det_ne_zero _ : real g.1.det ≠ 0).lt_or_gt.elim
    (fun h => ⟨-1, by simpa⟩) fun h => ⟨1, by simpa⟩
  have e : ε ≠ 0 := by rintro rfl; simp at p
  obtain ⟨γ, c⟩ : ∃ γ : GL (Fin 2) ℚ, γ.1 = !![(K : ℚ), 0; 0, ε * K] := ⟨mkOfDetNeZero _ (by simp [o, e]), rfl⟩
  obtain ⟨γ, h⟩ := exists_reduced_of_whole z b γ
    (by simp [mem_whole, Matrix.mul_apply, c, w, mul_assoc, (integral ℚ).mul_mem (intCast_mem _ ε)]) (by
    rw [Units.val_mul, Matrix.det_mul, map_mul, det_map, real_rat, c]
    refine (mul_pos (by positivity : (0 : ℝ) < K ^ 2) p).trans_eq ?_
    simp; ring)
  exact ⟨γ⁻¹, _, h, by simp⟩

theorem exists_upper (g : GL (Fin 2) 𝔸[ℚ]) : ∃ γ : GL (Fin 2) ℚ, γ 1 0 = 0 ∧ ∃ u ∈ reduced, g = map rat γ * u := by
  obtain ⟨γ, u, h, rfl⟩ := exists_reduced g
  by_cases z : γ 1 0 = 0
  · exact ⟨γ, z, u, h, rfl⟩
  obtain ⟨q, e⟩ : ∃ q : ℚ, γ 1 0 * q = -γ 1 1 := ⟨_, mul_div_cancel₀ _ z⟩
  obtain ⟨s, a, b⟩ := q.isCoprime_num_den.exists_SL2_col 0
  refine ⟨γ * s.mapGL ℚ, ?_, _, mul_mem (inv_mem (modular_reduced s)) h, by rw [map_mul, mul_assoc, mul_inv_cancel_left]⟩
  simp [Matrix.mul_apply, a, b]
  linear_combination q.den * e - γ 1 0 * q.mul_den_eq_num

end Automorphic.Example
