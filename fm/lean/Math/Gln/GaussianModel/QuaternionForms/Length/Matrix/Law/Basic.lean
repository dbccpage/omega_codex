import Gln.GaussianModel.QuaternionForms.Length.Matrix.Defs
import Gln.GaussianModel.QuaternionForms.Length.Theorems
import Gln.GaussianModel.QuaternionForms.ValuedField.Main

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix Filter Topology MulOpposite
open Fintype (card)
open scoped ENNReal

variable {A E E' ι κ μ ι' κ' σ : Type} [Ring A] [VField E] [VField E'] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ'] [Fintype σ]
  {β α : Type*} [MulAction 𝔖 β] {z : β} {a a' : Matrix ι κ E} {b : Matrix κ μ E} {q : Matrix κ ι E} {c e : E} {s s' r r' ε : ℝ} {t : EReal}

section
variable {ι κ μ ι' κ' : Type} {a a' : Matrix ι κ E} {b : Matrix κ μ E}

theorem v_le (a : Matrix ι κ E) (i j) : Mx.v a ≤ v (a i j) := le_v.1 le_rfl i j

theorem lt_v [Finite ι] [Finite κ] : s < Mx.v a ↔ ∀ i j, s < v (a i j) := by
  refine ⟨fun h i j => h.trans_le (v_le ..), fun h => ?_⟩
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  simpa [Mx.v, ← Finset.inf_univ_eq_iInf, Finset.lt_inf_iff (EReal.coe_lt_top s)] using h

@[simp] theorem v_zero : Mx.v (0 : Matrix ι κ E) = ⊤ := by simp [Mx.v]
theorem le_v_diagonal [DecidableEq ι] {d : ι → E} : t ≤ Mx.v (diagonal d) ↔ ∀ i, t ≤ v (d i) :=
  le_v.trans ⟨fun h i => by simpa using h i i, fun h i j => by by_cases i = j <;> simp [*]⟩
theorem v_one [DecidableEq ι] : 0 ≤ Mx.v (1 : Matrix ι ι E) := le_v_diagonal.2 (by simp)
@[simp] theorem v_neg : Mx.v (-a) = Mx.v a := by simp [Mx.v]
@[simp] theorem v_copy (g : 𝔖) : Mx.v (g • a) = Mx.v a := by simp [Mx.v]
@[simp] theorem v_map (φ : E →ᵥ E') : Mx.v (a.map φ) = Mx.v a := by simp [Mx.v]
theorem le_v_add (h : t ≤ Mx.v a) (k : t ≤ Mx.v a') : t ≤ Mx.v (a + a') := le_v.2 fun i j => QuaternionForms.le_v_add (le_v.1 h i j) (le_v.1 k i j)
theorem le_v_sub (h : t ≤ Mx.v a) (k : t ≤ Mx.v a') : t ≤ Mx.v (a - a') := le_v.2 fun i j => QuaternionForms.le_v_sub (le_v.1 h i j) (le_v.1 k i j)
theorem le_v_smul (h : s ≤ v c) (k : r ≤ Mx.v a) : (s + r : ℝ) ≤ Mx.v (c • a) := le_v.2 fun i j => le_v_mul h (le_v.1 k i j)
theorem v_add_v_le [Fintype κ] (a : Matrix ι κ E) (b : Matrix κ μ E) : Mx.v a + Mx.v b ≤ Mx.v (a * b) :=
  le_v.2 fun _ _ => le_v_sum fun _ _ => (add_le_add (v_le ..) (v_le ..)).trans (QuaternionForms.v_add_v_le ..)
theorem le_v_mul [Fintype κ] (h : s ≤ Mx.v a) (k : r ≤ Mx.v b) : (s + r : ℝ) ≤ Mx.v (a * b) := (add_le_add h k).trans (v_add_v_le ..)
theorem v_le_mul_left [Fintype κ] (h : 0 ≤ Mx.v a) (b : Matrix κ μ E) : Mx.v b ≤ Mx.v (a * b) := (le_add_of_nonneg_left h).trans (v_add_v_le ..)
theorem v_le_mul_right [Fintype κ] (h : 0 ≤ Mx.v b) (a : Matrix ι κ E) : Mx.v a ≤ Mx.v (a * b) := (le_add_of_nonneg_right h).trans (v_add_v_le ..)
theorem v_mul_nonneg [Fintype κ] (h : 0 ≤ Mx.v a) (k : 0 ≤ Mx.v b) : 0 ≤ Mx.v (a * b) := k.trans (v_le_mul_left h _)

theorem MatrixLaw.v_submatrix (h : t ≤ Mx.v a) (f : ι' → ι) (g : κ' → κ) : t ≤ Mx.v (a.submatrix f g) := le_v.2 fun _ _ => le_v.1 h _ _

end

@[simp] theorem rks_nonneg (s : ℝ) (a : Matrix ι κ E) : 0 ≤ Mx.rks s a := Real.iInf_nonneg fun _ => rk_nonneg _
theorem rks_le (h : s < Mx.v a') (a : Matrix ι κ E) : Mx.rks s a ≤ rk (a - a') :=
  ciInf_le (f := fun b : {b : Matrix ι κ E // s < Mx.v b} => rk (a - b.1)) ⟨0, by simp [lowerBounds]⟩ ⟨a', h⟩

theorem MatrixLaw.le_rks (h : ∀ a', s < Mx.v a' → ε ≤ rk (a - a')) : ε ≤ Mx.rks s a :=
  have : Nonempty {b : Matrix ι κ E // s < Mx.v b} := ⟨0, by simp⟩
  le_ciInf fun b => h b b.2

open MatrixLaw

theorem MatrixLaw.le_rks_add {d : Matrix ι' κ' E} (h : ∀ a' d', s < Mx.v a' → r < Mx.v d' → ε ≤ rk (a - a') + rk (d - d')) : ε ≤ Mx.rks s a + Mx.rks r d :=
  sub_le_iff_le_add.1 <| le_rks fun a' p => sub_le_comm.1 <| le_rks fun d' q => sub_le_iff_le_add'.2 (h a' d' p q)

theorem exists_of_rks_lt (h : Mx.rks s a < ε) : ∃ a', s < Mx.v a' ∧ rk (a - a') < ε := by contrapose! h; exact le_rks h
theorem rks_le_rk (s : ℝ) (a : Matrix ι κ E) : Mx.rks s a ≤ rk a := by simpa using rks_le (s := s) (a' := 0) (by simp) a
@[simp] theorem rks_le_rows (s : ℝ) (a : Matrix ι κ E) : Mx.rks s a ≤ card ι := (rks_le_rk ..).trans (rk_le_rows _)
@[simp] theorem rks_le_cols (s : ℝ) (a : Matrix ι κ E) : Mx.rks s a ≤ card κ := (rks_le_rk ..).trans (rk_le_cols _)
@[gcongr] theorem rks_mono (a : Matrix ι κ E) (l : s ≤ r) : Mx.rks s a ≤ Mx.rks r a := le_rks fun _ h => rks_le (lt_of_le_of_lt (mod_cast l) h) _
theorem monotone_rks (a : Matrix ι κ E) : Monotone (Mx.rks · a) := fun _ _ => rks_mono a
@[fun_prop] theorem measurable_rks (a : Matrix ι κ E) : Measurable (Mx.rks · a) := (monotone_rks a).measurable
theorem rks_eq_zero (h : s < Mx.v a) : Mx.rks s a = 0 := le_antisymm (by simpa using rks_le h a) (rks_nonneg ..)
@[simp] theorem rks_zero : Mx.rks s (0 : Matrix ι κ E) = 0 := rks_eq_zero (by simp)

@[simp] theorem rks_neg : Mx.rks s (-a) = Mx.rks s a := by
  have h (a : Matrix ι κ E) : Mx.rks s (-a) ≤ Mx.rks s a := le_rks fun d h => (rks_le (a' := -d) (by simpa) _).trans (by rw [← neg_sub', rk_neg])
  exact (h a).antisymm (by simpa using h (-a))

@[simp] theorem rks_copy (g : 𝔖) : Mx.rks s (g • a) = Mx.rks s a := by
  have h (g : 𝔖) (a : Matrix ι κ E) : Mx.rks s (g • a) ≤ Mx.rks s a :=
    le_rks fun d h => (rks_le (a' := g • d) (by simpa) _).trans (by rw [← smul_sub, rk_copy])
  exact (h g a).antisymm (by simpa using h g⁻¹ (g • a))

theorem rks_add_le (s : ℝ) (a a' : Matrix ι κ E) : Mx.rks s (a + a') ≤ Mx.rks s a + Mx.rks s a' := le_rks_add fun d d' p q =>
  (rks_le (a' := d + d') (lt_v.2 fun i j => lt_v_add (lt_v.1 p i j) (lt_v.1 q i j)) _).trans (by rw [add_sub_add_comm]; exact rk_add_le ..)

theorem rks_sub_le (s : ℝ) (a a' : Matrix ι κ E) : Mx.rks s (a - a') ≤ Mx.rks s a + Mx.rks s a' := by simpa [sub_eq_add_neg] using rks_add_le s a (-a')
theorem rks_sum_le (s : ℝ) (S : Finset α) (f : α → Matrix ι κ E) : Mx.rks s (∑ i ∈ S, f i) ≤ ∑ i ∈ S, Mx.rks s (f i) :=
  Finset.le_sum_of_subadditive _ rks_zero.le (rks_add_le s) _ _

theorem abs_rks_sub_le (s : ℝ) (a a' : Matrix ι κ E) : |Mx.rks s a - Mx.rks s a'| ≤ Mx.rks s (a - a') :=
  abs_sub_le_iff.2 ⟨by simpa using rks_add_le s (a - a') a', by simpa [add_comm] using rks_sub_le s a (a - a')⟩

theorem rks_add_of_rks_eq_zero (h : Mx.rks s a' = 0) (a : Matrix ι κ E) : Mx.rks s (a + a') = Mx.rks s a := by
  simpa [h, sub_eq_zero] using abs_rks_sub_le s (a + a') a

theorem rks_mul_le (s r : ℝ) (a : Matrix ι κ E) (b : Matrix κ μ E) : Mx.rks (s + r) (a * b) ≤ Mx.rks s a + Mx.rks r b := le_rks_add fun d d' p q => by
  refine (rks_le (a' := d * d') ((EReal.add_lt_add p q).trans_le (v_add_v_le ..)) _).trans ?_
  rw [show a * b - d * d' = (a - d) * b + d * (b - d') by simp [Matrix.sub_mul, Matrix.mul_sub]]
  exact (rk_add_le ..).trans (add_le_add (rk_mul_le_left ..) (rk_mul_le_right ..))

theorem MatrixLaw.lt_add {t' : EReal} (p : (s - r : ℝ) < t) (h : r ≤ t') : s < t + t' := by
  have := (EReal.add_lt_add_right_coe p r).trans_le (add_le_add le_rfl h)
  rwa [← EReal.coe_add, sub_add_cancel] at this

theorem rks_mul_le_of_left (h : r ≤ Mx.v a) (s : ℝ) (b : Matrix κ μ E) : Mx.rks s (a * b) ≤ Mx.rks (s - r) b := le_rks fun d p =>
  (rks_le (a' := a * d) ((lt_add p h).trans_le (by rw [add_comm]; exact v_add_v_le ..)) _).trans (by rw [← Matrix.mul_sub]; exact rk_mul_le_right ..)

theorem rks_mul_le_of_right (h : r ≤ Mx.v b) (s : ℝ) (a : Matrix ι κ E) : Mx.rks s (a * b) ≤ Mx.rks (s - r) a := le_rks fun d p =>
  (rks_le (a' := d * b) ((lt_add p h).trans_le (v_add_v_le ..)) _).trans (by rw [← Matrix.sub_mul]; exact rk_mul_le_left ..)

theorem rks_int_mul_le (h : 0 ≤ Mx.v a) (s : ℝ) (b : Matrix κ μ E) : Mx.rks s (a * b) ≤ Mx.rks s b := by simpa using rks_mul_le_of_left (r := 0) h s b
theorem rks_mul_int_le (h : 0 ≤ Mx.v b) (s : ℝ) (a : Matrix ι κ E) : Mx.rks s (a * b) ≤ Mx.rks s a := by simpa using rks_mul_le_of_right (r := 0) h s a

theorem MatrixLaw.rks_mid {x : Matrix ι' ι E} (h : 0 ≤ Mx.v x) (k : 0 ≤ Mx.v b) (s : ℝ) (a : Matrix ι κ E) : Mx.rks s (x * a * b) ≤ Mx.rks s a :=
  (rks_mul_int_le k ..).trans (rks_int_mul_le h ..)

omit [Fintype ι'] [Fintype μ] in
theorem MatrixLaw.v_mid {x : Matrix ι' ι E} (h : 0 ≤ Mx.v x) (k : 0 ≤ Mx.v b) (l : t ≤ Mx.v a) : t ≤ Mx.v (x * a * b) :=
  l.trans ((v_le_mul_left h _).trans (v_le_mul_right k _))

theorem rks_entry_le (s : ℝ) (a : Matrix ι κ E) (i j) : rks s (a i j) ≤ Mx.rks s a :=
  le_rks fun d h => (QuaternionForms.rks_le (lt_v.1 h i j) _).trans (rkOf_le_rk (a - d) i j)

theorem rks_le_sum (s : ℝ) (a : Matrix ι κ E) : Mx.rks s a ≤ ∑ i, ∑ j, rks s (a i j) := by
  have l : Tendsto (fun ε => ∑ i, ∑ j, (rks s (a i j) + ε)) (𝓝[>] 0) (𝓝 (∑ i, ∑ j, rks s (a i j))) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto l (eventually_nhdsWithin_of_forall fun ε p => ?_)
  choose d h k using fun i j => QuaternionForms.exists_of_rks_lt (lt_add_of_pos_right (rks s (a i j)) p)
  exact (rks_le (a' := .of d) (lt_v.2 h) _).trans ((rk_le_sum _).trans (by gcongr with i _ j; exact (k i j).le))

theorem rks_eq_zero_iff : Mx.rks s a = 0 ↔ ∀ i j, rks s (a i j) = 0 :=
  ⟨fun h i j => le_antisymm (h ▸ rks_entry_le s a i j) (by simp), fun h => le_antisymm (by simpa [h] using rks_le_sum s a) (by simp)⟩

theorem le_v_of_rks (h : Mx.rks s a = 0) : s ≤ Mx.v a := le_v.2 fun i j => QuaternionForms.le_v_of_rks (rks_eq_zero_iff.1 h i j)
theorem le_v_iff_rks : s ≤ Mx.v a ↔ ∀ r < s, Mx.rks r a = 0 := by simp only [le_v, QuaternionForms.le_v_iff_rks, rks_eq_zero_iff]; tauto

theorem rks_submatrix_le (s : ℝ) (a : Matrix ι κ E) (f : ι' → ι) (g : κ' → κ) : Mx.rks s (a.submatrix f g) ≤ Mx.rks s a :=
  le_rks fun d h => (rks_le (h.trans_le (v_submatrix le_rfl f g)) _).trans (rk_submatrix_le (a - d) f g)

@[simp] theorem rks_submatrix (f : ι' ≃ ι) (g : κ' ≃ κ) : Mx.rks s (a.submatrix f g) = Mx.rks s a :=
  (rks_submatrix_le ..).antisymm (by simpa using rks_submatrix_le s (a.submatrix f g) f.symm g.symm)

theorem rks_fromCols_le (s : ℝ) (a : Matrix ι κ E) (d : Matrix ι μ E) : Mx.rks s (fromCols a d) ≤ Mx.rks s a + Mx.rks s d := le_rks_add fun x y p q => by
  classical
  refine (rks_le (a' := fromCols x y) (by simp [lt_v, lt_v.1 p, lt_v.1 q]) _).trans ?_
  rw [show fromCols a d - fromCols x y = (a - x) * fromCols (1 : Matrix κ κ E) (0 : Matrix κ μ E) + (d - y) * fromCols (0 : Matrix μ κ E) (1 : Matrix μ μ E) by
    ext i (j | j) <;> simp]
  exact (rk_add_le ..).trans (add_le_add (rk_mul_le_left ..) (rk_mul_le_left ..))

theorem rks_fromRows_le (s : ℝ) (a : Matrix ι κ E) (d : Matrix μ κ E) : Mx.rks s (fromRows a d) ≤ Mx.rks s a + Mx.rks s d := le_rks_add fun x y p q => by
  classical
  refine (rks_le (a' := fromRows x y) (by simp [lt_v, lt_v.1 p, lt_v.1 q]) _).trans ?_
  rw [show fromRows a d - fromRows x y = fromRows (1 : Matrix ι ι E) (0 : Matrix μ ι E) * (a - x) + fromRows (0 : Matrix ι μ E) (1 : Matrix μ μ E) * (d - y) by
    ext (i | i) j <;> simp]
  exact (rk_add_le ..).trans (add_le_add (rk_mul_le_right ..) (rk_mul_le_right ..))

theorem rks_smul_le (h : r ≤ v c) (s : ℝ) (a : Matrix ι κ E) : Mx.rks s (c • a) ≤ Mx.rks (s - r) a := by
  classical rw [smul_eq_diagonal_mul]; exact rks_mul_le_of_left (le_v_diagonal.2 fun _ => h) ..

theorem rks_pure_smul (h : Within r r c) (s : ℝ) (a : Matrix ι κ E) : Mx.rks s (c • a) = Mx.rks (s - r) a :=
  (rks_smul_le h.le ..).antisymm (by simpa [smul_smul, Ring.inverse_mul_cancel _ h.unit] using rks_smul_le h.inv (s - r) (c • a))

theorem rks_op_pure_smul (h : Within r r c) (s : ℝ) (a : Matrix ι κ E) : Mx.rks s (op c • a) = Mx.rks (s - r) a := by
  have l {c : E} {r : ℝ} (h : r ≤ v c) (s) (a : Matrix ι κ E) : Mx.rks s (op c • a) ≤ Mx.rks (s - r) a := by
    classical rw [op_smul_eq_mul_diagonal]; exact rks_mul_le_of_right (le_v_diagonal.2 fun _ => h) ..
  exact (l h.le ..).antisymm (by simpa [smul_smul, ← op_mul, Ring.mul_inverse_cancel _ h.unit] using l h.inv (s - r) (op c • a))

variable (ι κ μ) in
theorem exists_fits : ∃ n, Fits (Fin (n + 1)) ι ∧ Fits (Fin (n + 1)) κ ∧ Fits (Fin (n + 1)) μ :=
  ⟨card ι + card κ + card μ, ⟨by simp; omega⟩, ⟨by simp; omega⟩, ⟨by simp; omega⟩⟩

@[simp] theorem MatrixLaw.slot_slot [DecidableEq ι] [h : Fits σ ι] : (slot A ι σ)ᵀ * slot A ι σ = 1 := by
  ext i j
  rw [mul_apply, ← (Fintype.equivFin σ).symm.sum_comp, Finset.sum_eq_single (Fin.castLE h.le (Fintype.equivFin ι i))]
  · simp [slot, one_apply, Fin.val_inj]
  · simp +contextual [slot, Fin.ext_iff]
  · simp

omit [Fintype κ] in
@[simp] theorem MatrixLaw.slot_slot_mul [Fits σ ι] (a : Matrix ι κ A) : (slot A ι σ)ᵀ * (slot A ι σ * a) = a := by classical simp [← Matrix.mul_assoc]

theorem MatrixLaw.v_slot : 0 ≤ Mx.v (slot E ι σ) := le_v.2 fun _ _ => by simp only [slot, of_apply]; split_ifs <;> simp
theorem MatrixLaw.v_slot' : 0 ≤ Mx.v (slot E ι σ)ᵀ := le_v.2 fun _ _ => le_v.1 v_slot _ _

variable (σ) in
theorem MatrixLaw.unpad [Fits σ ι] [Fits σ κ] (a : Matrix ι κ A) : (slot A ι σ)ᵀ * pad σ a * slot A κ σ = a := by classical simp [pad, Matrix.mul_assoc]

theorem MatrixLaw.map_pad {B F : Type} [Ring B] [FunLike F A B] [RingHomClass F A B] (φ : F) (a : Matrix ι κ A) : (pad σ a).map φ = pad σ (a.map φ) := by
  ext; simp only [pad, map_apply, mul_apply, map_sum, _root_.map_mul, slot, transpose_apply, of_apply, apply_ite φ, _root_.map_one, _root_.map_zero]

@[simp] theorem pad_zero : pad σ (0 : Matrix ι κ A) = 0 := by simp [pad]
theorem pad_add (a a' : Matrix ι κ A) : pad σ (a + a') = pad σ a + pad σ a' := by simp [pad, Matrix.mul_add, Matrix.add_mul]
theorem pad_sub (a a' : Matrix ι κ A) : pad σ (a - a') = pad σ a - pad σ a' := by simp [pad, Matrix.mul_sub, Matrix.sub_mul]
theorem pad_mul [Fits σ κ] (a : Matrix ι κ A) (b : Matrix κ μ A) : pad σ (a * b) = pad σ a * pad σ b := by simp [pad, Matrix.mul_assoc]
theorem pad_injective [Fits σ ι] [Fits σ κ] : Injective (pad σ : Matrix ι κ A → _) := fun a b h => by rw [← unpad σ a, h, unpad]

@[simp] theorem v_pad [Fits σ ι] [Fits σ κ] : Mx.v (pad σ a) = Mx.v a :=
  le_antisymm ((v_mid v_slot' v_slot le_rfl).trans_eq (congrArg _ (unpad σ a))) (v_mid v_slot v_slot' le_rfl)

@[simp] theorem rk_pad [Fits σ ι] [Fits σ κ] : rk (pad σ a) = rk a :=
  le_antisymm ((rk_mul_le_left ..).trans (rk_mul_le_right ..)) ((congrArg rk (unpad σ a)).ge.trans ((rk_mul_le_left ..).trans (rk_mul_le_right ..)))

@[simp] theorem rks_pad [Fits σ ι] [Fits σ κ] : Mx.rks s (pad σ a) = Mx.rks s a :=
  le_antisymm (rks_mid v_slot v_slot' ..) ((congrArg (Mx.rks s) (unpad σ a)).ge.trans (rks_mid v_slot' v_slot ..))

@[simp] theorem poleAt_pad [Fits σ ι] [Fits σ κ] : Mx.poleAt s (pad σ a) = Mx.poleAt s a := by simp [Mx.poleAt]

end QuaternionForms.Mx
