import Gln.GaussianModel.QuaternionForms.Length.Matrix.Law.Blocks
import Gln.GaussianModel.QuaternionForms.Length.Matrix.GenericLattices

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix Filter Topology MulOpposite
open Fintype (card)
open scoped ENNReal

open MatrixLaw MeasureTheory

variable {A E E' ι κ μ ι' κ' σ : Type} [Ring A] [VField E] [VField E'] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ'] [Fintype σ]
  {β α : Type*} [MulAction 𝔖 β] {z : β} {a a' : Matrix ι κ E} {b : Matrix κ μ E} {q : Matrix κ ι E} {c e : E} {s s' r r' ε : ℝ} {t : EReal}

theorem poleAt_le_of_rks {d : Matrix ι' κ' E'} (h : ∀ r < s, Mx.rks r d ≤ Mx.rks r a) : Mx.poleAt s d ≤ Mx.poleAt s a :=
  setLIntegral_mono' measurableSet_Iio fun r l => ENNReal.ofReal_le_ofReal (h r l)

theorem poleAt_eq_zero : Mx.poleAt s a = 0 ↔ s ≤ Mx.v a := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  simp [poleAt_tr n, QuaternionForms.poleAt_eq_zero, v_tr]

theorem pole_eq_zero : Mx.pole a = 0 ↔ 0 ≤ Mx.v a := poleAt_eq_zero
@[simp] theorem poleAt_zero : Mx.poleAt s (0 : Matrix ι κ E) = 0 := by simp [Mx.poleAt]
@[simp] theorem poleAt_neg : Mx.poleAt s (-a) = Mx.poleAt s a := by simp [Mx.poleAt]
@[simp] theorem poleAt_copy (g : 𝔖) : Mx.poleAt s (g • a) = Mx.poleAt s a := by simp [Mx.poleAt]
@[simp] theorem poleAt_map (φ : E →ᵥ E') : Mx.poleAt s (a.map φ) = Mx.poleAt s a := by simp [Mx.poleAt]
@[gcongr] theorem poleAt_mono (a : Matrix ι κ E) (l : s ≤ r) : Mx.poleAt s a ≤ Mx.poleAt r a := lintegral_mono_set (Set.Iio_subset_Iio l)

theorem poleAt_le_add (s r : ℝ) (a : Matrix ι κ E) : Mx.poleAt r a ≤ Mx.poleAt s a + .ofReal ((r - s) * Mx.rks r a) := by
  obtain ⟨c, h, -⟩ := exists_like a
  grw [h.poleAt, h.poleAt, h.rks, QuaternionForms.poleAt_le_add s r]; simp [mul_add, mul_left_comm (r - s)]

theorem add_le_poleAt (l : s ≤ r) (a : Matrix ι κ E) : Mx.poleAt s a + .ofReal ((r - s) * Mx.rks s a) ≤ Mx.poleAt r a := by
  obtain ⟨c, h, -⟩ := exists_like a
  grw [h.poleAt, h.poleAt, h.rks, ← QuaternionForms.add_le_poleAt l]; simp [mul_add, mul_left_comm (r - s)]

theorem poleAt_le_of_le_v (h : r ≤ Mx.v a) (s : ℝ) : Mx.poleAt s a ≤ .ofReal ((s - r) * Mx.rks s a) := by
  simpa [poleAt_eq_zero.2 h] using poleAt_le_add r s a

theorem tendsto_poleAt_atBot (h : Mx.pole a ≠ ∞) : Tendsto (Mx.poleAt · a) atBot (𝓝 0) := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  simpa [poleAt_tr n] using ENNReal.Tendsto.const_mul (a := n + 1)
    (QuaternionForms.tendsto_poleAt_atBot (a := tr n a) fun e => h (by simp [poleAt_tr n, ← pole_eq_poleAt, e])) (by simp)

theorem poleAt_add_le (s : ℝ) (a a' : Matrix ι κ E) : Mx.poleAt s (a + a') ≤ Mx.poleAt s a + Mx.poleAt s a' := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  simp only [poleAt_tr n, tr_add]; grw [QuaternionForms.poleAt_add_le, mul_add]

theorem poleAt_sub_le (s : ℝ) (a a' : Matrix ι κ E) : Mx.poleAt s (a - a') ≤ Mx.poleAt s a + Mx.poleAt s a' := by
  simpa [sub_eq_add_neg] using poleAt_add_le s a (-a')

theorem poleAt_sum_le (s : ℝ) (S : Finset α) (f : α → Matrix ι κ E) : Mx.poleAt s (∑ i ∈ S, f i) ≤ ∑ i ∈ S, Mx.poleAt s (f i) :=
  Finset.le_sum_of_subadditive _ poleAt_zero.le (poleAt_add_le s) _ _

theorem poleAt_mul_le (s r : ℝ) (a : Matrix ι κ E) (b : Matrix κ μ E) : Mx.poleAt (s + r) (a * b) ≤ Mx.poleAt s a + Mx.poleAt r b := by
  obtain ⟨n, _, _, _⟩ := exists_fits ι κ μ
  simp only [poleAt_tr n, tr_mul]; grw [QuaternionForms.poleAt_mul_le, mul_add]

theorem pole_mul_le (a : Matrix ι κ E) (b : Matrix κ μ E) : Mx.pole (a * b) ≤ Mx.pole a + Mx.pole b := by simpa using poleAt_mul_le 0 0 a b

theorem poleAt_mul_le_of_left (h : r ≤ Mx.v a) (s : ℝ) (b : Matrix κ μ E) : Mx.poleAt s (a * b) ≤ Mx.poleAt (s - r) b := by
  simpa [poleAt_eq_zero.2 h] using poleAt_mul_le r (s - r) a b

theorem poleAt_mul_le_of_right (h : r ≤ Mx.v b) (s : ℝ) (a : Matrix ι κ E) : Mx.poleAt s (a * b) ≤ Mx.poleAt (s - r) a := by
  simpa [poleAt_eq_zero.2 h] using poleAt_mul_le (s - r) r a b

theorem poleAt_int_mul_le (h : 0 ≤ Mx.v a) (s : ℝ) (b : Matrix κ μ E) : Mx.poleAt s (a * b) ≤ Mx.poleAt s b :=
  poleAt_le_of_rks fun _ _ => rks_int_mul_le h ..

theorem poleAt_mul_int_le (h : 0 ≤ Mx.v b) (s : ℝ) (a : Matrix ι κ E) : Mx.poleAt s (a * b) ≤ Mx.poleAt s a :=
  poleAt_le_of_rks fun _ _ => rks_mul_int_le h ..

@[simp] theorem poleAt_diagonal [DecidableEq ι] (d : ι → E) : Mx.poleAt s (diagonal d) = ∑ i, poleAt s (d i) := by
  simp only [Mx.poleAt, poleAt, rks_diagonal, ENNReal.ofReal_sum_of_nonneg fun _ _ => QuaternionForms.rks_nonneg ..]
  exact lintegral_finsetSum _ (by fun_prop)

@[simp] theorem poleAt_blockDiagonal [DecidableEq μ] (d : μ → Matrix ι κ E) : Mx.poleAt s (blockDiagonal d) = ∑ i, Mx.poleAt s (d i) := by
  simp only [Mx.poleAt, rks_blockDiagonal, ENNReal.ofReal_sum_of_nonneg fun _ _ => rks_nonneg ..]
  exact lintegral_finsetSum _ (by fun_prop)

@[simp] theorem poleAt_fromBlocks (d : Matrix ι' κ' E) : Mx.poleAt s (fromBlocks a 0 0 d) = Mx.poleAt s a + Mx.poleAt s d := by
  simp only [Mx.poleAt, rks_fromBlocks, ENNReal.ofReal_add, rks_nonneg]
  exact lintegral_add_left (by fun_prop) _

theorem poleAt_smul_le (s r : ℝ) (c : E) (a : Matrix ι κ E) : Mx.poleAt (s + r) (c • a) ≤ card ι * poleAt s c + Mx.poleAt r a := by
  classical simpa [smul_eq_diagonal_mul] using poleAt_mul_le s r (diagonal fun _ => c) a

theorem poleAt_pure_smul (h : Within r r c) (s : ℝ) (a : Matrix ι κ E) : Mx.poleAt s (c • a) = Mx.poleAt (s - r) a :=
  le_antisymm (by simpa [QuaternionForms.poleAt_eq_zero.2 h.le] using poleAt_smul_le r (s - r) c a) (by
    simpa [QuaternionForms.poleAt_eq_zero.2 h.inv, smul_smul, Ring.inverse_mul_cancel _ h.unit, neg_add_eq_sub] using poleAt_smul_le (-r) s (Ring.inverse c) (c • a))

theorem poleAt_entry_le (s : ℝ) (a : Matrix ι κ E) (i j) : poleAt s (a i j) ≤ Mx.poleAt s a :=
  lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (rks_entry_le ..)

theorem poleAt_le_sum (s : ℝ) (a : Matrix ι κ E) : Mx.poleAt s a ≤ ∑ i, ∑ j, poleAt s (a i j) := by
  classical
  exact (poleAt_le_of_rks (a := diagonal fun p : ι × κ => a p.1 p.2) fun r _ => by simpa [Fintype.sum_prod_type] using rks_le_sum r a).trans
    (by simp [Fintype.sum_prod_type])

theorem poleAt_ne_top : Mx.poleAt s a ≠ ∞ ↔ ∀ i j, pole (a i j) ≠ ∞ :=
  ⟨fun h i j => QuaternionForms.poleAt_ne_top.1 (ne_top_of_le_ne_top h (poleAt_entry_le ..)), fun h => ne_top_of_le_ne_top
    (ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun j _ => QuaternionForms.poleAt_ne_top.2 (h i j)) (poleAt_le_sum s a)⟩

theorem poleAt_submatrix_le (s : ℝ) (a : Matrix ι κ E) (f : ι' → ι) (g : κ' → κ) : Mx.poleAt s (a.submatrix f g) ≤ Mx.poleAt s a :=
  poleAt_le_of_rks fun _ _ => rks_submatrix_le ..

@[simp] theorem poleAt_submatrix (f : ι' ≃ ι) (g : κ' ≃ κ) : Mx.poleAt s (a.submatrix f g) = Mx.poleAt s a := by simp [Mx.poleAt]

theorem poleAt_fromCols_le (s : ℝ) (a : Matrix ι κ E) (d : Matrix ι μ E) : Mx.poleAt s (fromCols a d) ≤ Mx.poleAt s a + Mx.poleAt s d :=
  poleAt_fromBlocks (a := a) d ▸ poleAt_le_of_rks fun _ _ => by simp [rks_fromCols_le]

theorem poleAt_fromRows_le (s : ℝ) (a : Matrix ι κ E) (d : Matrix μ κ E) : Mx.poleAt s (fromRows a d) ≤ Mx.poleAt s a + Mx.poleAt s d :=
  poleAt_fromBlocks (a := a) d ▸ poleAt_le_of_rks fun _ _ => by simp [rks_fromRows_le]

theorem poleAt_triangular_idem [DecidableEq ι] {p : Matrix ι ι E} {q : Matrix κ κ E} (i : p * p = p) (j : q * q = q) (h : 0 ≤ Mx.v p) (k : 0 ≤ Mx.v q)
    (t : (1 - p) * a * q = 0) (s : ℝ) : Mx.poleAt s (a * q) + Mx.poleAt s ((1 - p) * a) ≤ Mx.poleAt s a := by
  obtain ⟨n, _, -⟩ := exists_fits (ι ⊕ κ) κ κ
  let up (a : Matrix ι κ E) : Matrix (ι ⊕ κ) (ι ⊕ κ) E := fromBlocks 0 a 0 0
  have e a : Mx.poleAt s a = (n + 1) * poleAt s (tr n (up a)) := by
    rw [← poleAt_tr, ← poleAt_submatrix (a := up a) (.refl _) (.sumComm ..)]; simp [up]
  have l : (1 - tr n (fromBlocks p 0 0 q)) * tr n (up a) = tr n (up ((1 - p) * a)) := by
    rw [one_sub_mul, ← tr_mul, sub_eq_iff_eq_add, ← tr_add]; simp [up, fromBlocks_multiply, fromBlocks_add, Matrix.sub_mul]
  have r a : tr n (up a) * tr n (fromBlocks p 0 0 q) = tr n (up (a * q)) := by simp [← tr_mul, up, fromBlocks_multiply]
  grw [e, e, e, ← mul_add, ← l, ← r, QuaternionForms.poleAt_triangular (by simp [← tr_mul, fromBlocks_multiply, i, j])
    (le_v_tr n (le_v_fromBlocks.2 ⟨h, by simp, by simp, k⟩)) (by rw [l, r, t]; simp [up])]

theorem poleAt_triangular (s : ℝ) (a : Matrix ι κ E) (d : Matrix ι' κ' E) (b) : Mx.poleAt s a + Mx.poleAt s d ≤ Mx.poleAt s (fromBlocks a b 0 d) := by
  classical
  have e : (1 : Matrix (ι ⊕ ι') (ι ⊕ ι') E) - fromBlocks 1 0 0 0 = fromBlocks 0 0 0 1 := by simp [sub_eq_iff_eq_add, fromBlocks_add]
  simpa [e, fromBlocks_multiply] using poleAt_triangular_idem (a := fromBlocks a b 0 d) (p := fromBlocks 1 0 0 0) (q := fromBlocks 1 0 0 0)
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]) (le_v_fromBlocks.2 ⟨v_one, by simp⟩) (le_v_fromBlocks.2 ⟨v_one, by simp⟩)
    (by simp [e, fromBlocks_multiply]) s

@[simp] theorem len_neg : Mx.len (-a) = Mx.len a := by simp [Mx.len]
@[simp] theorem len_copy (g : 𝔖) : Mx.len (g • a) = Mx.len a := by simp [Mx.len]
@[simp] theorem len_map (φ : E →ᵥ E') : Mx.len (a.map φ) = Mx.len a := by simp [Mx.len]
@[simp] theorem len_submatrix (f : ι' ≃ ι) (g : κ' ≃ κ) : Mx.len (a.submatrix f g) = Mx.len a := by simp [Mx.len, Fintype.card_congr f]

@[simp] theorem len_diagonal [DecidableEq ι] (d : ι → E) : Mx.len (diagonal d) = ∑ i, len (d i) := by
  simp only [len]
  rw [← lintegral_finsetSum _ (by fun_prop)]
  exact lintegral_congr fun s => by rw [← ENNReal.ofReal_sum_of_nonneg] <;> simp

@[simp] theorem len_fromBlocks (d : Matrix ι' κ' E) : Mx.len (fromBlocks a 0 0 d) = Mx.len a + Mx.len d := by
  simp only [Mx.len]
  rw [← lintegral_add_left (by fun_prop)]
  exact lintegral_congr fun s => by rw [← ENNReal.ofReal_add] <;> simp [add_sub_add_comm]

@[simp] theorem lenTo_neg : Mx.lenTo s (-a) = Mx.lenTo s a := by simp [Mx.lenTo]
@[simp] theorem lenTo_copy (g : 𝔖) : Mx.lenTo s (g • a) = Mx.lenTo s a := by simp [Mx.lenTo]
@[simp] theorem lenTo_map (φ : E →ᵥ E') : Mx.lenTo s (a.map φ) = Mx.lenTo s a := by simp [Mx.lenTo]
@[simp] theorem lenTo_submatrix (f : ι' ≃ ι) (g : κ' ≃ κ) : Mx.lenTo s (a.submatrix f g) = Mx.lenTo s a := by simp [Mx.lenTo, Fintype.card_congr f]

theorem MatrixLaw.integrable {f : ℝ → ℝ} (m : Monotone f) (r : ℝ) : IntegrableOn (r - f ·) (Set.Ioc 0 s) :=
  (intervalIntegrable_const.sub m.intervalIntegrable).1

@[simp] theorem lenTo_diagonal [DecidableEq ι] (d : ι → E) : Mx.lenTo s (diagonal d) = ∑ i, lenTo s (d i) := by
  simp only [lenTo]
  rw [← integral_finsetSum _ fun _ _ => integrable (QuaternionForms.monotone_rks _) _]; simp [Mx.lenTo]

@[simp] theorem lenTo_fromBlocks (d : Matrix ι' κ' E) : Mx.lenTo s (fromBlocks a 0 0 d) = Mx.lenTo s a + Mx.lenTo s d := by
  simp only [Mx.lenTo]
  rw [← integral_add (integrable (monotone_rks _) _) (integrable (monotone_rks _) _)]; simp [add_sub_add_comm]

theorem len_le_of_rks {d : Matrix ι μ E'} (h : ∀ s, 0 < s → Mx.rks s d ≤ Mx.rks s a) : Mx.len a ≤ Mx.len d :=
  setLIntegral_mono' measurableSet_Ioi fun r l => by grw [h r l]

theorem lenTo_le_of_rks {d : Matrix ι μ E'} (h : ∀ r, 0 < r → r < s → Mx.rks r d ≤ Mx.rks r a) : Mx.lenTo s a ≤ Mx.lenTo s d := by
  simp only [Mx.lenTo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_mono_on ((integrable (monotone_rks _) _).mono_set Set.Ioo_subset_Ioc_self)
    ((integrable (monotone_rks _) _).mono_set Set.Ioo_subset_Ioc_self) measurableSet_Ioo fun r l => by grw [h r l.1 l.2]

@[simp] theorem lenTo_nonneg (s : ℝ) (a : Matrix ι κ E) : 0 ≤ Mx.lenTo s a := integral_nonneg fun _ => by simp
theorem lenTo_of_nonpos (p : s ≤ 0) (a : Matrix ι κ E) : Mx.lenTo s a = 0 := by simp [Mx.lenTo, p]

theorem lenTo_le (p : 0 ≤ s) (a : Matrix ι κ E) : Mx.lenTo s a ≤ s * card ι := by
  obtain ⟨c, h, -⟩ := exists_like a
  grw [h.lenTo, QuaternionForms.lenTo_le p, mul_comm]

@[gcongr] theorem lenTo_mono (a : Matrix ι κ E) (l : s ≤ r) : Mx.lenTo s a ≤ Mx.lenTo r a := by
  obtain ⟨c, h, -⟩ := exists_like a
  simp only [h.lenTo]; gcongr

theorem concaveOn_lenTo (a : Matrix ι κ E) : ConcaveOn ℝ (Set.Ici 0) (Mx.lenTo · a) := by
  obtain ⟨c, h, -⟩ := exists_like a
  simp only [h.lenTo]; exact (QuaternionForms.concaveOn_lenTo c).smul (Nat.cast_nonneg _)

theorem lenTo_sub_le (p : 0 ≤ s) (l : s ≤ r) (a : Matrix ι κ E) : Mx.lenTo r a - Mx.lenTo s a ≤ (r - s) * (card ι - Mx.rks s a) := by
  obtain ⟨c, h, -⟩ := exists_like a
  simp only [h.lenTo, h.rks]; linear_combination (card ι : ℝ) * QuaternionForms.lenTo_sub_le p l c

theorem le_lenTo_sub (p : 0 ≤ s) (l : s ≤ r) (a : Matrix ι κ E) : (r - s) * (card ι - Mx.rks r a) ≤ Mx.lenTo r a - Mx.lenTo s a := by
  obtain ⟨c, h, -⟩ := exists_like a
  simp only [h.lenTo, h.rks]; linear_combination (card ι : ℝ) * QuaternionForms.le_lenTo_sub p l c

theorem abs_lenTo_sub_le (p : 0 ≤ s) (a a' : Matrix ι κ E) : |Mx.lenTo s a - Mx.lenTo s a'| ≤ s * Mx.rks s (a - a') := by
  rw [Mx.lenTo, Mx.lenTo, ← integral_sub (integrable (monotone_rks _) _) (integrable (monotone_rks _) _), ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := Mx.rks s (a - a')) (by simp) fun r l => ?_).trans (by simp [p, mul_comm])
  simpa [abs_sub_comm] using (abs_rks_sub_le r a a').trans (rks_mono _ l.2)

theorem lenTo_le_len (s : ℝ) (a : Matrix ι κ E) : .ofReal (Mx.lenTo s a) ≤ Mx.len a := by
  obtain ⟨c, h, -⟩ := exists_like a
  grw [h.lenTo, h.len, ← QuaternionForms.lenTo_le_len s]; simp

theorem tendsto_lenTo (a : Matrix ι κ E) : Tendsto (fun s => ENNReal.ofReal (Mx.lenTo s a)) atTop (𝓝 (Mx.len a)) := by
  obtain ⟨c, h, -⟩ := exists_like a
  simpa [h.lenTo, h.len] using ENNReal.Tendsto.const_mul (a := card ι) (QuaternionForms.tendsto_lenTo c) (by simp)

theorem len_eq_zero_iff : Mx.len a = 0 ↔ Mx.rks 0 a = card ι := by
  obtain ⟨c, h, -⟩ := exists_like a
  by_cases n : card ι = 0 <;> simp [h.len, h.rks, QuaternionForms.len_eq_zero_iff, n]

theorem rk_of_len (h : Mx.len a ≠ ∞) : rk a = card ι := by
  obtain ⟨c, k, -⟩ := exists_like a
  by_cases n : card ι = 0
  · simp [k.rk, n]
  · rw [k.rk, isUnit_iff_rank.1 (isUnit_of_len fun e => h (by simp [k.len, e, n])), mul_one]

theorem poleAt_eq_sub_lenTo (h : 0 ≤ Mx.v a) (s : ℝ) : Mx.poleAt s a = .ofReal (s * card ι - Mx.lenTo s a) := by
  obtain ⟨c, k, e⟩ := exists_like a
  simp [k.poleAt, k.lenTo, QuaternionForms.poleAt_eq_sub_lenTo (e ▸ h), mul_comm s, ← mul_sub]

theorem poleAt_add_lenTo (p : 0 ≤ s) (a : Matrix ι κ E) : Mx.poleAt s a + .ofReal (Mx.lenTo s a) = Mx.pole a + .ofReal (s * card ι) := by
  obtain ⟨c, k, -⟩ := exists_like a
  simp [k.poleAt, k.lenTo, mul_comm s, ← mul_add, QuaternionForms.poleAt_add_lenTo p, pole_eq_poleAt]

end QuaternionForms.Mx
