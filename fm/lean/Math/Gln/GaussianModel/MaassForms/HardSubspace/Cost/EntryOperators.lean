import Gln.GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.GatesAndShifts
import Gln.GaussianModel.Foundations.Cube.Volumes.Basic
import Gln.GaussianModel.MaassForms.HardSubspace.Cost.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.WordCount

noncomputable section
namespace Maass.HardSubspace₂.MatrixWeightRulesCost
open GaussianFoundations.Cost GaussianFoundations.Cube.CubeVolumes Filter
open Fintype (card)
open AddMonoidAlgebra (single)
variable {K A ι α β γ : Type} [Field K] [Ring A] [Fintype ι] [DecidableEq ι] (Φ : Coeffs K A) {v : AbsoluteValue K ℝ} {ε b e q : ℝ} {T : Letters ι}

theorem val_zero : ∀ᶠ n in Φ.U, Φ.val 0 n = 0 := by simpa using Φ.val_add 0 0

theorem val_sum (s : Finset α) (f : α → A) : ∀ᶠ n in Φ.U, Φ.val (∑ i ∈ s, f i) n = ∑ i ∈ s, Φ.val (f i) n := by
  induction s using Finset.cons_induction with
  | empty => exact val_zero Φ
  | cons i s _ h => filter_upwards [h, Φ.val_add (f i) (∑ i ∈ s, f i)] with n a b; rw [Finset.sum_cons, Finset.sum_cons, b, a]

theorem val_int (z : ℤ) : ∀ᶠ n in Φ.U, Φ.val z n = z := by
  induction z with
  | zero => simpa using val_zero Φ
  | succ z h => filter_upwards [h, Φ.val_one, Φ.val_add (z : ℤ) 1] with n a b c; simp only [Int.cast_add, Int.cast_one, a, b, c]
  | pred z h =>
    filter_upwards [h, Φ.val_one, Φ.val_add ((-z : ℤ) - 1) 1] with n a b c
    rw [sub_add_cancel, a, b] at c; simpa [eq_sub_iff_add_eq] using c.symm

theorem small_int (z : ℤ) : Φ.Small v z 0 := fun b h => by
  filter_upwards [val_int Φ z, (Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.comp Φ.tendsto).const_mul_atTop h)).eventually_ge_atTop (v z)] with n e l i j
  rw [e, Matrix.intCast_apply]; split_ifs; exacts [l, by simp [Real.exp_nonneg]]

variable (A) in
def ofInt : Matrix ι ι ℤ →+* Entry A ι := MonoidAlgebra.singleOneRingHom.comp (Int.castRingHom A).mapMatrix

theorem ofInt_apply (g : Matrix ι ι ℤ) : ofInt A g = term (g.map Int.cast) 1 0 := rfl

variable (ι v b) in
def sizeLe : AddSubgroup (Entry A ι) := .closure {x | ∃ a e, (∀ r s, Φ.Small v (a r s) b) ∧ x = term a 1 e}

theorem ofInt_sizeLe (g : Matrix ι ι ℤ) : ofInt A g ∈ sizeLe ι Φ v 0 := AddSubgroup.subset_closure ⟨_, _, fun _ _ => small_int Φ _, ofInt_apply g⟩

theorem ofInt_left (g : Matrix ι ι ℤ) : ofInt A g ∈ leftOrder ι Φ v ε :=
  Subring.subset_closure ⟨_, _, fun _ _ => by rw [zero_div]; exact small_int Φ _, ofInt_apply g⟩

variable [Nonempty ι]

variable (ι) in
abbrev matrices : Coeffs K (Matrix ι ι A) where
  U := Φ.U
  N := Φ.N
  tendsto := Φ.tendsto
  I n := Φ.I n × ι
  card := by
    obtain ⟨L, h⟩ := Φ.card
    refine ⟨L + 1, ?_⟩
    filter_upwards [h, Φ.tendsto.eventually_ge_atTop (card ι)] with n a b
    rw [Fintype.card_prod]; exact ⟨Nat.mul_pos a.1 Fintype.card_pos, Nat.mul_le_mul a.2 b⟩
  val a n := .of fun i j => Φ.val (a i.2 j.2) n i.1 j.1
  val_one := by
    filter_upwards [Φ.val_one, val_zero Φ] with n a b
    ext ⟨i, r⟩ ⟨j, s⟩; by_cases h : r = s <;> simp [Matrix.one_apply, a, b, h]
  val_add a b := by
    filter_upwards [eventually_all.2 fun r => eventually_all.2 fun s => Φ.val_add (a r s) (b r s)] with n h
    ext; simp [h]
  val_mul a b := by
    filter_upwards [eventually_all.2 fun r => eventually_all.2 fun s => val_sum Φ .univ fun t => a r t * b t s,
      eventually_all.2 fun r => eventually_all.2 fun s => eventually_all.2 fun t => Φ.val_mul (a r t) (b t s)] with n h k
    ext; simp [Matrix.mul_apply, h, k, Matrix.sum_apply, Fintype.sum_prod_type_right]

variable [CharZero K]

variable (ι) in
abbrev Index (n : ℕ) := Φ.I ((matrices ι Φ).idx n)

instance (n : ℕ) : Nonempty (Index ι Φ n) := ((matrices ι Φ).exists_idx.choose_spec.1 n).map Prod.fst

instance : Low ((matrices ι Φ).base ε) (Index ι Φ) :=
  ⟨(Low.out (Q := (matrices ι Φ).base ε) (A := (matrices ι Φ).Ix)).imp fun _ h => h.mono fun _ h =>
    le_trans (Nat.cast_le.2 (Nat.card_le_card_of_surjective Prod.fst Prod.fst_surjective)) h⟩

def op (n : ℕ) (x : Entry A ι) : Op K (Index ι Φ n) ι := .of fun i j => (matrices ι Φ).rep 0 n x ((i, default), default) ((j, default), default)

@[simp] theorem op_zero (n : ℕ) : op Φ n (0 : Entry A ι) = 0 := by rw [op, Coeffs.rep_zero]; rfl

theorem op_sum (s : Finset α) (f : α → Entry A ι) : ∀ᶠ n in Φ.U, op Φ n (∑ i ∈ s, f i) = ∑ i ∈ s, op Φ n (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ h =>
    filter_upwards [h, (matrices ι Φ).rep_add 0 (f i) (∑ i ∈ s, f i)] with n a b
    rw [Finset.sum_cons, Finset.sum_cons, ← a, op, b]; rfl

theorem op_mul (x y : Entry A ι) : ∀ᶠ n in Φ.U, op Φ n (x * y) = op Φ n x * op Φ n y := ((matrices ι Φ).rep_mul 0 x y).mono fun n h => Matrix.ext fun i j => by
  rw [op, h, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => (Fintype.sum_subsingleton _ default).trans (Fintype.sum_subsingleton _ default)

theorem op_term : ∀ᶠ n in Φ.U, ∀ (a : Matrix ι ι A) e i j, op Φ n (term a 1 e) i j = single e (Φ.val (a i.2 j.2) _ i.1 j.1) :=
  ((matrices ι Φ).rep_single 0).mono fun _ h _ _ _ _ => (h _ _ _ _).trans (ite_eq_left fun t => t.elim0)

theorem op_int (g : Matrix ι ι ℤ) : ∀ᶠ n in Φ.U, ∀ e i j, op Φ n (term (g.map Int.cast) 1 e) i j = if i.1 = j.1 then single e (g i.2 j.2 : K) else 0 := by
  filter_upwards [op_term (ι := ι) Φ, (matrices ι Φ).ev (eventually_all.2 fun r => eventually_all.2 fun s => val_int Φ (g r s))] with n h k e i j
  rw [h, Matrix.map_apply, k, Matrix.intCast_apply]; split_ifs <;> simp

theorem op_shift : ∀ᶠ n in Φ.U, ∀ e, op Φ n (shift _ _ e : Entry A ι) = (single e 1 : Pol K) • 1 := by
  filter_upwards [op_int (ι := ι) Φ 1] with n h e
  rw [Matrix.map_one _ (by simp) (by simp)] at h
  refine Matrix.ext fun i j => (h e i j).trans ?_
  by_cases a : i.2 = j.2 <;> simp [Matrix.one_apply, Prod.ext_iff, a]

def arr (m : Matrix α β (Entry A ι)) (n : ℕ) := flat (m.map (op Φ n))

@[simp] theorem arr_apply_eq_op (m : Matrix α β (Entry A ι)) (n i j) : arr Φ m n i j = op Φ n (m i.1.1 j.1.1) (i.1.2, i.2) (j.1.2, j.2) := rfl

theorem eventually_one_eq_arr [DecidableEq α] : ∀ᶠ n in Φ.U, 1 = arr Φ (1 : Matrix α α (Entry A ι)) n := (op_shift (ι := ι) Φ).mono fun n h => Matrix.ext fun i j => by
  have := h 0
  rw [shift_zero, ← AddMonoidAlgebra.one_def, one_smul] at this
  by_cases a : i.1.1 = j.1.1 <;> simp [Matrix.one_apply, Prod.ext_iff, a, this]

variable [Fintype α] [Fintype β] [Fintype γ]

theorem eventually_arr_mul (m : Matrix α β (Entry A ι)) (m' : Matrix β γ (Entry A ι)) : ∀ᶠ n in Φ.U, arr Φ m n * arr Φ m' n = arr Φ (m * m') n := by
  filter_upwards [eventually_all.2 fun r => eventually_all.2 fun s => op_sum Φ .univ fun t => m r t * m' t s,
    eventually_all.2 fun r => eventually_all.2 fun s => eventually_all.2 fun t => op_mul Φ (m r t) (m' t s)] with n h k
  exact (flat_mul ..).symm.trans (congrArg flat (Matrix.ext fun _ _ => by simp [Matrix.mul_apply, h, k]))

theorem eventually_arr_shift_mul (m : Matrix α β (Entry A ι)) (e : α → ℝ) :
    ∀ᶠ n in Φ.U, ∀ i j, arr Φ (.of fun i k => shift _ _ (e i) * m i k) n i j = single (e i.1.1) 1 * arr Φ m n i j := by
  filter_upwards [op_shift (ι := ι) Φ, eventually_all.2 fun i => eventually_all.2 fun k => op_mul Φ (shift _ _ (e i)) (m i k)] with n h k i j
  simp [h, k]

theorem exists_arr_support_subset (m : Matrix α β (Entry A ι)) : ∃ E, ∀ n i j, (arr Φ m n i j).coeff.support ⊆ E :=
  ((matrices ι Φ).exists_support m).imp fun _ h _ _ _ => h _ _ _ _ _ _

variable {Φ}

theorem small_matrix {a : Matrix ι ι A} (h : ∀ r s, Φ.Small v (a r s) b) : (matrices ι Φ).Small v a b := fun c l =>
  (eventually_all.2 fun r => eventually_all.2 fun s => h r s c l).mono fun _ h _ _ => h _ _ _ _

theorem bounded_matrices (h : Φ.Bounded v) : (matrices ι Φ).Bounded v := fun a =>
  (eventually_all.2 fun r => eventually_all.2 fun s => let ⟨b, k⟩ := h (a r s); (eventually_ge_atTop b).mono fun _ => small_mono k).exists.imp fun _ => small_matrix

theorem leftOrder_le : leftOrder ι Φ v ε ≤ (matrices ι Φ).int Empty v ε := Subring.closure_mono fun _ ⟨a, e, h, k⟩ => ⟨a, 1, e, small_matrix h, k⟩

theorem rightOrder_sum (hε : 0 < ε) {x : Entry A ι} (h : x ∈ rightOrder Φ T q v ε) :
    ∃ (n : ℕ) (w : Fin n → Matrix ι ι ℤ) (l : Fin n → ℕ) (e : Fin n → ℝ) (c : Fin n → A), (∀ u, T.Word (w u) (l u)) ∧
      (∀ u, (matrices ι Φ).Tiny v ε (e u - q * l u) (Matrix.scalar ι (c u))) ∧ x = ∑ u, term ((w u).map fun z : ℤ => z * c u) 1 (e u) := by
  have sc (a : A) : (1 : Matrix ι ι ℤ).map (fun z : ℤ => z * a) = Matrix.scalar ι a := by ext; simp [Matrix.one_apply, Matrix.diagonal_apply]
  let S : Submonoid (Entry A ι) :=
    { carrier := {x | ∃ (w : Matrix ι ι ℤ) (l : ℕ) (e : ℝ) (c : A), T.Word w l ∧ (matrices ι Φ).Tiny v ε (e - q * l) (Matrix.scalar ι c) ∧ x = term (w.map fun z : ℤ => z * c) 1 e}
      one_mem' := ⟨1, 0, 0, 1, .one, by simpa using .one, by rw [sc, map_one]; rfl⟩
      mul_mem' := by
        rintro _ _ ⟨w, l, e, c, a, b, rfl⟩ ⟨w', l', e', c', a', b', rfl⟩
        refine ⟨_, _, e + e', c * c', a.append a', by rw [map_mul]; exact (b.mul b').mono (by push_cast; linarith), ?_⟩
        rw [term_mul, mul_one]; congr 1; ext
        simp [Matrix.mul_apply, Finset.sum_mul, (Int.cast_commute _ c).mul_mul_mul_comm] }
  obtain ⟨L, m, rfl⟩ := Subring.exists_list_of_mem_closure h
  have (u : Fin L.length) : L[u.1].prod ∈ S := S.list_prod_mem fun y k => by
    obtain (⟨a, e, h, rfl⟩ | ⟨p, h, rfl⟩) | rfl := m _ (List.getElem_mem _) y k
    · refine ⟨1, 0, e, a, .one, ((small_matrix (b := e / ε) fun r s => ?_).tiny hε).mono (by simp [mul_div_cancel₀ _ hε.ne']), by rw [sc]⟩
      by_cases r = s
      · simpa [*]
      · exact fun _ _ => (val_zero Φ).mono fun _ z => by simp [‹r ≠ s›, z, Real.exp_nonneg]
    · exact ⟨p.1, p.2, q * p.2, 1, .of h, by simpa using .one, by simp⟩
    · exact ⟨1, 0, 0, -1, .one, by rw [map_neg]; exact .neg (by simpa using .one), by rw [sc, map_neg, map_one]; exact (MonoidAlgebra.single_neg ..).symm⟩
  choose w l e c a b k using this
  exact ⟨_, w, l, e, c, a, b, by simp only [← k]; exact (Fin.sum_univ_fun_getElem ..).symm⟩

end Maass.HardSubspace₂.MatrixWeightRulesCost
