import Gln.GaussianModel.QuaternionForms.Length.Matrix.Law.Transfer

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix Filter Topology MulOpposite
open Fintype (card)
open scoped ENNReal

open MatrixLaw

variable {A E E' ι κ μ ι' κ' σ : Type} [Ring A] [VField E] [VField E'] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ'] [Fintype σ]
  {β α : Type*} [MulAction 𝔖 β] {z : β} {a a' : Matrix ι κ E} {b : Matrix κ μ E} {q : Matrix κ ι E} {c e : E} {s s' r r' ε : ℝ} {t : EReal}

@[simp] theorem rks_diagonal [DecidableEq ι] (d : ι → E) : Mx.rks s (diagonal d) = ∑ i, rks s (d i) := by
  choose q h using fun i => QuaternionForms.exists_splits s (d i)
  simp [← (splits_diagonal h).rank, (h _).rank]

omit [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] in
theorem le_v_fromBlocks {d : Matrix ι' κ' E} {x y} : t ≤ Mx.v (fromBlocks a x y d) ↔ t ≤ Mx.v a ∧ t ≤ Mx.v x ∧ t ≤ Mx.v y ∧ t ≤ Mx.v d := by
  simp [forall_and]; tauto

@[simp] theorem rks_fromBlocks (d : Matrix ι' κ' E) : Mx.rks s (fromBlocks a 0 0 d) = Mx.rks s a + Mx.rks s d := by
  obtain ⟨q, h⟩ := exists_splits s a
  obtain ⟨p, k⟩ := exists_splits s d
  rw [← h.rank, ← k.rank, ← rk_fromBlocks]
  refine (Splits.rank ?_).symm
  constructor <;> simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, le_v_fromBlocks, v_zero, le_top, true_and, h.quasi, k.quasi]
  exacts [⟨h.left, k.left⟩, ⟨h.right, k.right⟩, ⟨h.inv, k.inv⟩, by simpa [rks_eq_zero_iff] using And.intro h.null k.null]

theorem MatrixLaw.v_indicator [DecidableEq ι] (p : ι → Prop) [DecidablePred p] : 0 ≤ Mx.v (diagonal fun i => if p i then (1 : E) else 0) :=
  le_v_diagonal.2 fun _ => by split_ifs <;> simp

@[simp] theorem rks_blockDiagonal [DecidableEq μ] (d : μ → Matrix ι κ E) : Mx.rks s (blockDiagonal d) = ∑ i, Mx.rks s (d i) := by
  classical
  have p (k : μ) := v_indicator (E := E) fun i : ι × μ => i.2 = k
  have q (k : μ) := v_indicator (E := E) fun i : κ × μ => i.2 = k
  suffices ∀ S : Finset μ, Mx.rks s (blockDiagonal fun i => if i ∈ S then d i else 0) = ∑ i ∈ S, Mx.rks s (d i) by simpa using this .univ
  intro S
  induction S using Finset.induction with
  | empty => simp [← Pi.zero_def]
  | insert k S n h =>
    let x : Matrix (ι × μ) (κ × μ) E := .of fun i j => if i.2 = k ∧ j.2 = k then d k i.1 j.1 else 0
    have e : Mx.rks s (d k) = Mx.rks s x := by
      refine le_antisymm (le_of_eq_of_le ?_ (rks_submatrix_le s x (·, k) (·, k)))
        (le_of_eq_of_le ?_ ((rks_mid (p k) (q k) s _).trans (rks_submatrix_le s (d k) Prod.fst Prod.fst))) <;> congr 1 <;> ext <;> simp [x]
      grind
    rw [Finset.sum_insert n, ← h, e, ← rks_add_of_blocks (p k) (q k)]
    congr 1
    all_goals ext; simp [x, blockDiagonal_apply, Matrix.ite_apply]; try grind

theorem rks_idem {p : Matrix ι ι E} (i : p * p = p) (l : 0 ≤ s) : Mx.rks s p = rk p := by
  obtain ⟨n, _, -⟩ := exists_fits ι ι ι
  rw [rks_tr n, rk_tr n, QuaternionForms.rks_idem (by rw [← tr_mul, i]) l]

theorem rks_of_regular (h : (-s : ℝ) ≤ Mx.v q) (i : a * q * a = a) : Mx.rks s a = rk a := by
  refine (rks_le_rk ..).antisymm ((congrArg rk i).ge.trans ((rk_mul_le_left ..).trans ?_))
  rw [← rks_idem (by rw [← Matrix.mul_assoc, i]) le_rfl]
  simpa using rks_mul_le_of_right h 0 a

theorem rks_one [DecidableEq ι] : Mx.rks s (1 : Matrix ι ι E) = if 0 ≤ s then (card ι : ℝ) else 0 := by
  rw [← diagonal_one, rks_diagonal]; simp [QuaternionForms.rks_one]

theorem MatrixLaw.idem_eq_one [DecidableEq ι] {p : Matrix ι ι E} (i : p * p = p) (h : rk p = card ι) : p = 1 := (isUnit_iff_rk.2 h).mul_left_cancel (by simpa)

theorem rks_eq_rows [DecidableEq ι] : Mx.rks s a = card ι ↔ ∃ q : Matrix κ ι E, a * q = 1 ∧ (-s : ℝ) ≤ Mx.v q :=
  ⟨fun e => (exists_splits s a).imp fun _ h => ⟨idem_eq_one h.idem_left (h.rank_left.trans e), h.inv⟩,
    fun ⟨q, e, h⟩ => (rks_le_rows ..).antisymm (by simpa [e, rks_one] using rks_mul_le_of_right h 0 a)⟩

theorem rks_eq_cols [DecidableEq κ] : Mx.rks s a = card κ ↔ ∃ q : Matrix κ ι E, q * a = 1 ∧ (-s : ℝ) ≤ Mx.v q :=
  ⟨fun e => (exists_splits s a).imp fun _ h => ⟨idem_eq_one h.idem_right (h.rank_right.trans e), h.inv⟩,
    fun ⟨q, e, h⟩ => (rks_le_cols ..).antisymm (by simpa [e, rks_one] using rks_mul_le_of_left h 0 a)⟩

theorem rks_sylvester (s r : ℝ) (a : Matrix ι κ E) (b : Matrix κ μ E) : Mx.rks s a + Mx.rks r b ≤ card κ + Mx.rks (s + r) (a * b) := by
  classical
  obtain ⟨p, h⟩ := exists_splits s a
  obtain ⟨q, k⟩ := exists_splits r b
  obtain ⟨ρ, l⟩ := exists_mon E κ
  have := mul_le_mul_of_nonneg_left (QuaternionForms.rks_sylvester 0 0 (ρ (p * a)) (ρ (b * q))) (Nat.cast_nonneg (card κ))
  simp only [mul_add, ← _root_.map_mul, ← (l _).rks, rks_idem h.idem_right le_rfl, rks_idem k.idem_left le_rfl, h.rank_right, k.rank_left] at this
  grw [this, show p * a * (b * q) = p * (a * b) * q by simp only [Matrix.mul_assoc], rks_mul_le_of_right k.inv, rks_mul_le_of_left h.inv]
  simp [add_comm]

theorem exists_quasi_int (a : Matrix ι κ E) : ∃ q : Matrix κ ι E, a * q * a = a ∧ q * a * q = q ∧ 0 ≤ Mx.v (a * q) ∧ 0 ≤ Mx.v (q * a) := by
  classical
  obtain ⟨n, x, y, x', y', c, p, r, e⟩ := exists_pad_scalar a
  obtain ⟨q, h⟩ := QuaternionForms.exists_quasi_int c
  obtain ⟨q, h, k, l, m⟩ : ∃ q, x * a * y * q * (x * a * y) = x * a * y ∧ q * (x * a * y) * q = q ∧ 0 ≤ Mx.v (x * a * y * q) ∧
    0 ≤ Mx.v ((q : Matrix (Fin n) (Fin n) E) * (x * a * y)) := ⟨diagonal fun _ => q, by simp [-le_v, e, le_v_diagonal, h]⟩
  refine ⟨y * q * x, ?_, ?_, ?_, ?_⟩
  · simpa only [Matrix.mul_assoc, p.cancel, r.eq, Matrix.mul_one] using congrArg (x' * · * y') h
  · simpa only [Matrix.mul_assoc] using congrArg (y * · * x) k
  · simpa only [Matrix.mul_assoc, p.cancel] using v_mid p.left p.right l
  · simpa only [Matrix.mul_assoc, r.eq, Matrix.mul_one] using v_mid r.left r.right m

theorem exists_smith (S : Finset ℝ) (a : Matrix ι κ E) :
    ∃ q : ℝ → Matrix κ ι E, ∀ s ∈ S, Mx.Splits s a (q s) ∧ ∀ r ∈ S, q s * a * q r = q (min s r) := by
  classical
  obtain ⟨n, x, y, x', y', c, p, r, e⟩ := exists_pad_scalar a
  obtain ⟨g, g', f, w, w', -, m, h⟩ := QuaternionForms.exists_smith S c
  choose! b h k l using h
  have d {a b : E} (e : a * b = 1) (h : 0 ≤ v a) (k : 0 ≤ v b) : Retract (diagonal fun _ : Fin n => a) (diagonal fun _ => b) :=
    ⟨by simp [e], le_v_diagonal.2 fun _ => h, le_v_diagonal.2 fun _ => k⟩
  have p := p.mul (d (Ring.inverse_mul_cancel _ w.unit) (by simpa using w.inv) w.le)
  have r := r.mul (d (Ring.mul_inverse_cancel _ w'.unit) w'.le (by simpa using w'.inv))
  have e : (diagonal fun _ : Fin n => g) * x * a * (y * diagonal fun _ : Fin n => g') = diagonal fun _ => g * c * g' := by
    rw [← diagonal_mul_diagonal, ← diagonal_mul_diagonal, ← e]; simp only [Matrix.mul_assoc]
  generalize (diagonal fun _ : Fin n => g) * x = x, (y * diagonal fun _ : Fin n => g') = y, g * c * g' = c at *
  refine ⟨fun s => y * (diagonal fun _ : Fin n => b s) * x, fun s i => ⟨.of_conj (e ▸ splits_diagonal fun _ => h s i) p r, fun t j => ?_⟩⟩
  have : b s * c * b t = b (min s t) := by
    have m := m s i t j
    have := (h s i).quasi
    have := (h t j).quasi
    obtain o | o := le_total s t <;> simp only [o, min_eq_left, min_eq_right] at m ⊢
    · rw [← k s i, ← k t j] at m; simpa only [← mul_assoc, (h s i).quasi] using congrArg (b s * ·) m
    · rw [← l s i, ← l t j] at m; rw [← this, ← mul_assoc, m]
  simp only [← this]
  rw [← diagonal_mul_diagonal, ← diagonal_mul_diagonal, ← e]; simp only [Matrix.mul_assoc]

variable {a a' : Matrix κ κ E} [DecidableEq κ]

theorem rks_add_rks_inverse_le (i : a * a' = 1) (l : s + r < 0) : Mx.rks s a + Mx.rks r a' ≤ card κ := by
  obtain ⟨ρ, h⟩ := exists_mon E κ
  grw [(h a).rks, (h a').rks, ← mul_add, QuaternionForms.rks_add_rks_inverse_le (map_mul_eq_one ρ i) l, mul_one]

theorem le_rks_add_rks_inverse (i : a * a' = 1) (l : 0 ≤ s + r) : card κ ≤ Mx.rks s a + Mx.rks r a' := by
  obtain ⟨ρ, h⟩ := exists_mon E κ
  grw [(h a).rks, (h a').rks, ← mul_add, ← QuaternionForms.le_rks_add_rks_inverse (map_mul_eq_one ρ i) l, mul_one]

theorem len_eq_pole (i : a * a' = 1) : Mx.len a = Mx.pole a' := by
  obtain ⟨ρ, h⟩ := exists_mon E κ
  rw [(h a).len, (h a').pole, QuaternionForms.len_eq_pole (map_mul_eq_one ρ i)]

theorem len_eq_lenTo_add_poleAt (i : a * a' = 1) (p : 0 ≤ s) : Mx.len a = .ofReal (Mx.lenTo s a) + Mx.poleAt (-s) a' := by
  obtain ⟨ρ, h⟩ := exists_mon E κ
  simp [(h a).len, (h a).lenTo, (h a').poleAt, QuaternionForms.len_eq_lenTo_add_poleAt (map_mul_eq_one ρ i) p, mul_add]

theorem within_of_mul_eq_one (i : a * a' = 1) (h : s ≤ Mx.v a) (k : (-s' : ℝ) ≤ Mx.v a') : Mx.Within s s' a :=
  let u : (Matrix κ κ E)ˣ := ⟨a, a', i, Mx.mul_eq_one_comm i⟩
  ⟨u.isUnit, h, k.trans_eq (congrArg _ (Ring.inverse_unit u).symm)⟩

theorem within_iff_rks : Mx.Within s s' a ↔ s ≤ Mx.v a ∧ Mx.rks s' a = card κ :=
  ⟨fun h => ⟨h.le, rks_eq_rows.2 ⟨_, Ring.mul_inverse_cancel _ h.unit, h.inv⟩⟩, fun ⟨h, k⟩ => let ⟨_, i, k⟩ := rks_eq_rows.1 k; within_of_mul_eq_one i h k⟩

theorem within_diagonal {d : κ → E} (h : ∀ i, Within s s' (d i)) : Mx.Within s s' (diagonal d) :=
  within_iff_rks.2 ⟨le_v_diagonal.2 fun i => (h i).le, by simp [(h _).rks_eq_one le_rfl]⟩

theorem Within.mul (h : Mx.Within s s' a) (k : Mx.Within r r' a') : Mx.Within (s + r) (s' + r') (a * a') :=
  within_iff_rks.2 ⟨le_v_mul h.le k.le, (rks_le_rows ..).antisymm (by linarith [rks_sylvester s' r' a a', (within_iff_rks.1 h).2, (within_iff_rks.1 k).2])⟩

theorem Within.inverse (h : Mx.Within s s' a) : Mx.Within (-s') (-s) (Ring.inverse a) :=
  within_of_mul_eq_one (Ring.inverse_mul_cancel _ h.unit) h.inv (by rw [neg_neg]; exact h.le)

theorem Within.add (h : Mx.Within s s' a) (k : s' < Mx.v a') : Mx.Within s s' (a + a') := by
  cases isEmpty_or_nonempty κ
  · rwa [Subsingleton.elim (a + a') a]
  · rw [← within_toOp, _root_.map_add]; exact (within_toOp.2 h).add (by rwa [v_toOp])

theorem within_one_sub (h : 0 < Mx.v a) : Mx.Within 0 0 (1 - a) := by
  simpa [sub_eq_add_neg] using (within_diagonal fun _ => within_one).add (a' := -a) (by simpa)

end QuaternionForms.Mx
