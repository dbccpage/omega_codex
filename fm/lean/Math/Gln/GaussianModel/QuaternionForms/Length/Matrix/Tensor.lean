import Gln.GaussianModel.QuaternionForms.Length.Matrix.Module

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix Filter Topology MulOpposite
open Fintype (card)
open scoped ENNReal

open MatrixLaw
open scoped Kronecker

variable {E E' K R ι κ μ ι' κ' : Type} [VField E] [VField E'] [OpField K] [NRing R] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  {β α : Type*} [MulAction 𝔖 β] {z : β} {s r t : ℝ}
  {a : Matrix ι κ E} {b : Matrix ι' κ' E} {e : E}

theorem le_v_kronecker (h : s ≤ Mx.v a) (k : r ≤ Mx.v b) : (s + r : ℝ) ≤ Mx.v (a ⊗ₖ b) :=
  le_v.2 fun _ _ => QuaternionForms.le_v_mul (le_v.1 h ..) (le_v.1 k ..)

@[simp] theorem rks_kronecker_one [DecidableEq μ] : Mx.rks s (a ⊗ₖ (1 : Matrix μ μ E)) = card μ * Mx.rks s a := by simp [kronecker_one]
@[simp] theorem rks_one_kronecker [DecidableEq μ] : Mx.rks s ((1 : Matrix μ μ E) ⊗ₖ a) = card μ * Mx.rks s a := by
  rw [one_kronecker, reindex_apply, rks_submatrix]; simp

@[simp] theorem poleAt_kronecker_one [DecidableEq μ] : Mx.poleAt s (a ⊗ₖ (1 : Matrix μ μ E)) = card μ * Mx.poleAt s a := by simp [kronecker_one]
@[simp] theorem poleAt_one_kronecker [DecidableEq μ] : Mx.poleAt s ((1 : Matrix μ μ E) ⊗ₖ a) = card μ * Mx.poleAt s a := by
  rw [one_kronecker, reindex_apply, poleAt_submatrix]; simp

theorem MatrixLaw.one_apart [DecidableEq ι] [Nominal β] : (1 : Matrix ι ι E) ⫫ z := Apart.of_fixed fun _ => smul_one _

theorem poleAt_kronecker_le (s r : ℝ) : Mx.poleAt (s + r) (a ⊗ₖ b) ≤ card ι' * Mx.poleAt s a + card κ * Mx.poleAt r b := by
  classical
  have := poleAt_mul_le s r (a ⊗ₖ (1 : Matrix ι' ι' E)) ((1 : Matrix κ κ E) ⊗ₖ b)
  rwa [← kronecker_mul a b (MatrixLaw.one_apart (E := E) (ι := ι') (z := (1 : Matrix κ κ E))), Matrix.mul_one, Matrix.one_mul, poleAt_kronecker_one, poleAt_one_kronecker] at this

theorem Like.copy {c : E} (h : Like a c) (g : 𝔖) : Like a (g • c) := ⟨by simp [h.rks]⟩

theorem exists_like_apart [Nominal β] (a : Matrix ι κ E) (z : β) : ∃ c, Like a c ∧ v c = Mx.v a ∧ c ⫫ z :=
  let ⟨c, h, e⟩ := exists_like a
  let ⟨g, p⟩ := exists_apart_copy c z
  ⟨_, h.copy g, by simpa, p⟩

theorem exists_like_pair (h : a ⫫ b) : ∃ c d : E, c ⫫ d ∧ Like a c ∧ Like b d ∧ v c = Mx.v a ∧ v d = Mx.v b :=
  let ⟨c, h, e⟩ := exists_like a
  let ⟨d, k, f, p⟩ := exists_like_apart b c
  ⟨c, d, p.symm, h, k, e, f⟩

namespace MatrixLaw
variable [DecidableEq ι] [DecidableEq ι'] {μ' : Type} [Fintype μ'] {d : Matrix ι μ E} {d' : Matrix ι' μ' E}

def Below (a : Matrix ι κ E) (d : Matrix ι μ E) : Prop := ∃ (S T : Matrix ι ι E) (y : Matrix μ κ E), Retract S T ∧ 0 ≤ Mx.v y ∧ a = S * d * y

theorem scalar_apart {c : E} (h : c ⫫ z) : (diagonal fun _ : ι => c) ⫫ z := h.of fun g e => by rw [← diagonal_smul, Pi.smul_def, e]

theorem Retract.copy {S T : Matrix ι ι E} (h : Retract S T) (g : 𝔖) : Retract (g • S) (g • T) :=
  ⟨by rw [← copy_mul, h.eq, smul_one], h.left.trans (v_copy g).ge, h.right.trans (v_copy g).ge⟩

theorem Below.copy (h : Below a d) (g : 𝔖) : Below (g • a) (g • d) :=
  let ⟨_, _, y, r, p, e⟩ := h
  ⟨_, _, g • y, r.copy g, by rwa [v_copy], by simp only [e, copy_mul]⟩

theorem Below.apart (h : Below a d) (p : (a, d) ⫫ z) :
    ∃ (S T : Matrix ι ι E) (y : Matrix μ κ E), (S, T, y) ⫫ z ∧ Retract S T ∧ 0 ≤ Mx.v y ∧ a = S * d * y := by
  obtain ⟨S, T, y, r, l, e⟩ := h
  obtain ⟨g, f, q⟩ := p.exists_copy (S, T, y)
  simp only [Prod.smul_mk, Prod.mk.injEq] at f
  exact ⟨_, _, g • y, q, r.copy g, by rwa [v_copy], by simpa only [copy_mul, f] using congrArg (g • ·) e⟩

theorem exists_below (p : a ⫫ z) : ∃ c : E, c ⫫ z ∧ Like a c ∧ Below a (diagonal fun _ => c) ∧ Below (diagonal fun _ => c) a := by
  obtain ⟨S, c, r, l, e⟩ := exists_lat_scalar a
  obtain ⟨x, i, h⟩ := lat_le_lat.1 e.le
  obtain ⟨y, j, k⟩ := lat_le_lat.1 e.ge
  obtain ⟨g, f, q⟩ := p.exists_copy c
  refine ⟨_, q, l.copy g, ?_⟩
  rw [← f, show (diagonal fun _ : ι => g • c) = g • diagonal fun _ => c from diagonal_smul g _]
  exact ⟨.copy ⟨S, S, x, r, i, by rw [Matrix.mul_assoc, ← h, r.cancel]⟩ g, .copy ⟨S, S, y, r, j, k⟩ g⟩

theorem Below.kronecker (h : Below a d) (k : Below b d') (p : (a, d) ⫫ (b, d')) (s : ℝ) : Mx.rks s (a ⊗ₖ b) ≤ Mx.rks s (d ⊗ₖ d') ∧
    Mx.rks s (fromCols (a ⊗ₖ (1 : Matrix ι' ι' E)) ((1 : Matrix ι ι E) ⊗ₖ b)) ≤ Mx.rks s (fromCols (d ⊗ₖ (1 : Matrix ι' ι' E)) ((1 : Matrix ι ι E) ⊗ₖ d')) := by
  obtain ⟨S, T, y, q, r, l, e⟩ := h.apart p
  obtain ⟨S', T', y', q', r', l', e'⟩ := k.apart (p.prod q).symm
  simp only [prod_apart, apart_prod] at q q'
  have i {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] {a : Matrix ι κ E} {b : Matrix ι' κ' E} (h : 0 ≤ Mx.v a) (k : 0 ≤ Mx.v b) :
    0 ≤ Mx.v (a ⊗ₖ b) := by simpa only [add_zero, EReal.coe_zero] using le_v_kronecker (s := 0) (r := 0) h k
  have m {κ μ κ' μ' : Type} [Fintype κ] [Fintype μ] [Fintype κ'] [Fintype μ'] (d : Matrix ι μ E) (y : Matrix μ κ E) (d' : Matrix ι' μ' E) (y' : Matrix μ' κ' E)
      (p : S' ⫫ d) (q : S' ⫫ y) (r : y ⫫ d') : (S * d * y) ⊗ₖ (S' * d' * y') = S ⊗ₖ S' * d ⊗ₖ d' * y ⊗ₖ y' := by
    rw [kronecker_mul _ _ (mul_apart q r.symm), kronecker_mul _ _ p]
  constructor
  · rw [e, e', m _ _ _ _ (by tauto) (by tauto) (by tauto)]; exact rks_mid (i r.left r'.left) (i l l') ..
  have x := m d y 1 T' (by tauto) (by tauto) one_apart.symm
  have x' := m 1 T d' y' one_apart.symm (by tauto) (by tauto)
  simp only [mul_one, r.eq, r'.eq, ← e, ← e'] at x x'
  refine le_of_eq_of_le ?_ (rks_mid (b := fromBlocks _ 0 0 _) (i r.left r'.left) (le_v_fromBlocks.2 ⟨i l r'.right, by simp, by simp, i r.right l'⟩) ..)
  simp [x, x', fromCols_mul_fromBlocks]

theorem exists_kronecker (p : a ⫫ b) : ∃ c d : E, c ⫫ d ∧ Like a c ∧ Like b d ∧ Like (a ⊗ₖ b) (c * d) ∧
    ∀ e, IsRow c d e → Like (fromCols (a ⊗ₖ (1 : Matrix ι' ι' E)) ((1 : Matrix ι ι E) ⊗ₖ b)) e := by
  obtain ⟨c, q, l, h, h'⟩ := exists_below p
  obtain ⟨d, r, m, k, k'⟩ := exists_below (p.prod q).symm
  have u := r; rw [apart_prod] at u
  have x := scalar_apart (ι := ι) q
  have y := (scalar_apart (ι := ι') u.1).symm
  have w := scalar_apart (ι := ι) (scalar_apart (ι := ι') u.2).symm
  have f := h.kronecker k (by simp [p, x, y, w])
  have g := h'.kronecker k' (by simp [p, x, y, w])
  refine ⟨c, d, u.2.symm, l, m, ⟨fun s => by simpa [diagonal_kronecker_diagonal] using (f s).1.antisymm (g s).1⟩, fun e r => ⟨fun s => ?_⟩⟩
  rw [(f s).2.antisymm (g s).2, rks_eq_of_lat (a := diagonal fun _ => e)]
  · simp
  obtain ⟨⟨x, i, h⟩, ⟨y, j, k⟩, x', y', i', j', l⟩ := r
  simp only [← diagonal_one, diagonal_kronecker_diagonal, mul_one, one_mul]
  refine le_antisymm (lat_le_lat.2 ⟨fromCols (diagonal fun _ => x) (diagonal fun _ => y), ?_, by simp [← h, ← k]⟩)
    (lat_le_lat.2 ⟨fromRows (diagonal fun _ => x') (diagonal fun _ => y'), ?_, by simp [fromCols_mul_fromRows, ← l]⟩)
  · exact le_v.2 fun _ => Sum.forall.2 ⟨le_v.1 (le_v_diagonal.2 fun _ => i) _, le_v.1 (le_v_diagonal.2 fun _ => j) _⟩
  · exact le_v.2 (Sum.forall.2 ⟨le_v.1 (le_v_diagonal.2 fun _ => i'), le_v.1 (le_v_diagonal.2 fun _ => j')⟩)

end MatrixLaw

theorem Like.kronecker {c d : E} (h : Like a c) (k : Like b d) (p : a ⫫ b) (q : c ⫫ d) : Like (a ⊗ₖ b) (c * d) := by
  classical
  obtain ⟨c', d', q', h', k', l, -⟩ := exists_kronecker p
  refine ⟨fun s => (l.rks s).trans (mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun n => ?_))⟩
  simp only [Fintype.card_prod, Nat.cast_mul, mul_eq_zero, not_or] at n
  rw [← ENNReal.ofReal_eq_ofReal_iff (by simp) (by simp), rks_mul_eq_law q, rks_mul_eq_law q',
    law_eq_iff.2 fun s => mul_left_cancel₀ n.1 ((h.rks s).symm.trans (h'.rks s)), law_eq_iff.2 fun s => mul_left_cancel₀ n.2 ((k.rks s).symm.trans (k'.rks s))]

theorem like_diagonal [DecidableEq ι] (c : E) : Like (diagonal fun _ : ι => c) c := ⟨by simp⟩

theorem Like.smul {c e : E} (h : Like a c) (p : e ⫫ a) (q : e ⫫ c) : Like (e • a) (e * c) := ⟨fun s => by
  have := ((like_diagonal (ι := Unit) e).kronecker h (scalar_apart p) q).rks s
  rw [← rks_submatrix (Equiv.punitProd _).symm (Equiv.punitProd _).symm] at this
  exact this.trans (by simp)⟩

theorem rks_idem_smul (h : e ⫫ a) (i : e * e = e) (k : 0 ≤ v e) (s : ℝ) : Mx.rks s (e • a) = ‖e‖ * Mx.rks s a := by
  obtain ⟨c, l, -, p⟩ := exists_like_apart a e
  rw [(l.smul h p.symm).rks, l.rks, rks_idem_mul p.symm i k, mul_left_comm]

theorem poleAt_idem_smul (h : e ⫫ a) (i : e * e = e) (k : 0 ≤ v e) (s : ℝ) : Mx.poleAt s (e • a) = .ofReal ‖e‖ * Mx.poleAt s a := by
  simp [Mx.poleAt, rks_idem_smul h i k, MeasureTheory.lintegral_const_mul']

theorem mul_le_rks_kronecker (h : a ⫫ b) (s r : ℝ) : Mx.rks s a * Mx.rks r b ≤ Mx.rks (s + r) (a ⊗ₖ b) := by
  obtain ⟨c, d, p, k, l, -⟩ := exists_like_pair h
  grw [k.rks, l.rks, (k.kronecker l h p).rks, ← mul_le_rks_mul p]; simp [mul_mul_mul_comm]

theorem len_kronecker (h : a ⫫ b) (p : 0 ≤ Mx.v a) (q : 0 ≤ Mx.v b) : Mx.len (a ⊗ₖ b) = card ι' * Mx.len a + card ι * Mx.len b := by
  obtain ⟨c, d, r, k, l, e, f⟩ := exists_like_pair h
  rw [k.len, l.len, (k.kronecker l h r).len, QuaternionForms.len_mul (e ▸ p) (f ▸ q), Fintype.card_prod]; push_cast; ring

theorem rks_kronecker_idem {e : Matrix μ μ E} (h : a ⫫ e) (i : e * e = e) (k : 0 ≤ Mx.v e) (s : ℝ) : Mx.rks s (a ⊗ₖ e) = rk e * Mx.rks s a := by
  classical
  cases isEmpty_or_nonempty μ
  · simp [Subsingleton.elim e 0]
  obtain ⟨c, l, -, p⟩ := exists_like_apart a (toOp e)
  rw [(l.kronecker (like_toOp e) h p).rks, l.rks, p.commute.eq, rks_idem_mul p.symm (by rw [← _root_.map_mul, i]) (by rwa [v_toOp]), rk_toOp, Fintype.card_prod]
  push_cast; ring

theorem rks_row_kronecker [DecidableEq ι] [DecidableEq ι'] (h : a ⫫ b) (s : ℝ) : card ι * card ι' -
    Mx.rks s (fromCols (a ⊗ₖ (1 : Matrix ι' ι' E)) ((1 : Matrix ι ι E) ⊗ₖ b)) = (card ι - Mx.rks s a) * (card ι' - Mx.rks s b) := by
  obtain ⟨c, d, p, k, l, -, m⟩ := exists_kronecker h
  obtain ⟨e, r⟩ := exists_isRow c d
  rw [k.rks, l.rks, (m e r).rks, Fintype.card_prod]; push_cast; linear_combination (card ι * card ι' : ℝ) * r.rks_eq p s

theorem rks_row_diagonal [DecidableEq ι] {c : E} (h : a ⫫ c) (s : ℝ) :
    card ι - Mx.rks s (fromCols a (diagonal fun _ => c)) = (card ι - Mx.rks s a) * (1 - rks s c) := by
  have := rks_row_kronecker (scalar_apart (ι := Unit) h.symm).symm s
  rw [← rks_submatrix (Equiv.prodPUnit _).symm (.sumCongr (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm)] at this
  convert this using 3 <;> try simp
  ext i (j | j) <;> simp [diagonal_apply, one_apply]

end QuaternionForms.Mx
