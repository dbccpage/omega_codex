import Gln.GaussianModel.QuaternionForms.Ramification.LocalFields.PolynomialInterpolation

noncomputable section
namespace QuaternionForms.Local.Fields
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {a c x y π π' : PadicAlgCl p} {w θ : WeilGroup p} {J : Subgroup (WeilGroup p)} {f m n : ℕ}
  {s t : PadicAlgCl p → PadicAlgCl p}

structure Base (J : Subgroup 𝕎) (θ : 𝕎) (f : ℕ) (π : 𝕂) : Prop extends Uniformiser (fixed J) π where
  inertial : Inertial J
  normal : θ ∈ Subgroup.normalizer (J : Set 𝕎)
  deg : WeilGroup.deg θ = f
  deg_pos : 0 < f
  fix : θ • π = π

def lub (f : ℕ) (π x : 𝕂) : 𝕂 := x ^ p ^ f + π * x

def Tors (f : ℕ) (π : 𝕂) (m : ℕ) (x : 𝕂) : Prop := (lub f π)^[m] x = 0

theorem lub_eq : lub f π x = x * (x ^ (p ^ f - 1) + π) := by rw [lub, mul_add, mul_pow_sub_one (pow_ne_zero _ hp.1.ne_zero), mul_comm]
@[simp] theorem lub_zero : lub f π 0 = 0 := by simp [lub_eq]
theorem smul_lub : w • lub f π x = lub f (w • π) (w • x) := by simp [lub]
theorem smul_iterate : w • (lub f π)^[m] x = (lub f (w • π))^[m] (w • x) := Function.Semiconj.iterate_right (f := (w • ·)) (fun _ => smul_lub) m x
theorem poly_lub {F : IntermediateField ℚ_[p] 𝕂} (m : π ∈ F) (l : ‖π‖ ≤ 1) : Poly F (lub f π) := (Poly.id.pow _).add ((Poly.const m l).mul .id)
theorem tors_zero : Tors f π m 0 := Function.iterate_fixed lub_zero _
theorem Tors.smul (h : Tors f π m x) (w : 𝕎) : Tors f (w • π) m (w • x) := by rw [Tors, ← smul_iterate, h, smul_zero]
theorem Tors.fix (h : Tors f π m x) (e : w • π = π) : Tors f π m (w • x) := e ▸ h.smul w

theorem Tors.mono (h : Tors f π m x) (l : m ≤ n) : Tors f π n x := by
  rw [Tors, ← Nat.sub_add_cancel l, Function.iterate_add_apply, h]; exact tors_zero

theorem Tors.lub (h : Tors f π m x) : Tors f π m (lub f π x) := h.mono m.le_succ

namespace Base
variable (b : Base J θ f π)
include b

theorem fix' : θ⁻¹ • π = π := inv_smul_eq_iff.2 b.fix.symm
theorem fixes (m : w ∈ J) : w • π = π := mem_fixed.1 b.mem w m
theorem pred_ne : p ^ f - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_q b.deg_pos)
theorem poly : Poly ⊤ (lub f π) := poly_lub trivial b.lt.le
theorem lub_le (l : ‖x‖ ≤ 1) : ‖lub f π x‖ ≤ ‖x‖ := by rw [lub_eq]; exact mul_le' le_rfl (add_le (pow_le l _) b.lt.le)

theorem tors_lt (h : Tors f π m x) : ‖x‖ < 1 := by
  induction m generalizing x with
  | zero => simp [show x = 0 from h]
  | succ m ih =>
    refine not_le.1 fun l => (ih (x := lub f π x) h).not_ge ?_
    have : 1 ≤ ‖x ^ (p ^ f - 1)‖ := by rw [norm_pow]; exact one_le_pow₀ l
    rw [lub_eq, norm_mul, norm_eq_of_near (x := _ + π) (y := x ^ (p ^ f - 1)) (by simpa using b.lt.trans_le this)]; nlinarith

theorem exists_iterate (m : ℕ) : ∃ P : Polynomial 𝕂, P.IsMonicOfDegree ((p ^ f) ^ m) ∧ (∀ x, P.eval x = (lub f π)^[m] x) ∧
    ∀ x, ‖x‖ < 1 → ‖P.derivative.eval x‖ = ‖π‖ ^ m := by
  induction m with
  | zero => exact ⟨X, isMonicOfDegree_X _, by simp⟩
  | succ m ih =>
    obtain ⟨P, d, e, h⟩ := ih
    refine ⟨P.comp (X ^ p ^ f + monomial 1 π), d.comp (pow_ne_zero _ hp.1.ne_zero) ((isMonicOfDegree_X_pow _ _).add_right
      ((natDegree_monomial_le _).trans_lt (one_lt_q b.deg_pos))), fun x => by rw [eval_comp, e]; simp [lub], fun x l => ?_⟩
    rw [derivative_comp, eval_mul, eval_comp, norm_mul, h _ (by simpa [lub] using (b.lub_le l.le).trans_lt l), norm_eq_of_near (y := π), pow_succ']
    simpa [derivative_X_pow] using (mul_lt_of_lt_one_right (pow_pos norm_p_pos f) (pow_lt_one₀ (norm_nonneg _) l b.pred_ne)).trans_le
      ((pow_le_of_le_one (norm_nonneg _) norm_p_lt.le b.deg_pos.ne').trans b.p_le)

open Classical in
theorem exists_tors (m : ℕ) : ∃ S : Finset 𝕂, (∀ x, x ∈ S ↔ Tors f π m x) ∧ S.card = (p ^ f) ^ m ∧ (∀ x, (lub f π)^[m] x = ∏ a ∈ S, (x - a)) ∧
    ∏ a ∈ S.erase 0, ‖0 - a‖ = ‖π‖ ^ m := by
  obtain ⟨P, d, e, h⟩ := b.exists_iterate m
  have mem (x) : x ∈ P.roots ↔ Tors f π m x := by simp [d.ne_zero, e, Tors]
  let S : Finset 𝕂 := ⟨P.roots, Multiset.nodup_iff_count_le_one.2 fun x => not_lt.1 fun l => by
    rw [count_roots, one_lt_rootMultiplicity_iff_isRoot d.ne_zero] at l
    exact (pow_pos b.pos m).ne (by rw [← h x (b.tors_lt ((e x).symm.trans l.1)), l.2, norm_zero])⟩
  have k : P = Lagrange.nodal S id := (IsAlgClosed.splits P).eq_prod_roots_of_monic d.monic
  refine ⟨S, mem, (IsAlgClosed.splits P).natDegree_eq_card_roots.symm.trans d.natDegree_eq, fun x => by rw [← e, k, Lagrange.eval_nodal]; rfl, ?_⟩
  have := Lagrange.eval_nodal_derivative_eval_node_eq (s := S) (v := id) ((mem 0).2 tors_zero)
  rw [← k, Lagrange.eval_nodal] at this
  rw [← h 0 (by simp), ← norm_prod]; exact congrArg norm this.symm

end Base

def Mult (f : ℕ) (π : 𝕂) (m : ℕ) (t : 𝕂 → 𝕂) (a : 𝕂) : Prop := ∃ P, Poly ⊤ P ∧ ‖P 0 - a‖ ≤ ‖π‖ ^ m ∧ ∀ x, Tors f π m x → t x = x * P x

namespace Mult

theorem one (h : ∀ x, Tors f π m x → t x = x) : Mult f π m t 1 := ⟨_, .const (c := 1) trivial (by simp), by simp, by simpa⟩
theorem congr (h : Mult f π m t a) (e : ∀ x, Tors f π m x → s x = t x) : Mult f π m s a := h.imp fun _ h => ⟨h.1, h.2.1, fun x k => e x k ▸ h.2.2 x k⟩
theorem near (h : Mult f π m t a) (l : ‖a - c‖ ≤ ‖π‖ ^ m) : Mult f π m t c := h.imp fun _ h => ⟨h.1, near_le h.2.1 l, h.2.2⟩

theorem conj (h : Mult f π m t a) (w : 𝕎) : Mult f (w • π) m (fun x => w • t (w⁻¹ • x)) (w • a) := by
  obtain ⟨P, h, l, e⟩ := h
  exact ⟨_, h.conj w (by simp), by simpa, fun x k => by simp [e (w⁻¹ • x) (by simpa using k.smul w⁻¹)]⟩

variable (h : Mult f π m t a) (b : Base J θ f π)
include h b

theorem le : ‖a‖ ≤ 1 := let ⟨_, h, l, _⟩ := h; le_of_near ((rev_le l).trans (pow_le_one₀ b.pos.le b.lt.le)) (h.le (by simp))

theorem mono (l : n ≤ m) : Mult f π n t a :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans (pow_le_pow_of_le_one b.pos.le b.lt.le l), fun x k => h.2.2 x (k.mono l)⟩

theorem comp (k : Mult f π' m s c) (e : ‖π'‖ = ‖π‖) (into : ∀ x, Tors f π' m x → Tors f π m (s x)) : Mult f π' m (fun x => t (s x)) (a * c) := by
  have l := h.le b
  obtain ⟨P, h, i, j⟩ := h
  obtain ⟨Q, k, u, v⟩ := k
  exact ⟨_, k.mul (h.comp (Poly.id.mul k)), by simpa [mul_comm a] using mul_near (k.le (by simp)) l u (e ▸ i),
    fun x r => by dsimp only; rw [j _ (into x r), v x r, mul_assoc]⟩

theorem unique (k : Mult f π m t c) : ‖a - c‖ ≤ ‖π‖ ^ m := by
  obtain ⟨P, h, i, j⟩ := h
  obtain ⟨Q, k, u, v⟩ := k
  obtain ⟨S, mem, -, -, e⟩ := b.exists_tors m
  refine near_le (rev_le i) (near_le (((h.sub k).le_prod (fun x r => ?_) (by simp)).trans e.le) u)
  simp only [Finset.mem_erase, mem] at r
  exact ⟨(b.tors_lt r.2).le, sub_eq_zero.2 (mul_left_cancel₀ r.1 ((j x r.2).symm.trans (v x r.2)))⟩

theorem ne_zero (pos : m ≠ 0) (unit : ‖a‖ = 1) (r : Tors f π m x) (ne : x ≠ 0) : t x ≠ 0 := by
  obtain ⟨P, h, i, j⟩ := h
  have := near_lt ((h.near (b.tors_lt r).le (y := 0) (by simp)).trans_lt (by simpa using b.tors_lt r)) (i.trans_lt (pow_lt_one₀ b.pos.le b.lt pos))
  exact j x r ▸ mul_ne_zero ne fun e => by simp [e, unit] at this

end Mult
end QuaternionForms.Local.Fields
