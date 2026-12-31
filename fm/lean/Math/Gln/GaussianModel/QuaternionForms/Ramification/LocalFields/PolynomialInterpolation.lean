import Gln.GaussianModel.QuaternionForms.Ramification.LocalFields.Uniformiser

noncomputable section
namespace QuaternionForms.Local.Fields
open Filter
open scoped Topology
variable {p : ℕ} [hp : Fact p.Prime] {a c x y : PadicAlgCl p} {w : WeilGroup p} {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
  {P Q : PadicAlgCl p → PadicAlgCl p} {S : Finset (PadicAlgCl p)}

inductive Poly (F : IntermediateField ℚ_[p] 𝕂) : (𝕂 → 𝕂) → Prop
  | const {c : 𝕂} : c ∈ F → ‖c‖ ≤ 1 → Poly F fun _ => c
  | id : Poly F fun x => x
  | add {P Q : 𝕂 → 𝕂} : Poly F P → Poly F Q → Poly F fun x => P x + Q x
  | mul {P Q : 𝕂 → 𝕂} : Poly F P → Poly F Q → Poly F fun x => P x * Q x

namespace Poly

theorem sub (h : Poly F P) (k : Poly F Q) : Poly F fun x => P x - Q x := by
  simpa [sub_eq_add_neg] using h.add ((const (neg_mem F.one_mem) (by simp)).mul k)

theorem pow (h : Poly F P) : ∀ n : ℕ, Poly F fun x => P x ^ n
  | 0 => by simpa using const F.one_mem
  | n + 1 => by simpa only [pow_succ] using (h.pow n).mul h

theorem sum {P : ℕ → 𝕂 → 𝕂} (h : ∀ i, Poly F (P i)) (s : Finset ℕ) : Poly F fun x => ∑ i ∈ s, P i x := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction _ _ (fun _ _ => add) (const (c := 0) F.zero_mem (by simp)) fun i _ => h i

theorem comp (h : Poly F P) (k : Poly F Q) : Poly F fun x => P (Q x) := by
  induction h with
  | const a b => exact const a b
  | id => exact k
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem iterate (h : Poly F P) : ∀ n : ℕ, Poly F P^[n]
  | 0 => id
  | n + 1 => (h.iterate n).comp h

theorem conj {E : IntermediateField ℚ_[p] 𝕂} (h : Poly F P) (w : 𝕎) (k : ∀ c ∈ F, w • c ∈ E) : Poly E fun x => w • P (w⁻¹ • x) := by
  induction h with
  | const a b => exact const (k _ a) (by simpa)
  | id => simpa using id
  | add _ _ a b => simpa using a.add b
  | mul _ _ a b => simpa using a.mul b

theorem top (h : Poly F P) : Poly ⊤ P := by simpa using h.conj (E := ⊤) 1 (by simp)

theorem smul (h : Poly F P) (k : ∀ c ∈ F, w • c = c) (x) : P (w • x) = w • P x := by induction h <;> simp [*]

theorem le (h : Poly F P) (l : ‖x‖ ≤ 1) : ‖P x‖ ≤ 1 := by
  induction h with
  | const _ b => exact b
  | id => exact l
  | add _ _ a b => exact add_le a b
  | mul _ _ a b => exact mul_le a b

theorem divide (h : Poly F P) (l : ‖a‖ ≤ 1) : ∃ Q, Poly ⊤ Q ∧ ∀ x, P x - P a = (x - a) * Q x := by
  induction h with
  | const => exact ⟨_, const (c := 0) trivial (by simp), by simp⟩
  | id => exact ⟨_, const (c := 1) trivial (by simp), by simp⟩
  | add _ _ h k => obtain ⟨_, h, e⟩ := h; obtain ⟨_, k, f⟩ := k; exact ⟨_, h.add k, fun x => by linear_combination e x + f x⟩
  | @mul P Q s t h k =>
    obtain ⟨_, h, e⟩ := h; obtain ⟨_, k, f⟩ := k
    exact ⟨_, (h.mul t.top).add (k.mul (const (F := ⊤) trivial (s.le l))), fun x => by linear_combination Q x * e x + P a * f x⟩

theorem near (h : Poly F P) (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) : ‖P x - P y‖ ≤ ‖x - y‖ :=
  let ⟨_, k, e⟩ := h.divide b; e x ▸ mul_le' le_rfl (k.le a)

theorem le_prod (h : Poly ⊤ P) (k : ∀ a ∈ S, ‖a‖ ≤ 1 ∧ P a = 0) (l : ‖x‖ ≤ 1) : ‖P x‖ ≤ ∏ a ∈ S, ‖x - a‖ := by
  induction S using Finset.cons_induction generalizing P with
  | empty => exact h.le l
  | cons a S n ih =>
    rw [Finset.forall_mem_cons] at k
    obtain ⟨Q, q, e⟩ := h.divide k.1.1
    simp only [k.1.2, sub_zero] at e
    rw [e, Finset.prod_cons, norm_mul]; gcongr
    exact ih q fun b m => (k.2 b m).imp_right (by simp [e, sub_eq_zero, ne_of_mem_of_not_mem m n])

theorem lagrange (k : ∀ a ∈ S, ‖a‖ ≤ 1) (ne : c ≠ 0) {t : ℕ → 𝕂 → 𝕂} (lim : ∀ a ∈ S, Tendsto (t · a) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ Q, Poly ⊤ Q ∧ ∀ a ∈ S, t n a = c * Q a := by
  induction S using Finset.cons_induction generalizing t with
  | empty => exact .of_forall fun _ => ⟨_, id, by simp⟩
  | cons a S new ih =>
    simp only [Finset.forall_mem_cons] at k lim ⊢
    filter_upwards [ih k.2 (t := fun n x => (t n x - t n a) / (x - a)) fun b m => by simpa using ((lim.2 b m).sub lim.1).div_const _,
      (lim.1.div_const c).norm.eventually_le_const (u := 1) (by simp)] with n ⟨Q, q, e⟩ l
    refine ⟨_, (const (F := ⊤) trivial l).add (q.mul (id.sub (const (F := ⊤) trivial k.1))), by field_simp; ring, fun b m => ?_⟩
    rw [mul_add, ← mul_assoc, ← e b m, div_mul_cancel₀ _ (sub_ne_zero.2 (ne_of_mem_of_not_mem m new))]; field_simp; ring

theorem vitali {P : ℕ → 𝕂 → 𝕂} (h : ∀ n, Poly F (P n)) (ne : c ≠ 0) (lt : ‖c‖ < 1) (lim : ∀ a, ‖a‖ ≤ ‖c‖ → Tendsto (P · a) atTop (𝓝 0))
    (l : ‖x‖ < 1) : Tendsto (P · x) atTop (𝓝 0) := by
  classical
  refine (le_total ‖x‖ ‖c‖).elim (lim x) fun le => NormedAddGroup.tendsto_nhds_zero.2 fun r pos => ?_
  obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one pos l
  have inj : Function.Injective fun i : ℕ => c ^ i * c := fun i j e => pow_right_injective₀ (norm_pos_iff.2 ne) lt.ne (by simpa [ne] using congrArg norm e)
  have s : ∀ a ∈ (Finset.range k).map ⟨_, inj⟩, ‖a‖ ≤ ‖c‖ := Finset.forall_mem_map.2 fun i _ => mul_le (pow_le lt.le i) le_rfl
  filter_upwards [lagrange (fun a m => (s a m).trans lt.le) (pow_ne_zero k ne) fun a m => lim a (s a m)] with n ⟨Q, q, e⟩
  refine (le_of_near (y := c ^ k * Q x) ?_ (mul_le' (by rw [norm_pow]; gcongr) (q.le l.le))).trans_lt small
  refine (((h n).top.sub ((const (F := ⊤) trivial (pow_le lt.le k)).mul q)).le_prod (fun a m => ⟨(s a m).trans lt.le, sub_eq_zero.2 (e a m)⟩) l.le).trans ?_
  calc _ ≤ ∏ _a ∈ (Finset.range k).map ⟨_, inj⟩, ‖x‖ := by gcongr with a m; exact sub_le le_rfl ((s a m).trans le)
    _ = _ := by simp

end Poly
end QuaternionForms.Local.Fields
