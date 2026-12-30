import Gln.GaussianModel.SteinbergForms.Minors.VerticalCochain
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

noncomputable section
namespace SteinbergForms.Minors
open Finset Polynomial
open ExteriorAlgebra (ι)
open CliffordAlgebra (contractLeft)

variable {I Y A E : Type} [Ring A] [Algebra ℝ A] [AddCommGroup E] [Module ℝ E]

section Closed
variable (D : Module.End ℝ A)

def signed (c : ℝ) : Submodule ℝ A where
  carrier := {x | ∀ b, D (x * b) = D x * b + c • x * D b}
  zero_mem' := by simp
  add_mem' h k b := by simp [add_mul, h b, k b, add_add_add_comm]
  smul_mem' r _ h b := by simp [h b, smul_comm r c]

variable {D} in
theorem mul_mem_signed {a b c x y} (h : x ∈ signed D a) (k : y ∈ signed D b) (e : c = a * b) : x * y ∈ signed D c := fun z => by
  simp [mul_assoc, h _, k _, mul_add, add_mul, add_assoc, e, mul_smul, smul_comm b a]

variable (I) in
def chainMaps : Submodule ℝ (List I → A) where
  carrier := {z | z [] = 0 ∧ ∀ l, D (z l) = delta z l ∧ z l ∈ signed D (-(-1) ^ l.length)}
  zero_mem' := by simp
  add_mem' h k := by simp [h.1, k.1, h.2, k.2, add_mem]
  smul_mem' r _ h := by simp [h.1, h.2, Submodule.smul_mem]

variable {D} in
theorem cup_closed {z w} (h : z ∈ chainMaps I D) (k : w ∈ chainMaps I D) : cup z w ∈ chainMaps I D := by
  have e (l) (z x y : List I → A) (h : ∀ l b, D (z l * b) = x l * b - y l * D b) : D (cup z w l) = cup x w l - cup y (delta w) l := by
    induction l generalizing z x y with
    | nil => simp [cup]
    | cons t l i => simp only [cup, map_add, h, i _ _ _ fun l => h (t :: l), k.2, sub_add_sub_comm]
  refine ⟨rfl, fun l => ⟨?_, cup_mem fun a t b e => mul_mem_signed (h.2 _).2 (k.2 _).2 (by simp [e, pow_add])⟩⟩
  rw [delta_cup _ k.1, h.1, zero_mul, sub_zero]
  exact e _ _ _ _ fun l b => by simp [(h.2 l).2 b, h.2, sub_eq_add_neg]

end Closed

theorem ι_mem_signed (ε : Module.Dual ℝ E) (x : E) : ι ℝ x ∈ signed (A := ExteriorAlgebra ℝ E) (contractLeft ε) (-1) := fun b => by
  simp [CliffordAlgebra.contractLeft_ι_mul, ← Algebra.smul_def, sub_eq_add_neg]

variable (E) in
structure Node where
  u : Bool → ℝ
  du : Bool → E
  q : ℝ[X]

namespace Node

def step : Module.End ℝ (Bool → List (Node E) → ExteriorAlgebra ℝ E) where
  toFun w s
    | [] => 0
    | c :: l => c.u s • w s (c :: l) + ι ℝ ((l.headD c).du s - c.du s) * w s l + (s.toNat : ℝ) • w false (c :: l)
  map_add' _ _ := by funext s l; cases l <;> simp [mul_add]; abel
  map_smul' r _ := by funext s l; cases l <;> simp [smul_comm r]

def value : ℝ[X] →ₗ[ℝ] Bool → List (Node E) → ExteriorAlgebra ℝ E :=
  (LinearMap.applyₗ fun s l => if s = false ∧ l.length = 1 then 1 else 0).comp (aeval step).toLinearMap

theorem value_one (s) (l : List (Node E)) : value 1 s l = if s = false ∧ l.length = 1 then 1 else 0 := by simp [value]

theorem value_X (q) : value (E := E) (X * q) = step (value q) := by simp [value]

@[elab_as_elim] theorem induct {P : ℝ[X] → Prop} (q) (one : P 1) (smul : ∀ (r : ℝ) q, P q → P (r • q)) (add : ∀ p q, P p → P q → P (p + q))
    (mul : ∀ q, P q → P ((X - C 0) * q)) : P q :=
  q.induction_on (fun r => by simpa [smul_eq_C_mul] using smul r 1 one) add fun n r h => by convert mul _ h using 1; simp; ring

@[simp] theorem value_nil (q s) : value (E := E) q s [] = 0 := by
  induction q using induct with
  | one => simp [value_one]
  | mul => rw [C_0, sub_zero, value_X]; rfl
  | _ => simp [*]

theorem value_cons (n : I → Node E) (r q s c l) : value ((X - C r) * q) s ((c :: l).map n) = ((n c).u s - r) • value q s ((c :: l).map n) +
    ι ℝ ((n (l.headD c)).du s - (n c).du s) * value q s (l.map n) + (s.toNat : ℝ) • value q false ((c :: l).map n) := by
  rw [sub_mul, map_sub, value_X, ← smul_eq_C_mul, sub_smul]
  simp only [step, LinearMap.coe_mk, AddHom.coe_mk, map_smul, Pi.sub_apply, Pi.smul_apply, List.map_cons, List.headD_map]; abel

def formula (one : E) : List (Node E) → ExteriorAlgebra ℝ E
  | [] => 0
  | c :: l => value c.q true (c :: l) + ι ℝ one * value ((l.headD c).q - c.q) true l

theorem formula_cons (one : E) (n : I → Node E) (c l) :
    formula one ((c :: l).map n) = value (n c).q true ((c :: l).map n) + ι ℝ one * value ((n (l.headD c)).q - (n c).q) true (l.map n) := by
  simp only [List.map_cons, formula, List.headD_map]

theorem formula_zero (one : E) {l : List (Node E)} (h : ∀ c ∈ l, c.q = 0) : formula one l = 0 := by
  obtain _ | ⟨a, _ | ⟨b, l⟩⟩ := l <;> simp [formula, h]

theorem formula_single (one : E) {c : Node E} {q} (h : c.q = (X - C (c.u false)) * q) : formula one [c] = algebraMap ℝ _ (q.eval (c.u true)) := by
  suffices ∀ s, value ((X - C (c.u false)) * q) s [c] = (s.toNat * q.eval (c.u true)) • 1 by simp [formula, h, this, Algebra.algebraMap_eq_smul_one]
  clear h
  have e (r q s) := value_cons id r q s c []
  simp only [List.map_id, id, value_nil, mul_zero, add_zero] at e
  induction q using induct with
  | one => simp only [e]; simp [value_one]
  | smul r q h => simp [h, mul_smul]
  | add p q h k => simp [mul_add, h, k, add_smul]
  | mul q h => rw [mul_left_comm]; simp only [e 0, h]; simp [mul_smul]

variable {ε : Module.Dual ℝ E} {n : I → Node E}

theorem value_closed (h : ∀ c d s, ε ((n d).du s - (n c).du s) = (n d).u s - (n c).u s) (q s) :
    (fun l => value q s (l.map n)) ∈ chainMaps I (A := ExteriorAlgebra ℝ E) (contractLeft ε) := by
  induction q using induct generalizing s with
  | one =>
    refine ⟨by simp, fun l => ?_⟩
    cases s <;> obtain _ | ⟨a, _ | ⟨b, l⟩⟩ := l <;> simp [value_one, delta_cons, ← Pi.zero_def]
    intro b; simp
  | smul r q h => simpa using! Submodule.smul_mem _ r (h s)
  | add p q h k => simpa using! add_mem (h s) (k s)
  | mul q i =>
    let H : List I → ExteriorAlgebra ℝ E | [c] => (n c).u s • 1 | [c, d] => ι ℝ ((n d).du s - (n c).du s) | _ => 0
    have k : H ∈ chainMaps I (A := ExteriorAlgebra ℝ E) (contractLeft ε) := ⟨rfl, fun
      | [] => by simp [H]
      | [c] => ⟨by simp [H, delta_cons], fun b => by simp [H]⟩
      | [c, d] => ⟨by simp [H, delta_cons, -map_sub, h, Algebra.algebraMap_eq_smul_one, sub_smul], by simpa [H, -map_sub] using ι_mem_signed ε _⟩
      | [_, _, _] | _ :: _ :: _ :: _ :: _ => by simp [H, delta_cons, ← Pi.zero_def]⟩
    convert add_mem (cup_closed k (i s)) (Submodule.smul_mem _ (s.toNat : ℝ) (i false)) using 2 with l
    have z (w : List I → ExteriorAlgebra ℝ E) (l) : cup (fun _ => 0) w l = 0 := by simpa using cup_sub 0 0 w l
    obtain _ | ⟨c, l⟩ := l
    · simp [cup]
    · rw [value_cons]; obtain _ | ⟨d, _ | _⟩ := l <;> simp [cup, H, z]

theorem formula_closed (h : ∀ c d s, ε ((n d).du s - (n c).du s) = (n d).u s - (n c).u s) {one} (o : ε one = 1) :
    (fun l => formula one (l.map n)) ∈ chainMaps I (A := ExteriorAlgebra ℝ E) (contractLeft ε) := by
  have k (q) := (value_closed h q true).2
  let η : List I → ExteriorAlgebra ℝ E | [] => 0 | c :: l => ι ℝ one * value (n c).q true ((c :: l).map n)
  have e : (fun l => formula one (l.map n)) = (fun l => contractLeft ε (η l)) + delta η := funext fun
    | [] => by simp [formula, η]
    | c :: l => by
      have a : η l = ι ℝ one * value (n (l.headD c)).q true (l.map n) := by cases l <;> simp [η]
      have b := map_delta (.mulLeft ℝ (ι ℝ one)) (fun l => value (n c).q true ((c :: l).map n)) l
      simp only [LinearMap.mulLeft_apply] at b
      rw [formula_cons, Pi.add_apply, delta_cons, a]
      simp only [η, CliffordAlgebra.contractLeft_ι_mul, k, o, delta_cons, ← b, map_sub, Pi.sub_apply, mul_sub, one_smul]; abel
  refine ⟨rfl, fun l => ⟨by rw [e]; simp [CliffordAlgebra.contractLeft_contractLeft, map_delta], ?_⟩⟩
  obtain _ | ⟨c, l⟩ := l
  · exact zero_mem _
  · beta_reduce; rw [formula_cons]; exact add_mem (k ..).2 (mul_mem_signed (ι_mem_signed ε one) (k _ l).2 (by simp [pow_succ]))

theorem formula_mem {F : Subalgebra ℝ (Y → ExteriorAlgebra ℝ E)} {one} {du : I → Y → Bool → E} (o : (fun _ => ι ℝ one) ∈ F)
    (h : ∀ c d s, (fun y => ι ℝ (du d y s - du c y s)) ∈ F) (u : I → _) (q : I → _) (l : List I) :
    (fun y => formula one (l.map fun c => ⟨u c, du c y, q c⟩)) ∈ F := by
  have k (p s) (l : List I) : (fun y => value p s (l.map fun c => ⟨u c, du c y, q c⟩)) ∈ F := by
    induction p using induct generalizing s l with
    | one => simp only [value_one, List.length_map]; split; exacts [one_mem F, zero_mem F]
    | smul r q h => simpa using! F.smul_mem (h s l) r
    | add p q h k => simpa using! add_mem (h s l) (k s l)
    | mul q i =>
      obtain _ | ⟨c, l⟩ := l
      · simp [← Pi.zero_def]
      · simp only [value_cons]; exact add_mem (add_mem (F.smul_mem (i ..) _) (mul_mem (h ..) (i ..))) (F.smul_mem (i ..) _)
  obtain _ | ⟨c, l⟩ := l
  · exact zero_mem F
  · simp only [formula_cons]; exact add_mem (k ..) (mul_mem o (k ..))

end Node
end SteinbergForms.Minors
