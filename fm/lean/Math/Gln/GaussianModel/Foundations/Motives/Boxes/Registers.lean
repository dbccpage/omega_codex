import Gln.GaussianModel.Foundations.Motives.Digit.Defs
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Defs

noncomputable section
namespace GaussianFoundations.Motives.Boxes
open Set Function Arithmetic
variable {I A V α β : Type}

structure Register (I A V : Type) where
  digits : Finset I
  read : (I → A) → V
  read_eq (x y) : read x = read y ↔ EqOn x y digits
  surjective : Surjective read

namespace Register
variable (K : Register I A V) {x y : I → A} {f : (I → A) → α} {i : I}

theorem dependsOn : DependsOn K.read K.digits := fun x y h => (K.read_eq x y).2 h

open Classical in
def write (v : V) (x : I → A) : I → A := K.digits.piecewise (surjInv K.surjective v) x

@[simp] theorem read_write (v x) : K.read (K.write v x) = v :=
  (K.dependsOn fun i m => by simp_all [write]).trans (surjInv_eq K.surjective v)

theorem write_apply (v x) (h : i ∉ K.digits) : K.write v x i = x i := by simp [write, h]

theorem ext (h : K.read x = K.read y) (k : ∀ i ∉ K.digits, x i = y i) : x = y := funext fun i => by
  by_cases m : i ∈ K.digits; exacts [(K.read_eq x y).1 h m, k i m]

def Off (f : (I → A) → α) : Prop := ∃ T : Finset I, (∀ i ∈ T, i ∉ K.digits) ∧ DependsOn f T

variable {K}

theorem Off.const (a : α) : K.Off fun _ => a := ⟨∅, by simp, fun _ _ _ => rfl⟩
theorem Off.comp (h : K.Off f) (g : α → β) : K.Off fun x => g (f x) := h.imp fun _ h => ⟨h.1, fun _ _ e => congrArg g (h.2 e)⟩
theorem Off.eq (h : K.Off f) (e : ∀ i ∉ K.digits, x i = y i) : f x = f y := let ⟨_, d, h⟩ := h; h fun i m => e i (d i m)
theorem Off.write (h : K.Off f) (v x) : f (K.write v x) = f x := h.eq fun _ => K.write_apply v x

variable (K) (φ : (I → A) → Equiv.Perm V) (h : K.Off φ)

def gate : Gate I A := by
  classical
  refine ⟨⟨fun x => K.write (φ x (K.read x)) x, fun x => K.write ((φ x).symm (K.read x)) x, fun x => ?_, fun x => ?_⟩, ?_⟩
  iterate 2 exact K.ext (by simp [h.write]) (by simp +contextual [write_apply])
  obtain ⟨T, -, d⟩ := h
  refine ⟨T ∪ K.digits, by simp, fun x i m => K.write_apply _ _ fun n => m (.inr n), fun {x y} e i m => ?_⟩
  simp [write, Finset.piecewise, e m, d fun _ m => e (.inl m), K.dependsOn fun _ m => e (.inr m)]

@[simp] theorem read_gate_apply (x) : K.read ((K.gate φ h).1 x) = φ x (K.read x) := K.read_write ..
theorem gate_apply_of_notMem_digits (x) (m : i ∉ K.digits) : (K.gate φ h).1 x i = x i := K.write_apply _ _ m
theorem Off.gate {K : Register I A V} (k : K.Off f) (φ h x) : f ((K.gate φ h).1 x) = f x := k.write ..

variable (G : Type) [Group G]

def act [MulAction G V] : G →* Gate I A := .mk' (fun g => K.gate (fun _ => MulAction.toPerm g) (.const _)) fun g g' =>
  Subtype.ext <| Equiv.ext fun x => K.ext (by simp [mul_smul]) (by simp +contextual [gate_apply_of_notMem_digits])

variable {G}

@[simp] theorem read_act [MulAction G V] (g : G) (x) : K.read ((K.act G g).1 x) = g • K.read x := K.read_write ..
theorem act_apply [MulAction G V] (g : G) (x) (m : i ∉ K.digits) : (K.act G g).1 x i = x i := K.write_apply _ _ m
theorem Off.act {K : Register I A V} [MulAction G V] (k : K.Off f) (g : G) (x) : f ((K.act G g).1 x) = f x := k.write ..

theorem act_on [MulAction G V] (g : G) : GateOn K.digits (K.act G g).1 := ⟨fun x _ => K.act_apply g x, by simp [← K.read_eq]⟩

theorem act_eq_one [MulAction G V] {g : G} (h : ∀ v : V, g • v = v) : K.act G g = 1 :=
  Subtype.ext <| Equiv.ext fun x => K.ext (by simp [h]) fun _ => K.act_apply g x

variable [AddCommGroup V] (e : (I → A) → V) (h : K.Off e)

def add : Gate I A := K.gate _ (h.comp Equiv.addRight)

@[simp] theorem read_add (x) : K.read ((K.add e h).1 x) = K.read x + e x := K.read_write ..
theorem add_apply (x) (m : i ∉ K.digits) : (K.add e h).1 x i = x i := K.write_apply _ _ m
theorem Off.add {K : Register I A V} (k : K.Off f) (e h x) : f ((K.add e h).1 x) = f x := k.write ..

variable {u : (I → A) → ℕ} (h : K.Off u)

def push : AddChar V (Gate I A) where
  toFun e := K.add _ (h.comp (· • -e))
  map_zero_eq_one' := Subtype.ext <| Equiv.ext fun x => K.ext (by simp) fun _ => K.add_apply _ _ x
  map_add_eq_mul' e e' := Subtype.ext <| Equiv.ext fun x => K.ext (by simp [add_assoc, h.add]) (by simp +contextual [add_apply])

theorem read_push (e x) : K.read ((K.push h e).1 x) = K.read x - u x • e := by simp [push, sub_eq_add_neg]
theorem Off.push {K : Register I A V} (k : K.Off f) (h : K.Off u) (e x) : f ((K.push h e).1 x) = f x := k.write ..

theorem push_inv (e : V) : (K.push h e)⁻¹ = K.add _ (h.comp (· • e)) := by rw [← AddChar.map_neg_eq_inv]; simp [push]

theorem act_mul_push [DistribMulAction G V] (g : G) (e : V) : K.act G g * K.push h e = K.push h (g • e) * K.act G g :=
  Subtype.ext <| Equiv.ext fun x => K.ext (by simp [push, h.act, smul_comm g]) (by simp +contextual [push, add_apply, act_apply])

end Register

inductive Digit | u (k : ℕ) | spare (k : ℕ) | v (wide : Bool) (a k : ℕ)
deriving DecidableEq, Countable

instance : Infinite Digit := .of_injective .u fun _ _ => Digit.u.inj

def block (s : ℕ) (b : Bool) (j n : ℕ) : Finset Digit := (Finset.range s ×ˢ Finset.Ico j n).image fun p => .v b p.1 p.2

theorem mem_block {s b j n i} : i ∈ block s b j n ↔ ∃ a < s, ∃ k, j ≤ k ∧ k < n ∧ i = .v b a k := by simp [block]; grind
@[simp] theorem v_mem_block {s b c j n a k} : .v c a k ∈ block s b j n ↔ c = b ∧ a < s ∧ j ≤ k ∧ k < n := by simp [mem_block]; grind
@[simp] theorem u_mem_block {s b j n k} : .u k ∉ block s b j n := by simp [mem_block]
@[simp] theorem spare_mem_block {s b j n k} : .spare k ∉ block s b j n := by simp [mem_block]

@[simp] theorem card_block (s b j n) : (block s b j n).card = s * (n - j) := by
  rw [block, Finset.card_image_of_injective _ fun _ _ _ => by grind]; simp

theorem eqOn_block {s b j n} {x y : Digit → A} : EqOn x y (block s b j n) ↔ ∀ (a : Fin s) k, j ≤ k → k < n → x (.v b a k) = y (.v b a k) := by
  simp [EqOn, mem_block, Fin.forall_iff]; grind

variable {ℓ r : ℕ} [hℓ : Fact ℓ.Prime]

theorem numeral_lt (d : ℕ → Fin ℓ) (j) : numeral d j < ℓ ^ j := by
  induction j with
  | zero => simp [numeral]
  | succ j ih => rw [numeral, pow_succ']; nlinarith [(d j).2]

theorem numeral_inj {d e : ℕ → Fin ℓ} {j} : numeral d j = numeral e j ↔ ∀ k < j, d k = e k := by
  simpa [Nat.ModEq, Nat.mod_eq_of_lt, numeral_lt] using numeral_modEq d e 0 j

theorem exists_numeral {j n : ℕ} (h : n < ℓ ^ j) : ∃ d : ℕ → Fin ℓ, numeral d j = n := by
  induction j generalizing n with
  | zero => simp_all [numeral]
  | succ j ih =>
    obtain ⟨d, e⟩ := ih (Nat.div_lt_of_lt_mul (pow_succ' ℓ j ▸ h))
    refine ⟨update d j (.ofNat ℓ n), ?_⟩
    rw [numeral, (numeral_inj (e := d)).2 fun k l => by simp [l.ne], e]; simp [Nat.div_add_mod]

variable (ℓ) in
def control (κ : ℕ) : Control ℓ Digit where
  digits := (Finset.range κ).image .u
  u x := numeral (fun k => x (.u k)) κ
  u_lt x := by simpa [Finset.card_image_of_injective _ fun _ _ => Digit.u.inj] using numeral_lt _ κ
  u_eq x y := by simp [numeral_inj, EqOn]

@[simp] theorem mem_control {κ i} : i ∈ (control ℓ κ).digits ↔ ∃ k < κ, .u k = i := by simp [control]
@[simp] theorem card_control (κ) : (control ℓ κ).digits.card = κ := by simp [control, Finset.card_image_of_injective _ fun _ _ => Digit.u.inj]

def coefs (S : System ℓ r) (N : ℕ) (b : Bool) (j : ℕ) : Register Digit (Fin ℓ) (S.V N j) where
  digits := block (S.rank N) b 0 j
  read x := ⟨S.ofDigits N j fun a k => x (.v b a k), S.ofDigits_mem ..⟩
  read_eq x y := by simp [S.ofDigits_inj, eqOn_block]
  surjective v := by
    obtain ⟨d, e⟩ := S.exists_ofDigits v.2
    exact ⟨fun | .v _ a k => if h : a < S.rank N then d ⟨a, h⟩ k else 0 | _ => 0, Subtype.ext (by simpa using e)⟩

variable {S : System ℓ r} {N j n κ : ℕ} {b : Bool}

@[simp] theorem coefs_digits : (coefs S N b j).digits = block (S.rank N) b 0 j := rfl
theorem coefs_read (x) : ((coefs S N b j).read x).1 = S.ofDigits N j fun a k => x (.v b a k) := rfl

theorem read_sub_mem {x y} : ((coefs S N b n).read x).1 - ((coefs S N b n).read y).1 ∈ S.V N j ↔ EqOn x y (block (S.rank N) b j n) := by
  simp [coefs_read, S.ofDigits_sub_mem, eqOn_block]

theorem off_control : (coefs S N b j).Off (control ℓ κ).u := ⟨(control ℓ κ).digits, by simp, fun x y => ((control ℓ κ).u_eq x y).2⟩

variable (S N j) in
def level (c : ℤ) : S.V N j := ⟨_, S.term_mem N.zero_le c j⟩

@[simp] theorem value_level (σ) (c : ℤ) : value σ (level S N j c).1 = (c / ℓ ^ j : ℝ) := S.value_term_zero ..

end GaussianFoundations.Motives.Boxes
