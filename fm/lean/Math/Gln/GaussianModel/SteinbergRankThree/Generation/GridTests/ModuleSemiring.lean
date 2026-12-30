import Mathlib.Algebra.Order.Kleene
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.Tactic

namespace SteinbergRankThree.CoordinateGeneration.Patch

variable {Q : Type*} [IdemCommSemiring Q]

variable (Q) in
structure Modulus where
  (A Z : Q)
  one_le : 1 ≤ A
  mul_le : A * A ≤ A
  null : A * Z ≤ Z

def Modulus.ring (μ : Modulus Q) : Subsemiring Q where
  carrier := {a | a * μ.Z ≤ μ.Z}
  one_mem' := (one_mul _).le
  zero_mem' := by simp
  add_mem' a b := (add_mul ..).trans_le (add_le a b)
  mul_mem' a b := (mul_assoc ..).trans_le ((mul_le_mul' le_rfl b).trans a)

def Mod (μ : Modulus Q) : Type _ := μ.ring

variable {μ : Modulus Q}

instance : CommSemiring (Mod μ) := inferInstanceAs (CommSemiring μ.ring)

def Mod.val : Mod μ →+* Q := μ.ring.subtype

instance : Preorder (Mod μ) where
  le a b := a.val ≤ μ.A * b.val + μ.Z
  le_refl a := (le_mul_of_one_le_left' μ.one_le).trans le_self_add
  le_trans a b c h k := h.trans <| add_le (by grw [k, mul_add, ← mul_assoc, μ.mul_le, μ.null]) le_add_self

namespace Mod
variable {a b c l m : Mod μ} {N : ℕ}

theorem le_def : a ≤ b ↔ a.val ≤ μ.A * b.val + μ.Z := .rfl
theorem of_le_add (h : a.val ≤ b.val + μ.Z) : a ≤ b := h.trans (add_le_add (le_mul_of_one_le_left' μ.one_le) le_rfl)
theorem of_le (h : a.val ≤ b.val) : a ≤ b := of_le_add (h.trans le_self_add)
theorem exists_val {a : Q} (h : a * μ.Z ≤ μ.Z) : ∃ b : Mod μ, b.val = a := ⟨⟨a, h⟩, rfl⟩

instance : MulLeftMono (Mod μ) := ⟨fun c a b h => by
  have k : c.val * μ.Z ≤ μ.Z := c.2
  grw [le_def, map_mul, map_mul, le_def.1 h, mul_add, k, mul_left_comm]⟩

protected theorem add_le (h : a ≤ c) (k : b ≤ c) : a + b ≤ c := add_le (le_def.1 h) k
theorem le_left : a ≤ a + b := of_le le_self_add
theorem le_right : b ≤ a + b := of_le le_add_self
protected theorem zero_le : 0 ≤ a := of_le zero_le

instance : AddLeftMono (Mod μ) := ⟨fun _ _ _ h => Mod.add_le le_left (le_trans h le_right)⟩

theorem add_pow_le (a b : Mod μ) : ∀ i j, (a + b) ^ (i + j) ≤ a ^ i * (a + b) ^ j + b ^ j * (a + b) ^ i
  | 0, j => by simpa using le_left
  | i + 1, 0 => by simpa using le_right
  | i + 1, j + 1 => by
    calc _ = a * (a + b) ^ (i + (j + 1)) + b * (a + b) ^ (i + 1 + j) := by ring
      _ ≤ _ := by
        grw [add_pow_le a b i (j + 1), add_pow_le a b (i + 1) j]
        refine Mod.add_le ((le_left (b := b ^ (j + 2) * (a + b) ^ i)).trans_eq ?_) ((le_left (b := a ^ (i + 2) * (a + b) ^ j)).trans_eq ?_) <;> ring

theorem add_pow_le_of_null (h : b ^ N ≤ 0) (d) : (a + b) ^ (d + N) ≤ a ^ d * (a + b) ^ N := by grw [add_pow_le, h]; simp

theorem iterate (n : l ^ N ≤ 0) (h : a ≤ b + l * a) (k : l ≤ 1) : a ≤ b := by
  have (i : ℕ) : a ≤ b + l ^ i * a := by
    induction i with
    | zero => simpa using le_right
    | succ i ih => exact h.trans (Mod.add_le le_left <| (mul_le_mul' le_rfl ih).trans <| by
        rw [mul_add, pow_succ', mul_assoc]; exact add_le_add (mul_le_of_le_one_left' k) le_rfl)
  exact (this N).trans (by grw [n]; simp)

def JetModuleInequalities (l m V U S S' : Mod μ) (a c e N : ℕ) : Prop :=
  ∃ F, l ^ c * m ^ N * (U * S') ≤ F ∧ l ^ a * F ≤ U * S ∧ l ^ a * V ^ e * F ≤ S + l ^ (a + 1) * m ^ e * F

theorem jetModuleInequalities_of_le {U E T τ 𝔫 𝔬 D Aff I S S' V : Mod μ} {a c e k r n : ℕ} (l1 : l ≤ 1) (l0 : l ^ n ≤ 0) (m1 : m ≤ 1)
    (U1 : 1 ≤ U) (UU : U * U ≤ U) (E1 : 1 ≤ E) (EE : E * E ≤ E) (A1 : 1 ≤ Aff) (T0 : T ^ N ≤ 0) (τT : τ ≤ T)
    (h𝔫 : 𝔫 ≤ U * (m + τ)) (h𝔫' : m + τ ≤ U * 𝔫) (h𝔬 : 𝔬 ≤ U * (1 + T)) (h𝔬' : 1 + T ≤ U * 𝔬) (hD : D ≤ U * 𝔫)
    (hr : l ^ r * 𝔬 ≤ U * Aff) (ra : r * N ≤ a) (ek : e + N ≤ k) (taylor : I ≤ U * (1 + T) ^ N) (bound : l ^ c * S' ≤ E * I)
    (imitate : ∀ d ≤ k, E * (D ^ d * Aff ^ k) ≤ S + E * (l ^ (a + 1) * D ^ d * I))
    (lagrange : l ^ a * V ^ e * U * (𝔫 * 𝔬) ^ N ≤ ((m + D) * Aff) ^ (e + N) + l ^ (a + 1) * U * (𝔫 * 𝔬) ^ (e + N)) :
    JetModuleInequalities l m V U S S' a c e N := by
  have T1 : 1 ≤ 1 + T := le_left
  have TN (d) : (1 + T) ^ d ≤ (1 + T) ^ N := (pow_le_pow_right' T1 (Nat.le_add_right d N)).trans (by simpa using add_pow_le_of_null (a := 1) T0 d)
  have pow {W : Mod μ} (h : 1 ≤ W) (k : W * W ≤ W) (d : ℕ) : W ^ d ≤ W := by
    induction d with
    | zero => simpa
    | succ d ih => grw [pow_succ, ih, k]
  obtain ⟨O, hO⟩ : ∃ O, O = U * E * (1 + T) ^ N := ⟨_, rfl⟩
  have OO : O * O ≤ O := calc
    _ = U * U * (E * E) * (1 + T) ^ (N + N) := by rw [hO]; ring
    _ ≤ _ := by grw [UU, EE, TN, hO]
  have TO (d) : U * (1 + T) ^ d ≤ O := by grw [TN, hO, ← E1, mul_one]
  have UO : U ≤ O := by simpa using TO 0
  have EO : E ≤ O := by grw [hO, ← U1, ← TN 0]; simp
  have Op := pow (U1.trans UO) OO
  have IO := taylor.trans (TO N)
  have 𝔬O : 𝔬 ≤ O := h𝔬.trans (by simpa using TO 1)
  have im (i) : ∀ d, i + d ≤ k → E * (m + D) ^ i * D ^ d * Aff ^ k ≤ S + l ^ (a + 1) * (m + D) ^ i * D ^ d * O := by
    induction i with
    | zero => intro d h; simp only [pow_zero, mul_one]; grw [mul_assoc, imitate d (by omega), mul_left_comm E, EO, IO, OO]
    | succ i ih =>
      intro d h
      calc _ = m * (E * (m + D) ^ i * D ^ d * Aff ^ k) + E * (m + D) ^ i * D ^ (d + 1) * Aff ^ k := by ring
        _ ≤ m * S + S + l ^ (a + 1) * (m + D) ^ (i + 1) * D ^ d * O := by
          grw [ih d (by omega), ih (d + 1) (by omega)]; exact le_of_eq (by ring)
        _ ≤ _ := add_le_add (Mod.add_le (mul_le_of_le_one_left' m1) le_rfl) le_rfl
  refine ⟨O * (m + τ) ^ N, ?_, ?_, ?_⟩
  · calc _ = U * (l ^ c * S') * m ^ N := by ring
      _ ≤ _ := by grw [bound, UO, EO, IO, OO, OO, ← le_left (a := m)]
  · have : m + τ ≤ O := by grw [m1, τT, ← TO 1, ← U1]; simp
    grw [this, Op, OO]
    refine iterate l0 ?_ l1
    calc _ ≤ l ^ (r * N) * (U * E * (U * 𝔬) ^ N) := by grw [hO, h𝔬', pow_le_pow_right_of_le_one' l1 ra]
      _ = U * E * (U * (l ^ r * 𝔬)) ^ N := by ring
      _ ≤ U ^ (2 * N + 1) * (E * Aff ^ N) := by grw [hr]; exact le_of_eq (by ring)
      _ ≤ U * (S + l ^ (a + 1) * O) := by
        grw [pow U1 UU, pow_le_pow_right' A1 (by omega : N ≤ k)]; exact mul_le_mul' le_rfl (by simpa using im 0 0)
      _ = U * S + l * (l ^ a * (U * O)) := by ring
      _ ≤ _ := by grw [(mul_le_mul' UO le_rfl).trans OO]
  · calc _ ≤ l ^ a * V ^ e * (U * E * (U * 𝔬) ^ N * (U * 𝔫) ^ N) := by grw [hO, h𝔬', h𝔫']
      _ = E * (l ^ a * V ^ e * U ^ (2 * N + 1) * (𝔫 * 𝔬) ^ N) := by ring
      _ ≤ E * (m + D) ^ (e + N) * D ^ 0 * Aff ^ (e + N) + l ^ (a + 1) * E * U * (𝔫 * 𝔬) ^ (e + N) := by
        grw [pow U1 UU, lagrange, mul_pow (m + D)]; exact le_of_eq (by ring)
      _ ≤ S + l ^ (a + 1) * (O ^ (2 * (e + N) + 1) + O ^ (2 * (e + N) + 2)) * (m + τ) ^ (e + N) := by
        have : m + D ≤ U * 𝔫 := Mod.add_le (le_left.trans h𝔫') hD
        grw [pow_le_pow_right' A1 ek, im (e + N) 0 ek, this, h𝔫, 𝔬O, UO, EO]; generalize m + τ = w; exact le_of_eq (by ring)
      _ ≤ _ := by grw [Mod.add_le (Op _) (Op _), add_pow_le_of_null ((pow_le_pow_left' τT N).trans T0)]; exact le_of_eq (by ring)

theorem mul_le_add_of_two_tests {V U S S' : Fin 2 → Mod μ} {a c e n : ℕ} (l1 : l ≤ 1) (l0 : l ^ n ≤ 0) (m1 : m ≤ 1) (mV : m ≤ V 0 + V 1) (Vm : ∀ k, V k ≤ m)
    (h : ∀ k, JetModuleInequalities l m (V k) (U k) (S k) (S' k) a c e N) :
    l ^ (2 * (a + c)) * m ^ (2 * (e + N)) * (U 0 * S' 0 * (U 1 * S' 1)) ≤ S 0 * (U 1 * S 1) + U 0 * S 0 * S 1 := by
  choose F h1 h2 h3 using h
  have key (i k) : m ^ e * (l ^ a * V i ^ e * F i) * (l ^ a * F k) ≤ S i * (U k * S k) + l * (l ^ (2 * a) * m ^ (e + e) * (F i * F k)) := by
    grw [h3, mul_add, add_mul]
    exact add_le_add (by grw [h2, m1]; simp) (le_of_eq (by ring))
  calc _ = l ^ (2 * a) * m ^ (e + e) * (l ^ c * m ^ N * (U 0 * S' 0) * (l ^ c * m ^ N * (U 1 * S' 1))) := by ring
    _ ≤ l ^ (2 * a) * m ^ (e + e) * (F 0 * F 1) := by grw [h1 0, h1 1]
    _ ≤ _ := iterate l0 ?_ l1
  have : m ^ (e + e) ≤ V 0 ^ e * m ^ e + V 1 ^ e * m ^ e := (pow_le_pow_left' mV _).trans (by grw [add_pow_le, Mod.add_le (Vm 0) (Vm 1)])
  calc _ ≤ m ^ e * (l ^ a * V 0 ^ e * F 0) * (l ^ a * F 1) + m ^ e * (l ^ a * V 1 ^ e * F 1) * (l ^ a * F 0) := by
        grw [this]; exact le_of_eq (by ring)
    _ ≤ _ := by
      grw [key 0 1, key 1 0, mul_comm (F 1), mul_comm (S 1)]
      exact Mod.add_le (add_le_add le_left le_rfl) (add_le_add le_right le_rfl)

end Mod
end SteinbergRankThree.CoordinateGeneration.Patch
