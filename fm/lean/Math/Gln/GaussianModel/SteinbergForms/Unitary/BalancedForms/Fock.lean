import Gln.GaussianModel.SteinbergForms.Unitary.BalancedForms.FlatSections
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace SteinbergForms.Unitary.Flow

variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]

variable (n E) in
structure FockOperators where
  q : ℝ
  (e N M : ZMod n → Module.End ℝ E)
  one_lt : 1 < q
  idem (k x) : e k (e k x) = e k x
  comm {k l} : k ≠ l + 1 → l ≠ k + 1 → ∀ x, e k (e l x) = e l (e k x)
  braid (k x) : (q + 1) ^ 2 • (e k (e (k + 1) (e k x)) - e (k + 1) (e k (e (k + 1) x))) = q • (e k x - e (k + 1) x)
  inner : ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ x ≠ 0, 0 < B x x) ∧ ∀ k x y, B (e k x) y = B x (e k y)
  free {x} : (∀ k, e k x = x) → x = 0
  Ne (j k x) : N j (e k x) = e k (N j x)
  eM (k j x) : e k (M j x) = M j (e k x)
  NN (i j) : N i * N j = N j * N i
  N_sq (j) : N j * N j = N j
  NM (i j x) : N i (M j x) = M j (if i = j then x - N i x else N i x)
  MM {i j} : i ≠ j → ∀ x, M i (M j x) = -M j (M i x)
  M_sq (j x) : M j (M j x) = x

namespace FockOperators
variable (F : FockOperators n E) {k l : ZMod n} {b c : Bool} {x y : E}

theorem pos : 0 < F.q := one_pos.trans F.one_lt

theorem M_inj : F.M k x = F.M k y ↔ x = y := (Function.Involutive.injective (F.M_sq k)).eq_iff

theorem M_eq_zero : F.M k x = 0 ↔ x = 0 := by simpa using F.M_inj (k := k) (x := x) (y := 0)

def t (c : Bool) (k : ZMod n) : Module.End ℝ E := (if c then F.q⁻¹ else -1) • ((F.q + 1) • F.e k - (if c then 1 else F.q) • 1)

theorem t_val : F.t c k x = (if c then F.q⁻¹ else -1) • ((F.q + 1) • F.e k x - (if c then 1 else F.q) • x) := rfl

def U (c : Bool) (k : ZMod n) : Module.End ℝ E := F.M (k - 1) * F.M k * F.t c k

theorem U_val : F.U c k x = F.M (k - 1) (F.M k (F.t c k x)) := rfl

def K (c : Bool) (k : ZMod n) : Submodule ℝ E := (F.e k).eigenspace (!c).toNat

theorem mem_K : x ∈ F.K c k ↔ F.e k x = ((!c).toNat : ℝ) • x := Module.End.mem_eigenspace_iff

theorem M_mem : F.M l x ∈ F.K c k ↔ x ∈ F.K c k := by rw [mem_K, eM, ← map_smul, M_inj, mem_K]

theorem tM : F.t c k (F.M l x) = F.M l (F.t c k x) := by simp only [t_val, eM, map_smul, map_sub]

theorem t_not : F.t (!c) k (F.t c k x) = -x := by
  have := F.pos
  cases c <;> simp only [t_val, map_smul, map_sub, idem, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> match_scalars <;> field_simp <;> ring

theorem t_inj : F.t c k x = F.t c k y ↔ x = y := ⟨fun h => by simpa [t_not] using congrArg (F.t (!c) k) h, congrArg _⟩

theorem exists_size (s : Finset (ZMod n)) : ∃ Q : E → ℝ, (∀ x, Q (-x) = Q x) ∧ (∀ j ∈ s, ∀ x, Q (F.M j x) = Q x) ∧
    ∀ k x, Q (F.t true k x) ≤ Q x ∧ (Q x ≤ Q (F.t true k x) → F.e k x = x) := by
  induction s using Finset.induction with
  | empty =>
    obtain ⟨B, pos, adj⟩ := F.inner
    refine ⟨fun x => B x x, by simp, by simp, fun k x => ?_⟩
    have := F.pos
    have e : B (F.t true k x) (F.t true k x) = B x x - (1 - F.q⁻¹ ^ 2) * B (F.e k x - x) (F.e k x - x) := by simp [t_val, adj, idem]; field_simp; ring
    simp only [e]
    by_cases h : F.e k x = x
    · simp [h]
    have := mul_pos (sub_pos.2 (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ F.one_lt) two_ne_zero)) (pos _ (sub_ne_zero.2 h))
    exact ⟨by linarith, fun _ => by linarith⟩
  | insert i s _ h =>
    obtain ⟨Q, neg, fix, le⟩ := h
    refine ⟨fun x => Q x + Q (F.M i x), by simp [neg], fun j m x => ?_, fun k x => ?_⟩
    · obtain rfl | m := Finset.mem_insert.1 m
      · simp [M_sq, add_comm]
      · simp only [F.MM (show i ≠ j by grind), neg, fix j m]
    have := (le k (F.M i x)).1; rw [tM] at this
    exact ⟨add_le_add (le k x).1 this, fun _ => (le k x).2 (by linarith)⟩

theorem M_four [Nontrivial (ZMod n)] : F.M (k - 1) (F.M k (F.M (k - 1) (F.M k x))) = -x := by simp [F.MM (show k - 1 ≠ k by simp).symm, M_sq]

theorem hops [NeZero n] [Nontrivial (ZMod n)] : Hops F.U F.K where
  inv c k x := by simp [U_val, tM, t_not, M_four]
  comm {k l} c b x u v w := by
    have : F.t c k (F.t b l x) = F.t b l (F.t c k x) := by simp only [t_val, map_smul, map_sub, F.comm v w]; module
    simp only [U_val, tM, this, map_neg, neg_neg, F.MM u, F.MM (show k - 1 ≠ l by grind), F.MM (show k ≠ l - 1 by grind), F.MM (show k - 1 ≠ l - 1 by simpa)]
  far u v m := by
    rw [U_val, M_mem, M_mem]; rw [mem_K] at m ⊢
    simp only [t_val, map_smul, map_sub, F.comm u v, m]; module
  braid {k c b x} := by
    have : F.e (k + 1) (F.t b k (F.t b (k + 1) x)) = F.t b k (F.t b (k + 1) (F.e k x)) := by
      simp only [t_val, map_smul, map_sub, idem]
      generalize (if b then F.q⁻¹ else -1) = a
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linear_combination (norm := module) (-a ^ 2) • F.braid k x
    simp only [U_val, tM, M_mem]; rw [mem_K, this, ← map_smul, ← map_smul, t_inj, t_inj, mem_K]
  size := let ⟨Q, _, fix, le⟩ := F.exists_size .univ; ⟨Q, by simpa [U_val, fix, mem_K] using le⟩
  still {k l x} m := by
    have : F.t true k x = x := by simp [t_val, F.mem_K.1 m, add_smul, F.pos.ne']
    rw [U_val, M_mem, M_mem, this]
  free h := F.free (by simpa [mem_K] using h)

def wall (k : ZMod n) : Module.End ℝ E := (F.q + 1) • (F.e k - 1) + F.q • F.N k + F.N (k - 1) +
  (F.q • (F.N k * (1 - F.N (k - 1))) - F.N (k - 1) * (1 - F.N k)) * (F.M (k - 1) * F.M k)

def toggle (k : ZMod n) (S : ZMod n → Bool) (j : ZMod n) : Bool := if j = k - 1 ∨ j = k then !S j else S j

theorem toggle_toggle (k : ZMod n) : (toggle k).Involutive := fun S => funext fun j => by unfold toggle; split <;> simp

variable [NeZero n] {S T : ZMod n → Bool}

open scoped IsMulCommutative in
theorem exists_part : ∃ p : (ZMod n → Bool) → Module.End ℝ E, ∑ S, p S = 1 ∧ ∀ S j, F.N j * p S = ((S j).toNat : ℝ) • p S ∧ p S * F.N j = ((S j).toNat : ℝ) • p S := by
  have := Algebra.isMulCommutative_adjoin ℝ (s := .range F.N) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; intros; exact F.NN i j)
  let N (j) : Algebra.adjoin ℝ (.range F.N) := ⟨F.N j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have key {A : Type} [CommRing A] [Algebra ℝ A] (N : ZMod n → A) (sq : ∀ j, N j * N j = N j) :
      ∃ p : (ZMod n → Bool) → A, ∑ S, p S = 1 ∧ ∀ S j, N j * p S = ((S j).toNat : ℝ) • p S := by
    refine ⟨fun S => ∏ j, if S j then N j else 1 - N j, (Fintype.prod_sum fun j (c : Bool) => if c then N j else 1 - N j).symm.trans (by simp), fun S j => ?_⟩
    beta_reduce; rw [Fintype.prod_eq_mul_prod_compl j, ← mul_assoc]; cases S j <;> simp [mul_sub, sq]
  obtain ⟨p, sum, e⟩ := key N fun j => Subtype.ext (F.N_sq j)
  exact ⟨fun S => p S, by simpa using congrArg Subtype.val sum, fun S j => ⟨congrArg Subtype.val (e S j), congrArg Subtype.val ((mul_comm _ _).trans (e S j))⟩⟩

def part : (ZMod n → Bool) → Module.End ℝ E := F.exists_part.choose

theorem sum_part (x) : ∑ S, F.part S x = x := (LinearMap.sum_apply ..).symm.trans (LinearMap.congr_fun F.exists_part.choose_spec.1 x)

theorem N_part : F.N k (F.part S x) = ((S k).toNat : ℝ) • F.part S x := congr($((F.exists_part.choose_spec.2 S k).1) x)

theorem part_N : F.part S (F.N k x) = ((S k).toNat : ℝ) • F.part S x := congr($((F.exists_part.choose_spec.2 S k).2) x)

theorem part_ext : x = y ↔ ∀ S, F.part S x = F.part S y := ⟨by simp +contextual, fun h => by simpa only [sum_part] using Fintype.sum_congr _ _ h⟩

theorem part_eq (h : ∀ j, F.N j x = ((T j).toNat : ℝ) • x) : F.part S x = if S = T then x else 0 := by
  have zero (S) (ne : S ≠ T) : F.part S x = 0 := by
    obtain ⟨j, ne⟩ := Function.ne_iff.1 ne
    have := congrArg (F.part S) (h j)
    rw [part_N, map_smul] at this; revert ne this; cases S j <;> cases T j <;> simp [eq_comm]
  split
  · subst T; rw [← Fintype.sum_eq_single S zero, sum_part]
  · exact zero S ‹_›

theorem part_part : F.part S (F.part T x) = if S = T then F.part T x else 0 := F.part_eq fun _ => F.N_part

theorem part_map {A : Module.End ℝ E} {σ : (ZMod n → Bool) → ZMod n → Bool} (i : σ.Involutive)
    (h : ∀ T j, F.N j (A (F.part T x)) = ((σ T j).toNat : ℝ) • A (F.part T x)) : F.part S (A x) = A (F.part (σ S) x) := by
  conv_lhs => rw [← F.sum_part x]
  simp [fun T => F.part_eq (S := S) (h T), ← i.eq_iff]

theorem part_e : F.part S (F.e k x) = F.e k (F.part S x) := F.part_map (σ := id) (fun _ => rfl) (by simp [F.Ne, N_part])

variable [Nontrivial (ZMod n)]

theorem part_M : F.part S (F.M (k - 1) (F.M k x)) = F.M (k - 1) (F.M k (F.part (toggle k S) x)) :=
  F.part_map (A := F.M (k - 1) * F.M k) (toggle_toggle k) fun T j => by
    have : k - 1 ≠ k := by simp
    simp only [Module.End.mul_apply, NM, N_part, toggle]
    cases T j <;> split_ifs <;> simp <;> grind

theorem part_U : F.part (toggle k S) (F.U c k x) = F.U c k (F.part S x) := by
  rw [U_val, part_M, toggle_toggle, U_val]; simp only [t_val, map_smul, map_sub, part_e]

def Meets (k : ZMod n) (f : (ZMod n → Bool) → E) : Prop := ∀ S, if S (k - 1) = S k then f S ∈ F.K (S k) k else f (toggle k S) = F.U (S k) k (f S)

theorem wall_eq_zero : F.wall k x = 0 ↔ F.Meets k (F.part · x) := F.part_ext.trans <| forall_congr' fun S => by
  have := F.pos
  have e : F.part S (F.wall k x) = if S (k - 1) = S k then (F.q + 1) • (F.e k (F.part S x) - ((!S k).toNat : ℝ) • F.part S x) else
      (if S k then F.q else -1) • F.M (k - 1) (F.M k (F.part (toggle k S) x - F.U (S k) k (F.part S x))) := by
    simp only [wall, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply,
      map_add, map_sub, map_smul, part_N, part_e, part_M, U_val, M_four]
    cases S k <;> cases S (k - 1) <;> simp [t_val] <;> match_scalars <;> field_simp <;> ring
  rw [e, map_zero]; split
  · rw [smul_eq_zero_iff_right (by positivity), sub_eq_zero, mem_K]
  · rw [smul_eq_zero_iff_right (by grind), M_eq_zero, M_eq_zero, sub_eq_zero]

theorem Meets.part {F : FockOperators n E} {f} (h : F.Meets k f) : F.Meets k fun S => F.part S (f S) := fun S => by
  have := h S
  split_ifs at this ⊢
  · rw [mem_K, ← part_e, F.mem_K.1 this, map_smul]
  · simp only [this, part_U]

end FockOperators
end SteinbergForms.Unitary.Flow
