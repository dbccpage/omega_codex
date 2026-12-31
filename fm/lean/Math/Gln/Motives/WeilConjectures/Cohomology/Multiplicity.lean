import Gln.Motives.WeilConjectures.Classical.PowerSums
import Gln.Motives.WeilConjectures.Cohomology.Triangle

open Filter Multiset

universe u
namespace Weil
variable {K : Type} [Field K] {F : Type u} [Field F] [Finite F]

scoped notation "deg(" x ")" => (Multiplicative.toAdd (Prod.fst x) : ℤ)
scoped notation "𝕋" => ((Multiplicative.ofAdd 1, 1) : Multiplicative ℤ × Units _)

variable (K F) in
@[simps] noncomputable def lefschetz [CharZero K] : Multiplicative ℤ × Kˣ :=
  (.ofAdd 2, .mk0 (Nat.card F) NeZero.out)

noncomputable def tr : Multiset (Multiplicative ℤ × Kˣ) →+ ℕ → K :=
  .mk' (fun M r ↦ (M.map fun x ↦ (-1) ^ deg(x) * x.2.1 ^ r).sum) (by simp [funext_iff])

theorem tr_map_mul {M : Multiset (_ × Kˣ)} {x} (r : ℕ) :
    tr (M.map (x * ·)) r = (-1) ^ deg(x) * x.2 ^ r * tr M r := by
  simp [tr, ← sum_map_mul_left, zpow_add₀, mul_pow, mul_mul_mul_comm]

variable {M M' : Multiset (Multiplicative ℤ × ℂˣ)}

theorem exists_tr_eq {a} (eq : ∃ b, Mult.of M = a + (b + (𝕋 : _ × ℂˣ) • b)) :
    ∃ A ≤ M, a = .of A ∧ tr A = tr M := by
  obtain ⟨b, eq⟩ := eq
  obtain ⟨A, rfl⟩ := Mult.exists_eq_of_le (eq ▸ le_self_add)
  obtain ⟨B, rfl⟩ := Mult.exists_eq_of_le (eq ▸ le_self_add.trans le_add_self)
  obtain rfl : M = A + (B + B.map (𝕋 * ·)) := Mult.of_inj.1 (by simpa)
  exact ⟨A, by simp [tr, zpow_add₀]⟩

theorem tr_eq_sum_count {s : Finset _} (le : M.toFinset ⊆ s) (r : ℕ) :
    tr M r = ∑ y ∈ s, (M.count y * (-1) ^ deg(y) : ℂ) * y.2 ^ r := by
  rw [← Finset.sum_subset le (by simp +contextual)]
  simp [tr, Finset.sum_multiset_map_count, mul_assoc]

variable (F) in
noncomputable def relativeSize : Multiplicative ℤ × ℂˣ →* (ℂ →+* ℂ) → ℝ where
  toFun x ι := ‖ι x.2‖ / √(Nat.card F ^ deg(x))
  map_one' := by simp [funext_iff]
  map_mul' x y := by simp [funext_iff, zpow_add₀, zpow_nonneg, mul_div_mul_comm, Nat.card_pos.ne']

@[simp] theorem relativeSize_lefschetz : relativeSize F (lefschetz ℂ F) = 1 := by
  simp [relativeSize, funext_iff]

theorem norm_eq_of_pure {x} (pure : relativeSize F x = 1) : ‖x.2.1‖ = √(Nat.card F ^ deg(x)) :=
  eq_of_div_eq_one (congrFun pure (.id ℂ))

theorem pure_of_le {x} {d : ℕ} (le : relativeSize F x ≤ 1)
    (dual : relativeSize F (lefschetz ℂ F ^ d / x) ≤ 1) : relativeSize F x = 1 := by
  refine le.antisymm fun ι ↦ (inv_le_one₀ ?_).1 (by simpa using dual ι)
  simp [relativeSize, zpow_pos]

variable (pure : ∀ x ∈ M, relativeSize F x = 1)
include pure

theorem injOn_of_pure : {x | x ∈ M.toFinset}.InjOn (·.2.1) := fun x hx y hy eq ↦
  have size : √(Nat.card F ^ deg(x)) = √(Nat.card F ^ deg(y)) := by grind [norm_eq_of_pure]
  Prod.ext (by simpa [zpow_nonneg, Finite.one_lt_card.ne'] using size) (Units.ext eq)

variable (pure' : ∀ x ∈ M', relativeSize F x = 1)
include pure'

theorem count_eq_of_pure {x} (small : (tr M - tr M') =o[atTop] (√(Nat.card F ^ deg(x)) ^ ·)) :
    M.count x = M'.count x := by
  by_contra ne
  have hx : x ∈ M + M' := by grind [count_eq_zero]
  have pure_sum : ∀ y ∈ M + M', relativeSize F y = 1 := by aesop
  rw [← norm_eq_of_pure (pure_sum x hx)] at small
  exact not_isLittleO_powerSum (b := fun y ↦ (M.count y - M'.count y) * (-1) ^ deg(y))
    (by simp [sub_mul, tr_eq_sum_count (s := M.toFinset ∪ M'.toFinset)]) (injOn_of_pure pure_sum)
    (mem_toFinset.2 hx) (by simp [sub_eq_zero, zpow_ne_zero, ne]) (by simp) small

theorem eq_of_pure (eq : ∀ r, tr M (r + 1) = tr M' (r + 1)) : M = M' := ext' fun _ ↦
  count_eq_of_pure pure pure' (map_add_atTop_eq_nat 1 ▸ by simp [eq, Function.comp_def])

end Weil
