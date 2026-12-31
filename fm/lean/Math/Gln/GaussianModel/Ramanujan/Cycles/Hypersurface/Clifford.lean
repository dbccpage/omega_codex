import Gln.GaussianModel.Ramanujan.Variety.Koszul.Complex

namespace RamanujanBound.Hyper
open Finset Koszul
variable {R σ M : Type*} [CommRing R] [LinearOrder σ] [AddCommGroup M] [Module R M] (i j : σ) (c : Finset σ → M) {n : ℕ}

variable (R) in
@[simps] def up : Module.End R (Finset σ → M) where
  toFun c T := if i ∈ T then Koszul.sign i T • c (T.erase i) else 0
  map_add' _ _ := by ext T; by_cases i ∈ T <;> simp [*]
  map_smul' a _ := by ext; simp [smul_comm a]

variable (R) in
@[simps] def down : Module.End R (Finset σ → M) where
  toFun c T := if i ∈ T then 0 else Koszul.sign i T • c (insert i T)
  map_add' _ _ := by ext T; by_cases i ∈ T <;> simp [*]
  map_smul' a _ := by ext; simp [smul_comm a]

theorem up_self : up R i (up R i c) = 0 := by ext; simp
theorem down_self : down R i (down R i c) = 0 := by ext; simp

theorem up_up : up R i (up R j c) + up R j (up R i c) = 0 := by
  obtain rfl | n := eq_or_ne i j
  · simp [up_self]
  ext T
  by_cases a : i ∈ T <;> by_cases b : j ∈ T <;> obtain l | l := n.lt_or_gt <;>
    simp [a, b, n, n.symm, sign_erase, l, l.not_gt, erase_right_comm (a := j), smul_comm (Koszul.sign j T)]

theorem down_down : down R i (down R j c) + down R j (down R i c) = 0 := by
  obtain rfl | n := eq_or_ne i j
  · simp [down_self]
  ext T
  by_cases a : i ∈ T <;> by_cases b : j ∈ T <;> obtain l | l := n.lt_or_gt <;>
    simp [a, b, n, n.symm, sign_insert, l, l.not_gt, insert_comm j, smul_comm (Koszul.sign j T)]

theorem up_down : up R i (down R j c) + down R j (up R i c) = if i = j then c else 0 := by
  ext T
  obtain rfl | n := eq_or_ne i j
  · by_cases a : i ∈ T <;> simp [a, sign_erase, sign_insert, smul_smul, Koszul.sign_mul_self]
  by_cases a : i ∈ T <;> by_cases b : j ∈ T <;> obtain l | l := n.lt_or_gt <;>
    simp [a, b, n, n.symm, sign_insert, sign_erase, l, l.not_gt, erase_insert_of_ne n.symm, smul_comm (Koszul.sign j T)]

variable (R σ M n) in
def power : Submodule R (Finset σ → M) where
  carrier := {c | ∀ T, #T ≠ n → c T = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual

section
variable {c}
theorem up_mem (h : c ∈ power R σ M n) : up R i c ∈ power R σ M (n + 1) := fun T e => by
  rw [up_apply, ite_eq_right_iff]; intro m; rw [h _ (by have := card_erase_add_one m; omega), smul_zero]

theorem down_mem (h : c ∈ power R σ M (n + 1)) : down R i c ∈ power R σ M n := fun T e => by
  rw [down_apply, ite_eq_left_iff]; intro m; rw [h _ (by simp [*]), smul_zero]

theorem down_eq_zero (h : c ∈ power R σ M 0) : down R i c = 0 := by ext T; simp [h (insert i T) (by simp)]
end

variable [Fintype σ] (w t : σ → R)

def wedge : Module.End R (Finset σ → M) := ∑ i, t i • up R i
def contract : Module.End R (Finset σ → M) := ∑ i, w i • down R i

private theorem square (f : σ → Module.End R M) (m : M) (h : ∀ i, f i (f i m) = 0) (h' : ∀ i j, f i (f j m) + f j (f i m) = 0) :
    (∑ i, t i • f i) ((∑ i, t i • f i) m) = 0 := by
  simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, ← Fintype.sum_prod_type']
  refine sum_ninvolution Prod.swap (fun a => ?_) (fun a n e => n ?_) (by simp) (by simp)
  · simp [smul_comm (t a.1) (t a.2), ← smul_add, h']
  · simp [show a.2 = a.1 from congr($(e).1), h]

@[simp] theorem wedge_wedge : wedge t (wedge t c) = 0 := square _ _ _ (up_self · c) (up_up · · c)
@[simp] theorem contract_contract : contract w (contract w c) = 0 := square _ _ _ (down_self · c) (down_down · · c)

theorem contract_up : contract w (up R i c) = w i • c - up R i (contract w c) := by
  simp [eq_sub_iff_add_eq', contract, ← sum_add_distrib, ← smul_add, up_down]

theorem wedge_down : wedge t (down R i c) = t i • c - down R i (wedge t c) := by
  simp [eq_sub_iff_add_eq, wedge, ← sum_add_distrib, ← smul_add, up_down]

theorem contract_down : contract w (down R i c) = -down R i (contract w c) := by
  simp [eq_neg_iff_add_eq_zero, contract, ← sum_add_distrib, ← smul_add, down_down]

theorem contract_wedge : contract w (wedge t c) = (∑ i, w i * t i) • c - wedge t (contract w c) := by
  simp [wedge, contract_up, smul_sub, sum_smul, mul_comm (w _), mul_smul]

variable {c}

theorem wedge_mem (h : c ∈ power R σ M n) : wedge t c ∈ power R σ M (n + 1) := by
  simpa [wedge] using sum_mem fun i _ => Submodule.smul_mem _ (t i) (up_mem i h)

theorem contract_mem (h : c ∈ power R σ M (n + 1)) : contract w c ∈ power R σ M n := by
  simpa [contract] using sum_mem fun i _ => Submodule.smul_mem _ (w i) (down_mem i h)

theorem contract_eq_zero (h : c ∈ power R σ M 0) : contract w c = 0 := by simp [contract, down_eq_zero _ h]

end RamanujanBound.Hyper
