import Mathlib

open Matrix

namespace FontaineMazurTheory.Automorphy.Kirillov

variable {R : Type} [CommRing R] {n i : ℕ} {ε : R} {a b : Fin n} {q k y : GL (Fin n) R}

private theorem mul_row {x x' z : Matrix (Fin n) (Fin n) R}
    (hz : ∀ c, a < c → ∀ b ≤ c, ε * z c b = ε * (1 : Matrix (Fin n) (Fin n) R) c b)
    (h : ∀ c ≤ a, ε * x a c = ε * x' a c) (hb : b ≤ a) : ε * (x * z) a b = ε * (x' * z) a b := by
  simp only [mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases le_or_gt c a with hc | hc
  · linear_combination z c b * h c hc
  · have := hz c hc b (hb.trans hc.le)
    rw [one_apply_ne (hb.trans_lt hc).ne'] at this
    linear_combination (x a c - x' a c) * this

variable (n) in
def rowGroup (ε : R) (i : ℕ) : Subgroup (GL (Fin n) R) where
  carrier := {y | ∀ a : Fin n, i ≤ a → ∀ b ≤ a, ε * y.val a b = ε * (1 : Matrix (Fin n) (Fin n) R) a b}
  one_mem' _ _ _ _ := rfl
  mul_mem' {y z} hy hz a ha b hb := by
    rw [Units.val_mul, mul_row (fun c hc => hz c (by omega)) (hy a ha) hb, Matrix.one_mul, hz a ha b hb]
  inv_mem' {y} hy a := by
    induction a using WellFoundedGT.induction with
    | ind a ih =>
      intro ha b hb
      have := mul_row (fun c hc => ih c hc (by omega)) (hy a ha) hb
      rwa [Units.mul_inv, Matrix.one_mul, eq_comm] at this

theorem mem_rowGroup : y ∈ rowGroup n ε i ↔
    ∀ a : Fin n, i ≤ a → ∀ b ≤ a, ε * y.val a b = ε * (1 : Matrix (Fin n) (Fin n) R) a b := .rfl

theorem rowGroup_mono : Monotone (rowGroup n ε) := fun _ _ h _ hy a ha => hy a (h.trans ha)

theorem mem_rowGroup_self : y ∈ rowGroup n ε n := fun a ha => absurd a.2 ha.not_gt

theorem rowGroup_one_le : rowGroup n 1 0 ≤ rowGroup n ε i := fun _ h a _ b hb => by
  linear_combination ε * h a (Nat.zero_le _) b hb

theorem isClosed_rowGroup [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    IsClosed (rowGroup n ε i : Set (GL (Fin n) R)) := by
  change IsClosed {y | y ∈ rowGroup n ε i}
  simp only [mem_rowGroup, Set.setOf_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (continuous_const.mul (Units.continuous_val.matrix_elem a b)) continuous_const

def front (ε : R) (a : Fin n) (x : Fin n → R) (b : Fin n) : R := if b ≤ a then ε * x b else 0

theorem front_dotProduct_comm (x u : Fin n → R) : front ε a x ⬝ᵥ u = x ⬝ᵥ front ε a u :=
  Finset.sum_congr rfl fun b _ => by unfold front; split_ifs <;> ring

def offset (ε : R) (a : Fin n) (y : GL (Fin n) R) : Fin n → R := front ε a ((y.val - 1) a)

theorem offset_dotProduct (u : Fin n → R) : offset ε a y ⬝ᵥ u = y.val a ⬝ᵥ front ε a u - front ε a u a := by
  rw [offset, front_dotProduct_comm]
  exact congrFun ((sub_mulVec y.val 1 _).trans (by rw [one_mulVec]) :
    (y.val - 1) *ᵥ front ε a u = y.val *ᵥ front ε a u - front ε a u) a

@[fun_prop] theorem continuous_offset [TopologicalSpace R] [IsTopologicalRing R] : Continuous (offset ε a) :=
  continuous_pi fun b => .if_const _
    (continuous_const.mul ((Units.continuous_val.sub continuous_const).matrix_elem a b)) continuous_const

private theorem offset_eq_iff : offset ε a k = offset ε a y ↔ ∀ b ≤ a, ε * k.val a b = ε * y.val a b := by
  refine funext_iff.trans (forall_congr' fun b => ?_)
  by_cases h : b ≤ a <;> simp [offset, front, h, mul_sub]

theorem offset_mul (hq : q ∈ rowGroup n ε a) (hy : y ∈ rowGroup n ε (a + 1)) : offset ε a (q * y) = offset ε a y :=
  offset_eq_iff.2 fun b hb => by rw [Units.val_mul, mul_row hy (hq a le_rfl) hb, Matrix.one_mul]

theorem mul_inv_mem_of_offset_eq (hk : k ∈ rowGroup n ε (a + 1)) (hy : y ∈ rowGroup n ε (a + 1))
    (h : offset ε a k = offset ε a y) : k * y⁻¹ ∈ rowGroup n ε a := fun c hc b hb => by
  rcases (show a ≤ c from hc).eq_or_lt with rfl | lt
  · rw [Units.val_mul, mul_row (inv_mem hy : y⁻¹ ∈ rowGroup n ε (a + 1)) (offset_eq_iff.1 h) hb, Units.mul_inv]
  · exact (mul_mem hk (inv_mem hy) : k * y⁻¹ ∈ rowGroup n ε (a + 1)) c lt b hb

def rankOne (u x : Fin n → R) (t : R) (h : (1 + x ⬝ᵥ u) * t = 1) : GL (Fin n) R :=
  .mkOfMulEqOne (1 + vecMulVec u x) (1 - t • vecMulVec u x) <| by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul, vecMulVec_mul_vecMulVec]
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(u a * x b) * h

theorem exists_section (hε : ε * ε = ε) (hy : y ∈ rowGroup n ε (a + 1)) {t : R} (h : (1 + offset ε a y a) * t = 1) :
    ∃ q ∈ rowGroup n ε a, (∀ c b, ((q * y).val - 1) c b = if c = a then offset ε a y b else 0) ∧
      ((q * y)⁻¹).val = 1 - t • ((q * y).val - 1) := by
  let k := rankOne (Pi.single a 1) (offset ε a y) t (by simpa using h)
  have val : k.val - 1 = vecMulVec (Pi.single a 1) (offset ε a y) := add_sub_cancel_left ..
  have entry (c b) : (k.val - 1) c b = if c = a then offset ε a y b else 0 := by
    rw [val]; simp [vecMulVec_apply, Pi.single_apply]
  refine ⟨k * y⁻¹, mul_inv_mem_of_offset_eq (fun c hc b _ => ?_) hy (funext fun b => ?_), ?_⟩
  · rw [sub_eq_zero.1 ((entry c b).trans (if_neg (by omega)))]
  · rw [offset, front, entry, if_pos rfl, offset, front]
    split_ifs <;> simp only [← mul_assoc, hε]
  · rw [inv_mul_cancel_right]; exact ⟨entry, val ▸ rfl⟩

theorem exists_column (a' : Fin n) (next : a'.val = a + 1) (u : Fin n → R) : ∃ z : GL (Fin n) R,
    (∀ c b, (z.val - 1) c b = if b = a' then front ε a u c else 0) ∧ (z⁻¹).val - 1 = -(z.val - 1) ∧
    ∀ y ∈ rowGroup n ε (a + 1), ∀ c b : Fin n, b.val ≤ c + 1 →
      ((y * z * y⁻¹).val - 1) c b = if c = a ∧ b = a' then y.val a ⬝ᵥ front ε a u else 0 := by
  have lt : ¬a' ≤ a := by omega
  let z := rankOne (front ε a u) (Pi.single a' 1) 1 (by simp [front, lt])
  have val : z.val - 1 = vecMulVec (front ε a u) (Pi.single a' 1) := add_sub_cancel_left ..
  refine ⟨z, fun c b => by rw [val]; simp [vecMulVec_apply, Pi.single_apply],
    (sub_sub_cancel_left ..).trans (by rw [val, one_smul]), fun y hy c b hb => ?_⟩
  have conj : (y * z * y⁻¹).val - 1 = y.val * (z.val - 1) * (y⁻¹).val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv]; rfl
  rw [conj, val, mul_vecMulVec, vecMulVec_mul, single_one_vecMul, vecMulVec_apply]
  change y.val c ⬝ᵥ front ε a u * (y⁻¹).val a' b = _
  rcases le_or_gt c a with hc | hc
  · obtain ⟨s, hs⟩ : ε ∣ y.val c ⬝ᵥ front ε a u :=
      Finset.dvd_sum fun d _ => .mul_left (by unfold front; split_ifs <;> simp) _
    rw [hs, mul_right_comm, (inv_mem hy : y⁻¹ ∈ rowGroup n ε (a + 1)) a' next.ge b (by omega), mul_right_comm, ← hs]
    by_cases e : b = a'
    · rw [e, show c = a by omega]; simp
    · simp [e, one_apply_ne' e]
  · rw [if_neg fun h => hc.ne' h.1, ← front_dotProduct_comm]
    refine mul_eq_zero_of_left (Finset.sum_eq_zero fun d _ => mul_eq_zero_of_left (ite_eq_right_iff.2 fun hd => ?_) _) _
    rw [hy c hc d (hd.trans hc.le), one_apply_ne (hd.trans_lt hc).ne', mul_zero]

end FontaineMazurTheory.Automorphy.Kirillov
