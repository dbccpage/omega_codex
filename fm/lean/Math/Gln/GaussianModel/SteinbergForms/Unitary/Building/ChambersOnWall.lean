import Gln.GaussianModel.SteinbergForms.Unitary.Building.Types
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section

namespace SteinbergForms.Unitary.Building

open Minors SteinbergForms.Hs
open Matrix.SpecialLinearGroup (transvection)
open scoped MatrixGroups Matrix

variable [Base] {a : Fin n → ℚ_[ℓ]} {x y : SL(n, ℚ_[ℓ])} {i j k l : Fin n} {c : ℚ_[ℓ]}

theorem transvection_mem (h : i ≠ j) (le : c ≠ 0 → depth l i ≤ c.valuation + depth l j) : transvection h c ∈ stab l := mem_stab_of fun r s => by
  rw [SLn.transvection_apply]
  by_cases e : i = r ∧ j = s
  · simpa [← e.1, ← e.2, h] using le
  · simp +contextual only [e, ite_false]; simp +contextual

theorem vecMul_transvection (h : i ≠ j) (c) (a : Fin n → ℚ_[ℓ]) (s) : (a ᵥ* (transvection h c).1) s = a s + if s = j then c * a i else 0 := by
  simp only [Matrix.vecMul, dotProduct, SLn.transvection_apply]
  simp [mul_add, Finset.sum_add_distrib, ite_and, eq_comm (a := s), mul_comm]

theorem ext_rows (h : ∀ a s, (a ᵥ* x.1) s = (a ᵥ* y.1) s) : x = y := by ext i j; simpa using h (Pi.single i 1) j

def shear (k : Fin n) (t : ℤ) : SL(n, ℚ_[ℓ]) := transvection (ne_next k) (t / scale k)

theorem valuation_int {t : ℤ} (z : (t : ℚ_[ℓ]) ≠ 0) : 0 ≤ (t : ℚ_[ℓ]).valuation ∧ ((t : ZMod ℓ) = 0 → 0 < (t : ℚ_[ℓ]).valuation) :=
  ⟨by simp, fun h => by
    rw [← Padic.valuation_one (p := ℓ), ← norm_lt_iff z one_ne_zero, norm_one, Padic.norm_intCast_lt_one_iff]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h⟩

theorem shear_mem {t : ℤ} (h : l = k + 1 → (t : ZMod ℓ) = 0) : shear k t ∈ stab l := transvection_mem _ fun z => by
  replace z := (div_ne_zero_iff.1 z).1
  have d := depth_next l k; have ⟨p, q⟩ := valuation_int z
  rw [valuation_div z (by simp)]; split at d
  · have := q (h ‹_›); omega
  · omega

def turn (k : Fin n) (t : ℤ) : SL(n, ℚ_[ℓ]) := shear k 1 * transvection (ne_next k).symm (-scale k) * shear k (1 - t)

theorem turn_mem (h : l ≠ k + 1) (t) : turn k t ∈ stab l :=
  mul_mem (mul_mem (shear_mem (by simp [h])) (transvection_mem _ fun _ => by
    have e : (-scale k).valuation = (scale k).valuation := by rw [neg_eq_neg_one_mul, Padic.valuation_mul (by simp) (by simp), ← Int.cast_one, ← Int.cast_neg, Padic.valuation_intCast]; simp [padicValInt]
    simp [e, depth_next, h])) (shear_mem (by simp [h]))

theorem vecMul_turn (a : Fin n → ℚ_[ℓ]) (k t s) :
    (a ᵥ* (turn k t).1) s = if s = k then -scale k * a (k + 1) else if s = k + 1 then a k / scale k + t * a (k + 1) else a s := by
  have ne := ne_next k; have := scale_ne_zero k
  simp only [turn, shear, ← vecMul_sl, vecMul_transvection]
  generalize k + 1 = l at *
  by_cases p : s = k
  · simp [p, ne, ne.symm]; field_simp; ring
  by_cases q : s = l
  · simp [q, ne, ne.symm]; field_simp; ring
  · simp [p, q]

theorem turn_shear (k : Fin n) (s t) : turn k s * shear k (s - t) = turn k t := ext_rows fun a r => by
  have ne := ne_next k; have := scale_ne_zero k
  simp only [shear, ← vecMul_sl, vecMul_transvection, vecMul_turn]
  generalize k + 1 = l at *
  by_cases q : r = l
  · simp [q, ne.symm]; field_simp; ring
  · simp [q]

theorem turn_comm (h : k ≠ l) (p : k ≠ l + 1) (q : l ≠ k + 1) (s t) : Commute (turn k s) (turn l t) := ext_rows fun a r => by
  have e : k + 1 ≠ l + 1 := by simpa
  simp only [← vecMul_sl, vecMul_turn, h, p, q, e, h.symm, p.symm, q.symm, e.symm, ite_false]
  generalize k + 1 = i, l + 1 = j at *
  split_ifs <;> first | rfl | omega

theorem turn_braid (k : Fin n) (r s t) : turn k r * turn (k + 1) s * turn k t = turn (k + 1) t * turn k (r * t - s) * turn (k + 1) r := ext_rows fun a i => by
  have p := ne_next k; have q := ne_next (k + 1); have e := ne_next_next k; have := scale_ne_zero k; have := scale_ne_zero (k + 1)
  simp only [← vecMul_sl, vecMul_turn, p, q, e, p.symm, q.symm, e.symm, ite_false, ite_true]
  generalize k + 1 + 1 = j at *; generalize k + 1 = l at *
  split_ifs <;> first | rfl | omega | (push_cast; field_simp <;> ring)

theorem turn_turn (k : Fin n) {r s : ℤ} (h : (r : ZMod ℓ) = s) (t) : ∃ x, (∀ l, x ∈ stab l) ∧ turn k r * turn (k + 1) t * x = turn k s * turn (k + 1) t := by
  have p := ne_next k; have q := ne_next (k + 1); have e := ne_next_next k; have u := scale_ne_zero k; have v := scale_ne_zero (k + 1)
  refine ⟨transvection e ((r - s : ℤ) / scale k / scale (k + 1)), fun l => transvection_mem _ fun z => ?_, ext_rows fun a i => ?_⟩
  · have y := (div_ne_zero_iff.1 z).1; have z := (div_ne_zero_iff.1 y).1
    have c := depth_next l k; have d := depth_next l (k + 1); have := (valuation_int z).2 (by simp [h])
    rw [valuation_div y v, valuation_div z u]
    generalize k + 1 + 1 = j at *; generalize k + 1 = i at *
    split at c <;> split at d <;> omega
  simp only [← vecMul_sl, vecMul_turn, vecMul_transvection, p, q, e, p.symm, q.symm, e.symm, ite_false, ite_true]
  generalize k + 1 + 1 = j at *; generalize k + 1 = l at *
  split_ifs <;> first | ring1 | omega | (push_cast; field_simp; ring)

def wallChamber (k : Fin n) (t : Option (ZMod ℓ)) : SL(n, ℚ_[ℓ]) := t.elim 1 fun t => turn k t.val

theorem wallChamber_mem (t) (l) (h : l ≠ k + 1) : wallChamber k t ∈ stab l := t.rec (one_mem _) fun _ => turn_mem h _

theorem existsUnique_line {x y : ℚ_[ℓ]} (h : x ≠ 0 ∨ y ≠ 0) : ∃! t : Option (ZMod ℓ), t.elim (‖y‖ < ‖x‖) fun t : ZMod ℓ => ‖x + t.val * y‖ < ‖y‖ := by
  obtain l | l := lt_or_ge ‖y‖ ‖x‖
  · refine ⟨none, l, Option.forall.2 ⟨fun _ => rfl, fun t (k : _ < _) => (l.not_ge ?_).elim⟩⟩
    have := Padic.nonarchimedean (p := ℓ) (x + t.val * y) (-(t.val * y))
    rw [add_neg_cancel_right, norm_neg, norm_mul] at this
    exact this.trans (max_le k.le (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ..)))
  have p : 0 < ‖y‖ := h.elim (fun h => (norm_pos_iff.2 h).trans_le l) norm_pos_iff.2
  obtain ⟨z, rfl⟩ : ∃ z : ℤ_[ℓ], z * y = x := ⟨⟨x / y, by rwa [norm_div, div_le_one p]⟩, div_mul_cancel₀ _ (norm_pos_iff.1 p)⟩
  have e (t : ZMod ℓ) : ‖z * y + t.val * y‖ < ‖y‖ ↔ t = -z.toZMod := by
    rw [← add_mul, norm_mul, mul_lt_iff_lt_one_left p]
    change ‖z + (t.val : ℤ_[ℓ])‖ < 1 ↔ _
    rw [← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_add, map_natCast, ZMod.natCast_zmod_val,
      add_comm, add_eq_zero_iff_eq_neg]
  exact ⟨some _, (e _).2 rfl, Option.forall.2 ⟨fun k => (l.not_gt k).elim, fun t k => congrArg _ ((e t).1 k)⟩⟩

theorem Sees.existsUnique (h : Sees k a) (z : a ≠ 0) : ∃! t, type (a ᵥ* (wallChamber k t).1) = k := by
  convert existsUnique_line (x := a k / scale k) (y := a (k + 1)) (h.imp (fun e => by simpa [e] using lead_ne_zero z) (· ▸ lead_ne_zero z)) using 2 with t
  rw [((sees_vecMul (wallChamber_mem t)).2 h).type_eq (vecMul_ne_zero z _)]
  cases t
  · simp [wallChamber]
  · simp only [wallChamber, Option.elim, vecMul_turn, (ne_next k).symm, ite_true, ite_false, Int.cast_natCast, neg_mul, neg_div, norm_neg, mul_div_cancel_left₀ _ (scale_ne_zero k)]

theorem sum_type (z : a ≠ 0) (k) :
    ∑ t, (if type (a ᵥ* (wallChamber k t).1) = k then 1 else 0 : ℝ) = (if type a = k then 1 else 0) + if type a = k + 1 then 1 else 0 := by
  by_cases h : Sees k a
  · obtain ⟨t, e, u⟩ := h.existsUnique z
    rw [Fintype.sum_eq_single t fun s h => ite_eq_right_iff.2 fun e => (h (u s e)).elim]
    obtain h | h := h <;> simp only [e, h, ne_next k, (ne_next k).symm] <;> simp
  · have e (t) := (not_or.1 (mt (sees_vecMul (wallChamber_mem t)).1 h)).1
    simp only [e, not_or.1 h]; simp

theorem existsUnique_wallChamber (h : ∀ l ≠ k + 1, x ∈ stab l) : ∃! t, x * wallChamber k t ∈ stab (k + 1) := by
  convert ((sees_vecMul h (a := Pi.single k 1)).2 (.inl (by simp))).existsUnique (vecMul_ne_zero (by simp) x) using 2 with t
  have p := mul_mem (h k (ne_next k)) (wallChamber_mem t k (ne_next k))
  rw [vecMul_sl]
  exact ⟨fun q => (type_vecMul p q).2 (by simp), fun e => (type_row p (by rwa [row_eq, e])).2⟩

variable {W : Subgroup SL(n, ℚ_[ℓ])} {S : Set (Fin n)}

theorem eq_top_of_stab (h : ∀ k, stab k ≤ W) : W = ⊤ := by
  let P (c : ℚ_[ℓ]) (i j : Fin n) := ∀ h : i ≠ j, transvection h c ∈ W
  have mul {a b i j k} (p : i ≠ j) (q : j ≠ k) (u : P a i j) (v : P b j k) : P (a * b) i k := fun h => by
    rw [← SLn.commutator_transvection p q]; exact mul_mem (mul_mem (mul_mem (u p) (v q)) (inv_mem (u p))) (inv_mem (v q))
  have int {c} (l : 0 ≤ c.valuation) (i j) : P c i j := fun _ => h 0 (transvection_mem _ fun _ => by simpa [depth])
  have low {i} (z : i ≠ 0) (j) : P (ℓ : ℚ_[ℓ])⁻¹ i j := by
    have k : P (ℓ : ℚ_[ℓ])⁻¹ i 0 := fun _ => h i (transvection_mem _ fun _ => by simp [depth, Fin.pos_iff_ne_zero, z])
    obtain rfl | e := eq_or_ne 0 j
    exacts [k, by simpa using mul z e k (@int 1 (by simp) _ _)]
  replace low (i j) : P (ℓ : ℚ_[ℓ])⁻¹ i j := by
    obtain z | rfl := ne_or_eq i 0
    · exact low z j
    obtain ⟨l, p, q⟩ := exists_third_index 0 j
    simpa using mul p q (@int 1 (by simp) _ _) (low p.symm j)
  have all (N : ℕ) : ∀ c : ℚ_[ℓ], -N ≤ c.valuation → ∀ i j, P c i j := by
    induction N with
    | zero => exact fun _ => int
    | succ N k =>
      intro c le i j
      obtain rfl | z := eq_or_ne c 0
      · exact @int 0 (by simp) _ _
      obtain ⟨l, p, q⟩ := exists_third_index i j
      simpa [NeZero.ne ℓ] using mul p q (k (c * ℓ) (by rw [Padic.valuation_mul z (by simp [NeZero.ne ℓ]), Padic.valuation_p]; omega) _ _) (low _ _)
  exact SLn.eq_top_of_transvection fun i j p c => all c.valuation.natAbs c (by omega) i j p

theorem mem_of_wallChamber_mem (base : ∀ x, (∀ k, x ∈ stab k) → x ∈ W) (obj61 : ∀ k t, k + 1 ∉ S → wallChamber k t ∈ W) (h : ∀ k ∈ S, x ∈ stab k) : x ∈ W := by
  induction S using WellFoundedGT.induction generalizing x with | _ S ih
  replace ih {k x} (z : k ∉ S) (p : x ∈ stab k) (h : ∀ k ∈ S, x ∈ stab k) : x ∈ W :=
    ih _ (Set.ssubset_insert z) (fun l t h => obj61 l t (mt .inr h)) (Set.forall_mem_insert.2 ⟨p, h⟩)
  obtain rfl | ⟨j, s⟩ := S.eq_empty_or_nonempty
  · exact eq_top_of_stab (W := W) (fun k _ p => ih id p (by simp)) ▸ trivial
  by_cases! e : ∀ k ∈ S, k + 1 ∈ S
  · exact base x fun k => h k (around (P := (· ∈ S)) j s e k)
  obtain ⟨k, p, q⟩ := e
  have stop {l} (s : l ∈ S) (x) (h : ∀ k ∈ S, x ∈ stab k) (e : type (x.1 k) = l) : x ∈ W := ih q (type_row (h k p) (e ▸ h l s)).2 h
  refine around (P := fun l => ∀ x, (∀ k ∈ S, x ∈ stab k) → type (x.1 k) = l → x ∈ W) j (stop s) (fun l last => ?_) _ x h rfl
  by_cases s : l + 1 ∈ S
  · exact stop s
  intro x h e
  obtain ⟨t, e, -⟩ := Sees.existsUnique (.inr e) (row_ne_zero x k)
  exact (W.mul_mem_cancel_right (obj61 l t s)).1 (last _ (fun k p => mul_mem (h k p) (wallChamber_mem t k (ne_of_mem_of_not_mem p s))) e)

theorem exists_lastRow (k : Fin n) : ∃ x : SL(n, ℚ_[ℓ]), lastRow ᵥ* x.1 = Pi.single k 1 := by
  obtain rfl | h := eq_or_ne k (.last m)
  · exact ⟨1, Matrix.vecMul_one _⟩
  refine ⟨transvection h.symm 1 * transvection h (-1), funext fun s => ?_⟩
  simp only [← vecMul_sl, vecMul_transvection, lastRow, Pi.single_apply]; grind

end SteinbergForms.Unitary.Building
