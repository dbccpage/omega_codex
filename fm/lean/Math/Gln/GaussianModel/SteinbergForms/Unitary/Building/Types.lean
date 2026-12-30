import Gln.GaussianModel.SteinbergForms.Minors.Cocycle.TropicalCocycles
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.SpecialLinear

noncomputable section

namespace SteinbergForms.Unitary.Building

open Minors SteinbergForms.Hs SteinbergForms.Lam
open scoped NNReal MatrixGroups Matrix

variable [Base] {a : Fin n → ℚ_[ℓ]} {x : SL(n, ℚ_[ℓ])} {i j k l : Fin n} {c : ℚ_[ℓ]}

theorem next_val (k : Fin n) : (k + 1).1 = k.1 + 1 ∧ k.1 < m ∨ (k + 1).1 = 0 ∧ k.1 = m := by
  have := k.is_le
  simp only [Fin.val_add_one, Fin.ext_iff, Fin.val_last]; split <;> omega

theorem ne_next (k : Fin n) : k ≠ k + 1 := Fin.ne_of_val_ne (by have := next_val k; have := two_le_m; omega)

theorem ne_next_next (k : Fin n) : k ≠ k + 1 + 1 := Fin.ne_of_val_ne (by have := next_val k; have := next_val (k + 1); have := two_le_m; omega)

theorem around {P : Fin n → Prop} (k) (h : P k) (next : ∀ k, P k → P (k + 1)) (l) : P l := by
  rw [← add_sub_cancel k l]
  induction l - k using Fin.induction with
  | zero => simpa
  | succ i h => simpa [add_assoc] using next _ h

def type (a : Fin n → ℚ_[ℓ]) : Fin n := (exists_form_eq_term a).choose

def depth (l i : Fin n) : ℤ := if i < l then 1 else 0

theorem depth_eq (l i : Fin n) : depth l i = 1 ∧ i.1 < l.1 ∧ l.1 ≤ m ∨ depth l i = 0 ∧ l.1 ≤ i.1 ∧ i.1 ≤ m := by
  have := l.is_le; have := i.is_le
  unfold depth; split <;> omega

def ord (l : Fin n) (a : Fin n → ℚ_[ℓ]) : ℤ := (a (type a)).valuation + depth l (type a)

theorem form_corner (l) (a : Fin n → ℚ_[ℓ]) : ‖(corner l).form a‖₊ = ‖a (type a)‖₊ * ‖(corner l).vec (type a)‖₊ :=
  (exists_form_eq_term a).choose_spec _ (over_corner l).mem_chamber

theorem lead_ne_zero (h : a ≠ 0) : a (type a) ≠ 0 := fun e => h (by simpa [e] using form_corner 0 a)

theorem term_eq (h : c ≠ 0) (l i : Fin n) : ‖c‖₊ * ‖(corner l).vec i‖₊ = (ℓ : ℝ≥0) ^ (-(c.valuation + depth l i)) := by
  rw [neg_add, zpow_add₀ (by simp [NeZero.ne ℓ]), (over_corner l).vec, drop_vertex, depth]
  congr 1
  · ext; simp [Padic.norm_eq_zpow_neg_valuation h]
  · split <;> simp [NNReal.rpow_neg_one]

theorem pow_le_iff {s t : ℤ} : (ℓ : ℝ≥0) ^ (-s) ≤ (ℓ : ℝ≥0) ^ (-t) ↔ t ≤ s := by
  rw [zpow_le_zpow_iff_right₀ SteinbergRankThree.Half.one_lt_ell, neg_le_neg_iff]

theorem form_eq_ord (h : a ≠ 0) (l) : ‖(corner l).form a‖₊ = (ℓ : ℝ≥0) ^ (-ord l a) := (form_corner l a).trans (term_eq (lead_ne_zero h) ..)

theorem ord_le (h : a i ≠ 0) (l) : ord l a ≤ (a i).valuation + depth l i := by
  rw [← pow_le_iff, ← term_eq h, ← form_eq_ord (Function.ne_iff.2 ⟨i, h⟩)]; exact (over_corner l).orth a i

theorem ord_vecMul (h : x ∈ stab l) (a) : ord l (a ᵥ* x.1) = ord l a := by
  obtain rfl | z := eq_or_ne a 0
  · simp
  have e := spread_smul_self.1 (Hs.mem_stab.1 h) a
  rw [form_eq_ord z, form_eq_ord (vecMul_ne_zero z x)] at e
  exact (pow_le_iff.1 e.ge).antisymm (pow_le_iff.1 e.le)

@[simp] theorem type_single (i : Fin n) : type (Pi.single i 1) = i := by
  simpa [Pi.single_apply] using lead_ne_zero (a := Pi.single i 1) (by simp)

theorem row_eq (x : SL(n, ℚ_[ℓ])) (i) : x.1 i = Pi.single i 1 ᵥ* x.1 := by simp; rfl

theorem row_ne_zero (x : SL(n, ℚ_[ℓ])) (i) : x.1 i ≠ 0 := row_eq x i ▸ vecMul_ne_zero (by simp) x

theorem ord_row (h : x ∈ stab l) (i) : ord l (x.1 i) = depth l i := by rw [row_eq, ord_vecMul h]; simp [ord]

theorem mem_stab_of (h : ∀ i j, x.1 i j ≠ 0 → depth l i ≤ (x.1 i j).valuation + depth l j) : x ∈ stab l :=
  Hs.mem_stab.2 <| (over_corner l).orth.spread_smul_eq_one (γ := x.toGL) |>.2 ⟨1, by simp, fun i j => by
    change ‖x.1 i j‖₊ * _ ≤ _
    by_cases z : x.1 i j = 0
    · simp [z]
    rw [term_eq z, ← nnnorm_one (G := ℚ_[ℓ]), term_eq one_ne_zero, pow_le_iff]; simpa using h i j z⟩

theorem type_vecMul (p : x ∈ stab k) (q : x ∈ stab (k + 1)) : type (a ᵥ* x.1) = k ↔ type a = k := by
  have := ord_vecMul p a; have := ord_vecMul q a; have := next_val k
  generalize a ᵥ* x.1 = b, k + 1 = l at *
  have := depth_eq k (type a); have := depth_eq k (type b); have := depth_eq l (type a); have := depth_eq l (type b)
  unfold ord at *; omega

theorem type_row (p : x ∈ stab k) (q : x ∈ stab (type (x.1 k))) : type (x.1 k) = k ∧ x ∈ stab (k + 1) := by
  have ⟨e, z⟩ : type (x.1 k) = k ∧ (x.1 k (type (x.1 k))).valuation = 0 := by
    have := ord_row p k; have := ord_row q k; have := depth_eq k (type (x.1 k)); have := depth_eq (type (x.1 k)) k
    have := depth_eq k k; have := depth_eq (type (x.1 k)) (type (x.1 k))
    unfold ord at *; omega
  refine ⟨e, mem_stab_of fun i j h => ?_⟩
  obtain rfl | ne := eq_or_ne i k
  · have := ord_le h (i + 1); rwa [ord, z, e, zero_add] at this
  have := ord_le h k; have := ord_row p i; have := next_val k
  generalize k + 1 = l at *
  have := depth_eq k i; have := depth_eq k j; have := depth_eq l i; have := depth_eq l j
  omega

theorem size_next (h : a ≠ 0) (k) : lb (size (corner (k + 1)) a) = lb (size (corner k) a) + (m + 1 : ℝ)⁻¹ - if type a = k then 1 else 0 := by
  have e (l : Fin n) : lb (size (corner l) a) = -ord l a + (m + 1 : ℝ)⁻¹ * l.1 := by
    rw [lb_size _ h, canon_corner, ← NNReal.rpow_natCast, lb_rpow, ← lb_rpow (-ord l a), ← Int.cast_neg, NNReal.rpow_intCast, ← form_eq_ord h]; rfl
  have f : ord (k + 1) a = ord k a + (if type a = k then 1 else 0) - if k.1 = m then 1 else 0 := by
    have := next_val k
    generalize k + 1 = l at *
    have := depth_eq k (type a); have := depth_eq l (type a)
    unfold ord; split <;> omega
  rw [e, e, f]
  obtain ⟨p, q⟩ | ⟨p, q⟩ := next_val k <;> rw [p]
  · simp [q.ne]; ring
  · simp [q]; field_simp; ring

def scale (k : Fin n) : ℚ_[ℓ] := if k.1 = m then ℓ else 1

@[simp] theorem scale_ne_zero (k : Fin n) : scale k ≠ 0 := by unfold scale; split <;> simp [NeZero.ne ℓ]

theorem depth_next (l k : Fin n) : (scale k).valuation + depth l k = depth l (k + 1) + if l = k + 1 then 1 else 0 := by
  have := next_val k
  generalize k + 1 = j at *
  have := depth_eq l k; have := depth_eq l j
  unfold scale; split <;> split <;> simp only [Padic.valuation_p, Padic.valuation_one] <;> omega

theorem valuation_div {c d : ℚ_[ℓ]} (p : c ≠ 0) (q : d ≠ 0) : (c / d).valuation = c.valuation - d.valuation := by
  rw [div_eq_mul_inv, Padic.valuation_mul p (inv_ne_zero q), Padic.valuation_inv]; rfl

theorem norm_lt_iff {c d : ℚ_[ℓ]} (p : c ≠ 0) (q : d ≠ 0) : ‖c‖ < ‖d‖ ↔ d.valuation < c.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation p, Padic.norm_eq_zpow_neg_valuation q, zpow_lt_zpow_iff_right₀ SteinbergRankThree.Bundles.one_lt_ell_real, neg_lt_neg_iff]

def Sees (k : Fin n) (a : Fin n → ℚ_[ℓ]) : Prop := type a = k ∨ type a = k + 1

theorem sees_vecMul (h : ∀ l ≠ k + 1, x ∈ stab l) : Sees k (a ᵥ* x.1) ↔ Sees k a := by
  have e {l} (p : l ≠ k) (q : l ≠ k + 1) := type_vecMul (a := a) (h l q) (h _ (by simpa))
  have := @e (type a); have := @e (type (a ᵥ* x.1))
  unfold Sees; clear e h; grind

theorem Sees.type_eq (h : Sees k a) (z : a ≠ 0) : type a = k ↔ ‖a (k + 1)‖ < ‖a k / scale k‖ := by
  have lead := lead_ne_zero z
  have ne := (ne_next k).symm
  by_cases p : a k = 0
  · simpa [p, (norm_nonneg _).not_gt] using fun e : type a = k => lead (e ▸ p)
  by_cases q : a (k + 1) = 0
  · simpa [p, q] using h.resolve_right fun e => lead (e ▸ q)
  rw [norm_lt_iff q (by simpa), valuation_div p (by simp)]
  obtain e | e := h
  · have := ord_le q (k + 1); have d := depth_next (k + 1) k
    simp only [ord, e, ite_true, true_iff] at this d ⊢; omega
  · have := ord_le p k; have d := depth_next k k
    simp only [ord, e, ne, ne.symm, ite_false, false_iff] at this d ⊢; omega

end SteinbergForms.Unitary.Building
