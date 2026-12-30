import Gln.GaussianModel.SteinbergForms.Lifting.Defs
import Gln.GaussianModel.SteinbergForms.Lifting.Toric.ChernClassVanishing

noncomputable section
namespace SteinbergForms.Lifting.Toric
open Finset Exp
open scoped NNReal NNRat Pointwise

variable {n : ℕ}

abbrev Class (n : ℕ) := (Fin 2 → ℚ) × (Val n → ℝ)

def signed : Weight →ₗ[ℚ≥0] Fin 2 → ℚ where
  toFun w k := w k
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [NNRat.smul_def]

@[simp] theorem signed_apply (w k) : signed w k = w k := rfl

theorem signed_injective : Function.Injective signed := fun _ _ h => funext fun k => NNRat.ext (congrFun h k)

@[simp] theorem deg_add (e e' : Exp n) : (e + e').deg = e.deg + e'.deg := funext fun _ => sum_add_distrib
@[simp] theorem deg_smul (t : ℚ≥0) (e : Exp n) : (t • e).deg = t • e.deg := funext fun _ => (mul_sum ..).symm
@[simp] theorem deg_nsmul (t : ℕ) (e : Exp n) : (t • e).deg = t • e.deg := by simp only [← Nat.cast_smul_eq_nsmul ℚ≥0, deg_smul]
@[simp] theorem deg_zero : (0 : Exp n).deg = 0 := funext fun _ => sum_const_zero

def lin : Exp n →ₗ[ℚ≥0] Val n → ℝ where
  toFun e v := ∑ k, ∑ i, e k i * v.1 k i
  map_add' _ _ := by ext; simp only [Pi.add_apply, NNRat.cast_add, add_mul, sum_add_distrib]
  map_smul' _ _ := by ext; simp only [Pi.smul_apply, smul_eq_mul, NNRat.cast_mul, NNRat.smul_def, RingHom.id_apply, mul_sum, mul_assoc, NNRat.cast_id]

theorem lin_apply (e : Exp n) (v) : lin e v = ∑ k, ∑ i, (e k i : ℝ) * v.1 k i := rfl

@[simp] theorem lin_coord (k) (i : Fin n) (v) : lin (Scheme.coord k i) v = v.1 k i := by
  rw [lin_apply, Fintype.sum_eq_single k, Fintype.sum_eq_single i] <;> simp +contextual [Scheme.coord]

def cls : Exp n →ₗ[ℚ≥0] Class n where
  toFun e := (signed e.deg, lin e)
  map_add' := by simp
  map_smul' := by simp

theorem cls_apply (e : Exp n) : cls e = (signed e.deg, lin e) := rfl

structure Gives (P : Finset (Exp n)) (g : Class n) : Prop extends IsLow P lin g.2 where
  deg {e} : e ∈ P → signed e.deg = g.1

variable {P Q : Finset (Exp n)} {g g' : Class n}

theorem gives_single (e : Exp n) : Gives {e} (cls e) := ⟨⟨by simp [cls_apply], by simp [cls_apply]⟩, by simp [cls_apply]⟩

theorem Gives.add (h : Gives P g) (k : Gives Q g') : Gives (P + Q) (g + g') where
  le m v := by obtain ⟨a, p, b, q, rfl⟩ := mem_add.1 m; simpa using add_le_add (h.le p v) (k.le q v)
  eq v := by obtain ⟨a, p, e⟩ := h.eq v; obtain ⟨b, q, f⟩ := k.eq v; exact ⟨_, add_mem_add p q, by simp [e, f]⟩
  deg m := by obtain ⟨a, p, b, q, rfl⟩ := mem_add.1 m; simp [h.deg p, k.deg q]

theorem Gives.smul (h : Gives P g) (t : ℚ≥0) : Gives (t • P) (t • g) where
  le m v := by obtain ⟨a, p, rfl⟩ := mem_smul_finset.1 m; simpa [NNRat.smul_def] using mul_le_mul_of_nonneg_left (h.le p v) t.cast_nonneg
  eq v := by obtain ⟨a, p, e⟩ := h.eq v; exact ⟨_, smul_mem_smul_finset p, by simp [e]⟩
  deg m := by obtain ⟨a, p, rfl⟩ := mem_smul_finset.1 m; simp [h.deg p]

theorem Gives.union (h : Gives P g) (k : Gives Q g') (e : g.1 = g'.1) : Gives (P ∪ Q) (g.1, g.2 ⊓ g'.2) where
  le m v := min_le_iff.2 ((mem_union.1 m).imp (h.le · v) (k.le · v))
  eq v := by have := h.eq v; have := k.eq v; simp only [Pi.inf_apply]; grind
  deg m := (mem_union.1 m).elim h.deg fun m => e ▸ k.deg m

theorem signed_coord (k) (i : Fin n) : signed (Scheme.coord k i).deg = Pi.single k 1 := by
  rw [Scheme.deg_coord]; ext l; by_cases l = k <;> simp [*]

theorem gives_coord (k) : Gives (univ.image (Scheme.coord (n := n) k)) (Pi.single k 1, 0) where
  le := by simp
  eq v := by simpa [eq_comm (a := (0 : ℝ))] using v.2 k
  deg := by simp [signed_coord]

def pure (w : Weight) (i j : Fin n) : Exp n := w 0 • Scheme.coord 0 i + w 1 • Scheme.coord 1 j

theorem gives_pure (w : Weight) : Gives (image₂ (pure (n := n) w) univ univ) (signed w, 0) := by
  convert ((gives_coord (n := n) 0).smul (w 0)).add ((gives_coord 1).smul (w 1))
  · ext; simp [mem_add, mem_smul_finset, pure]
  · ext k; fin_cases k <;> simp [NNRat.smul_def]
  · simp

@[simp] theorem deg_pure (w) (i j : Fin n) : (pure w i j).deg = w := signed_injective ((gives_pure w).deg (by simp))

variable (n) in
def nef : Submodule ℚ≥0 (Class n) where
  carrier := {g | ∃ P, Gives P g}
  zero_mem' := ⟨_, map_zero (cls (n := n)) ▸ gives_single 0⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.add k⟩
  smul_mem' := fun t _ ⟨_, h⟩ => ⟨_, h.smul t⟩

def weightOf (g : Class n) : Weight := fun k => (g.1 k).toNNRat

theorem signed_weightOf (h : 0 ≤ g.1) : signed (weightOf g) = g.1 := funext fun k => Rat.coe_toNNRat _ (h k)

theorem weightOf_eq {w} (h : signed w = g.1) : weightOf g = w := by ext1; simp [weightOf, ← h]

theorem weight_nef {w : Fin 2 → ℚ} (h : 0 ≤ w) : (w, 0) ∈ nef n := ⟨_, signed_weightOf (n := n) (g := (w, 0)) h ▸ gives_pure _⟩

instance [NeZero n] : Inhabited (Val n) := ⟨0, fun _ => ⟨0, rfl⟩⟩

theorem nef_nonneg [NeZero n] : g ∈ nef n → 0 ≤ g.1 := fun ⟨_, h⟩ => by
  obtain ⟨e, m, -⟩ := h.eq default; exact h.deg m ▸ fun k => (e.deg k).2

theorem Gives.exists_family [NeZero n] (h : Gives P g) : ∃ (k : ℕ) (p : Fin (k + 1) → Exp n), univ.image p = P := by
  obtain ⟨e, m, -⟩ := h.eq default
  obtain ⟨k, c⟩ := Nat.exists_eq_add_one_of_ne_zero (card_ne_zero_of_mem m)
  refine ⟨k, fun i => (P.equivFinOfCardEq c).symm i, ?_⟩
  ext x; simp [← (P.equivFinOfCardEq c).exists_congr_right]

theorem coe_order {ι : Type} (p : ι → Exp n) (v) : (order p v : ℝ) = ⨅ j, lin (p j) v := by simp only [order, NNReal.coe_iInf, lin_apply]; push_cast; rfl

theorem Gives.order {ι : Type} [Fintype ι] {p : ι → Exp n} (h : Gives (univ.image p) g) (v) : order p v = g.2 v :=
  (coe_order p v).trans (IsLeast.csInf_eq ⟨by simpa [eq_comm] using h.eq v, by rintro _ ⟨j, rfl⟩; exact h.le (by simp) v⟩)

variable (Y : Scheme n) {s t : Y.B}

open Classical in
def rees (g : Class n) : Submodule ℚ Y.B := if 0 ≤ g.1 then Y.form (weightOf g) fun v => (g.2 v).toNNReal else ⊥

theorem rees_eq {w} (h : signed w = g.1) : rees Y g = Y.form w fun v => (g.2 v).toNNReal := by
  rw [rees, if_pos (h ▸ fun k => (w k).2), weightOf_eq h]

theorem rees_le {w} (h : signed w = g.1) : rees Y g ≤ Y.sec w := (rees_eq Y h).trans_le (Y.form_le ..)

theorem mono_rees (e : Exp n) : Y.mono e ∈ rees Y (cls e) := by
  rw [rees_eq Y (w := e.deg) rfl]
  exact Y.form_anti _ (fun v => Real.toNNReal_le_iff_le_coe.2 (by simp [coe_order, cls_apply])) (Y.mono_mem e)

theorem one_rees : 1 ∈ rees Y 0 := by simpa [Y.mono_zero] using mono_rees Y 0

theorem mono_nsmul (k : ℕ) (e : Exp n) : Y.mono (k • e) = Y.mono e ^ k := by
  induction k with
  | zero => simp [Y.mono_zero]
  | succ k h => rw [succ_nsmul, Y.mono_add, h, pow_succ]

variable {Y}

theorem rees_cases (h : s ∈ rees Y g) : s = 0 ∨ ∃ w, signed w = g.1 := by
  by_cases p : 0 ≤ g.1
  exacts [.inr ⟨_, signed_weightOf p⟩, .inl (by simpa [rees, p] using h)]

theorem rees_anti (h : s ∈ rees Y g) (e : g.1 = g'.1) (l : ∀ v, g'.2 v ≤ g.2 v) : s ∈ rees Y g' := by
  obtain rfl | ⟨w, p⟩ := rees_cases h; · simp
  rw [rees_eq Y p] at h; rw [rees_eq Y (p.trans e)]
  exact Y.form_anti _ (fun v => Real.toNNReal_mono (l v)) h

theorem rees_mul (h : s ∈ rees Y g) (k : t ∈ rees Y g') : s * t ∈ rees Y (g + g') := by
  obtain rfl | ⟨w, p⟩ := rees_cases h; · simp
  obtain rfl | ⟨w', q⟩ := rees_cases k; · simp
  rw [rees_eq Y p] at h; rw [rees_eq Y q] at k; rw [rees_eq Y (w := w + w') (by simp [p, q])]
  exact Y.form_anti _ (fun v => Real.toNNReal_add_le) (Y.mul_mem h k)

theorem rees_pow (h : s ∈ rees Y g) (k : ℕ) : s ^ k ∈ rees Y (k • g) := by
  induction k with
  | zero => simpa using one_rees Y
  | succ k p => rw [succ_nsmul, pow_succ]; exact rees_mul p h

theorem rees_generates [NeZero n] {k} {p : Fin (k + 1) → Exp n} (h : Gives (univ.image p) g) {u : Weight} (pos : ∀ k, 0 < u k)
    (big : g' - (k + 1) • g - (signed u, 0) ∈ nef n) (m : s ∈ rees Y (g' + g)) :
    ∃ t : Fin (k + 1) → Y.B, (∀ j, t j ∈ rees Y g') ∧ s = ∑ j, Y.mono (p j) * t j := by
  obtain ⟨Q, c⟩ := big; obtain ⟨l, q, rfl⟩ := c.exists_family
  have dp j := h.deg (mem_image_of_mem p (mem_univ j)); have dq j := c.deg (mem_image_of_mem q (mem_univ j))
  have e (j : ℕ) : Y.form ((q 0).deg + u + j • (p 0).deg) (order q + j • order p) = rees Y (g' - (k + 1) • g + j • g) := by
    rw [rees_eq Y (w := (q 0).deg + u + j • (p 0).deg) (by simp only [map_add, map_nsmul, dp, dq]; simp)]
    congr 1; ext1 v; rw [← Real.toNNReal_coe (r := (order q + j • order p) v)]; congr 1; simp [h.order, c.order]
  have := Y.generates p q (d := (p 0).deg) (w := (q 0).deg + u) (fun j => signed_injective (by simp only [dp]))
    (fun j k => by simpa [signed_injective ((dq j).trans (dq 0).symm)] using pos k) s
  simp only [e, sub_add_cancel] at this
  exact this (by rwa [succ_nsmul _ (k + 1), ← add_assoc, sub_add_cancel])

end SteinbergForms.Lifting.Toric
