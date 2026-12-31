import Mathlib
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
section

noncomputable section
namespace ChangeOfWeight
namespace LocalMatrixDictionary

structure IwAx {G : Type} [Group G] (K N0 : Subgroup G) (Km Tm : Set G) : Prop where
  nle : N0 ≤ K
  fac : ∀ k ∈ K, ∃ n ∈ N0, ∃ l ∈ Km, k = n * l
  conjN : ∀ t ∈ Tm, ∀ n ∈ N0, t * n * t⁻¹ ∈ N0
  conjL : ∀ t ∈ Tm, ∀ l ∈ Km, t⁻¹ * l * t ∈ K
  back : ∀ t ∈ Tm, ∀ n ∈ N0, t⁻¹ * n * t ∈ K → t⁻¹ * n * t ∈ N0
  mulT : ∀ s ∈ Tm, ∀ t ∈ Tm, s * t ∈ Tm

section
variable {G : Type} [Group G] {K N0 : Subgroup G} {Km Tm : Set G} (hA : IwAx K N0 Km Tm)
include hA

theorem IwAx.doubleCoset_exists_rep_left_factor {t k k' : G} (ht : t ∈ Tm) (hk : k ∈ K) (hk' : k' ∈ K) :
    ∃ n ∈ N0, ∃ k'' ∈ K, k * t * k' = n * t * k'' := by
  obtain ⟨n, hn, l, hl, rfl⟩ := hA.fac k hk
  exact ⟨n, hn, t⁻¹ * l * t * k', mul_mem (hA.conjL t ht l hl) hk', by group⟩

theorem IwAx.mono {s t k : G} (hs : s ∈ Tm) (ht : t ∈ Tm) (hk : k ∈ K) :
    ∃ a ∈ K, ∃ b ∈ K, s * k * t = a * (s * t) * b := by
  obtain ⟨n, hn, l, hl, rfl⟩ := hA.fac k hk
  exact ⟨s * n * s⁻¹, hA.nle (hA.conjN s hs n hn), t⁻¹ * l * t, hA.conjL t ht l hl, by group⟩

theorem IwAx.prod_form {s t x y : G} (hs : s ∈ Tm) (ht : t ∈ Tm)
    (hx : ∃ k ∈ K, ∃ k' ∈ K, x = k * s * k') (hy : ∃ k ∈ K, ∃ k' ∈ K, y = k * t * k') :
    ∃ n₁ ∈ N0, ∃ k₃ ∈ K, x = n₁ * s * k₃ ∧ ∃ n₂ ∈ N0, ∃ k₄ ∈ K, x * y = n₁ * (s * n₂ * s⁻¹) * (s * t) * k₄ := by
  obtain ⟨a, ha, a', ha', rfl⟩ := hx
  obtain ⟨b, hb, b', hb', rfl⟩ := hy
  obtain ⟨n₁, hn₁, k₃, hk₃, e₁⟩ := hA.doubleCoset_exists_rep_left_factor hs ha ha'
  obtain ⟨n₂, hn₂, k₄, hk₄, e₂⟩ := hA.doubleCoset_exists_rep_left_factor ht (mul_mem hk₃ hb) hb'
  refine ⟨n₁, hn₁, k₃, hk₃, e₁, n₂, hn₂, k₄, hk₄, ?_⟩
  have : k₃ * b * t * b' = n₂ * t * k₄ := e₂
  calc a * s * a' * (b * t * b') = n₁ * s * (k₃ * b * t * b') := by rw [e₁]; group
    _ = _ := by rw [this]; group

theorem IwAx.inj {s t x y x' y' : G} (hs : s ∈ Tm) (ht : t ∈ Tm)
    (hx : ∃ k ∈ K, ∃ k' ∈ K, x = k * s * k') (hy : ∃ k ∈ K, ∃ k' ∈ K, y = k * t * k')
    (hx' : ∃ k ∈ K, ∃ k' ∈ K, x' = k * s * k') (hy' : ∃ k ∈ K, ∃ k' ∈ K, y' = k * t * k')
    (h : (x * y)⁻¹ * (x' * y') ∈ K) : x⁻¹ * x' ∈ K := by
  obtain ⟨n₁, hn₁, k₃, hk₃, ex, n₂, hn₂, k₄, hk₄, exy⟩ := hA.prod_form hs ht hx hy
  obtain ⟨n₁', hn₁', k₃', hk₃', ex', n₂', hn₂', k₄', hk₄', exy'⟩ := hA.prod_form hs ht hx' hy'
  set m := n₁ * (s * n₂ * s⁻¹)
  set m' := n₁' * (s * n₂' * s⁻¹)
  have hm : m⁻¹ * m' ∈ N0 := mul_mem (inv_mem (mul_mem hn₁ (hA.conjN s hs n₂ hn₂)))
    (mul_mem hn₁' (hA.conjN s hs n₂' hn₂'))
  have h1 : (s * t)⁻¹ * (m⁻¹ * m') * (s * t) ∈ K := by
    have := mul_mem (mul_mem hk₄ h) (inv_mem hk₄')
    rw [exy, exy'] at this
    convert this using 1; group
  have h2 := hA.back (s * t) (hA.mulT s hs t ht) _ hm h1
  have h3 : s⁻¹ * (m⁻¹ * m') * s ∈ N0 := by
    have := hA.conjN t ht _ h2
    convert this using 1; group
  have h4 : s⁻¹ * (n₁⁻¹ * n₁') * s ∈ K := by
    have := mul_mem (mul_mem hn₂ h3) (inv_mem hn₂')
    convert hA.nle this using 1; simp only [m, m']; group
  rw [ex, ex']
  convert mul_mem (mul_mem (inv_mem hk₃) h4) hk₃' using 1; group

end
end LocalMatrixDictionary
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalMatrixDictionary
open Matrix

section
variable {F : Type} [Field F] (O : ValuationSubring F) (ϖ : F) {m : ℕ}

def IsIwahoriElement (g : GL (Fin m) F) : Prop :=
  ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O ∧ (j < i → g.val i j * ϖ⁻¹ ∈ O)

variable {O ϖ}

theorem sum_mul_mem {M N : Matrix (Fin m) (Fin m) F} (hM : ∀ i j, M i j ∈ O) (hN : ∀ i j, N i j ∈ O) (i j : Fin m) :
    (M * N) i j ∈ O := by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (hM i k) (hN k j)

theorem isIwahoriElement_one : IsIwahoriElement O ϖ (1 : GL (Fin m) F) := by
  intro i j
  simp only [inv_one, Units.val_one]
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp [O.one_mem, O.zero_mem]
  · rw [Matrix.one_apply]; split_ifs <;> simp [O.one_mem, O.zero_mem]
  · rw [Matrix.one_apply_ne (Fin.ne_of_gt h), zero_mul]; exact O.zero_mem

theorem isIwahoriElement_mul {g h : GL (Fin m) F} (hg : IsIwahoriElement O ϖ g) (hh : IsIwahoriElement O ϖ h) : IsIwahoriElement O ϖ (g * h) := by
  intro i j
  refine ⟨?_, ?_, fun hij => ?_⟩
  · rw [Units.val_mul]; exact sum_mul_mem (fun a b => (hg a b).1) (fun a b => (hh a b).1) i j
  · rw [_root_.mul_inv_rev, Units.val_mul]; exact sum_mul_mem (fun a b => (hh a b).2.1) (fun a b => (hg a b).2.1) i j
  · rw [Units.val_mul, Matrix.mul_apply, Finset.sum_mul]
    refine sum_mem fun k _ => ?_
    by_cases hk : k < i
    · rw [show g.val i k * h.val k j * ϖ⁻¹ = (g.val i k * ϖ⁻¹) * h.val k j by ring]
      exact mul_mem ((hg i k).2.2 hk) (hh k j).1
    · have hjk : j < k := lt_of_lt_of_le hij (not_lt.1 hk)
      rw [mul_assoc]; exact mul_mem (hg i k).1 ((hh k j).2.2 hjk)

theorem isIwahoriElement_inv (hϖ : ϖ ∈ O) (hϖ0 : ϖ ≠ 0) {g : GL (Fin m) F} (hg : IsIwahoriElement O ϖ g) : IsIwahoriElement O ϖ g⁻¹ := by
  classical
  intro i j
  refine ⟨(hg i j).2.1, by simpa using (hg i j).1, fun hij => ?_⟩
  let I : Ideal O := Ideal.span {(⟨ϖ, hϖ⟩ : O)}
  let A : Matrix (Fin m) (Fin m) O := Matrix.of fun a b => ⟨g.val a b, (hg a b).1⟩
  let B : Matrix (Fin m) (Fin m) O := Matrix.of fun a b => ⟨(g⁻¹).val a b, (hg a b).2.1⟩
  have hA : A.map O.subtype = g.val := by ext a b; rfl
  have hB : B.map O.subtype = (g⁻¹).val := by ext a b; rfl
  have hAB : A * B = 1 := by
    apply Matrix.map_injective (f := O.subtype) Subtype.val_injective
    show (A * B).map O.subtype = (1 : Matrix (Fin m) (Fin m) O).map O.subtype
    rw [Matrix.map_mul, hA, hB, Units.mul_inv]
    exact (Matrix.map_one (n := Fin m) (O.subtype : O → F) (map_zero O.subtype) (map_one O.subtype)).symm
  let red := RingHom.mapMatrix (m := Fin m) (Ideal.Quotient.mk I)
  have hAB' : red A * red B = 1 := by rw [← map_mul, hAB, map_one]
  have htri : (red A).BlockTriangular id := fun a b hab => by
    simp only [red, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    exact ⟨⟨_, (hg a b).2.2 hab⟩, Subtype.ext (by simp [A, inv_mul_cancel_right₀ hϖ0])⟩
  have := Matrix.invertibleOfIsUnitDet _ (Matrix.isUnit_det_of_right_inverse hAB')
  have hBt := Matrix.blockTriangular_inv_of_blockTriangular htri
  rw [Matrix.inv_eq_right_inv hAB'] at hBt
  have h0 := hBt hij
  simp only [red, RingHom.mapMatrix_apply, Matrix.map_apply] at h0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h0
  obtain ⟨c, hc⟩ := h0
  have e : (g⁻¹).val i j = c * ϖ := by
    have := congrArg Subtype.val hc; simpa [B] using this.symm
  rw [e, mul_inv_cancel_right₀ hϖ0]; exact c.2

end
end LocalMatrixDictionary
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalMatrixDictionary
open Matrix

section tri
variable {F : Type} [Field F] {m : ℕ}

theorem upperTriangular_mul_apply_eq_zero {A B : Matrix (Fin m) (Fin m) F} (hA : ∀ i j, j < i → A i j = 0) (hB : ∀ i j, j < i → B i j = 0)
    (i j : Fin m) (h : j < i) : (A * B) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k < i
  · rw [hA i k hk, zero_mul]
  · rw [hB k j (lt_of_lt_of_le h (not_lt.1 hk)), mul_zero]

theorem upperTriangular_mul_diag {A B : Matrix (Fin m) (Fin m) F} (hA : ∀ i j, j < i → A i j = 0) (hB : ∀ i j, j < i → B i j = 0)
    (i : Fin m) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)
  rcases lt_or_gt_of_ne hk with h | h
  · rw [hA i k h, zero_mul]
  · rw [hB k i h, mul_zero]

theorem upperTriangular_inv₂ {g : GL (Fin m) F} (hg : ∀ i j, j < i → g.val i j = 0) : ∀ i j, j < i → (g⁻¹).val i j = 0 := by
  have h1 : g.val * (g⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have := Matrix.invertibleOfIsUnitDet _ (Matrix.isUnit_det_of_right_inverse h1)
  have hB := Matrix.blockTriangular_inv_of_blockTriangular (M := g.val) (b := id) (fun i j h => hg i j h)
  rw [Matrix.inv_eq_right_inv h1] at hB
  exact fun i j h => hB h

theorem lt_inv {g : GL (Fin m) F} (hg : ∀ i j, i < j → g.val i j = 0) : ∀ i j, i < j → (g⁻¹).val i j = 0 := by
  have h1 : g.val * (g⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have := Matrix.invertibleOfIsUnitDet _ (Matrix.isUnit_det_of_right_inverse h1)
  have hB := Matrix.blockTriangular_inv_of_blockTriangular (M := g.val) (b := OrderDual.toDual)
    (fun i j h => hg i j h)
  rw [Matrix.inv_eq_right_inv h1] at hB
  exact fun i j h => hB (show OrderDual.toDual j < OrderDual.toDual i from h)

theorem diag_inv_val {d : Fin m → F} (hd : ∀ i, d i ≠ 0) {t : GL (Fin m) F} (ht : t.val = diagonal d) :
    (t⁻¹).val = diagonal fun i => (d i)⁻¹ := by
  have h1 : t.val * (t⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : t.val * diagonal (fun i => (d i)⁻¹) = 1 := by
    rw [ht, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hd i)
  have := Matrix.invertibleOfIsUnitDet _ (Matrix.isUnit_det_of_right_inverse h1)
  rw [← Matrix.inv_eq_right_inv h1, Matrix.inv_eq_right_inv h2]

theorem diag_conj_apply (d e : Fin m → F) (A : Matrix (Fin m) (Fin m) F) (i j : Fin m) :
    (diagonal d * A * diagonal e) i j = d i * A i j * e j := by
  rw [mul_diagonal, diagonal_mul]

end tri
end LocalMatrixDictionary
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalMatrixDictionary
open Matrix

section
variable {F : Type} [Field F] (O : ValuationSubring F) (ϖ : F) {m : ℕ}

def IsUpperUnipotentIwahori (n : GL (Fin m) F) : Prop := IsIwahoriElement O ϖ n ∧ (∀ i j, j < i → n.val i j = 0) ∧ ∀ i, n.val i i = 1
def IsLowerTriangularIwahori (l : GL (Fin m) F) : Prop := IsIwahoriElement O ϖ l ∧ ∀ i j, i < j → l.val i j = 0
def IsDominantDiagonal (t : GL (Fin m) F) : Prop :=
  ∃ d : Fin m → F, (∀ i, d i ≠ 0) ∧ t.val = diagonal d ∧ ∀ i j, i ≤ j → d i * (d j)⁻¹ ∈ O

variable {O ϖ} (hϖ : ϖ ∈ O) (hϖ0 : ϖ ≠ 0)
include hϖ hϖ0

omit hϖ hϖ0 in
theorem uni_one : IsUpperUnipotentIwahori O ϖ (1 : GL (Fin m) F) :=
  ⟨isIwahoriElement_one, fun i j h => by simp [Matrix.one_apply_ne (Fin.ne_of_gt h)], fun i => by simp⟩

omit hϖ hϖ0 in
theorem uni_mul {n n' : GL (Fin m) F} (h : IsUpperUnipotentIwahori O ϖ n) (h' : IsUpperUnipotentIwahori O ϖ n') : IsUpperUnipotentIwahori O ϖ (n * n') :=
  ⟨isIwahoriElement_mul h.1 h'.1, fun i j hij => by rw [Units.val_mul]; exact upperTriangular_mul_apply_eq_zero h.2.1 h'.2.1 i j hij,
    fun i => by rw [Units.val_mul, upperTriangular_mul_diag h.2.1 h'.2.1, h.2.2, h'.2.2, one_mul]⟩

theorem uni_inv {n : GL (Fin m) F} (h : IsUpperUnipotentIwahori O ϖ n) : IsUpperUnipotentIwahori O ϖ n⁻¹ := by
  refine ⟨isIwahoriElement_inv hϖ hϖ0 h.1, upperTriangular_inv₂ h.2.1, fun i => ?_⟩
  have e := upperTriangular_mul_diag h.2.1 (upperTriangular_inv₂ h.2.1) i
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq, h.2.2, one_mul] at e
  exact e.symm

theorem low_inv {l : GL (Fin m) F} (h : IsLowerTriangularIwahori O ϖ l) : IsLowerTriangularIwahori O ϖ l⁻¹ :=
  ⟨isIwahoriElement_inv hϖ hϖ0 h.1, lt_inv h.2⟩

omit hϖ hϖ0 in
theorem dom_mul {s t : GL (Fin m) F} (hs : IsDominantDiagonal O s) (ht : IsDominantDiagonal O t) : IsDominantDiagonal O (s * t) := by
  obtain ⟨d, hd, es, hs⟩ := hs
  obtain ⟨d', hd', et, ht⟩ := ht
  refine ⟨fun i => d i * d' i, fun i => mul_ne_zero (hd i) (hd' i), ?_, fun i j hij => ?_⟩
  · rw [Units.val_mul, es, et, diagonal_mul_diagonal]
  · rw [mul_inv, show d i * d' i * ((d j)⁻¹ * (d' j)⁻¹) = (d i * (d j)⁻¹) * (d' i * (d' j)⁻¹) by ring]
    exact mul_mem (hs i j hij) (ht i j hij)

omit hϖ hϖ0 in
theorem uni_entry {n : GL (Fin m) F} {d : Fin m → F} (hd : ∀ i, d i ≠ 0)
    (hdo : ∀ i j, i ≤ j → d i * (d j)⁻¹ ∈ O) (h : IsUpperUnipotentIwahori O ϖ n) (i j : Fin m) : d i * n.val i j * (d j)⁻¹ ∈ O := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [mul_right_comm]; exact mul_mem (hdo i j hij.le) (h.1 i j).1
  · rw [h.2.2, mul_one, mul_inv_cancel₀ (hd i)]; exact one_mem _
  · rw [h.2.1 i j hij]; simp

omit hϖ hϖ0 in
theorem conj_val {t n : GL (Fin m) F} {d : Fin m → F} (hd : ∀ i, d i ≠ 0) (et : t.val = diagonal d) (i j : Fin m) :
    (t * n * t⁻¹).val i j = d i * n.val i j * (d j)⁻¹ := by
  rw [Units.val_mul, Units.val_mul, et, diag_inv_val hd et, diag_conj_apply]

omit hϖ hϖ0 in
theorem conj_val' {t n : GL (Fin m) F} {d : Fin m → F} (hd : ∀ i, d i ≠ 0) (et : t.val = diagonal d) (i j : Fin m) :
    (t⁻¹ * n * t).val i j = (d i)⁻¹ * n.val i j * d j := by
  rw [Units.val_mul, Units.val_mul, et, diag_inv_val hd et, diag_conj_apply]

theorem conj_uni {t n : GL (Fin m) F} (ht : IsDominantDiagonal O t) (hn : IsUpperUnipotentIwahori O ϖ n) : IsUpperUnipotentIwahori O ϖ (t * n * t⁻¹) := by
  obtain ⟨d, hd, et, hdo⟩ := ht
  have hn' := uni_inv hϖ hϖ0 hn
  refine ⟨fun i j => ⟨?_, ?_, fun hij => ?_⟩, fun i j hij => ?_, fun i => ?_⟩
  · rw [conj_val hd et]; exact uni_entry hd hdo hn i j
  · rw [show (t * n * t⁻¹)⁻¹ = t * n⁻¹ * t⁻¹ by group, conj_val hd et]; exact uni_entry hd hdo hn' i j
  · rw [conj_val hd et, hn.2.1 i j hij]; simp
  · rw [conj_val hd et, hn.2.1 i j hij]; simp
  · rw [conj_val hd et, hn.2.2, mul_one, mul_inv_cancel₀ (hd i)]

omit hϖ hϖ0 in
theorem low_entry {l : GL (Fin m) F} {d : Fin m → F}
    (hdo : ∀ i j, i ≤ j → d i * (d j)⁻¹ ∈ O) (h : IsLowerTriangularIwahori O ϖ l) (i j : Fin m) :
    (d i)⁻¹ * l.val i j * d j ∈ O ∧ (j < i → (d i)⁻¹ * l.val i j * d j * ϖ⁻¹ ∈ O) := by
  rcases lt_or_ge i j with hij | hij
  · rw [h.2 i j hij]; simp
  · refine ⟨?_, fun hji => ?_⟩
    · rw [show (d i)⁻¹ * l.val i j * d j = (d j * (d i)⁻¹) * l.val i j by ring]
      exact mul_mem (hdo j i hij) (h.1 i j).1
    · rw [show (d i)⁻¹ * l.val i j * d j * ϖ⁻¹ = (d j * (d i)⁻¹) * (l.val i j * ϖ⁻¹) by ring]
      exact mul_mem (hdo j i hij) ((h.1 i j).2.2 hji)

theorem conj_low {t l : GL (Fin m) F} (ht : IsDominantDiagonal O t) (hl : IsLowerTriangularIwahori O ϖ l) : IsIwahoriElement O ϖ (t⁻¹ * l * t) := by
  obtain ⟨d, hd, et, hdo⟩ := ht
  have hl' := low_inv hϖ hϖ0 hl
  refine fun i j => ⟨?_, ?_, fun hij => ?_⟩
  · rw [conj_val' hd et]; exact (low_entry hdo hl i j).1
  · rw [show (t⁻¹ * l * t)⁻¹ = t⁻¹ * l⁻¹ * t by group, conj_val' hd et]; exact (low_entry hdo hl' i j).1
  · rw [conj_val' hd et]; exact (low_entry hdo hl i j).2 hij

omit hϖ hϖ0 in
theorem back_uni {t n : GL (Fin m) F} (ht : IsDominantDiagonal O t) (hn : IsUpperUnipotentIwahori O ϖ n) (h : IsIwahoriElement O ϖ (t⁻¹ * n * t)) :
    IsUpperUnipotentIwahori O ϖ (t⁻¹ * n * t) := by
  obtain ⟨d, hd, et, -⟩ := ht
  refine ⟨h, fun i j hij => ?_, fun i => ?_⟩
  · rw [conj_val' hd et, hn.2.1 i j hij]; simp
  · rw [conj_val' hd et, hn.2.2, mul_one, inv_mul_cancel₀ (hd i)]

end
end LocalMatrixDictionary
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight.LoLb

section
variable {K : Type} [Field K] (Ov : ValuationSubring K) (ϖ : Kˣ)
  (hm : (ϖ : K) ∈ Ov ∧ ((ϖ⁻¹ : Kˣ) : K) ∉ Ov)
  (hf : ∀ x : Kˣ, ∃ (k : ℤ) (u : Kˣ), (u : K) ∈ Ov ∧ ((u⁻¹ : Kˣ) : K) ∈ Ov ∧ x = ϖ ^ k * u)

def uniformizerInteger (hm : (ϖ : K) ∈ Ov ∧ ((ϖ⁻¹ : Kˣ) : K) ∉ Ov) : Ov := ⟨ϖ, hm.1⟩

include hm in
theorem not_isUnit_piOv : ¬ IsUnit (uniformizerInteger Ov ϖ hm) := by
  rintro ⟨w, hw⟩
  apply hm.2
  have h1 : ((w⁻¹ : Ovˣ) : Ov) * uniformizerInteger Ov ϖ hm = 1 := by rw [← hw, Units.inv_mul]
  have h2 : (((w⁻¹ : Ovˣ) : Ov) : K) * (ϖ : K) = 1 := by
    have := congrArg (fun z : Ov => (z : K)) h1
    simpa [uniformizerInteger] using this
  have h3 : ((ϖ⁻¹ : Kˣ) : K) = (((w⁻¹ : Ovˣ) : Ov) : K) := by
    rw [Units.val_inv_eq_inv_val]
    exact (eq_inv_of_mul_eq_one_left h2).symm
  rw [h3]
  exact ((w⁻¹ : Ovˣ) : Ov).2

include hm in
theorem piOv_ne_zero : uniformizerInteger Ov ϖ hm ≠ 0 := fun h => by
  have := congrArg (fun z : Ov => (z : K)) h
  simp [uniformizerInteger] at this

include hm hf in
theorem exists_eq_uniformizer_pow_mul_unit (x : Ov) (hx : (x : K) ≠ 0) : ∃ (a : ℕ) (w : Ovˣ), x = uniformizerInteger Ov ϖ hm ^ a * w := by
  obtain ⟨k, u, hu1, hu2, hk⟩ := hf (Units.mk0 _ hx)
  let w : Ovˣ := ⟨⟨u, hu1⟩, ⟨_, hu2⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · refine ⟨n, w, Subtype.ext ?_⟩
    have := congrArg Units.val hk
    simp only [Units.val_mk0, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val] at this
    simp [this, uniformizerInteger, w]
  · rcases n with _ | j
    · refine ⟨0, w, Subtype.ext ?_⟩
      have := congrArg Units.val hk
      simp only [Units.val_mk0, Nat.cast_zero, neg_zero, zpow_zero, one_mul] at this
      simp [this, w]
    · exfalso
      apply hm.2
      have h1 : (ϖ⁻¹ : Kˣ) = Units.mk0 _ hx * u⁻¹ * ϖ ^ j := by
        rw [hk]; group
      rw [h1, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
      exact mul_mem (mul_mem x.2 hu2) (pow_mem hm.1 _)

include hm in
theorem exp_le {a b : ℕ} (w w' : Ovˣ) (h : uniformizerInteger Ov ϖ hm ^ a * w ∣ uniformizerInteger Ov ϖ hm ^ b * w') : a ≤ b := by
  by_contra hab
  rw [not_le] at hab
  obtain ⟨c, hc⟩ := h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hne : uniformizerInteger Ov ϖ hm ^ b ≠ 0 := pow_ne_zero _ (piOv_ne_zero Ov ϖ hm)
  have h2 : (w' : Ov) = uniformizerInteger Ov ϖ hm * (uniformizerInteger Ov ϖ hm ^ j * w * c) := by
    apply mul_left_cancel₀ hne
    rw [hc]; ring
  apply not_isUnit_piOv Ov ϖ hm
  exact isUnit_of_dvd_unit ⟨_, h2⟩ w'.isUnit

include hm in
theorem one_add_unit (y : Ov) : IsUnit (uniformizerInteger Ov ϖ hm * y + 1) := by
  by_contra h
  have h1 : uniformizerInteger Ov ϖ hm * y + 1 ∈ IsLocalRing.maximalIdeal Ov := (IsLocalRing.mem_maximalIdeal _).2 h
  have h2 : uniformizerInteger Ov ϖ hm * y ∈ IsLocalRing.maximalIdeal Ov :=
    Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).2 (not_isUnit_piOv Ov ϖ hm))
  have h3 := Ideal.sub_mem _ h1 h2
  rw [add_sub_cancel_left] at h3
  exact (IsLocalRing.maximalIdeal.isMaximal Ov).ne_top ((Ideal.eq_top_iff_one _).2 h3)
end

end ChangeOfWeight.LoLb
end
end
section

noncomputable section
namespace ChangeOfWeight.LoLb

section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [Algebra ℚ_[p] K] (Ov : ValuationSubring K) {d : ℕ}
  (bs : Module.Basis (Fin d) ℚ_[p] K) (hint : ∀ x, x ∈ Ov ↔ ∀ i, ‖bs.repr x i‖ ≤ 1)

include hint in
theorem inv_p_not_mem₂ : ((p : K)⁻¹) ∉ Ov := by
  intro h
  have h1 : (bs.repr 1) ≠ 0 := by
    intro h0
    have := congrArg bs.repr.symm h0
    simp at this
  obtain ⟨i, hi⟩ : ∃ i, bs.repr 1 i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h1 (Finsupp.ext hc)
  have hpos : 0 < ‖bs.repr 1 i‖ := norm_pos_iff.2 hi
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖bs.repr 1 i‖) hp1
  have hmem : ((p : K)⁻¹) ^ k ∈ Ov := pow_mem h k
  have he : ((p : K)⁻¹) ^ k = ((p : ℚ_[p])⁻¹ ^ k) • (1 : K) := by
    rw [Algebra.smul_def, mul_one, map_pow, map_inv₀, map_natCast]
  rw [he] at hmem
  have hn := (hint _).1 hmem i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, norm_pow, norm_inv, Padic.norm_p, inv_inv] at hn
  have : 1 < (p : ℝ) ^ k * ‖bs.repr 1 i‖ := by
    rw [div_lt_iff₀ hpos] at hk
    exact hk
  linarith

include hint in
theorem res_p (M : ℕ) : ∃ (T : Type) (_ : Finite T) (r : Ov → T), ∀ x y, r x = r y →
    ∃ z : Ov, (x : K) - y = (p : K) ^ M * z := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  refine ⟨Fin d → ZMod (p ^ M), inferInstance,
    fun x i => PadicInt.toZModPow M ⟨bs.repr x i, (hint x).1 x.2 i⟩, fun x y hxy => ?_⟩
  have hc : ∀ i, ∃ c : ℤ_[p], bs.repr (x : K) i - bs.repr (y : K) i = (p : ℚ_[p]) ^ M * c := by
    intro i
    have h1 := congrFun hxy i
    let a : ℤ_[p] := ⟨bs.repr x i, (hint x).1 x.2 i⟩
    let b : ℤ_[p] := ⟨bs.repr y i, (hint y).1 y.2 i⟩
    have h2 : a - b ∈ RingHom.ker (PadicInt.toZModPow (p := p) M) := by
      rw [RingHom.mem_ker, map_sub]; exact sub_eq_zero.2 h1
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at h2
    obtain ⟨c, hc⟩ := h2
    refine ⟨c, ?_⟩
    have e1 : ((a - b : ℤ_[p]) : ℚ_[p]) = bs.repr x i - bs.repr y i := by rw [PadicInt.coe_sub]
    rw [← e1, ← hc, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, mul_comm]
  choose c hc using hc
  have hpM : ((p : ℚ_[p]) ^ M) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  let z : K := ((p : ℚ_[p]) ^ M)⁻¹ • ((x : K) - y)
  have hz : z ∈ Ov := by
    rw [hint]
    intro i
    simp only [z, map_smul, map_sub, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, hc i]
    rw [← mul_assoc, inv_mul_cancel₀ hpM, one_mul]
    exact PadicInt.norm_le_one _
  refine ⟨⟨z, hz⟩, ?_⟩
  simp only [z, Algebra.smul_def, map_inv₀, map_pow, map_natCast]
  have : (p : K) ^ M ≠ 0 := by
    have h0 : algebraMap ℚ_[p] K ((p : ℚ_[p]) ^ M) ≠ 0 := (map_ne_zero _).2 hpM
    simpa using h0
  field_simp
end

end ChangeOfWeight.LoLb
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalMatrixDictionary
namespace T
def IwahoriFactorisation₂ : Prop := ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : F) (m : ℕ) (g : GL (Fin m) F), ϖ ∈ O → ϖ⁻¹ ∉ O →
  (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O ∧ (j < i → g.val i j * ϖ⁻¹ ∈ O)) →
  ∃ n : GL (Fin m) F, (∀ i j, n.val i j ∈ O ∧ (n⁻¹).val i j ∈ O) ∧ (∀ i j, j < i → n.val i j = 0) ∧ (∀ i, n.val i i = 1) ∧
    ∀ i j, i < j → (n⁻¹ * g).val i j = 0
def ResFin : Prop := ∀ (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (LC : Classicality.LocalDataAtPrime p O E) (v : LC.V), Finite (LC.Ov v ⧸ Ideal.span {(⟨LC.ϖ v, (LC.mem v).1⟩ : LC.Ov v)})
end T
end LocalMatrixDictionary
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LoLq

theorem res_fin_of {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [Algebra ℚ_[p] K]
    (Ov : ValuationSubring K) (ϖ : Kˣ) (hm : (ϖ : K) ∈ Ov ∧ ((ϖ⁻¹ : Kˣ) : K) ∉ Ov)
    (hf : ∀ x : Kˣ, ∃ (k : ℤ) (u : Kˣ), (u : K) ∈ Ov ∧ ((u⁻¹ : Kˣ) : K) ∈ Ov ∧ x = ϖ ^ k * u)
    {d : ℕ} (bs : Module.Basis (Fin d) ℚ_[p] K) (hint : ∀ x, x ∈ Ov ↔ ∀ i, ‖bs.repr x i‖ ≤ 1) :
    Finite (Ov ⧸ Ideal.span {(⟨(ϖ : K), hm.1⟩ : Ov)}) := by
  classical
  have hp0 : ((p : Ov) : K) ≠ 0 := by
    have e1 : ((p : Ov) : K) = algebraMap ℚ_[p] K (p : ℚ_[p]) := by simp
    rw [e1]; exact (map_ne_zero _).2 (by exact_mod_cast hp.out.ne_zero)
  have hpnu : ¬ IsUnit (p : Ov) := by
    rintro ⟨u, hu⟩
    apply ChangeOfWeight.LoLb.inv_p_not_mem₂ Ov bs hint
    have h1 : ((p : K))⁻¹ = ((u⁻¹ : Ovˣ) : Ov) := by
      have h2 : ((u : Ov) : K) * (((u⁻¹ : Ovˣ) : Ov) : K) = 1 := by
        have h3 := Subtype.ext_iff.mp u.mul_inv
        rwa [MulMemClass.coe_mul, OneMemClass.coe_one] at h3
      rw [hu] at h2; push_cast at h2
      exact inv_eq_of_mul_eq_one_right h2
    rw [h1]; exact (((u⁻¹ : Ovˣ) : Ov)).2
  have hpin : (p : Ov) ∈ Ideal.span {(⟨(ϖ : K), hm.1⟩ : Ov)} := by
    obtain ⟨a, w, hw⟩ := ChangeOfWeight.LoLb.exists_eq_uniformizer_pow_mul_unit Ov ϖ hm hf (p : Ov) hp0
    rcases a with _ | a
    · exact absurd (by rw [hw, pow_zero, one_mul]; exact w.isUnit) hpnu
    · rw [hw, Ideal.mem_span_singleton]
      exact Dvd.dvd.mul_right (dvd_pow_self _ (Nat.succ_ne_zero a)) _
  obtain ⟨T, hT, r, hr⟩ := ChangeOfWeight.LoLb.res_p Ov bs hint 1
  let sec : (Ov ⧸ Ideal.span {(⟨(ϖ : K), hm.1⟩ : Ov)}) → Ov := fun q => (Ideal.Quotient.mk_surjective q).choose
  have hsec : ∀ q, Ideal.Quotient.mk _ (sec q) = q := fun q => (Ideal.Quotient.mk_surjective q).choose_spec
  refine Finite.of_injective (fun q => r (sec q)) fun q q' hq => ?_
  obtain ⟨z, hz⟩ := hr _ _ hq
  rw [← hsec q, ← hsec q', Ideal.Quotient.eq]
  have : sec q - sec q' = (p : Ov) * z := Subtype.ext (by
    rw [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, hz, pow_one]; rfl)
  rw [this]
  exact Ideal.mul_mem_right _ _ hpin

end LoLq
end ChangeOfWeight
end
end
