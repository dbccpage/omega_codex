import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.HermiteSchurForm
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.ExcessChernNumber
import Gln.GaussianModel.Ramanujan.Primitive.LatticeCount

noncomputable section
namespace RamanujanBound.Gram
open Finset RamanujanBound.Lat
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  {n : ℕ} {A B : Lat O K n}

def Meets (A B : Lat O K n) : Prop := (A ⊔ B).scale 1 ≤ A ⊓ B ∧ ((A ⊔ B).scale 1).level ≤ 0 ∧ 0 < (A ⊓ B).level

open Classical in
def meet (r : ℚ) (A B : Lat O K n) : ℚ :=
  (-r) ^ (A.level + B.level - n - 1) *
    if Meets A B then number (residues O) (-((A ⊔ B).scale 1).level).toNat ((A ⊓ B).level - 1).toNat else 0

theorem weight_sub (q : ℚ) (t l : ℤ) : weight q t (t - l) = -weight q t l := by
  rw [weight, weight, ← neg_mul]; congr 1
  · push_cast; ring
  · congr 1; ring

variable [Finite (IsLocalRing.ResidueField O)]

theorem Meets.mem (h : Meets A B) : B ∈ between (A.scale 1) (A.scale (-1)) B.level :=
  mem_between.2 ⟨(scale_le_scale.2 le_sup_left).trans (h.1.trans inf_le_right),
    scale_le_scale (a := 1) |>.1 (by simpa using (scale_le_scale.2 le_sup_right).trans (h.1.trans inf_le_left)), rfl⟩

open Classical in
theorem sum_weight (s : B.scale 1 ≤ A) {M : ℕ} (top : B.level ≤ M) :
    ∑ l ∈ range M, weight (residues O) (A.level + B.level) (l + 1) * #(between A B (l + 1)) =
      -if A ≤ B ∧ A.level ≤ 0 ∧ 0 < B.level then number (residues O) (-A.level).toNat (B.level - 1).toNat else 0 := by
  by_cases h : A ≤ B; swap
  · simp only [between, Icc_eq_empty h]; simp [h]
  by_cases hB : 0 < B.level; swap
  · simp only [hB, and_false, ite_false, neg_zero]
    exact sum_eq_zero fun l _ => by rw [between_eq_empty (by omega)]; simp
  obtain ⟨d, e⟩ := Int.le.dest (level_mono h)
  let F (l : ℤ) := weight (residues O) (A.level + B.level) l * #(between A B l)
  have val (j : ℕ) : F (A.level + j) = weight (residues O) (A.level + B.level) (A.level + j) * qBinom (residues O : ℚ) d j := by
    simp [F, card_between_eq_qBinom h s e.symm rfl]
  have total : ∑ j ∈ range (d + 1), F (A.level + j) = 0 := by
    rw [← self_eq_neg, ← sum_neg_distrib, ← sum_range_reflect]
    refine sum_congr rfl fun j m => ?_
    rw [mem_range] at m
    rw [val, val, ← neg_mul, ← weight_sub, qBinom_symm _ (j := j) (by omega)]; congr 2; omega
  have supp {l} (ne : F l ≠ 0) : A.level ≤ l ∧ l ≤ B.level := by
    by_contra h
    exact ne (by simp only [F]; rw [between_eq_empty (by omega)]; simp)
  have : ∑ l ∈ range M, F (l + 1) = ∑ j ∈ range (d + 1) with 0 < A.level + (j : ℕ), F (A.level + j) := by
    refine sum_bij_ne_zero (fun l _ _ => (l + 1 - A.level).toNat) (fun l _ ne => ?_) (fun l _ ne l' _ ne' => ?_)
      (fun j m ne => ⟨(A.level + j - 1).toNat, ?_⟩) fun l _ ne => ?_
    · have := supp ne; simp only [mem_filter, mem_range]; omega
    · have := supp ne; have := supp ne'; omega
    · simp only [mem_filter, mem_range] at m ⊢
      exact ⟨by omega, by convert ne using 2; omega, by omega⟩
    · have := supp ne; congr 1; omega
  rw [← sum_filter_add_sum_filter_not _ fun j : ℕ => 0 < A.level + j, ← this, add_eq_zero_iff_eq_neg] at total
  rw [total, neg_inj]
  split_ifs with c
  · refine sum_congr (by ext; simp only [mem_filter, mem_range]; omega) fun j _ => ?_
    rw [val]; congr 2 <;> omega
  · rw [filter_eq_empty_iff.2 (by grind), sum_empty]

variable (O n) in
def scaling (r : ℚ) (x : ℕ) : ℝ := (-r) ^ x * √(residues O) ^ ((x + 1) * (n - (x + 1)))

theorem residues_ne : residues O ≠ 0 := Nat.card_pos.ne'

theorem scaling_ne {r : ℚ} (hr : r ≠ 0) (x) : scaling O n r x ≠ 0 := by simp [scaling, hr, residues_ne]

theorem sum_meet {V : Type*} [AddCommGroup V] [Module ℂ V] {f : Lat O K n → V} {α : Fin n → ℂ} (h : IsEigen α f) {r : ℚ} (hr : r ≠ 0)
    {x y : ℕ} (hx : x < n) (hy : y < n) (e : A.level = y + 1) :
    ∑ B ∈ between (A.scale 1) (A.scale (-1)) (x + 1), (meet r A B : ℂ) • f B =
      (scaling O n r y * scaling O n r x * form α y x / (-r) ^ (n - 1) : ℂ) • f A := by
  let t : ℤ := x + y + 2 - n
  have one B (m : B ∈ between (A.scale 1) (A.scale (-1)) (x + 1)) : meet r A B = ∑ l ∈ range (min x y + 1),
      (-(-r) ^ (t - 1) * weight (residues O) t (l + 1)) * #(between ((A ⊔ B).scale 1) (A ⊓ B) (l + 1)) := by
    have m := (mem_between.1 m).2.2
    have l₁ := level_mono (inf_le_left : A ⊓ B ≤ A)
    have l₂ := level_mono (inf_le_right : A ⊓ B ≤ B)
    have l₃ := level_sup_add_inf A B
    have := sum_weight (A := (A ⊔ B).scale 1) (B := A ⊓ B) (scale_le_scale.2 inf_le_sup) (M := min x y + 1) (by omega)
    rw [show ((A ⊔ B).scale 1).level + (A ⊓ B).level = t by simp only [level_scale, t]; omega] at this
    simp only [mul_assoc, ← mul_sum, this, neg_mul_neg, meet, Meets]
    congr 1
    · congr 1; omega
    · congr
  rw [sum_congr rfl fun B m => by rw [one B m]]
  simp only [Rat.cast_sum, sum_smul, form, mul_sum, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun l m => ?_
  rw [mem_range] at m
  have := h.down_up (x - l) (y - l) A
  rw [show A.level - (y - l : ℕ) = l + 1 by omega, show (l + 1 + (x - l : ℕ) : ℤ) = x + 1 by omega] at this
  simp only [Rat.cast_mul _ (Nat.cast _), Rat.cast_natCast, mul_smul _ (Nat.cast _), Nat.cast_smul_eq_nsmul, ← smul_sum, this]
  rw [smul_smul]; congr 1
  have r0 : (-r : ℂ) ≠ 0 := by simpa
  have sq : (residues O : ℂ) = (√(residues O) : ℂ) ^ 2 := by norm_cast; simp
  have s0 : (√(residues O) : ℂ) ≠ 0 := by simp [residues_ne]
  have p₁ : (-r : ℂ) ^ (t - 1) = (-r) ^ y * (-r) ^ x / (-r) ^ (n - 1) := by
    simp only [← zpow_natCast, ← zpow_add₀ r0, ← zpow_sub₀ r0]; congr 1; omega
  simp only [weight, heckeValue, scaling]; push_cast
  rw [p₁, sq]
  generalize (√(residues O) : ℂ) = σ at s0
  have p₂ : (σ ^ 2) ^ ((l + 1) * (l + 1 - t)) * σ ^ ((x - l) * (n - (x - l))) * σ ^ ((y - l) * (n - (y - l))) =
      σ ^ ((y + 1) * (n - (y + 1))) * σ ^ ((x + 1) * (n - (x + 1))) := by
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ s0]; congr 1
    simp (disch := omega) only [Nat.cast_mul, Nat.cast_sub, t]; push_cast; ring
  have : (t : ℂ) = x + y + 2 - n := by simp [t]
  rw [this]
  linear_combination (-r : ℂ) ^ y * (-r) ^ x / (-r) ^ (n - 1) * (n - x - y + 2 * l) * esym α (x - l) * esym α⁻¹ (y - l) * p₂
end RamanujanBound.Gram
