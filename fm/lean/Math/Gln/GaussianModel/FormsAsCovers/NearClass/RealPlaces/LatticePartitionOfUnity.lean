import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.Weights
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.LatticeAtlas

noncomputable section
namespace FormsAsCovers.Near.Copy
open Filter Topology Finset Tests.Global
open Infinity.Norm (Two)
open Infinity.Polar (pol)
open Tests.Flat (Label std)
open scoped Matrix.Norms.Operator
local notation "θ" => Real.smoothTransition

section
variable {E V ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {v w : E → ℝ} {a b R : ℝ}

theorem two_nonneg {x} (h : Two w x a) : 0 ≤ a := (norm_nonneg _).trans (h 0 (by simp))

theorem two_comp {L : V →L[ℝ] E} {x} (s : ContDiff ℝ 2 w) (h : Two w (L x) a) (one : 1 ≤ R) (le : ‖L‖ ≤ R) : Two (w ∘ L) x (a * R ^ 2) := fun i l => by
  have := two_nonneg h
  grw [L.iteratedFDeriv_comp_right s _ (mod_cast l), ContinuousMultilinearMap.norm_compContinuousLinearMap_le, h i l, prod_const, card_fin, le, pow_le_pow_right₀ one l]

theorem two_mul {x} (s : ContDiff ℝ 2 v) (t : ContDiff ℝ 2 w) (h : Two v x a) (k : Two w x b) : Two (fun x => v x * w x) x (4 * a * b) := fun i l => by
  have := two_nonneg h; have := two_nonneg k
  refine (norm_iteratedFDeriv_mul_le s t x (mod_cast l)).trans ((sum_le_sum (g := fun j => i.choose j * a * b) fun j m => ?_).trans ?_)
  · grw [h j (by grind), k _ (by omega)]
  · rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; gcongr; exact_mod_cast Nat.pow_le_pow_right two_pos l

theorem isGentle_of_support (s : ContDiff ℝ 2 w) (p : 0 ≤ a) (h : ∀ x, w x ≠ 0 → Two w x a) : IsGentle w a := by
  refine ⟨s, fun x i l => ?_⟩
  by_cases z : iteratedFDeriv ℝ i w x = 0
  · simpa [z]
  exact closure_minimal (fun x m => h x m i l) (isClosed_le (s.continuous_iteratedFDeriv (mod_cast l)).norm continuous_const) (support_iteratedFDeriv_subset i z)

namespace IsGentle
variable (h : IsGentle v a)
include h

theorem mono (l : a ≤ b) : IsGentle v b := ⟨h.1, fun x i m => (h.two x i m).trans l⟩

theorem add (k : IsGentle w b) : IsGentle (v + w) (a + b) := ⟨h.1.add k.1, fun x i l => by
  rw [iteratedFDeriv_add (h.1.of_le (mod_cast l)) (k.1.of_le (mod_cast l))]; exact norm_add_le_of_le (h.two x i l) (k.two x i l)⟩

theorem smul (c : ℝ) : IsGentle (c • v) (|c| * a) := ⟨h.1.const_smul c, fun x i l => by
  grw [iteratedFDeriv_const_smul_apply (h.1.of_le (mod_cast l)).contDiffAt, norm_smul, h.two x i l, Real.norm_eq_abs]⟩

end IsGentle

theorem isGentle_sum {w : ι → E → ℝ} (s : Finset ι) (h : ∀ i ∈ s, IsGentle (w i) a) : IsGentle (∑ i ∈ s, w i) (#s * a) := by
  induction s using Finset.cons_induction with
  | empty => exact isGentle_of_support contDiff_const (by simp) (by simp)
  | cons i s _ x => rw [forall_mem_cons] at h; rw [sum_cons]; exact (h.1.add (x h.2)).mono (by simp; linarith)

theorem exists_gentle (s : ContDiff ℝ 2 w) (c : HasCompactSupport w) : ∃ a > 0, IsGentle w a := by
  obtain ⟨a, p, h⟩ := ((eventually_gt_atTop 0).and ((Set.finite_Iic 2).eventually_all.2 fun i (l : i ≤ 2) =>
    let ⟨a, h⟩ := (c.iteratedFDeriv i).exists_bound_of_continuous (s.continuous_iteratedFDeriv (mod_cast l))
    (eventually_ge_atTop a).mono fun _ l x => (h x).trans l)).exists
  exact ⟨a, p, s, fun x i l => h i l x⟩

theorem exists_step : ∃ k : ℕ, ∀ R ≥ 2, ∀ w : E → ℝ, IsGentle w R → IsGentle (θ ∘ w) (R ^ k) := by
  obtain ⟨j, C, p, h⟩ := Infinity.Norm.temperate_step.norm_iteratedFDeriv_le_uniform 2
  refine (pol fun R => 2 * (C * (1 + R) ^ j) * R ^ 2).imp fun k le R two w g => .mono ⟨Real.smoothTransition.contDiff.comp g.1, fun x i l => ?_⟩ (le R two)
  refine (norm_iteratedFDeriv_comp_le (C := C * (1 + R) ^ j) (D := R) Real.smoothTransition.contDiff g.1 (mod_cast l) x
    (fun a m => by grw [h a (m.trans l), Real.norm_eq_abs, g.abs_le]) fun a o m => (g.two x a (m.trans l)).trans (le_self_pow₀ (by linarith) (by omega))).trans ?_
  gcongr
  exacts [mod_cast Nat.factorial_le l, by linarith]

end

variable {n N : ℕ} {h : Marked n N} {z : Lattices n N} {w : Label n → ℝ} {g : GL (Fin n) ℝ}

def about (h : Marked n N) (g : GL (Fin n) ℝ) : Lattices n N := ((h.1 * g, h.2) : Marked n N)

def push (h : Marked n N) (w : Label n → ℝ) (z : Lattices n N) : ℝ := ∑' g : {g // about h g = z}, w (columns g.1)

def Narrow (w : Label n → ℝ) : Prop := ∀ g, w (columns g) ≠ 0 → ‖g - 1‖ ≤ 5⁻¹

theorem push_ne (ne : push h w z ≠ 0) : ∃ g, about h g = z ∧ w (columns g) ≠ 0 := by
  contrapose! ne; exact (tsum_congr fun g : {g // about h g = z} => ne g.1 g.2).trans tsum_zero

def columnsL : Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] Label n :=
  LinearEquiv.toContinuousLinearEquiv ⟨⟨⟨columns, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun y => (Matrix.of y).transpose, fun _ => rfl, fun _ => rfl⟩

variable [NeZero n]

theorem Narrow.push_eq (k : Narrow w) (l : ‖g.1 - 1‖ ≤ 5⁻¹) : push h w (about h g) = w (columns g) := by
  refine tsum_eq_single (⟨g, rfl⟩ : {x // about h x = about h g}) fun ⟨x, e⟩ => not_imp_comm.1 fun ne => ?_
  obtain ⟨γ, eq, -⟩ := lattice_eq.1 e.symm
  obtain rfl : x = g * intCastGL ℝ γ := by simpa [mul_assoc] using eq
  simp [eq_of_near (γ' := 1) (k _ ne) (by simpa)]

variable (n) in
theorem exists_count : ∃ k : ℕ, ∀ R ≥ (2 : ℝ), ∃ s : Finset (GL (Fin n) ℤ), #s ≤ R ^ k ∧ ∀ γ, γ ∈ s ↔ ‖(intCastGL ℝ γ).1‖ ≤ R := by
  refine (Infinity.Polar.exists_net (Matrix (Fin n) (Fin n) ℝ)).imp fun k net R two => ?_
  obtain ⟨s, card, near⟩ := net R two (fun γ : {γ : GL (Fin n) ℤ // ‖(intCastGL ℝ γ).1‖ ≤ R} => (intCastGL ℝ γ.1).1) (·.2)
  refine ⟨s.map (.subtype _), by simpa, fun γ => ⟨s.property_of_mem_map_subtype, fun l => mem_map.2 ((near ⟨γ, l⟩).imp fun δ => .imp_right fun l => ?_)⟩⟩
  ext i j
  have : |(γ i j - δ.1 i j : ℝ)| < 1 := ((entry_le _ i j).trans l).trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  exact (sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))).symm

theorem Narrow.exists_chart (k : Narrow w) {a} (gentle : IsGentle w a) : ∃ j : ℕ, ∀ R ≥ 2, ∀ h x : Marked n N, size h.1 ≤ R → size x.1 ≤ R →
    ∃ v : Label n → ℝ, IsGentle v (R ^ j) ∧ ∀ g : GL (Fin n) ℝ, ‖g.1 - 1‖ ≤ 5⁻¹ → push h w (about x g) = v (columns g.1) := by
  classical
  obtain ⟨c, count⟩ := exists_count n
  obtain ⟨A, pA, lA⟩ := (columnsL (n := n)).toContinuousLinearMap.bound
  obtain ⟨B, pB, lB⟩ := (columnsL (n := n)).symm.toContinuousLinearMap.bound
  have := two_nonneg (gentle.two 0)
  refine (pol fun R => (2 * R * R * 2) ^ c * (a * (1 + A * B * R * R * (2 * R * R * 2)) ^ 2)).imp fun j le R two h x lh lx => ?_
  obtain ⟨s, card, mem⟩ := count (2 * R * R * 2) (by nlinarith)
  rw [size, max_le_iff] at lh lx
  let L (γ) : Label n →L[ℝ] Label n := columnsL.toContinuousLinearMap ∘L
    ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) (h.1⁻¹.1 * x.1.1) (intCastGL ℝ γ).1 ∘L columnsL.symm.toContinuousLinearMap
  refine ⟨_, (isGentle_sum (w := fun γ => w ∘ L γ) (a := a * (1 + A * B * R * R * (2 * R * R * 2)) ^ 2) {γ ∈ s | h.2 = x.2 * intCastGL _ γ} fun γ m =>
    ⟨gentle.1.comp (L γ).contDiff, fun y => two_comp gentle.1 (gentle.two _) (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_of_le zero_le_one ((L γ).opNorm_le_bound (by positivity) fun y => (lA _).trans ?_))⟩).mono (by grw [card_filter_le, card, le R two]), fun g l => ?_⟩
  · exact (mul_le_mul_of_nonneg_left (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le lh.2 lx.1) (lB y)) ((mem γ).1 (mem_filter.1 m).1)) pA.le).trans_eq (by ring)
  rw [Finset.sum_apply]
  show _ = ∑ γ ∈ _, w (columns (h.1⁻¹ * x.1 * g * intCastGL ℝ γ).1)
  by_cases zero : push h w (about x g) = 0
  · refine zero.trans (sum_eq_zero fun γ m => not_not.1 fun ne => ne ?_).symm
    rw [← k.push_eq (h := h) (k _ ne), ← zero]
    refine congrArg _ (Eq.symm ?_); rw [about, about, lattice_eq]
    exact ⟨γ, by simp [mul_assoc], (mem_filter.1 m).2⟩
  obtain ⟨y, e, ne⟩ := push_ne zero
  obtain ⟨γ, eq, cell⟩ := lattice_eq.1 e.symm
  have bound := norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (max_le_iff.1 (size_le (l.trans (by norm_num)))).2 lx.2) lh.1)
    (max_le_iff.1 (size_le (g := y) ((k _ ne).trans (by norm_num)))).1
  rw [← e, k.push_eq (k _ ne)]
  obtain rfl : y = h.1⁻¹ * x.1 * g * intCastGL ℝ γ := by simpa [mul_assoc, eq_inv_mul_iff_mul_eq] using eq
  simp only [← Units.val_mul, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left] at bound
  exact (sum_eq_single_of_mem γ (mem_filter.2 ⟨(mem γ).2 (by linarith), cell⟩) fun δ _ => not_imp_comm.1 fun x => eq_of_near (k _ x) (k _ ne)).symm

theorem Narrow.exists_cutoffs (k : Narrow w) {a} (gentle : IsGentle w a) (pos : ∀ y, 0 ≤ w y) (h : ℕ → Marked n N) (le : ∀ i : ℕ, size (h i).1 ≤ i + 1) :
    ∃ (j : ℕ) (χ : ℕ → Label n → ℝ), (∀ i : ℕ, IsGentle (χ i) ((i + 2) ^ j)) ∧ (∀ i y, χ i y ≠ 0 → w y ≠ 0) ∧
      ∀ l g, w (columns g.1) = 1 → (∀ i y, χ i (columns y.1) ≠ 0 → about (h i) y = about (h l) g → i ≤ l) ∧
        HasSum (fun i => push (h i) (χ i) (about (h l) g)) 1 := by
  obtain ⟨c, chart⟩ := k.exists_chart (N := N) gentle
  obtain ⟨d, step⟩ := exists_step (E := Label n)
  obtain ⟨j, bound⟩ := pol fun R => 2 * (2 + R * R ^ c + a) ^ d
  have two (i : ℕ) : (2 : ℝ) ≤ i + 2 := by simp
  choose! v hv eq using fun (i l : ℕ) (m : l ∈ range i) => chart _ (two i) (h l) (h i)
    (by linarith [le l, Nat.cast_lt (α := ℝ).2 (mem_range.1 m)]) (by linarith [le i])
  let χ i := θ ∘ (∑ l ∈ range i, v i l + w) + (-1 : ℝ) • θ ∘ ∑ l ∈ range i, v i l
  let S i z := ∑ l ∈ range i, push (h l) w z
  have supp i y : χ i y ≠ 0 → w y ≠ 0 := mt fun z => by simp [χ, z]
  have narrow i : Narrow (χ i) := fun g ne => k g (supp _ _ ne)
  have part i z : push (h i) (χ i) z = θ (S (i + 1) z) - θ (S i z) := by
    by_cases! x : ∃ g, about (h i) g = z ∧ w (columns g) ≠ 0
    · obtain ⟨g, rfl, ne⟩ := x
      rw [(narrow i).push_eq (k _ ne)]
      simp [χ, S, sum_range_succ, k.push_eq (k _ ne), sum_congr rfl fun l m => eq i l m g (k _ ne), sub_eq_add_neg]
    rw [not_not.1 (mt push_ne fun ⟨g, e, ne⟩ => supp i _ ne (x g e))]
    simp [S, sum_range_succ, not_not.1 (mt (push_ne (h := h i) (w := w) (z := z)) fun ⟨g, e, ne⟩ => ne (x g e))]
  refine ⟨j, χ, fun i => ?_, supp, fun l g one => ?_⟩
  · have := two_nonneg (gentle.two 0); have : (0 : ℝ) ≤ (i + 2) ^ c := by positivity
    have sum := isGentle_sum _ (hv i)
    replace step := step (2 + (i + 2) * (i + 2) ^ c + a) (by nlinarith [two i])
    rw [card_range] at sum
    exact ((step _ ((sum.add gentle).mono (by linarith))).add ((step _ (sum.mono (by linarith))).smul _)).mono (by rw [abs_neg, abs_one]; linarith [bound _ (two i)])
  have full i (lt : l < i) : θ (S i (about (h l) g)) = 1 := Real.smoothTransition.one_of_one_le <| by
    rw [← one, ← k.push_eq (h := h l) (k _ (one ▸ one_ne_zero))]
    exact single_le_sum (f := fun i => push (h i) w _) (fun _ _ => tsum_nonneg fun _ => pos _) (mem_range.2 lt)
  have zero i (lt : l < i) : push (h i) (χ i) (about (h l) g) = 0 := by rw [part, full _ lt, full _ (by omega), sub_self]
  refine ⟨fun i y ne e => not_lt.1 fun lt => ne (by rw [← (narrow i).push_eq (h := h i) (narrow i _ ne), e, zero i lt]), ?_⟩
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := range (l + 1)) fun i m => zero i (by simpa using m)
  simp only [part]
  rw [sum_range_sub fun i => θ (S i _), full _ l.lt_succ_self]; simp [S]

end FormsAsCovers.Near.Copy
