import Gln.GaussianModel.SteinbergRankThree.Separation.WeilNumbers.Defs
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalPlaces

noncomputable section
namespace SteinbergRankThree.Gauss.Parabolic
open Filter Topology Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem prime_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem tendsto_cube : Tendsto (fun j : ℕ => ((p : ℚ_[p]) ^ 3) ^ j) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one (by simp))

def wt (i k : Fin 3) : ℤ := (if i = 0 then 1 else 0) - if k = 0 then 1 else 0

theorem conj_slope (m : SL(3, ℚ_[p])) (i k) :
    (Separation.slope p * m * (Separation.slope p)⁻¹) i k = ((p : ℚ_[p]) ^ 3) ^ wt i k * m i k := by
  have n := prime_ne (p := p)
  have e := congrArg (fun g : SL(3, ℚ_[p]) => g.1 i k) (inv_mul_cancel_right (Separation.slope p * m) (Separation.slope p))
  generalize Separation.slope p * m * (Separation.slope p)⁻¹ = g at e
  simp only [Matrix.SpecialLinearGroup.coe_mul] at e
  simp only [Separation.slope, mul_diagonal, diagonal_mul] at e
  fin_cases i <;> fin_cases k <;> simp [wt, -mul_eq_mul_left_iff] at e ⊢ <;> field_simp at e <;> (try field_simp) <;> linear_combination e

theorem conj_slope_zpow (j : ℤ) (m : SL(3, ℚ_[p])) (i k) :
    (Separation.slope p ^ j * m * (Separation.slope p ^ j)⁻¹) i k = ((p : ℚ_[p]) ^ 3) ^ (j * wt i k) * m i k := by
  have n := pow_ne_zero 3 (prime_ne (p := p))
  have step (j : ℤ) : Separation.slope p ^ (j + 1) * m * (Separation.slope p ^ (j + 1))⁻¹ =
    Separation.slope p * (Separation.slope p ^ j * m * (Separation.slope p ^ j)⁻¹) * (Separation.slope p)⁻¹ := by group
  induction j with
  | zero => simp
  | succ j h => rw [step, conj_slope, h, ← mul_assoc, ← zpow_add₀ n]; ring_nf
  | pred j h =>
    apply mul_left_cancel₀ (zpow_ne_zero (wt i k) n)
    rw [← conj_slope, ← step, sub_add_cancel, h, ← mul_assoc, ← zpow_add₀ n]; ring_nf

variable [Datum] (s : Split ℚ_[p])

def slopeAt : G := s.sl (Separation.slope p)

def levi : Subgroup G := Subgroup.centralizer {slopeAt s}

def unip (x y : ℚ_[p]) : G := s.sl ⟨!![1, 0, 0; x, 1, 0; y, 0, 1], by simp [det_fin_three]⟩

def IsParabolic (g : G) : Prop := s.slAt g 0 1 = 0 ∧ s.slAt g 0 2 = 0

variable {s} {g m : G} {x y x' y' : ℚ_[p]} {α : Type*} {l : Filter α}

theorem isClosed_levi : IsClosed (levi s : Set G) := Set.isClosed_centralizer _

theorem mem_levi_iff_commute : g ∈ levi s ↔ Commute g (slopeAt s) := Subgroup.mem_centralizer_singleton_iff

theorem slopeAt_mem : slopeAt s ∈ levi s := mem_levi_iff_commute.2 rfl

theorem sl_conj (c) (g : G) : s.sl c * g * (s.sl c)⁻¹ = s.sl (c * s.slAt g * c⁻¹ * (s.slAt g)⁻¹) * g := by
  rw [show c * s.slAt g * c⁻¹ * (s.slAt g)⁻¹ = c * (s.slAt g * c⁻¹ * (s.slAt g)⁻¹) by group, map_mul, ← s.conj_sl, map_inv]; group

theorem entry_conj (j : ℤ) (g : G) (i k) :
    s.slAt (slopeAt s ^ j * g * (slopeAt s ^ j)⁻¹) i k = ((p : ℚ_[p]) ^ 3) ^ (j * wt i k) * s.slAt g i k := by
  rw [← conj_slope_zpow]; simp only [slopeAt, map_mul, map_inv, map_zpow, s.slAt_sl]

theorem mem_levi : g ∈ levi s ↔ ∀ i k, wt i k ≠ 0 → s.slAt g i k = 0 := by
  rw [mem_levi_iff_commute]
  refine ⟨fun h i k n => ?_, fun h => ?_⟩
  · have e := entry_conj (s := s) 1 g i k
    rw [zpow_one, h.symm.mul_inv_cancel, one_mul] at e
    by_contra z
    have := congrArg Padic.valuation (mul_right_cancel₀ z ((one_mul _).trans e))
    simp [n] at this
  · have e : Separation.slope p * s.slAt g * (Separation.slope p)⁻¹ = s.slAt g := by
      ext i k; rw [conj_slope]
      by_cases z : wt i k = 0
      · rw [z, zpow_zero, one_mul]
      · rw [h i k z, mul_zero]
    exact (mul_inv_eq_iff_eq_mul.1 (by rw [slopeAt, sl_conj, e]; simp)).symm

theorem mem_levi_iff : g ∈ levi s ↔ s.slAt g 0 1 = 0 ∧ s.slAt g 0 2 = 0 ∧ s.slAt g 1 0 = 0 ∧ s.slAt g 2 0 = 0 := by
  simp [mem_levi, Fin.forall_fin_succ, wt, and_assoc]

theorem mem_levi_iff_single : g ∈ levi s ↔ Commute (s.mat g.1.1) (single 0 0 1) := by
  simp [mem_levi_iff, commute_iff_eq, ← Matrix.ext_iff, Fin.forall_fin_succ, eq_comm (a := (0 : ℚ_[p])), and_assoc]

theorem corner_ne (h : m ∈ levi s) : s.slAt m 0 0 ≠ 0 := fun z => by
  have d := (s.slAt m).2
  rw [det_fin_three, z, (mem_levi_iff.1 h).1, (mem_levi_iff.1 h).2.1] at d; simp at d

@[fun_prop] theorem continuous_entry (i k) : Continuous fun g : G => s.slAt g i k := (continuous_subtype_val.comp s.continuous_slAt).matrix_elem i k

theorem val_unip : (s.slAt (unip s x y)).1 = !![1, 0, 0; x, 1, 0; y, 0, 1] := congrArg Subtype.val (s.slAt_sl _)

theorem unip_eq {c : SL(3, ℚ_[p])} (h : c.1 = !![1, 0, 0; x, 1, 0; y, 0, 1]) : s.sl c = unip s x y := congrArg s.sl (Subtype.ext h)

theorem sl_unip : s.sl (s.slAt (unip s x y)) = unip s x y := unip_eq val_unip

theorem unip_mul : unip s x y * unip s x' y' = unip s (x + x') (y + y') := by
  rw [← sl_unip, ← sl_unip (x := x'), ← map_mul]; exact unip_eq (by rw [Matrix.SpecialLinearGroup.coe_mul, val_unip, val_unip]; simp)

@[simp] theorem unip_zero : unip s 0 0 = 1 := (unip_eq (c := 1) one_fin_three).symm.trans (map_one _)

theorem unip_inv : (unip s x y)⁻¹ = unip s (-x) (-y) := inv_eq_of_mul_eq_one_right (by simp [unip_mul])

theorem eq_zero_of_unip (h : unip s x y = 1) : x = 0 := by
  have := congrFun₂ (val_unip (s := s) (x := x) (y := y)) 1 0
  rw [h, map_one] at this; simpa using this.symm

@[fun_prop] theorem continuous_unip [TopologicalSpace α] {x y : α → ℚ_[p]} (a : Continuous x) (b : Continuous y) :
    Continuous fun t => unip s (x t) (y t) :=
  s.continuous_sl.comp (.subtype_mk (continuous_matrix fun i k => by fin_cases i <;> fin_cases k <;> simp <;> fun_prop) _)

theorem conj_unip (h : m ∈ levi s) : m * unip s x y * m⁻¹ =
    unip s ((s.slAt m 1 1 * x + s.slAt m 1 2 * y) / s.slAt m 0 0) ((s.slAt m 2 1 * x + s.slAt m 2 2 * y) / s.slAt m 0 0) := by
  have n := corner_ne h
  obtain ⟨a, b, c, d⟩ := mem_levi_iff.1 h
  rw [← sl_unip, s.conj_sl]
  refine (congrArg s.sl (mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_))).trans sl_unip
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, val_unip, val_unip]
  generalize s.slAt m = M at *
  ext i k; fin_cases i <;> fin_cases k <;> simp [mul_apply, Fin.sum_univ_three, *]

theorem slope_unip (j : ℕ) :
    slopeAt s ^ j * unip s x y * (slopeAt s ^ j)⁻¹ = unip s (x / ((p : ℚ_[p]) ^ 3) ^ j) (y / ((p : ℚ_[p]) ^ 3) ^ j) := by
  rw [← sl_unip, s.conj_sl, ← map_inv, ← map_mul, ← map_mul, ← zpow_natCast]
  refine unip_eq (Matrix.ext fun i k => ?_)
  rw [entry_conj, val_unip]; fin_cases i <;> fin_cases k <;> simp [wt, div_eq_inv_mul]

theorem tendsto_conj [l.NeBot] {w : α → G} {j : α → ℤ} (t : Tendsto w l (𝓝 g))
    (h : ∀ i k, wt i k ≠ 0 → Tendsto (fun a => ((p : ℚ_[p]) ^ 3) ^ (j a * wt i k) * s.slAt (w a) i k) l (𝓝 0)) :
    ∃ m ∈ levi s, Tendsto (fun a => slopeAt s ^ j a * w a * (slopeAt s ^ j a)⁻¹) l (𝓝 m) ∧
      (∀ i k, wt i k = 0 → s.slAt m i k = s.slAt g i k) ∧ (g ∈ levi s → m = g) := by
  let c a := s.slAt (slopeAt s ^ j a * w a * (slopeAt s ^ j a)⁻¹)
  let M : M3 ℚ_[p] := of fun i k => if wt i k = 0 then s.slAt g i k else 0
  have u : Tendsto (fun a => (c a).1) l (𝓝 M) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => by
    simp only [c, M, entry_conj, of_apply]
    split
    · next z => simpa only [z, mul_zero, zpow_zero, one_mul, Function.comp_def] using ((continuous_entry i k).tendsto g).comp t
    · next z => exact h i k z
  let M' : SL(3, ℚ_[p]) := ⟨M, (isClosed_eq continuous_id.matrix_det continuous_const).mem_of_tendsto u (.of_forall fun a => (c a).2)⟩
  have v : Tendsto c l (𝓝 M') := tendsto_subtype_rng.2 u
  have e : s.slAt (s.sl (M' * (s.slAt g)⁻¹) * g) = M' := by rw [map_mul, s.slAt_sl, inv_mul_cancel_right]
  refine ⟨s.sl (M' * (s.slAt g)⁻¹) * g, mem_levi.2 fun i k z => by rw [e]; exact ite_eq_right z, ?_, 
    fun i k z => by rw [e]; exact ite_eq_left z, fun h => ?fix⟩
  case fix =>
    rw [show M' = s.slAt g from Subtype.ext (Matrix.ext fun i k => ite_eq_left_iff.2 fun z => (mem_levi.1 h i k z).symm), mul_inv_cancel, map_one, one_mul]
  refine (((s.continuous_sl.tendsto _).comp (v.mul ((s.continuous_slAt.tendsto _).comp t).inv)).mul t).congr fun a => ?_
  rw [slopeAt, ← map_zpow, sl_conj]; simp [c, slopeAt]

theorem tendsto_middle [l.NeBot] {w : α → G} {j : α → ℕ} (n : Tendsto j l atTop) (t : Tendsto w l (𝓝 g))
    (u : Tendsto (fun a => slopeAt s ^ (2 * j a) * w a * (slopeAt s ^ (2 * j a))⁻¹) l (𝓝 m)) :
    ∃ m ∈ levi s, Tendsto (fun a => slopeAt s ^ j a * w a * (slopeAt s ^ j a)⁻¹) l (𝓝 m) := by
  obtain ⟨m, a, b, -⟩ := tendsto_conj (s := s) (j := fun a => j a) t fun i k z => by
    have c := (tendsto_cube (p := p)).comp n
    obtain e | e : wt i k = 1 ∨ wt i k = -1 := by revert i k; decide
    · simpa [e] using c.mul (((continuous_entry (s := s) i k).tendsto _).comp t)
    · have := c.mul (((continuous_entry (s := s) i k).tendsto _).comp u)
      rw [zero_mul] at this
      refine this.congr fun a => ?_
      simp only [Function.comp]
      rw [← zpow_natCast (slopeAt s), entry_conj, e, ← mul_assoc, ← zpow_natCast _ (j a), ← zpow_add₀ (pow_ne_zero 3 prime_ne)]
      congr 2; push_cast; ring
  exact ⟨m, a, by simpa using b⟩

theorem IsParabolic.tendsto (h : IsParabolic s g) : ∃ m ∈ levi s,
    Tendsto (fun j : ℕ => slopeAt s ^ (-j : ℤ) * g * (slopeAt s ^ (-j : ℤ))⁻¹) atTop (𝓝 m) ∧
      (∀ i k, wt i k = 0 → s.slAt m i k = s.slAt g i k) ∧ (g ∈ levi s → m = g) :=
  tendsto_conj tendsto_const_nhds fun i k z => by
    obtain e | ⟨rfl, rfl | rfl⟩ : wt i k = -1 ∨ i = 0 ∧ (k = 1 ∨ k = 2) := by revert i k; decide
    · simpa [e] using (tendsto_cube (p := p)).mul_const (s.slAt g i k)
    · simp only [h.1, mul_zero, tendsto_const_nhds]
    · simp only [h.2, mul_zero, tendsto_const_nhds]

theorem slopeAt_pow (n : ℕ) : slopeAt s ^ n = s.sl (Separation.slope p ^ n) := (map_pow ..).symm

attribute [irreducible] slopeAt unip

end SteinbergRankThree.Gauss.Parabolic
