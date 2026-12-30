import Gln.GaussianModel.SteinbergRankThree.Frobenius.ProjectivePlane.Defs
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SteinbergFormLemmas

namespace SteinbergRankThree.Frobenius.Unif
open Finset Matrix IsUltrametricDist
noncomputable section

section
variable {ι κ H A : Type*} [Fintype ι] [Fintype κ] [Group H] [AddCommMonoid A]

theorem sum_eq_of_rel {f : ι → A} {g : κ → A} (R : ι → κ → Prop) (a : ∀ i, ∃! j, R i j) (b : ∀ j, ∃! i, R i j)
    (e : ∀ i j, R i j → f i = g j) : ∑ i, f i = ∑ j, g j := by
  choose t r u using a
  refine Fintype.sum_bijective t ⟨fun i j h => (b (t i)).unique (r i) (h ▸ r j), fun j => ?_⟩ _ _ fun i => e _ _ (r i)
  obtain ⟨i, h, -⟩ := b j
  exact ⟨i, (u i j h).symm⟩

structure Lists (K : Subgroup H) (m : ι → H) (x : H) : Prop where
  mem (i) : m i ∈ K
  unique : ∀ k ∈ K, ∃! i, x⁻¹ * ((m i)⁻¹ * k) * x ∈ K

theorem conj_mem_symm {K : Subgroup H} {x a b : H} : x⁻¹ * (a⁻¹ * b) * x ∈ K ↔ x⁻¹ * (b⁻¹ * a) * x ∈ K := by
  rw [← inv_mem_iff]; simp [mul_assoc]

theorem Lists.sum_mul {K : Subgroup H} {m : ι → H} {x} (l : Lists K m x) {F : H → A} (f : ∀ g, ∀ k ∈ K, F (g * k) = F g) (g k) (h : k ∈ K) :
    ∑ i, F (g * k * (m i * x)) = ∑ i, F (g * (m i * x)) := by
  refine sum_eq_of_rel _ (fun i => l.unique _ (mul_mem h (l.mem i))) (fun j => ?_) fun i j r => ?_
  · refine (existsUnique_congr fun i => ?_).1 (l.unique _ (mul_mem (inv_mem h) (l.mem j)))
    rw [conj_mem_symm]; simp [mul_assoc]
  · rw [← f (g * (m j * x)) _ r]; simp [mul_assoc]

end

variable {p : ℕ} [Fact p.Prime] {ϖ : Unif p} {A : Type*} [AddCommMonoid A] {g : ϖ.group} {x y : ℚ_[p]}

theorem one_lt_prime : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
theorem prime_pos : (0 : ℝ) < p := one_pos.trans one_lt_prime

theorem mul_norm_le_one : p * ‖x‖ ≤ 1 ↔ ‖x‖ < 1 := by simpa [mul_comm] using norm_div_prime_le (x := x)

theorem mul_norm_le (h : y ≠ 0) : p * ‖x‖ ≤ ‖y‖ ↔ ‖x‖ < ‖y‖ := by
  have := norm_pos_iff.2 h
  rw [← div_le_one this, ← div_lt_one this, mul_div_assoc, ← norm_div, mul_norm_le_one]

theorem norm_add_lt_iff {r} (h : ‖y‖ < r) : ‖x + y‖ < r ↔ ‖x‖ < r :=
  ⟨fun k => by simpa using (norm_add_le_max (x + y) (-y)).trans_lt (max_lt k (by simpa)), fun k => (norm_add_le_max x y).trans_lt (max_lt k h)⟩

theorem norm_nat_mul_le (a : ℕ) (x : ℚ_[p]) : ‖a * x‖ ≤ ‖x‖ := by
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one _ a)

theorem exists_digit_one (h : ‖y‖ ≤ 1) : ∃! a : Fin p, ‖y + a.1‖ < 1 := by
  let z : ℤ_[p] := ⟨y, h⟩
  have e (a : ℕ) : ‖y + a‖ < 1 ↔ (a : ZMod p) = -z.toZMod := by
    rw [eq_neg_iff_add_eq_zero, add_comm (a : ZMod p), ← map_natCast PadicInt.toZMod, ← map_add, ← RingHom.mem_ker, PadicInt.ker_toZMod,
      IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    rfl
  simp only [e]
  exact ⟨⟨_, (-z.toZMod).val_lt⟩, by simp, fun a k => Fin.ext (by simp only [← k, ZMod.val_cast_of_lt a.2])⟩

theorem exists_digit (n : x ≠ 0) (h : ‖y‖ ≤ ‖x‖) : ∃ b : Fin p, ∀ a : Fin p, ‖y + a.1 * x‖ < ‖x‖ ↔ a = b := by
  have o := norm_pos_iff.2 n
  obtain ⟨b, s, u⟩ := exists_digit_one (y := y / x) (by rwa [norm_div, div_le_one o])
  refine ⟨b, fun a => ?_⟩
  rw [← div_lt_one o, ← norm_div, add_div, mul_div_cancel_right₀ _ n]
  exact ⟨u a, fun e => e ▸ s⟩

variable (ϖ) in
def special (M : Matrix (Fin 3) (Fin 3) ℚ_[p]) (h : M.det = 1 := by simp [Matrix.det_fin_three]) : ϖ.group :=
  ⟨SpecialLinearGroup.toGL ⟨M, h⟩, 0, Units.ext (by simpa [SpecialLinearGroup.toGL] using h.symm)⟩

@[simp] theorem val_special (M h) : (ϖ.special M h).1.1 = M := rfl
theorem val_special_inv (M h) : (ϖ.special M h).1⁻¹.1 = M.adjugate := rfl

theorem n_eq (a) : ϖ.n a = ϖ.special !![1, 0, 0; (a.1.1 : ℚ_[p]), 1, 0; (a.2.1 : ℚ_[p]), 0, 1] := rfl

theorem val_S : ϖ.S.1.1 = diagonal ![ϖ.val.1⁻¹, 1, 1] := by
  refine congrArg diagonal (funext fun i => ?_)
  fin_cases i <;> simp

theorem scale_apply (g) : ϖ.scale g = ‖g.1.1.det‖ := rfl

theorem scale_pos (g) : 0 < ϖ.scale g := norm_pos_iff.2 g.1.det.ne_zero

theorem mem_K : g ∈ ϖ.K ↔ (∀ i j, ‖g.1.1 i j‖ ≤ 1) ∧ ‖g.1.1.det‖ = 1 := mem_maximalAt

theorem scale_of_mem (h : g ∈ ϖ.K) : ϖ.scale g = 1 := (mem_K.1 h).2

@[simp] theorem scale_S : ϖ.scale ϖ.S = p := by simp [scale_apply, val_S, Fin.prod_univ_three, ϖ.norm_val]

@[simp] theorem scale_special (M h) : ϖ.scale (ϖ.special M h) = 1 := by simp [scale_apply, h]

theorem special_mem {M h} : ϖ.special M h ∈ ϖ.K ↔ ∀ i j, ‖M i j‖ ≤ 1 := by simp [mem_K, h]

theorem det_of_mem (h : g ∈ ϖ.K) : g.1.det = 1 := by
  obtain ⟨j, e⟩ := g.2
  have s : ‖g.1.det.1‖ = 1 := scale_of_mem h
  rw [← e, Units.val_zpow_eq_zpow_val, norm_zpow, ϖ.norm_val, _root_.inv_zpow, inv_eq_one, zpow_eq_one_iff_right₀ prime_pos.le one_lt_prime.ne'] at s
  simp [← e, s]

theorem conj_diagonal {x : GL (Fin 3) ℚ_[p]} {d} (e : x.1 = diagonal d) (k i j) : (x⁻¹ * k * x).1 i j = (d i)⁻¹ * d j * k.1 i j := by
  have n : d i ≠ 0 := prod_ne_zero_iff.1 (by simpa [e] using x.det.ne_zero) i (mem_univ _)
  have : (x.1 * (x⁻¹ * k * x).1) i j = (k.1 * x.1) i j := by rw [← Units.val_mul, mul_assoc, mul_inv_cancel_left]; rfl
  rw [e, diagonal_mul, mul_diagonal] at this
  rw [mul_assoc (d i)⁻¹, mul_comm (d j), ← this, inv_mul_cancel_left₀ n]

theorem conj_diagonal_mem {x k : GL (Fin 3) ℚ_[p]} {d} (e : x.1 = diagonal d) (h : k ∈ maximalAt p) :
    x⁻¹ * k * x ∈ maximalAt p ↔ ∀ i j, ‖d i‖⁻¹ * ‖d j‖ * ‖k.1 i j‖ ≤ 1 := by
  rw [mem_maximalAt, and_iff_left (by rw [Units.val_mul, Units.val_mul, det_units_conj', (mem_maximalAt.1 h).2])]
  simp only [conj_diagonal e, norm_mul, norm_inv]

theorem inv_mul_norm_lt (h : ‖x‖ ≤ 1) : (p : ℝ)⁻¹ * ‖x‖ < 1 := by simpa using norm_prime_mul_lt.2 h

theorem conj_S_mem {k} (h : k ∈ maximalAt p) : ϖ.S.1⁻¹ * k * ϖ.S.1 ∈ maximalAt p ↔ ‖k.1 1 0‖ < 1 ∧ ‖k.1 2 0‖ < 1 := by
  have a := (mem_maximalAt.1 h).1
  simp [conj_diagonal_mem val_S h, Fin.forall_fin_succ, ϖ.norm_val, NeZero.ne p, a, (inv_mul_norm_lt (a _ _)).le, mul_norm_le_one]

theorem mem_B : g ∈ ϖ.B ↔ g ∈ ϖ.K ∧ ‖g.1.1 0 1‖ < 1 ∧ ‖g.1.1 0 2‖ < 1 := by
  refine and_congr_right fun h => ?_
  have a := (mem_K.1 h).1
  have e : ϖ.S.1⁻¹.1 = diagonal ![ϖ.val.1, 1, 1] := by
    refine congrArg diagonal (funext fun i => ?_)
    fin_cases i <;> simp
  refine (conj_diagonal_mem (k := g.1) e h).trans ?_
  simp [Fin.forall_fin_succ, ϖ.norm_val, NeZero.ne p, a, (inv_mul_norm_lt (a _ _)).le, mul_norm_le_one]

theorem n_mem (a) : ϖ.n a ∈ ϖ.B := by simp [n_eq, mem_B, special_mem, Fin.forall_fin_succ, norm_natCast_le_one]

theorem B_le : ϖ.B ≤ ϖ.K := inf_le_left

theorem isOpen_K : IsOpen (ϖ.K : Set ϖ.group) := isOpen_maximalAt.preimage continuous_subtype_val

theorem isCompact_K : IsCompact (ϖ.K : Set ϖ.group) := by
  rw [Subtype.isCompact_iff]
  convert (isCompact_maximalAt (p := p)).inter_right (isClosed_eq Units.continuous_val.matrix_det (continuous_const (y := 1)))
  ext k
  exact ⟨fun ⟨g, h, e⟩ => e ▸ ⟨h, congrArg Units.val (det_of_mem h)⟩, fun ⟨h, d⟩ => ⟨⟨k, 0, Units.ext (by simpa using d.symm)⟩, h, rfl⟩⟩

theorem isOpen_B : IsOpen (ϖ.B : Set ϖ.group) :=
  isOpen_K.inter (isOpen_K.preimage (f := fun g => ϖ.S * g * ϖ.S⁻¹) (by fun_prop))

theorem dot_ne_one {u v : Fin 3 → ℚ_[p]} (a : ∀ i, ‖u i‖ < 1) (b : ∀ i, ‖v i‖ ≤ 1) : ∑ i, u i * v i ≠ 1 := fun e => by
  have s i : ‖u i * v i‖ < 1 := by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (b i)).trans_lt (a i)
  have := (norm_add_lt_iff (s 2)).2 ((norm_add_lt_iff (s 1)).2 (s 0))
  rw [Fin.sum_univ_three] at e
  simp [e] at this

theorem row_primitive {k} (h : k ∈ maximalAt p) (i) : ¬ (‖k.1 i 0‖ < 1 ∧ ‖k.1 i 1‖ < 1 ∧ ‖k.1 i 2‖ < 1) := fun s =>
  dot_ne_one (u := k.1 i) (by simpa [Fin.forall_fin_succ]) ((mem_maximalAt_iff_inv.1 h).2 · i) (by rw [← Matrix.mul_apply, k.mul_inv, one_apply_eq])

theorem column_primitive {k} (h : k ∈ maximalAt p) (i) : ¬ (‖k.1 0 i‖ < 1 ∧ ‖k.1 1 i‖ < 1 ∧ ‖k.1 2 i‖ < 1) := fun s =>
  dot_ne_one (u := (k.1 · i)) (by simpa [Fin.forall_fin_succ]) ((mem_maximalAt_iff_inv.1 h).2 i) <| by
    simp only [mul_comm (k.1 _ i)]; rw [← Matrix.mul_apply, k.inv_mul, one_apply_eq]

theorem norm_corner (h : g ∈ ϖ.B) : ‖g.1.1 0 0‖ = 1 :=
  ((mem_K.1 h.1).1 0 0).eq_of_not_lt fun l => row_primitive h.1 0 ⟨l, (mem_B.1 h).2⟩

theorem lists_n : Lists ϖ.B ϖ.n ϖ.S := by
  have c {g} (h : g ∈ ϖ.K) : ϖ.S⁻¹ * g * ϖ.S ∈ ϖ.B ↔ ‖g.1.1 1 0‖ < 1 ∧ ‖g.1.1 2 0‖ < 1 := by
    refine mem_B.trans ((and_iff_left ?_).trans (conj_S_mem h))
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, conj_diagonal val_S]
    simp [ϖ.norm_val, inv_mul_norm_lt, (mem_K.1 h).1]
  refine ⟨n_mem, fun k h => ?_⟩
  have o := norm_corner h
  choose b e using fun i => exists_digit (x := -k.1.1 0 0) (y := k.1.1 i 0) (norm_ne_zero_iff.1 (by simp [o])) (by simp [o, (mem_K.1 h.1).1])
  simp only [norm_neg, o, mul_neg, add_comm (k.1.1 _ _)] at e
  simp only [c (mul_mem (inv_mem (n_mem _).1) h.1)]
  simp [n_eq, val_special_inv, -coe_units_inv, Matrix.mul_apply, Fin.sum_univ_three, e, ← Prod.ext_iff (y := (b 1, b 2))]

theorem Fixes.U {F : ϖ.group → A} (h : Fixes ϖ.B F) : Fixes ϖ.B (U F) := lists_n.sum_mul h

end
end SteinbergRankThree.Frobenius.Unif
