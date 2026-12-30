import Gln.GaussianModel.SteinbergRankThree.Frobenius.ProjectivePlane.Basic

namespace SteinbergRankThree.Frobenius.Unif
open Finset Matrix IsUltrametricDist
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ϖ : Unif p} {A : Type*} [AddCommMonoid A] {ι : Type*} [Fintype ι] {F : ϖ.group → A}

abbrev Cells (p : ℕ) := Fin p × Fin p ⊕ Option (Fin p)

theorem unique_cell {P : Cells p → Prop} {x y z : ℚ_[p]} (ε : ℚ_[p]) (e : ‖ε‖ = 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (n : ¬ (‖x‖ < 1 ∧ ‖y‖ < 1 ∧ ‖z‖ < 1)) (a : ∀ a, P (.inl a) ↔ ‖y + a.1.1 * (ε * x)‖ < 1 ∧ ‖z + a.2.1 * (ε * x)‖ < 1)
    (b : ∀ c, P (.inr (some c)) ↔ ‖x‖ < 1 ∧ ‖z + c.1 * (ε * y)‖ < 1) (c : P (.inr none) ↔ ‖x‖ < 1 ∧ ‖y‖ < 1) : ∃! i, P i := by
  have small {x y : ℚ_[p]} (l : ‖x‖ < 1) (a : ℕ) : ‖y + a * (ε * x)‖ < 1 ↔ ‖y‖ < 1 := norm_add_lt_iff ((norm_nat_mul_le _ _).trans_lt (by simpa [e]))
  have unit {x y : ℚ_[p]} (l : ‖x‖ = 1) (k : ‖y‖ ≤ 1) : ∃ b : Fin p, ∀ a : Fin p, ‖y + a.1 * (ε * x)‖ < 1 ↔ a = b := by
    simpa [e, l] using exists_digit (x := ε * x) (y := y) (norm_ne_zero_iff.1 (by simp [e, l])) (by simpa [e, l])
  obtain hx | hx := hx.eq_or_lt
  · obtain ⟨i, u⟩ := unit hx hy
    obtain ⟨j, v⟩ := unit hx hz
    exact ⟨.inl (i, j), by simp [Option.forall, a, b, c, u, v, hx]⟩
  obtain hy | hy := hy.eq_or_lt
  · obtain ⟨i, u⟩ := unit hy hz
    exact ⟨.inr (some i), by simp [Option.forall, a, b, c, u, hx, hy, small hx]⟩
  exact ⟨.inr none, by simp [Option.forall, a, b, c, hx, hy, small hx, small hy, show ¬ ‖z‖ < 1 by tauto]⟩

variable (ϖ) in
def lineRep : Cells p → ϖ.group
  | .inl a => ϖ.n a
  | .inr (some c) => ϖ.special !![0, -1, 0; 1, 0, 0; (c.1 : ℚ_[p]), 0, 1]
  | .inr none => ϖ.special !![0, 0, -1; 0, 1, 0; 1, 0, 0]

variable (ϖ) in
def planeRep : Cells p → ϖ.group
  | .inl a => ϖ.special !![1, 0, 0; 0, 1, 0; (a.2.1 : ℚ_[p]), (a.1.1 : ℚ_[p]), 1]
  | .inr (some c) => ϖ.special !![1, 0, 0; (c.1 : ℚ_[p]), 0, -1; 0, 1, 0]
  | .inr none => ϖ.special !![0, 0, -1; 0, 1, 0; 1, 0, 0]

variable (ϖ) in
def torus (a b c : ℤ) : ϖ.group :=
  ⟨.mkOfDetNeZero (diagonal ![ϖ.val.1 ^ a, ϖ.val.1 ^ b, ϖ.val.1 ^ c]) (by simp [Fin.prod_univ_three, zpow_ne_zero]), a + b + c,
    Units.ext (by simp [Fin.prod_univ_three, _root_.zpow_add])⟩

theorem val_torus (a b c) : (ϖ.torus a b c).1.1 = diagonal ![ϖ.val.1 ^ a, ϖ.val.1 ^ b, ϖ.val.1 ^ c] := rfl

theorem det_torus (a b c) : (ϖ.torus a b c).1.det = ϖ.val ^ (a + b + c) := Units.ext (by simp [val_torus, Fin.prod_univ_three, _root_.zpow_add])

theorem lineRep_mem (i) : ϖ.lineRep i ∈ ϖ.K := by
  obtain a | _ | c := i <;> simp [lineRep, n_eq, special_mem, Fin.forall_fin_succ, norm_natCast_le_one]

theorem planeRep_mem (i) : ϖ.planeRep i ∈ ϖ.K := by
  obtain a | _ | c := i <;> simp [planeRep, special_mem, Fin.forall_fin_succ, norm_natCast_le_one]

theorem lists_lineRep : Lists (maximalAt p) (fun i => (ϖ.lineRep i).1) ϖ.S := by
  refine ⟨lineRep_mem, fun k h => (existsUnique_congr fun i => conj_S_mem (mul_mem ((maximalAt p).inv_mem (lineRep_mem i)) h)).2 ?_⟩
  have a := (mem_maximalAt.1 h).1
  apply unique_cell (-1) (by simp) (a 0 0) (a 1 0) (a 2 0) (column_primitive h 0) <;>
    simp [lineRep, n_eq, val_special_inv, -coe_units_inv, Matrix.mul_apply, Fin.sum_univ_three, add_comm, and_comm]

theorem lists_planeRep : Lists (maximalAt p) (fun i => (ϖ.planeRep i).1) (ϖ.torus (-1) (-1) 0) := by
  have c {k} (h : k ∈ maximalAt p) : (ϖ.torus (-1) (-1) 0).1⁻¹ * k * ϖ.torus (-1) (-1) 0 ∈ maximalAt p ↔ ‖k.1 2 0‖ < 1 ∧ ‖k.1 2 1‖ < 1 := by
    have a := (mem_maximalAt.1 h).1
    simp [conj_diagonal_mem (val_torus _ _ _) h, Fin.forall_fin_succ, ϖ.norm_val, NeZero.ne p, a, (inv_mul_norm_lt (a _ _)).le, mul_norm_le_one]
  refine ⟨planeRep_mem, fun k h => (existsUnique_congr fun i => conj_mem_symm.trans (c (mul_mem (inv_mem h) (planeRep_mem i)))).2 ?_⟩
  have a := (mem_maximalAt.1 (inv_mem h)).1
  apply unique_cell 1 norm_one (a 2 2) (a 2 1) (a 2 0) (fun s => row_primitive (inv_mem h) 2 ⟨s.2.2, s.2.1, s.1⟩) <;>
    simp [planeRep, Matrix.mul_apply, Fin.sum_univ_three, mul_comm, and_comm]

def op (T : Multiset ϖ.group) (F : ϖ.group → A) (g : ϖ.group) : A := (T.map fun h => F (g * h)).sum

theorem op_nsmul (a : ℕ) (T g) : op (a • T) F g = a • op T F g := by simp only [op, Multiset.map_nsmul, Multiset.sum_nsmul]
theorem op_singleton (x g) : op {x} F g = F (g * x) := by simp [op]
theorem op_univ (m : ι → ϖ.group) (g) : op (univ.1.map m) F g = ∑ i, F (g * m i) := by simp [op]

theorem Lists.fixes {m : ι → ϖ.group} {x : ϖ.group} (l : Lists (maximalAt p) (fun i => (m i).1) x) (f : Fixes ϖ.K F) :
    Fixes ϖ.K fun g => ∑ i, F (g * (m i * x)) := Lists.sum_mul (K := ϖ.K) ⟨l.mem, fun k => l.unique k.1⟩ f

theorem torus_comm (a) (g : GL (Fin 3) ℚ_[p]) : Commute (ϖ.torus a a a).1 g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [val_torus, mul_comm]

theorem Fixes.of_val (f : Fixes ϖ.K F) (g) {x y : ϖ.group} (M : Matrix (Fin 3) (Fin 3) ℚ_[p]) (i : ∀ i j, ‖M i j‖ ≤ 1) (e : x.1.1 = y.1.1 * M)
    (d : M.det = 1 := by simp [Matrix.det_fin_three]) : F (g * x) = F (g * y) := by
  rw [show x = y * ϖ.special M d from Subtype.ext (Units.ext e), ← mul_assoc, f _ _ (special_mem.2 i)]

theorem Fixes.sum_some (f : Fixes ϖ.K F) (g c) : ∑ a, F (g * (ϖ.n a * ϖ.S) * (ϖ.lineRep (.inr (some c)) * ϖ.S)) =
    p • ∑ t, F (g * (ϖ.planeRep (.inl (c, t)) * ϖ.torus (-1) (-1) 0)) := by
  rw [Fintype.sum_prod_type]
  refine (sum_eq_card_nsmul fun a _ => ?_).trans (by rw [card_univ, Fintype.card_fin])
  refine sum_eq_of_rel (fun b t => ‖(a.1 * c.1 - b.1 + t.1 : ℚ_[p])‖ < 1) (fun b => exists_digit_one ?_) (fun t => ?_) fun b t r => ?_
  · simpa using norm_intCast_le_one ℚ_[p] (a.1 * c.1 - b.1)
  · refine (existsUnique_congr fun b => ?_).1 (exists_digit_one (norm_intCast_le_one ℚ_[p] (-(a.1 * c.1 + t.1))))
    rw [← norm_neg]; congr! 2; push_cast; ring
  rw [mul_assoc g]
  refine f.of_val g !![0, -1, 0; 1, -(a.1 : ℚ_[p]), 0; 0, ϖ.val.1⁻¹ * (a.1 * c.1 - b.1 + t.1), 1] ?_ ?_
  · simp [Fin.forall_fin_succ, norm_natCast_le_one, ϖ.norm_val, mul_norm_le_one, r]
  · simp [n_eq, lineRep, planeRep, val_S, val_torus, diagonal_vec3]; grind

theorem Fixes.sum_none (f : Fixes ϖ.K F) (g) : ∑ a, F (g * (ϖ.n a * ϖ.S) * (ϖ.lineRep (.inr none) * ϖ.S)) =
    p • ∑ c, F (g * (ϖ.planeRep (.inr (some c)) * ϖ.torus (-1) (-1) 0)) := by
  rw [Fintype.sum_prod_type, smul_sum]
  refine sum_congr rfl fun a _ => (sum_eq_card_nsmul fun b _ => ?_).trans (by rw [card_univ, Fintype.card_fin])
  rw [mul_assoc g]
  refine f.of_val g !![0, 0, -1; 1, 0, -(b.1 : ℚ_[p]); 0, -1, 0] (by simp [Fin.forall_fin_succ, norm_natCast_le_one]) ?_
  simp [n_eq, lineRep, planeRep, val_S, val_torus, diagonal_vec3, mul_comm]

theorem Fixes.sum_plane (f : Fixes ϖ.K F) (g) : ∑ a, F (g * (ϖ.n a * ϖ.S) * (ϖ.planeRep (.inr none) * ϖ.torus (-1) (-1) 0)) =
    (p * p) • F (g * ϖ.torus (-1) (-1) (-1)) := by
  refine (sum_eq_card_nsmul fun a _ => ?_).trans (by rw [card_univ, Fintype.card_prod, Fintype.card_fin])
  rw [mul_assoc g]
  refine f.of_val g !![0, 0, -1; 0, 1, -(a.1.1 : ℚ_[p]); 1, 0, -(a.2.1 : ℚ_[p])] (by simp [Fin.forall_fin_succ, norm_natCast_le_one]) ?_
  simp [n_eq, planeRep, val_S, val_torus, diagonal_vec3, mul_comm]

theorem Fixes.hecke (f : Fixes ϖ.K F) (g) : op (p ^ 3 • {ϖ.torus (-1) (-1) (-1)}) F g + Unif.U (Unif.U (op (univ.1.map (ϖ.lineRep · * ϖ.S)) F)) g =
    Unif.U (op (p • univ.1.map (ϖ.planeRep · * ϖ.torus (-1) (-1) 0)) F) g + Unif.U (Unif.U (Unif.U F)) g := by
  obtain ⟨M, e⟩ : ∃ M : ϖ.group → A, ∀ g, M g =
    ∑ a, F (g * (ϖ.planeRep (.inl a) * ϖ.torus (-1) (-1) 0)) + ∑ c, F (g * (ϖ.planeRep (.inr (some c)) * ϖ.torus (-1) (-1) 0)) := ⟨_, fun _ => rfl⟩
  have a g : Unif.U (op (univ.1.map (ϖ.lineRep · * ϖ.S)) F) g = Unif.U (Unif.U F) g + p • M g := by
    simp only [Unif.U, op_univ, Fintype.sum_sum_type, Fintype.sum_option, sum_add_distrib]
    refine congrArg₂ _ rfl ?_
    rw [f.sum_none, sum_comm, add_comm]
    simp only [f.sum_some]
    simp only [e, smul_add, smul_sum, Fintype.sum_prod_type]
  have b g : op (p • univ.1.map (ϖ.planeRep · * ϖ.torus (-1) (-1) 0)) F g = p • F (g * (ϖ.planeRep (.inr none) * ϖ.torus (-1) (-1) 0)) + p • M g := by
    rw [op_nsmul, op_univ, Fintype.sum_sum_type, Fintype.sum_option, add_left_comm, ← e, smul_add]
  rw [funext a, funext b]
  generalize Unif.U (Unif.U F) = V
  simp only [op_nsmul, op_singleton]
  simp only [Unif.U, sum_add_distrib, ← smul_sum, f.sum_plane]
  rw [pow_three, smul_smul, add_left_comm, add_comm]

theorem Lists.satake {m : ι → GL (Fin 3) ℚ_[p]} {x α} {f : GL (Fin 3) ℚ_[p] → ℂ} (l : Lists (maximalAt p) m x) (h : HasSatake f α) (i : Fin 4)
    (e : x.1 = diagonal ![if 2 < i.1 then 1 else ϖ.val.1⁻¹, if 1 < i.1 then 1 else ϖ.val.1⁻¹, if 0 < i.1 then 1 else ϖ.val.1⁻¹]) :
    ∑ j, f (m j * x) = ![1, p * (α 0 + α 1 + α 2), p * (α 0 * α 1 + α 0 * α 2 + α 1 * α 2), α 0 * α 1 * α 2] i * f (ϖ.torus (-1) (-1) (-1)) := by
  obtain ⟨a, u, b, v, e⟩ : ∃ a ∈ maximalAt p, ∃ b ∈ maximalAt p, ϖ.torus (-1) (-1) (-1) * minusculeAt p i = a * x * b := by
    let d (j : ℕ) := if j < i.1 then ϖ.val.1⁻¹ * p else 1
    have n j : ‖d j‖ = 1 := by simp [d, apply_ite, ϖ.norm_val, NeZero.ne p]
    have o j : d j ≠ 0 := norm_ne_zero_iff.1 (by simp [n])
    refine ⟨_, lineRep_mem (ϖ := ϖ) (.inr none), .mkOfDetNeZero !![0, 0, d 2; 0, d 1, 0; -d 0, 0, 0] (by simp [det_fin_three, o]),
      by simp [mem_maximalAt, Fin.forall_fin_succ, det_fin_three, n], Units.ext ?_⟩
    fin_cases i <;> simp [e, d, val_torus, lineRep, minusculeAt, diagonal_fin_three, -diagonal_one]
  have c g := (torus_comm (ϖ := ϖ) (-1) g).inv_left.eq
  generalize (ϖ.torus (-1) (-1) (-1)).1 = z at *
  have k (k) : k * minusculeAt p i = z⁻¹ * (k * a * x * b) := by rw [eq_inv_mul_of_mul_eq e, ← mul_assoc, ← c]; group
  refine .trans (by simp) (h.sum_eq (T := univ) (m := fun j => z⁻¹ * (m j * x)) (bijOn_orbit (fun j _ => ?_) (fun i _ j _ r => ?_) fun y r => ?_) z)
  · exact ⟨m j * a⁻¹, mul_mem (l.mem j) (inv_mem u), by rw [k]; simpa [mul_assoc]⟩
  · exact (l.unique _ (l.mem j)).unique (by simpa [mul_assoc] using r) (by simp)
  · obtain ⟨j, s, -⟩ := l.unique _ (mul_mem r u)
    exact ⟨j, mem_univ j, by rw [k]; simpa [mul_assoc] using mul_mem s v⟩

variable (ϖ) in
theorem exists_hecke : ∃ T : Fin 4 → Multiset ϖ.group, (∀ j, ∀ g ∈ T j, g.1.det = ϖ.val ^ ((j.1 : ℤ) - 3)) ∧
    (∀ (A : Type) [AddCommMonoid A] (F : ϖ.group → A), Fixes ϖ.K F →
      (∀ j, Fixes ϖ.K (op (T j) F)) ∧ op (T 0) F + U (U (op (T 2) F)) = U (op (T 1) F) + U (U (U (op (T 3) F)))) ∧
    ∀ (F : GL (Fin 3) ℚ_[p] → ℂ) (α), HasSatake F α → ∀ j, (α 0 * α 1 * α 2) * ((T j).map (F ·.1)).sum =
      p ^ (3 - j.1) * ![1, α 0 + α 1 + α 2, α 0 * α 1 + α 0 * α 2 + α 1 * α 2, α 0 * α 1 * α 2] j * F 1 := by
  obtain ⟨T, t0, t1, t2, t3⟩ : ∃ T : Fin 4 → Multiset ϖ.group, T 0 = p ^ 3 • {ϖ.torus (-1) (-1) (-1)} ∧
    T 1 = p • univ.1.map (ϖ.planeRep · * ϖ.torus (-1) (-1) 0) ∧ T 2 = univ.1.map (ϖ.lineRep · * ϖ.S) ∧ T 3 = {1} := ⟨![_, _, _, _], rfl, rfl, rfl, rfl⟩
  have four {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) j : P j := by fin_cases j <;> assumption
  refine ⟨T, four ?_ ?_ ?_ (by simp [t3]), fun A _ F f => ⟨four ?_ ?_ ?_ ?_, funext fun g => ?_⟩, fun F α h => ?_⟩
  · intro g m
    rw [t0] at m
    rw [Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul m), det_torus]; rfl
  · intro g m
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_nsmul (t1 ▸ m))
    rw [Subgroup.coe_mul, map_mul, det_of_mem (planeRep_mem i), one_mul, det_torus]; rfl
  · intro g m
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (t2 ▸ m)
    rw [Subgroup.coe_mul, map_mul, det_of_mem (lineRep_mem i)]
    exact Units.ext (by simp [val_S, Fin.prod_univ_three])
  · intro g k m
    simp only [t0, op_nsmul, op_singleton]
    rw [mul_assoc, show k * _ = ϖ.torus (-1) (-1) (-1) * k from Subtype.ext (torus_comm _ k.1).symm, ← mul_assoc, f _ k m]
  · intro g k m
    simp only [t1, op_nsmul, op_univ]
    exact congrArg _ (lists_planeRep.fixes f g k m)
  · simpa only [Fixes, t2, op_univ] using lists_lineRep.fixes f
  · simpa only [Fixes, t3, op_singleton, mul_one] using f
  · rw [t0, t1, t2, show op (T 3) F = F from funext (by simp [t3, op_singleton])]
    exact f.hecke g
  · have a := Lists.satake (ϖ := ϖ) (m := fun _ : Unit => 1) (x := 1) ⟨by simp, by simp⟩ h 3 (by simp [diagonal_vec3, one_fin_three])
    have b := (lists_planeRep (ϖ := ϖ)).satake (ϖ := ϖ) h 1 (by simp [val_torus])
    have c := (lists_lineRep (ϖ := ϖ)).satake (ϖ := ϖ) h 2 (by simp [val_S])
    simp only [mul_one, univ_unique, sum_singleton] at a
    refine four ?_ ?_ ?_ ?_ <;> simp [t0, t1, t2, t3, Multiset.map_nsmul, Multiset.sum_nsmul, -Fintype.sum_sum_type, a, b, c] <;> ring

end
end SteinbergRankThree.Frobenius.Unif
