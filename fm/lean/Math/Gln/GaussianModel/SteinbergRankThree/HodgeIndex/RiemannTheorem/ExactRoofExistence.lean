import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.ClassSubtraction

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Variety

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {X Y Z P H : Sys Ω} {ε : ℝ}

namespace Riemann

theorem radius_mul (p : V.Finite P) (y : V.Finite Y) (l : V.cls X ≤ V.cls Y) {M : ℕ} (z : 0 < M) (pos : 0 < radius V P) :
    radius V P ≤ radius V (P * Y ^ M) ∧ radius V P / M ≤ radius V (P * Y ^ M) / M - V.cls X ⬝ V.cls (P * Y ^ M) / radius V (P * Y ^ M) := by
  have e := cls_pow y M ▸ cls_mul p (y.pow M)
  have le : radius V P ≤ radius V (P * Y ^ M) := Real.sqrt_le_sqrt (by
    simp only [cls_mul p (y.pow M), add_dot, dot_add]
    linarith [cls_dot_nonneg (V := V) P (Y ^ M), cls_dot_nonneg (V := V) (Y ^ M) P, cls_dot_nonneg (V := V) (Y ^ M) (Y ^ M)])
  generalize P * Y ^ M = Q at e le ⊢
  have hodge : radius V Q * radius V P ≤ _ := (nef_cls Q).sqrt_mul_le (nef_cls P)
  have square : radius V Q * radius V Q = V.cls Q ⬝ V.cls P + M * (V.cls Q ⬝ V.cls Y) := by
    rw [← dot_smul, ← dot_add, ← e]; exact Real.mul_self_sqrt (cls_dot_nonneg Q Q)
  refine ⟨le, ?_⟩
  rw [le_sub_comm, ← sub_div, div_le_div_iff₀ (pos.trans_le le) (by positivity), dot_comm]
  linarith [mul_le_mul_of_nonneg_left ((nef_cls Q).dot_le l) M.cast_nonneg]

variable (V) in
def Stage (X Z : Sys Ω) (i : ℕ) (ρ E : ℝ) : Prop := ∃ (M : ℕ) (P : Fin 2 → Sys Ω) (C R : _), 0 < M ∧ V.Finite C ∧
  (∀ a, V.Finite (P a) ∧ ρ ≤ radius V (P a) / M) ∧ V.IsRoof R (C * (X ^ i) ^ M * P 0) (C * (Z ^ i) ^ M * P 1) ∧
    V.cls X ⬝ V.cls R ≤ V.cls X ⬝ V.cls C + (i * (V.cls X ⬝ V.cls Z) + E) * M

variable (x : V.Finite X) (z : V.Finite Z) (big : 0 < V.cls X ⬝ V.cls X) (le : V.cls X ≤ V.cls Z) (e : 0 < ε)
include x z big le e

theorem eventually_succ (B : ℝ) : ∀ᶠ r : ℝ in atTop, ∀ (i : ℕ) (ρ E), r ≤ ρ → (i + 1) * (V.cls X ⬝ V.cls Z) + E ≤ B * r →
    Stage V X Z i ρ E → Stage V X Z (i + 1) (ρ - ε) (E + ε) := by
  filter_upwards [eventually_step x big B e, eventually_gt_atTop 0] with r step r0 i ρ E lo hi ⟨M, P, C, R, pos, c, p, roof, top⟩
  have m0 : (0 : ℝ) < M := by positivity
  have y : ∀ a, V.Finite (![Z, X] a) ∧ V.cls X ≤ V.cls (![Z, X] a) ∧ V.cls (![Z, X] a) ≤ V.cls Z := Fin.forall_fin_two.2 ⟨⟨z, le, le_rfl⟩, x, le_rfl, le⟩
  have rad (a) := radius_mul (p a).1 (y a).1 (y a).2.1 pos ((div_pos_iff_of_pos_right m0).1 (r0.trans_le (lo.trans (p a).2)))
  have incl : ∀ a, Sys.Incl V.const 0 (C * P a) R := Fin.forall_fin_two.2
    ⟨incl_trans ((Variety.incl_mul C ((x.pow i).pow M)).mul_right _) roof.left, incl_trans ((Variety.incl_mul C ((z.pow i).pow M)).mul_right _) roof.right⟩
  have deg (a) : V.cls X ⬝ V.cls (P a * ![Z, X] a ^ M) = V.cls X ⬝ V.cls (P a) + M * (V.cls X ⬝ V.cls (![Z, X] a)) := by
    rw [cls_mul (p a).1 ((y a).1.pow M), cls_pow (y a).1, dot_add, dot_smul]
  obtain ⟨m, pos', S, R', s, roof', top'⟩ := step M pos (fun a => P a * ![Z, X] a ^ M) fun a =>
    ⟨(p a).1.mul ((y a).1.pow M), (lo.trans (p a).2).trans (div_le_div_of_nonneg_right (rad a).1 m0.le), le_trans (by
      have := (nef_cls X).dot_le (cls_le_of_incl (incl a) (c.mul (p a).1) roof.finite)
      rw [cls_mul c (p a).1, dot_add] at this
      rw [deg, div_le_iff₀ m0]
      linarith only [this, top, mul_le_mul_of_nonneg_left ((nef_cls X).dot_le (y a).2.2) m0.le]) hi⟩
  have f := (c.mul (p 0).1).mul (p 1).1
  refine ⟨M * m, S, (C * P 0 * P 1) ^ m, R ^ m * R', by positivity, f.pow m, fun a => ⟨(s a).1, ?_⟩, ?_, ?_⟩
  · rw [Nat.cast_mul]
    linarith only [(le_div_iff₀ (mul_pos m0 (Nat.cast_pos.2 pos'))).2 (s a).2, (rad a).2, (p a).2]
  · convert (roof.pow m).mul roof' using 1 <;> simp only [pow_succ, pow_mul, mul_pow, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ac_rfl
  rw [cls_mul (roof.finite.pow m) roof'.finite, cls_pow roof.finite, cls_pow f, cls_mul (c.mul (p 0).1) (p 1).1, cls_mul c (p 0).1]
  simp only [dot_add, dot_smul]
  grw [top, top', deg, deg]
  apply le_of_eq
  simp; field_simp; ring

theorem exists_stage : ∃ n : ℕ, 0 < n ∧ ∃ ρ, ∃ E ≤ n * ε, Stage V X Z n ρ E := by
  have r : 0 < radius V X := Real.sqrt_pos.2 big
  obtain ⟨l, l0, many⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (V.cls X ⬝ V.cls X)).eventually_le_const (half_pos e))).exists
  have l1 : (0 : ℝ) < l := by positivity
  obtain ⟨δ, d0, d⟩ := exists_between (lt_min (half_pos e) (div_pos (half_pos r) l1))
  rw [lt_min_iff, lt_div_iff₀ l1] at d
  rw [div_le_iff₀ l1] at many
  obtain ⟨j, j0, step⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos r)).eventually
    (eventually_succ x z big le d0 ((l * (V.cls X ⬝ V.cls Z + δ) + V.cls X ⬝ V.cls X) / (radius V X / 2))))).exists
  have j1 : (0 : ℝ) < j := by positivity
  suffices ∀ i ≤ l * j, Stage V X Z i (j * radius V X - i * δ) (j * (V.cls X ⬝ V.cls X) + i * δ) from
    ⟨l * j, by positivity, _, _, by grw [many, d.1]; push_cast; linarith, this _ le_rfl⟩
  intro i lt
  induction i with
  | zero =>
    refine ⟨1, fun _ => X ^ j, 1, X ^ j, one_pos, .one, fun _ => ⟨x.pow j, ?_⟩, by simpa using IsRoof.refl (x.pow j), by simp [cls_one, cls_pow x]⟩
    simp [radius, cls_pow x, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _)]
  | succ i h =>
    have : (i : ℝ) + 1 ≤ l * j := by exact_mod_cast lt
    have a := mul_le_mul_of_nonneg_right this d0.le
    convert step i _ _ (by linarith [mul_lt_mul_of_pos_right d.2 j1]) (by
      rw [← mul_assoc, div_mul_cancel₀ _ (half_pos r).ne']
      linarith [mul_le_mul_of_nonneg_right this (cls_dot_nonneg (V := V) X Z)]) (h (by omega)) using 1 <;> push_cast <;> ring

theorem exists_isRoof_common_factor : ∃ m : ℕ, 0 < m ∧ ∃ C R, V.Finite C ∧ V.IsRoof R (C * X ^ m) (C * Z ^ m) ∧
    V.cls X ⬝ (V.cls R - V.cls (C * Z ^ m)) ≤ ε * m := by
  obtain ⟨n, n0, _, E, l, M, P, C, R, pos, c, p, roof, top⟩ := exists_stage x z big le e
  simp only [← pow_mul] at roof
  refine ⟨n * M, by positivity, C, R, c, roof.mono (Variety.incl_mul _ (p 0).1) (Variety.incl_mul _ (p 1).1), ?_⟩
  grw [l] at top
  simp only [cls_mul c (z.pow _), cls_pow z, dot_sub, dot_add, dot_smul, Nat.cast_mul]
  linarith

end Riemann

theorem Variety.exists_isRoof_pow_riemann (x : V.Finite X) (z : V.Finite Z) (le : V.cls X ≤ V.cls Z) (h : V.Finite H) (big : 0 < V.cls H ⬝ V.cls H) (e : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ R, V.IsRoof R (X ^ m) (Z ^ m) ∧ V.cls H ⬝ V.cls R ≤ m * (V.cls H ⬝ V.cls Z + ε) := by
  have p := cls_dot_nonneg (V := V)
  obtain ⟨m, pos, C, R, c, roof, top⟩ := Riemann.exists_isRoof_common_factor (h.mul x) (h.mul z)
    (by simp only [cls_mul h x, dot_add, add_dot]; linarith [p X X, p X H, p H X]) (by simpa [cls_mul h x, cls_mul h z]) (half_pos e)
  simp only [mul_pow, ← mul_assoc] at roof top
  replace c := c.mul (h.pow m)
  generalize C * H ^ m = C at c roof top
  have := (nef_cls X).dot_le (cls_le_of_incl roof.right (c.mul (z.pow m)) roof.finite)
  obtain ⟨j, j0, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (V.cls H ⬝ V.cls C)).eventually_le_const
    (show 0 < m * (ε / 2) by positivity))).exists
  rw [div_le_iff₀ (by positivity)] at small
  obtain ⟨P, r, l⟩ := roof.cancel c (x.pow m) (z.pow m) j
  refine ⟨m * j, by positivity, P, by simpa only [pow_mul] using r.mono (incl_mul _ c) (incl_mul _ c), ((nef_cls H).dot_le l).trans ?_⟩
  simp only [cls_mul h x, cls_mul c (z.pow m), cls_pow z, dot_add, add_dot, dot_sub, dot_smul, Nat.cast_mul] at this top ⊢
  grw [show V.cls H ⬝ V.cls R - V.cls H ⬝ V.cls C ≤ m * (V.cls H ⬝ V.cls Z + ε / 2) by linarith]
  linarith

end SteinbergRankThree.Hodge
