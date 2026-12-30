import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage.Basic
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage.Support

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Matrix
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n r m p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F W W' : G k n → ℂ} {y : ℝ}

variable (e : r + (m + 1) = n) {h : G k r} {z : Fin r → Adele k} {g : G k (m + 1)}

theorem sharp_frame_congr {q : ℕ} (hF : Fixed (PrincipalCongruenceAdelic k n q) F) {z' : Fin r → Adele k} (inf : ∀ j, (z j).1 = (z' j).1)
    (fin : ∀ j v, ∃ i, Valued.v ((z j - z' j).2 v) ≤ Valued.v (((q : Adele k) * g (Fin.last m) i).2 v)) :
    sharp e F (frame e h z g) = sharp e F (frame e h z' g) := by
  choose I hI using fin
  let c (i j) (v : Place k) : v.adicCompletion k := if i = I j v then (z j - z' j).2 v / (g (Fin.last m) i).2 v else 0
  have le (i j v) : Valued.v (c i j v) ≤ Valued.v ((q : Adele k).2 v) := by
    simp only [c]
    split_ifs with h
    · rw [map_div₀, h]
      exact div_le_of_le_mul₀ zero_le zero_le (by rw [← map_mul]; exact hI j v)
    · simp
  let x : Matrix (Fin (m + 1)) (Fin r) (Adele k) := .of fun i j =>
    mkAdele 0 (c i j) (.of_forall fun v => (le i j v).trans (isInt_natCast q v))
  rw [← fixed_sharp e hF _ (block_mem_principalCongruenceAdelic e 1 x 1 (one_mem _) (fun i j => ⟨rfl, le i j⟩) (one_mem _)) (frame e h z' g),
    frame.eq_1 e h z', block_mul, sharp_block, mul_one, mul_one]
  congr 2
  refine funext fun j => adele_ext (by simp [mul_apply, x, Prod.fst_sum, inf]) fun v => ?_
  have : (g (Fin.last m) (I j v)).2 v * ((z j - z' j).2 v / (g (Fin.last m) (I j v)).2 v) = (z j - z' j).2 v :=
    mul_div_cancel_of_imp' fun h => by simpa [h] using hI j v
  simp only [Prod.snd_sub, fin_sub_apply] at this
  simp [mul_apply, x, Prod.snd_sum, c, this]

section
variable {u κ : G k (m + 1)} {t : Fin (m + 1) → (Adele k)ˣ}

theorem Sharp.lastRow_eq (hu : u ∈ Uni k (m + 1)) (hg : g = u * torus t * κ) (i) :
    g (Fin.last m) i = (t (Fin.last m)).1 * κ (Fin.last m) i := by
  rw [hg, mul_assoc, mul_apply_of_mem_Mir (Uni_le_Mir hu) _ rfl, torus_mul_apply]

theorem content_eq (hu : u ∈ Uni k (m + 1)) (hκ : κ ∈ Kmax k (m + 1)) (hg : g = u * torus t * κ) (v : Place k) :
    (∀ i, Valued.v ((g (Fin.last m) i).2 v) ≤ Valued.v ((t (Fin.last m)).1.2 v)) ∧
      ∃ i, Valued.v ((g (Fin.last m) i).2 v) = Valued.v ((t (Fin.last m)).1.2 v) := by
  simp only [Sharp.lastRow_eq hu hg, Prod.snd_mul, fin_mul_apply, map_mul]
  refine ⟨fun i => mul_le_of_le_one_right' (isInt_of_mem_maximalCompact hκ _ i v), ?_⟩
  by_contra! H
  have : Valued.v (((κ * κ⁻¹ : G k _) (Fin.last m) (Fin.last m)).2 v) < 1 := by
    rw [Units.val_mul, mul_apply, Prod.snd_sum, fin_sum_apply]
    refine Valued.v.map_sum_lt one_ne_zero fun i _ => ?_
    rw [Prod.snd_mul, fin_mul_apply, map_mul]
    exact (mul_le_of_le_one_right' (isInt_of_mem_maximalCompact (inv_mem hκ) _ _ v)).trans_lt
      ((isInt_of_mem_maximalCompact hκ _ i v).lt_of_ne fun h => H i (by rw [h, mul_one]))
  rw [mul_inv_cancel] at this
  simp at this

theorem sum_sq_lastRow (hu : u ∈ Uni k (m + 1)) (hκ : κ ∈ Kmax k (m + 1)) (hg : g = u * torus t * κ) :
    ∑ i, ‖(g (Fin.last m) i).1‖ ^ 2 = ‖(t (Fin.last m)).1.1‖ ^ 2 := by
  have := congrFun₂ (mem_unitaryGroup_iff.1 hκ.1) (Fin.last m) (Fin.last m)
  simp only [mul_apply, star_apply, infPart_apply, one_apply_eq, Complex.star_def, Complex.mul_conj'] at this
  norm_cast at this
  simp only [Sharp.lastRow_eq hu hg, Prod.fst_mul, norm_mul, mul_pow, ← Finset.mul_sum, this, mul_one]

theorem Sharp.norm_castSucc_le (hψ : IsChar p₀ ψ) {W : G k (m + 1) → ℂ} (hW : IsWhittaker ψ W) (level : Fixed (PrincipalCongruenceAdelic k (m + 1) (p₀ ^ 2)) W)
    (hκ : κ ∈ Kmax k (m + 1)) (ne : W (torus t * κ) ≠ 0) (i : Fin m) : ‖(t i.castSucc).1.2‖ ≤ p₀ ^ 2 * ‖(t i.succ).1.2‖ := by
  have lt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  let q : Adele k := (0, ((p₀ ^ 2 : ℕ) : Adele k).2)
  have : IsMul p₀ ((t i.castSucc).1 * q * (t i.succ)⁻¹.1) := (hψ.conductor _ (by simp [q])).2 fun x hx => by
    have := level _ (conj_mem_principalCongruenceAdelic (inv_mem hκ).2 (elem_mem_principalCongruenceAdelic lt.ne (x := q * x) (by simp [q])
      (IsMul.mul_right (fun _ => le_rfl) hx))) (torus t * κ)
    rw [inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel_right, torus_mul_elem, mul_assoc (elem _ _), hW _ (elem_mem_Uni _ lt _),
      generic_elem, ite_eq_left (by simp), mul_eq_right₀ ne, Circle.coe_eq_one] at this
    rw [← this]
    congr 1
    ring
  obtain ⟨x, hx, eq⟩ := (isMul_iff_exists hψ.prime.ne_zero).1 this
  have pos : (0 : ℝ) < p₀ := by exact_mod_cast hψ.prime.pos
  have np : ‖(p₀ : Adele k).2‖ = ((p₀ : ℝ) ^ 2)⁻¹ := by
    simpa only [Rat.cast_natCast, map_natCast] using finNorm_ratCast (k := k) (a := p₀) (by exact_mod_cast hψ.prime.ne_zero)
  rw [Units.mul_inv_eq_iff_eq_mul] at eq
  replace eq := congrArg (fun x : Adele k => ‖x.2‖) eq
  simp only [q, sq p₀, Nat.cast_mul, Prod.snd_mul, finNorm_mul, np] at eq
  calc _ = p₀ ^ 2 * ‖(t i.succ).1.2‖ * ‖x.2‖ := by field_simp at eq; linarith
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (finNorm_nonneg _)) hx.finNorm_le

theorem content_dvd (hψ : IsChar p₀ ψ) (hF : IsTest p₀ ψ y F) (ne : sharp e F (frame e h z g) ≠ 0) (hu : u ∈ Uni k (m + 1))
    (hκ : κ ∈ Kmax k (m + 1)) (hg : g = u * torus t * κ) : IsInt (t (Fin.last m)).1 ∧ ‖(t (Fin.last m)).1.1‖ ≤ 2 * (m + 1) ∧
      ∀ i, ‖(t i).1.2‖ ≤ p₀ ^ (2 * m) * ‖(t (Fin.last m)).1.2‖ := by
  have row := (isFramed_of_sharp_ne_zero e hF.support ne).lastRow
  refine ⟨fun v => ?_, le_of_sq_le_sq ?_ (by positivity), fun i => ?_⟩
  · obtain ⟨i, hi⟩ := (content_eq hu hκ hg v).2
    exact hi ▸ (row i).1 v
  · rw [← sum_sq_lastRow hu hκ hg]
    calc _ ≤ ∑ _ : Fin (m + 1), (2 : ℝ) ^ 2 := by gcongr with i; exact (row i).2
      _ ≤ _ := by simp; nlinarith [m.cast_nonneg (α := ℝ)]
  have hW := isWhittaker_reduced e hF.whittaker z h
  have ne' : reduced e F z h g ≠ 0 := mul_ne_zero ne (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (absDet_pos g) _).ne')
  rw [hg, mul_assoc, hW u hu] at ne'
  have step := Sharp.norm_castSucc_le hψ hW (fixed_level_reduced e hF.level z h) hκ (right_ne_zero_of_mul ne')
  have mono : Monotone fun i : Fin (m + 1) => (p₀ : ℝ) ^ (2 * i.1) * ‖(t i).1.2‖ := Fin.monotone_iff_le_succ.2 fun i => by
    rw [Fin.val_succ, mul_add_one, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (step i) (by positivity)
  exact (le_mul_of_one_le_left (finNorm_nonneg _) (one_le_pow₀ (by exact_mod_cast hψ.prime.one_le))).trans (mono i.le_last)

end

theorem content_le_bigQ (hψ : IsChar p₀ ψ) {K : ℕ} (hK : 1 ≤ K) (hn : 2 * r < n) : ∀ᶠ D : ℝ in Filter.atTop,
    ∀ (y : ℝ) (F : G k n → ℂ), IsTest p₀ ψ y F → ∀ h z g, sharp e F (frame e h z g) ≠ 0 → Real.exp (-(K * D)) ≤ absDet g →
      (∀ u ∈ Uni k (m + 1), ∀ t, ∀ κ ∈ Kmax k (m + 1), g = u * torus t * κ → (bigQ K n D)⁻¹ ≤ ‖(t (Fin.last m)).1.2‖) ∧
      ∀ v : Place k, bigQ K n D < below v → ∃ i, Valued.v ((g (Fin.last m) i).2 v) = 1 := by
  have gap : (0 : ℝ) < K * (2 * (m + 1) / n - 1) := mul_pos (by exact_mod_cast hK)
    (sub_pos.2 ((one_lt_div (by exact_mod_cast (by omega : 0 < n))).2 (by exact_mod_cast (by omega : n < 2 * (m + 1)))))
  filter_upwards [(Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop gap)).eventually_gt_atTop
    (((m + 1).factorial * 2 ^ (m + 1)) ^ 2 * (p₀ ^ (2 * m)) ^ (m + 1))] with D hD y F hF h z g ne le
  have QPositive : 0 < bigQ K n D := Real.exp_pos _
  have main : ∀ u ∈ Uni k (m + 1), ∀ t, ∀ κ ∈ Kmax k (m + 1), g = u * torus t * κ → (bigQ K n D)⁻¹ ≤ ‖(t (Fin.last m)).1.2‖ := by
    intro u hu t κ hκ hg
    by_contra! lt
    have fin : ‖g.1.det.2‖ ≤ (p₀ ^ (2 * m)) ^ (m + 1) * (bigQ K n D)⁻¹ ^ (m + 1) := by
      rw [hg, norm_det_snd_mul, norm_det_snd_mul, det_of_mem_Uni hu, (norm_det_of_mem_maximalCompact hκ).2, norm_det_torus, Prod.snd_one,
        finNorm_one, one_mul, mul_one, ← mul_pow, ← Fin.prod_const (m + 1)]
      exact Finset.prod_le_prod₀ (fun i _ => finNorm_nonneg _) fun i _ =>
        ((content_dvd e hψ hF ne hu hκ hg).2.2 i).trans (by gcongr)
    have inf := (det_of_mul_mem_intBox (isFramed_of_sharp_ne_zero e hF.support ne).quotient).2.1
    replace le := le.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) inf 2) fin (finNorm_nonneg _) (sq_nonneg _))
    rw [← mul_assoc] at le
    refine (le.trans_lt (mul_lt_mul_of_pos_right hD (by positivity))).ne ?_
    rw [Function.comp_apply, bigQ, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, id]
    congr 1
    push_cast
    ring
  refine ⟨main, fun v hv => ?_⟩
  obtain ⟨u, hu, t, κ, hκ, hg, -⟩ := iwasawa g
  obtain ⟨i, hi⟩ := (content_eq hu hκ hg v).2
  have int := (content_dvd e hψ hF ne hu hκ hg).1
  refine ⟨i, hi.trans ((int v).eq_of_not_lt fun lt => ?_)⟩
  have hN : 0 < ResidueFieldSize v := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
  have := (main u hu t κ hκ hg).trans (int.finNorm_le_of_divides (v := v) (l := 1) (by
    rw [val_eq_ideleOrd, ← WithZero.exp_zero, WithZero.exp_lt_exp] at lt
    rw [Divides, val_eq_ideleOrd, WithZero.exp_le_exp]
    omega))
  rw [pow_one, inv_le_inv₀ QPositive (by exact_mod_cast hN)] at this
  exact (this.trans_lt hv).not_ge (by exact_mod_cast Nat.minFac_le hN)

end AutomorphicGLn.Family
