import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.Free
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse MeasureTheory Function

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {F : G k n → ℂ}

abbrev Pos := {d : ℚ // 0 < d}

theorem realUnit_val (x : ℝ) (d : Pos) : (realUnit k x d).1 = ((Real.exp x : ℂ), (principal k d.1).2) := rfl

theorem realUnit_inv_val (x : ℝ) (d : Pos) : (realUnit k x d)⁻¹.1 = ((Real.exp x : ℂ)⁻¹, (principal k (d.1 : k)⁻¹).2) := rfl

theorem exists_int {q : ℕ} {z : ℂ} {d : ℚ} (h : IsInt ((q : Adele k) * (z, (principal k d).2))) : ∃ b : ℤ, b = q * d :=
  (isInt_ratCast_iff (k := k)).1 (by rw [Rat.cast_mul, map_mul, Rat.cast_natCast, map_natCast]; exact h)

theorem exists_bounds (h : CompactMod (Uni k n) F) : ∃ (S : Finset (Fin n → Pos)) (K : Set (Fin n → ℝ)), IsCompact K ∧
    ∀ (x : Fin n → ℝ) (d : Fin n → Pos), F (torus fun i => realUnit k (x i) (d i)) ≠ 0 → d ∈ S ∧ x ∈ K := by
  obtain ⟨C, hC, h⟩ := h
  have key (i : Fin n) : ∃ (S : Finset Pos) (R : ℝ), ∀ (x : Fin n → ℝ) (d : Fin n → Pos),
      F (torus fun i => realUnit k (x i) (d i)) ≠ 0 → d i ∈ S ∧ x i ∈ Set.Icc (-R) R := by
    obtain ⟨q, R, hq, H⟩ := exists_box_superset ((hC.union hC.inv).image (Units.continuous_val.matrix_elem i i))
    refine ⟨((Finset.Icc (0 : ℤ) (q * q)).image fun b : ℤ => (b / q : ℚ)).subtype _, R, fun x d z => ?_⟩
    obtain ⟨u, hu, c⟩ := h _ z
    have h1 := H _ ⟨_, .inl c, rfl⟩
    have h2 := H _ ⟨_, .inr (Set.inv_mem_inv.2 c), rfl⟩
    simp only [mul_inv_rev, ← map_inv, mul_torus_apply, torus_mul_apply, hu i i le_rfl, inv_mem hu i i le_rfl, Units.val_one,
      Matrix.one_apply_eq, one_mul, mul_one, Pi.inv_apply, realUnit_val, realUnit_inv_val, ← Rat.cast_inv] at h1 h2
    obtain ⟨b, hb⟩ := exists_int h1.1
    obtain ⟨b', hb'⟩ := exists_int h2.1
    have pos := (d i).2
    refine ⟨Finset.mem_subtype.2 (Finset.mem_image.2 ⟨b, Finset.mem_Icc.2 ⟨?_, Int.le_of_dvd (by positivity) ⟨b', ?_⟩⟩, ?_⟩), ?_⟩
    · qify; rw [hb]; positivity
    · qify; rw [hb, hb']; field_simp
    · rw [hb]; field_simp
    have e1 := h1.2
    have e2 := h2.2
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, ← Real.exp_neg] at e1 e2
    constructor <;> linarith [Real.add_one_le_exp (x i), Real.add_one_le_exp (-x i)]
  choose S R H using key
  exact ⟨Fintype.piFinset S, _, isCompact_univ_pi fun i => isCompact_Icc (a := -R i) (b := R i), fun x d z =>
    ⟨Fintype.mem_piFinset.2 fun i => (H i x d z).1, fun i _ => (H i x d z).2⟩⟩

def term (F : G k n → ℂ) (d : Fin n → Pos) (x : Fin n → ℝ) : ℂ :=
  F (torus fun i => realUnit k (x i) (d i)) * (∏ i, (Real.exp (x i) / (d i).1) ^ (2 * i.1 + 1 - n : ℤ) : ℝ)

theorem flicker_eq (F : G k n → ℂ) : flickerIntegral₂ F = ∑' d, ∫ x, term F d x := rfl

theorem exists_finset_term (h : CompactMod (Uni k n) F) : ∃ S : Finset (Fin n → Pos), ∀ d ∉ S, ∀ x, term F d x = 0 := by
  obtain ⟨S, K, -, H⟩ := exists_bounds h
  exact ⟨S, fun d hd x => by_contra fun z => hd (H x d (left_ne_zero_of_mul z)).1⟩

theorem integrable_term (c : Continuous F) (h : CompactMod (Uni k n) F) (d) : Integrable (term F d) := by
  obtain ⟨S, K, hK, H⟩ := exists_bounds h
  have u (d) : Continuous fun x => realUnit k x d := Units.continuous_iff.2
    ⟨by simp only [comp_def, realUnit_val]; fun_prop, by simp only [realUnit_inv_val]; fun_prop (disch := simp)⟩
  refine Continuous.integrable_of_hasCompactSupport ?_ (.intro hK fun x hx => by_contra fun z => hx (H x d (left_ne_zero_of_mul z)).2)
  refine (c.comp (continuous_torus.comp (continuous_pi fun i => (u _).comp (continuous_apply i)))).mul
    (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun i _ => .zpow₀ (by fun_prop) _ fun x => .inl ?_))
  have := (d i).2; positivity

theorem flickerIntegral₂_sum {ι : Type*} {s : Finset ι} {F : ι → G k n → ℂ} (c : ι → ℂ) (cont : ∀ i, Continuous (F i))
    (cpt : ∀ i, CompactMod (Uni k n) (F i)) : flickerIntegral₂ (∑ i ∈ s, c i • F i) = ∑ i ∈ s, c i * flickerIntegral₂ (F i) := by
  have sum (i) : HasSum (fun d => ∫ x, term (F i) d x) (flickerIntegral₂ (F i)) := by
    obtain ⟨S, h⟩ := exists_finset_term (cpt i)
    exact (summable_of_ne_finset_zero (s := S) fun d hd => by simp [h d hd]).hasSum
  refine (flicker_eq _).trans ((hasSum_sum fun i _ => (sum i).mul_left (c i)).congr_fun fun d => ?_).tsum_eq
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (integrable_term (cont i) (cpt i) d).const_mul _]
  simp only [term, Finset.sum_apply, Finset.sum_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem flickerIntegral₂_eq_zero_of_local (c : Continuous F) (h : CompactMod (Uni k n) F) {p : ℕ} (hp : p.Prime) {P : Pos} (hP : P.1 = p)
    (H : ∀ x (d : Fin n → Pos), (∀ i, padicValRat p (d i).1 = 0) → ∑' l : Fin n → ℤ, term F (fun i => d i * P ^ l i) x = 0) :
    flickerIntegral₂ F = 0 := by
  have := Fact.mk hp
  obtain ⟨S, hS⟩ := exists_finset_term h
  rw [flicker_eq, tsum_eq_sum (s := S) fun d hd => by simp [hS d hd], ← integral_finsetSum _ fun d _ => integrable_term c h d]
  suffices ∀ T : (Fin n → Pos) → ℂ, (∀ d ∉ S, T d = 0) →
      (∀ d : Fin n → Pos, (∀ i, padicValRat p (d i).1 = 0) → ∑' l : Fin n → ℤ, T (fun i => d i * P ^ l i) = 0) → ∑ d ∈ S, T d = 0 by
    simp only [fun x => this (term F · x) (hS · · x) (H x), integral_zero]
  clear H hS
  intro T hS H
  have val (d : Pos) (l : ℤ) : padicValRat p (d * P ^ l).1 = padicValRat p d.1 + l := by
    rw [Positive.val_mul, padicValRat.mul d.2.ne' (P ^ l).2.ne', Positive.coe_zpow, hP, padicValRat.zpow,
      padicValRat.self hp.one_lt, mul_one]
  let e : {d : Fin n → Pos // ∀ i, padicValRat p (d i).1 = 0} × (Fin n → ℤ) ≃ (Fin n → Pos) :=
    { toFun y i := y.1.1 i * P ^ y.2 i
      invFun d := (⟨fun i => d i * P ^ (-padicValRat p (d i).1), fun i => by rw [val, add_neg_cancel]⟩,
        fun i => padicValRat p (d i).1)
      left_inv y := by simp only [val, y.1.2, zero_add, zpow_neg, mul_inv_cancel_right]
      right_inv d := by simp only [zpow_neg, inv_mul_cancel_right] }
  have z (d) : ∑' l, T (e (d, l)) = 0 := H d.1 d.2
  clear_value e
  have s : HasSum (fun y => T (e y)) (∑ d ∈ S, T d) := (e.hasSum_iff (f := T)).2 (hasSum_sum_of_ne_finset_zero hS)
  simp only [← s.tsum_eq, s.summable.tsum_prod, z, tsum_zero]

end AutomorphicGLn.Family.Free
