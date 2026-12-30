import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.FullVariance
noncomputable section
namespace SteinbergRankThree.Isogeny.State
open Matrix Filter Topology Cls Gaussian Chains MeasureTheory
set_option linter.unusedSectionVars false
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]

theorem reflect {x y : κ → ℝ} (h : x ⬝ᵥ x = y ⬝ᵥ y) : ∃ O : Matrix κ κ ℝ, Oᵀ * O = 1 ∧ O *ᵥ x = y ∧ ∀ z, z ⬝ᵥ x = z ⬝ᵥ y → O *ᵥ z = z := by
  obtain rfl | n := eq_or_ne x y
  · exact ⟨1, by simp⟩
  obtain ⟨v, rfl⟩ : ∃ v, y = x - v := ⟨x - y, by simp⟩
  have n : v ⬝ᵥ v ≠ 0 := fun e => n (by simp [dotProduct_self_eq_zero.1 e])
  have h : v ⬝ᵥ x = v ⬝ᵥ v / 2 := by simp [dotProduct_comm x v] at h; linarith
  have e z : (1 - (2 / v ⬝ᵥ v) • vecMulVec v v) *ᵥ z = z - (2 / v ⬝ᵥ v * v ⬝ᵥ z) • v := by
    simp [sub_mulVec, smul_mulVec, vecMulVec_mulVec, mul_smul]
  refine ⟨1 - (2 / v ⬝ᵥ v) • vecMulVec v v, ext_iff_mulVec.2 fun z => ?_, by simp [e, h, n], fun z k => ?_⟩
  · rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec, ← mulVec_mulVec, e, e]
    ext; simp; field_simp; ring
  · have : v ⬝ᵥ z = 0 := by rw [dotProduct_sub, dotProduct_comm z v] at k; linarith
    simp [e, this]

theorem rotate {u v x y : κ → ℝ} (a : u ⬝ᵥ u = x ⬝ᵥ x) (b : v ⬝ᵥ v = y ⬝ᵥ y) (c : u ⬝ᵥ v = x ⬝ᵥ y) :
    ∃ O : Matrix κ κ ℝ, Oᵀ * O = 1 ∧ O *ᵥ u = x ∧ O *ᵥ v = y := by
  obtain ⟨O, o, rfl, -⟩ := reflect a
  have e u v : O *ᵥ u ⬝ᵥ O *ᵥ v = u ⬝ᵥ v := by rw [dotProduct_mulVec, vecMul_mulVec, o, vecMul_one]
  obtain ⟨P, p, h, k⟩ := reflect ((e v v).trans b)
  exact ⟨P * O, by rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, p, Matrix.one_mul, o],
    by rw [← mulVec_mulVec, k _ ((e u v).trans c)], by rw [← mulVec_mulVec, h]⟩

theorem line_axis (f) (t : κ) : line f (Pi.single t 1) = Pi.single f (single t t 1) := by rw [line, single_eq_single_vecMulVec_single]

theorem sum_axes (f) : ∑ t : κ, line f (Pi.single t 1) = Pi.single f 1 := by
  simp only [line_axis, ← weightedMatrixPair_single, ← map_sum, sum_single_one]

theorem axis_le (f) (t : κ) : (1 - line f (Pi.single t 1)).Nonneg := fun g => by
  obtain rfl | e := eq_or_ne g f
  · rw [line_axis, Pi.sub_apply, Pi.single_eq_same, Pi.one_apply, ← diagonal_single, ← diagonal_one, diagonal_sub]
    exact .diagonal fun i => by by_cases e : i = t <;> simp [e]
  · simpa [line, e] using PosSemidef.one

theorem bracket_axis {Γ : Form κ} (h : IsMoment Γ) (f s) :
    Γ.bracket (line f (Pi.single s 1)) 1 = ∑ t, Γ (weightedMatrixPair (Pi.single f 1) (single s t 1)) (weightedMatrixPair (Pi.single f 1) (single s t 1)) := by
  rw [line_axis, Form.bracket_apply, Fintype.sum_eq_single f fun g n => by simp [n], Fintype.sum_eq_single s fun g n => by simp [n.symm]]
  simp only [Pi.single_eq_same, Matrix.one_mul, Pi.one_apply, single_mul_single_same, mul_one]
  exact Finset.sum_congr rfl fun j _ => by rw [← weightedMatrixPair_single, ← weightedMatrixPair_single, h.swap]

variable {S : Chains ι} [L : Fact S.Lawful] (μ : State S κ)

theorem instability_avg_tilt (f) {s t t' : α} (n : t ≠ s) (n' : t' ≠ s) {k l θ : ℝ} (p : 0 ≤ l) (e : θ ^ 2 = l * (1 + l)) :
    let Z := line f (Pi.single s 1) + k • 1; let Y := Z + l • (line f (Pi.single s 1) - line f (Pi.single t' 1))
    Y.Nonneg → (μ.avg α).meanInstability (Z + θ • weightedMatrixPair (Pi.single f 1) (single s t 1 + single t s 1)) = (μ.avg α).meanInstability Y := by
  intro Z Y y
  obtain ⟨a, ha⟩ : ∃ a, a ^ 2 = (1 + l) * (1 + 2 * l) := ⟨_, Real.sq_sqrt (by positivity)⟩
  obtain ⟨b, hb⟩ : ∃ b, b ^ 2 = l * (1 + 2 * l) := ⟨_, Real.sq_sqrt (by positivity)⟩
  obtain ⟨O, o, u, v⟩ := rotate (u := a • Pi.single s 1) (v := b • Pi.single t' 1) (x := (1 + l) • Pi.single s 1 + θ • Pi.single t 1)
    (y := l • Pi.single s 1 + (-θ) • Pi.single t 1) (by simp [n, n.symm]; linarith) (by simp [n, n.symm]; linarith) (by simp [n, n.symm, n']; linarith)
  rw [← μ.instability_avg_push_orthogonal y o]
  congr 1
  refine smul_right_injective _ (by positivity : 1 + 2 * l ≠ 0) ?_
  have i : push O 1 = 1 := funext fun _ => by simpa [push] using mul_eq_one_comm.1 o
  have j : (1 + 2 * l) • Y = ((1 + 2 * l) * k) • 1 + line f (a • Pi.single s 1) - line f (b • Pi.single t' 1) := by
    simp only [line_smul, ha, hb, Y, Z]; module
  beta_reduce
  rw [← push_smul, j, push_sub, push_add, push_smul, push_line, push_line, i, u, v]
  simp only [Z, line, weightedMatrixPair_single, add_vecMulVec, vecMulVec_add, smul_vecMulVec, vecMulVec_smul, ← single_eq_single_vecMulVec_single,
    Pi.single_add, Pi.single_smul]
  module

theorem exists_tilt [Nontrivial α] (f) (s : α) {e : ℝ} (e0 : 0 < e) : let k := (Fintype.card α : ℝ)⁻¹; let F := (μ.avg α).meanInstability
    let Z := line f (Pi.single s 1) + k • 1
    ∃ ν, (μ.avg α).Coarser ν ∧ ν.meanInstability Z ≤ F Z + e ∧
      (2 - e) * F Z ≤ 4 * ν.G.bracket (line f (Pi.single s 1)) (k • 1) + e⁻¹ * F (k • (1 : Cls α) + k • (Pi.single f 1 : Cls α)) + 2 * e := by
  intro k F Z
  have k0 : 0 < k := by positivity
  have k1 : Fintype.card α * k = 1 := mul_inv_cancel₀ (by positivity)
  have H : IsSublinearSquare F _ := (μ.avg α).isHeat
  have z : Z.Nonneg := (nonneg_line _ _).add (nonneg_one.smul k0.le)
  set U : Cls α := k • (1 : Cls α) + k • (Pi.single f 1 : Cls α)
  have u : U.Nonneg := (nonneg_one.smul k0.le).add ((nonneg_single f .one).smul k0.le)
  let q := (2 - e) * F Z - e⁻¹ * F U - e
  let Ξ (t : α) := weightedMatrixPair (Pi.single f 1) (single s t 1 + single t s 1)
  have key {t} (n : t ≠ s) : ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ θ : ℝ, θ ^ 2 = l * (1 + l) → F Z + θ ^ 2 * q ≤ k * F Z + (1 - k) * F (Z + θ • Ξ t) := by
    have E : ∀ᶠ l : ℝ in 𝓝 0, e * F Z + (1 + l * e) * (1 + l) * q + (l + e⁻¹) * F U < (2 + l) * F Z :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp only [q]; linarith)
    filter_upwards [nhdsWithin_le_nhds E, Ioo_mem_nhdsGT k0] with l E ⟨p, p'⟩ θ h
    let Y (t : α) := Z + l • (line f (Pi.single s 1) - line f (Pi.single t 1))
    have y t : (Y t).Nonneg := by
      convert (((nonneg_line f (Pi.single s 1)).smul (by positivity : 0 ≤ 1 + l)).add (nonneg_one.smul (sub_pos.2 p').le)).add
        ((axis_le f t).smul p.le) using 1
      simp only [Y, Z]; module
    have w : ∑ _t : α, k = 1 := by simpa using k1
    have J := H.convexOn.map_sum_le (fun _ _ => k0.le) w fun t _ => y t
    have A := H.add (H.convexOn.1.sum_mem (fun _ _ => k0.le) w fun t _ => y t) (u.smul p.le) (mul_pos p e0)
    have B : ∑ t, k • Y t + l • U = (1 + l) • Z := by
      simp only [Y, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_axes, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ]
      simp only [U, Z]
      match_scalars <;> grind
    have C t' : F (Y t') = F (Z + θ • Ξ t) + if t' = s then F Z - F (Z + θ • Ξ t) else 0 := by
      split_ifs with n'
      · simp [Y, n']
      · exact (μ.instability_avg_tilt f n n' p.le h (y t')).symm.trans (add_zero _).symm
    rw [B, H.smul z (by positivity), H.smul u p.le, show (1 + (l * e)⁻¹) * (l ^ 2 * F U) = l * (l + e⁻¹) * F U by field_simp] at A
    conv_rhs at J => simp only [← Finset.smul_sum, C]; simp [Finset.sum_add_distrib]; rw [mul_add, ← mul_assoc, mul_comm k, k1]
    refine le_trans (le_of_mul_le_mul_left ?_ (by positivity : 0 < 1 + l * e)) (J.trans_eq (by ring))
    rw [h]
    linarith [mul_lt_mul_of_pos_left E p]
  have T : Tendsto (fun l : ℝ => √(l * (1 + l))) (𝓝[>] 0) (𝓝[>] 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).inf (tendsto_principal_principal.2 fun l (p : 0 < l) => Real.sqrt_pos.2 (by positivity))
  have k2 : 0 < 1 - k := sub_pos.2 (inv_lt_one_of_one_lt₀ (mod_cast Fintype.one_lt_card))
  obtain ⟨ν, c, a, b⟩ := (μ.avg α).touch_all (Nat.cast_nonneg (Fintype.card α))
    (by simpa [Z, smul_smul, k1] using (nonneg_line f (Pi.single s 1)).smul (Nat.cast_nonneg (Fintype.card α))) z .univ
    (fun t : {t // t ≠ s} => Ξ t) (fun _ => q / (1 - k)) (fun _ => isSymm_pair _ _ _) (fun t => T.frequently (Eventually.frequently <| by
      filter_upwards [key t.2, self_mem_nhdsWithin] with l h (p : 0 < l)
      have s := Real.sq_sqrt (by positivity : 0 ≤ l * (1 + l))
      have a := h _ s
      have b := h _ ((neg_sq _).trans s)
      rw [neg_smul, ← sub_eq_add_neg] at b
      rw [← mul_div_cancel₀ q k2.ne'] at a b
      generalize q / (1 - k) = q at a b ⊢
      exact le_of_mul_le_mul_left (by linarith) k2)) e0
  refine ⟨ν, c, a, ?_⟩
  rw [map_smul, bracket_axis (ν.isMoment bounds_g), Fintype.sum_eq_add_sum_subtype_ne _ s, smul_eq_mul]
  have b := mul_le_mul_of_nonneg_left (Finset.sum_le_sum b) k0.le
  have n (x : ℝ) : k * ∑ _t : {t // t ≠ s}, x = (1 - k) * x := by simp [Nat.cast_pred Fintype.card_pos]; linear_combination x * k1
  rw [Finset.sum_add_distrib, mul_add, n, n, mul_div_cancel₀ _ k2.ne'] at b
  simp only [Ξ, (ν.isMoment bounds_g).pair, ← Finset.mul_sum, q] at b
  linarith [mul_pos k0 e0, mul_nonneg k0.le ((ν.isMoment bounds_g).nonneg (weightedMatrixPair (Pi.single f 1) (single s s 1)))]

theorem instability_avg_line (f) (s : α → ℝ) : (μ.avg α).meanInstability (line f s) = (∫ x, μ.meanInstability (line f x) ∂gauss κ) * (s ⬝ᵥ s) ^ 2 := by
  obtain rfl | ⟨t, u, n, rfl⟩ := exists_unit s
  · simpa [line] using (μ.avg α).isHeat.smul nonneg_zero le_rfl
  rw [line_smul, (μ.avg α).isHeat.smul (nonneg_line _ _) (sq_nonneg t), μ.instability_avg_eq_integral (nonneg_line _ _),
    ← Gaussian.integral_comp (preserving_mulVec n) (μ.isHeat.continuous (continuous_line f) (nonneg_line f)).aestronglyMeasurable]
  simp [push_line, n]; ring

theorem direction {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1 / 8) (h : ∀ f, μ.meanInstability (Pi.single f 1) ≤ e ^ 2) (f) :
    ∫ x, μ.meanInstability (line f x) ∂gauss κ ≤ (1 + 8 * e) * (μ.Q (Pi.single f 1) (Pi.single f 1) + 2 * μ.Q.total f f) + 56 * e := by
  obtain ⟨m, m0, m1, m2⟩ := ((eventually_ge_atTop 2).and (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const e0).and
    (eventually_all.2 fun f => μ.eventually_instability_avg_le f (pow_pos e0 2)))).exists
  have := Fin.nontrivial_iff_two_le.2 m0
  obtain ⟨s⟩ : Nonempty (Fin m) := inferInstance
  obtain ⟨ν, c, a, b⟩ := μ.exists_tilt f s e0
  rw [Fintype.card_fin] at a b
  have k0 : 0 ≤ (m : ℝ)⁻¹ := by positivity
  have F := μ.instability_avg_line f (Pi.single s 1)
  have Q := μ.form_line bounds_M f f (Pi.single s 1)
  simp only [single_dotProduct, Pi.single_eq_same, mul_one, one_pow] at F Q
  have B : (μ.avg _).Q.bracket (line f (Pi.single s 1)) ((m : ℝ)⁻¹ • 1) =
      (m : ℝ)⁻¹ * (μ.Q (Pi.single f 1) (Pi.single f 1) + μ.Q.total f f) + μ.Q.total f f := by
    have t (t : Fin m) : (μ.avg _).Q (weightedMatrixPair (Pi.single f 1) (single s t 1)) (weightedMatrixPair (Pi.single f 1) (single s t 1)) =
        (if t = s then μ.Q (Pi.single f 1) (Pi.single f 1) + μ.Q.total f f else 0) + μ.Q.total f f := by
      rw [μ.form_avg bounds_M, weightedMatrixPair_single]
      obtain rfl | n := eq_or_ne t s
      · simp; ring
      · simp [n, n.symm]
    rw [map_smul, bracket_axis (isMoment _ bounds_M)]
    simp [t, Finset.sum_add_distrib]
    field_simp
  have H := (μ.avg (Fin m)).isHeat
  have l := nonneg_line f (Pi.single s 1)
  have n f : Nonneg ((m : ℝ)⁻¹ • Pi.single f 1 : Cls (Fin m)) := (nonneg_single f .one).smul k0
  have j : Nonneg ((m : ℝ)⁻¹ • 1 : Cls (Fin m)) := nonneg_one.smul k0
  have J : (μ.avg (Fin m)).meanInstability ((m : ℝ)⁻¹ • 1) ≤ 8 * e ^ 2 := by
    have := H.add (n true) (n false) one_pos
    rw [← smul_add, show (Pi.single true 1 + Pi.single false 1 : Cls (Fin m)) = 1 by funext f; cases f <;> simp] at this
    linarith only [this, m2 true, m2 false, h true, h false]
  have U : e⁻¹ * (μ.avg (Fin m)).meanInstability ((m : ℝ)⁻¹ • (1 : Cls (Fin m)) + (m : ℝ)⁻¹ • (Pi.single f 1 : Cls (Fin m))) ≤ 20 * e :=
    (inv_mul_le_iff₀ e0).2 (by linarith only [H.add j (n f) one_pos, J, m2 f, h f])
  have X : -2 * (μ.avg _).Q (line f (Pi.single s 1)) ((m : ℝ)⁻¹ • 1) ≤ e * (μ.avg _).Q (line f (Pi.single s 1)) (line f (Pi.single s 1)) + 8 * e :=
    le_of_mul_le_mul_left (by linarith only [J, (μ.avg _).form_le bounds_M j,
      ((μ.avg _).isMoment bounds_M).two_mul_le (line f (Pi.single s 1)) ((m : ℝ)⁻¹ • 1) (-e)]) e0
  have bog := ν.bogomolov l j
  have q0 := (μ.isMoment bounds_M).nonneg (Pi.single f 1)
  have t0 := (μ.isMoment bounds_M).energy_nonneg (Pi.single f 1)
  rw [c.Q, B] at bog
  rw [Q] at X
  have main : (1 - e) * (μ.avg _).meanInstability (line f (Pi.single s 1)) ≤ (1 + 3 * e) * (μ.Q (Pi.single f 1) (Pi.single f 1) + 2 * μ.Q.total f f) + 28 * e := by
    linarith only [bog, q0, a, b, U, X, c.meanInstability_le l, mul_le_mul_of_nonneg_left (H.add l j one_pos) e0.le, mul_le_mul_of_nonneg_left J e0.le,
      mul_le_mul_of_nonneg_right m1 (add_nonneg q0 t0), mul_nonneg e0.le t0, pow_le_of_le_one e0.le (by linarith only [e1]) three_ne_zero]
  have x : 0 ≤ e * (μ.Q (Pi.single f 1) (Pi.single f 1) + 2 * μ.Q.total f f) := by positivity
  rw [F] at main
  exact le_of_mul_le_mul_left (by nlinarith only [main, x, e0, e1]) (by linarith only [e1] : 0 < 1 - e)

end SteinbergRankThree.Isogeny.State
