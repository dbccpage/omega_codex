import Gln.PadicHodgeTheory.DeRham.TateSen.IntegralOverconvergence
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.Taylor
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.AnalyticVectors

noncomputable section

namespace DeRhamLocal.TransportAux

open Filter Topology ExpansionAux

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem one_lt_p : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

theorem exists_appr_eq {γ : PadicAbsoluteGaloisGroup₃ p} (h : ‖cyclotomicCharSubOne γ‖ < 1) (j : ℕ) :
    ∃ u, (chi p γ : ℤ_[p]).appr (j + 1) = p * u + 1 := by
  have h1 : (p : ℤ_[p]) ∣ (chi p γ : ℤ_[p]) - 1 := by
    rw [← PadicInt.norm_lt_one_iff_dvd]
    exact h
  have h2 : (p : ℤ_[p]) ∣ (chi p γ : ℤ_[p]) - ((chi p γ : ℤ_[p]).appr (j + 1) : ℕ) :=
    (dvd_pow_self _ (Nat.succ_ne_zero j)).trans (Ideal.mem_span_singleton.1 (PadicInt.appr_spec (j + 1) _))
  generalize (chi p γ : ℤ_[p]).appr (j + 1) = a at h2
  have h3 : (p : ℤ_[p]) ∣ (((a : ℤ) - (1 : ℕ) : ℤ) : ℤ_[p]) := by
    convert dvd_sub h1 h2 using 1
    push_cast; ring
  rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_int_lt_one_iff_dvd] at h3
  have h4 : 1 % p = a % p := Nat.modEq_iff_dvd.2 h3
  rw [Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] at h4
  exact ⟨a / p, by rw [h4]; exact (Nat.div_add_mod a p).symm⟩

theorem norm_pow_sub_one_le {x : ExtendedRobbaField p} (h : ‖x‖ = 1) (u : ℕ) : ‖x ^ u - 1‖ ≤ ‖x - 1‖ := by
  induction u with
  | zero => simp
  | succ u ih =>
    have e : x ^ (u + 1) - 1 = x * (x ^ u - 1) + (x - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rwa [norm_mul, h, one_mul]

theorem norm_smul_sub_cyclotomicTeichmullerRobba_le {γ : PadicAbsoluteGaloisGroup₃ p} (h : ‖cyclotomicCharSubOne γ‖ < 1) (n : ℕ) :
    ‖γ • CyclotomicTeichmullerRobba p (n + 2) - CyclotomicTeichmullerRobba p (n + 2)‖ ≤ ‖CyclotomicTeichmullerRobba p (n + 1) - 1‖ := by
  have t := (continuous_res.tendsto _).comp (tendsto_pow_appr_cyclotomicTeichmullerInterval γ (n + 2))
  rw [res_smul] at t
  refine le_of_tendsto ((t.comp (tendsto_add_atTop_nat 1)).sub_const (CyclotomicTeichmullerRobba p (n + 2))).norm
    (Eventually.of_forall fun j => ?_)
  obtain ⟨u, hu⟩ := exists_appr_eq h j
  simp only [Function.comp_apply, hu]
  rw [pow_succ, pow_mul, EI_succ_pow_p_eq, map_mul, map_pow]
  change ‖CyclotomicTeichmullerRobba p (n + 1) ^ u * CyclotomicTeichmullerRobba p (n + 2) - CyclotomicTeichmullerRobba p (n + 2)‖ ≤ _
  rw [← sub_one_mul, norm_mul, norm_cyclotomicTeichmullerRobba₂, mul_one]
  exact norm_pow_sub_one_le (norm_cyclotomicTeichmullerRobba₂ n) u

theorem gain_mono {i j : ℕ} (h : i ≤ j) : (𝐪 : ℝ) ^ (𝐪 ^ i : ℝ) ≤ 𝐪 ^ (𝐪 ^ j : ℝ) :=
  Real.rpow_le_rpow_of_exponent_ge q_pos q_lt_one.le (pow_le_pow_of_le_one q_pos.le q_lt_one.le h)

theorem gain_pos (i : ℕ) : (0 : ℝ) < 𝐪 ^ (𝐪 ^ i : ℝ) := Real.rpow_pos_of_pos q_pos _

theorem norm_cyclotomicTeichmullerRobba_sub_one_le_mul (n : ℕ) : ‖CyclotomicTeichmullerRobba p (n + 1) - 1‖ ≤ 𝐪 ^ (𝐪 ^ (n + 2) : ℝ) * ‖CyclotomicTeichmullerRobba p (n + 2) - 1‖ := by
  rw [norm_cyclotomicTeichmullerRobba_sub_one, norm_cyclotomicTeichmullerRobba_sub_one, ← Real.rpow_add q_pos]
  refine Real.rpow_le_rpow_of_exponent_ge q_pos q_lt_one.le ?_
  have h1 := one_lt_p (p := p)
  have h2 : (p : ℝ) - 1 ≠ 0 := (sub_pos.2 h1).ne'
  have h3 : (p : ℝ) ≠ 0 := (one_pos.trans h1).ne'
  have e : rad p / (((p : ℝ) - 1) * (p : ℝ) ^ n) =
      𝐪 ^ (n + 1) * rad p + rad p / (((p : ℝ) - 1) * (p : ℝ) ^ (n + 1)) := by
    rw [inv_pow]; field_simp; ring
  rw [e, pow_succ _ (n + 1)]
  have := mul_le_mul_of_nonneg_left (inv_lt_rad (p := p)).le (pow_nonneg (q_pos (p := p)).le (n + 1))
  linarith

theorem norm_smul_sub_le_of_mem_cyclotomicLayerField {γ : PadicAbsoluteGaloisGroup₃ p} (h : ‖cyclotomicCharSubOne γ‖ < 1) {n : ℕ} {a : ExtendedRobbaField p} (ha : a ∈ CyclotomicLayerField₂ p (n + 2)) :
    ‖γ • a - a‖ ≤ 𝐪 ^ (𝐪 ^ (n + 2) : ℝ) * ‖a‖ := by
  refine le_of_mul_le_mul_right ((norm_smul_sub_le γ ha).trans ?_) (norm_cyclotomicTeichmullerRobba_sub_one_pos (n + 1))
  calc _ ≤ 𝐪 ^ (𝐪 ^ (n + 2) : ℝ) * ‖CyclotomicTeichmullerRobba p (n + 2) - 1‖ * ‖a‖ :=
        mul_le_mul_of_nonneg_right ((norm_smul_sub_cyclotomicTeichmullerRobba_le h n).trans (norm_cyclotomicTeichmullerRobba_sub_one_le_mul n)) (norm_nonneg _)
    _ = _ := by ring

theorem norm_smul_Lam {γ : PadicAbsoluteGaloisGroup₃ p} (h : ‖cyclotomicCharSubOne γ‖ < 1) {n : ℕ} {b : ExtendedRobbaInterval p} (hb : b ∈ Lam p (n + 2)) :
    ‖γ • b - b‖ ≤ 𝐪 ^ (𝐪 ^ (n + 3) : ℝ) * ‖b‖ := by
  rw [norm_robbaInterval_eq_max, map_sub, map_sub, res_smul, frob_smul, norm_robbaInterval_eq_max b]
  exact max_le ((norm_smul_sub_le_of_mem_cyclotomicLayerField h (n := n + 1) hb.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left ..) (gain_pos _).le))
    ((norm_smul_sub_le_of_mem_cyclotomicLayerField h (n := n + 1) (cyclotomicLevel_le_succ _ hb.2)).trans
      (mul_le_mul_of_nonneg_left (le_max_right ..) (gain_pos _).le))

variable {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]}
  {n : ℕ} {Y Q : Matrix d d (ExtendedRobbaInterval p)}

theorem mem_span_one {Z : Matrix d d (ExtendedRobbaInterval p)} :
    Z ∈ span n (1 : Matrix d d (ExtendedRobbaInterval p)) ↔ ∀ i j, Z i j ∈ Lam p (n + 1) := by
  change (∀ i j, (Z * (1 : Matrix d d (ExtendedRobbaInterval p))) i j ∈ Lam p (n + 1)) ↔ _
  rw [mul_one]

theorem mul_mem_span (inv : Q * Y = 1) {Z : Matrix d d (ExtendedRobbaInterval p)} (h : Z ∈ span n (1 : Matrix d d (ExtendedRobbaInterval p))) :
    Z * Y ∈ span n Q := fun i j => by
  rw [mul_assoc, mul_eq_one_comm.1 inv]
  exact h i j

def coordinateMatrixAction (inv : Q * Y = 1) (hY : ∀ g i j, (star ρ g Y * Q) i j ∈ Lam p (n + 1)) :
    PadicAbsoluteGaloisGroup₃ p →* Module.End ℚ_[p] (span n (1 : Matrix d d (ExtendedRobbaInterval p))) where
  toFun g :=
    { toFun a := ⟨star ρ g (a.1 * Y) * Q, mem_span_one.2 (star_mem inv hY g (mul_mem_span inv a.2))⟩
      map_add' a b := Subtype.ext <| by
        change star ρ g ((a.1 + b.1) * Y) * Q = star ρ g (a.1 * Y) * Q + star ρ g (b.1 * Y) * Q
        rw [← add_mul, add_mul a.1]
        exact congrArg (fun v : span n Q => v.1 * Q)
          ((analyticVectorsAction inv hY g).map_add ⟨_, mul_mem_span inv a.2⟩ ⟨_, mul_mem_span inv b.2⟩)
      map_smul' c a := Subtype.ext <| by
        change star ρ g ((c • a.1) * Y) * Q = c • (star ρ g (a.1 * Y) * Q)
        rw [← Matrix.smul_mul, Matrix.smul_mul c a.1]
        exact congrArg (fun v : span n Q => v.1 * Q) ((analyticVectorsAction inv hY g).map_smul c ⟨_, mul_mem_span inv a.2⟩) }
  map_one' := LinearMap.ext fun a => Subtype.ext <| by
    change star ρ 1 (a.1 * Y) * Q = a.1
    rw [star_one', mul_assoc, mul_eq_one_comm.1 inv, mul_one]
  map_mul' g g' := LinearMap.ext fun a => Subtype.ext <| by
    change star ρ (g * g') (a.1 * Y) * Q = star ρ g (star ρ g' (a.1 * Y) * Q * Y) * Q
    rw [star_mul', mul_assoc _ Q Y, inv, mul_one]

theorem norm_act_sub {γ : PadicAbsoluteGaloisGroup₃ p} (h : ‖cyclotomicCharSubOne γ‖ < 1) (near : ‖star ρ γ Y * Q - 1‖ ≤ 𝐪 ^ (𝐪 ^ (n + 3) : ℝ))
    {Z : Matrix d d (ExtendedRobbaInterval p)} (hZ : ∀ i j, Z i j ∈ Lam p (n + 2)) :
    ‖star ρ γ (Z * Y) * Q - Z‖ ≤ 𝐪 ^ (𝐪 ^ (n + 3) : ℝ) * ‖Z‖ := by
  have pos := gain_pos (p := p) (n + 3)
  have e : star ρ γ (Z * Y) * Q - Z = Z.map (γ • ·) * (star ρ γ Y * Q - 1) + (Z.map (γ • ·) - Z) := by
    rw [star_mul_left, mul_sub, mul_one, mul_assoc, sub_add_sub_cancel]
  have n1 : ‖Z.map (γ • ·)‖ ≤ ‖Z‖ := (mat_norm_le_iff (norm_nonneg _)).2 fun i j =>
    (norm_robbaIntervalMap _ _).trans_le (mat_norm_entry_le Z i j)
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_mul_le _ _).trans ?_) ?_)
  · rw [mul_comm]
    exact mul_le_mul near n1 (norm_nonneg _) pos.le
  · exact (mat_norm_le_iff (by positivity)).2 fun i j =>
      (norm_smul_Lam h (hZ i j)).trans (mul_le_mul_of_nonneg_left (mat_norm_entry_le _ i j) pos.le)

theorem exists_series (cont : Continuous ρ) (inv : Q * Y = 1) (fix : ∀ h ∈ (chi p).ker, star ρ h Y = Y)
    (hY : ∀ g i j, (star ρ g Y * Q) i j ∈ Lam p (n + 2)) {γ : PadicAbsoluteGaloisGroup₃ p} {k : ℕ} (two : 2 ≤ k)
    (hγ : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k) (near : ‖star ρ γ Y * Q - 1‖ ≤ 𝐪 ^ (𝐪 ^ (n + 3) : ℝ)) :
    ∃ c : ℕ → Matrix d d (ExtendedRobbaInterval p), c 0 = Y ∧ (∀ i, ‖c i‖ ≤ (p : ℝ) ^ ((k + (n + 3) + 2) * i) * ‖Y‖) ∧
      ∀ g, ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ (k + (n + 3) + 3) → HasSum (fun i => cyclotomicCharSubOne g ^ i • c i) (star ρ g Y) := by
  have lt : ‖cyclotomicCharSubOne γ‖ < 1 := hγ.trans_lt (pow_lt_one₀ q_pos.le q_lt_one (by omega))
  have : CompleteSpace (span (n + 1) (1 : Matrix d d (ExtendedRobbaInterval p))) := (isClosed_span _ _).completeSpace_coe
  obtain ⟨N, h4, h5⟩ := @exists_nabla_bound p _ (span (n + 1) (1 : Matrix d d (ExtendedRobbaInterval p))) _ _ this _ (coordinateMatrixAction inv hY)
    (fun h hh => LinearMap.ext fun a => Subtype.ext <| by
      change star ρ h (a.1 * Y) * Q = a.1
      have : a.1.map (h • ·) = a.1 := Matrix.ext fun i j => smul_eq_of_mem_Lam hh (mem_span_one.1 a.2 i j)
      rw [star_mul_left, fix h hh, this, mul_assoc, mul_eq_one_comm.1 inv, mul_one])
    (fun v => ((continuous_star cont (v.1 * Y)).matrix_mul continuous_const).subtype_mk _)
    γ k (n + 3) two hγ (fun v => norm_act_sub lt near (mem_span_one.1 v.2))
  have one : (1 : Matrix d d (ExtendedRobbaInterval p)) ∈ span (n + 1) (1 : Matrix d d (ExtendedRobbaInterval p)) := mem_span_one.2 fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine ⟨fun i => (bin p N i ⟨1, one⟩).1 * Y, one_mul Y, fun i => (norm_mul_le _ _).trans ?_, fun g hg => ?_⟩
  · exact mul_le_mul_of_nonneg_right ((h4 i _).trans (mul_le_of_le_one_right (by positivity) mat_norm_one_le))
      (norm_nonneg _)
  · have h : HasSum (fun i => cyclotomicCharSubOne g ^ i • (bin p N i ⟨1, one⟩).1) (star ρ g (1 * Y) * Q) :=
      (h5 g hg ⟨1, one⟩).map (span (n + 1) (1 : Matrix d d (ExtendedRobbaInterval p))).subtype continuous_subtype_val
    have h' := h.mul_right Y
    rw [one_mul, mul_assoc, inv, mul_one] at h'
    exact hasSum_of_eq h' fun i => (Matrix.smul_mul ..).symm

end DeRhamLocal.TransportAux
