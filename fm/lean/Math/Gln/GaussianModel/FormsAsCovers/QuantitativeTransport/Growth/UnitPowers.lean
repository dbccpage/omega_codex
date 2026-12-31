import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Growth.Defs

namespace FormsAsCovers.Rate
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety FormsAsCovers.Sheaf FormsAsCovers.Sheaf.Growth FormsAsCovers.Sheaf.Ring Filter Topology
open Grand.Toric (seg)
open scoped Pointwise

variable {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ} {X : Variety K E d} {D Q : Val E → ℝ} {ε : ℝ} {φ : E}

theorem vol_shift (D) (φ : E) : X.vol (fun G => D G + G φ) = X.vol D := by
  rw [Pads.vol, ← X.map_Γ, gauge_map_eq _ (injective_act X (X.unit.val_isUnit φ))]; rfl

theorem vol_seg_neg : X.vol (D + seg (-φ)) = X.vol (D + seg φ) := by rw [← vol_shift _ φ]; congr 1; ext G; simp [seg]; grind

theorem map_value (p : IsPolytope D) (φ : E) (k : ℕ) :
    (polys (k + 1) (X.Γ (D + seg φ))).map (value (Values K)ᵐᵒᵖ _ (X.unit φ)) = X.Γ (D + (k + 1) • seg φ) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (polys_le fun j l ξ m => ?_)) ?_
  · rw [Submodule.mem_comap, value_single, ← AddChar.map_nsmul_eq_pow, succ_nsmul, add_left_comm]
    refine X.unit_mem (fun G => ?_) _ _ m
    exact (map_nsmul G j φ).trans_le (nsmul_le_nsmul (le_max_left ..) (Toric.seg_nonneg φ G) (Nat.le_of_lt_succ l))
  induction k with
  | zero => exact fun ξ m => ⟨.single 0 ξ, single_mem one_pos (by simpa using m), by simp⟩
  | succ k ih =>
    have := congrArg (Submodule.map (X.act (X.unit φ))) (X.Γ_exact (p.add ((Toric.isPolytope_seg φ).natCast_smul k)) φ).2
    rw [Submodule.map_sup, sup_comm, X.map_Γ, X.map_Γ _ fun G => _ + |G φ|] at this
    have : X.Γ (D + (k + 1) • seg φ) ⊔ (X.Γ (D + (k + 1) • seg φ)).map (X.act (X.unit φ)) = X.Γ (D + (k + 1 + 1) • seg φ) := by
      convert this using 4 <;> simp [seg, add_mul, funext_iff] <;> grind
    grw [← this, ih, sup_le_iff]
    refine ⟨Submodule.map_mono (polys_mono (by simp) le_rfl), ?_⟩
    rintro _ ⟨_, ⟨u, m, rfl⟩, rfl⟩
    exact ⟨times (Values K)ᵐᵒᵖ _ (.X : Polynomial X.Lim) u, times_mem m (by simp) fun j _ m => by rw [Polynomial.coeff_X]; split <;> simp [m],
      by rw [value_times fun _ => X.commute_unit ..]; simp⟩

theorem Rk_ker_value (p : IsPolytope D) (φ : E) (k : ℕ) :
    Rk (polys (k + 1) (X.Γ (D + seg φ)) ⊓ (value (Values K)ᵐᵒᵖ _ (X.unit φ)).ker) ⊥ = .ofReal (k * X.vol D) := by
  have := Rk.map_add_ker (value (Values K)ᵐᵒᵖ X.Amb (X.unit φ)) (polys (k + 1) (X.Γ (D + seg φ)))
  have v := vol_nonneg X D
  rw [map_value p, gauge_polys, Rk_Γ, Rk_Γ] at this
  refine (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (this.trans ?_)
  rw [← ENNReal.ofReal_add (by simp) (by positivity), vol_nsmul_seg X p, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; push_cast; ring

set_option maxHeartbeats 600000 in
theorem vol_mul_norm_le (p : IsPolytope (D + Q)) (φ : E) {P : Polynomial X.Lim} (m : ∀ i, P.coeff i ∈ X.𝒜 D) (z : ℕ) :
    X.vol (Q + seg φ) * ‖P.eval (z : X.Lim)‖ ≤ X.vol (D + Q + seg φ) * ‖P.eval (X.unit φ)‖ + X.vol (D + Q) := by
  have v := vol_nonneg X (D + Q)
  have v' := vol_nonneg X (D + Q + seg φ)
  have v'' := vol_nonneg X (Q + seg φ)
  have one := sub_nonneg.2 (rank_le_one (P.eval (z : X.Lim)))
  by_contra! lt
  obtain ⟨k, big⟩ := exists_lt_nsmul (sub_pos.2 lt) ((P.natDegree + 1) * (X.vol (D + Q + seg φ) * ‖P.eval (X.unit φ)‖ + X.vol (D + Q)))
  let A := polys k (X.Γ (Q + seg φ))
  have le : A.map (times (Values K)ᵐᵒᵖ _ P) ≤ polys (k + P.natDegree + 1) (X.Γ (D + Q + seg φ)) :=
    Submodule.map_le_iff_le_comap.2 fun _ h => times_mem h (by simp) (add_assoc D .. ▸ (m · _))
  have range : (A.map (times (Values K)ᵐᵒᵖ _ P)).map (value _ _ (X.unit φ)) ≤ X.Γ (D + Q + (k + P.natDegree + 1) • seg φ) ⊓ (X.act (P.eval (X.unit φ))).range :=
    le_inf ((Submodule.map_mono le).trans (map_value p ..).le) (by rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩; exact ⟨_, (value_times (fun _ => X.commute_unit ..) u).symm⟩)
  have sum := (Rk.map_add_ker (times (Values K)ᵐᵒᵖ X.Amb P) A).ge
  grw [← Rk.map_add_ker (value (Values K)ᵐᵒᵖ X.Amb (X.unit φ)) (A.map _), Rk.mono_left range, Rk.mono_left (inf_le_inf_right _ le), Rk_ker_value p,
    gauge_ker_times _ _ z, gauge_polys, Rk_Γ, Rk_ker_le, Rk_range_le, vol_nsmul_seg_le X p _ (Nat.succ_pos _), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at sum
  simp only [nsmul_eq_mul] at big; push_cast at sum; linarith

variable (X) in
structure IsNarrowPolytope (θ : ℝ) (D : Val E → ℝ) (φ : E) : Prop where
  polytope : IsPolytope D
  big : Ring.Absorbs X D
  le : X.vol D ≤ θ * X.vol (D + seg φ)

theorem IsNarrowPolytope.neg (h : IsNarrowPolytope X ε D φ) : IsNarrowPolytope X ε D (-φ) := ⟨h.1, h.2, by rw [vol_seg_neg]; exact h.3⟩

variable (d) in
theorem exists_norm_eval_le_norm_eval_unit (pos : 0 < ε) : ∃ θ > 0, ∀ {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {X : Variety K E d} {D φ}, IsNarrowPolytope X θ D φ →
    ∀ {P : Polynomial X.Lim}, (∀ i, P.coeff i ∈ X.𝒜 D) → ∀ z : ℕ, ‖P.eval (z : X.Lim)‖ ≤ ‖P.eval (X.unit φ)‖ + ε := by
  obtain ⟨m, m0, small⟩ := ((eventually_gt_atTop 0).and ((((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).pow d).eventually_le_const
    (u := 1 + ε / 2) (by simpa))).exists
  refine ⟨ε / 2 / (m + 1 : ℕ) ^ d, by positivity, fun {K E} _ _ _ X D φ ⟨p, ab, le⟩ P mem z => ?_⟩
  have h := vol_mul_norm_le (Q := (m : ℝ) • D) (by fun_prop) φ mem z
  have one : D ≤ (m : ℝ) • D := le_smul_of_one_le_left ab.nonneg (mod_cast m0)
  have v := ab.vol_pos.trans_le (vol_mono X (le_add_of_le_of_nonneg one (Toric.seg_nonneg φ)))
  have a : X.vol (D + (m : ℝ) • D) ≤ ε / 2 * X.vol ((m : ℝ) • D + seg φ) := by
    grw [show D + (m : ℝ) • D = ((m + 1 : ℕ) : ℝ) • D by push_cast; module, vol_nat_smul X p, le, ← one]; exact le_of_eq (by field_simp)
  have b : X.vol (D + (m : ℝ) • D + seg φ) ≤ (1 + ε / 2) * X.vol ((m : ℝ) • D + seg φ) := by
    have := Ring.vol_smul X (D := (m : ℝ) • D + seg φ) (by fun_prop) (q := 1 + (m : ℚ)⁻¹) (by positivity)
    push_cast at this
    grw [← small, ← this, smul_add]
    refine vol_mono X (add_le_add (le_of_eq ?_) (le_smul_of_one_le_left (Toric.seg_nonneg φ) (by simp)))
    match_scalars; field_simp; ring
  grw [a, b] at h
  exact le_of_mul_le_mul_left (by nlinarith [mul_nonneg (mul_pos v pos).le (sub_nonneg.2 (rank_le_one (P.eval (X.unit φ))))]) v

variable (d) in
theorem exists_unit_powers_growth (pos : 0 < ε) : ∃ θ > 0, ∀ {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {X : Variety K E d} {D φ}, IsNarrowPolytope X θ D φ →
    ∀ {V : Set X.Lim}, V.Finite → V ⊆ X.𝒜 D → ∀ Λ > 0, ∀ n : ℕ,
      excess (UltraPower K late) Λ V ∅ - ε ≤ excess (UltraPower K late) (Λ * (n + 1)) (Growth.powers (X.unit φ) n * V) ∅ := by
  refine (exists_norm_eval_le_norm_eval_unit d pos).imp fun θ => .imp_right fun h K E _ _ _ X D φ slim V f sub Λ p n => (div_one _).ge.trans (le_excess_powers f p le_rfl fun j _ v m => ?_)
  have mem i : v i ∈ X.𝒜 D := (Submodule.span_le (p := secs X D)).2 sub (m i)
  have lead := h slim.neg (P := ∑ i ∈ .range (j + 1), .monomial (j - i) (v i)) (fun k => by
    rw [Polynomial.finsetSum_coeff]; exact sum_mem fun i _ => by rw [Polynomial.coeff_monomial]; split <;> simp [mem]) 0
  rw [Nat.cast_zero, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single_of_mem j (by simp) fun i m n => Polynomial.coeff_monomial_of_ne _ (by simp at m; omega), Nat.sub_self,
    Polynomial.coeff_monomial_same, Polynomial.eval_finsetSum, Finset.sum_congr rfl (g := fun i => X.unit (j • -φ) * (X.unit φ ^ i * v i)) fun i m => by
      simp only [Polynomial.eval_monomial, ← mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_nsmul_eq_pow]
      rw [(X.commute_unit ..).eq, sub_nsmul _ (Finset.mem_range_succ_iff.1 m)]; simp, ← Finset.mul_sum] at lead
  grw [lead, rank_mul_le_right, one_mul]

theorem eventually_isNarrowPolytope (h : X.vol X.H < X.vol (X.H + seg φ)) (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 0 < p → IsNarrowPolytope X ε ((n : ℝ)⁻¹ • (X.H + seg (p • φ))) (p • φ) := by
  have H := X.polytope
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos pos (sub_pos.2 h))).eventually_ge_atTop (X.vol (X.H + seg φ))]
    with n n0 big p p0
  have scale {D} (p : IsPolytope D) := Ring.vol_smul X p (q := (n : ℚ)⁻¹) (by positivity)
  push_cast at scale
  refine ⟨by simpa using (H.add (Toric.isPolytope_seg (p • φ))).ratCast_smul (q := (n : ℚ)⁻¹) (by positivity),
    ⟨(n : ℝ)⁻¹, by positivity, by gcongr; simpa using Toric.seg_nonneg _⟩, ?_⟩
  rw [show (n : ℝ)⁻¹ • (X.H + seg (p • φ)) + seg (p • φ) = (n : ℝ)⁻¹ • (X.H + ((n + 1) * p) • seg φ) by rw [Toric.seg_nsmul]; match_scalars <;> field_simp; ring,
    Toric.seg_nsmul, scale (by fun_prop), scale (by fun_prop), vol_nsmul_seg X H, vol_nsmul_seg X H, mul_left_comm]
  gcongr _ * ?_
  have p1 : (1 : ℝ) ≤ p := mod_cast p0
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 p1) X.vol_pos.le, mul_pos pos X.vol_pos, mul_nonneg p.cast_nonneg (mul_pos pos (sub_pos.2 h)).le,
    mul_le_mul_of_nonneg_left big p.cast_nonneg]

end FormsAsCovers.Rate
