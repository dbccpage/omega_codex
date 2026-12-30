import Gln.GaussianModel.SteinbergForms.Local.RationalLines.LevelTubes

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Matrix Function
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {n i : ℕ} {o : Fin n} {r : ℝ} {h : Matrix (Fin n) (Fin n) ℚ_[ℓ]} {c : ℚ_[ℓ]}

theorem polySet_near (N : ‖c‖ = (ℓ : ℝ)⁻¹ ^ i) (p : 0 < r) : ∀ᶠ C in atTop, ∀ K, ∃ δ > 0, ∀ᶠ k in atTop, ∀ y x x' : Roots ℂ_[ℓ], ‖y - c • unity‖ ≤ δ → ‖x - x'‖ ≤ δ →
    ∀ s ∈ Icc 0 K, x' ∈ polySet k (c • unity) r (s + C) → x ∈ polySet k y r s := by
  have q := p_pos
  have z : c ≠ 0 := norm_pos_iff.1 (N ▸ pow_pos inv_p_pos _)
  have E := norm_pos_iff.2 (smul_ne_zero z (unity_ne_zero (K := ℂ_[ℓ])))
  obtain ⟨a, A⟩ := (eventually_small ℂ_[ℓ] (norm_pos_iff.2 (unity_ne_zero (K := ℂ_[ℓ])))).exists
  obtain ⟨b, B⟩ := ((tendsto_pow_pow inv_p_pos.le inv_p_lt).eventually_le_const E).exists
  have P : 0 < r * ℓ ^ i := by positivity
  obtain ⟨D, sh, D0⟩ := ((eventually_shift p (‖(c • unity : Roots ℂ_[ℓ])‖ ^ ℓ)⁻¹).and (eventually_ge_atTop 0)).exists
  rw [← map_add_atTop_eq D, eventually_map]
  filter_upwards [eventually_shift P ((ℓ : ℝ)⁻¹ * (ℓ : ℝ)⁻¹ ^ a * ((ℓ : ℝ)⁻¹ / 2))⁻¹] with C H K
  obtain ⟨J, l⟩ := exists_nat_ge ((K + D) / (r * ℓ ^ i))
  refine ⟨min (‖(c • unity : Roots ℂ_[ℓ])‖ ^ ℓ ^ J) _, lt_min (by positivity) (half_pos E), ?_⟩
  filter_upwards [eventually_ge_atTop i, eventually_ge_atTop (b + J)] with k ki kb y x x' u v s ⟨s0, sK⟩ I
  rw [le_min_iff] at u v
  have Y := norm_eq_of_near (u.2.trans_lt (half_lt_self E))
  have y0 := norm_pos_iff.1 (Y ▸ E)
  set j := ⌈(s + D) / (r * ℓ ^ i)⌉₊
  have jJ : j ≤ J := Nat.ceil_le.2 (by grw [sK, l])
  have pw (m : ℕ) : (ℓ : ℝ)⁻¹ ^ m = (ℓ : ℝ) ^ (-m : ℝ) := by simp
  obtain ⟨d, d1, T⟩ := exists_torsion (x := c⁻¹ • x') (j + a) <| by
    have := poly_near_graph (x := x') (x' := x') (y := c • unity) (δ := 0) N ki (by simp) (by simp)
    rw [zero_pow (NeZero.ne _), max_eq_left (by simp), max_eq_left (by simp)] at this
    have : ‖x' c⁻¹ - 1‖ ≤ (ℓ : ℝ) ^ (-((s + D + C) / (r * ℓ ^ i))) := le_of_pow_le_pow_left₀ (NeZero.ne (ℓ ^ i)) (p_rpow_pos _).le <|
      this.ge.trans ((mem_polySet.1 I).trans_eq (by rw [← Real.rpow_mul_natCast q.le]; congr 1; push_cast; field_simp; ring))
    have o : (ℓ : ℝ) ^ (-((s + D) / (r * ℓ ^ i))) * (ℓ : ℝ)⁻¹ ≤ (ℓ : ℝ)⁻¹ ^ j := by
      rw [pw, ← div_eq_mul_inv, ← Real.rpow_sub_one q.ne', p_rpow_le]; linarith [Nat.ceil_lt_add_one (show 0 ≤ (s + D) / (r * ℓ ^ i) by positivity)]
    grw [Roots.smul_apply, mul_one, this, (inv_mul_le_iff₀ (by positivity)).1 (H _), pow_add, ← o]; apply le_of_eq; ring
  have sm {w : Roots ℂ_[ℓ]} (l : ‖w‖ ≤ ‖(c • unity : Roots ℂ_[ℓ])‖ ^ ℓ ^ J) : ‖(ℓ : ℚ_[ℓ])⁻¹ ^ j • w‖ ≤ ‖y‖ := le_of_pow_le_pow_left₀ (NeZero.ne (ℓ ^ j)) (norm_nonneg _) <| by
    grw [norm_root_pow, l, ← Y]; exact pow_le_pow_of_le_one (norm_nonneg _) y.norm_lt_one.le (Nat.pow_le_pow_right p_prime.pos jJ)
  have X : ‖(ℓ : ℚ_[ℓ])⁻¹ ^ j • (x - d • y)‖ ≤ ‖y‖ := by
    have : ‖c • (ℓ : ℚ_[ℓ])⁻¹ ^ j • (c⁻¹ • x' - d • unity)‖ ≤ ‖y‖ := by
      rw [Y, Roots.norm_smul z, Roots.norm_smul z]; gcongr; exact A _ (by rwa [Roots.smul_apply, ← pow_add])
    exact le_of_eq_of_le (congrArg _ (by match_scalars <;> field_simp <;> ring)) (sub_le (add_le this (sm v.1)) (sm ((smul_le d1 _).trans u.1)))
  have e : x - d • y = (ℓ : ℚ_[ℓ]) ^ j • (ℓ : ℚ_[ℓ])⁻¹ ^ j • (x - d • y) := by rw [inv_pow, smul_inv_smul₀ (pow_ne_zero _ p_ne)]
  have := (poly_near_leg (k := k - j) (x := x) y0 (Y ▸ (pow_le_pow_of_le_one inv_p_pos.le inv_p_lt.le (Nat.pow_le_pow_right p_prime.pos (by omega))).trans B) j
    (sub_add_cancel x _ ▸ add_le (by rw [e]; exact (smul_le (mod_cast nat_le (ℓ ^ j)) _).trans X) (smul_le d1 y))).1
  rw [Nat.sub_add_cancel (by omega), ← leg_sub y0 x d, e, fn.map_smul, leg_smul y0, norm_pow, Padic.norm_p, Real.rpow_pow_comm inv_p_pos.le,
    max_eq_right (mul_le_of_le_one_right (by positivity) (le_trans (NNReal.coe_le_coe.2 (leg_le y0 X)) y.norm_lt_one.le)), show y.size = (c • unity : Roots ℂ_[ℓ]).size by simp only [size, Y],
    size_smul, size_unity, N, Y] at this
  grw [mem_polySet, ← sh, le_inv_mul_iff₀ (by positivity), this, pw j, ← Real.rpow_mul q.le, p_rpow_le, neg_mul, neg_le_neg_iff, inv_pow, inv_inv, mul_one,
    ← div_le_iff₀ (by positivity), div_div]
  exact Nat.le_ceil _

theorem Mesh.shift_near (M : Mesh o h) (I : ∀ v, ‖v‖ ≤ 1 → ‖h *ᵥ v‖ ≤ 1) {u : ℚ_[ℓ]} (N : ‖M.q o * u‖ = (ℓ : ℝ)⁻¹ ^ i) (p : 0 < r) :
    ∀ᶠ C in atTop, ∀ K, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ k in atTop, ∀ y : Roots Cl, ‖y - u • unity‖ ≤ δ → Shift C K (M.line k r (u • unity)) (M.line k r y) := by
  filter_upwards [polySet_near N p, eventually_ge_atTop 0] with C H c K
  obtain ⟨δ, d, H⟩ := H K
  filter_upwards [Ioo_mem_nhdsGT d] with ε e
  filter_upwards [H] with k H y l s m x J
  have L {c : ℚ_[ℓ]} (a : ‖c‖ ≤ 1) : ‖c • up y - c • up (u • unity : Roots Cl)‖ ≤ δ := by grw [← smul_sub, smul_le a, ← map_sub, norm_up, l, e.2]
  rw [mul_smul, ← up_unity (K := Cl), ← up.map_smul] at H
  exact M.mem_tube.2 ((M.mem_tube.1 J).imp fun w J => ⟨H _ _ _ (L (M.q_le I o))
    (by rw [sub_sub_sub_cancel_left, norm_sub_rev]; exact L ((norm_le_pi_norm _ o).trans (I _ (M.v_le w)))) s m J.1, fun j e => (J.2 j e).trans (p_rpow_le.2 (by linarith))⟩)

end SteinbergForms.Local
