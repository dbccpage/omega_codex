import Gln.GaussianModel.SteinbergForms.Leaf.Periods

noncomputable section

namespace SteinbergForms.Cover.Points

open SteinbergRankThree.Datum (ℓ)
open Leaf Leaf.Roots Filter Topology Set Matrix
open scoped MatrixGroups NNReal

variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {n : ℕ} {x y : Roots ℂ_[ℓ]} {a b : ℚ_[ℓ]}
  {I : Type*} {l : Filter I} {t T : ℝ}

theorem ne_of_size (p : 0 < t) (h : t ≤ y.size) : y ≠ 0 := by rintro rfl; simp [p.not_ge] at h

theorem norm_anti (h : x ≠ 0) (k : x.size ≤ y.size) : ‖y‖ ≤ ‖x‖ := (size_le_size h (ne_of_size (size_pos h) k)).1 k

theorem smul_le_smul (h : y ≠ 0) : ‖a • y‖ ≤ ‖b • y‖ ↔ ‖a‖ ≤ ‖b‖ := by
  obtain rfl | u := eq_or_ne a 0; · simp
  obtain rfl | v := eq_or_ne b 0; · simp [h]
  rw [← size_le_size (smul_ne_zero v h) (smul_ne_zero u h), size_smul, size_smul, mul_le_mul_iff_left₀ (size_pos h), inv_le_inv₀] <;> simpa

theorem smul_mono (h : ‖x‖ ≤ ‖y‖) (a : ℚ_[ℓ]) : ‖a • x‖ ≤ ‖a • y‖ := by
  obtain rfl | u := eq_or_ne a 0; · simp
  rw [Roots.norm_smul u, Roots.norm_smul u]; gcongr

theorem tendsto_smul (a : ℚ_[ℓ]) {x : I → Roots K} (h : Tendsto x l (𝓝 0)) : Tendsto (a • x ·) l (𝓝 0) := by
  obtain rfl | u := eq_or_ne a 0; · simpa using tendsto_const_nhds
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Roots.norm_smul u, u] using h.norm.rpow_const (p := ‖a‖⁻¹) (.inr (by positivity))

theorem gauss_smul (h : y ≠ 0) (k : ℤ) : gauss y.size (fn ((ℓ : ℚ_[ℓ]) ^ k • y)) = pw (k * y.size) * ‖y‖₊ := by
  rw [map_smul, Algebra.smul_def, map_mul, gauss_algebraMap (size_pos h), gauss_fn le_rfl (le_mul_of_one_le_left (size_pos h).le ell_gt.le), ← negPower_rpow]
  congr 2; ext; simp [pw]

theorem leg_sub_smul (h : y ≠ 0) (x : Roots ℂ_[ℓ]) (c : ℚ_[ℓ]) : y.leg (fn (x - c • y)) = y.leg (fn x) := by
  rw [sub_eq_add_neg, map_add]; exact y.leg.map_add_supp _ ((leg_eq_zero h).2 ⟨-c, by simp⟩)

theorem leg_le_of_norm (h : y ≠ 0) {k : ℤ} (l : ‖x‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ k • y‖) : y.leg (fn x) ≤ pw (k * y.size) * ‖y‖₊ :=
  gauss_smul h k ▸ (leg_le_gauss _ h).trans ((gauss_fn_le_iff (size_pos h)).2 l)

theorem exists_nearest (h : y ≠ 0) (x : Roots ℂ_[ℓ]) : ∃ c : ℚ_[ℓ], (∀ a : ℚ_[ℓ], ‖x - c • y‖ ≤ ‖x - a • y‖) ∧
    ∀ k : ℤ, y.leg (fn x) ≤ pw (k * y.size) * ‖y‖₊ → ‖x - c • y‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ k • y‖ :=
  (exists_leg_eq h x).imp fun c e => by
    simp only [← gauss_fn_le_iff (size_pos h), ← e, gauss_smul h]
    exact ⟨fun a => leg_sub_smul h x a ▸ leg_le_gauss _ h, fun _ => id⟩

theorem exists_annulus (p : 0 < t) (T : ℝ) : ∃ c > 0, ∃ d < 1, ∀ y : Roots ℂ_[ℓ], y.size ∈ Icc t T → ‖y‖₊ ∈ Icc c d := by
  have := sub_pos.2 ell_gt
  have := ell_gt_zero
  refine ⟨pw (T * ℓ / (ℓ - 1)), by simp, pw (t * ℓ / (ℓ - 1)), powNeg_lt_one_iff.2 (by positivity), fun y ⟨a, b⟩ => ?_⟩
  rw [nnnorm_eq (ne_of_size p a)]; constructor <;> gcongr

theorem exists_leg_le (p : 0 < t) (T : ℝ) {r : ℝ} (h : r < 1) :
    ∃ a : ℚ_[ℓ], ∃ C, ∀ x y : Roots ℂ_[ℓ], y.size ∈ Icc t T → ‖x‖ ≤ r → ‖x‖ ≤ ‖a • y‖ ∧ y.leg (fn x) ≤ C := by
  obtain ⟨c, q, _, -, b⟩ := exists_annulus p T
  obtain ⟨k, e⟩ := exists_pow_lt_of_lt_one (NNReal.coe_pos.2 q) h
  refine ⟨ℓ ^ (-k : ℤ), pw (-k * T) * 1, fun x y m l => ?_⟩
  have : ‖x‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ (-k : ℤ) • y‖ := by
    simpa using smul_mono (x := (ℓ : ℚ_[ℓ]) ^ k • x) (y := y) (by
      grw [Roots.norm_smul (by simp), ← show (c : ℝ) ≤ ‖y‖ from (b y m).1, ← e, ← l]
      rw [show ‖(ℓ : ℚ_[ℓ]) ^ k‖⁻¹ = (ℓ ^ k : ℕ) by simp, Real.rpow_natCast]
      exact pow_le_pow_of_le_one (norm_nonneg x) x.norm_lt_one.le (Nat.lt_pow_self (n := k) ell_prime.one_lt).le) (ℓ ^ (-k : ℤ))
  exact ⟨this, (leg_le_of_norm (ne_of_size p m.1) this).trans (mul_le_mul' (negPower_anti (by push_cast; nlinarith [m.2, k.cast_nonneg (α := ℝ)])) y.norm_lt_one.le)⟩

section
variable {x y : I → Roots ℂ_[ℓ]} (p : 0 < t) (m : ∀ i, (y i).size ∈ Icc t T)
include p m

theorem eventually_smul {ε : ℝ} (e : 0 < ε) : ∀ᶠ a : ℚ_[ℓ] in 𝓝 0, ∀ i, ‖a • y i‖ < ε := by
  obtain ⟨c, q⟩ := NormedField.exists_lt_norm ℚ_[ℓ] t⁻¹
  filter_upwards [((c • unity : Roots ℂ_[ℓ]).continuous_smul.norm.tendsto' 0 0 (by simp)).eventually_lt_const e] with a h i
  exact (smul_mono (norm_anti (by simpa using (inv_pos.2 p).trans q) (by simpa [size_smul] using (inv_le_of_inv_le₀ p q.le).trans (m i).1)) a).trans_lt h

theorem exists_multiples (h : Tendsto (fun i => (y i).leg (fn (x i))) l (𝓝 0)) : ∃ c : I → ℚ_[ℓ], Tendsto (fun i => x i - c i • y i) l (𝓝 0) := by
  choose c _ u using fun i => exists_nearest (ne_of_size p (m i).1) (x i)
  obtain ⟨a, q, _, -, b⟩ := exists_annulus p T
  refine ⟨c, NormedAddGroup.tendsto_nhds_zero.2 fun ε e => ?_⟩
  obtain ⟨k, v⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).eventually (eventually_smul p m e)).exists
  filter_upwards [h.eventually_le_const (mul_pos (negPower_pos ((k : ℤ) * T)) q)] with i h
  exact (u i k (by grw [h, (b _ (m i)).1, (m i).2])).trans_lt (by simpa using v i)

theorem exists_multiple {l : Ultrafilter I} {r : ℝ} (o : r < 1) (b : ∀ᶠ i in l, ‖x i‖ ≤ r) (h : Tendsto (fun i => (y i).leg (fn (x i))) l (𝓝 0)) :
    ∃ c : ℚ_[ℓ], Tendsto (fun i => x i - c • y i) l (𝓝 0) := by
  obtain ⟨c, h⟩ := exists_multiples p m h
  obtain ⟨a, _, u⟩ := exists_leg_le p T (max_lt o one_half_lt_one)
  obtain ⟨d, -, v⟩ := (isCompact_closedBall (0 : ℚ_[ℓ]) ‖a‖).ultrafilter_le_nhds' (l.map c) <| show ∀ᶠ i in l, c i ∈ Metric.closedBall 0 ‖a‖ by
    filter_upwards [b, h.norm.eventually_le_const (u := 1 / 2) (by simp)] with i b h
    exact mem_closedBall_zero_iff.2 <| (smul_le_smul (ne_of_size p (m i).1)).1 (u _ _ (m i) (sub_sub_cancel (x i) (c i • y i) ▸
      norm_sub_le' (le_max_of_le_left b) (le_max_of_le_right h))).1
  have : Tendsto (fun i => (c i - d) • y i) l (𝓝 0) := NormedAddGroup.tendsto_nhds_zero.2 fun ε e =>
    ((tendsto_sub_nhds_zero_iff.2 v).eventually (eventually_smul p m e)).mono fun i h => h i
  exact ⟨d, by simpa [sub_smul] using h.add this⟩

end

theorem tendsto_entry (a : Matrix (Fin n) (Fin n) ℚ_[ℓ]) {z w : I → Shtuka K n} (h : Tendsto (fun i => (z i).entry - (w i).entry) l (𝓝 0)) :
    Tendsto (fun i => (a • z i).entry - (a • w i).entry) l (𝓝 0) := by
  simp only [tendsto_pi_nhds] at h ⊢
  exact fun i j => by simpa [Shtuka.entry_smul, Shtuka.site_apply, smul_sub] using tendsto_finsetSum .univ fun k _ => tendsto_smul (a i k) (h k j)

theorem up_smul (a : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (z : Shtuka K n) : (a • z).up = a • z.up := by
  ext i j : 3; simp [Shtuka.entry_smul, Shtuka.site_apply]

variable [NeZero n] {z : Shtuka K n}

def coords (z : Shtuka K n) (k : Fin 2) (j : Fin n) : ℝ≥0 := ![z.first, z.second] k (Pi.single j 1)

theorem coords_smul (o : log z.base ≠ 0) (s : SL(n, ℚ_[ℓ])) : coords (s • z) = coords z := by
  funext k j; fin_cases k <;> simp [coords, Shtuka.sl_smul, Shtuka.first, Shtuka.period_smul, Shtuka.second_smul o]

@[simp] theorem base_sl_smul (s : SL(n, ℚ_[ℓ])) : (s • z).base = z.base := by simp [Shtuka.sl_smul, Shtuka.base_smul]

theorem coords_first (j) : coords z 0 j = ‖z.period j‖₊ := by simp [coords, Shtuka.first, Pi.single_apply]

theorem coords_zero (o : log z.base ≠ 0) {k} (h : ∀ j ≠ 0, coords z k j < 1) : coords z k 0 = 1 := by
  obtain ⟨j, e⟩ : ∃ j, coords z k j = 1 := by
    fin_cases k
    · exact z.period_spec.2.1.imp fun j e => by simp [coords_first, e]
    exact (Finset.exists_mem_eq_sup _ Finset.univ_nonempty (coords z 1)).imp fun j e => e.2.symm.trans (Shtuka.sup_second o)
  rwa [not_not.1 (mt (h j) e.not_lt)] at e

theorem log_mul_coords (z : Shtuka K n) (i j k) : ‖log (z.entry i j)‖₊ * coords z 0 k = ‖log (z.entry i k)‖₊ * coords z 0 j := by
  obtain ⟨α, h⟩ := z.period_spec.2.2
  simp only [Shtuka.log] at h
  simp [h, coords_first, mul_right_comm]

theorem leg_mul_coords (o : log z.base ≠ 0) {i j c} (h : ∀ k ≠ j, z.base.leg (fn (z.entry i k)) * coords z 1 k ≤ c) :
    z.base.leg (fn (z.entry i j)) * coords z 1 j ≤ c := by
  obtain ⟨M, e⟩ : ∃ M, ∀ j, coords z 1 j = (Finset.univ.sup fun i => z.base.leg (z.mat.adjugate j i)) / M :=
    ⟨_, fun j => by simp [coords, Shtuka.second, Pi.single_apply]; rfl⟩
  obtain rfl | p := eq_zero_or_pos M; · simp [e]
  simp only [e, ← mul_div_assoc, div_le_iff₀ p] at h ⊢
  obtain ⟨a, -, e⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty fun i => z.base.leg (z.mat.adjugate j i)
  have d : z.base.leg (fn z.base) = 0 := (leg_eq_zero fun e => o (by simp [e])).2 ⟨1, by simp⟩
  have := congr($(z.mat.mul_adjugate) i a)
  rw [mul_apply, Fintype.sum_eq_add_sum_compl j] at this
  rw [e, ← map_mul, show fn (z.entry i j) = z.mat i j from rfl, eq_sub_of_add_eq this]
  refine Valuation.map_sub_le _ (by simp [z.det_mat, d]) (Valuation.map_sum_le _ fun k m => le_trans ?_ (h k (by simpa using m)))
  rw [map_mul]; exact mul_le_mul_right (Finset.le_sup (f := fun i => z.base.leg (z.mat.adjugate k i)) (Finset.mem_univ a)) _

theorem exists_unit_entry (A : Submodule ℚ_[ℓ] (Fin n → ℚ_[ℓ])) (j) : ∃ u, ‖u‖ ≤ 1 ∧ 1 ≤ ‖u j‖ ∧ (u ∈ A ∨ ∀ v ∈ A, v ⬝ᵥ u = 0) := by
  let f : (Fin n → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] (Fin n → ℚ_[ℓ]) ⧸ A := A.mkQ.restrictScalars _ ∘ₗ (Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ]).compLeft _
  have k (v) : f v = 0 ↔ (fun i => (v i : ℚ_[ℓ])) ∈ A := Submodule.Quotient.mk_eq_zero A
  have : Module.IsTorsionFree ℤ_[ℓ] ((Fin n → ℚ_[ℓ]) ⧸ A) := .trans_faithfulSMul ℤ_[ℓ] ℚ_[ℓ] _
  obtain ⟨g, e⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨P, q⟩ := Matrix.toLin'.surjective (g ∘ₗ f.rangeRestrict)
  replace q (v) : P *ᵥ v = g (f.rangeRestrict v) := congr($q v)
  have b (v : Fin n → ℤ_[ℓ]) : ‖fun i => (v i : ℚ_[ℓ])‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (v i).2
  obtain h | h := IsLocalRing.isUnit_or_isUnit_one_sub_self (P j j) <;> replace h := (PadicInt.isUnit_iff.1 h).ge
  · refine ⟨_, b (P j), h, .inr fun v m => ?_⟩
    obtain ⟨c, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[ℓ]) v
    choose w h using h
    replace h (i) : (w i : ℚ_[ℓ]) = c.1 * v i := h i
    have : f.rangeRestrict w = 0 := Subtype.ext ((k w).2 (by simp only [h]; exact A.smul_mem _ m))
    have : w ⬝ᵥ P j = 0 := (dotProduct_comm ..).trans (congrFun (show P *ᵥ w = 0 by rw [q, this, map_zero]) j)
    replace := congrArg PadicInt.Coe.ringHom this
    simpa [show ∀ x : ℤ_[ℓ], PadicInt.Coe.ringHom x = x from fun _ => rfl, dotProduct, h, mul_assoc, ← Finset.mul_sum] using this
  refine ⟨_, b (Pi.single j 1 - P *ᵥ Pi.single j 1), by simpa using show 1 ≤ ‖((1 - P j j : ℤ_[ℓ]) : ℚ_[ℓ])‖ from h, .inl ((k _).1 ?_)⟩
  rw [map_sub, q, sub_eq_zero]; exact congr(($e (f.rangeRestrict _)).1).symm

theorem admissible (o : log z.base ≠ 0) (h : ∀ k, ∀ j ≠ 0, coords z k j < 1) : z.Admissible 1 := fun A => by
  obtain ⟨u, b, c, m⟩ := exists_unit_entry A 0
  have e (j) : ‖u j‖₊ ≤ 1 := (norm_le_pi_norm u j).trans b
  have k (k) (t : ℝ) (p : 0 < t) (N) (d : N = ![z.first, z.second] k) (a : ∀ u v, N (u + v) ≤ max (N u) (N v))
      (s : ∀ (c : ℚ_[ℓ]) u, N (c • u) = ‖c‖₊ ^ t * N u) : 1 ≤ N u := by
    have : N (∑ j ∈ {0}ᶜ, -u j • Pi.single j 1) < 1 := Finset.sum_induction _ (N · < 1) (fun _ _ u v => (a ..).trans_lt (max_lt u v))
      (by simpa using (s 0 0).trans_lt (c := 1) (by simp [p.ne'])) fun j m => by
        grw [s, nnnorm_neg, e, NNReal.one_rpow, one_mul, d]; exact h k j (by simpa using m)
    refine not_lt.1 fun l => ((a ..).trans_lt (max_lt l this)).ne ?_
    rw [show u + _ = u 0 • Pi.single 0 1 by ext j; by_cases h : j = 0 <;> simp [Pi.single_apply, h], s, (e 0).antisymm c, NNReal.one_rpow, one_mul, d]
    exact coords_zero o (h k)
  refine m.symm.imp (fun m => ⟨u, b, m, k 0 1 one_pos z.first rfl ?_ ?_⟩) fun m =>
    ⟨u, m, b, k 1 _ (size_pos fun e => o (by simp [e])) z.second rfl Shtuka.second_add_le (Shtuka.second_const_smul o)⟩
  · simp only [Shtuka.first, Pi.add_apply, add_smul, Finset.sum_add_distrib]; exact fun _ _ => IsUltrametricDist.nnnorm_add_le_max ..
  simp [Shtuka.first, mul_smul, ← Finset.smul_sum, nnnorm_smul]

theorem exists_position (p : 0 < t) {z : I → Shtuka K n} (o : ∀ i, log (z i).base ≠ 0) (m : ∀ i, (z i).base.size ∈ Icc t T)
    (h : ∀ k, ∀ j ≠ 0, Tendsto (fun i => coords (z i) k j) l (𝓝 0)) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in l, ∃ s : SL(n, ℚ_[ℓ]), ‖(s • z i).up.entry - (Shtuka.diag 0 (z i).base).entry‖ < ε := by
  refine mem_iff_ultrafilter.2 fun u le => ?_
  replace h (k j o) := (h k j o).mono_left le
  have d : ∀ᶠ i in u, ∀ k, ∀ j ≠ 0, coords (z i) k j < 1 := by simpa only [eventually_all] using fun k j o => (h k j o).eventually_lt_const one_pos
  obtain ⟨c, c0, c', c1, a⟩ := exists_annulus p T
  obtain ⟨r, r1, b⟩ := Shtuka.exists_bounded K n (c := c) (d := c') c0 c1 one_pos
  obtain ⟨γ, b⟩ := (d.mono fun i d => b (z i) (o i) (a _ (m i)) (admissible (o i) d)).choice
  have b' : ∀ᶠ i in u, ∀ a j, ‖(γ i • z i).up.entry a j‖ ≤ r := b.mono fun i b a j => (norm_up _).le.trans ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ a).trans b))
  have k (a j) : ∃ c : ℚ_[ℓ], Tendsto (fun i => (γ i • z i).up.entry a j - c • if j = 0 then (z i).base else unity) u (𝓝 0) := by
    split_ifs with q
    · obtain ⟨_, C, w⟩ := exists_leg_le p T r1
      refine exists_multiple p m r1 (b'.mono fun _ h => h a j) (tendsto_nhds_bot_mono (f := fun i => C * ∑ j ∈ {0}ᶜ, coords (z i) 1 j)
        (by simpa using (tendsto_finsetSum {0}ᶜ fun j m => h 1 j (by simpa using m)).const_mul C) ?_)
      filter_upwards [b', d] with i b d
      refine le_trans (by simp [q, coords_smul (o i), coords_zero (o i) (d 1)]) (leg_mul_coords (z := γ i • z i) (by simp [o]) (i := a) (j := 0) fun k d => ?_)
      rw [coords_smul (o i)]
      exact mul_le_mul' (by simpa using (w _ _ (m i) (b a k)).2) (Finset.single_le_sum (fun _ _ => zero_le) (by simpa))
    obtain ⟨_, C, w⟩ := exists_leg_le one_pos 1 r1
    refine exists_multiple (T := 1) one_pos (by simp) r1 (b'.mono fun _ h => h a j) (tendsto_nhds_bot_mono (f := fun i => C * coords (z i) 0 j)
      (by simpa using (h 0 j q).const_mul C) ?_)
    filter_upwards [b', d] with i b d
    have := log_mul_coords (γ i • z i) a j 0
    rw [coords_smul (o i), coords_zero (o i) (d 0), mul_one] at this
    have e (x : Roots K) : leg unity (fn (up x)) = ‖log x‖₊ := by rw [fn_up, leg_unity]
    grw [← (w _ unity (by simp) (b a 0)).2]; simp only [Shtuka.entry_up, e, this, le_rfl]
  choose s k using k
  replace k : Tendsto (fun i => (γ i • z i).up.entry - (of s • Shtuka.diag 0 (z i).base).entry) u (𝓝 0) := by
    simp only [tendsto_pi_nhds]
    exact fun a j => (k a j).congr fun i => congrArg (_ - ·) (by simp [Shtuka.entry_smul, Shtuka.site_apply, Shtuka.diag])
  have q : (of s).det = 1 := by
    obtain ⟨c, c0, w⟩ := Shtuka.norm_base_sub_le ℂ_[ℓ] n (max_lt r1 one_half_lt_one)
    have : Tendsto (fun i => (1 - (of s).det) • (z i).base) u (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa only [norm_zero, Real.zero_rpow c0.ne'] using k.norm.rpow_const (.inr c0.le))
      filter_upwards [b', k.norm.eventually_le_const (u := 1 / 2) (by simp)] with i b h
      have v : ‖(γ i • z i).up.entry‖ ≤ max r (1 / 2) := by simp only [pi_norm_le_iff_of_nonempty]; exact fun _ _ => le_max_of_le_left (b ..)
      refine le_trans (by simp [Shtuka.base_smul, sub_smul]) (w _ _ v ?_)
      simpa only [sub_sub_cancel] using norm_sub_le' v (le_max_of_le_right h)
    by_contra d
    obtain ⟨i, h⟩ := ((tendsto_smul (1 - (of s).det)⁻¹ this).nnnorm.eventually_lt_const (by rwa [nnnorm_zero])).exists
    rw [inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm d))] at h
    exact h.not_ge (a _ (m i)).1
  let S : SL(n, ℚ_[ℓ]) := ⟨_, q⟩
  filter_upwards [NormedAddGroup.tendsto_nhds_zero.1 (tendsto_entry S⁻¹.1 k) ε e] with i h
  refine ⟨S⁻¹ * γ i, ?_⟩
  rwa [mul_smul, Shtuka.sl_smul, up_smul, ← inv_smul_smul S (Shtuka.diag ..)]

end SteinbergForms.Cover.Points
