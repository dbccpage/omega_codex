import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.TameUniformContinuity

noncomputable section
namespace SteinbergForms.Filling.Cells
open SteinbergRankThree SteinbergRankThree.Half Filter Set Topology Matrix SteinbergForms.Leaf SteinbergForms.Leaf.Roots SteinbergForms.Local
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {n a : ℕ} [NeZero n] {ε δ s : ℝ} {z z' : Shtuka Cl n} {Y : Set (Shtuka Cl n)}

def gap (a : ℕ) (z z' : Shtuka Cl n) (j : Fin n) : Pt (Fin n) := ((ℓ : ℚ_[ℓ]) ^ a)⁻¹ • (col z' j - col z j)

def shell (a : ℕ) (z : Shtuka Cl n) (s : ℝ) : Set (Shtuka Cl n) := {z' | ∀ j, gap a z z' j ∈ tube z 1 s}

def Touches (z z' : Shtuka Cl n) (ε : ℝ) : Prop := ∀ j, Touch z (col z' j) ε ε

theorem antitone_shell (a) (z : Shtuka Cl n) : Antitone (shell a z) := fun _ _ l _ m j => antitone_tube _ one_pos l (m j)
theorem Touches.mono (h : Touches z z' ε) (l : ε ≤ δ) : Touches z z' δ := fun j => (h j).mono l l

omit [NeZero n] in
theorem smul_gap (a) (z z' : Shtuka Cl n) (j) : (ℓ : ℚ_[ℓ]) ^ a • gap a z z' j = col z' j - col z j := smul_inv_smul₀ (pow_ne_zero _ p_ne) _

omit [NeZero n] in
theorem cofactorNumerator_col (z z' : Shtuka Cl n) (j k) : cofactorNumerator z (col z' j) k = (z.mat.adjugate * z'.mat) k j := by
  simp [cofactorNumerator, col, mulVec, dotProduct, Matrix.mul_apply, z'.mat_apply]

variable (h : Local.Tame Y)
include h

theorem self_mem_shell (m : z ∈ Y) (a s) : z ∈ shell a z s := fun j => by
  obtain ⟨c, p, d⟩ := h.discrete
  rw [show gap a z z j = 0 by simp [gap]]
  exact ⟨⟨0, by simp, fun w l => by simpa using p.trans_le (d z m w l.le)⟩, by simp [wedge, (p_rpow_pos _).le],
    by simp [cofactorNumerator, mulVec, (p_rpow_pos _).le]⟩

theorem shell_small (p : 0 < δ) : ∀ᶠ a in atTop, ∀ z ∈ Y, ∀ s, ∀ z' ∈ shell a z s, apart z z' ≤ δ := by
  obtain ⟨R, l, b⟩ := near_bdd h
  filter_upwards [eventually_smul_le ℂ_[ℓ] l p] with a H z m s z' t
  refine apart_le_iff.2 fun j => ?_
  rw [← smul_gap a, pi_norm_le_iff_of_nonempty]; exact fun i => H _ ((norm_le_pi_norm ..).trans (b z m _ (t j).1))

theorem shell_smul (γ : SL(n, ℚ_[ℓ])) : ∀ᶠ C in atTop, ∀ a, ∀ z ∈ Y, ∀ s ≥ 0, ∀ z' ∈ shell a z (s + C), γ • z' ∈ shell a (γ • z) s := by
  filter_upwards [h.tube_smul (b := γ.1) (by simp) one_pos] with C H a z m s p z' t j
  have e (z : Shtuka Cl n) : col (γ • z) j = act γ.1 (col z j) := by rw [← columnCombination_single, ← columnCombination_single, ← columnCombination_smul]; rfl
  simpa [gap, e, ← Shtuka.sl_smul] using H z m s p _ (t j)

theorem shell_near : ∀ᶠ C in atTop, ∀ a K, ∀ᶠ δ in 𝓝[>] 0, ∀ z ∈ Y, ∀ s ∈ Icc C K, ∀ z' ∈ shell a z s, ∀ w w',
    apart z w ≤ δ → apart z' w' ≤ δ → w' ∈ shell a w s := by
  filter_upwards [tube_near h] with C N a K
  obtain ⟨ε, e, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (((continuous_const_smul ((ℓ : ℚ_[ℓ]) ^ a)⁻¹).tendsto' (0 : Pt (Fin n)) 0 (by simp)).eventually (h.add_mem one_pos K))
  filter_upwards [N K, Ioo_mem_nhdsGT e] with δ N o z m s l z' t w w' d d' j
  refine N z m w d s l ?_
  convert H (mem_closedBall_zero_iff.2 ((sub_le (apart_le_iff.1 d j) (apart_le_iff.1 d' j)).trans o.2.le)) z m s l.2 _ (t j) using 1
  simp only [gap]; module

theorem shell_touches (a) : ∀ᶠ C in atTop, ∀ z ∈ Y, ∀ z' s, (z' ∈ shell a z (s + C) → Touches z z' ((ℓ : ℝ) ^ (-s))) ∧
    ((∀ j, Near z (gap a z z' j)) → Touches z z' ((ℓ : ℝ) ^ (-(s + C))) → z' ∈ shell a z s) := by
  obtain ⟨⟨A, -, u⟩, B, -, v⟩ := And.intro (touch_smul h ((ℓ : ℚ_[ℓ]) ^ a)) (touch_smul h ((ℓ : ℚ_[ℓ]) ^ a)⁻¹)
  filter_upwards [exists_le_rpow A, exists_le_rpow B] with C i k z m z' s
  have e (j ε) : Touch z (col z' j - col z j) ε ε ↔ Touch z (col z' j) ε ε := by rw [← columnCombination_single z, touch_sub _ (h.base_ne m)]
  refine ⟨fun t j => ?_, fun N t j => ⟨N j, ?_⟩⟩
  · rw [← e, ← smul_gap a]; exact (u z m _ _ (by simpa only [div_one] using (t j).2)).mono (i s) (i s)
  · rw [div_one]; exact (v z m _ _ ((e ..).2 (t j))).mono (k s) (k s)

theorem leg_base {f} (m : f ∈ entries n) (e : 0 < ε) : ∀ᶠ r in 𝓝[>] 0, ∀ z ∈ Y, ∀ z' ∈ Y, ‖z'.base - z.base‖ ≤ r → ∀ x : LeafAmbientSpace n,
    (∀ i j, ∃ w ∈ Y, ∃ u v, x i j = w.up.entry u v) → max (z'.base.leg (f x) : ℝ) ε = max (z.base.leg (f x) : ℝ) ε := by
  obtain ⟨c, p, k⟩ := eventually_bounds h
  obtain ⟨R, l, k⟩ := k.exists
  filter_upwards [leg_near m l p e] with r H z a z' _ d x b
  refine H _ _ _ _ ?_ (k z a).2 (by simpa using (norm_nonneg _).trans d) d
  simp only [pi_norm_le_iff_of_nonempty] at k ⊢
  exact fun i j => let ⟨w, m, u, v, e⟩ := b i j; e ▸ (k w m).1 u v

theorem le_adjugate : ∃ c > 0, ∀ z ∈ Y, ∃ i j, c ≤ (z.base.leg (z.mat.adjugate i j) : ℝ) := by
  obtain ⟨⟨c, c₀, o⟩, d, d₀, b⟩ := And.intro h.off (eventually_bounds h)
  obtain ⟨R, l, b⟩ := b.exists
  have u := norm_pos_iff.2 (unity_ne_zero (K := ℂ_[ℓ]))
  obtain ⟨k, K⟩ := (eventually_smul_le ℂ_[ℓ] l (half_pos u)).exists
  have P := norm_pos_iff.2 (pow_ne_zero k p_ne)
  obtain ⟨η, η₀, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (((tendsto_log_zero ℂ_[ℓ]).eventually_lt_const (mul_pos P c₀)).and (Metric.closedBall_mem_nhds _ (half_pos u)))
  obtain ⟨e, e₀, N⟩ := Shtuka.norm_base_sub_le Cl n (unity (K := ℂ_[ℓ])).norm_lt_one
  obtain ⟨δ, δ₁, δ₀, δ₂⟩ := ((((tendsto_id.rpow_const_nhds_zero e₀).eventually_le_const η₀).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT u)).exists
  obtain ⟨ε, ε₀, I⟩ := h.isolated (unity (K := ℂ_[ℓ])).norm_lt_one δ₀
  obtain ⟨B, T, B₀⟩ := ((entries_bdd h ((entries n).algebraMap_mem elementT)).and (eventually_gt_atTop 0)).exists
  refine ⟨_, div_pos ε₀ B₀, fun z m => ?_⟩
  by_contra! a
  let t : Shtuka Cl n := .torsion Cl 1
  have C (j i) : col t j i = if i = j then unity else 0 := by simp [col, t, Shtuka.torsion, Matrix.one_apply, apply_ite up]
  have U (j i) : ‖col t j i‖ ≤ ‖unity (K := ℂ_[ℓ])‖ := by rw [C]; split <;> simp
  choose v V using fun j => I z m (col t j) ((pi_norm_le_iff_of_nonempty _).2 (U j)) ⟨by simp [wedge, C, apply_ite log, ε₀.le], fun i => by
    rw [show cofactorNumerator z (col t j) i = z.mat.adjugate i j * elementT by simp [cofactorNumerator, C, mulVec, dotProduct, apply_ite fn, elementT]]
    grw [map_mul, NNReal.coe_mul, (a i j).le, show (z.base.leg elementT : ℝ) ≤ B from T z m z m, div_mul_cancel₀ _ B₀.ne']⟩
  have A : apart (z.translate (.of fun i j => v j i)) t ≤ δ := apart_le_iff.2 fun j => by
    convert V j using 3; rw [← columnCombination_single, columnCombination_translate, mulVec_single_one]; rfl
  replace U : ‖t.entry‖ ≤ ‖unity (K := ℂ_[ℓ])‖ := by simpa [pi_norm_le_iff_of_nonempty, col] using fun i j => U j i
  obtain ⟨i, j⟩ := H (mem_closedBall_zero_iff.2 ((N t _ U (by simpa using sub_le U (A.trans δ₂.le))).trans
    ((Real.rpow_le_rpow (norm_nonneg _) A e₀.le).trans δ₁)))
  simp only [t, Shtuka.base_torsion, Shtuka.base_translate, det_one, one_smul, dist_zero_right] at i j
  generalize (of fun i j => v j i).det = x at i j
  rw [map_sub, log_unity, zero_sub, norm_neg, map_smul, _root_.norm_smul] at i
  have := (smul_le (c := x / ℓ ^ k) (by rw [norm_div, div_le_one P]; nlinarith [o z m]) _).trans (K _ (b z m).2.2)
  rw [smul_smul, div_mul_cancel₀ _ (pow_ne_zero k p_ne)] at this
  exact (half_lt_self u).not_ge (by simpa only [sub_add_cancel] using add_le j this)

theorem touches_symm : ∃ B > 0, ∀ ε > 0, ∀ᶠ r in 𝓝[>] 0, ∀ z ∈ Y, ∀ z' ∈ Y, ‖z'.base - z.base‖ ≤ r → ∀ η ≥ ε, Touches z z' η → Touches z' z (B * η) := by
  obtain ⟨⟨d, d₀, D⟩, c, p, k⟩ := And.intro (le_adjugate h) (eventually_bounds h)
  obtain ⟨R, l, k⟩ := k.exists
  obtain ⟨B, b, o⟩ := ((eventually_all.2 fun i : Fin n => eventually_all.2 fun j => leg_bdd (adjugate_mem_entries i j) l p).and (eventually_ge_atTop d)).exists
  have o₁ := (one_le_div d₀).2 o
  refine ⟨B / d, by positivity, fun ε e => (leg_base h det_mem_entries e).mono fun r N z m z' m' s η i t j => ?_⟩
  have η₀ := e.le.trans i
  have L := le_mul_of_one_le_left η₀ o₁
  refine ⟨fun u v w => le_trans ?_ (((t w).1 v u j).trans L), fun w => ?_⟩
  · simp [wedge, col, Shtuka.log, mul_comm]
  let X : LeafAmbientSpace n := fun u v => if v = w then z.up.entry u j else z'.up.entry u v
  have x (u v) : ∃ y ∈ Y, ∃ a b, X u v = y.up.entry a b := by simp only [X]; split; exacts [⟨z, m, _, _, rfl⟩, ⟨z', m', _, _, rfl⟩]
  have E : cofactorNumerator z' (col z j) w = X.mat.det := by
    rw [cofactorNumerator, ← cramer_eq_adjugate_mulVec, cramer_apply]; congr 1; ext; simp [X, col, LeafAmbientSpace.mat, Shtuka.mat, updateCol_apply, apply_ite fn]
  refine (le_max_left _ ε).trans ?_
  rw [E, N z m z' m' s X x]
  obtain ⟨u, v, D⟩ := D z m
  refine max_le ?_ (i.trans L)
  have : X.mat.det * z.mat.adjugate u v = (z.mat.adjugate * X.mat * X.mat.adjugate) u v := by simp [Matrix.mul_assoc, mul_adjugate]
  rw [div_mul_eq_mul_div, le_div_iff₀ d₀, mul_comm B]
  grw [D, ← NNReal.coe_mul, ← map_mul, this, Matrix.mul_apply]
  refine leg_sum_le (mul_nonneg η₀ (d₀.le.trans o)) fun y _ => ?_
  rw [map_mul, NNReal.coe_mul]
  refine mul_le_mul ?_ (b _ _ X _ ?_ (k z m).2) NNReal.zero_le_coe η₀
  · by_cases e : y = w
    · rw [show (z.mat.adjugate * X.mat) u y = (z.mat.adjugate * z.mat) u j by simp [Matrix.mul_apply, X, LeafAmbientSpace.mat, e, z.mat_apply], adjugate_mul]
      simpa [leg_det (h.base_ne m)]
    · convert (t y).2 u using 3; simp [cofactorNumerator_col, Matrix.mul_apply, X, LeafAmbientSpace.mat, e, z'.mat_apply]
  · simp only [pi_norm_le_iff_of_nonempty] at k ⊢
    exact fun i j => let ⟨w, m, u, v, e⟩ := x i j; e ▸ (k w m).1 u v

theorem shell_symm (p : a ≠ 0) : ∀ᶠ C in atTop, ∀ K, ∀ᶠ r in 𝓝[>] 0, ∀ z ∈ Y, ∀ z' ∈ Y, ‖z'.base - z.base‖ ≤ r → ∀ s ∈ Icc 0 K,
    z' ∈ shell a z (s + C) → z ∈ shell a z' s := by
  obtain ⟨⟨B, -, S⟩, ⟨D, T⟩, δ, N, o⟩ := And.intro (touches_symm h) (And.intro (shell_touches h a).exists (h.near.and self_mem_nhdsWithin).exists)
  obtain ⟨E, b⟩ := (exists_le_rpow B).exists
  filter_upwards [h.close one_pos o, eventually_ge_atTop (D + E + D)] with C c l K
  filter_upwards [S _ (p_rpow_pos (-(K + D + E)))] with r S z m z' m' d s k t
  refine (T z' m' z s).2 (fun j => N z' m' _ ?_) ((S z m z' m' d _ (p_rpow_le.2 (by linarith [k.2])) ((T z m z' _).1 (antitone_shell _ _ (by linarith) t))).mono (b _))
  choose v i c using fun j => c z m _ (antitone_shell _ _ (show C ≤ s + C by linarith [k.1]) t j)
  let f : Module.End ℚ_[ℓ] (Fin n → ℚ_[ℓ]) := 1 + (ℓ : ℚ_[ℓ]) ^ a • Fintype.linearCombination ℚ_[ℓ] v
  have F (w) : ‖f w‖ = ‖w‖ := by
    obtain rfl | e := eq_or_ne w 0; · simp
    have : ‖∑ j, w j • v j‖ ≤ ‖w‖ := sum_le (norm_nonneg _) fun j _ => by grw [_root_.norm_smul, i, mul_one, norm_le_pi_norm]
    refine norm_eq_of_near (lt_of_le_of_lt ?_ (mul_lt_of_lt_one_left (norm_pos_iff.2 e) (pow_lt_one₀ inv_p_pos.le inv_p_lt p)))
    grw [← this]; simp [f, Fintype.linearCombination_apply, _root_.norm_smul]
  obtain ⟨w, e⟩ := LinearMap.injective_iff_surjective.1 (AddMonoidHomClass.isometry_of_norm f F).injective (-v j)
  have W : ‖w‖ ≤ 1 := by simpa [← F w, e] using i j
  refine ⟨w, W, ?_⟩
  have := add_le (c j) (sum_le (s := .univ) (le_of_lt o) fun k _ => (pt_smul_le ((norm_le_pi_norm w k).trans W) _).trans
    ((pt_smul_le (c := (ℓ : ℚ_[ℓ]) ^ a) (mod_cast IsUltrametricDist.norm_natCast_le_one ℚ_[ℓ] (ℓ ^ a)) _).trans (c k)))
  rw [← norm_neg]; convert this using 2
  replace e := congr(columnSpanMap z $e)
  simp only [f, LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply, Fintype.linearCombination_apply, map_add, map_smul, map_sum, map_neg] at e
  simp only [smul_sub, smul_gap, Finset.sum_sub_distrib, ← cloud_eq, smul_comm (w _), ← Finset.smul_sum]
  simp only [gap]; linear_combination (norm := module) e

end SteinbergForms.Filling.Cells
