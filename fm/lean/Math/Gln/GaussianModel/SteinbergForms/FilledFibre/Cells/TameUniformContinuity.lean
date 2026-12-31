import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.LegAbsoluteValue

noncomputable section
namespace SteinbergForms.Filling.Cells
open SteinbergRankThree SteinbergRankThree.Half Filter Set Topology Matrix SteinbergForms.Leaf SteinbergForms.Leaf.Roots SteinbergForms.Local
open SteinbergRankThree.Datum (ℓ)
variable [SteinbergRankThree.Datum] {n : ℕ} {R ε δ : ℝ} {z z' : Shtuka Cl n} {Y : Set (Shtuka Cl n)}

def apart (z z' : Shtuka Cl n) : ℝ := ‖z'.entry - z.entry‖

def col (z : Shtuka Cl n) (j : Fin n) : Pt (Fin n) := fun i => up (z.entry i j)

theorem apart_comm (z z' : Shtuka Cl n) : apart z z' = apart z' z := norm_sub_rev ..
@[simp] theorem apart_self (z : Shtuka Cl n) : apart z z = 0 := by simp [apart]
theorem apart_nonneg (z z' : Shtuka Cl n) : 0 ≤ apart z z' := norm_nonneg _
theorem apart_trans {w} (a : apart z w ≤ δ) (b : apart w z' ≤ δ) : apart z z' ≤ δ := by simpa [apart] using add_le b a
theorem mat_up (z : Shtuka Cl n) : LeafAmbientSpace.mat z.up.entry = z.mat := by ext; simp [LeafAmbientSpace.mat, Shtuka.mat]
theorem cloud_eq (z : Shtuka Cl n) (v) : columnSpanMap z v = ∑ j, v j • col z j := by funext i; simp [columnCombination_apply, col]
@[simp] theorem columnCombination_single (z : Shtuka Cl n) (j) : columnSpanMap z (Pi.single j 1) = col z j := by simp [cloud_eq, Pi.single_apply]

variable [NeZero n]

theorem apart_le_iff : apart z z' ≤ δ ↔ ∀ j, ‖col z' j - col z j‖ ≤ δ := by
  simp only [apart, pi_norm_le_iff_of_nonempty, Pi.sub_apply, col, ← map_sub, norm_up]; exact forall_comm

theorem up_sub_le (h : apart z z' ≤ δ) : ‖z'.up.entry - z.up.entry‖ ≤ δ := by
  simpa only [apart, pi_norm_le_iff_of_nonempty, Pi.sub_apply, Shtuka.entry_up, ← map_sub, norm_up] using h

theorem up_le_iff : ‖z.up.entry‖ ≤ R ↔ ‖z.entry‖ ≤ R := by simp [pi_norm_le_iff_of_nonempty]

theorem norm_columnCombination_sub_le (h : apart z z' ≤ δ) {v} (l : ‖v‖ ≤ 1) : ‖columnSpanMap z' v - columnSpanMap z v‖ ≤ δ := by
  simp only [cloud_eq, ← Finset.sum_sub_distrib, ← smul_sub]
  exact sum_le ((apart_nonneg ..).trans h) fun j _ => (pt_smul_le ((norm_le_pi_norm ..).trans l) _).trans (apart_le_iff.1 h j)

variable (h : Local.Tame Y)
include h

theorem eventually_bounds : ∃ c > 0, ∀ᶠ R in 𝓝[<] 1, R < 1 ∧ ∀ z ∈ Y, ‖z.up.entry‖ ≤ R ∧ ‖z.base‖ ∈ Icc c R := by
  obtain ⟨⟨c, p, l⟩, Q, q, b⟩ := And.intro h.le_base h.bdd
  obtain ⟨R, o, k⟩ := (Shtuka.family_base (A := ⊤) (Y := Y) (z := id) fun i j =>
    ⟨⟨Q, q, fun z m => by grw [norm_up, id, entry_le, b z m]⟩, fun a _ p => ⟨(·.entry i j a), trivial, by simp [p.le]⟩⟩).bdd
  refine ⟨c, p, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT q, Ioo_mem_nhdsLT o] with _ i j using ⟨i.2, fun z m => ⟨up_le_iff.2 ((b z m).trans i.1.le), l z m, (k z m).trans j.1.le⟩⟩

theorem base_near (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ z ∈ Y, ∀ z', apart z z' ≤ δ → ‖z'.base - z.base‖ ≤ ε := by
  obtain ⟨R, l, b⟩ := h.bdd
  obtain ⟨c, p, H⟩ := Shtuka.norm_base_sub_le Cl n (max_lt l one_half_lt_one)
  filter_upwards [Ioo_mem_nhdsGT one_half_pos, nhdsWithin_le_nhds ((tendsto_id.rpow_const_nhds_zero p).eventually_le_const e)] with δ o k z m z' d
  have i := le_max_of_le_left (c := 1 / 2) (b z m)
  refine (H z' z ?_ i).trans ((Real.rpow_le_rpow (norm_nonneg _) d p.le).trans k)
  simpa only [sub_add_cancel] using add_le (le_max_of_le_right (d.trans o.2.le)) i

theorem tame_thick : ∀ᶠ δ in 𝓝[>] 0, Local.Tame {z' | ∃ z ∈ Y, apart z z' ≤ δ} := by
  obtain ⟨⟨c, p, o⟩, R, l, b⟩ := And.intro h.off h.bdd
  obtain ⟨ε, e, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((tendsto_log_zero ℂ_[ℓ]).eventually_lt_const p)
  filter_upwards [base_near h e, Ioo_mem_nhdsGT one_pos] with δ k i
  refine ⟨⟨_, max_lt l i.2, fun z' ⟨z, m, d⟩ => ?_⟩, c, p, fun z' ⟨z, m, d⟩ => ?_⟩
  · simpa only [sub_add_cancel] using add_le (le_max_of_le_right d) (le_max_of_le_left (b z m))
  · have := H (mem_closedBall_zero_iff.2 (k z m z' d))
    rw [map_sub] at this; rw [norm_eq_of_near (this.trans_le (o z m))]; exact o z m

theorem log_bdd : ∃ B > 0, ∀ z ∈ Y, ∀ i j, ‖z.log i j‖ ≤ B :=
  let ⟨_, l, b⟩ := h.bdd; (exists_log_le Cl l).imp fun _ => .imp_right fun k z m _ _ => k _ ((entry_le ..).trans (b z m))

omit h [NeZero n] in
theorem log_near (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ z z' : Shtuka Cl n, apart z z' ≤ δ → ∀ i j, ‖z'.log i j - z.log i j‖ ≤ ε := by
  obtain ⟨η, p, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((tendsto_log_zero Cl).eventually_le_const e)
  filter_upwards [Ioo_mem_nhdsGT p] with δ o z z' d i j
  rw [Shtuka.log, Shtuka.log, ← map_sub]
  exact H (mem_closedBall_zero_iff.2 (((norm_le_pi_norm ((z'.entry - z.entry) i) j).trans (norm_le_pi_norm _ i)).trans (d.trans o.2.le)))

theorem entries_bdd {f} (m : f ∈ entries n) : ∀ᶠ B in atTop, ∀ z ∈ Y, ∀ z' ∈ Y, (z.base.leg (f z'.up.entry) : ℝ) ≤ B := by
  obtain ⟨c, p, k⟩ := eventually_bounds h
  obtain ⟨R, l, k⟩ := k.exists
  exact (leg_bdd m l p).mono fun _ H z a z' b => H _ _ (k z' b).1 (k z a).2

theorem near_bdd : ∃ R < 1, ∀ z ∈ Y, ∀ x, Near z x → ‖x‖ ≤ R := by
  obtain ⟨R, l, b⟩ := h.bdd
  obtain ⟨Q, H, lq, q⟩ := ((eventually_smul_bdd ℂ_[ℓ] l (ℓ : ℚ_[ℓ])⁻¹).and (Ioo_mem_nhdsLT l)).exists
  refine ⟨Q, q, fun z m x ⟨v, a, N⟩ => ?_⟩
  rw [← sub_add_cancel x (columnSpanMap z v)]
  refine add_le ((N ((ℓ : ℚ_[ℓ])⁻¹ • 1) (by simpa [_root_.norm_smul] using one_lt_p)).le.trans ?_) (by grw [norm_columnCombination_le z a, b z m, lq])
  rw [map_smul, pi_norm_le_iff_of_nonempty]
  exact fun i => H _ (by grw [norm_le_pi_norm, norm_columnCombination_le z (by simp), b z m])

theorem touch_smul (c : ℚ_[ℓ]) : ∃ B > 0, ∀ z ∈ Y, ∀ x ε, Touch z x ε ε → Touch z (c • x) (B * ε) (B * ε) := by
  obtain ⟨B, p, b⟩ := h.scalar_le c
  refine ⟨max B ‖c‖, by positivity, fun z m x ε t => ⟨fun i i' j => ?_, fun j => ?_⟩⟩
  · rw [show wedge z (c • x) i i' j = c • wedge z x i i' j by simp [wedge, smul_sub], _root_.norm_smul]
    grw [← t.1 i i' j, ← le_max_right]
  · rw [show cofactorNumerator z (c • x) j = c • cofactorNumerator z x j by simp [cofactorNumerator, mulVec, dotProduct, Finset.smul_sum], leg_smul (h.base_ne m)]
    grw [← t.2 j, ← le_max_left, b z m]

theorem touch_near (l : R < 1) (e : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ z ∈ Y, ∀ z', apart z z' ≤ δ → ∀ x, ‖x‖ ≤ R → ∀ η ≥ ε, Touch z x η η → Touch z' x η η := by
  obtain ⟨⟨B, o, L⟩, c, p, k⟩ := And.intro (exists_log_le ℂ_[ℓ] l) (eventually_bounds h)
  obtain ⟨Q, ⟨q, k⟩, r, -⟩ := (k.and (Ioo_mem_nhdsLT l)).exists
  obtain ⟨κ, b, κ₀⟩ := ((leg_near (det_mem_entries (n := n)) q p e).and self_mem_nhdsWithin).exists
  filter_upwards [log_near (n := n) (div_pos e o), base_near h κ₀, Ioo_mem_nhdsGT κ₀] with δ a N s z m z' d x i η j t
  refine ⟨fun u v w => ?_, fun w => ?_⟩
  · have this (u v) : ‖toC (z'.log u w - z.log u w) * log (x v)‖ ≤ η := by
      grw [norm_mul, norm_toC, a z z' d, L _ ((norm_le_pi_norm ..).trans i), div_mul_cancel₀ _ o.ne', j.le]
    convert add_le (t.1 u v w) (sub_le (this u v) (this v u)) using 2; simp only [wedge, map_sub]; ring
  let X (z : Shtuka Cl n) : LeafAmbientSpace n := fun u v => if v = w then x u else z.up.entry u v
  have E (z) : cofactorNumerator z x w = (X z).mat.det := by
    rw [cofactorNumerator, ← cramer_eq_adjugate_mulVec, cramer_apply]; congr 1; ext; simp [X, LeafAmbientSpace.mat, Shtuka.mat, updateCol_apply, apply_ite fn]
  have A := (k z m).1
  have D := up_sub_le (d.trans s.2.le)
  simp only [pi_norm_le_iff_of_nonempty, Pi.sub_apply] at A D b i
  refine (le_max_left _ ε).trans ?_
  rw [E, b (X z) z.base (X z') z'.base (fun u v => ?_) (k z m).2 (fun u v => ?_) (N z m z' d), ← E]
  · exact max_le (t.2 w) j
  all_goals simp only [X]; split
  exacts [(i u).trans r.le, A u v, by simpa using κ₀.le, D u v]

theorem tube_near : ∀ᶠ C in atTop, ∀ K, ∀ᶠ δ in 𝓝[>] 0, ∀ z ∈ Y, ∀ z', apart z z' ≤ δ → ∀ s ∈ Icc C K, tube z 1 s ⊆ tube z' 1 s := by
  obtain ⟨⟨R, l, b⟩, η, T, p⟩ := And.intro (near_bdd h) ((tame_thick h).and self_mem_nhdsWithin).exists
  obtain ⟨ε, N, e⟩ := (T.near.and self_mem_nhdsWithin).exists
  filter_upwards [h.close one_pos e] with C c K
  filter_upwards [touch_near h l (p_rpow_pos (-K)), Ioo_mem_nhdsGT p, Ioo_mem_nhdsGT e] with δ t i j z m z' d s o x k
  obtain ⟨v, a, c⟩ := c z m x (antitone_tube _ one_pos o.1 k)
  refine ⟨N z' ⟨z, m, d.trans i.2.le⟩ x ⟨v, a, by simpa using sub_le c (norm_columnCombination_sub_le (d.trans j.2.le) a)⟩, ?_⟩
  rw [div_one]; exact t z m z' d x (b z m x k.1) _ (by simpa using o.2) (by simpa using k.2)

end SteinbergForms.Filling.Cells
