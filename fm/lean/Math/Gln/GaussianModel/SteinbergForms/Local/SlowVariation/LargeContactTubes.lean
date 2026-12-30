import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Tube
import Gln.GaussianModel.SteinbergForms.Local.FiniteAtlas
import Gln.GaussianModel.SteinbergForms.Local.TubeComparison

noncomputable section
namespace SteinbergForms.Local.Slow
open SteinbergRankThree SteinbergRankThree.Half Filter Set Topology Matrix SteinbergForms.Leaf.Roots Filling.Cells
open SteinbergForms.Leaf hiding Tame
open SteinbergRankThree.Datum (ℓ)
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {Y : Set (Shtuka Cl n)} {R r : ℝ} (h : Tame Y) (b : GL (Fin n) ℚ_[ℓ])
include h

theorem touches_translate : ∀ᶠ C in atTop, ∀ z ∈ Y, ∀ z', ∀ s ≥ 0, Touches z z' ((ℓ : ℝ) ^ (-(max 1 ‖b.1.det‖ * s + C))) →
    Touches (z.translate b) (z'.translate b) ((ℓ : ℝ) ^ (-s)) := by
  choose B B0 l using h.scalar_le
  filter_upwards [eventually_all.2 fun i : Fin n × Fin n × Fin n × Fin n => (exists_le_rpow ‖b.1 i.1 i.2.1 * b.1 i.2.2.1 i.2.2.2‖).and
    (exists_le_rpow (B (b.1.det⁻¹ ^ n * b.1.adjugate i.1 i.2.1 * b.1 i.2.2.1 i.2.2.2)))] with C L z m z' s s0 t j
  refine ⟨fun i i' k => ?_, fun k => ?_⟩
  · have : wedge (z.translate b) (Filling.Cells.col (z'.translate b) j) i i' k = ∑ u, ∑ v, (b.1 u k * b.1 v j) • wedge z (Filling.Cells.col z' v) i i' u := by
      simp only [wedge, Filling.Cells.col, Shtuka.log, Shtuka.entry_translate, map_sum, map_smul, toC_smul, Finset.sum_mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    rw [this]; refine sum_le (p_rpow_pos _).le fun u _ => sum_le (p_rpow_pos _).le fun v _ => ?_
    grw [_root_.norm_smul, (t v).1, (L (u, k, v, j)).1, p_rpow_le, ← le_max_left, one_mul]
  have d := b.det_ne_zero
  have p := norm_pos_iff.2 d
  have M (z : Shtuka Cl n) : (z.translate b).mat = z.mat * (algebraMap ℚ_[ℓ] Curve).mapMatrix b.1 := by
    ext; simp [Shtuka.mat, Shtuka.entry_translate, Matrix.mul_apply, Algebra.smul_def (R := ℚ_[ℓ]) (A := Curve), mul_comm]
  have e := smul_leg (n := n) (f := b.1.det⁻¹ ^ n • cofactorNumerator (z.translate b) (Filling.Cells.col (z'.translate b) j) k) (h.base_ne m) d (by
    rw [map_smul, frob_cofactorNumerator, smul_comm])
  rw [smul_smul, ← mul_pow, mul_inv_cancel₀ d, one_pow, one_smul] at e
  rw [Shtuka.base_translate, ← Real.rpow_le_rpow_iff (by simp) (p_rpow_pos _).le p, e, ← Real.rpow_mul p_pos.le,
    show _ • cofactorNumerator _ _ k = ∑ u, ∑ v, (b.1.det⁻¹ ^ n * b.1.adjugate k u * b.1 v j) • cofactorNumerator z (Filling.Cells.col z' v) u by
      simp only [cofactorNumerator_col]; rw [M, M, adjugate_mul_distrib, ← RingHom.map_adjugate, Matrix.mul_assoc, ← Matrix.mul_assoc _ z'.mat]
      generalize z.mat.adjugate * z'.mat = X
      simp only [Matrix.mul_apply, Finset.mul_sum, Algebra.smul_def, map_mul, RingHom.mapMatrix_apply, map_apply]
      exact Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => by ring]
  refine leg_sum_le (p_rpow_pos _).le fun u _ => leg_sum_le (p_rpow_pos _).le fun v _ => ?_
  rw [leg_smul (h.base_ne m)]
  grw [mul_le_mul (l _ z m) ((t v).2 u) NNReal.zero_le_coe (B0 _).le, (L (k, u, v, j)).2, p_rpow_le, ← le_max_right]; linarith

theorem touch_trans (R1 : R < 1) : ∃ B, ∀ ε > 0, ∀ᶠ ρ in 𝓝[>] 0, ∀ z ∈ Y, ∀ z' ∈ Y, ‖z'.base - z.base‖ ≤ ρ → ∀ x, ‖x‖ ≤ R → ∀ η ≥ ε, ∀ η' ≥ ε,
    Touches z z' ε → Touch z x η η' → Touch z' x (B * η) (B * η') := by
  obtain ⟨⟨d, d0, D⟩, ⟨c, p, k⟩, o, o0, off⟩ := And.intro h.exists_adjugate (And.intro (eventually_bounds h) h.off)
  obtain ⟨Q, ⟨l, k⟩, RQ, -⟩ := (k.and (Ioo_mem_nhdsLT R1)).exists
  obtain ⟨⟨E, low⟩, F, F0, lg⟩ := And.intro (Shtuka.norm_log_base_le Cl n l) (exists_log_le ℂ_[ℓ] l)
  have o1 : 0 < o / max E 1 := by positivity
  obtain ⟨B, A, B1, B2⟩ := (((tendsto_id.const_mul_atTop d0).eventually (eventually_all.2 fun i : Fin n => eventually_all.2 fun j =>
    Filling.Cells.leg_bdd (adjugate_mem_entries i j) l p)).and ((eventually_ge_atTop 1).and ((tendsto_id.const_mul_atTop o1).eventually_ge_atTop F))).exists
  refine ⟨B, fun ε e => (leg_near det_mem_entries l p e (n := n)).mono fun ρ N z m z' m' s x xR η i η' i' t T => ?_⟩
  have ent {z} (m : z ∈ Y) (u v) : ‖up (z.entry u v)‖ ≤ Q := (norm_le_pi_norm _ v).trans ((norm_le_pi_norm _ u).trans (k z m).1)
  have xQ (u) := (norm_le_pi_norm x u).trans (xR.trans RQ.le)
  refine ⟨fun a a' j => ?_, fun w => ?_⟩
  · obtain ⟨u, v, L⟩ : ∃ u v, o / max E 1 ≤ ‖z.log u v‖ := by
      have : o / max E 1 ≤ ‖z.log‖ := by grw [div_le_iff₀' (by positivity), off z m, low z (by simpa [pi_norm_le_iff_of_nonempty] using ent m), ← le_max_left]
      contrapose! this; simpa only [pi_norm_lt_iff o1] using this
    refine le_of_mul_le_mul_left ?_ o1
    nth_grw 1 [L]; rw [← mul_assoc, ← norm_toC (z.log u v), ← norm_mul]
    refine le_trans (le_of_eq_of_le (congrArg _ ?_) (add_le (sub_le (norm_mul_le_of_le (lg _ (ent m' a j)) (T.1 u a' v)) (norm_mul_le_of_le (lg _ (ent m' a' j)) (T.1 u a v)))
      (norm_mul_le_of_le (lg _ (xQ u)) (((t j).1 a' a v).trans i)))) (mul_le_mul_of_nonneg_right B2 (e.le.trans i))
    simp only [wedge, Filling.Cells.col, log_up, Shtuka.log]; ring
  have η0 := e.le.trans i'
  let X : LeafAmbientSpace n := fun u v => if v = w then x u else z'.up.entry u v
  have XQ : ‖X‖ ≤ Q := by simp only [pi_norm_le_iff_of_nonempty, X]; intro u v; split; exacts [xQ u, ent m' u v]
  have E : cofactorNumerator z' x w = X.mat.det := by
    rw [cofactorNumerator, ← cramer_eq_adjugate_mulVec, cramer_apply]; congr 1; ext; simp [X, LeafAmbientSpace.mat, Shtuka.mat, updateCol_apply, apply_ite fn]
  refine (le_max_left _ ε).trans ?_
  rw [E, N X _ X _ XQ (k z m).2 (by simpa using (norm_nonneg _).trans s) s]
  obtain ⟨u, v, D⟩ := D z m
  refine max_le (le_of_mul_le_mul_right ?_ d0) (i'.trans (le_mul_of_one_le_left η0 B1))
  have : X.mat.det * z.mat.adjugate u v = (z.mat.adjugate * X.mat * X.mat.adjugate) u v := by simp [Matrix.mul_assoc, mul_adjugate]
  nth_grw 1 [D]; rw [← NNReal.coe_mul, ← map_mul, this, Matrix.mul_apply, show B * η' * d = η' * (d * B) by ring]
  refine leg_sum_le (by positivity) fun y _ => ?_
  rw [map_mul, NNReal.coe_mul]
  refine mul_le_mul ?_ (A _ _ X _ XQ (k z m).2) NNReal.zero_le_coe η0
  by_cases e : y = w
  · convert T.2 u using 3; simp [cofactorNumerator, mulVec, dotProduct, Matrix.mul_apply, X, LeafAmbientSpace.mat, e]
  · convert ((t y).2 u).trans i' using 3; simp [cofactorNumerator_col, Matrix.mul_apply, X, LeafAmbientSpace.mat, e, z'.mat_apply]

variable (r) in
def price : ℝ := max 1 ‖b.1.det‖ * max 1 r⁻¹

omit h in
def Fine (a : ℕ) : Prop := a ≠ 0 ∧ ∀ i j u v, ‖(ℓ : ℚ_[ℓ]) ^ a * (b⁻¹.1 i j * b.1 u v)‖ ≤ 1

omit h [NeZero n] in
theorem eventually_fine : ∀ᶠ a in atTop, Fine b a := by
  simp only [Fine, eventually_and, eventually_all]
  exact ⟨eventually_ne_atTop 0, fun _ _ _ _ => ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).mul_const _).norm.eventually_le_const (by simp)⟩

variable {b} {a : ℕ} (f : Fine b a) (p : 0 < r)
include f

theorem close_of_shell {δ} (p : 0 < δ) : ∀ᶠ C in atTop, ∀ z ∈ Y, ∀ z' ∈ shell a z C, ∀ x, Close (z'.translate b) x δ → Close (z.translate b) x δ := by
  obtain ⟨ε, e, S⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (eventually_all.2 fun u => eventually_all.2 fun v =>
    ((by fun_prop : Continuous fun x : Pt (Fin n) => ‖(b.1 u v * ℓ ^ a) • x‖).tendsto' 0 0 (by simp)).eventually_le_const p)
  filter_upwards [h.close one_pos e] with C c z m z' t x ⟨w, w1, o⟩
  choose v v1 c using fun j => c z m _ (t j)
  have cl (z : Shtuka Cl n) (w) : columnSpanMap (z.translate b) w = columnSpanMap z (b.1 *ᵥ w) := by
    ext1; simp only [columnCombination_apply, Shtuka.entry_translate, map_sum, map_smul, Finset.smul_sum, mulVec, dotProduct, Finset.sum_smul, smul_smul, mul_comm]; exact Finset.sum_comm
  refine ⟨w + ∑ u, ∑ j, w j • (b.1 u j * ℓ ^ a) • b⁻¹.1 *ᵥ v u, add_le w1 (sum_le zero_le_one fun u _ => sum_le zero_le_one fun j _ => ?_), le_of_eq_of_le (congrArg _ ?_)
    (add_le o (sum_le (s := .univ) p.le fun u _ => sum_le (s := .univ) p.le fun j _ => (pt_smul_le ((norm_le_pi_norm w j).trans w1) _).trans (S (mem_closedBall_zero_iff.2 (c u)) u j)))⟩
  · grw [_root_.norm_smul, norm_le_pi_norm w j, w1, one_mul, pi_norm_le_iff_of_nonempty]
    intro i; rw [Pi.smul_apply, mulVec, dotProduct, Finset.smul_sum]
    exact sum_le zero_le_one fun k _ => le_of_eq_of_le (congrArg _ (by rw [smul_eq_mul]; ring)) ((norm_mul_le_of_le (f.2 i k u j) ((norm_le_pi_norm _ k).trans (v1 u))).trans_eq (one_mul 1))
  simp only [map_add, map_sum, map_smul, cl _ (b⁻¹.1 *ᵥ _), mulVec_mulVec, b.mul_inv, one_mulVec, smul_sub, mul_smul, smul_gap, Finset.sum_sub_distrib]
  simp only [cl, cloud_eq _ (b.1 *ᵥ w)]; simp only [mulVec, dotProduct, Finset.sum_smul, mul_comm _ (w _), mul_smul]; abel

include p

theorem shift_of_shells : ∀ᶠ C in atTop, ∀ c ≥ 0, ∀ᶠ ρ in 𝓝[>] 0, ∀ z ∈ Y, ∀ z' ∈ Y, ‖z.base - z'.base‖ ≤ ρ → z' ∈ shell a z C → z ∈ shell a z' (price r b * c + C) →
    Shift C c (tube (z'.translate b) r) (tube (z.translate b) r) := by
  have t := h.translate b.det_ne_zero
  obtain ⟨⟨δ, N, δ0, δ1⟩, R, R1, bd⟩ := And.intro (t.near.and (Ioo_mem_nhdsGT one_pos)).exists t.bdd
  obtain ⟨⟨B, tr⟩, D, T, S⟩ := And.intro (touch_trans t (max_lt δ1 R1)) ((touches_translate h b).and (shell_touches h a)).exists
  obtain ⟨E, l, l', E0⟩ := ((exists_le_rpow B).and ((eventually_shift p B).and (eventually_ge_atTop 0))).exists
  filter_upwards [close_of_shell h f δ0, t.close p δ0, eventually_ge_atTop E, eventually_ge_atTop (price r b * E + D + D)] with C cs cl EC big c c0
  obtain ⟨ρ, tr, ρ0⟩ := ((tr _ (p_rpow_pos (-(max 1 r⁻¹ * (c + E))))).and self_mem_nhdsWithin).exists
  obtain ⟨τ, τ0, sm⟩ := Metric.eventually_nhds_iff.1 ((tendsto_norm_zero.comp (tendsto_smul (K := ℂ_[ℓ]) b.1.det)).eventually_le_const ρ0)
  filter_upwards [Ioo_mem_nhdsGT τ0] with u o z m z' m' d s₁ s₂ s ⟨s0, sc⟩ x I
  have K := cl _ ⟨z', m', rfl⟩ x (antitone_tube _ p (by linarith) I)
  refine ⟨N _ ⟨z, m, rfl⟩ x (cs z m z' s₁ x K), (tr _ ⟨z', m', rfl⟩ _ ⟨z, m, rfl⟩ ?_ x ?_ _ (p_rpow_le.2 ?_) _ (p_rpow_le.2 ?_)
    (T z' m' z _ (by positivity) ((S z' m' z _).1 (antitone_shell _ _ (by unfold price at *; linarith) s₂))) (antitone_tube _ p (show s + E ≤ s + C by linarith) I).2).mono (l s) (l' s)⟩
  · simpa only [Shtuka.base_translate, smul_sub, Function.comp] using sm (y := z.base - z'.base) (by simpa using d.trans_lt o.2)
  · obtain ⟨w, w1, k⟩ := K
    simpa only [sub_add_cancel] using add_le (le_max_of_le_left k) (le_max_of_le_right ((norm_columnCombination_le _ w1).trans (bd _ ⟨z', m', rfl⟩)))
  · grw [← le_max_left, sc, one_mul]
  · grw [← le_max_right, sc, inv_mul_eq_div]

theorem alike_of_shell : ∀ᶠ C in atTop, ∀ᶠ c in atTop, ∀ᶠ ρ in 𝓝[>] 0, ∀ z ∈ Y, ∀ z' ∈ Y, ‖z'.base - z.base‖ ≤ ρ → z' ∈ shell a z (2 * price r b * c) →
    Alike C c (tube (z'.translate b) r) (tube (z.translate b) r) := by
  obtain ⟨D, S, D0⟩ := ((shell_symm h f.1).and (eventually_ge_atTop 0)).exists
  have q : 0 < price r b := by unfold price; positivity
  filter_upwards [shift_of_shells h f p, eventually_ge_atTop 0] with C H C0
  filter_upwards [eventually_ge_atTop 0, (tendsto_id.const_mul_atTop q).eventually_ge_atTop (C + D)] with c c0 (l : _ ≤ _ * c)
  filter_upwards [H c c0, S (price r b * c + C)] with ρ H S z m z' m' d t
  have s := S z m z' m' d _ ⟨by positivity, le_rfl⟩ (antitone_shell _ _ (by linarith) t)
  exact ⟨H z m z' m' ((norm_sub_rev ..).trans_le d) (antitone_shell _ _ (by linarith) t) s, H z' m' z m d (antitone_shell _ _ (by linarith) s) (antitone_shell _ _ (by linarith) t)⟩

omit f p in
theorem exists_tame_shell (a) : ∃ W ⊇ Y, Tame W ∧ ∃ ρ > 0, ∀ᶠ c in atTop, ∀ z ∈ Y, ∀ z' ∈ shell a z c, ‖z'.base - z.base‖ < ρ → z' ∈ W := by
  obtain ⟨⟨R, R1, bd⟩, c, p, off⟩ := And.intro h.bdd h.off
  obtain ⟨ρ, q, H⟩ := Metric.eventually_nhds_iff.1 ((tendsto_log_zero ℂ_[ℓ]).eventually_lt_const p)
  refine ⟨{z | ‖z.entry‖ ≤ max (1 / 2) R ∧ c ≤ ‖log z.base‖}, fun z m => ⟨le_max_of_le_right (bd z m), off z m⟩,
    ⟨⟨_, max_lt one_half_lt_one R1, fun _ m => m.1⟩, c, p, fun _ m => m.2⟩, ρ, q, (h.close one_pos one_half_pos).mono fun s cl z m z' t d => ⟨?_,
    (off z m).trans (norm_eq_of_near (by simpa using (H (y := z'.base - z.base) (by simpa)).trans_le (off z m))).ge⟩⟩
  simp only [pi_norm_le_iff_of_nonempty]; intro i j
  obtain ⟨w, w1, k⟩ := cl z m _ (t j)
  have := add_le (le_max_of_le_left k) (le_max_of_le_right ((norm_columnCombination_le _ w1).trans (bd z m)))
  rw [sub_add_cancel] at this
  have := (pt_smul_le (c := (ℓ : ℚ_[ℓ]) ^ a) (mod_cast nat_le (ℓ ^ a)) _).trans this
  rw [smul_gap] at this
  simpa only [Filling.Cells.col, Pi.sub_apply, sub_add_cancel, norm_up] using
    add_le ((norm_le_pi_norm _ i).trans this) (le_max_of_le_right ((norm_up _).trans_le ((entry_le z i j).trans (bd z m))))

end SteinbergForms.Local.Slow
