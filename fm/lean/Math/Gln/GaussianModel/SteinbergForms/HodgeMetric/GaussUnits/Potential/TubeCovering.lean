import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.PotentialAxioms
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ergodic.Defs
import Gln.GaussianModel.SteinbergForms.Local.RationalLines.NormalTubes
import Gln.GaussianModel.SteinbergForms.Local.SlowVariation.LargeContactTubes

noncomputable section
namespace SteinbergForms.Atom.Tubular
open SteinbergRankThree SteinbergRankThree.Half Filter Set Topology SteinbergForms.Leaf.Roots Filling.Cells SteinbergForms.Local
open SteinbergForms.Leaf (Shtuka Roots)
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} {Y : Set (Shtuka Cl n)} {δ : ℝ} (b : Matrix (Fin n) (Fin n) ℚ_[ℓ])

theorem col_translate (z : Shtuka Cl n) (j) : col (z.translate b) j = ∑ k, b k j • col z k := by
  funext i; simp [col, Shtuka.entry_translate]

variable [NeZero n] (h : Local.Tame Y)
include h

theorem touches_right : ∀ᶠ C in atTop, ∀ z ∈ Y, ∀ z' (s : ℝ), Touches z z' ((ℓ : ℝ) ^ (-(s + C))) → Touches z (z'.translate b) ((ℓ : ℝ) ^ (-s)) := by
  choose B B0 l using h.scalar_le
  filter_upwards [eventually_all.2 fun i : Fin n × Fin n => (exists_le_rpow ‖b i.1 i.2‖).and (exists_le_rpow (B (b i.1 i.2)))] with C L z m z' s t j
  refine ⟨fun i i' k => ?_, fun k => ?_⟩
  · rw [show wedge z (col (z'.translate b) j) i i' k = ∑ v, b v j • wedge z (col z' v) i i' k by simp [wedge, col_translate, Finset.mul_sum, smul_sub]]
    exact Local.sum_le (p_rpow_pos _).le fun v _ => by grw [_root_.norm_smul, (t v).1, (L (v, j)).1]
  rw [cofactorNumerator_col, Shtuka.mat_translate, ← Matrix.mul_assoc, Matrix.mul_apply]
  refine leg_sum_le (p_rpow_pos _).le fun v _ => ?_
  rw [← cofactorNumerator_col, RingHom.mapMatrix_apply, Matrix.map_apply, mul_comm, ← Algebra.smul_def, Local.leg_smul (h.base_ne m)]
  exact (mul_le_mul (l _ z m) ((t v).2 k) NNReal.zero_le_coe (B0 _).le).trans ((L (v, j)).2 s)

theorem near_gap (d : b.det ≠ 0) (a) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ z ∈ Y, ∀ z', apart z z' ≤ δ → ∀ j, Local.Near (z.translate b) (gap a (z.translate b) (z'.translate b) j) := by
  obtain ⟨ε, N, e⟩ := ((h.translate d).near.and self_mem_nhdsWithin).exists
  have c (j) : Continuous fun x : Fin n → Fin n → Roots ℂ_[ℓ] => ‖((ℓ : ℚ_[ℓ]) ^ a)⁻¹ • ∑ k, b k j • x k‖ := by fun_prop
  obtain ⟨η, p, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (eventually_all.2 fun j => ((c j).tendsto' 0 0 (by simp)).eventually_le_const e)
  filter_upwards [Ioo_mem_nhdsGT p] with δ o z m z' l j
  refine N _ ⟨z, m, rfl⟩ _ ⟨0, by simp, ?_⟩
  simpa only [gap, col_translate, map_zero, sub_zero, smul_sub, Finset.sum_sub_distrib] using
    @H (fun k => col z' k - col z k) (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonempty _).2 (apart_le_iff.1 (l.trans o.2.le)))) j

theorem shell_translate (a a') (u v : SL(n, ℚ_[ℓ])) : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ z ∈ Y, ∀ c ≥ 0, ∀ z' ∈ shell a z (c + C),
    apart (z.translate u.1) z' ≤ δ → z'.translate v.1 ∈ shell a' (z.translate (u * v).1) c := by
  obtain ⟨A, t₁⟩ := (shell_touches h a).exists
  obtain ⟨B, t₂⟩ := (touches_right u⁻¹.1 h).exists
  obtain ⟨D, t₃⟩ := (Slow.touches_translate h (u * v).toGL).exists
  obtain ⟨E, t₄, p⟩ := ((shell_touches (h.translate (u * v).det_ne_zero) a').and (eventually_ge_atTop 0)).exists
  simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, (u * v).2, norm_one, max_self, one_mul] at t₃
  filter_upwards [near_gap v.1 (h.translate u.det_ne_zero) v.det_ne_zero a'] with δ N
  filter_upwards [eventually_ge_atTop (E + D + B + A)] with C l z m c o z' i d
  refine (t₄ _ ⟨z, m, rfl⟩ _ c).2 (by simpa [Shtuka.translate_mul] using N _ ⟨z, m, rfl⟩ _ d) ?_
  have := t₃ z m _ (c + E) (add_nonneg o p) (t₂ z m z' _ ((t₁ z m z' _).1 (antitone_shell _ _ (by linarith) i)))
  rwa [← Shtuka.translate_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left] at this

theorem base_far (d : b.det ≠ 1) : ∀ᶠ δ in 𝓝[>] 0, ∀ z ∈ Y, ∀ z' ∈ Y, apart (z.translate b) z' ≤ δ → ¬‖z'.base - z.base‖ ≤ δ := by
  obtain ⟨c, p, o⟩ := h.off
  obtain ⟨ε, e, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((tendsto_log_zero ℂ_[ℓ]).eventually_lt_const (mul_pos (norm_sub_pos_iff.2 d) p))
  filter_upwards [base_near h e, Ioo_mem_nhdsGT e] with δ N i z m z' m' l k
  refine (H (mem_closedBall_zero_iff.2 (Local.add_le (N z' m' _ ((apart_comm ..).trans_le l)) (k.trans i.2.le)))).not_ge ?_
  grw [o z m, ← _root_.norm_smul]; simp [Shtuka.base_translate, sub_smul]

theorem eventually_norm_le_nhds_zero (p : 0 < δ) : ∀ᶠ v in 𝓝 0, ∀ z ∈ Y, ‖columnSpanMap z v‖ ≤ δ := by
  obtain ⟨R, l, b⟩ := h.bdd
  obtain ⟨k, H⟩ := (eventually_smul_le ℂ_[ℓ] l p).exists
  filter_upwards [((continuous_const_smul ((ℓ : ℚ_[ℓ]) ^ k)⁻¹).norm.tendsto' (0 : Fin n → ℚ_[ℓ]) 0 (by simp)).eventually_le_const one_pos] with v o z m
  rw [← smul_inv_smul₀ (pow_ne_zero k p_ne) v, map_smul, pi_norm_le_iff_of_nonempty]
  exact fun i => H _ ((norm_le_pi_norm ..).trans ((norm_columnCombination_le z o).trans (b z m)))

theorem shell_cover {N : Set SL(n, ℚ_[ℓ])} (m : N ∈ 𝓝 1) : ∀ᶠ a in atTop, ∀ a' (F : Finset SL(n, ℚ_[ℓ])), ∃ s : Finset SL(n, ℚ_[ℓ]), ↑s ⊆ N ∧ ∃ C, ∃ r > 0,
    ∀ z ∈ Y, ∀ c ≥ 0, ∀ z' ∈ shell a z (c + C), ‖z'.base - z.base‖ ≤ r → ∃ u ∈ s, ∀ v ∈ F, z'.translate v.1 ∈ shell a' (z.translate (u * v).1) c := by
  classical
  obtain ⟨η, thick, η₀⟩ := ((tame_thick h).and self_mem_nhdsWithin).exists
  obtain ⟨T, t, sub⟩ := (mem_nhds_induced Subtype.val _ _).1 m
  let M (w : Fin n → Fin n → ℚ_[ℓ]) : Matrix (Fin n) (Fin n) ℚ_[ℓ] := 1 + (Matrix.of w).transpose
  have cont : Continuous M := continuous_const.add continuous_id.matrix_transpose
  obtain ⟨ε, e, ball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (cont.tendsto' 0 1 (by simp [M]) t)
  filter_upwards [shell_small h η₀, (tendsto_pow_atTop_nhds_zero_of_lt_one inv_p_pos.le inv_p_lt).eventually_le_const e] with a small le a' F
  have (w) (i : w ∈ Metric.closedBall 0 1) : ∃ δ > 0, ∃ u ∈ N, ∀ᶠ C in atTop, ∀ v ∈ F, ∀ z ∈ Y, ∀ c ≥ 0, ∀ z' ∈ shell a z (c + C),
      apart (z.translate (M ((ℓ : ℚ_[ℓ]) ^ a • w))) z' ≤ δ → ‖z'.base - z.base‖ ≤ δ → z'.translate v.1 ∈ shell a' (z.translate (u * v).1) c := by
    by_cases d : (M ((ℓ : ℚ_[ℓ]) ^ a • w)).det = 1
    · obtain ⟨δ, H, p⟩ := ((F.eventually_all.2 fun v _ => shell_translate h a a' ⟨_, d⟩ v).and self_mem_nhdsWithin).exists
      refine ⟨δ, p, ⟨_, d⟩, sub (ball ?_), (F.eventually_all.2 H).mono fun C H v f z m c o z' i l _ => H v f z m c o z' i l⟩
      grw [mem_closedBall_zero_iff, _root_.norm_smul, mem_closedBall_zero_iff.1 i]; simpa using le
    obtain ⟨δ, H, p⟩ := ((base_far _ thick d).and self_mem_nhdsWithin).exists
    exact ⟨δ, p, 1, mem_of_mem_nhds m, .of_forall fun C v _ z m c _ z' i l k =>
      (H z ⟨z, m, (apart_self z).trans_le (le_of_lt η₀)⟩ z' ⟨z, m, small z m _ z' i⟩ l k).elim⟩
  choose! δ p u mem H using this
  obtain ⟨s, i, cov⟩ := (isCompact_closedBall (0 : Fin n → Fin n → ℚ_[ℓ]) 1).elim_nhds_subcover (fun w => {v | ∀ j, ∀ z ∈ Y, ‖columnSpanMap z (v j - w j)‖ ≤ δ w})
    fun w i => eventually_all.2 fun j => (((continuous_apply j).sub continuous_const).tendsto' w 0 (sub_self _)).eventually (eventually_norm_le_nhds_zero h (p w i))
  obtain ⟨r, l, r₀⟩ := ((s.eventually_all.2 fun w m => Ioo_mem_nhdsGT (p w (i w m))).and self_mem_nhdsWithin).exists
  obtain ⟨C, H, close⟩ := ((s.eventually_all.2 fun w m => H w (i w m)).and (h.close one_pos r₀)).exists
  refine ⟨s.image u, Finset.forall_mem_image.2 fun w m => mem w (i w m), C, r, r₀, fun z m c o z' t k => ?_⟩
  choose x one near using fun j => close z m _ (antitone_shell _ _ (le_add_of_nonneg_left o) t j)
  obtain ⟨w, f, d⟩ := mem_iUnion₂.1 (cov (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonempty x).2 one)))
  refine ⟨_, Finset.mem_image_of_mem _ f, fun v g => H w f v g z m c o z' t (apart_le_iff.2 fun j => ?_) (k.trans (l w f).2.le)⟩
  refine le_of_eq_of_le (congrArg _ ?_) ((pt_smul_le (c := (ℓ : ℚ_[ℓ]) ^ a) (mod_cast IsUltrametricDist.norm_natCast_le_one ℚ_[ℓ] (ℓ ^ a)) _).trans
    (Local.add_le ((near j).trans (l w f).2.le) (d j z m)))
  rw [map_sub, sub_add_sub_cancel, smul_sub, smul_gap, sub_sub]
  simp [M, col_translate, cloud_eq, add_smul, Finset.sum_add_distrib, Matrix.one_apply, Finset.smul_sum, mul_smul]

end SteinbergForms.Atom.Tubular

namespace SteinbergForms.Atom
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {G I O : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {𝒰 : Ultrafilter I} {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {b : O → Leaf.Roots SteinbergRankThree.Half.Cl}
  {Y : Filled Γ V out b}

theorem tubular (S : Y.Stationary) (off : ∃ c > 0, ∀ᶠ i in 𝒰, ∀ y ∈ Y.disc i, c ≤ ‖Leaf.Roots.log y‖) : Tubular Y := fun N m => by
  classical
  obtain ⟨⟨R, l, bdd⟩, d, p, off⟩ := And.intro (S.bounded 1 0) off
  rw [Y.toric.vertex_zero] at bdd
  obtain ⟨A, hA, B, hB, sub⟩ := mem_nhds_prod_iff.1 m
  obtain ⟨U, hU, UA, compact⟩ := local_compact_nhds hA
  have tame : Local.Tame {z : Leaf.Pt n | ‖z.entry‖ ≤ R ∧ d ≤ ‖Leaf.Roots.log z.base‖} := ⟨⟨R, l, fun _ => And.left⟩, d, p, fun _ => And.right⟩
  have proper : ∀ᶠ x in Y.large, ∀ᶠ i in 𝒰, (Y.pt x i).2.base ∈ Y.disc i := Y.mem_large.2 ⟨∅, ∅, by simp, by simp, by simp, fun _ h _ _ => h.base⟩
  refine ⟨U, hU, (Tubular.shell_cover tame hB).mono fun a H U' hU' a' F => ?_⟩
  obtain ⟨s, sB, C, r, r₀, H⟩ := H a' (F.image Prod.snd)
  obtain ⟨t, tU, cov⟩ := compact.elim_nhds_subcover (fun u => {w | ∀ v ∈ F, (u * v.1)⁻¹ * (w * v.1) ∈ U'}) fun u _ =>
    F.eventually_all.2 fun v _ => (by fun_prop : Continuous fun w => (u * v.1)⁻¹ * (w * v.1)).tendsto' u 1 (inv_mul_cancel _) hU'
  refine ⟨t ×ˢ s, (Finset.coe_product t s).trans_subset ((Set.prod_mono (fun u m => UA (tU u m)) sB).trans sub), C, fun g int => eventually_map.2 ?_⟩
  filter_upwards [bdd, show ∀ᶠ x in Y.gauss.mean.ae, _ from proper.filter_mono Y.gauss.full_le] with y bdd hy c c₀
  filter_upwards [proper] with x hx meets
  simp only [Meets, ← F.eventually_all]
  refine (Ultrafilter.eventually_exists_mem_iff (t ×ˢ s).finite_toSet).1 ?_
  filter_upwards [bdd, hy, hx, meets, off, Y.disc_subset (r := fun _ => r) fun _ => r₀] with i bdd hy hx meets off disc
  replace hy : (Y.pt (Y.toric.move g y) i).2.base ∈ Y.disc i := by simpa [Y.pt_move, Leaf.Shtuka.base_translate] using hy
  replace bdd : ‖(Y.pt (Y.toric.move g y) i).2.entry‖ ≤ R := by
    refine le_trans ?_ bdd.1
    simp only [Y.pt_move, pi_norm_le_iff_of_nonempty, Leaf.Shtuka.entry_translate]
    exact fun _ _ => Local.sum_le (norm_nonneg _) fun _ _ => (Local.smul_le (int ..) _).trans (Local.entry_le ..)
  generalize Y.toric.move g y = y at hy bdd meets ⊢
  obtain ⟨u, hu, left⟩ := Set.mem_iUnion₂.1 (cov meets.1)
  obtain ⟨w, hw, right⟩ := H _ ⟨bdd, off _ hy⟩ c c₀ _ meets.2
    (by simpa using Local.sub_le (mem_ball_iff_norm.1 (disc hx)).le (mem_ball_iff_norm.1 (disc hy)).le)
  exact ⟨(u, w), Finset.mk_mem_product hu hw, fun v f =>
    ⟨by simpa [Y.pt_move, mul_assoc] using left v f, by simpa [Y.pt_move] using right _ (Finset.mem_image_of_mem _ f)⟩⟩

end SteinbergForms.Atom
