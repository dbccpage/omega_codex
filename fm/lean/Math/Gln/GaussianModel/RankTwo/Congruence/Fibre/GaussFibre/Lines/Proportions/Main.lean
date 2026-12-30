import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Lines.Axes
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Lines.Proportions.RowCounts

namespace RankTwoForms.Congruence.Fibre.Lines
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Points Points.Grid Component.JetRanks Shares
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) [F.Principal] [Countable F.I]

theorem shares : Shares F := fun {A} _ σ b pos one h rank Y => by
  obtain ⟨Y, -, rfl⟩ := exists_lift (Y := (⊤ : F.K.Mod Unit)) (F := Y) (by simp)
  have all (Y) : ∀ᶠ x in axes F, ∀ t D : ℕ, t < D → ∀ᶠ q : ℕ in atTop, ∀ (M) [NeZero M] (n r) (y : Fin r),
      |count A (q : ℝ)⁻¹ M x.P x.disjoint n (D * q) y (Fin (2 * D)) (red Y) t - t * (σ - F.gauss.share (fun z => red (A z)) (red Y))| ≤ 4 * (σ * b) := by
    refine eventually_countable_forall.2 fun t => eventually_countable_forall.2 fun D => eventually_imp_distrib_left.2 fun l => ?_
    obtain ⟨⟨S, s, a⟩, T, t, c⟩ := And.intro (counts_le h rank pos Y l) (le_counts h rank pos Y l)
    filter_upwards [eventually_off A, eventually_avoids s, eventually_avoids t] with x off s t
    filter_upwards [a _ _ x.disjoint off (Set.disjoint_union_left.1 s).1, c _ _ x.disjoint off (Set.disjoint_union_left.1 t).1] with q a c M _ n r y
    exact abs_le.2 ⟨le_trans (by nlinarith) (c M n r y), (a M n r y).trans (by nlinarith)⟩
  filter_upwards [all Y, all ⊥, eventually_off A, eventually_off fun _ : Unit => red Y] with x a c off o m i
  filter_upwards [eventually_gt_atTop (i + m)] with D l
  filter_upwards [a m D (by omega), c m D (by omega), c i D (by omega), c _ D l, eventually_gt_atTop 0] with q a c d e p r M u _ y
  have k := (ae_disc M x.P x.disjoint (M * u) (D * q) y (Fin (2 * D)) off (ε := (q : ℝ)⁻¹) (by positivity) (by rw [mass p]; simp [two_mul])).mono
    fun ω g => excess_window_add_count_mem_Icc g.2.1 (On.mono (o ()) (Set.compl_subset_compl.2 Set.subset_union_left)) i.cast_nonneg m
  have low := (drawMean F).mono_ae (k.mono fun _ => And.left) (by unfold Acts.count; fun_prop) (by unfold Acts.count; fun_prop)
  have up := (drawMean F).mono_ae (k.mono fun _ => And.right) (by unfold Acts.count; fun_prop) (by unfold Acts.count; fun_prop)
  specialize a M (M * u) _ y; specialize c M (M * u) _ y; specialize d M (M * u) _ y; specialize e M (M * u) _ y
  simp only [count, Lax.map_bot, pow_bot, bot_sup_eq, Weight.share_bot, Weight.map_add, Weight.map_sub, Nat.cast_add, abs_le, Mesh.window, Nat.card_fin] at a c d e low up ⊢
  constructor <;> linarith [mul_pos pos (one_pos.trans_le one)]

end RankTwoForms.Congruence.Fibre.Lines
