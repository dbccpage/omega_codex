import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.PlateauDecomposition
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Flags.Basic

namespace SteinbergRankThree.Surface.Var.Setting
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] (R : v.Setting Φ) {A : Ω.Sub Unit} {ε : ℝ} {s : Finset Φ}

theorem still_flow (a : R.field A) (e : 0 < ε) : ∃ V ∈ 𝓝 (1 : G), ∀ E, S.IsCell E → tsupport E ⊆ V →
    ∀ᶠ s in atTop, v.acts E (R.act (R.Fr s) A) (R.act (R.Fr s) A) ≤ ε := by
  have e := div_pos e three_pos
  obtain ⟨θ, p, still⟩ := R.still a _ e
  have c := ((v.act.continuous (R.field_le a)).comp (continuous_fst.inv.mul continuous_snd)).tendsto' ((1, 1) : G × G) A
    (by simpa using v.act.one_apply (R.field_le a))
  obtain ⟨V, m, near⟩ := mem_prod_self_iff.1 (nhds_prod_eq (X := G) (Y := G) ▸ c (Metric.closedBall_mem_nhds A e))
  refine ⟨V, m, fun E cell small => ?_⟩
  filter_upwards [(Real.tendsto_exp_atTop.const_mul_atTop p).eventually_ge_atTop E.peak] with s large
  obtain ⟨W, w, still⟩ := still (R.Fr s)
  obtain ⟨n, ψ, g, t, h, l⟩ := exists_tiling E (fun _ _ _ => plateau_ne_zero.and (plateau_support (inter_mem S.nhd_mem (inter_mem m w))))
    (mul_pos cell.pos e)
  simp only [Set.subset_inter_iff] at h
  have b := R.field_le (R.act.mem (R.Fr s) a)
  have cells i : S.IsCell (ψ i) := ⟨(h i).2.1, (h i).1⟩
  have key i : v.acts (ψ i) (v.act (g i)⁻¹ (R.act (R.Fr s) A)) (R.act (R.Fr s) A) ≤ ε / 3 + ε / 3 := by
    obtain ⟨u, z⟩ := DFunLike.ne_iff.1 (h i).1
    have : E (u * g i) ≠ 0 := fun e => z (le_antisymm (by simpa [e] using t.about_le i (u * g i)) ((ψ i).nonneg u))
    have near : dist (v.act (g i)⁻¹ A) A ≤ ε / 3 := by
      simpa using near (Set.mk_mem_prod (small (subset_tsupport _ this)) ((h i).2.2.1 (subset_tsupport _ z)))
    obtain ⟨φ, -, k⟩ := R.translate (g i)⁻¹
    grw [v.acts_le_add (cells i) b b _ (R.act (R.Fr s) A), still _ (h i).2.2.2 (by grw [R.scale_Fr, ← large, ← t.about_le i, Divisor.peak_about])]
    rw [← R.aut_Fr s (g i)⁻¹, ← R.act_act _ _ a, (R.act _).exc_apply_apply (k a ▸ R.act.mem φ a) a]
    simpa using (excess_le_dist₂ ..).trans near
  have sum := (abs_le.1 (t.abs_acts cell cells b b)).2
  have := t.sum_le
  grw [key, ← Finset.sum_mul, excess_le_rk₂, rk_top] at sum
  · refine le_of_mul_le_mul_left ?_ cell.pos
    simp at sum; nlinarith
  all_goals first | linarith | exact (cells _).pos.le

theorem plateau_cells (n : s.Nonempty) (t) : ∀ᶠ ψ in plateau G t, R.Cells s ψ :=
  ((eventually_all_finset s).2 fun φ _ => (R.scaling φ).tendsto_app_plateau.eventually ((plateau_support S.nhd_mem).and plateau_ne_zero)).mono
    fun _ h => ⟨n, fun φ m => ⟨(h φ m).1, (h φ m).2⟩⟩

theorem plateau_weight_le (n : s.Nonempty) (a : R.field A) (e : 0 < ε) (t) :
    ∀ᶠ ψ in plateau G t, ∀ᶠ x in atTop, R.weight s ψ (R.act (R.Fr x) A) (R.act (R.Fr x) A) ≤ ε := by
  choose V m h using fun φ => R.still_flow (R.act.mem φ a) e
  filter_upwards [R.plateau_cells n t,
    (eventually_all_finset s).2 fun φ _ => (R.scaling φ).tendsto_app_plateau.eventually (plateau_support (m φ))] with ψ c k
  filter_upwards [(eventually_all_finset s).2 fun φ m => h φ _ (c.cell φ m) (k φ m)] with x h
  exact c.weight_le (by simpa only [← R.act.mul_apply _ _ a, R.Fr_comm] using h)

end SteinbergRankThree.Surface.Var.Setting
