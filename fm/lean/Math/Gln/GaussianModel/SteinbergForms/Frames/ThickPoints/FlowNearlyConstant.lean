import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.PlateauTiling
import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.MeanAction

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} in
theorem Variety.Var.acts_le_of_still (v : S.Var) {E : Cell G} {Y A : Ω.Sub Unit} {ε c : ℝ} (e : S.IsCell E) (y : v.field Y) (a : v.field A) {V : Set G}
    (n : V ∈ 𝓝 1) (s : ∀ α : Cell G, α.supp ⊆ V → α.peak ≤ E.peak → v.acts α A A ≤ ε) (h : ∀ u ∈ E.supp, exc Y (v.act u A) ≤ c) (p : 0 ≤ c + ε) :
    v.acts E Y A ≤ c + ε := le_of_forall_pos_le_add fun δ d => by
  obtain ⟨k, ψ, g, b, dis, l, m⟩ := E.exists_tiles (inter_mem n (inter_mem S.nhd_mem
    ((v.act.continuous a).tendsto' 1 A (v.act.one_apply a) (Metric.closedBall_mem_nhds A (half_pos d))))) (mul_pos e.pos (half_pos d))
  simp only [Set.subset_inter_iff] at b
  have cells i : S.IsCell (ψ i) := ⟨(b i).2.1.2.1, (b i).1⟩
  have key i : v.acts (ψ i) (v.act (g i)⁻¹ Y) A ≤ c + δ / 2 + ε := by
    obtain ⟨z, ⟨tiny, -, near⟩, le⟩ := b i
    obtain ⟨u, t, x⟩ := Cell.ne_zero.1 z
    have h := h (u * g i) (mem_supp (a := t) (le (by simpa)))
    rw [v.act.mul_apply _ _ a, ← v.act.apply_inv_apply (g i) y, (v.act _).exc_apply_apply (v.act.mem _ y) (v.act.mem _ a)] at h
    grw [v.acts_le_add (cells i) a a _ A, s _ tiny (by grw [← le, peak_about]), excess_self₃, add_zero, excess_triangle₄ _ (v.act u A), h, excess_le_dist₂,
      show dist (v.act u A) A ≤ _ from near (mem_supp x)]
  have sum := (abs_le.1 (IsTiling.abs_acts ⟨dis, fun i => (b i).2.2⟩ e cells y a)).2
  grw [Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (key i) (ψ i).area_nonneg, ← Finset.sum_mul,
    mul_le_of_le_one_right (sub_nonneg.2 m) ((excess_le_rk₂ ⊤ A).trans (by simp))] at sum
  exact le_of_mul_le_mul_left (by nlinarith) e.pos

namespace Functions

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} {ε : ℝ} {t : Width}

theorem Realisation.act_emb (ρ : 𝓕.Realisation) (u) (A : Fn.Sub Unit) : ρ.v.act u (ρ.emb A) = ρ.emb (𝓕.translate (ρ.aut.symm u) A) := by
  simp [ρ.emb_translate]

theorem Realisation.still_flow (ρ : 𝓕.Realisation) (A : Fn.Sub Unit) (e : 0 < ε) : ∃ θ > (0 : ℝ), ∃ V ∈ 𝓝 (1 : G), ∀ ψ, ρ.S.IsCell ψ → ψ.supp ⊆ V →
    ∀ t : Width, t.Pos → ψ.peak ≤ θ • t → ρ.v.acts ψ (ρ.emb (𝓕.act (𝓕.flow t) A)) (ρ.emb (𝓕.act (𝓕.flow t) A)) ≤ ε := by
  obtain ⟨θ, p, still⟩ := ρ.still A _ (half_pos e)
  refine ⟨θ, p, _, (ρ.v.act.continuous (ρ.mem A)).tendsto' 1 _ (ρ.v.act.one_apply (ρ.mem A)) (Metric.closedBall_mem_nhds _ (half_pos e)), fun ψ c s t q l => ?_⟩
  obtain ⟨W, w, still⟩ := still (𝓕.flow t)
  refine (ρ.v.acts_le_of_still c (ρ.mem _) (ρ.mem _) w (fun α a b => still α a (by grw [𝓕.scale_flow q, b, l])) (fun u m => ?_) (by positivity)).trans
    (add_halves ε).le
  rw [ρ.act_emb, ← 𝓕.aut_flow t (ρ.aut.symm u), ← 𝓕.act_translate]
  exact (excess_le_dist₂ ..).trans (by simpa [ρ.act_emb, dist_comm] using s m)

theorem Family.plateau_weight_le (R : 𝓕.Family) (A : Fn.Sub Unit) (e : 0 < ε) (p : t.Pos) :
    ∀ᶠ ψ in G.plateau t, ∀ᶠ s in atTop, R.weight ψ (𝓕.act (𝓕.flow fun _ => s) A) (𝓕.act (𝓕.flow fun _ => s) A) ≤ ε := by
  choose θ q V m h using fun i => (R.ρ i).still_flow A e
  filter_upwards [R.plateau_cells p, eventually_all.2 fun i => (R.τ i).tendsto_app_plateau.eventually (plateau_support (m i))] with ψ c k
  filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun i => eventually_all.2 fun j =>
    (tendsto_id.const_mul_atTop (q i)).eventually_ge_atTop (((R.τ i).app ψ).peak j)] with s z l
  exact Finset.expect_le Finset.univ_nonempty fun i _ => h i _ (c i) (k i) _ (fun _ => z) (l i)

end Functions

end SteinbergForms
