import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.IsolatingEquations.CoarseFineSum
import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.FlowNearlyConstant
import Gln.GaussianModel.SteinbergForms.Frames.RationalTowers.Main

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell Variety.Var.Isolation

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} {𝒯 : Set (Fn.Sub Unit)} {t : Width}

theorem Cell.frequently_margin : ∃ᶠ Ψ in G.thin, ∀ᶠ γ : Cell G in G.thin, Margin γ.star γ Ψ := fun h => by
  obtain ⟨V, n, δ, d, h⟩ := eventually_thin.1 h
  obtain ⟨W, w, c, l⟩ := exists_mem_nhds_isClosed_subset n
  obtain ⟨f, one, s, le⟩ := exists_profile_nhds w
  have m : ((1 : G), fun _ => δ / 3) ∈ (δ • cube f).lower (δ / 3) := by simp [one.self_of_nhds, d, div_lt_one, (div_pos d three_pos).le]; linarith
  refine h (δ • cube f) (Cell.ne_zero.2 ⟨_, _, lower_le_self _ _ m⟩) ((supp_smul_subset ..).trans ((supp_cube_subset f).trans ((closure_minimal s c).trans l)))
    (fun i => peak_apply_le d.le fun u a x => (div_le_one d).1 (((mem_smul.1 x).2.2 i).le.trans (le u))) ?_
  filter_upwards [thin_le_cell m, tendsto_star_thin.eventually ((δ • cube f).inside_lower (div_pos d three_pos)).margin_left] with γ l k
  exact k.mono le_rfl l le_rfl

theorem Functions.Family.hasIsolation [IsRich E] (R : 𝓕.Family) (rates : ∀ i, (R.ρ i).HasRates 𝒯) (balls : HasBalls G) (p : t.Pos) (e : R.HasEquations t) :
    R.HasIsolation t := fun δ d => by
  have q : 0 < δ / 4 := by positivity
  obtain ⟨Ψ, mar, cΨ⟩ := (frequently_margin.and_eventually R.thin_cells).exists
  obtain ⟨γ, mar, cγ, cγ'⟩ := (mar.and (R.thin_cells.and (tendsto_star_thin.eventually R.thin_cells))).exists
  obtain ⟨w, w0, wide⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop ((R.ρ i).S.bound * γ.peak j))).exists
  obtain ⟨⟨_, B, _, pos, rfl⟩, -, has⟩ := exists_tame_has R.τ rates balls cγ w0 wide (show 0 < δ / 9 by positivity)
  choose θ z V n still using fun i => (R.ρ i).still_flow B (mul_pos q pos)
  obtain ⟨s, s0, large⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_all.2 fun j =>
    (tendsto_id.const_mul_atTop (z i)).eventually_ge_atTop ((R.τ i).scale j * t j))).exists
  have flow {α} (h : R.Cells α) i : ((R.τ i).app (s • α)).supp ⊆ (R.ρ i).S.nhd := Scaling.app_smul .. ▸ (supp_smul_subset ..).trans (h i).1
  filter_upwards [e _ (flow cΨ) _ q, plateau_peak p, R.plateau_cells p,
    eventually_all.2 fun i => (R.τ i).tendsto_app_plateau.eventually (plateau_support (n i))] with ψ ⟨Y, A, eq⟩ peak cells tiny
  obtain ⟨U, c, oY, oA⟩ := Site.exists_large ((eventually_on Y).and (eventually_on A))
  obtain ⟨g, o⟩ := exists_on_compl c (𝓕.act (𝓕.flow fun _ => s) B)
  generalize conj : perm g (𝓕.act (𝓕.flow fun _ => s) B) = K at o
  have rank : exc ⊤ K = exc ⊤ B := by rw [← conj, excess_top_perm, excess_top_embedding]
  have total : exc ⊤ (K ⊔ A) = exc ⊤ B * exc ⊤ A := by rw [excess_sup_of_indep₂ .top_left (On.indep_compl oA o).symm, rank]
  have pA : 0 < exc ⊤ A := (eq R.nonempty.some).pos.trans_eq (excess_top_embedding ..)
  refine ⟨K ⊔ Y, K ⊔ A, total ▸ mul_pos pos pA, Finset.expect_le Finset.univ_nonempty fun i _ => ?_, fun i => ?_⟩ <;> rw [Hom.map_sup, Hom.map_sup]
  · have x := still i _ (cells i) (tiny i) (fun _ => s) (fun _ => s0) (by rw [Scaling.peak_app, peak]; exact large i)
    rw [← (R.v i).acts_perm (cells i) ((R.ρ i).mem _) g, ← (R.emb i).map_perm, conj] at x
    have y := (eq i).holds
    grw [acts_sum (cells i) ((R.ρ i).mem K) ((R.ρ i).mem A) ((R.emb i).on o) ((R.emb i).on oA) ((R.emb i).on oY)]
    simp only [excess_top_embedding, rank, total] at y ⊢
    linear_combination exc ⊤ A * x + exc ⊤ B * y + exc ⊤ A * exc ⊤ B / 2 * d
  · have h := has i s s0
    simp only [coe_conj, push_sys, Lax.map_top] at h
    rw [← sys_perm g, ← (R.emb i).map_perm, conj, ← Scaling.app_smul, Lax.map_top] at h
    have star : ((R.τ i).app (s • γ)).star = (R.τ i).app (s • γ.star) := by rw [← Scaling.app_star, real_smul, real_smul, scale_star]
    exact (isolates_sum (eq i) (exists_kills (star ▸ flow cγ' i) (star ▸ (R.τ i).margin_app.2 (mar.smul s)) h (by linarith : 2 * (δ / 9) < δ / 4))
      (flow cΨ i) (cells i).2 q (by rwa [excess_top_embedding, rank]) ((R.ρ i).mem K) ((R.ρ i).mem A) ((R.ρ i).mem Y) c ((R.emb i).on o) ((R.emb i).on oA)
      ((R.emb i).on oY)).imp fun _ h => h.mono fun _ h => h.mono (by linarith) le_rfl

end SteinbergForms
