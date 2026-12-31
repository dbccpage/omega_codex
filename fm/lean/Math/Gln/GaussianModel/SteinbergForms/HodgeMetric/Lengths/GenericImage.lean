import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.Defs
import Gln.GaussianModel.SteinbergForms.Variety.Dense

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Lin.Sub Finset

variable {K : Lin} [Tensor K] {P : Type} {G : DimGroup} [MulAction G P]

theorem Variety.Var.exists_grid_orbit [Complete K] [IsRich K] {V : Variety K G P} (v : V.Var) {f ε} (h : V.IsMeet f) (p : 0 < ε)
    (dense : ∃ᶠ x in V.generic, ∃ g : G, g • v.pt = x) :
    ∃ (k : ℕ) (g : Fin k → G), 0 < (k : ℝ) ∧ ∀ x, v.Generic x → ∑ j, f (g j • x) ≤ k * ((⨅ x, f x) + ε) := by
  classical
  obtain ⟨B, b, bound⟩ : ∃ B > 0, ∀ x, f x ≤ (⨅ x, f x) + B := by
    obtain ⟨_, T, ψ, X, -, rfl⟩ := h
    have := rk_nonneg X
    exact ⟨rk X + 1, by positivity, fun x => by linarith [Real.iInf_nonneg fun x => rk_nonneg (Frame.block T ψ x ⊓ X), rk_mono (inf_le_right (a := Frame.block T ψ x) (b := X))]⟩
  obtain ⟨C, few⟩ := V.excess_special_le (h.tendsto.eventually_le_const (lt_add_of_pos_right _ (half_pos p)))
  generalize ⨅ x, f x = c at *
  obtain ⟨α, few, z, small⟩ := (few.and (Cell.thin_ne_zero.and (Cell.thin_support V.nhd_mem))).exists
  replace z := Cell.area_pos.2 z
  obtain ⟨δ, d, w, grid⟩ := V.exists_grid small
  obtain ⟨T, m, fit, wide, -⟩ := v.exists_fits_off Set.countable_empty small (max w (C / (ε / 4 / B * α.area * δ)))
  obtain ⟨k, large, grid⟩ := grid T fit.mem (le_of_max_le_left wide)
  have u := T.unit_pos; have vol := G.vol_pos T.width_pos
  have pos : 0 < (k : ℝ) := large.trans_lt' (by positivity)
  have e : 0 < ε / 8 / B * (T.unit * α.area * k) := by positivity
  obtain ⟨x, grid⟩ := grid _ e
  obtain ⟨y, orbit, near⟩ := V.exists_move_generic (fun _ => fit.toWide) (s := fun _ => {x | ∃ g : G, g • v.pt = x}) (fun _ => dense) x T.space e
  choose g eq using orbit
  obtain rfl := funext eq
  refine ⟨k, g, pos, fun y gen => ?_⟩
  obtain ⟨σ, const, ker⟩ := v.exists_emb gen
  have same : rk (T.space ⊓ univ.inf fun j => T.K (g j • y) α) = rk (T.space ⊓ univ.inf fun j => T.K (g j • v.pt) α) := by
    have a := v.const_le (v.const_space m); have b := v.field_K m
    simp only [Frame.K_smul]
    rw [← σ.rk_eq (X := _ ⊓ univ.inf fun j => T.K v.pt _) (by in_class)]
    simp (disch := (intros; in_class)) [const (v.const_space m), ker T m]
  replace few := few T fit.mem
  set Q := ⨅ x ∉ {x | f x ≤ c + ε / 2}, T.K x α
  have a j : exc (T.space ⊓ Q) (T.K (g j • y) α) ≤ T.unit * α.area * (1 - (f (g j • y) - c - ε / 2) / B) := by
    by_cases k : f (g j • y) ≤ c + ε / 2
    · exact ((excess_mono₃ inf_le_left le_rfl).trans (T.excess_space_le₂ ..)).trans
        (le_mul_of_one_le_right (by positivity) (by simp [div_le_iff₀ b]; linarith))
    · rw [excess_eq_zero₂.2 (inf_le_of_right_le (show Q ≤ T.K (g j • y) α from iInf₂_le (g j • y) k))]
      exact mul_nonneg (by positivity) (by rw [sub_nonneg, div_le_one b]; linarith [bound (g j • y)])
  replace a := excess_iInf_le_sum a (hasSum_fintype _)
  simp only [← inf_univ_eq_iInf, ← mul_sum, sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at a
  have l : C / T.width.least ≤ ε / 4 / B * α.area * δ := (div_le_comm₀ T.width_pos.least (by positivity)).2 (le_of_max_le_right wide)
  rw [T.rk_space] at few
  grw [l] at few
  rw [excess_eq_rank_sub_rank_inf₂] at grid
  simp only [Generation.pow_unit] at near
  rw [← mul_le_mul_iff_right₀ (show 0 < T.unit * α.area / B by positivity)]
  have t := excess_triangle₄ T.space (T.space ⊓ Q) (univ.inf fun j => T.K (g j • y) α)
  rw [excess_eq_rank_sub_rank_inf₂] at t
  linear_combination t + a + few + grid + near + same + excess_inf_le₂ T.space T.space Q + excess_self₃ T.space + (ε / 4 / B * α.area * T.unit) * large

namespace Cover.Mapped
open Filling HodgeMetricFramesVote

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] [ValuedField K] {Y : Fibre n K} {Γ ι : Type} [Group Γ] [Finite ι] {V : Variety K G P} {T : Y.Toric Γ} {v : V.Var}
  (φ : Mapped T v)

theorem _root_.SteinbergForms.HodgeMetricFramesVote.Approx.mean_rk_eq {𝓕} {A : Y.Pt → K.Sub ι} (a : Approx Y 𝓕 A) (u w : Y.Vertex) (l : u.mean ∈ 𝓕) (k : w.mean ∈ 𝓕) :
    u.mean (fun y => rk (A y)) = w.mean fun y => rk (A y) := eq_of_forall_dist_le fun ε e => by
  cases nonempty_fintype ι
  obtain ⟨B, ⟨Φ, e⟩, h⟩ := a ‹_› _ (half_pos e)
  have near (u : Y.Vertex) (l : u.mean ∈ 𝓕) : dist (u.mean fun y => rk (B y)) (u.mean fun y => rk (A y)) ≤ ε / 2 :=
    (u.mean.abs_sub_le).trans ((u.mean.mono fun y => abs_rk_sub_le (B y) (A y)).trans (h _ l))
  have a := u.mean_rk_eq w fun m i => (Φ.h_mem m i).1
  have b := u.mean_rk_eq w (a := .fromCols Φ.f Φ.h) fun m => Sum.forall.2 ⟨fun i => (Φ.f_mem m i).1, fun i => (Φ.h_mem m i).1⟩
  have c (y) : (ev (.fromCols Φ.f Φ.h) y).range = (ev Φ.f y).range ⊔ (ev Φ.h y).range := by rw [← range_copair]; congr 1; ext; simp
  simp only [toMap_eq, c] at a b
  have : u.mean (fun y => rk (B y)) = w.mean fun y => rk (B y) := by simp [← e, Formula.sub, Lin.Map.rk_preimage, exc, a, b]
  grw [dist_triangle_left _ _ (u.mean fun y => rk (B y)), near u l, this, near w k, add_halves]

theorem tendsto_pt (all : v.frames = V.frames) {x : P} (dense : ∃ᶠ y in V.generic, ∃ g : G, g • x = y) (w : Y.Vertex) (good : w.mean ∈ φ.good) :
    Tendsto φ.pt w.mean.ae V.generic := fun s m => by
  obtain ⟨f, h, ε, p, m⟩ := V.exists_isMeet m
  obtain ⟨_, A, a, e⟩ : ∃ (k : ℕ) (A : P → K.Sub (Fin k × Unit)), Approx Y φ.good (fun y => A (φ.pt y)) ∧ f = fun x => rk (A x) := by
    obtain ⟨k, T, ψ, X, fit, e⟩ := h
    exact ⟨k, (Frame.block T ψ · ⊓ X), (Approx.pi fun i => φ.chow.approx (all ▸ (fit i).mem) (fit i)).inf (.const' X), e⟩
  have b (x : Y.Pt → P) : Bdd fun y => f (x y) := by rw [e]; fun_prop
  have l : w.mean (fun y => f (φ.pt y)) ≤ ⨅ x, f x := le_of_forall_pos_le_add fun δ d => by
    obtain ⟨k, g, pos, l⟩ := v.exists_grid_orbit h d (v.frequently_orbit dense)
    have inv (g : G) : Y.gauss.mean (fun y => f (g • φ.pt y)) = w.mean fun y => f (φ.pt y) := by
      obtain ⟨u, q⟩ := φ.onto g⁻¹
      simp only [e]
      rw [a.mean_rk_eq w Y.gauss good φ.chow.le, ← a.mean_rk T φ.chow.le (φ.tendsto u)]
      exact Weight.congr_ae _ ((φ.pt_move u).mono fun y e => by simp [e, q])
    have := Y.gauss.mean.mono_ae (φ.chow.generic.mono fun y => l _) (.sum _ fun _ => b _)
    simpa [inv, pos] using this
  have z (y) := sub_nonneg.2 (ciInf_le h.bddBelow (φ.pt y))
  have b := (b φ.pt).sub (.const (⨅ x, f x))
  exact ((w.mean.eq_zero_iff z b).1 (le_antisymm (by simpa) (w.mean.nonneg z b)) _ (half_pos p)).mono fun y l => m _ (by linarith)

end SteinbergForms.Cover.Mapped
