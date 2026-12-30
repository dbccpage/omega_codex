import Gln.GaussianModel.SteinbergForms.HodgeMetric.MapToModel.Variety
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.Defs
import Gln.GaussianModel.SteinbergForms.Variety.BaseChange

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling HodgeMetricFramesVote
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Γ ι : Type} [Group Γ] [Fintype ι] (T : Y.Toric Γ)

theorem Filling.Fibre.Kills.narrow {C} (h : Y.Kills C) : Narrow Y := ⟨max C 1, by positivity, fun A B a b τ τ₀ θ l s m D d δ δ₀ => by
  replace l := (div_lt_iff₀ τ₀).2 ((mul_le_mul_of_nonneg_right (le_max_left C 1) (Y.gauss.mean.nonneg fun _ => dist_nonneg)).trans_lt l)
  obtain ⟨c, mem, r, z⟩ := h (fun _ => a.spanned) (fun _ => b.spanned) d τ₀ (lt_min δ₀ (sub_pos.2 l))
  refine ⟨c, mem, by grw [min_le_right] at r; unfold Frames.List.rank at r; linarith, _, (bdd_rank c).indicator _,
    Set.indicator_nonneg fun y _ => (c y).rank_nonneg, z.trans inf_le_left, .of_forall fun y out => ?_⟩
  rw [Set.indicator_of_mem (show y ∈ {y | τ ≤ dist (A y) (B y)} from le_of_not_ge (α := ℝ) fun l => out (m l))]⟩

namespace Filling.Fibre.Toric

def means : Set (Weight Y.Pt) := {w | ∃ b r g, (T.vertex b r).mean.map (T.move g) = w}

theorem vertex_mem_means (b r) : (T.vertex b r).mean ∈ T.means := ⟨b, r, 1, by rw [T.move_one]; rfl⟩

variable {T} {A : Y.Pt → K.Sub ι}

theorem Spanned.toGauss {w ε} : T.Spanned w ε A → Y.gauss.Spanned (w • .std n 1) ε A := fun ⟨_, _, _, m, d⟩ =>
  .of_le m (fun _ => le_rfl) (by simpa [T.vertex_zero, T.move_one] using d 1 0 1)

theorem approx_of_spanned (h : ∀ ε > 0, ∃ w > 0, T.Spanned w ε A) : Approx Y T.means A := by
  rw [Approx, @Unique.forall_iff _ (uniqueOfSubsingleton ‹Fintype ι›)]
  intro ε e
  obtain ⟨w, -, κ, _, f, ⟨a, m, q⟩, d⟩ := h ε e
  refine ⟨_, .range (g := a) fun k i => mem_all (m k i), ?_⟩
  rintro _ ⟨b, r, g, rfl⟩
  simpa only [← q, toMap_eq, Weight.map_apply] using d b r g

end Filling.Fibre.Toric

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn] {𝓕 : Functions G Φ E Fn}
  (𝓜 : 𝓕.Framed) (j : SitedFieldEmbedding E K)

structure Cover.ToModel where
  pt : Y.Pt → 𝓕.Point j
  act : Γ × SL(n, ℚ_[ℓ]) →* G
  onto : Function.Surjective act
  isMap : T.IsMap (pt · |>.emb) fun g => 𝓕.translate (act g)⁻¹
  scales {F} : F ∈ 𝓜.S.frames → ∀ ψ, ∀ ε > 0, ∃ w > 0, ∀ s, T.Spanned (Real.exp s * w) ε fun y => (pt y).emb (𝓕.act (𝓕.Fr fun _ => s) (F.K 𝓜.v.pt ψ))
  kills : ∃ C, Y.Kills C

variable {T 𝓜} in
theorem Filling.Fibre.Toric.Scales.kernels {Φ₀ : Type} [Group Φ₀] [TopologicalSpace Φ₀] {E₀ Fn₀ : Lin} [Tensor E₀] [Complete E₀] [Tensor Fn₀] [Complete Fn₀]
    {𝓕₀ : Functions G Φ₀ E₀ Fn₀} {𝓜₀ : 𝓕₀.Framed} {L φ} (e : 𝓜₀.Extends 𝓜 L) (h : T.Scales φ fun s => e.emb.comp (𝓕₀.act (𝓕₀.Fr fun _ => s))) {F}
    (m : F ∈ 𝓜.S.frames) (ψ) : ∀ ε > 0, ∃ w > 0, ∀ s, T.Spanned (Real.exp s * w) ε fun y => φ y (𝓕.act (𝓕.Fr fun _ => s) (F.K 𝓜.v.pt ψ)) := by
  obtain ⟨F, k, rfl⟩ := e.frames_eq.le m
  simpa only [← e.pt_generic, e.K_eq k, ← e.emb_act, e.Fr_eq, L.proj_Fr, SitedFieldEmbedding.comp_apply] using h (F.K 𝓜₀.v.pt ψ)

namespace Cover.ToModel
variable {T 𝓜 j} (φ : ToModel T 𝓜 j) (σ : 𝓕.Point j)

theorem chow : Chow Y T.means (𝓜.ground σ) (.inr <| φ.pt ·) (.std n 1) where
  nonneg := Divisor.std_nonneg zero_le_one
  deg_eq := by simp
  le := T.vertex_zero ▸ T.vertex_mem_means 1 0
  narrow := φ.kills.elim fun _ h => h.narrow
  isGeneric _ := 𝓜.generic_inr σ _
  near := by rintro _ ψ ⟨F, m, rfl⟩; simp only [𝓜.frame_K σ m, Sum.elim_inr, id]; exact Fibre.Toric.approx_of_spanned (φ.isMap.near _)
  scales ψ _ := (eventually_gt_atTop 0).frequently.mono fun w p ε e => by
    obtain ⟨F, m, width⟩ := 𝓜.v.exists_frame (Width.pos_const.2 p)
    obtain ⟨b, -, h⟩ := φ.scales (𝓜.v.subset m) ψ _ (mul_pos e F.rk_pos)
    refine ⟨b, eventually_mem_nhdsWithin.frequently.mono fun t (p : 0 < t) => ?_⟩
    let f := 𝓜.sym (𝓕.Fr fun _ => Real.log t)
    have k := 𝓜.v.subset (f.mem m)
    have scale : (𝓕.scaling (𝓕.Fr fun _ => Real.log t)).scale = fun _ => t := funext fun _ => by rw [𝓕.scale_Fr, Real.exp_log p]
    have aut (u) : (𝓕.scaling (𝓕.Fr fun _ => Real.log t)).aut.symm u = u := (ContinuousMulEquiv.symm_apply_eq _).2 (𝓕.aut_Fr ..).symm
    have cell : (𝓕.scaling (𝓕.Fr fun _ => Real.log t)).app ψ = t • ψ := by ext; simp [scale, aut, p, Pi.div_def]
    have rank : rk (𝓜.frame σ (f.frame F)).space = rk F.space := by simp [← f.map_space m, f.emb.rk_eq (𝓜.v.const_space m)]
    refine ⟨_, ⟨_, k, rfl⟩, (f.width_eq m).trans (by rw [scale, width]; rfl), ?_⟩
    simpa only [rank, 𝓜.frame_K σ k, Real.exp_log p, 𝓜.act_K _ (𝓜.v.subset m), cell, Sum.elim_inr, id] using (h (Real.log t)).toGauss

@[simps] def mapped : Mapped T (𝓜.var σ) where
  pt y := .inr (φ.pt y)
  good := T.means
  isMean := fun ⟨_, _, _, e⟩ => e ▸ inferInstance
  vertex_mem := T.vertex_mem_means
  map_mem := fun ⟨b, r, g, e⟩ h => ⟨b, r, g * h, by ext; simp [← e, Weight.map_apply, T.move_mul]⟩
  divisor := .std n 1
  chow := φ.chow σ
  act := φ.act
  onto := φ.onto
  ae_move := by
    rintro _ ⟨b, r, g, rfl⟩ h
    have move (g) : ∀ᶠ y in (T.vertex b r).mean.ae, φ.pt (T.move g y) = (φ.act g)⁻¹ • φ.pt y := (φ.isMap.move b r g).mono fun _ e => Functions.Point.ext (by simpa)
    rw [Weight.ae_map, eventually_map]
    filter_upwards [move g, move (g * h)] with y a b
    rw [← T.move_mul, b, a, map_mul, mul_inv_rev, mul_smul]; rfl

@[simp] theorem emb_mapped {ι : Type} [Finite ι] (y) (X : Fn.Sub ι) : (φ.mapped σ).emb y (σ.emb X) = (φ.pt y).emb X := by
  refine SitedFieldEmbedding.ext_adjoin (((φ.mapped σ).emb y).after σ.emb fun _ _ X => (𝓜.field_var σ).ge (σ.emb.range_self X)) _ (fun X c => ?_) (fun ⟨⟨F, m⟩, ψ⟩ => ?_)
    (𝓜.field_eq.ge trivial)
  · exact ((φ.mapped σ).emb_const y ((𝓜.hom σ).const c)).trans (𝓜.agree σ _ c)
  · have := (φ.mapped σ).emb_K ((φ.mapped σ).generic y) ⟨F, 𝓜.v.subset m, rfl⟩ ψ
    rwa [𝓜.frame_K σ (𝓜.v.subset m), 𝓜.frame_K σ (𝓜.v.subset m)] at this

end SteinbergForms.Cover.ToModel
