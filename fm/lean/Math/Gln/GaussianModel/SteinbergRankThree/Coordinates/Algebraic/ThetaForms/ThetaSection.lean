import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThetaForms.PoincareSeries
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThetaForms.NestedKernels
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThetaForms.Profile
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Frame

namespace SteinbergRankThree.Coordinates.Theta.Forms
open Filter Topology GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Half Lam MeasureTheory
open scoped Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V V' N : Set G} {δ η k w₀ w : ℝ} {z₀ : Hs} {P : Shape V δ}
  {M : Lam.Label K AffineLeaf Aff AffineTransversal} {T : Frame K 𝔾 Lam.Point}

structure Form (T : Frame K 𝔾 Lam.Point) (M : Cuts K AffineLeaf AffineTransversal) (𝒰 : M.Sub) (P : Shape V δ) (N : Set G) (z₀ : Hs) (η : ℝ) (A A' : Addr → ℝ) where
  code : 𝒰 →ₗ[(Bop K)ᵐᵒᵖ] Bop K
  const : K.Sub Unit
  on_const : On T.sitesᶜ const
  rk_le : T.unit * (η • P.α).area * rk const ≤ (1 + δ) * (cellUnit M P.Z₁ η * Coordinates.mass A)
  range_le (t) : (Bop.val (code t)).range ≤ T.space ⊓ const
  sites_subset : T.sites ⊆ M.sites
  code_left {y} {t t' : 𝒰} : Avoids M y → t' = M.left y t → code t' = y * code t
  mem_into {g z} {t : 𝒰} : g ∈ N → t.1 ∈ cell M (g • P.Z₂) z η A → t ∈ into code (T.K (place g z) (η • P.α))
  mem_cell {t : 𝒰} : t ∈ into code (T.K (point z₀) (η • P.α)) → t.1 ∈ cell M P.Z₁ z₀ η A'

theorem code_left {L : Lam.Label K Hs Γ G} {j} (T : L.Source j) {y : Bop K} (o : y.On T.sitesᶜ) (s) : T.code (L.left y s) = y * T.code s := by
  simp only [T.code_apply, Finset.mul_sum, (Jets.Off.of_on o (disjoint_compl_left.mono_right T.chart_subset)).left_apply,
    (o.commute (T.on_inv _) disjoint_compl_left).left_comm]

theorem nonempty_form {F : Framing K} {A A' θ} (S : Slice F.label.toCuts M F.source.sites P.Z₀ P.Z₁ A A' w₀ k) (h : Isolates (σ := σ) θ z₀ V' k F.w)
    (v : V ⊆ V') (p : 0 < η) (l : η ≤ k) (a : Measurable A) (o : F.source.sites ⊆ M.sites) (n : N * V ⊆ F.label.window)
    (n' : (N * V) ×ˢ {u | 0 < A (-u)} ⊆ M.window) (w) : Nonempty (Form F.frame M.toCuts (thetas M w₀ w) P N z₀ η A A') := by
  have m₀ := P.compact₀.measurableSet
  have d (t : thetas M w₀ w) := h.decays_mul (S.grows t.2) m₀ (S.only_map t)
  obtain ⟨Φ, e⟩ : ∃ Φ : thetas M w₀ w →ₗ[(Bop K)ᵐᵒᵖ] F.label.Fun, ∀ t, Φ t = F.label.series (canonical F.w) (F.label.mul θ (S.map t)) :=
    ⟨⟨⟨fun t => F.label.series (canonical F.w) (F.label.mul θ (S.map t)), fun s t => by
      simp only [Submodule.coe_add, map_add, (d s).series_add (d t)]⟩, fun c t => by
        simp only [Submodule.coe_smul, LinearMap.map_smul, (d t).series_smul, RingHom.id_apply]⟩, fun _ => rfl⟩
  have sec (t) : Φ t ∈ F.label.sections (canonical F.w) := e t ▸ Label.series_mem _
  have left {y : Bop K} (o : y.On F.source.sitesᶜ) {t t' : thetas M w₀ w} (q : S.map t' = F.label.left y (S.map t)) :
      F.source.code (Φ t') = y * F.source.code (Φ t) := by
    rw [e, e, q, left_series (o.mono (Set.compl_subset_compl.2 (Set.union_subset F.source.label_subset F.source.chart_subset))) h.isMult (d t),
      code_left _ o]
  have mem {t x ψ} : t ∈ into (F.source.code ∘ₗ Φ) (F.frame.K x ψ) ↔ Φ t ∈ F.label.cellKer x ψ :=
    mem_into.trans (F.source.mem_iff (Cuts.full_cellKer ..) (sec t)).symm
  refine ⟨F.source.code ∘ₗ Φ, (Bop.val S.const).range, (On _).map ((On _).inf ((On _).comap (On _).top) S.on_const), ?_, fun t => le_inf ?_ ?_,
    o, fun y q => ?_, fun {g z t} x c => mem.2 ?_, fun {t} c => ?_⟩
  · have := F.label.unit_pos
    have := S.const.rank_nonneg
    have : 0 ≤ 1 + δ := nonneg_of_mul_nonneg_left (P.near.trans' measureReal_nonneg) P.pos₁
    calc _ = haarRatio * P.α.area * (η ^ 2 / 2 * F.label.unit * S.const.rank) := by simp [Cuts.cellUnit, p.le, Bop.rank]; ring
      _ ≤ (1 + δ) * (η ^ 2 / 2) * (F.label.unit * volume.real P.Z₀ * S.const.rank) := by grw [P.area_le]; apply le_of_eq; ring
      _ ≤ _ := by grw [S.rank_le, cellUnit]; apply le_of_eq; ring
  · exact ((F.source.mem_iff .top (sec t)).1 trivial).trans (F.source.sub_le _)
  · rw [LinearMap.comp_apply, left S.on_const (S.const_map t).symm, Bop.range_mul]; exact Lin.Map.image_mono _ le_top
  · exact left (Bop.On.mono y (Set.compl_subset_compl.2 (o.trans Set.subset_union_left))) (by rw [q, S.map_left y])
  · have m := (P.isOpen.smul g).measurableSet
    have m₂ := (P.isOpen₂.smul g).measurableSet
    refine Cuts.cellKer_anti (fun u => ?_) ((F.label.mem_cellKer_indicator (t := η) (u := G.toGt g) (z := z) (sec t) (by simp [place]) m
      (((Set.smul_set_mono P.le).trans (Set.smul_set_subset_mul x)).trans n)).2 ?_)
    · by_cases q : u ∈ tsupport P.α
      · obtain ⟨b, i, rfl⟩ := P.support_le q
        rw [Set.indicator_of_mem (by exact ⟨_, Set.smul_mem_smul_set i, by simp [onLeaf]⟩)]; simpa [p.le, p] using P.le_one _
      · simpa [image_eq_zero_of_notMem_tsupport q] using Set.indicator_nonneg (fun _ _ => p.le) u
    rw [e]
    refine jetsOn_series m m₀ h.isMult (S.only_map t) (d t) fun γ b i ⟨b', j, q⟩ => S.eq_zero ?_
    refine cell_anti P.compact₁.measurableSet (F.label.measurable_smul m₂ γ⁻¹) a a (fun y r => ?_) le_rfl (fun _ => le_max_left ..)
      (mem_cell_smul (thetas_le t.2) m₂ a ((Set.prod_mono_left ((Set.smul_set_mono P.le₂).trans (Set.smul_set_subset_mul x))).trans n') c γ⁻¹)
    refine Set.mem_inv_smul_set_iff.2 ⟨_, P.mul_le (Set.mul_mem_mul (Set.div_mem_div j i) r), ?_⟩
    simp [div_eq_mul_inv, ← mul_assoc, show g * b' = Γ.toG γ * b from q, Γ.smul_G]
  exact S.mem_cell (h.jets_eq_zero m₀ (P.div_le.trans v) l (S.only_map t) (d t)
    (e t ▸ Cuts.mem_cellKer.1 (mem.1 c) 1 z₀ (one_smul ..) η _ m₀ fun g x => by simp [P.eq_one g x]))

theorem cellUnit_smul (M : Cuts K AffineLeaf AffineTransversal) (g : G) (Z η) : cellUnit M (g • Z) η = cellUnit M Z η := by simp [cellUnit, Measure.real]

namespace Form
variable {A A' : Addr → ℝ} {𝒯 𝒰 : M.Sub} (Φ : Form T M.toCuts 𝒰 P N z₀ η A A')

noncomputable def rankAt (x : Lam.Point) : ℝ := exc (opSpan Φ.code.range) (T.K x (η • P.α))

theorem le_rankAt (l : 𝒯 ≤ 𝒰) : conditions M.toCuts P.Z₁ z₀ η 𝒯 (fun _ : Unit => A') (fun _ => ⊥) ≤ Φ.rankAt (point z₀) := by
  refine ENNReal.toReal_le_of_le_ofReal (exc_nonneg ..) ?_
  rw [rankAt, ofReal_excess_opSpan, ← dim_quot_subtype l, iInf_const]
  refine (dim_mono (Submodule.map_mono le_top)).trans (dim_quot_anti _ ?_)
  exact fun _ m => Submodule.mem_comap.2 (Submodule.mem_sup_left (Φ.mem_cell m))

theorem rankAt_le (x) : Φ.rankAt x ≤ T.unit * (η • P.α).area * rk Φ.const := by
  have a : opSpan Φ.code.range ≤ T.space ⊓ Φ.const := opSpan_le_iff.2 fun _ ⟨t, e⟩ => e ▸ Φ.range_le t
  have b : exc T.space (T.K x (η • P.α)) ≤ T.unit * (η • P.α).area := by
    simpa only [T.K_zero, Divisor.area_zero, sub_zero] using T.exc_le x (zero_le (a := η • P.α))
  have := rk_nonneg Φ.const
  grw [rankAt, a, ← b, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, (On.indep T.on_space Φ.on_const disjoint_compl_right).rk_inf,
    (On.indep ((On _).inf T.on_space (T.on_K ..)) Φ.on_const disjoint_compl_right).rk_inf, sub_mul]

end Form

theorem abs_excess_sub_conditions_le {J : Type} [Fintype J] {A A' : J → Addr → ℝ} {𝒯 g} {Y : J → K.Sub Unit}
    (Φ : ∀ a, Form T M.toCuts (thetas M w₀ w) P N z₀ η (A a) (A' a)) (t : ∀ a, IsRough (A a)) (l : 𝒯 ≤ thetas M w₀ w) (m : g ∈ N) (z)
    (o : ∀ a, On (M.sites ∪ M.chart.sites)ᶜ (Y a)) :
    |exc (joint (Φ · |>.code) (𝒯.comap (Submodule.subtype _))) (pi fun a => T.K (place g z) (η • P.α) ⊔ Y a) - conditions M.toCuts (g • P.Z₂) z η 𝒯 A Y| ≤
      ∑ a, (cellUnit M.toCuts P.Z₂ η * Coordinates.mass (A a) - (Φ a).rankAt (place g z)) := by
  choose y v e _ k using fun a => exists_avoids (o a)
  obtain rfl := funext k
  simp only [conditions, realModuleDim₂, ← dim_quot_subtype l]
  let f a := (M.left (y a)).restrict (p := thetas M w₀ w) fun _ => (v a).left_mem_thetas
  rw [Submodule.comap_iInf, iInf_congr fun a => congrArg (Submodule.comap _) ((v a).cell_sup_valued (e a))]
  refine abs_excess_joint_sub_realDim_le (y := f) (B := fun a => (cell M.toCuts (g • P.Z₂) z η (A a)).comap (Submodule.subtype _)) (fun a => ?_)
    (fun a _ => (Φ a).mem_into m) (fun _ => mul_nonneg cellUnit_nonneg (Coordinates.mass_nonneg _)) (fun a => ?_) _
  · ext t
    rw [Submodule.mem_comap, mem_into, mem_into, (Φ a).code_left (t := t) (t' := f a t) (v a) rfl]
    exact range_le_sup_ker (T.on_K ..) (Bop.On.mono (v a) (Set.compl_subset_compl.2 ((Φ a).sites_subset.trans Set.subset_union_left))) (e a)
  rw [dim_quot_comap, ← cellUnit_smul _ g]
  exact dim_quot_cell_le (P.isOpen₂.smul g).measurableSet (by simpa using P.finite₂) (t a) _

end SteinbergRankThree.Coordinates.Theta.Forms
