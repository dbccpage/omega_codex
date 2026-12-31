import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.ShearedBoxJets
import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.LowerBounds
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Kernels

noncomputable section

namespace SteinbergRankThree.Lam.Rooted

open GaussianFoundations Maass RankTwoForms Half MeasureTheory Function Finset Filter Topology
open Lam.Lists (boxJet pull isOper_boxJet isOper_pull Interpolates)

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Rooted ι} (L : Label K (ι → Hs) (ι → Γ) (ι → G)) {ψ : ι → Gt → ℝ} {p t w A h : ι → ℝ} {y : Hs}

theorem cell_box (m : y ∈ region Hs 0) (o : ∀ b, 0 < t b) (n : 0 ≤ A) (r : t F.root ≤ A F.root) (l : ∀ b ≠ F.root, A (F.up b) + t b ≤ A b) (s) :
    L.app (F.cell y t) (L.app (boxJet A y) s) = L.app (F.cell y t) s := by
  obtain ⟨𝕜, k⟩ := (Coef.eventually_has y).exists
  have c := (F.isProjection_cell (σ := σ) m o).1
  rw [← Module.End.mul_apply, ← Jets.app_comp c (isOper_boxJet ..), L.app_congr (c.comp (isOper_boxJet ..)) c]
  filter_upwards [scaledExponent_mono r, eventually_all.2 fun b => scaledExponent_add (σ := σ) (n (F.up b)) (o b).le,
    eventually_all.2 fun b => eventually_imp_distrib_left.2 fun n => scaledExponent_mono (σ := σ) (l b n)] with i r e l f h
  refine (onFactors_induction _ (fun _ g => IsFn 𝕜 g ∧ F.cell y t i g = F.cell y t i f) ⟨h.mono bot_le, rfl⟩ fun _ b _ g ⟨h, q⟩ => ?_).2
  have u := (isLinear_taylorAlong (a := b) (isFn_point (P := ι → Hs) k) (expo (A b) i)).isFn h
  rw [← taylorAlong_const, ← q, eq_comm, ← sub_eq_zero]
  exact ⟨u, ((Shear.isLinear_expand (F.isFn_pin k) ..).sub h u).symm.trans ((F.sorted_pin y).expand_eq_zero (F.isFn_pin k)
    (F.flat_of_point (A := fun b => expo (A b) i) k r (fun b n => e b ▸ l b n) h))⟩

theorem cell_pull (m : y ∈ region Hs 0) (o : ∀ b, 0 < t b) {b} (n : b ≠ F.root) {δ : ι → Dˣ} {s}
    (e : L.along b (F.base (unitMat ∘ δ) b) (t b) s = 0) : L.app (F.cell y t) (L.app (pull w δ) s) = 0 := by
  obtain ⟨𝕜, k⟩ := (Coef.eventually_has y).exists
  have c := (F.isProjection_cell (σ := σ) m o).1
  have d := c.comp (isOper_pull w δ)
  have B := F.isFn_base (𝕜 := 𝕜) (unitMat ∘ δ) b
  have a := isOper_taylorAlong (σ := σ) (a := b) (.expo (t b)) B
  have := L.app_congr (d.comp (IsOper.id.sub a)) .zero <| .of_forall fun i f h => by
    replace h : IsFn 𝕜 f := h.mono bot_le
    have u := isLinear_taylorAlong (a := b) B (expo (t b) i)
    have : Shear.Flat 𝕜 (F.base (unitMat ∘ δ)) (fun b => expo (t b) i) [b] (f - _) := .of (.head _) (h.sub (u.isFn h))
      ((taylorAlong_eq_zero (F.free_base n)).1 (by rw [u.sub h (u.isFn h), taylorAlong_taylorAlong (F.free_base n), inf_idem, sub_self]))
    exact (F.sorted_pin y).expand_eq_zero (F.isFn_pin k) <| (this.subst (φ' := F.pin y)
      (.prod fun b _ => (isFn_one.slash _ _).comp (isFn_apply b)) (unitMat ∘ δ) (by simp [base, pin, n, mul_smul])).mono le_rfl (by simp [n])
  rw [Jets.app_comp d (IsOper.id.sub a), Jets.app_comp c (isOper_pull ..)] at this
  erw [Jets.app_sub .id a, Jets.app_zero] at this
  rw [Cuts.along] at e
  simpa [Jets.app_id, e] using LinearMap.congr_fun this s

omit [Fintype ι] in
theorem Bears.packs (e : F.Bears ψ p) {Y W} (d : IsDomain Y) {κ : Type} {δ : κ → ι → Dˣ} {Z}
    (C : Charts W {g | g F.root ∈ Y ∧ ∀ b ≠ F.root, 0 < F.thick ψ g b} δ Z) (k k') (γ : ι → Γ) (m : ∃ g ∈ Z k, γ • g ∈ Z k')
    (V : ∀ b, (δ k b)⁻¹ * (γ b).1⁻¹ * δ k' b ∈ vertexGroup) : k = k' ∧ γ = 1 := by
  obtain ⟨g, m, m'⟩ := m
  have y {k g} (m : g ∈ Z k) := C.union.le (Set.mem_iUnion.2 ⟨k, g, m, rfl⟩)
  set η := fun b => (δ k b)⁻¹ * (γ b).1⁻¹ * δ k' b
  have q (b) : onChart (δ k) g b = toGt (η b) * onChart (δ k') (γ • g) b := by simp [η, onChart, toGt_smul, mul_assoc]
  have z (b) : η b = 1 := by
    refine F.induction b (d.packs (y m').1 (V _) (q _ ▸ (y m).1)) fun b n i => inv_eq_one.1 (by_contra fun o => ?_)
    obtain ⟨z, r⟩ := exists_vertex
    have := (le_add_self.trans le_sup_right).trans (((e b n).1.sparse (onChart (δ k') (γ • g) b)⁻¹ (onChart (δ k') (γ • g) (F.up b))
      (x := (η b)⁻¹) (by simpa [thick, n, q, i] using ((y m).2 b n).ne') (by simpa [thick, n] using ((y m').2 b n).ne') o z).trans (spread_le_height ..))
    grw [mem_region_iff_height.1 ((mem_vertexGroup r).1 (inv_mem (V b))), mem_region_iff_height.1 ((mem_vertexGroup r).1 (one_mem _))] at this
    norm_num at this
  simp only [z, map_one, one_mul] at q
  obtain rfl : k = k' := C.disjoint.eq (Set.not_disjoint_iff.2 ⟨_, ⟨g, m, funext q⟩, Set.mem_image_of_mem _ m'⟩)
  exact ⟨rfl, funext fun b => by simpa [η, mul_assoc, inv_mul_eq_one] using z b⟩

theorem Bears.le_rank (e : F.Bears ψ p) {S} (I : Interpolates σ S w A) (n : ∀ b, 0 < A b) (l : ∀ b ≠ F.root, A (F.up b) + p b ≤ A b) :
    F.lead L ψ * (#S * A F.root ^ 2 / (2 * chi)) ≤ F.rank L ψ w := by
  obtain ⟨Y, d⟩ := exists_isDomain
  obtain ⟨κ, _, δ, Z, x, C, v, i⟩ := e.exists_charts L.isOpen_window L.nonempty d
  choose g mem using C.nonempty
  let t (k) := update (x k) F.root (A F.root)
  have o (k) : ∀ b, 0 < t k b := (forall_update_iff _ fun _ x => 0 < x).2 ⟨n _, v k _ (mem k) ▸ (C.union.le (Set.mem_iUnion.2 ⟨k, _, mem k, rfl⟩)).2⟩
  have f := L.dim_sections_ne_top (.pi fun b => canonical (w b))
  set M := ⨆ b ∈ F.edges, F.ideal L ψ {b} w with m
  let Φ (k : κ × S) := L.only (Z k.1) * L.app (F.cell k.2 (t k.1))
  have P (k : κ × S) := F.isProjection_cell (σ := σ) (I.1 _ k.2.2) (o k.1)
  have c (k s) : Φ k s = _ := Cuts.only_app (Z k.1) (P k).1 s
  rw [rank, ← m, ← rdim_map_mkQ_add_rdim_inf f M, inf_of_le_right (a := L.sections _) (b := M) (iSup₂_le fun _ _ => inf_le_left), add_sub_cancel_right, realModuleDim₂,
    ← ENNReal.ofReal_le_iff_le_toReal (dim_map_ne_top f _)]
  calc _ = dim (.pi .univ fun k => LinearMap.range (Φ k)) := ?_
    _ ≤ dim ((L.sections (.pi fun b => canonical (w b))).map (.pi fun k => Φ k * L.app (pull w (δ k.1)))) := dim_mono fun s r => ?_
    _ ≤ _ := dim_map_le_dim_map fun s _ z => funext fun k => ?_
  · simp only [dim_pi, Φ, L.dim_range (C.measurable _) (P _), Set.inter_eq_left.2 (C.subset _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by have := L.unit_pos; positivity]
    congr 1
    trans #S * (L.unit * A F.root ^ 2 / 2) * ∑ k, volume.real (Z k) * ∏ b ∈ F.edges, x k b ^ 2 / 2
    · have := chi_pos; rw [i, lead, rate_sq]; field_simp
    rw [mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    simp only [sum_const, ← mul_prod_erase _ _ (mem_univ F.root)]
    rw [prod_congr rfl (g := fun b => t k b ^ 2 / 2) (by simp +contextual [t])]
    simp [-prod_div_distrib, t, edges]; ring
  · choose u r using fun k => r k trivial
    obtain ⟨s, m, q⟩ := I.onto L (a := fun _ => A) C.measurable C.subset (fun _ => le_rfl) (e.packs d C) u
    refine ⟨s, m, funext fun k => ?_⟩
    have b := cell_box (F := F) L (I.1 _ k.2.2) (o k.1) (n · |>.le) (by simp [t]) fun b n =>
      (l b n).trans' (by simpa [t, n, ← v _ _ (mem _), thick] using (e b n).2 _)
    simp only [Cuts.only_app _ (isOper_boxJet ..)] at q
    rw [← r, LinearMap.pi_apply, Module.End.mul_apply, c, c, ← b, q, b]
  · refine (iSup₂_le fun b n => inf_le_right.trans (Submodule.span_le.2 fun s a => ?_) : M ≤ LinearMap.ker (Φ k * L.app (pull w (δ k.1))))
      ((Submodule.Quotient.mk_eq_zero _).1 z)
    rw [mem_edges] at n
    rw [prod_singleton] at a
    have := (Cuts.only_app _ (isOper_graph ..) s).symm.trans <| Cuts.mem_graphKer.1
      (Cuts.Le.mem_graphKer a (.pi fun _ => (isMetric_metric _).1) (F.up_ne n) (e b n).1) (δ k.1 b * (δ k.1 (F.up b))⁻¹) (t k.1 b) _ (C.measurable k.1)
        fun g m => by simp [t, n, ← v _ g m, thick, onChart, shift, mul_assoc]
    refine (c ..).trans ?_
    rw [Cuts.only_app _ (isOper_pull ..)]
    exact cell_pull L (I.1 _ k.2.2) (o _) n (by rwa [map_mul, map_inv] at this)

end

variable (K) in
theorem exists_le_rank : ∃ C : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {F : Rooted ι} (L : Label K (ι → Hs) (ι → Γ) (ι → G)) {ψ p} {h : ι → ℝ},
    F.Bears ψ p → 0 ≤ h → (∀ b ≠ F.root, h (F.up b) + p b ≤ h b) → ∀ᶠ w in atTop, F.lead L ψ * (∑ b, w b - C * ∑ b, h b) ^ 2 ≤ F.rank L ψ w := by
  obtain ⟨M, m, I⟩ := Lists.exists_interpolates σ
  refine ⟨2 * M, fun {ι} _ _ F L ψ p h e n l => (eventually_ge_atTop fun _ => 2 * M * ∑ b, (h b + 2) + 1).mono fun w q => ?_⟩
  have c := chi_pos
  refine le_of_tendsto (x := 𝓝[>] 0) (f := fun ε => F.lead L ψ * ((chi - ε) / chi * (∑ b, w b - 2 * M * ∑ b, (h b + 2 * ε)) ^ 2))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp [c.ne']))) ?_
  filter_upwards [Ioo_mem_nhdsGT c, Ioo_mem_nhdsGT one_pos] with ε ⟨o, u⟩ ⟨_, v⟩
  set H := ∑ b, (h b + 2 * ε)
  replace n (b) : 0 ≤ h b := n b
  have k (b) : 0 < h b + 2 * ε := by linarith [n b]
  have s (b) : h b + 2 * ε ≤ H := single_le_sum (fun b _ => (k b).le) (mem_univ b)
  have z := mul_pos m ((k F.root).trans_le (s _))
  replace q (b) : 2 * M * H < w b := (q b).trans_lt' (lt_add_of_le_of_pos (by unfold H; gcongr; linarith) one_pos)
  have W : 0 < ∑ b, w b - 2 * M * H := sub_pos.2 ((q _).trans_le (single_le_sum (fun b _ => by linarith [q b]) (mem_univ F.root)))
  obtain ⟨η, ⟨a, b⟩, S, i, I⟩ := I (chi - ε) ⟨by linarith, by linarith⟩ _ (div_pos o W)
  rw [lt_div_iff₀ W] at b
  replace a := And.intro a (mul_pos a W)
  have r (b) : h F.root ≤ h b := F.induction b le_rfl fun b n i => by linarith [l b n, (e b n).1.nonneg 1, (e b n).2 1]
  refine (e.le_rank L (A := fun b => h b - h F.root + η * (∑ b, w b - 2 * M * H)) (I F.root (k := update (h · + 2 * ε) F.root H) (fun b => by linarith [r b])
    (fun b m => by rw [update_of_ne m]; linarith [n F.root]) ?_ (fun b => ?_) ?_) (fun b => by linarith [r b]) fun b n => by linarith [l b n]).trans_eq' ?_
  · rw [update_self, sum_update_of_notMem (by simp)]; exact sum_le_univ_sum_of_nonneg (k · |>.le)
  · grw [update_le_iff.2 ⟨le_refl H, fun b _ => s b⟩ b]; linarith [q b]
  · rw [sub_self, zero_add, sum_sub_distrib, ← mul_sum, sum_update_of_mem (mem_univ _), mul_le_mul_iff_right₀ a.1]
    linarith [mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg (s := univ \ {F.root}) (k · |>.le)) m.le]
  · rw [sub_self, zero_add, mul_pow, ← mul_assoc (#S : ℝ), i]; ring

end SteinbergRankThree.Lam.Rooted
