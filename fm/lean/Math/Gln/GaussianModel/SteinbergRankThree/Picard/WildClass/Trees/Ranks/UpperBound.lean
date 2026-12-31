import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.JetDimension
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.Main

noncomputable section

namespace SteinbergRankThree.Lam.Rooted

open GaussianFoundations Maass RankTwoForms Half MeasureTheory Finset Filter Topology Function Shear

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [DecidableEq ι] (F : Rooted ι)

def forest : Forest ι where
  up b := if b = F.root then .inr (1, Leaf.nonempty.some) else .inl (F.up b)
  depth := F.depth
  depth_lt {_ b} := by have := F.depth_lt (b := b); grind

theorem up_forest {b} (n : b ≠ F.root) : F.forest.up b = .inl (F.up b) := ite_eq_right n

def path (δ : ι → Dˣ) (b : ι) : Dˣ := if n : b = F.root then 1 else δ b * path δ (F.up b)
termination_by F.depth b
decreasing_by exact F.depth_lt n

variable [Fintype ι] {L : Label K (ι → Hs) (ι → Γ) (ι → G)} {w p : ι → ℝ} {ψ : ι → Gt → ℝ} {ε : ℝ}

theorem locally {s} (h : s ∈ F.ker L w ψ) : F.forest.Locally L.toCuts (fun b : {b // b ≠ F.root} => Pi.single b.1 (ψ b)) s := .of_single fun S δ β Z m a l => by
  have e {b} (n : b ≠ F.root) : F.path δ b = δ b * F.path δ (F.up b) := by rw [path, dite_eq_right n]
  let t := update β F.root 0
  let k := unitMat ∘ F.path δ
  have z : L.app (F.jets w (F.path δ) t) (L.only Z s) = 0 := by
    simp only [ker, Submodule.mem_iInf] at h
    refine (Cuts.only_app _ (F.isOper_jets ..) s).symm.trans (h _ t Z ⟨m, fun g z => ⟨fun b n => by simpa [t, n] using (a ⟨b, n⟩).2,
      update_le_iff.2 ⟨by simp [thick], fun b n => ?_⟩⟩⟩)
    simpa [thick, onChart, e n, n, Forest.addr, F.up_forest n, shift, mul_assoc] using l g z ⟨b, n⟩
  let A (l) (i : σ) (f) := Upper.pull (fun b => expo (w b) i) k⁻¹ (expand (F.base 1) (fun b => expo (t b) i) l (Upper.pull (fun b => expo (w b) i) k f))
  have o (l) : IsOper (A l) := (Upper.isOper_pull w _).comp ((F.isOper_poly t l).comp (Upper.isOper_pull w k))
  suffices ∀ l, (∀ b ∈ l, b ≠ F.root) → L.only Z s - L.app (A l) (L.only Z s) ∈ L.missing (fun v _ => F.forest.dist v (δ v)) S β by
    have e := L.app_comp (Upper.isOper_pull w k⁻¹) (F.isOper_jets w (F.path δ) t)
    simpa [(rfl : L.app (A F.order) = _).trans e, z] using this F.order (by simp)
  intro l r
  induction l using List.reverseRecOn with
  | nil => simp [show A [] = fun _ f => f by simp [A, Upper.pull_pull], Jets.app_id]
  | append_singleton l b i =>
    have n := r b (by simp)
    have G : IsGraph ⊥ b (F.base k b) := ⟨F.isFn_base k b, F.free_base n⟩
    have d := (o l).sub (o (l ++ [b]))
    have c := isOper_taylorAlong (σ := σ) (.expo (t b)) G.1 (a := b)
    have q := (L.app_congr (c.comp d) .zero (.of_forall fun i f h => Flat.along (a := fun b => expo (t b) i) (by
      simpa only [Pi.sub_apply, mul_sub, A, Upper.pull] using (flat_step (l := l) (a := fun b => expo (t b) i) (F.isFn_base 1) (F.free_base n)
        (Upper.isFn_pull h (fun b => expo (w b) i) k)).subst (φ' := F.base k) (Upper.isFn_fac (fun b => expo (w b) i) k⁻¹) k⁻¹ (by simp [base, mul_smul])) G)).trans
          Jets.app_zero
    rw [Jets.app_comp c d] at q
    have v := Cuts.vanishes_sub_along (Cuts.only_univ_only m (L.app (fun i f z => A l i f z - A (l ++ [b]) i f z) s)) G.1 b (t b)
    rw [Cuts.only_app _ d, Cuts.along, ← Module.End.mul_apply (L.app fun _ => taylorAlong _ _ _), q, LinearMap.zero_apply, sub_zero] at v
    erw [Jets.app_sub (o _) (o _)] at v
    rw [← sub_add_sub_cancel _ (L.app (A l) (L.only Z s))]
    exact add_mem (i (by grind)) (Cuts.Vanishes.mem (a ⟨b, n⟩).1 (by unfold Forest.dist; simpa [Forest.base, F.up_forest n, base, k, e n, t, n] using v))

theorem dim_ker_le (h : ∀ b, IsEdge (ψ b) ∧ ∀ u, ψ b u ≤ p b) (l : ∀ b, graphCostWidth * F.forest.load p b < w b) (e : 0 < ε) :
    letI A := L.sections (.pi fun b => canonical (w b))
    dim (A ⊓ F.ker L w ψ) ≤ dim (⨆ b ∈ F.edges, A ⊓ F.forest.ker L.toCuts b (ψ b · - ε)) := by
  obtain o | o := isEmpty_or_nonempty {b // b ≠ F.root}
  · refine dim_mono fun s m => ?_
    have := F.locally m.2 ∅ 1 0 .univ .univ (by simp) fun _ _ => o.elim
    simp only [Cuts.missing, subset_empty, exists_eq_left, Finset.not_nonempty_empty, false_and, (Label.mem_sections.1 m.1).1] at this
    simp [show s = 0 by simpa using this]
  have _ (b) := (h b).1.finite.fintype
  let C : F.forest.Classes (Σ b, Set.range (ψ b)) :=
    { U b := support (ψ b), m := 1, tip := (·.1), set n := support (ψ n.1) ∩ ψ n.1 ⁻¹' {n.2.1}, subset _ _ := And.left
      bears b := Forest.bears_of_sparse _ (measurableSet_support (h b).1.measurable) (h b).1.compact (h b).1.sparse b
      measurable n := (measurableSet_support (h _).1.measurable).inter ((h _).1.measurable (.singleton _))
      eq := by rintro ⟨v, a⟩ ⟨_, b⟩ u (rfl : v = _) x y; congr; exact Subtype.ext (x.2.symm.trans y.2) }
  have z (b) := ((h b).1.nonneg 1).trans ((h b).2 1)
  have W : IsMetric (piWeight fun b => metric (σ := σ) (w b)) := .pi fun _ => isMetric_metric _
  refine ((C.room (σ := σ) (W := w) z (by simpa [C] using l)).dim_le (c := fun (k : {b // b ≠ F.root}) n => if n.1 = k.1 then n.2.1 else 0) W
    (.pi fun _ => keeps_metric _) (L.dim_sections_ne_top _) ?_ ?_ inf_le_left (fun s m => C.locally ?_ (Label.mem_sections.1 m.1).1 (F.locally m.2)) e).trans
      (dim_mono (iSup_le fun b => le_iSup₂_of_le b.1 (by simpa using b.2) (le_inf inf_le_left fun s a => Forest.mem_ker.2 fun δ t Z m l => ?_)))
  iterate 2 · rintro k ⟨b, _, u, rfl⟩; have := (h b).1.nonneg u; have := (h b).2 u; simp only [C, Pi.zero_apply]; grind
  · rintro k ⟨b, x⟩ u m; by_cases e : b = k <;> simp [C, ← show ψ b u = x from m.2, e]
  obtain ⟨-, c, a⟩ := (Label.mem_T (W.1.mul (Crossing.isWeight_weight ..))).1 a
  refine Cuts.Vanishes.along_eq_zero ⟨_, (IsMetric.size c).1.mul W.1, a.only m fun _ => ?_⟩ (F.forest.exists_isGraph b δ).choose_spec
  filter_upwards [eventually_all.2 fun a : Set.range (ψ b) => eventually_imp_distrib_left.2 (scaledExponent_mono (σ := σ) (s := t) (t := a - ε))] with i x g o z _
  rw [← mul_assoc]; gcongr
  obtain q | q := le_or_gt t 0
  · rw [exponent_eq_zero_of_nonpos q, pow_zero]; exact prod_le_one fun _ _ => pow_le_one' (Crossing.le_one ..) _
  specialize l g o.1
  refine (prod_le_prod_of_subset_of_le_one (subset_univ {⟨b, _, F.forest.addr b δ g, rfl⟩}) fun _ _ _ => pow_le_one' (Crossing.le_one ..) _).trans ?_
  simp only [prod_singleton, ↓reduceIte]
  grw [pow_le_pow_right_of_le_one' (Crossing.le_one ..) (x ⟨_, _, rfl⟩ l), Crossing.le _ _ δ]
  simp [Forest.Classes.θ, Forest.dist, C, show ψ b (F.forest.addr b δ g) ≠ 0 by linarith]

theorem _root_.SteinbergRankThree.Lam.IsEdge.thicken {ψ : Gt → ℝ} (h : IsEdge ψ) (e : 0 ≤ ε) : IsEdge fun u => if ψ u = 0 then 0 else ψ u + ε :=
  have s : support (fun u => if ψ u = 0 then 0 else ψ u + ε) ⊆ support ψ := by simp +contextual
  { measurable := .ite (h.measurable (.singleton 0)) measurable_const (h.measurable.add_const ε)
    nonneg u := by have := h.nonneg u; positivity
    finite := (h.finite.image fun x => if x = 0 then 0 else x + ε).subset (Set.range_subset_iff.2 fun u => ⟨_, ⟨u, rfl⟩, rfl⟩)
    compact := h.compact.mono s
    sparse := h.sparse.mono le_rfl s }

variable (K)

theorem exists_rank_le : ∃ C : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {F : Rooted ι} (L : Label K (ι → Hs) (ι → Γ) (ι → G)) {ψ p},
    F.Bears ψ p → ∀ᶠ w in atTop, F.rank L ψ w ≤ F.lead L ψ * (∑ b, w b + C * ∑ b ∈ F.edges, p b) ^ 2 := by
  refine ⟨cost, fun {ι} _ _ F L ψ p h => ?_⟩
  have big (x : ι → ℝ) : ∀ᶠ w : ι → ℝ in atTop, ∀ b, x b < w b := (eventually_ge_atTop (x + 1)).mono fun _ l b => (lt_add_one _).trans_le (l b)
  filter_upwards [big 0, big (graphCostWidth * F.forest.load (|p ·| + 1) ·), (eventually_all.2 fun b => eventually_ge_atTop
    (Pi.single (F.up b) (graphCostWidth * p b) + Pi.single b (graphCostWidth * p b) : ι → ℝ))] with w q l n
  let φ (ε : ℝ) (b u) := if b = F.root ∨ ψ b u = 0 then 0 else ψ b u + ε
  have lim : Tendsto (fun ε => F.lead L (φ ε)) (𝓝[>] 0) (𝓝 (F.lead L ψ)) := .const_mul _ <| tendsto_finsetProd _ fun b m => by
    have k := (h b (F.mem_edges.1 m)).1
    simp only [φ, F.mem_edges.1 m, false_or]
    refine tendsto_integral_filter_of_dominated_convergence _ (eventually_nhdsWithin_of_forall fun ε e => (k.thicken (le_of_lt e)).integrable_sq.1)
      (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun ε ⟨_, _⟩ => .of_forall fun u => ?_) (k.thicken zero_le_one).integrable_sq
      (.of_forall fun u => tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by split_ifs <;> fun_prop) _ _ (by grind)))
    have := k.nonneg u; rw [Real.norm_of_nonneg (sq_nonneg _)]; split_ifs <;> gcongr
  have := chi_pos
  refine ge_of_tendsto (lim.mul (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp [this.ne'])
    (f := fun ε => ((chi + ε) * (∑ b, w b + cost * (∑ b ∈ F.edges, (p b + ε) + ε)) ^ 2 + ε) / chi)))) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε ⟨e, o⟩
  have k : F.Bears (φ ε) (p · + ε) := fun b n => by
    simp only [φ, n, false_or]
    exact ⟨(h b n).1.thicken e.le, fun u => by split_ifs <;> linarith [(h b n).2 u]⟩
  have a := ENNReal.toReal_le_of_le_ofReal (by have := F.lead_nonneg L (ψ := φ ε); positivity)
    (F.dim_jets_le L (.pi fun b => keeps_metric (w b)) q k (lt_add_of_pos_right _ e) e)
  have t := L.dim_sections_ne_top (.pi fun b => canonical (w b))
  have b := ENNReal.toReal_mono (dim_ne_top_of_le t (iSup₂_le (f := fun b (_ : b ∈ F.edges) => F.ideal L ψ {b} w) fun _ _ => inf_le_left)) <|
    (F.dim_ker_le (L := L) (ψ := φ ε) (fun b => ?_) l e).trans (dim_mono (iSup₂_mono fun b m => ?_))
  · have := rdim_map_mkQ_add_rdim_inf t (F.ker L w (φ ε)); simp only [rank, realModuleDim₂] at *; linarith
  · obtain rfl | n := eq_or_ne b F.root
    · simp only [φ, true_or, ↓reduceIte]
      exact ⟨⟨{ nonneg := by simp, measurable := by simp, finite := by simp, compact := .zero }, by simp [Sparse]⟩, fun _ => by positivity⟩
    · exact ⟨(k b n).1, fun u => by linarith [(k b n).2 u, le_abs_self (p b)]⟩
  rw [mem_edges] at m
  rw [ideal, prod_singleton]
  refine le_trans (inf_le_inf_left _ ((Forest.ker_anti fun u => by by_cases z : ψ b u = 0 <;> simp [φ, m, z]).trans (Forest.ker_inl (F.up_forest m) (ψ b)).le))
    (L.T_graphWeight (.pi fun _ => isMetric_metric _) (.pi fun _ => keeps_metric _) (F.up_ne m) (h b m).1 (((h b m).1.needs (h b m).2 _ _).mono (n b)).isNef).ge

end SteinbergRankThree.Lam.Rooted
