import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.Frames
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Tree
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.UpperBound

namespace SteinbergRankThree.Lam

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Half Filter Topology Finset Forests

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

namespace Rooted

variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Rooted ι) (T : DisjointFramings K ι) {φ : ι → Profile 𝔾}

theorem excess_diagonals_le_rdim {ψ : ι → Gt → ℝ} {p : ι → ℝ} {ε : ℝ} (h : ∀ b, IsEdge (ψ b) ∧ ∀ u, ψ b u ≤ p b) (w : ∀ b, graphCostWidth * F.forest.load p b < (T b).w)
    (e : 0 < ε) (l : ∀ b u, 0 < φ b u → φ b u ≤ ψ b u - ε) : exc T.source.space (⨆ b ∈ F.edges, (T (F.up b)).frame.D (T b).frame (φ b)) ≤
      realModuleDim₂ ((T.label.sections T.cocycle).map (F.ker T.label (fun b => (T b).w) ψ).mkQ) := by
  set M := ⨆ b ∈ F.edges, T.label.sections T.cocycle ⊓ F.forest.ker T.label.toCuts b (ψ b · - ε) with m
  have k : dim (T.label.sections T.cocycle ⊓ F.ker T.label (fun b => (T b).w) ψ) ≤ dim M := F.dim_ker_le h w e
  have s : M ≤ T.label.sections T.cocycle := iSup₂_le fun _ _ => inf_le_left
  refine (excess_mono₃ T.source.sub_top.ge (?_ : T.source.sub M ≤ _)).trans ?_
  · rw [m, iSup_subtype', iSup_subtype', T.source.sub_iSup fun _ => inf_le_left]
    refine iSup_mono fun ⟨b, n⟩ => ?_
    have n := F.mem_edges.1 n
    exact (T.source.sub_mono (inf_le_of_right_le <| (Forest.ker_anti fun u => le_max_iff.2 ((lt_or_ge 0 _).imp_left (l b u))).trans (Forest.ker_inl (F.up_forest n) (φ b)).le)).trans
      ((T.sub_graphKer_le_D (F.up_ne n) _).trans inf_le_right)
  have t : dim (T.label.sections T.cocycle) ≠ ⊤ := T.label.dim_sections_ne_top _
  have a := rdim_map_mkQ_add_rdim_inf t M
  replace k : realModuleDim₂ _ ≤ realModuleDim₂ M := ENNReal.toReal_mono (dim_ne_top_of_le t s) k
  rw [inf_of_le_right s] at a
  rw [T.source.excess_sub_eq_realModuleDim, inf_top_eq]; linarith [rdim_map_mkQ_add_rdim_inf t (F.ker T.label (fun b => (T b).w) ψ)]

theorem excess_diagonal_le₄ (s : ∀ b, Sparse graphSpread (Function.support (φ b))) (w : ∀ b, graphCostWidth * F.forest.load (fun b => (φ b).peak) b < (T b).w) :
    exc T.source.space (⨆ b ∈ F.edges, (T (F.up b)).frame.D (T b).frame (φ b)) ≤
      (∏ b, (T b).label.cellUnit) * ((rate * ∑ b, (T b).w + rate * cost * ∑ b ∈ F.edges, (φ b).peak) ^ 2 * ∏ b ∈ F.edges, (φ b).area) := by
  have c := chi_pos
  let p (ε : ℝ) (b) := (1 + ε) * ((φ b).peak + ε)
  have lim {f : ℝ → ℝ} (h : Continuous f) := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))
  have i (b) : Tendsto (fun ε => ∫ u, ((1 + ε) * above ε (φ b) u) ^ 2) (𝓝[>] 0) (𝓝 (φ b).area) := by
    simpa [mul_pow, MeasureTheory.integral_const_mul] using ((lim (continuous_const_add 1)).pow 2).mul (tendsto_above (φ b))
  have j : Tendsto (fun ε => F.lead T.label fun b => (1 + ε) • above ε (φ b)) (𝓝[>] 0) _ := (tendsto_finsetProd _ fun b _ => i b).const_mul _
  refine (ge_of_tendsto (j.mul (lim (f := fun ε => ((chi + ε) * (∑ b, (T b).w + cost * (∑ b ∈ F.edges, p ε b + ε)) ^ 2 + ε) / chi) (by fun_prop))) ?_).trans_eq ?_
  swap
  · simp only [p, add_zero, one_mul, Cuts.cellUnit, mul_div_assoc, prod_mul_distrib, prod_const, card_univ]
    rw [show T.label.unit = ∏ b, (T b).label.unit from rfl]; field_simp
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun b =>
    (lim (f := fun ε => graphCostWidth * F.forest.load (p ε) b) (by unfold Forest.load; fun_prop)).eventually_lt_const (u := (T b).w) (by simpa [p] using w b)] with ε e w
  replace e : 0 < ε := e
  have h (b) : IsEdge ((1 + ε) • above ε (φ b)) ∧ ∀ u, (1 + ε) * above ε (φ b) u ≤ p ε b :=
    ⟨⟨(isSimple_above e (φ b)).smul (by positivity), (s b).mono le_rfl fun _ z => support_above (right_ne_zero_of_mul z)⟩,
      fun u => mul_le_mul_of_nonneg_left ((above_lt_add e (φ b) u).le.trans (add_le_add ((φ b).le_peak u) le_rfl)) (by positivity)⟩
  refine (F.excess_diagonals_le_rdim T h w (mul_pos e e) fun b u p => ?_).trans (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (F.lead_nonneg _) (by positivity))
    (F.dim_jets_le T.label (.pi fun b => keeps_metric (T b).w) (fun b => (T b).pos) (fun b _ => h b) (lt_add_of_pos_right _ e) e))
  have : ε ≤ above ε (φ b) u := le_mul_of_one_le_right e.le (Nat.one_le_cast.2 (Nat.ceil_pos.2 (div_pos p e)))
  simp only [Pi.smul_apply, smul_eq_mul]; nlinarith [le_above e (φ b) u]

end Rooted

variable (K)

theorem eventually_trees : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, (Frames.mk (frames K) b V).Trees := by
  classical
  filter_upwards [eventually_sparse graphSpread] with V sp
  filter_upwards [eventually_bound (K := K), eventually_ge_atTop (rate * Rooted.cost)] with b wide c ι _ T up ψ ⟨mem, d, ⟨depth, lt⟩, small, w⟩
  choose T' g e using mem
  obtain rfl := funext e
  let T : DisjointFramings K (Option ι) := ⟨T', d⟩
  let F : Rooted (Option ι) := ⟨none, (·.bind up), (·.elim 0 (depth · + 1)), by
    rintro (_ | i) n; exact (n rfl).elim
    cases e : up i <;> simp [e, lt]⟩
  have u : F.edges = univ.map .some := by ext (_ | _) <;> simp [F]
  refine (excess_mono₃ ?_ (iSup₂_le ?_)).trans ((F.excess_diagonal_le₄ T (φ := (·.elim 0 fun i => move (g (up i)) (g (some i)) (ψ i))) ?_
    fun v => (wide (T' v) (le_of_eq_of_le ?_ (w v))).trans (half_lt_self (T' v).pos)).trans ?_)
  · rw [T.space_eq]; exact le_iInf fun v => inf_le (mem_univ v)
  · simp only [u, forall_mem_map]; exact fun i m => le_sup_of_le m (D_move ..).ge
  · rintro (_ | i); exact sp.mono le_rfl fun _ n => (n rfl).elim
    obtain ⟨x, y, s⟩ := small i
    exact sparse_move (sp.translate x y) s _ _
  · cases v <;> simp [Forest.load, Rooted.forest, F, sum_filter, Fintype.sum_option]
  simp only [u, sum_map, Finset.prod_map, Function.Embedding.some_apply, Option.elim, T, peak_move, Frame.translate_unit, Frame.translate_width,
    Framing.frame_unit, Framing.frame_width, ← mul_sum]
  have := rate_pos; have := sum_nonneg (s := univ) fun v _ => (T' v).pos.le; have := sum_nonneg (s := univ) fun i _ => (ψ i).peak_nonneg
  have := prod_nonneg (s := univ) fun v _ => (T' v).label.cellUnit_pos.le; have := prod_nonneg (s := univ) fun i _ => (ψ i).area_nonneg
  simp only [show ∀ (G : HaarGroup) (g h : G) ψ, (move g h ψ).area = ψ.area by simp [move]]
  gcongr

theorem eventually_remainders : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, (Frames.mk (frames K) b V).Remainders :=
  have : Nonempty Point := ⟨point Leaf.nonempty.some⟩
  (eventually_monomials K).mono fun _ h => h.mono fun _ h => h.remainders

end SteinbergRankThree.Lam
