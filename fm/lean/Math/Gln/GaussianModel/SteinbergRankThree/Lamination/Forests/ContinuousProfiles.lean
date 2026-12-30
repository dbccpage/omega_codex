import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Finset Function Filter Topology

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V κ : Type} [Fintype V] [DecidableEq V] {ε : ℝ}

namespace Forest

variable (F : Forest V) (T : DisjointFramings K V)

def edge (v : V) (ψ : Profile 𝔾) : K.Sub Unit :=
  T.source.space ⊓ (F.up v).elim (fun u => (T u).frame.D (T v).frame ψ) fun x => (T v).frame.K (place x.1 x.2) ψ

theorem sub_ker_inr {v x} (e : F.up v = .inr x) (ψ : Profile 𝔾) : T.source.sub (F.ker T.label.toCuts v ψ) = F.edge T v ψ := by
  rw [ker_inr e ψ.continuous.measurable, T.sub_boxKer (by simp)]; simp [edge, e]

theorem sub_ker_le (v) (ψ : Profile 𝔾) : T.source.sub (F.ker T.label.toCuts v ψ) ≤ F.edge T v ψ := by
  rcases e : F.up v with u | x
  · rw [ker_inl e, edge, e]; exact T.sub_graphKer_le_D (ne_of_apply_ne _ (F.depth_lt e).ne) ψ
  · rw [F.sub_ker_inr T e]

theorem edge_le (p : 0 < ε) (v ψ) : F.edge T v ψ ≤ T.source.sub (F.ker T.label.toCuts v (ψ.lower ε)) := by
  rcases e : F.up v with u | x
  · rw [ker_inl e, edge, e]; exact T.D_le_sub_graphKer (ne_of_apply_ne _ (F.depth_lt e).ne) ψ p
  · rw [F.sub_ker_inr T e, edge, edge, e]; exact inf_le_inf_left _ (Frame.K_anti _ _ (ψ.lower_le_self ε))

theorem tendsto_edge (v) (ψ : Profile 𝔾) : Tendsto (fun ε => F.edge T v (ψ.lower ε)) (𝓝 0) (𝓝 (F.edge T v ψ)) :=
  tendsto_const_nhds.inf_nhds (by cases F.up v; exacts [Frame.tendsto_D_lower .., Frame.tendsto_K_lower ..])

variable [Nonempty V]

theorem sub_iInf (ψ : V → Gt → ℝ) : T.source.sub (⨅ v, F.ker T.label.toCuts v (ψ v)) = ⨅ v, T.source.sub (F.ker T.label.toCuts v (ψ v)) := by
  rw [T.source.sub_iInf (A := fun v => F.ker _ v _) fun _ => .iInf fun _ => .iInf fun _ => .iInf fun _ => .iInf fun _ => .iInf fun _ => .ker _]
  exact inf_eq_right.2 (iInf_le_of_le Classical.ofNonempty (T.source.sub_le _))

theorem iInf_edge_le (p : 0 < ε) (ψ : V → Profile 𝔾) : ⨅ v, F.edge T v (ψ v) ≤ T.source.sub (⨅ v, F.ker T.label.toCuts v ((ψ v).lower ε)) :=
  (iInf_mono fun v => F.edge_le T p v _).trans (F.sub_iInf T _).ge

theorem exists_locally (p : 0 < ε) (c : κ → V → Profile 𝔾) :
    ∃ N, ⨆ k, ⨅ v, F.edge T v (c k v) ≤ T.source.sub N ∧ ∀ s ∈ N, F.Locally T.label.toCuts (fun k v => (c k v).lower ε) s :=
  ⟨⨆ k, ⨅ v, F.ker T.label.toCuts v ((c k v).lower ε), iSup_le fun k => (F.iInf_edge_le T p _).trans (T.source.sub_mono (le_iSup_of_le k le_rfl)),
    fun _ m => .of_iSup m fun k _ m => .of_mem k (fun _ => (Divisor.continuous _).measurable) ((Submodule.mem_iInf _).1 m)⟩

variable {F T} {c : κ → V → Profile 𝔾}

omit [DecidableEq V] [Nonempty V] in
theorem Fits.lower (h : F.Fits T (c · ·)) (ε) : F.Fits T fun k v => (c k v).lower ε := h.imp fun _ h v => (h v).imp_left fun ⟨U, m, p, o, a, b, l, r⟩ =>
  ⟨U, m, p, o, a, b, fun k u => ((c k v).lower_le_self ε u).trans (l k u), fun k δ g p => (r k δ g (p.trans_le ((c k v).lower_le_self ε _))).imp
    fun _ h => ⟨h.1, h.2.1, max_le_max (sub_le_sub_right h.2.2 _) le_rfl⟩⟩

theorem Fits.le_iSup [Fintype κ] [Nonempty κ] (h : F.Fits T (c · ·)) {Y}
    (l : ∀ ε > 0, ∃ N, Y ≤ T.source.sub N ∧ ∀ s ∈ N, F.Locally T.label.toCuts (fun k v => (c k v).lower ε) s) : Y ≤ ⨆ k, ⨅ v, F.edge T v (c k v) := by
  have t : Tendsto (fun ε => ⨆ k, ⨅ v, F.edge T v ((c k v).lower ε)) (𝓝[>] 0) (𝓝 (⨆ k, ⨅ v, F.edge T v (c k v))) := by
    simp only [← sup_univ_eq_iSup, ← inf_univ_eq_iInf]
    exact .finset_sup_nhds_apply fun _ _ => .finset_inf_nhds_apply fun _ _ => (F.tendsto_edge ..).mono_left nhdsWithin_le_nhds
  refine le_sup_left.trans (eq_of_le_of_rk_le le_sup_right (ge_of_tendsto ((continuous_rk.tendsto _).comp t) (eventually_nhdsWithin_of_forall fun ε p => ?_))).ge
  have o := half_pos (α := ℝ) p
  obtain ⟨A, a, x⟩ := l _ o
  obtain ⟨B, b, y⟩ := F.exists_locally T o c
  have := (h.lower (ε / 2)).dim_le (fun _ _ => (Divisor.continuous _).measurable) o (inf_le_left (b := A ⊔ B)) fun s m =>
    .of_iSup ((sup_eq_iSup A B).le m.2) (Bool.rec y x)
  grw [sup_le (a.trans (T.source.sub_mono le_sup_left)) (b.trans (T.source.sub_mono le_sup_right)), T.source.rk_sub]
  refine ENNReal.toReal_le_of_le_ofReal (rk_nonneg _) (this.trans ?_)
  refine (dim_mono (le_inf (iSup_le fun _ => inf_le_left) le_rfl)).trans ?_
  rw [← T.source.ofReal_rk_sub, T.source.sub_iSup fun _ => inf_le_left]
  simp only [T.source.sub_sections_inf, sub_iInf, comp_apply]
  gcongr with k v
  exact (T.source.sub_mono (ker_anti fun u => by simp only [Divisor.lower_apply]; grind)).trans (F.sub_ker_le ..)

@[simps] def star (o : V) (x : G × Hs) : Forest V where
  up v := if v = o then .inr x else .inl o
  depth v := if v = o then 0 else 1
  depth_lt := by grind

end Forest

namespace DisjointFramings

theorem dim_le_star (T : DisjointFramings K V) {o : V} {l : List V} (e : ∀ b, b ∈ l ↔ b ≠ o) {ψ : V → Gt → ℝ} {p : V → ℝ}
    (h : ∀ b ∈ l, IsEdge (ψ b) ∧ (∀ u, ψ b u ≤ p b) ∧ graphCostWidth * p b < (T b).w) (w : graphCostWidth * ∑ b ∈ univ.erase o, p b < (T o).w) (q : 0 < ε) {N}
    (n : N ≤ T.label.sections T.cocycle) (k : ∀ s ∈ N, ∀ (δ : V → Dˣ) (t : V → ℝ) Z, MeasurableSet Z →
      (∀ b ∈ l, ∀ g ∈ Z, t b ≤ ψ b (shift (g o) (g b) (δ b))) → T.label.only Z ((l.map fun b => T.label.along b (unitMat (δ b) • · o) (t b)).prod s) = 0) :
    dim N ≤ dim (⨆ b ∈ l, T.label.sections T.cocycle ⊓ T.label.graphKer o b (ψ b · - ε)) := by
  obtain rfl | ne := eq_or_ne l []
  · exact dim_mono fun s m => by simpa [(Label.mem_sections.1 (n m)).1] using k s m 1 0 _ .univ
  have : Nonempty {b // b ∈ l} := nonempty_subtype.2 (l.exists_mem_of_ne_nil ne)
  let F := Forest.star o (1, Leaf.nonempty.some)
  have up {b} (m : b ∈ l) : F.up b = .inl o := by simp [F, (e b).1 m]
  refine (Forest.Fits.dim_le (F := F) (c := fun b : {b // b ∈ l} => Pi.single b.1 (ψ b)) ⟨update p o 0, fun v => ?_⟩ (fun b v => ?_) q n fun s m =>
    .of_taylor fun δ t Z a b => ?_).trans (dim_mono (iSup_le fun b => le_iSup₂_of_le b.1 b.2 (inf_le_inf_left _ (iInf_le_of_le b.1 ?_))))
  · obtain rfl | m := eq_or_ne v o
    · refine ⟨F.cost_forest_order_bound_of_sparse (ψ := 0) measurable_const .zero (by simp [Sparse]) (by simp) (by simp) (fun b => by simp [((e _).1 b.2).symm]) _, ?_⟩
      convert w using 2; rw [Forest.load, update_self, zero_add]
      exact sum_congr (by ext; simp [F]) (by simp +contextual)
    obtain ⟨a, b, c⟩ := h v ((e v).2 m)
    refine ⟨?_, by simpa [Forest.load, F, m, m.symm, ite_eq_iff] using c⟩
    rw [update_of_ne m]
    exact F.cost_forest_order_bound_of_sparse a.measurable a.compact a.sparse ((a.nonneg 1).trans (b 1)) b (fun k u => by by_cases e : v = k <;> simp [e, a.nonneg]) v
  · by_cases e : v = b <;> simp [e, (h b b.2).1.measurable, measurable_zero]
  · rw [← k s m δ t Z a fun v m => by simpa [Forest.addr, up m] using b v m, List.map_congr_left fun v m => ?_]
    unfold Forest.base; rw [up m]; rfl
  · simp [Forest.ker_inl (up b.2)]

theorem inf_le_ideal (T : DisjointFramings K (Fin 4)) {ψ φ : Profile 𝔾} (a : Sparse graphSpread (support ψ)) (b : Sparse graphSpread (support φ))
    (w : ∀ a, graphCostWidth * (ψ.peak ⊔ φ.peak) < (T a).w) (p : 0 < ε) : T.source.space ⊓ ((T 0).frame.D (T 1).frame ψ ⊓ (T 2).frame.D (T 3).frame φ) ≤
      T.source.sub (T.ideal (graphWeight 0 1 (inside ε ψ) * graphWeight 2 3 (inside ε φ))) := by
  obtain ⟨z⟩ := Leaf.nonempty (P := Hs)
  let F : Forest (Fin 4) := ⟨![.inr (1, z), .inl 0, .inr (1, z), .inl 2], Fin.val, by intro u v; fin_cases v <;> simp <;> grind⟩
  have c {ψ : Profile 𝔾} (s) := F.cost_forest_order_bound_of_sparse (κ := Unit) ψ.continuous.measurable ψ.hasCompactSupport s ψ.peak_nonneg ψ.le_peak fun _ _ => le_rfl
  have f : F.Fits T fun (_ : Unit) v => (![0, ψ, 0, φ] v : Profile 𝔾) := ⟨fun v => (![0, ψ, 0, φ] v).peak, fun v =>
    ⟨c (by fin_cases v <;> first | assumption | simp [Sparse]) v, (w v).trans_le' (by
      gcongr; fin_cases v <;> simp [Forest.load, F, sum_filter, Fin.sum_univ_four])⟩⟩
  obtain ⟨ρ, h, l⟩ := (f.lower (ε / 2)).exists_within (fun _ => (Divisor.continuous _).measurable) (half_pos p)
  refine le_trans (le_iInf fun v => ?_) ((F.iInf_edge_le T (half_pos p) _).trans ((T.source.sub_sections_inf _).ge.trans (T.source.sub_mono (l.trans (Forests.T_mono ?_)))))
  · have := T.space_eq.le.trans (iInf_le _ v)
    fin_cases v <;> simp [Forest.edge, F, -Framing.frame_K, Frame.K_zero] at this ⊢ <;> order
  have a := isEdge_inside p a; have b := isEdge_inside p b
  filter_upwards [a.finite.eventually_all.2 fun x _ => b.finite.eventually_all.2 fun y _ => h.2 ![0, x, 0, y]] with i h g z
  obtain ⟨δ, a⟩ := a.exists_graphWeight_eq 0 1 i g z
  obtain ⟨δ', b⟩ := b.exists_graphWeight_eq 2 3 i g z
  have k (ψ u) (o : 0 < inside ε ψ u) : inside ε ψ u ≤ ψ.lower (ε / 2) u - ε / 2 := by
    have := inside_le_lower p ψ u; simp only [Divisor.lower_apply] at this ⊢; grind
  grw [h _ ⟨shift (g 0) (g 1) δ, rfl⟩ _ ⟨shift (g 2) (g 3) δ', rfl⟩ g z ![1, δ, 1, δ'] fun v => by fin_cases v; exacts [by simp, k _ _, by simp, k _ _]]
  simp [Fin.prod_univ_four, a, b, Forest.dist, Forest.base, F]

end DisjointFramings

end SteinbergRankThree.Lam
