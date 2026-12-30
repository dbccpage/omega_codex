import Gln.GaussianModel.SteinbergForms.Lamination.Forests.Main
import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.EdgeKernels
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal Pointwise
open Finset

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V ι κ κ' : Type} [Fintype V] [DecidableEq V]
  {T : DisjointFramings K V} {e : ι → Edge V} {α : ι → Cell 𝔾} {c : κ → ι → Cell 𝔾} {c' : κ' → ι → Cell 𝔾} {w : V → Width} {ρ : σ → (V → LeafGroup) → (V → Hs₂) → ℝ≥0}

omit [Fintype V] in
theorem Edge.eq_of_dist {e : Edge V} (h : e.start ≠ .inl e.tip) {U g δ ε} (s : Sparse graphSpread U) (a : e.addr δ g ∈ U) (b : e.addr ε g ∈ U)
    (d : e.dist δ = e.dist ε) : δ = ε := by_contra fun n => by
  obtain ⟨y⟩ : Nonempty (V → Hs₂) := inferInstance
  obtain ⟨j, l⟩ := s _ _ a b n (e.start.elim y Prod.snd)
  have k := congrFun₂ d j (update y e.tip (e.base ε y))
  simp only [dist, e.base_update h, update_self, gap_self] at k
  exact ((lt_add_one _).trans_le (le_sup_right.trans l)).not_ge (spread_le_of_gap (k.trans_lt one_pos))

theorem IsForest.localSum_le (h : IsForest e) (s : ∀ k, Sparse graphSpread (α k).supp) (le : ∀ x, c' x ≤ α)
    (l : ∀ (y : ι → 𝔾 × Width) x, ∃ x', ∀ k, y k ∈ c' x' k → y k ∈ c x k) (L : Cuts K (V → Hs₂) (V → LeafGroup)) : localSum L e c ≤ localSum L e c' :=
  fun _ k S δ t => (k S δ t).mono fun Z k o => k fun x => by
    have this (k) : ∃ ε, (e k).dist ε = (e k).dist (δ k) ∧ ∀ x, (e k).Holds (c' x k) (δ k) Z.pt (t k) → ((e k).addr ε Z.pt, t k) ∈ c' x k := by
      obtain ⟨ε, a, b⟩ | n := _root_.em ((e k).Holds (α k) (δ k) Z.pt (t k))
      · exact ⟨ε, a, fun x ⟨_, u, v⟩ => Edge.eq_of_dist (h.ne k) (s k) (Cell.mem_supp (le x k v)) (Cell.mem_supp b) (u.trans a.symm) ▸ v⟩
      · exact ⟨_, rfl, fun x ⟨ε, u, v⟩ => (n ⟨ε, u, le x k v⟩).elim⟩
    choose ε a b using this
    obtain ⟨y, l⟩ := l (fun k => ((e k).addr (ε k) Z.pt, t k)) x
    exact (o y).imp fun k => .imp_right fun h => ⟨_, a k, l k (b k y h)⟩

namespace DisjointFramings

theorem sub_inf_iInf (h : IsForest e) (A) (ψ : ι → Cell 𝔾) :
    T.source.sub (A ⊓ ⨅ k, (e k).ker T.label.toCuts (ψ k)) = T.source.sub A ⊓ ⨅ k, T.ofEdge (e k) (ψ k) := by
  rw [T.source.sub_inf, T.source.sub_iInf fun k => Edge.full_ker (h.ne k) .., ← inf_assoc, inf_eq_left.2 (T.source.sub_le A)]; rfl

theorem le_sub_localSum (h : IsForest e) (c : κ → ι → Cell 𝔾) :
    ⨆ x, T.source.space ⊓ ⨅ k, T.ofEdge (e k) (c x k) ≤ T.source.sub (localSum T.label.toCuts e c) :=
  iSup_le fun x => by rw [← T.source.sub_top, ← sub_inf_iInf h]; exact T.source.sub_mono (inf_le_of_right_le (h.le_localSum c x))

namespace Fits
variable [Fintype ι] [Fintype κ]

theorem le_iSup_beside (h : T.Fits e α w) (r : Needs w ρ) (root : ∀ k i g z y, ρ i g (update z (e k).tip y) = ρ i g z) (le : ∀ x, c x ≤ α) :
    T.source.sub (T.sectionsIn ρ) ⊓ T.source.sub (localSum T.label.toCuts e c) ≤ ⨆ x, T.source.sub (T.sectionsIn ρ) ⊓ ⨅ k, T.ofEdge (e k) (c x k) := by
  have t : Tendsto (fun ε => ⨆ x, T.source.sub (T.sectionsIn ρ) ⊓ ⨅ k, T.ofEdge (e k) ((c x k).lower ε)) (𝓝[>] 0)
      (𝓝 (⨆ x, T.source.sub (T.sectionsIn ρ) ⊓ ⨅ k, T.ofEdge (e k) (c x k))) := by
    simp only [← sup_univ_eq_iSup, ← inf_univ_eq_iInf]
    exact .finset_sup_nhds_apply fun _ _ => tendsto_const_nhds.inf_nhds (.finset_inf_nhds_apply fun k _ =>
      (T.tendsto_sub_ker_lower (h.forest.ne k) _).mono_left nhdsWithin_le_nhds)
  refine (eq_of_le_of_rk_le (le_inf (iSup_le fun _ => inf_le_left) (le_trans (iSup_mono fun _ => inf_le_inf_right _ (T.source.sub_le _))
    (le_sub_localSum h.forest c))) (ge_of_tendsto ((continuous_rk.tendsto _).comp t) (eventually_nhdsWithin_of_forall fun ε p => ?_))).ge
  rw [← T.source.sub_inf, T.source.rk_sub]
  refine ENNReal.toReal_le_of_le_ofReal (rk_nonneg _) ((dim_mono inf_le_right).trans ((h.dim_le r root le p).trans ?_))
  refine (dim_mono (le_inf (iSup_le fun _ => inf_le_of_left_le inf_le_left) le_rfl)).trans ?_
  rw [← T.source.ofReal_rk_sub, T.source.sub_iSup fun _ => inf_le_of_left_le inf_le_left]
  simp only [sub_inf_iInf h.forest, comp_apply]; exact le_rfl

theorem sub_localSum (h : T.Fits e α) (le : ∀ x, c x ≤ α) :
    T.source.sub (localSum T.label.toCuts e c) = ⨆ x, T.source.space ⊓ ⨅ k, T.ofEdge (e k) (c x k) :=
  le_antisymm (by simpa [T.source.sub_le] using h.le_iSup_beside .one (by simp) le) (le_sub_localSum h.forest c)

theorem sub_jointKer_of_le (h : T.Fits e α) {ψ} (l : ψ ≤ α) : T.source.sub (jointKer T.label.toCuts e (ψ ·)) ≤ ⨆ k, T.ofEdge (e k) (ψ k) := by
  classical
  exact (T.source.sub_mono (h.forest.jointKer_le ψ)).trans ((h.sub_localSum fun x k => by by_cases e : k = x <;> simp [e, l x]).trans_le
    (iSup_mono fun k => inf_le_of_right_le (iInf_le_of_le k (by simp))))

theorem sub_jointKer_le (h : T.Fits e α) : T.source.sub (jointKer T.label.toCuts e (α ·)) ≤ ⨆ k, T.ofEdge (e k) (α k) := h.sub_jointKer_of_le le_rfl

theorem ofEdge_inf (h : T.Fits e α) (s : ∀ k, Sparse graphSpread (α k).supp) {k ψ φ} (a : ψ ≤ α k) (b : φ ≤ α k) :
    T.ofEdge (e k) (ψ ⊓ φ) ≤ T.ofEdge (e k) ψ ⊔ T.ofEdge (e k) φ := by
  classical
  have le (x) : Pi.single k (bif x then ψ else φ) ≤ α := fun j => by by_cases e : j = k <;> cases x <;> simp [e, a, b]
  refine (T.source.sub_mono (le_trans (le_iInf fun j => ?_) ((h.forest.le_localSum (fun _ : Unit => Pi.single k (ψ ⊓ φ)) ()).trans
    (h.forest.localSum_le s le (fun y _ => ⟨y k ∈ φ, fun j => ?_⟩) _)))).trans ((h.sub_localSum le).trans_le (iSup_bool_eq.trans_le
      (sup_le_sup (inf_le_of_right_le (iInf_le_of_le k (by simp))) (inf_le_of_right_le (iInf_le_of_le k (by simp))))))
  all_goals obtain rfl | n := eq_or_ne j k
  · simp
  · exact fun _ _ => Edge.mem_ker.2 fun δ t Z _ l => by rw [Pi.single_eq_of_ne n] at l; simp [Set.eq_empty_of_forall_notMem l]
  · by_cases o : y j ∈ φ <;> simp [o]; exact (⟨·, o⟩)
  · simp [n]

end Fits
end DisjointFramings

theorem Framing.K_inf (T : Framing K) {ψ φ : Cell 𝔾} (s : Sparse graphSpread (ψ ⊔ φ).supp) (l : ∀ j, unitThicknessEdgeWidthCost * (ψ ⊔ φ).peak j < T.w j) (x) :
    T.frame.K x (ψ ⊓ φ) = T.frame.K x ψ ⊔ T.frame.K x φ := by
  obtain ⟨g, z, rfl⟩ := exists_place x
  let A : DisjointFramings K Unit := ⟨fun _ => T, Subsingleton.pairwise⟩
  have := (A.fits_of_sparse (e := fun _ : Unit => ⟨.inr (g, z), ()⟩) (α := fun _ => ψ ⊔ φ) ⟨fun _ _ _ => rfl, 0, by simp⟩ (fun _ => s)
    fun _ j => by simpa [Edge.deg] using l j).ofEdge_inf (k := ()) (fun _ => s) le_sup_left le_sup_right
  have e (ψ) : A.ofEdge ⟨.inr (g, z), ()⟩ ψ = T.frame.K (place g z) ψ :=
    (A.sub_ker_cell ..).trans (inf_eq_right.2 (A.space_eq ▸ le_iInf fun _ => T.frame.K_le ..))
  exact le_antisymm (by simpa only [e] using this) (sup_le (T.frame.K_anti _ inf_le_left) (T.frame.K_anti _ inf_le_right))

variable (K) in
theorem eventually_bound : ∀ᶠ b : ℝ in atTop, ∀ (T : Framing K) {x j}, b * x ≤ rate * T.w j → unitThicknessEdgeWidthCost * x < T.w j / 2 := by
  have r := rate_pos
  filter_upwards [eventually_gt_atTop (2 * unitThicknessEdgeWidthCost * rate)] with b h T x j l
  obtain p | p := le_or_gt x 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) p).trans_lt (half_pos (T.pos j))
  · exact lt_of_mul_lt_mul_left (by nlinarith) r.le

end SteinbergForms.Lam
