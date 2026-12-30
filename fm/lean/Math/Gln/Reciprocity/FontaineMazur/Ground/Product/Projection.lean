import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactorFiltrations
import Gln.Reciprocity.FontaineMazur.Ground.Product.RunningMeans

noncomputable section

open Filter Topology Set MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Ground

variable {Λ : DepthSpace} (G : Ground Λ) {ι : Type*} [Countable ι]

section

variable (s : Set ι) (x : RealFiltration G.Sub)

theorem exists_proj : ∃ y, G.FiltOn s y ∧ ‖y‖ ^ 2 ≤ ⟪y, x⟫ ∧
    ∀ K, IsClosed K → IsConvex K → (∀ f, IndexRelabelling.Fixes s f → (G.rename f).filt x ∈ K) → y ∈ K := by
  let C := ⋂₀ {K | IsClosed K ∧ IsConvex K ∧ ∀ f, IndexRelabelling.Fixes s f → (G.rename f).filt x ∈ K}
  have convex : IsConvex C := fun u hu v hv a b sum K hK => hK.2.1 u (hu K hK) v (hv K hK) a b sum
  have mem : x ∈ C := fun K hK => by simpa using hK.2.2 _ IndexRelabelling.fixes_refl
  obtain ⟨y, hy, least⟩ := convex.exists_nearest (isClosed_sInter fun _ h => h.1) ⟨x, mem⟩ 0
  simp only [dist_comm (0 : RealFiltration G.Sub), ← norm_def] at least
  refine ⟨y, filtOn_iff.2 fun f hf => ?_, by linarith [least x mem, EuclideanCone.dist_sq_eq y x],
    fun K a b c => hy K ⟨a, b, c⟩⟩
  have := least ((G.rename f).filt y) fun K hK => hy ((G.rename f).filt ⁻¹' K)
    ⟨hK.1.preimage (by fun_prop), isConvex_preimage (Embedding.isConeEmbedding_filt _) hK.2.1,
      fun g hg => by simpa only [mem_preimage, rename_rename_filt] using hK.2.2 _ (hg.trans hf)⟩
  exact .symm (by simpa using this)

def proj : RealFiltration G.Sub := (G.exists_proj s x).choose

theorem filtOn_proj : G.FiltOn s (G.proj s x) := (G.exists_proj s x).choose_spec.1

end

variable {G} {s u v : Set ι} {x x' y z : RealFiltration G.Sub}

theorem proj_mem {K : Set (RealFiltration G.Sub)} (closed : IsClosed K) (convex : IsConvex K)
    (h : ∀ f, IndexRelabelling.Fixes s f → (G.rename f).filt x ∈ K) : G.proj s x ∈ K :=
  (G.exists_proj s x).choose_spec.2.2 K closed convex h

theorem FiltOn.inner_rename (hz : G.FiltOn s z) {f : ℕ ↪ ℕ} (hf : IndexRelabelling.Fixes s f) (x : RealFiltration G.Sub) :
    ⟪z, (G.rename f).filt x⟫ = ⟪z, x⟫ := by rw [← (G.rename f).inner_filt z x, hz.rename_eq hf]

theorem isClosed_le_inner (a : ℝ) (z : RealFiltration G.Sub) : IsClosed {w | a ≤ ⟪z, w⟫} :=
  isClosed_le continuous_const (continuous_const.coneInner continuous_id)

theorem FiltOn.inner_le_proj (hz : G.FiltOn s z) (x : RealFiltration G.Sub) : ⟪z, x⟫ ≤ ⟪z, G.proj s x⟫ :=
  proj_mem (isClosed_le_inner _ z) (isConvex_le_inner _ z) fun _ hf => (hz.inner_rename hf x).ge

variable (G s x) in
theorem inner_proj : ⟪G.proj s x, x⟫ = ‖G.proj s x‖ ^ 2 :=
  (((G.filtOn_proj s x).inner_le_proj x).trans_eq (EuclideanCone.inner_self _)).antisymm
    (G.exists_proj s x).choose_spec.2.1

variable (G s x) in
theorem isGradientOn_proj : IsGradientOn {z | G.FiltOn s z} (⟪·, x⟫) (G.proj s x) :=
  ⟨G.filtOn_proj s x, fun _ hz => (FiltOn.inner_le_proj hz x).trans_eq (RealFiltration.inner_comm ..),
    (G.inner_proj s x).ge⟩

theorem proj_eq (hy : G.FiltOn s y) (le : ∀ z, G.FiltOn s z → ⟪z, x⟫ ≤ ⟪z, y⟫) (ge : ‖y‖ ^ 2 ≤ ⟪y, x⟫) :
    G.proj s x = y :=
  ((G.isGradientOn_proj s x).unique ⟨hy, fun z hz => (le z hz).trans_eq (RealFiltration.inner_comm ..), ge⟩).symm

theorem FiltOn.proj_eq_self (h : G.FiltOn s x) : G.proj s x = x :=
  proj_eq h (fun _ _ => le_rfl) (EuclideanCone.inner_self x).ge

theorem proj_congr (h : ∀ z, G.FiltOn s z → ⟪z, x⟫ = ⟪z, x'⟫) : G.proj s x = G.proj s x' :=
  proj_eq (G.filtOn_proj _ _) (fun z hz => (h z hz).trans_le (hz.inner_le_proj _))
    (by rw [h _ (G.filtOn_proj _ _), inner_proj])

theorem proj_rename {f : ℕ ↪ ℕ} (hf : IndexRelabelling.Fixes s f) (x : RealFiltration G.Sub) :
    G.proj s ((G.rename f).filt x) = G.proj s x := proj_congr fun _ hz => hz.inner_rename hf x

theorem proj_relabel {σ : ι ↪ ι} (fix : ∀ i ∈ s, σ i = i) (x : RealFiltration G.Sub) :
    G.proj s ((G.relabel σ).filt x) = G.proj s x := proj_rename (IndexRelabelling.fixes_relabel fix) x

section

variable (G s x x')

theorem dist_proj_sq : dist x (G.proj s x) ^ 2 = ‖x‖ ^ 2 - ‖G.proj s x‖ ^ 2 := by
  rw [dist_comm, EuclideanCone.dist_sq_eq]; linarith [G.inner_proj s x]

theorem norm_proj_le : ‖G.proj s x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq (by linarith [G.dist_proj_sq s x, sq_nonneg (dist x (G.proj s x))]) (EuclideanCone.norm_nonneg _)

theorem dist_proj_proj_le : dist (G.proj s x) (G.proj s x') ≤ dist x x' :=
  (G.isGradientOn_proj s x).dist_le_of_lipschitz_sub (G.isGradientOn_proj s x')
    (by linarith [inner_sub_sub_add_le_dist_mul_dist (G.proj s x) (G.proj s x') x x']) dist_nonneg

@[fun_prop] theorem continuous_proj : Continuous (G.proj s) := (LipschitzWith.mk_one (G.dist_proj_proj_le s)).continuous

@[simp] theorem mean_proj : (G.proj s x).mean = x.mean := by
  have (c : ℝ) := (filtOn_const (s := s) c).inner_le_proj x
  simp only [RealFiltration.inner_comm (.const _), RealFiltration.inner_const_right] at this
  linarith [this 1, this (-1)]

theorem proj_smul (a : ℝ≥0) : G.proj s (a • x) = a • G.proj s x := by
  refine proj_eq ((G.filtOn_proj s x).smul a) (fun z hz => ?_) ?_
  · rw [EuclideanCone.inner_smul_right, EuclideanCone.inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hz.inner_le_proj x) a.2
  · rw [inner_smul_smul, EuclideanCone.norm_smul]; linear_combination -(a : ℝ) ^ 2 * G.inner_proj s x

end

theorem FiltOn.dist_sq_add_le (hz : G.FiltOn s z) (x : RealFiltration G.Sub) :
    dist x (G.proj s x) ^ 2 + dist z (G.proj s x) ^ 2 ≤ dist x z ^ 2 := by
  rw [dist_proj_sq, dist_comm x, EuclideanCone.dist_sq_eq, EuclideanCone.dist_sq_eq]
  linarith [hz.inner_le_proj x]

theorem FiltOn.dist_proj_le (hz : G.FiltOn s z) (x : RealFiltration G.Sub) : dist x (G.proj s x) ≤ dist x z :=
  le_of_sq_le_sq (by linarith [hz.dist_sq_add_le x, sq_nonneg (dist z (G.proj s x))]) dist_nonneg

variable (G s) in
theorem proj_mono : Monotone (G.proj s) := fun x x' le => by
  have sort := IsSortingLattice.sort x (G.proj s x) x' (G.proj s x')
  rw [inf_of_le_left le, sup_of_le_right le] at sort
  have : dist (G.proj s x ⊓ G.proj s x') (G.proj s x) ^ 2 ≤ 0 := by
    linarith [((G.filtOn_proj s x).inf (G.filtOn_proj s x')).dist_sq_add_le x,
      ((G.filtOn_proj s x).sup (G.filtOn_proj s x')).dist_sq_add_le x',
      sq_nonneg (dist (G.proj s x ⊔ G.proj s x') (G.proj s x'))]
  simpa using this

theorem FiltOn.le_proj (hz : G.FiltOn s z) (le : z ≤ x) : z ≤ G.proj s x := hz.proj_eq_self ▸ G.proj_mono s le

theorem FiltOn.proj_le (hz : G.FiltOn s z) (le : x ≤ z) : G.proj s x ≤ z := hz.proj_eq_self ▸ G.proj_mono s le

theorem isBounded_proj {R : ℝ} (h : x.IsBounded R) (s : Set ι) : (G.proj s x).IsBounded R :=
  ⟨(filtOn_const _).le_proj h.1, (filtOn_const _).proj_le h.2⟩

variable (G s x x') in
theorem relVal_proj_le : relVal (G.proj s x) (G.proj s x') ≤ relVal x x' :=
  relVal_map_le (G.proj_mono s) (G.mean_proj s) x x'

theorem inner_le_inner_proj (hz : G.FiltOn u z) (hx : G.FiltOn v x) (le : u ∩ v ⊆ s) :
    ⟪z, x⟫ ≤ ⟪z, G.proj s x⟫ := by
  rw [← (G.filtOn_proj s x).rename_eq (IndexRelabelling.fixes_keep s false)]
  refine proj_mem ((isClosed_le_inner _ z).preimage (Embedding.continuous_filt _))
    (isConvex_preimage (Embedding.isConeEmbedding_filt _) (isConvex_le_inner _ z)) fun g hg => ?_
  obtain ⟨f, fix, off⟩ := IndexRelabelling.exists_glue (α := IndexRelabelling.of (u ∪ s)) Subtype.val_injective Subtype.val_injective
    (g.trans (IndexRelabelling.spare ι false)) fun n _ e => IndexRelabelling.spare_notMem_of (e ▸ n.2)
  have hf : IndexRelabelling.Fixes (u ∪ s) f := IndexRelabelling.fixes_iff.2 fun n hn => fix ⟨n, hn⟩
  rw [mem_preimage, rename_rename_filt, hx.rename_congr (g := f)]
  · exact (hz.inner_rename (hf.mono subset_union_left) x).ge
  rintro _ ⟨i, hi, m, rfl⟩
  by_cases mem : i ∈ s
  · rw [IndexRelabelling.fixes_iff.1 hf _ (by simp [mem]), IndexRelabelling.fixes_iff.1 (hg.trans (IndexRelabelling.fixes_keep s false)) _ (by simpa)]
  · rw [off _ (by simp; grind)]; exact IndexRelabelling.keep_of_notMem (hg.notMem (by simpa)) _

theorem FiltOn.proj_eq_proj (hx : G.FiltOn v x) (le : s ⊆ u) (ge : u ∩ v ⊆ s) : G.proj u x = G.proj s x :=
  proj_eq ((G.filtOn_proj s x).mono le) (fun _ hz => inner_le_inner_proj hz hx ge) (G.inner_proj s x).ge

protected theorem FiltOn.proj (hx : G.FiltOn v x) (s : Set ι) : G.FiltOn (s ∩ v) (G.proj s x) :=
  hx.proj_eq_proj inter_subset_left subset_rfl ▸ G.filtOn_proj _ _

theorem FiltOn.inter (hu : G.FiltOn u x) (hv : G.FiltOn v x) : G.FiltOn (u ∩ v) x := hu.proj_eq_self ▸ hv.proj u

theorem IsSupportedOnFactors.inter {S : G.Sub} (hu : G.IsSupportedOnFactors u S) (hv : G.IsSupportedOnFactors v S) : G.IsSupportedOnFactors (u ∩ v) S := by
  simpa [RealFiltration.step_indicator, one_pos.not_ge] using hu.indicator.inter hv.indicator 1

theorem FiltOn.proj_eq_const (hx : G.FiltOn sᶜ x) : G.proj s x = .const x.mean :=
  (proj_congr fun z hz => by rw [hz.inner_eq hx, RealFiltration.inner_const_right, mul_comm]).trans
    (filtOn_const _).proj_eq_self

theorem inner_le_proj_proj (hx : G.FiltOn u x) (hy : G.FiltOn v y) (le : u ∩ v ⊆ s) :
    ⟪x, y⟫ ≤ ⟪G.proj s x, G.proj s y⟫ :=
  (inner_le_inner_proj hx hy le).trans
    (by simpa only [RealFiltration.inner_comm] using (G.filtOn_proj s y).inner_le_proj x)

theorem dist_proj_sq_add_le (hx : G.FiltOn u x) (hy : G.FiltOn v y) (le : u ∩ v ⊆ s) :
    dist x (G.proj s x) ^ 2 + dist (G.proj s x) (G.proj s y) ^ 2 + dist y (G.proj s y) ^ 2 ≤ dist x y ^ 2 := by
  rw [dist_proj_sq, dist_proj_sq, EuclideanCone.dist_sq_eq, EuclideanCone.dist_sq_eq]
  linarith [inner_le_proj_proj hx hy le]

theorem proj_coneAdd_of_inner_le (hy : G.FiltOn s y) (le : ⟪y, G.proj s x⟫ ≤ ⟪y, x⟫) :
    G.proj s (x ∔ y) = G.proj s x ∔ y :=
  eq_coneAdd_of_dist_le ((G.dist_proj_proj_le ..).trans_eq (by rw [dist_comm, dist_self_coneAdd])) (by
    linarith [hy.inner_le_proj (x ∔ y), inner_add_inner_le y x y, EuclideanCone.inner_self y])

variable (G s x) in
theorem proj_translate (c : ℝ) : G.proj s (x.translate c) = (G.proj s x).translate c := by
  simp only [← RealFiltration.coneAdd_const]
  exact proj_coneAdd_of_inner_le (filtOn_const c)
    (by simp [RealFiltration.inner_comm (.const c), RealFiltration.inner_const_right])

theorem FiltOn.proj_coneAdd (hx : G.FiltOn u x) (hy : G.FiltOn uᶜ y) (s : Set ι) :
    G.proj s (x ∔ y) = G.proj s x ∔ G.proj s y := by
  have on {u x} (hx : G.FiltOn u x) : G.FiltOn u (G.proj s x) := (hx.proj s).mono inter_subset_right
  have one {u : Set ι} {x y z} (hx : G.FiltOn u x) (hy : G.FiltOn uᶜ y) (hz : G.FiltOn s z) :
      ⟪z, x ∔ y⟫ ≤ ⟪z, y ∔ G.proj s x⟫ := by
    have e : G.proj (s ∪ uᶜ) x = G.proj s x := hx.proj_eq_proj subset_union_left (by grind)
    rw [coneAdd_comm y, ← e, ← proj_coneAdd_of_inner_le (hy.mono subset_union_right)]
    · exact (hz.mono subset_union_left).inner_le_proj _
    · simp [e, RealFiltration.inner_comm y, hx.inner_eq hy, (on hx).inner_eq hy]
  refine proj_eq ((G.filtOn_proj _ _).coneAdd (G.filtOn_proj _ _))
    (fun z hz => (one hx hy hz).trans (one hy (by simpa using on hx) hz)) ?_
  rw [(on hx).inner_coneAdd_coneAdd (on hy) hx hy, norm_coneAdd_sq, (on hx).inner_eq (on hy), inner_proj, inner_proj]
  simp only [mean_proj]; linarith

theorem dist_runningMean_proj_sq_le {ξ : ℕ → RealFiltration G.Sub} {u : ℕ → Set ι} {n : ℕ} {C : ℝ} (pos : 0 < n)
    (on : ∀ k < n, G.FiltOn (u k) (ξ k)) (apart : ∀ k < n, ∀ j < k, u j ∩ u k ⊆ s)
    (eq : ∀ k < n, G.proj s (ξ k) = y) (bound : ∀ k < n, ‖ξ k‖ ^ 2 ≤ C) :
    dist (runningMean ξ n) y ^ 2 ≤ C / n := by
  refine (dist_runningMean_sq_le (ε := 0) pos bound (fun k hk => ?_) fun k hk => ?_).trans_eq (by simp)
  · rw [← eq k hk, mul_zero, add_zero]
    exact inner_le_inner_proj (runningSum_mem (G.isSubcone_filtOn (s ∪ (u k)ᶜ)) fun j hj =>
      (on j (by omega)).mono (by have := apart k hk j hj; grind)) (on k hk) (by grind)
  · rw [← eq k hk, add_zero]; exact (G.inner_proj ..).ge

theorem proj_copy₂ {i j k : ι} (hj : i ≠ j) (hk : i ≠ k) (x : RealFiltration G.Sub) :
    G.proj {i} ((G.copy₂ hj).filt x) = G.proj {i} ((G.copy₂ hk).filt x) := by
  classical
  have fix : Equiv.swap j k i = i := Equiv.swap_apply_of_ne_of_ne hj hk
  rw [← proj_relabel (σ := (Equiv.swap j k).toEmbedding) (by simpa), ← Embedding.trans_filt, copy₂_trans_relabel]
  simp [fix]

theorem dist_runningMean_copy₂_sq_le {i : ι} {j : ℕ → ι} (inj : j.Injective) (ne : ∀ k, i ≠ j k)
    (x : RealFiltration G.Sub) {n : ℕ} (pos : 0 < n) :
    dist (runningMean (fun k => (G.copy₂ (ne k)).filt x) n) (G.proj {i} ((G.copy₂ (ne 0)).filt x)) ^ 2 ≤
      ‖x‖ ^ 2 / n :=
  dist_runningMean_proj_sq_le (u := fun k => {i, j k}) pos (fun k _ => (G.embOn_copy₂ _ (by simp) (by simp)).filt x)
    (fun k _ l lt => by have := inj.ne lt.ne; grind) (fun _ _ => proj_copy₂ ..) (by simp)

end FontaineMazurTheory.Ground
