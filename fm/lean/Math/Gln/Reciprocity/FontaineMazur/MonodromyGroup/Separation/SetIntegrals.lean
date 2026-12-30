import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Cover.FunctionLattice

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Separation

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {ι K : Type} [Group K] [CompactGroup K] {V : Frobenius P K}
  {F : Filter ι} {A Ω Ω' : Set K} {α ω ε : ℝ}

def integralOn (Z : Set K → G.Sub) (r : SimpleFunc K K) (y : K → G.Sub) (Ω : Set K) : G.Sub :=
  dirSum r.range (fun k => Z (Ω ∩ r ⁻¹' {k})) y

theorem disjoint_cells (r : SimpleFunc K K) (Ω : Set K) (s : Set K) : s.PairwiseDisjoint fun k => Ω ∩ r ⁻¹' {k} :=
  (pairwiseDisjoint_fiber r s).mono fun _ => inter_subset_right

section Generic

variable {Z : ι → Set K → G.Sub} (h : AsympGrading F volume Z) (r r' : SimpleFunc K K) {y y' : ι → K → G.Sub}

include h

theorem integralOn_mono (y : ι → K → G.Sub) (m : MeasurableSet Ω) (m' : MeasurableSet Ω') (sub : Ω ⊆ Ω') :
    AsympLE F (fun i => integralOn (Z i) r (y i) Ω) fun i => integralOn (Z i) r (y i) Ω' :=
  AsympLE.finsetSup fun k _ => ((h.mono (m.inter (r.measurableSet_fiber k)) (m'.inter (r.measurableSet_fiber k))
    (inter_subset_inter_left _ sub)).map G.tensor.left).inf (.rfl (a := fun i => G.tensor.right (y i k)))

theorem integralOn_union (y : ι → K → G.Sub) (m : MeasurableSet Ω) (m' : MeasurableSet Ω') :
    AsympEq F (fun i => integralOn (Z i) r (y i) (Ω ∪ Ω')) fun i => integralOn (Z i) r (y i) Ω ⊔ integralOn (Z i) r (y i) Ω' := by
  have := AsympEq.finsetSup (s := r.range) fun k _ =>
    ((h.union (m.inter (r.measurableSet_fiber k)) (m'.inter (r.measurableSet_fiber k))).map G.tensor.left).inf
      (.rfl (a := fun i => G.tensor.right (y i k)))
  simpa only [integralOn, dirSum, union_inter_distrib_right, G.tensor.left_sup_inf_right, ← Finset.sup_sup, Pi.sup_def] using this

theorem tendsto_val_cells (hy : ∀ i k, val (y i k) = α) (m : MeasurableSet Ω) (s : Finset K) :
    Tendsto (fun i => val (dirSum s (fun k => Z i (Ω ∩ r ⁻¹' {k})) (y i))) F (𝓝 ((∑ k ∈ s, volume.real (Ω ∩ r ⁻¹' {k})) * α)) := by
  simpa only [hy, tendsto_sub_nhds_zero_iff, ← Finset.sum_mul] using
    h.tendsto_val_dirSum_sub (s := s) (fun k _ => m.inter (r.measurableSet_fiber k)) (disjoint_cells r Ω _) y

theorem tendsto_val_integralOn (hy : ∀ i k, val (y i k) = α) (m : MeasurableSet Ω) :
    Tendsto (fun i => val (integralOn (Z i) r (y i) Ω)) F (𝓝 (volume.real Ω * α)) := by
  rw [← sum_measureReal_inter_fibre r m]
  exact tendsto_val_cells h r hy m _

theorem tendsto_val_integralOn_sup (hy : ∀ i k, val (y i k) = α) (m : MeasurableSet Ω) (m' : MeasurableSet Ω') :
    Tendsto (fun i => val (integralOn (Z i) r (y i) Ω ⊔ integralOn (Z i) r (y i) Ω')) F (𝓝 (volume.real (Ω ∪ Ω') * α)) :=
  (integralOn_union h r y m m').tendsto_val (tendsto_val_integralOn h r hy (m.union m'))

theorem upperLE_term {S : ι → G.Sub} (m : MeasurableSet Ω) (m' : MeasurableSet Ω') (sub : Ω ⊆ Ω')
    (le : ∀ x ∈ Ω, ∀ i, relVal (S i) (y i (r x)) ≤ ω) :
    UpperLE F (fun i => relVal (G.tensor.left (Z i Ω) ⊓ G.tensor.right (S i)) (integralOn (Z i) r (y i) Ω')) (ω * volume.real Ω) := by
  have first : AsympLE F (fun i => G.tensor.left (Z i Ω) ⊓ G.tensor.right (S i)) fun i => integralOn (Z i) r (fun _ => S i) Ω := by
    simp only [integralOn, dirSum_const]
    exact ((h.le_finsetSup (s := r.range) m (fun k _ => m.inter (r.measurableSet_fiber k))
      fun x hx => mem_iUnion₂.2 ⟨r x, r.mem_range_self x, hx, rfl⟩).map G.tensor.left).inf .rfl
  have second : UpperLE F (fun i => relVal (integralOn (Z i) r (fun _ => S i) Ω) (integralOn (Z i) r (y i) Ω)) (ω * volume.real Ω) := fun c lt =>
    (h.eventually_sum_mul_le r m (f := fun i k => relVal (S i) (y i k)) (fun _ _ => relVal_le_one' _ _)
      (fun x hx => .of_forall (le x hx)) lt).mono fun i => (relVal_dirSum_le_sum _ _ _ _).trans
  exact (((UpperLE.of_tendsto first).add second).add (.of_tendsto (integralOn_mono h r y m m' sub))).mono
    (fun i => (relVal_triangle _ _ _).trans (add_le_add (relVal_triangle _ _ _) le_rfl)) (by simp)

theorem upperLE_integralOn (m : MeasurableSet Ω) (m' : MeasurableSet Ω') (sub : Ω ⊆ Ω') (hω : 0 ≤ ω)
    (le : ∀ x i, relVal (y i (r x)) (y' i (r' x)) ≤ ω) :
    UpperLE F (fun i => relVal (integralOn (Z i) r (y i) Ω) (integralOn (Z i) r' (y' i) Ω')) ω := by
  refine (UpperLE.sum (s := r.range) fun k _ => upperLE_term h r' (S := (y · k)) (y := y') (ω := ω) (m.inter (r.measurableSet_fiber k)) m'
    (inter_subset_left.trans sub) fun x hx i => (show r x = k from hx.2) ▸ le x i).mono (fun i => relVal_finset_sup_le_sum _ _ _) ?_
  rw [← Finset.mul_sum, sum_measureReal_inter_fibre r m]
  exact mul_le_of_le_one_right hω measureReal_le_one

theorem exists_main_cells (hy : ∀ i k, val (y i k) = α) (hα : 0 < α) (m : MeasurableSet Ω) (mA : MeasurableSet A) (sub : A ⊆ Ω)
    (small : volume.real (Ω \ A) < ε) : ∃ s : Finset K, (∀ k ∈ s, k ∈ r '' A) ∧ ∀ᶠ i in F,
      relVal (integralOn (Z i) r (y i) Ω) (dirSum s (fun k => Z i (Ω ∩ r ⁻¹' {k})) (y i)) ≤ ε * α ∧
      ∑ k ∈ s, val (Z i (Ω ∩ r ⁻¹' {k})) ≤ 2 := by
  classical
  set s := r.range.filter (· ∈ r '' A)
  have ge : volume.real A ≤ ∑ k ∈ s, volume.real (Ω ∩ r ⁻¹' {k}) :=
    (measureReal_mono (s₂ := ⋃ k ∈ s, Ω ∩ r ⁻¹' {k}) (h₂ := measure_ne_top _ _) fun x hx =>
      mem_iUnion₂.2 ⟨r x, Finset.mem_filter.2 ⟨r.mem_range_self x, x, hx, rfl⟩, sub hx, rfl⟩).trans (measureReal_biUnion_finset_le _ _)
  have le : ∑ k ∈ s, volume.real (Ω ∩ r ⁻¹' {k}) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => measureReal_nonneg).trans
      ((sum_measureReal_inter_fibre r m).trans_le measureReal_le_one)
  rw [measureReal_diff sub mA] at small
  have lt : volume.real Ω * α - (∑ k ∈ s, volume.real (Ω ∩ r ⁻¹' {k})) * α < ε * α := by
    rw [← sub_mul]; exact mul_lt_mul_of_pos_right (by linarith) hα
  refine ⟨s, fun k hk => (Finset.mem_filter.1 hk).2, ?_⟩
  filter_upwards [((tendsto_val_integralOn h r hy m).sub (tendsto_val_cells h r hy m s)).eventually_le_const lt,
    (tendsto_finset_sum s fun k _ => h.tendsto_val (m.inter (r.measurableSet_fiber k))).eventually_le_const (le.trans_lt one_lt_two)] with i a b
  exact ⟨(relVal_of_ge (Finset.sup_mono (Finset.filter_subset _ _))).trans_le a, b⟩

end Generic

variable {𝓜 : Filter (Set K → ℝ → G.Sub)} {Y : K → ℝ → G.Sub}

theorem fine_integralOn (moving : IsMoving P 𝓜 volume) (hY : V.IsCoverFun Y) (r : SimpleFunc K K) (m : MeasurableSet Ω) :
    Fine P ⊤ ⊥ 𝓜 fun Z u => integralOn (Z · u) r (Y · u) Ω := by
  unfold integralOn dirSum
  induction r.range using Finset.cons_induction with
  | empty => exact Algebraic.bot.fine
  | cons x s _ ih =>
    simp only [Finset.sup_cons]
    exact ((moving.tame (m.inter (r.measurableSet_fiber x))).left.inf (Algebraic.fine (hY.tame x)).right).sup ih

theorem modSame_integralOn {Z : ι → Set K → ℝ → G.Sub} (hZ : Tendsto Z F 𝓜) (moving : IsMoving P 𝓜 volume) (moves : V.Moves atTop 𝓜)
    (hY : V.IsCoverFun Y) {r r' : SimpleFunc K K} {g : K} (hr : ⇑r' = r ∘ (g • ·)) (m : MeasurableSet Ω) :
    ModSame (V.pieces F atTop g) (fun m => integralOn (Z m.index · m.u) r' (fun x => Y (g⁻¹ • x) m.u) ((g • ·) ⁻¹' Ω))
      fun m => integralOn (Z m.index · m.next) r (Y · m.next) Ω := by
  have range : r'.range = r.range := Finset.coe_injective (by
    rw [SimpleFunc.coe_range, SimpleFunc.coe_range, hr, (MulAction.surjective g).range_comp])
  have cell (x : K) : MeasurableSet ((g • ·) ⁻¹' Ω ∩ r' ⁻¹' {x}) :=
    (m.preimage (continuous_const_smul g).measurable).inter (r'.measurableSet_fiber x)
  have good := AsympGrading.upperLE_overlapMod (Z := fun (m : Moment ι) Ω => Z m.index Ω m.u) (s := r.range)
    (moving.onPieces hZ V atTop g (·.u)) (fun x _ => cell x) (disjoint_cells r' _ _) fun x _ => moving.modGood hZ (cell x) (cell x).compl
  simp only [integralOn, range]
  refine ModSame.dirSum (Z := fun m x => Z m.index ((g • ·) ⁻¹' Ω ∩ r' ⁻¹' {x}) m.u) (fun x _ => ?_) (fun x _ => ?_) good
  · rw [hr, preimage_comp, ← preimage_inter]
    exact moves.modSame moving hZ g (m.inter (r.measurableSet_fiber x))
  · simpa only [smul_inv_smul] using hY.congruent.modSame F g (g⁻¹ • x)

theorem modLE_integralOn (moving : IsMoving P 𝓜 volume) (moves : V.Moves atTop 𝓜) (hY : V.IsCoverFun Y) {r : SimpleFunc K K} {ρ : ℝ}
    (hr : ∀ x, dist (r x) x ≤ ρ) (hω : 0 ≤ ω) (near : ∀ x x', dist x x' ≤ 2 * ρ → ∀ u, relVal (Y x u) (Y x' u) ≤ ω)
    (m : MeasurableSet Ω) (m' : MeasurableSet Ω') {g : K} (maps : ∀ x ∈ Ω, g • x ∈ Ω') :
    ModLE (V.pieces 𝓜 atTop g) ω (fun m => integralOn (m.index · m.u) r (Y · m.u) Ω)
      fun m => integralOn (m.index · m.next) r (Y · m.next) Ω' := by
  have mg : Measurable fun x : K => g • x := (continuous_const_smul g).measurable
  obtain ⟨r', hr'⟩ : ∃ r' : SimpleFunc K K, ⇑r' = r ∘ (g • ·) := ⟨r.comp _ mg, rfl⟩
  have hZ : Tendsto (fun Z => Z) 𝓜 𝓜 := tendsto_id
  have close (x : K) : dist (r x) (g⁻¹ • r' x) ≤ 2 * ρ := by
    rw [two_mul]
    refine (dist_triangle_right _ _ x).trans (add_le_add (hr x) ?_)
    rw [← dist_smul g, smul_inv_smul, hr']
    exact hr (g • x)
  have mid := modSame_integralOn hZ moving moves hY hr' m'
  have first := upperLE_integralOn (moving.onPieces hZ V atTop g (·.u)) r r' (y := fun i x => Y x i.u) (y' := fun i x => Y (g⁻¹ • x) i.u)
    m (mg m') maps hω fun x i => near (r x) (g⁻¹ • r' x) (close x) i.u
  refine ModLE.trans_zero ?_ mid.1
  apply ModLE.of_relVal
  exact first

end Separation

end FontaineMazurTheory.Monodromy
