import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.MarksNearFrobenius
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Lattice
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.FrobeniusSubgroup.BorelSelection

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open TopologicalSpace

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {ι κ X K : Type} {F : Filter ι} [MeasurableSpace X] {𝔪 : Measure X}
  [IsProbabilityMeasure 𝔪] {n : ℕ}

theorem AsympGrading.tendsto_val_rectangles {Z : ι → Set X → G.Sub} (h : AsympGrading F 𝔪 Z) {W : Type} [MeasurableSpace W]
    {ν : Measure W} [IsProbabilityMeasure ν] {B : κ → Set X} {S : κ → Set W} {b : ι → κ → G.Sub} (mB : ∀ k, MeasurableSet (B k))
    (mS : ∀ k, MeasurableSet (S k)) (lim : ∀ s : Finset κ, Tendsto (fun i => val (s.sup (b i))) F (𝓝 (ν.real (⋃ k ∈ s, S k))))
    (s : Finset κ) : Tendsto (fun i => val (dirSum s (fun k => Z i (B k)) (b i))) F (𝓝 ((𝔪.prod ν).real (⋃ k ∈ s, B k ×ˢ S k))) := by
  classical
  let cell (c : Finset κ) : Set X := {x | ∀ k ∈ s, x ∈ B k ↔ k ∈ c}
  have m (c) : MeasurableSet (cell c) := by
    simp only [cell, setOf_forall]
    exact s.measurableSet_biInter fun k _ => (mB k).iff (.const _)
  have disj : (s.powerset : Set (Finset κ)).PairwiseDisjoint cell := fun c hc d hd ne => Set.disjoint_left.2 fun x a b =>
    ne (Finset.ext fun k => ⟨fun h => (b k (Finset.mem_powerset.1 hc h)).1 ((a k (Finset.mem_powerset.1 hc h)).2 h),
      fun h => (a k (Finset.mem_powerset.1 hd h)).1 ((b k (Finset.mem_powerset.1 hd h)).2 h)⟩)
  have union (k) (hk : k ∈ s) : ⋃ c ∈ s.powerset.filter (k ∈ ·), cell c = B k := by
    ext x
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_powerset, exists_prop]
    exact ⟨fun ⟨c, hc, h⟩ => (h k hk).2 hc.2,
      fun h => ⟨s.filter (x ∈ B ·), ⟨Finset.filter_subset .., by simp [hk, h]⟩, fun k hk => by simp [hk]⟩⟩
  have swap {L : Type} [SemilatticeSup L] [OrderBot L] (f : Finset κ → κ → L) :
      (s.powerset.sup fun c => c.sup (f c)) = s.sup fun k => (s.powerset.filter (k ∈ ·)).sup (f · k) :=
    eq_of_forall_ge_iff fun a => by
      simp only [Finset.sup_le_iff, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h k _ c hc => h c hc.1 k hc.2, fun h c hc k hk => h k (hc hk) c ⟨hc, hk⟩⟩
  have same : AsympEq F (fun i => dirSum s.powerset (fun c => Z i (cell c)) (·.sup (b i))) fun i => dirSum s (fun k => Z i (B k)) (b i) := by
    simp only [dirSum, G.tensor.left_inf_right_finsetSup, swap]
    refine .finsetSup fun k hk => ?_
    simp only [← G.tensor.left_finsetSup_inf_right, ← union k hk]
    exact ((h.biUnion fun c _ => m c).symm.map G.tensor.left).inf .rfl
  have sets : ⋃ c ∈ s.powerset, cell c ×ˢ ⋃ k ∈ c, S k = ⋃ k ∈ s, B k ×ˢ S k := by
    have := swap fun c k => cell c ×ˢ S k
    simp only [Finset.sup_set_eq_biUnion] at this
    simp only [prod_iUnion₂, this]
    exact iUnion₂_congr fun k hk => by rw [← iUnion₂_prod_const, union k hk]
  refine same.tendsto_val ?_
  rw [← sets, measureReal_biUnion_finset (fun c hc d hd ne => Set.disjoint_prod.2 (.inl (disj hc hd ne)))
    fun c _ => (m c).prod (c.measurableSet_biUnion fun k _ => mS k)]
  simpa only [measureReal_prod_prod, sub_add_cancel, zero_add] using (h.tendsto_val_dirSum_sub (fun c _ => m c) disj
    fun i c => c.sup (b i)).add (tendsto_finset_sum s.powerset fun c _ => (lim c).const_mul (𝔪.real (cell c)))

variable [MetricSpace X]

namespace Block

def box (Z : Set X → G.Sub) : ∀ {n : ℕ}, (Fin n → Opens X) → G.Sub
  | 0, _ => ⊤
  | _ + 1, B => G.tensor.left (Z (B 0)) ⊓ G.tensor.right (box Z fun j => B j.succ)

def region (t : Finset (Fin n → Opens X)) : Set (ℕ → X) := {w | ∃ B ∈ t, ∀ j : Fin n, w j ∈ B j}

def mark (Z : Set X → ℝ → G.Sub) (t : Finset (Fin n → Opens X)) (u : ℝ) : G.Sub := t.sup (box (Z · u))

open Classical in
theorem region_union (t t' : Finset (Fin n → Opens X)) : region (t ∪ t') = region t ∪ region t' := by
  ext; simp [region, or_and_right, exists_or]

theorem region_eq (t : Finset (Fin n → Opens X)) :
    region t = (fun w (j : Fin n) => w j) ⁻¹' ⋃ B ∈ t, univ.pi fun j => (B j : Set X) := by
  ext; simp [region]

theorem isOpen_region (t : Finset (Fin n → Opens X)) : IsOpen (region t) :=
  region_eq t ▸ (isOpen_biUnion fun B _ => isOpen_set_pi finite_univ fun j _ => (B j).2).preimage (by fun_prop)

theorem eventually_exists_between {C U : Set (ℕ → X)} (compact : IsCompact C) (isOpen : IsOpen U) (sub : C ⊆ U) :
    ∀ᶠ n in atTop, ∃ t : Finset (Fin n → Opens X), C ⊆ region t ∧ region t ⊆ U := by
  classical
  refine compact.induction_on (p := fun C => ∀ᶠ n in atTop, ∃ t : Finset (Fin n → Opens X), C ⊆ region t ∧ region t ⊆ U)
    (.of_forall fun _ => ⟨∅, by simp [region]⟩) (fun _ _ le h => h.mono fun _ ⟨t, h⟩ => ⟨t, le.trans h.1, h.2⟩)
    (fun _ _ h k => (h.and k).mono fun _ ⟨⟨t, h⟩, t', k⟩ => ⟨t ∪ t', ?_⟩) fun w mem => ?_
  · rw [region_union]
    exact ⟨union_subset_union h.1 k.1, union_subset h.2 k.2⟩
  obtain ⟨I, O, hO, le⟩ := isOpen_pi_iff.1 isOpen w (sub mem)
  refine ⟨_, nhdsWithin_le_nhds (set_pi_mem_nhds I.finite_toSet fun j hj => (hO j hj).1.mem_nhds (hO j hj).2), ?_⟩
  filter_upwards [(eventually_all_finset I).2 fun j _ => eventually_gt_atTop j] with n lt
  let B (j : Fin n) : Opens X := if h : j.1 ∈ I then ⟨O j, (hO _ h).1⟩ else ⊤
  have side (j : Fin n) (x : X) : x ∈ B j ↔ j.1 ∈ I → x ∈ O j := by by_cases h : j.1 ∈ I <;> simp [B, h]
  have eq : region {B} = (I : Set ℕ).pi O := by
    simp only [region, Finset.mem_singleton, exists_eq_left, side]
    exact Set.ext fun v => ⟨fun h j hj => h ⟨j, lt j hj⟩ hj, fun h j => h j⟩
  exact ⟨{B}, eq.ge, eq.le.trans le⟩

variable [BorelSpace X] [CompactSpace X]

variable (𝔪) in
theorem exists_tendsto_region {S : Set (ℕ → X)} (m : MeasurableSet S) :
    ∃ t : ∀ n, Finset (Fin n → Opens X), Tendsto (fun n => (sequenceLaw 𝔪).real (symmDiff (region (t n)) S)) atTop (𝓝 0) := by
  let d {n} (t : Finset (Fin n → Opens X)) := (sequenceLaw 𝔪).real (symmDiff (region t) S)
  have (n : ℕ) := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ t : Finset (Fin n → Opens X), d t) (Nat.one_div_pos_of_nat (n := n)))
  choose t best using this
  refine ⟨t, tendsto_zero_of_eventually_le (fun _ => measureReal_nonneg) fun ε pos => ?_⟩
  have pos : 0 < ε / 3 := by positivity
  obtain ⟨U, hU, isOpen, -, outer⟩ := m.exists_isOpen_diff_lt (measure_ne_top (sequenceLaw 𝔪) _) (ENNReal.ofReal_pos.2 pos).ne'
  obtain ⟨C, hC, closed, inner⟩ := m.exists_isClosed_diff_lt (measure_ne_top (sequenceLaw 𝔪) _) (ENNReal.ofReal_pos.2 pos).ne'
  filter_upwards [eventually_exists_between closed.isCompact isOpen (hC.trans hU),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pos] with n ⟨t', ge, le⟩ small
  have a : ⨅ t : Finset (Fin n → Opens X), d t ≤ d t' := ciInf_le ⟨0, forall_mem_range.2 fun _ => measureReal_nonneg⟩ t'
  have b : d t' ≤ ε / 3 + ε / 3 := (measureReal_union_le _ _).trans (add_le_add
    ((measureReal_mono (diff_subset_diff_left le)).trans (ENNReal.toReal_lt_of_lt_ofReal outer).le)
    ((measureReal_mono (diff_subset_diff_right ge)).trans (ENNReal.toReal_lt_of_lt_ofReal inner).le))
  exact (best n).le.trans (by linarith)

theorem tendsto_val_boxes {Z : ι → Set X → G.Sub} (h : AsympGrading F 𝔪 Z) (B : κ → Fin n → Opens X) (s : Finset κ) :
    Tendsto (fun i => val (s.sup fun k => box (Z i) (B k))) F
      (𝓝 ((Measure.pi fun _ => 𝔪).real (⋃ k ∈ s, univ.pi fun j => (B k j : Set X)))) := by
  induction n generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | nonempty
    · simpa [CompleteMetricLattice.val_bot] using tendsto_const_nhds
    · rw [eq_univ_of_forall (s := ⋃ k ∈ s, _) fun _ => mem_biUnion nonempty.choose_spec fun j => j.elim0, probReal_univ]
      exact tendsto_const_nhds.congr fun i => ((congrArg val (Finset.sup_const nonempty ⊤)).trans G.dim_eq).symm
  | succ n ih =>
    have lim := h.tendsto_val_rectangles (B := fun k => B k 0) (S := fun k => univ.pi fun j : Fin n => (B k j.succ : Set X))
      (fun k => (B k 0).isOpen.measurableSet) (fun k => .univ_pi fun j => (B k j.succ).isOpen.measurableSet) (ih fun k j => B k j.succ) s
    refine lim.mono_right (le_of_eq (congrArg _ (congrArg ENNReal.toReal ?_)))
    rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => 𝔪) 0).measure_preimage_equiv]
    congr 1
    ext w
    simp [Fin.forall_fin_succ, Fin.tail]

variable (𝔪 n) in
theorem measurePreserving_begin : MeasurePreserving (fun (w : ℕ → X) (j : Fin n) => w j) (sequenceLaw 𝔪) (.pi fun _ => 𝔪) :=
  ⟨by fun_prop, (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => 𝔪) Fin.val_injective).trans (Measure.infinitePi_eq_pi _)⟩

variable {𝓜 : Filter (Set X → ℝ → G.Sub)} {Z : ι → Set X → ℝ → G.Sub} (moving : IsMoving P 𝓜 𝔪)
include moving

theorem tendsto_val_mark (hZ : Tendsto Z F 𝓜) (u : ι → ℝ) (t : Finset (Fin n → Opens X)) :
    Tendsto (fun i => val (mark (Z i) t (u i))) F (𝓝 ((sequenceLaw 𝔪).real (region t))) := by
  rw [region_eq, (measurePreserving_begin 𝔪 n).measureReal_preimage
    (t.measurableSet_biUnion fun B _ => .univ_pi fun j => (B j).isOpen.measurableSet).nullMeasurableSet]
  exact tendsto_val_boxes (moving.along hZ u) id t

theorem tendsto_relVal_mark (hZ : Tendsto Z F 𝓜) (u : ι → ℝ) (t t' : Finset (Fin n → Opens X)) :
    Tendsto (fun i => relVal (mark (Z i) t (u i)) (mark (Z i) t' (u i))) F (𝓝 ((sequenceLaw 𝔪).real (region t \ region t'))) := by
  classical
  rw [measureReal_diff' (isOpen_region t').measurableSet, ← region_union]
  simpa only [relVal_eq_val_sup_sub, mark, Finset.sup_union] using
    (tendsto_val_mark moving hZ u (t ∪ t')).sub (tendsto_val_mark moving hZ u t')

theorem fine_box (B : Fin n → Opens X) : Fine P ⊤ ⊥ 𝓜 fun Z u => box (Z · u) B := by
  induction n with
  | zero => exact Algebraic.top.fine
  | succ n ih => exact (moving.tame (B 0).isOpen.measurableSet).left.inf (ih _).right

theorem fine_mark (t : Finset (Fin n → Opens X)) : Fine P ⊤ ⊥ 𝓜 fun Z u => mark Z t u := by
  induction t using Finset.cons_induction with
  | empty => exact Algebraic.bot.fine
  | cons B t _ ih => simpa only [mark, Finset.sup_cons] using (fine_box moving B).sup ih

variable [Group K] [CompactGroup K] [MulAction K X] [ContinuousSMul K X] {V : Frobenius P K}

theorem modLE_mark (moves : V.Moves atTop 𝓜) (g : K) (t t' : Finset (Fin n → Opens X)) :
    ModLE (V.pieces 𝓜 atTop g) ((sequenceLaw 𝔪).real (region t \ (g • ·) ⁻¹' region t'))
      (fun m => mark m.index t m.u) fun m => mark m.index t' m.next := by
  classical
  let back {n} (B : Fin n → Opens X) (j) : Opens X := ⟨(g • ·) ⁻¹' B j, (B j).2.preimage (continuous_const_smul g)⟩
  have one {n} (B : Fin n → Opens X) :
      ModLE (V.pieces 𝓜 atTop g) 0 (fun m => box (m.index · m.u) (back B)) fun m => box (m.index · m.next) B := by
    induction n with
    | zero => exact .of_le fun _ => le_rfl
    | succ n ih => exact (moves.modLE moving tendsto_id g (B 0).isOpen.measurableSet).tensor_inf (ih fun j => B j.succ)
  have all : ModLE (V.pieces 𝓜 atTop g) 0 (fun m => mark m.index (t'.image back) m.u) fun m => mark m.index t' m.next := by
    induction t' using Finset.induction with
    | empty => exact .of_le fun _ => bot_le
    | insert B t' _ ih =>
      have good := Frobenius.modGood_of_fine (V := V) (g := g) (fine_box moving (back B)) (fine_mark moving (t'.image back))
      simpa only [mark, Finset.image_insert, Finset.sup_insert] using (one B).sup ih good
  rw [show (g • ·) ⁻¹' region t' = region (t'.image back) by ext; simp [region, back]]
  have lim := tendsto_relVal_mark (F := V.pieces 𝓜 atTop g) (Z := (·.index)) moving Frobenius.tendsto_index (·.u) t (t'.image back)
  refine ModLE.trans_zero ?_ all
  exact .of_relVal (.of_tendsto lim)

end Block

end FontaineMazurTheory.Monodromy
