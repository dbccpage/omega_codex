import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.FrobeniusFilter

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Metric

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {ι X K : Type} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {𝔪 : Measure X} [IsProbabilityMeasure 𝔪]
  [Group K] [CompactGroup K] [MulAction K X] [ContinuousSMul K X] {𝓜 : Filter (Set X → ℝ → G.Sub)}
  {V V' : Frobenius P K} {y : X → ℝ → G.Sub} {q 𝓠 : Filter ℕ} {F : Filter ι} {Z : ι → Set X → ℝ → G.Sub} {g : K}
  {Ω Ω' : Set X} {ε : ℝ}

variable (𝔪) in
theorem exists_isOpen_real_diff_lt (m : MeasurableSet Ω) (pos : 0 < ε) : ∃ U ⊇ Ω, IsOpen U ∧ 𝔪.real (U \ Ω) < ε :=
  have ⟨U, sub, isOpen, _, lt⟩ := m.exists_isOpen_diff_lt (measure_ne_top 𝔪 _) (ENNReal.ofReal_pos.2 pos).ne'
  ⟨U, sub, isOpen, ENNReal.toReal_lt_of_lt_ofReal lt⟩

variable (𝔪) in
theorem exists_isClosed_real_diff_lt (m : MeasurableSet Ω) (pos : 0 < ε) : ∃ A ⊆ Ω, IsClosed A ∧ 𝔪.real (Ω \ A) < ε :=
  have ⟨A, sub, closed, lt⟩ := m.exists_isClosed_diff_lt (measure_ne_top 𝔪 _) (ENNReal.ofReal_pos.2 pos).ne'
  ⟨A, sub, closed, ENNReal.toReal_lt_of_lt_ofReal lt⟩

theorem relVal_le_of_dist_le {S T : G.Sub} (h : dist S T ≤ ε) : relVal S T ≤ ε ∧ relVal T S ≤ ε := by
  rw [dist_eq_relVal_add_relVal] at h
  constructor <;> linarith [relVal_nonneg S T, relVal_nonneg T S]

variable (𝓜) in
def shifts : Filter (Set X → ℝ → G.Sub) := (𝓜 ×ˢ (⊤ : Filter ℝ)).map fun i Ω u => i.1 Ω (u + i.2)

theorem tendsto_shifts (hZ : Tendsto Z F 𝓜) (c : ι → ℝ) : Tendsto (fun i Ω u => Z i Ω (u + c i)) F (shifts 𝓜) :=
  tendsto_map.comp (hZ.prodMk (tendsto_top (f := c)))

protected theorem IsMoving.shifts (h : IsMoving P 𝓜 𝔪) : IsMoving P (shifts 𝓜) 𝔪 :=
  have := h.neBot
  .of_indexed (fun _ m => ((h.tame m).comp tendsto_fst).shift Prod.snd) (h.along (tendsto_fst.comp tendsto_fst) _)

theorem IsMoving.onPieces (h : IsMoving P 𝓜 𝔪) (hZ : Tendsto Z F 𝓜) (V : Frobenius P K) (q : Filter ℕ) (g : K) (u : Moment ι → ℝ) :
    AsympGrading (V.pieces F q g) 𝔪 fun x Ω => Z x.index Ω (u x.1) := h.along (hZ.comp Frobenius.tendsto_index) _

theorem IsMoving.modGood (h : IsMoving P 𝓜 𝔪) (hZ : Tendsto Z F 𝓜) (m : MeasurableSet Ω) (m' : MeasurableSet Ω') :
    ModGood (V.pieces F atTop g) (fun m => Z m.index Ω m.u) fun m => Z m.index Ω' m.u :=
  Frobenius.modGood_of_fine (A := (Z · Ω)) (B := (Z · Ω')) ((h.tame m).comp hZ) ((h.tame m').comp hZ)

theorem Separated.modGood (h : Separated P 𝓜 q) (hZ : Tendsto Z F 𝓜) (m : MeasurableSet Ω) :
    ModGood (V.pieces F q g) (fun m => Z m.index Ω m.u) fun m => Z m.index Ωᶜ m.u := by
  refine Frobenius.BoundOn.upperLE (cost := fun m δ => contact δ (Z m.index Ω m.u) (Z m.index Ωᶜ m.u)) (fun η pos => ?_) .univ univ_mem
  filter_upwards [hZ.eventually (h m η pos)] with i h
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  filter_upwards [h] with p h u d hd
  have t : 0 < θ * exp u := by positivity
  rw [V.above_univ] at hd
  exact ((contact_mono (smul_nonneg t.le hd.1) (smul_le_smul_of_nonneg_left hd.2 t.le) ..).trans (h u _ t)).trans_eq (by ring)

theorem Separated.eventually_overlapMod_le {κ : Type*} {s : Finset κ} {A : κ → Set X} (h : Separated P 𝓜 q)
    (moving : IsMoving P 𝓜 𝔪) (m : ∀ k ∈ s, MeasurableSet (A k)) (disj : (s : Set κ).PairwiseDisjoint A) (pos : 0 < ε) :
    ∀ᶠ Z in 𝓜, ∀ᶠ p : ℕ in q, ∀ u, ∀ t > (0 : ℝ), overlapMod (t • P p) s (fun k => Z (A k) u) ≤ ε * (t * log p) := by
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos (s.card + 1)
  filter_upwards [eventually_uniformly.1 (moving.grading.eventually_overlapMod_le m disj hη),
    (eventually_all_finset s).2 fun k hk => h (m k hk) η hη] with Z le h
  filter_upwards [(eventually_all_finset s).2 h] with p h u t ht
  refine (le u _ (depth_nonneg P p ht.le)).trans ?_
  grw [Finset.sum_le_card_nsmul s _ _ fun k hk => h k hk u t ht, size_smul, size_prime_le_log, ← small]
  rw [nsmul_eq_mul]; linarith

namespace Frobenius

protected theorem Moves.shifts (h : V.Moves q 𝓜) : V.Moves q (shifts 𝓜) := fun _ _ _ hC hΩ hΩ' maps ε pos => by
  rw [shifts, eventually_map, eventually_uniformly]
  filter_upwards [h hC hΩ hΩ' maps ε pos] with Z ⟨θ, hθ, h⟩ c
  refine ⟨θ * exp c, by positivity, h.mono fun p h u => ?_⟩
  rw [show θ * exp c * exp u = θ * exp (u + c) by rw [exp_add]; ring, add_right_comm]
  exact h (u + c)

theorem Moves.modLE_of_isClosed (moves : V.Moves q 𝓜) (hZ : Tendsto Z F 𝓜) (closed : IsClosed Ω) (isOpen : IsOpen Ω')
    (maps : ∀ x ∈ Ω, g • x ∈ Ω') : ModLE (V.pieces F q g) 0 (fun m => Z m.index Ω m.u) fun m => Z m.index Ω' m.next := by
  have : ∀ᶠ k in 𝓝 g, ∀ x ∈ Ω, k • x ∈ Ω' := closed.isCompact.eventually_forall_of_forall_eventually fun x hx =>
    (continuous_smul.tendsto (g, x)).eventually_mem (isOpen.mem_nhds (maps x hx))
  obtain ⟨C, nhds, hC, sub⟩ := exists_mem_nhds_isClosed_subset this
  refine (boundOn_of_total fun η pos => ?_).modLE hC.measurableSet nhds
  exact hZ.eventually (moves hC closed isOpen (fun _ h => sub h) η pos)

theorem moves_of_modLE (h : ∀ (g : K) (Ω Ω' : Set X), IsClosed Ω → IsOpen Ω' → (∀ x ∈ Ω, g • x ∈ Ω') →
    ModLE (V.pieces F q g) 0 (fun m => Z m.index Ω m.u) fun m => Z m.index Ω' m.next) : V.Moves q (F.map Z) :=
  fun _ Ω Ω' hC hΩ hΩ' maps _ pos => eventually_map.2 <|
    (lengthMod_le_of_modLE hC le_rfl pos fun g hg => h g Ω Ω' hΩ hΩ' (maps g hg)).mono fun _ h => (eventually_mem_nhdsWithin.and h).exists

theorem Moves.modLE (moves : V.Moves q 𝓜) (moving : IsMoving P 𝓜 𝔪) (hZ : Tendsto Z F 𝓜) (g : K) (m : MeasurableSet Ω) :
    ModLE (V.pieces F q g) 0 (fun m => Z m.index ((g • ·) ⁻¹' Ω) m.u) fun m => Z m.index Ω m.next := by
  refine .of_forall_gt fun ε pos => ?_
  have m' := (continuous_const_smul g).measurable m
  obtain ⟨A, sub, closed, small⟩ := exists_isClosed_real_diff_lt 𝔪 m' (half_pos pos)
  obtain ⟨U, sub', isOpen, small'⟩ := exists_isOpen_real_diff_lt 𝔪 m (half_pos pos)
  refine (((ModLE.of_relVal ?_).trans_zero (moves.modLE_of_isClosed hZ closed isOpen fun x hx => sub' (sub hx))).trans
    (.of_relVal ?_)).mono ((add_le_add small.le small'.le).trans_eq (add_halves _))
  · exact .of_tendsto ((moving.onPieces hZ V q g (·.u)).tendsto_relVal m' closed.measurableSet)
  · exact .of_tendsto ((moving.onPieces hZ V q g (·.next)).tendsto_relVal isOpen.measurableSet m)

theorem Moves.measurePreserving (moves : V.Moves q 𝓜) (moving : IsMoving P 𝓜 𝔪) (hZ : Tendsto Z F 𝓜)
    (ne : (V.pieces F q g).NeBot) : MeasurePreserving (g • ·) 𝔪 𝔪 := by
  have hg := (continuous_const_smul (T := X) g).measurable
  have le {Ω} (m : MeasurableSet Ω) : 𝔪.real ((g • ·) ⁻¹' Ω) - 𝔪.real Ω ≤ 0 := (moves.modLE moving hZ g m).val_sub.le
    (((moving.onPieces hZ V q g (·.u)).tendsto_val (hg m)).sub ((moving.onPieces hZ V q g (·.next)).tendsto_val m))
  refine ⟨hg, Measure.ext fun Ω m => ?_⟩
  have ge := le m.compl
  rw [preimage_compl, measureReal_compl m, measureReal_compl (hg m)] at ge
  rw [Measure.map_apply hg m, ← measureReal_eq_measureReal_iff]
  linarith [le m]

theorem Moves.measurePreserving_of_mem (moves : V.Moves atTop 𝓜) (moving : IsMoving P 𝓜 𝔪) (mem : g ∈ V.support) :
    MeasurePreserving (g • ·) 𝔪 𝔪 :=
  have := moving.neBot
  moves.measurePreserving moving tendsto_id (neBot_pieces mem)

theorem Moves.modSame (moves : V.Moves q 𝓜) (moving : IsMoving P 𝓜 𝔪) (hZ : Tendsto Z F 𝓜) (g : K) (m : MeasurableSet Ω) :
    ModSame (V.pieces F q g) (fun m => Z m.index ((g • ·) ⁻¹' Ω) m.u) fun m => Z m.index Ω m.next :=
  .of_neBot fun ne => (moves.modLE moving hZ g m).same <| .of_tendsto <| sub_self (𝔪.real Ω) ▸
    ((moving.onPieces hZ V q g (·.next)).tendsto_val m).sub
      (((moving.onPieces hZ V q g (·.u)).push (moves.measurePreserving moving hZ ne)).tendsto_val m)

omit [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] [ContinuousSMul K X] [MetricSpace X] in
theorem Congruent.modSame (h : V.Congruent q y) (F : Filter ι) (g : K) (x : X) :
    ModSame (V.pieces F q g) (fun m => y x m.u) fun m => y (g • x) m.next := by
  have both : UpperLE (V.pieces F q g)
      (fun w => dist ((y x w.u).red w.depth) ((y (g • x) w.next).red w.depth) / size w.depth) 0 := .of_forall_gt fun ε pos => by
    obtain ⟨ρ, hρ, h⟩ := h ε pos
    refine BoundOn.upperLE (cost := fun m δ => dist ((y x m.u).red δ) ((y (g • x) m.next).red δ))
      (fun η pos => .of_forall fun _ => ?_) measurableSet_closedBall (closedBall_mem_nhds g hρ)
    obtain ⟨θ', hθ', h⟩ := h η pos
    filter_upwards [Ioc_mem_nhdsGT hθ'] with θ ⟨hθ, le⟩
    exact h.mono fun p h u => h u g x _ ⟨by positivity, by gcongr⟩
  simp only [dist_red] at both
  exact ⟨both.mono (fun w => w.div_le (le_add_of_nonneg_right (lengthMod_nonneg ..))) le_rfl,
    both.mono (fun w => w.div_le (le_add_of_nonneg_left (lengthMod_nonneg ..))) le_rfl⟩

theorem congruent_of_modSame [F.NeBot] (continuous : UniformEquicontinuous fun u x => y x u)
    (h : ∀ (g : K) (x : X), ModSame (V.pieces F q g) (fun m => y x m.u) fun m => y (g • x) m.next) : V.Congruent q y := by
  borelize X
  intro ε pos
  have e : 0 < ε / 4 := by positivity
  obtain ⟨α, hα, near⟩ := Metric.uniformEquicontinuous_iff.1 continuous _ e
  obtain ⟨β, hβ, act⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous (continuous_smul (M := K) (X := X))) α hα
  obtain ⟨ρ, hρ, small⟩ := exists_pos_mul_lt (lt_min hα hβ) 2
  obtain ⟨ltα, ltβ⟩ := lt_min_iff.1 small
  have moved {g g' : K} {x x' : X} (hg : dist g g' ≤ 2 * ρ) (hx : dist x x' ≤ ρ) (u) : dist (y (g • x) u) (y (g' • x') u) ≤ ε / 4 :=
    (near _ _ (@act (g, x) (g', x') (max_lt (hg.trans_lt ltβ) (hx.trans_lt (by linarith)))) u).le
  obtain ⟨s, hs⟩ := exists_rounding K hρ
  obtain ⟨r, hr⟩ := exists_rounding X hρ
  refine ⟨ρ, hρ, fun η hη => ?_⟩
  have key (k : K) (x : X) : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ p : ℕ in q, ∀ u, ∀ t ∈ Icc 0 (θ * exp u),
      ∀ d ∈ Icc 0 (V.above p (closedBall k (2 * ρ))),
      dist ((y x u).red (t • d)) ((y (k • x) (u + log p)).red (t • d)) ≤ t * (ε / 2 * size d + η * log p) := by
    have rel {g} (hg : g ∈ closedBall k (2 * ρ)) (m : Moment ι) := relVal_le_of_dist_le (moved hg ((dist_self x).trans_le hρ.le) m.next)
    have le := boundOn_of_modLE isClosed_closedBall e.le fun g hg => (h g x).1.zero_trans (.of_forall fun m => (rel hg m).1)
    have ge := boundOn_of_modLE isClosed_closedBall e.le fun g hg => (ModLE.of_forall fun m => (rel hg m).2).trans_zero (h g x).2
    obtain ⟨i, le, ge⟩ := ((le _ (half_pos hη)).and (ge _ (half_pos hη))).exists
    filter_upwards [le, ge, self_mem_nhdsWithin] with θ le ge (hθ : 0 < θ)
    filter_upwards [le, ge] with p le ge u t ht d hd
    rw [dist_red]
    exact (add_le_add (lengthMod_le_of_larger hd.1 ht (by positivity) (le u d hd))
      (lengthMod_le_of_larger hd.1 ht (by positivity) (ge u d hd))).trans_eq (by ring)
  obtain ⟨θ, hθ, key⟩ := (eventually_mem_nhdsWithin.and ((eventually_all_finset (s.range ×ˢ r.range)).2 fun a _ => key a.1 a.2)).exists
  refine ⟨θ, hθ, ((eventually_all_finset _).2 key).mono fun p key u g x t ht d hd => ?_⟩
  have mid := key (s g, r x) (Finset.mk_mem_product (s.mem_range_self g) (r.mem_range_self x)) u t ht d
    ⟨hd.1, hd.2.trans (V.above_mono p measurableSet_closedBall measurableSet_closedBall
      (closedBall_subset_closedBall' (by rw [dist_comm]; linarith [hs g])))⟩
  have hδ := smul_nonneg ht.1 hd.1
  have side {S T : G.Sub} (h : dist S T ≤ ε / 4) := (Bundle.Sub.dist_red_le hδ S T).trans (mul_le_mul_of_nonneg_left h (size_nonneg hδ))
  refine ((dist_triangle4 ..).trans (add_le_add_three (side (near x (r x) (by rw [dist_comm]; linarith [hr x]) u).le) mid
    (side (moved (by linarith [hs g]) (hr x) _)))).trans_eq ?_
  rw [size_smul]; ring

end Frobenius

end FontaineMazurTheory.Monodromy
