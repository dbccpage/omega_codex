import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Lattice
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.MarksNearFrobenius
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Barycentre.Main

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Metric

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {ι X K : Type} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {𝔪 : Measure X} [IsProbabilityMeasure 𝔪]
  [Group K] [CompactGroup K] [MulAction K X] [ContinuousSMul K X] {𝓜 : Filter (Set X → ℝ → G.Sub)}
  {V V' : Frobenius P K} {y : X → ℝ → G.Sub} {q 𝓠 : Filter ℕ} {F : Filter ι} {Z : ι → Set X → ℝ → G.Sub} {g : K}
  {Ω Ω' : Set X} {ε : ℝ}

open Frobenius

theorem IsMoving.fine_directIntegral (moving : IsMoving P 𝓜 𝔪) (hZ : Tendsto Z F 𝓜) {y : ι → X → ℝ → G.Sub}
    (tame : ∀ x, Fine P ⊤ ⊥ F (y · x)) (r : SimpleFunc X X) : Fine P ⊤ ⊥ F fun i => directIntegral (Z i) r (y i) := by
  unfold directIntegral
  induction r.range using Finset.cons_induction with
  | empty => exact Algebraic.bot.fine
  | cons x s _ ih =>
    simp only [Finset.sup_cons]
    exact (((moving.tame (r.measurableSet_fiber x)).comp hZ).left.inf (tame x).right).sup ih

theorem Frobenius.modSame_of_fine_of_base {R : ι → ℝ → G.Sub} (base : G.HasBaseCurve P) (h : Fine P ⊤ ⊤ F R) :
    ModSame (V.pieces F q g) (fun m => R m.index m.u) fun m => R m.index m.next := by
  refine modSame_of_distAt fun ε pos => ?_
  filter_upwards [fine_top_iff.1 h (ε / 100) (by positivity)] with i h
  obtain ⟨θ, hθ, h⟩ := h.every_prime base (by positivity)
  exact ⟨θ, hθ, .of_forall fun p u => by simpa [mul_div_cancel₀] using eventually_top.1 h u p 1⟩

variable [IsIsometricSMul K X]

theorem Frobenius.Moves.invariant_directIntegral (moves : V.Moves atTop 𝓜) (moving : IsMoving P 𝓜 𝔪) (hZ : Tendsto Z F 𝓜)
    {y : ι → X → ℝ → G.Sub} (tame : ∀ x, Fine P ⊤ ⊥ F (y · x))
    (same : ∀ (g : K) x, ModSame (V.pieces F atTop g) (fun m => y m.index x m.u) fun m => y m.index (g • x) m.next)
    {r : SimpleFunc X X} {ρ : ℝ} (hr : ∀ x, dist (r x) x ≤ ρ) (pos : 0 < ε)
    (near : ∀ x x', dist x x' ≤ 2 * ρ → ∀ᶠ i in F, ∀ u, relVal (y i x u) (y i x' u) ≤ ε / 3) :
    ∀ᶠ i in F, Invariant P ⊤ univ ε (directIntegral (Z i) r (y i)) := by
  let r' (g : K) := r.comp (g • ·) (continuous_const_smul g).measurable
  have grading (g) := moving.onPieces hZ V atTop g (·.u)
  have mid (g) : ModSame (V.pieces F atTop g)
      (fun m => dirSum (r' g).range (fun x => Z m.index (r' g ⁻¹' {x}) m.u) fun x => y m.index (g⁻¹ • x) m.u)
      fun m => dirSum r.range (fun x => Z m.index (r ⁻¹' {x}) m.next) fun x => y m.index x m.next := by
    rw [show (r' g).range = r.range from Finset.coe_injective (by
      simpa only [SimpleFunc.coe_range, r', SimpleFunc.coe_comp] using (MulAction.surjective g).range_comp r)]
    have m := (r' g).measurableSet_fiber
    exact .dirSum (fun x _ => moves.modSame moving hZ g (r.measurableSet_fiber x))
      (fun x _ => by simpa only [smul_inv_smul] using same g (g⁻¹ • x))
      (AsympGrading.upperLE_overlapMod (Z := fun m Ω => Z m.index Ω m.u) (grading g) (fun x _ => m x)
        (pairwiseDisjoint_fiber _ _) fun x _ => moving.modGood hZ (m x) (m x).compl)
  have close (g : K) (x) : dist (r x) (g⁻¹ • r' g x) ≤ 2 * ρ := by
    rw [two_mul]
    refine (dist_triangle_right _ _ x).trans (add_le_add (hr x) ?_)
    rw [← dist_smul g, smul_inv_smul]
    exact hr _
  rw [← mul_div_cancel₀ ε three_ne_zero]
  refine invariant_of_modLE (V := V) (by positivity) (moving.fine_directIntegral hZ tame r)
    (fun g => .trans_zero (.of_relVal fun c lt => ?_) (mid g).1) fun g => (mid g).2.zero_trans (.of_relVal fun c lt => ?_)
  · exact (grading g).eventually_relVal_dirSum r (r' g)
      (fun x => (tendsto_index.eventually (near _ _ (close g x))).mono fun _ h => h _) lt
  · exact (grading g).eventually_relVal_dirSum (r' g) r
      (fun x => (tendsto_index.eventually (near _ _ ((dist_comm ..).trans_le (close g x)))).mono fun _ h => h _) lt

theorem Frobenius.IsCoverFun.integrates (h : V.IsCoverFun y) (moving : IsMoving P 𝓜 𝔪) (moves : V.Moves atTop 𝓜) :
    Integrates P 𝓜 y := fun ε pos => by
  obtain ⟨ρ, hρ, near⟩ := Metric.uniformEquicontinuous_iff.1 h.continuous (ε / 3) (by positivity)
  exact ⟨ρ / 3, by positivity, fun r hr => moves.invariant_directIntegral moving tendsto_id (y := fun _ => y)
    (fun x => Algebraic.fine (h.tame x)) (h.congruent.modSame _) hr pos fun x x' le => .of_forall fun _ u =>
      (relVal_le_of_dist_le (near x x' (by linarith) u).le).1⟩

variable [𝔪.IsOpenPosMeasure]

theorem Integrates.congruent_of_good (h : Integrates P 𝓜 y) (moving : IsMoving P 𝓜 𝔪) (moves : V.Moves q 𝓜)
    (continuous : UniformEquicontinuous fun u x => y x u)
    (good : ∀ (ι : Type) (F : Filter ι) (Z : ι → Set X → ℝ → G.Sub), Tendsto Z F 𝓜 → ∀ g Ω, MeasurableSet Ω →
      ModGood (V.pieces F q g) (fun m => Z m.index Ω m.u) fun m => Z m.index Ωᶜ m.u)
    (rational : ∀ (ι : Type) (F : Filter ι) (R : ι → ℝ → G.Sub), Fine P ⊤ ⊤ F R → ∀ g,
      ModSame (V.pieces F q g) (fun m => R m.index m.u) fun m => R m.index m.next) : V.Congruent q y := by
  choose r hr using fun n : ℕ => exists_rounding X (Nat.one_div_pos_of_nat (n := n))
  have fine {ρ : ℝ} (pos : 0 < ρ) : ∀ᶠ n in atTop, ∀ x, dist (r n x) x ≤ ρ :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pos).mono fun n le x => (hr n x).trans le
  have := moving.neBot
  let F := (atTop : Filter ℕ).curry 𝓜
  have : F.NeBot := ⟨fun bot => by simpa using eventually_curry_iff.1 (eventually_false_iff_eq_bot.2 bot) |>.exists.choose_spec.exists⟩
  have hZ : Tendsto Prod.snd F 𝓜 := tendsto_snd.mono_left curry_le_prod
  have hR : Fine P ⊤ ⊤ F fun i => directIntegral i.2 (r i.1) y := fine_top_iff.2 fun ε pos =>
    have ⟨ρ, hρ, h⟩ := h ε pos
    eventually_curry_iff.2 ((fine hρ).mono fun n => h (r n))
  refine congruent_of_modSame (F := F) continuous fun g x => .of_neBot fun ne => ?_
  suffices both : ∀ ε > (0 : ℝ), (ModLE (V.pieces F q g) ε (fun m => y x m.u) fun m => y (g • x) m.next) ∧
      ModLE (V.pieces F q g) ε (fun m => y (g • x) m.next) fun m => y x m.u from
    ⟨.of_forall_gt fun ε pos => (both ε pos).1, .of_forall_gt fun ε pos => (both ε pos).2⟩
  intro ε pos
  obtain ⟨ρ, hρ, near⟩ := Metric.uniformEquicontinuous_iff.1 continuous _ (half_pos pos)
  have mb (x : X) : MeasurableSet (ball x (ρ / 2)) := measurableSet_ball
  have close (x : X) : ∀ᶠ n in atTop, ∀ x' ∈ ball x (ρ / 2), ∀ u, dist (y (r n x') u) (y x u) ≤ ε / 2 :=
    (fine (half_pos hρ)).mono fun n h x' mem u => (near _ _ (by linarith [dist_triangle (r n x') x' x, h x', mem_ball.1 mem]) u).le
  have onPieces {S T : ℕ → (Set X → ℝ → G.Sub) × ℝ → G.Sub} {b : ℝ} (u : Moment _ → ℝ)
      (h : ∀ c > b, ∀ᶠ n in atTop, ∀ᶠ i in 𝓜 ×ˢ (⊤ : Filter ℝ), relVal (S n i) (T n i) ≤ c) :
      ModLE (V.pieces F q g) b (fun m => S m.index.1 (m.index.2, u m)) fun m => T m.index.1 (m.index.2, u m) := .of_relVal fun c lt =>
    have : ∀ᶠ i in F, ∀ u, relVal (S i.1 (i.2, u)) (T i.1 (i.2, u)) ≤ c :=
      eventually_curry_iff.2 ((h c lt).mono fun _ => eventually_uniformly.1)
    (tendsto_index.eventually this).mono fun _ h => h _
  have lower (x u) := onPieces u fun c lt => (close x).mono fun n h =>
    moving.grading.eventually_relVal_dirSum_right (S := fun i => y x i.2) (y := fun i x => y x i.2) (r n) (mb x)
      (fun x' mem => .of_forall fun i => (relVal_le_of_dist_le (h x' mem i.2)).2) lt
  have upper (x u) := onPieces u fun c lt => (close x).mono fun n h =>
    moving.grading.eventually_relVal_dirSum_left (S := fun i => y x i.2) (y := fun i x => y x i.2) (r n) (mb x)
      (fun x' mem => .of_forall fun i => (relVal_le_of_dist_le (h x' mem i.2)).1) lt
  have inside := moves.modSame moving hZ g (mb (g • x))
  have outside := moves.modSame moving hZ g (mb (g • x)).compl
  have keeps := (moves.measurePreserving moving hZ ne).measureReal_preimage (mb (g • x)).nullMeasurableSet
  have lim := (moving.onPieces hZ V q g (·.u)).tendsto_relVal (mb x) (mb x).compl
  simp only [preimage_compl, Metric.preimage_smul_ball, inv_smul_smul] at inside outside keeps
  rw [diff_compl, inter_self] at lim
  have mass : 0 < 𝔪.real (ball x (ρ / 2)) := ENNReal.toReal_pos (measure_ball_pos 𝔪 _ (half_pos hρ)).ne' (measure_ne_top _ _)
  have same := rational _ _ _ hR g
  constructor <;> refine ModLE.cancel ?_ (good _ _ _ hZ g _ (mb x)) mass lim
  · exact ((((lower x (·.u)).trans_zero same.1).trans (upper (g • x) (·.next))).trans_zero
      (outside.2.tensor_sup .rfl)).mono (by rw [keeps]; linarith)
  · exact ((inside.1.tensor_inf .rfl).zero_trans (((lower (g • x) (·.next)).trans_zero same.2).trans
      (upper x (·.u)))).mono (by rw [keeps]; linarith)

theorem Integrates.isCoverFun (h : Integrates P 𝓜 y) (moving : IsMoving P 𝓜 𝔪) (moves : V.Moves atTop 𝓜)
    (continuous : UniformEquicontinuous fun u x => y x u) (tame : ∀ x, Tame P ⊤ (y x)) : V.IsCoverFun y :=
  ⟨continuous, tame, h.congruent_of_good moving moves continuous (fun _ _ _ hZ _ _ m => moving.modGood hZ m m.compl)
    fun _ _ _ hR _ => modSame_of_fine hR⟩

theorem Integrates.congruent {p : ℕ} (h : Integrates P 𝓜 y) (base : G.HasBaseCurve P) (moving : IsMoving P 𝓜 𝔪)
    (separated : Separated P 𝓜 (pure p)) (moves : V.Moves (pure p) 𝓜)
    (continuous : UniformEquicontinuous fun u x => y x u) : V.Congruent (pure p) y :=
  h.congruent_of_good moving moves continuous (fun _ _ _ hZ _ _ m => separated.modGood hZ m)
    fun _ _ _ hR _ => modSame_of_fine_of_base base hR

theorem Frobenius.IsExactCover.congruent {p : ℕ} {y : K → ℝ → G.Sub} (h : V.IsExactCover G 𝓠) (base : G.HasBaseCurve P)
    (hp : p.Prime) (separates : V.Separates G p {1}ᶜ) (hy : V.IsCoverFun y) : V.Congruent (pure p) y :=
  have ⟨_, moving, moves, h⟩ := h.marks
  (hy.integrates moving moves).congruent base moving (h p hp separates).1 (h p hp separates).2 hy.continuous

theorem Frobenius.Moves.relates {𝓜 : Filter (Set K → ℝ → G.Sub)} (moves : V.Moves atTop 𝓜) (moving : IsMoving P 𝓜 volume) :
    Relates P 𝓜 fun x y : K => x⁻¹ * y := by
  intro A B A' B' hA hB hA' hB' disj ε pos
  have compact {A B : Set K} (hA : IsClosed A) (hB : IsClosed B) : IsCompact (image2 (fun x y : K => x⁻¹ * y) A B) := by
    rw [← image_prod]; exact (hA.isCompact.prod hB.isCompact).image (by fun_prop)
  obtain ⟨δ, hδ, apart⟩ := disj.exists_cthickenings (compact hA hB) (compact hA' hB').isClosed
  set C := cthickening δ (image2 (fun x y : K => x⁻¹ * y) A B)
  have hC : IsClosed C := isClosed_cthickening
  obtain ⟨U, sub, isOpen, small⟩ := exists_isOpen_real_diff_lt volume hC.measurableSet (show 0 < ε / 3 by positivity)
  obtain ⟨α, hα, sub⟩ := hC.isCompact.exists_cthickening_subset_open isOpen sub
  obtain ⟨r, hr⟩ := exists_rounding K (lt_min hδ (half_pos hα))
  have rel (x x' k : K) : dist (x⁻¹ * k) (x'⁻¹ * k) = dist x x' := by rw [dist_mul_right, dist_inv_inv]
  have thick {A B : Set K} {x k : K} (hx : x ∈ A) (hk : k ∈ B) : (r x)⁻¹ * k ∈ cthickening δ (image2 (fun x y : K => x⁻¹ * y) A B) :=
    mem_cthickening_of_dist_le _ _ _ _ (mem_image2_of_mem hx hk) ((rel ..).trans_le ((hr x).trans (min_le_left ..)))
  have m (x : K) : MeasurableSet ((x⁻¹ * ·) ⁻¹' C) := measurable_const_mul _ hC.measurableSet
  let F := (𝓜 ×ˢ 𝓜) ×ˢ (⊤ : Filter ℝ)
  have first : Tendsto (fun i => i.1.1) F 𝓜 := tendsto_fst.comp tendsto_fst
  have second : Tendsto (fun i Ω u => i.1.2 Ω (u + i.2)) F (shifts 𝓜) := tendsto_shifts (tendsto_snd.comp tendsto_fst) _
  have left := moving.along (first.comp (tendsto_fst (g := (⊤ : Filter ℝ)))) Prod.snd
  have right := moving.shifts.along (second.comp (tendsto_fst (g := (⊤ : Filter ℝ)))) Prod.snd
  have invariant := moves.invariant_directIntegral moving first (y := fun i x u => i.1.2 ((x⁻¹ * ·) ⁻¹' C) (u + i.2))
    (fun x => (moving.shifts.tame (m x)).comp second)
    (fun g x => by simpa only [preimage_preimage, smul_eq_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left] using
      moves.shifts.modSame moving.shifts second g (m (g • x))) hr pos
    fun x x' le => eventually_uniformly.1 <| (right.tendsto_relVal (m x) (m x')).eventually_le_const <| small.trans_le' <| by
      rw [← (measurePreserving_mul_left volume x'⁻¹).measureReal_preimage (isOpen.measurableSet.diff hC.measurableSet).nullMeasurableSet]
      exact measureReal_mono fun k hk => ⟨sub (mem_cthickening_of_dist_le _ _ _ C hk.1
        (by rw [rel, dist_comm]; linarith [min_le_right δ (α / 2)])), hk.2⟩
  have lt (Ω : Set K) : ε / 2 * volume.real Ω < ε := (mul_le_of_le_one_right (half_pos pos).le measureReal_le_one).trans_lt (half_lt_self pos)
  have lower := left.eventually_relVal_dirSum_right (y := fun i x => i.1.1.2 ((x⁻¹ * ·) ⁻¹' C) (i.2 + i.1.2)) r hA.measurableSet
    (fun x hx => (right.mono hB.measurableSet (m (r x)) fun k hk => thick hx hk).eventually_le (half_pos pos)) (lt _)
  have upper := left.eventually_relVal_dirSum_left (y := fun i x => i.1.1.2 ((x⁻¹ * ·) ⁻¹' C) (i.2 + i.1.2)) r hA'.measurableSet
    (fun x hx => (right.mono (m (r x)) hB'.measurableSet.compl fun k mem hk =>
      apart.notMem_of_mem_left mem (thick hx hk)).eventually_le (half_pos pos)) (lt _)
  exact (eventually_uniformly.1 (invariant.and (eventually_uniformly.1 (lower.and upper)))).mono fun Z h c => ⟨_, h c⟩

end FontaineMazurTheory.Monodromy
