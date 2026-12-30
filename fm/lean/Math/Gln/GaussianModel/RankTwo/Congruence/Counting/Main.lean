import Gln.GaussianModel.RankTwo.Congruence.Counting.ChainWitnesses
import Gln.GaussianModel.RankTwo.Congruence.Counting.SinglePrime

noncomputable section
namespace RankTwoForms.Congruence.Count
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology MeasureTheory Leaf Leaf.Column Rows Finset
open Lattices hiding move Lat
section
variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Leaf.Line τ F} {𝓛 : Leaf 𝒜} (T : Setting K 𝓛) {S : Set Site}

theorem hasHull_of_le {P : Type} {w : Weight P} {M : K.Mod Unit} {A I : P → K.Sub Unit} [HasLim A] [HasLim I] {r κ θ Λ x : ℝ} (m : Lies S M)
    (a : ∀ z, On S (A z)) (i : ∀ z, On Sᶜ (I z)) (h : x ≤ unitHull w r κ M (fun z => A z ⊔ I z) θ Λ) : HasHull w Λ r κ M A (sampledSystem₂ ⊤ I) θ x := by
  intro J _ S' m' a' j e
  obtain ⟨g, -, e⟩ := sample_eq_iff.1 e.symm
  simp only [top_inf_eq] at e
  obtain ⟨R, l, c, m⟩ := Lies.exists_countable (Lies.inter m m')
  obtain ⟨R', l', c', -, a⟩ := exists_countable_sites (Class.top _) fun z => On.inter (a z) (a' z)
  obtain ⟨T, k, t, -, i⟩ := exists_countable_sites (Class.top _) fun z => On.inter (i z) (on_perm.1 (e z ▸ j z))
  have l := Set.subset_inter_iff.1 (Set.union_subset l l')
  rw [Set.subset_inter_iff] at k
  obtain ⟨u, p, q⟩ := Site.exists_glue₂ (c.union c') t 1 g (disjoint_compl_right.mono l.1 k.1)
    (by simpa using (disjoint_compl_right.mono l.2 (Set.image_subset_iff.2 k.2)))
  rw [unitHull, ← w.hullAt_move u] at h
  simpa only [unitHull, Hom.map_sup, Lies.fixed (Lies.inl m) p, On.fixed (On.inr (a _)) p, On.congr (i _) q, e] using h

theorem exists_marked_copy (c : S.Countable) (V : Marked 𝓛) : ∃ W : Marked 𝓛, Disjoint S W.sites ∧ (∃ σ, T.V.tube W = fun z => perm σ (T.V.tube V z)) ∧
    sampledSystem₂ ⊤ (T.V.tube W) = sampledSystem₂ ⊤ (T.V.tube V) ∧ ∀ v n, T.Sized V v n → T.Sized W v n :=
  ⟨V.fresh c, V.disjoint_fresh c, ⟨_, T.V.tube_copy ..⟩, T.V.sample_tube_disjointCopy V c, fun _ _ h => ⟨h.pos, by simpa using h.rank, h.sharp.fresh c⟩⟩

omit [ValuedField K] in
theorem exists_kernel_copy (c : S.Countable) (I : G × Pt → K.Sub Unit) [h : HasLim I] : ∃ (J : _) (_ : HasLim J) (R : Set Site), Disjoint S R ∧
    (∀ z, On R (J z)) ∧ (∃ σ, J = fun z => perm σ (I z)) ∧ sampledSystem₂ ⊤ J = sampledSystem₂ ⊤ I := by
  obtain ⟨R, r, o⟩ := h.out
  obtain ⟨σ, d⟩ := Site.exists_disjoint r c
  exact ⟨fun z => perm σ (I z), inferInstance, _, d, fun z => On.image (o z) σ, ⟨σ, rfl⟩, by simpa only [Lax.map_top] using sampled_perm σ ⊤ I⟩

theorem prob_over {U : Set Lattices.Lat} (m : MeasurableSet U) :
    (tubes T.𝒰 (T.S.point T.ρ)).prob (Prod.fst ⁻¹' (neighbour T.V.p ⁻¹' U)) = volume.real U := by
  rw [← Weight.mass_restrict, Weight.mass, restrict_tubes, Weight.const, Weight.mass_restrict, Weight.const, Weight.IsMean.mass_eq, mul_one, mul_one]
  exact (mean_neighbour T.le T.V.p (U.indicator 1) (measurable_one.indicator m) ((Bdd.const 1).indicator U)).trans (integral_indicator_one m)

theorem exists_depth {α : Type} [Finite α] (x : α → ℝ) {θ : ℝ} (p : 0 < θ) : ∃ e > 0, e ≤ θ ∧ ∀ a, e * x a ≤ θ :=
  ((eventually_le_nhds p).and (eventually_all.2 fun a => ((continuous_mul_const (x a)).tendsto' 0 0 (zero_mul _)).eventually (ge_mem_nhds p))).exists_gt

theorem Splits.compl {U} (h : Splits U) : Splits Uᶜ := by
  refine ⟨h.measurable.compl, ?_, ?_⟩ <;> rw [probReal_compl_eq_one_sub h.measurable] <;> linarith [h.pos, h.lt]

end

theorem sides_of_splits [ColumnsHalf] {n₁ n₂ B ε : ℝ} (p₁ : 0 < n₁) (p₂ : 0 < n₂) (B0 : 0 ≤ B) (ε0 : 0 < ε) : ∃ Λ ≥ 1, ∃ θ ∈ Set.Ioc (0 : ℝ) 1, ∃ η > 0,
    ∀ {I : Type} {τ : I → Scale} {F K : I → Lin} [∀ i, Tensor (F i)] [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {𝒜 : ∀ i, Leaf.Line (τ i) (F i)}
      {𝓛 : ∀ i, Leaf (𝒜 i)} {l : Filter I} {S : Primes K 𝓛 l n₁ n₂} {X r κ M s d δ V C U}, S.IsFar X r κ M s d B δ → S.IsRow V θ η → Splits U →
      (∀ U' ∈ [U, Uᶜ], S.IsColumn C U' η) → ∀ e > 0, ∀ᶠ i in l, S.Sides V C X r κ i (M i true) (d i) U e Λ (6 * δ + ε) := by
  obtain ⟨γ, γ0, count⟩ := counting ε0
  obtain ⟨Λ, Λ1, count⟩ := ((eventually_ge_atTop 1).and count).exists
  obtain ⟨η, cmp, η0, η1⟩ := ((compares p₁ p₂ B0 (zero_le_one.trans Λ1) γ0 two_pos).and (Ioc_mem_nhdsGT (lt_min one_pos γ0))).exists
  obtain ⟨θ, cmp, θ0, θ1⟩ := (cmp.and (Ioc_mem_nhdsGT one_pos)).exists
  rw [le_min_iff] at η1
  refine ⟨Λ, Λ1, θ, ⟨θ0, θ1⟩, η, η0, fun {I τ F K _ _ _ 𝒜 𝓛 l S X r κ M s d δ V₁ C₁ U} far row₁ sp col₁ e e0 => ?_⟩
  obtain ⟨V₀, row₀, col₀⟩ := far.blocks U sp θ ⟨θ0, θ1⟩ η η0 Λ Λ1
  obtain ⟨cell, rfl, mem⟩ : ∃ cell : Lattices.Lat → Fin 2, cell ⁻¹' {0} = U ∧ ∀ j, cell ⁻¹' {j} ∈ [U, Uᶜ] := by
    classical exact ⟨fun x => if x ∈ U then 0 else 1, by simp +contextual [Set.ext_iff]⟩
  choose C₀ col₀ hull using fun j => col₀ _ (mem j)
  replace sp j : Splits (cell ⁻¹' {j}) := (List.mem_pair.1 (mem j)).elim (· ▸ sp) (· ▸ sp.compl)
  let V k := cond k V₁ V₀
  let C k j := cond k C₁ (C₀ j)
  have row : ∀ k, S.IsRow (V k) θ η := Bool.rec row₀ row₁
  have col : ∀ k j, S.IsColumn (C k j) (cell ⁻¹' {j}) η := Bool.rec col₀ fun j => col₁ _ (mem j)
  have sized k j : ∀ᶠ i in l, (sampledSystem₂ ⊤ ((C k j).kernel i)).HasRank (S.w i) (C k j).rank :=
    (col k j).rebased.elim fun _ h => h.mono fun _ => hasRank_rebased
  obtain ⟨e₂, q₂, l₂, fine₂⟩ := exists_depth (fun k : _ × _ => Λ ^ (Λ / ((C k.1 k.2).degree * (C k.1 k.2).rank) + 1)) (lt_min η0 e0)
  obtain ⟨e₁, q₁, l₁, fine₁⟩ := exists_depth (fun k => Λ ^ (Λ / ((V k).degree * (V k).rank) + 1)) (lt_min θ0 q₂)
  obtain ⟨h, rule, bs⟩ := far.rule
  filter_upwards [cmp sp row col rule q₁ q₂, bs, far.pos, far.types η ⟨η0, η1.1⟩, far.tendsto_d.eventually (ge_mem_nhds (mul_pos γ0 p₂)),
    eventually_all.2 fun b => far.flat b e₁ q₁ _ (lt_min γ0 ε0), eventually_all.2 fun j => eventually_all.2 fun b => hull j b,
    eventually_all.2 fun k => eventually_all.2 (sized k), row₁.sized, row₀.sized] with i cmp bs κ0 t md flat hull sc ⟨Z₁, z₁, s₁⟩ ⟨Z₀, z₀, s₀⟩
  obtain ⟨_, _, -, x, ⟨b₁, -⟩, ⟨b₂, -⟩, -⟩ := t.typed
  have r0 := x.pos
  obtain ⟨R, c, om⟩ := exists_lies_family (M i)
  replace c := c.union (X i).countable
  obtain ⟨W₁, d₁, k₁⟩ := exists_marked_copy (S.T i) c Z₁
  obtain ⟨W₀, d₀, k₀⟩ := exists_marked_copy (S.T i) (c.union W₁.countable) Z₀
  simp only [z₁, z₀] at k₁ k₀
  choose N _ Q dN oN cN eN using fun Z : Near K => exists_kernel_copy ((c.union W₁.countable).union W₀.countable) (Z.kernel i)
  let W k := cond k W₁ W₀
  simp only [Set.disjoint_union_left] at d₁ d₀ dN
  have dW : ∀ k, Disjoint R (W k).sites ∧ Disjoint (X i).sites (W k).sites := Bool.rec d₀.1 d₁
  have dWN Z : ∀ k, Disjoint (W k).sites (Q Z) := Bool.rec (dN Z).2 (dN Z).1.2
  have sW : ∀ k, (S.T i).Sized (W k) (V k).rank fun _ => η := Bool.rec (k₀.2.2 _ _ s₀) (k₁.2.2 _ _ s₁)
  let Y j k : Congruence.Block (K i) (G × Pt) × Congruence.Block (K i) (G × Pt) := (⟨(S.T i).V.tube (W k), (V k).rank, (V k).degree, min θ e₂, e₁⟩,
    ⟨N (C k j), (C k j).rank, (C k j).degree, min η e, e₂⟩)
  have prob j : (S.w i).prob ((fun z => cell (neighbour (S.T i).V.p z.1)) ⁻¹' {j}) = _ := prob_over (S.T i) (sp j).measurable
  have on {Z : Marked (𝓛 i)} {Q} (d : Disjoint Z.sites Q) z := On.compl ((S.T i).V.on_tube Z z) d.symm
  have on' Z z : On (Marked.sites Z)ᶜᶜ ((S.T i).V.tube Z z) := on disjoint_compl_right z
  have oN' Z z : On (Q Z)ᶜᶜ (N Z z) := On.compl (oN Z z) disjoint_compl_left
  have counts b {a} (le : min γ ε ≤ a) :
      Counts (S.w i) (fun z => cell (neighbour (S.T i).V.p z.1)) Λ (fun j => .range (Y j)) (r i) (κ i) (M i b) (S.tube X i) (cond b δ 0 + a) γ := by
    refine ⟨b.rec b₂ b₁, fun j => Set.forall_mem_range.2 fun k => ⟨.of_compl (Lies.compl (om b) (dW k).1.symm) (on (dW k).2) (on' _),
        .of_compl (Lies.compl (om b) (dN _).1.1.1.symm) (on (dN _).1.1.2) (oN' _),
        .of_compl (Lies.compl (om b) (dN _).1.1.1.symm) (fun z => Class.sup _ (on (dN _).1.1.2 z) (on (dWN _ k) z)) (oN' _)⟩,
      (hasRank_tube x).le.sub (Samp.isSub_sampled_of_le le_top),
      ⟨e₁, q₁, fun j => Set.forall_mem_range.2 fun k => ⟨le_rfl, l₁.trans (min_le_right ..)⟩, by grw [← le]; exact flat b⟩, fun j => ⟨_, ⟨false, rfl⟩, ?_⟩⟩
    have := V₀.rank_pos; have := V₀.degree_pos; have := (C₀ j).rank_pos; have := (C₀ j).degree_pos
    simp only [Y, V, W, C, Bool.cond_false, Congruence.Block.sys, eN, k₀.2.1, prob]
    grw [← η1.2]; exact hull j b
  obtain ⟨h₁, h₂, h₃⟩ := count (V := (Y 0 true).1) (C := (Y 0 true).2) (B := fun j => .range (Y j))
    ⟨inferInstance, fun j => (sp j).pos.trans_eq (prob j).symm, r0, κ0,
    fun j => Set.forall_mem_range.2 fun k => ⟨⟨(V k).rank_pos, (V k).degree_pos, hasRank_tube (sW k), q₁, fine₁ k⟩,
      ⟨(C k j).rank_pos, (C k j).degree_pos, (sc k j).congr (congrArg _ (eN _)), q₂, fine₂ (k, j)⟩, min_le_right ..⟩,
    fun b => counts b (min_le_left ..), cmp W _ (far.measurable i) bs t md (fun k => ⟨sW k, (dW k).2, fun b => Lies.compl (om b) (dW k).1.symm⟩) d₀.2
      fun j => Set.forall_mem_range.2 fun k => ⟨k, ⟨k.rec k₀.1 k₁.1, rfl, rfl, min_le_left .., rfl⟩, ⟨cN _, rfl, rfl, min_le_left .., rfl⟩, rfl⟩⟩
    fun j => ⟨true, rfl⟩
  have one {f : Fin 2 → ℝ} {y} (h : ∑ j, max 0 (f j) ≤ y) : f 0 ≤ y := by rw [Fin.sum_univ_two] at h; linarith [le_max_right 0 (f 0), le_max_left 0 (f 1)]
  replace h₁ := sub_le_comm.1 (one h₁); replace h₂ := sub_le_comm.1 (one h₂); replace h₃ := sub_le_comm.1 (one h₃)
  simp only [prob, sup_assoc] at h₁ h₂ h₃
  have := V₁.rank_pos; have := V₁.degree_pos; have := C₁.rank_pos; have := C₁.degree_pos
  have off {Z : Marked (𝓛 i)} (d : Disjoint R Z.sites ∧ Disjoint (X i).sites Z.sites) := on (d.1.union_left d.2).symm
  have off' Z z := On.compl (oN Z z) (Set.disjoint_union_left.2 (dN Z).1.1)
  have has {J} [HasLim J] {r κ y : ℝ} {θ} (j : ∀ z, On (R ∪ (X i).sites)ᶜ (J z))
      (h : y ≤ unitHull (S.part i (cell ⁻¹' {0})) r κ (M i true) (fun z => S.tube X i z ⊔ J z) θ Λ) (le : θ ≤ e) (p : 0 < θ ∧ 0 < r ∧ 0 < κ) :=
    hasHull_of_le (Lies.inl (om true)) (fun z => On.inr ((S.T i).V.on_tube _ z)) j
      (h.trans (unitHull_mono b₁ le le_rfl p.1 (by positivity) p.2.2.le p.2.1.le))
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨f, f0, sum, k⟩ := (counts true (min_le_right ..)).exists_deficit r0 κ0
    refine le_trans ?_ ((k 0 _ ⟨true, rfl⟩).2.trans (unitHull_mono b₁ (l₂.trans (min_le_right ..)) le_rfl))
    simp only [Fin.sum_univ_two, Bool.cond_true, Weight.IsMean.mass_eq] at sum
    linarith [prob 0, f0 1, far.nonneg]
  · rw [← k₁.2.1]; exact has (off d₁) h₁ ((min_le_right ..).trans (l₂.trans (min_le_right ..))) ⟨lt_min θ0 q₂, by positivity, by positivity⟩
  · rw [← eN]; exact has (off' _) h₂ (min_le_right ..) ⟨lt_min η0 e0, by positivity, by positivity⟩
  · rw [← k₁.2.1, ← eN C₁, sampledSystem_mul (Class.top _) (on (dN _).1.2) (Class.top _) (oN' _), inf_top_eq]
    exact has (fun z => Class.sup _ (off d₁ z) (off' _ z)) h₃ (min_le_right ..) ⟨lt_min η0 e0, by positivity, by positivity⟩

section
variable {I : Type} {τ : I → Scale} {F K : I → Lin} [∀ i, Tensor (F i)] [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {𝒜 : ∀ i, Leaf.Line (τ i) (F i)}
  {𝓛 : ∀ i, Leaf (𝒜 i)} {l : Filter I} {n₁ n₂ B ε ε' e Λ : ℝ} {S : Primes K 𝓛 l n₁ n₂} {V C : Near K} {X : ∀ i, Marked (𝓛 i)} {r κ : I → ℝ} {i : I}
  {M : (K i).Mod Unit} {d : G → ℝ} {U U' : Set Lattices.Lat} (r0 : 0 < r i) (κ0 : 0 < κ i) (e0 : 0 < e) (Λ0 : 0 < Λ)
include r0 κ0 e0 Λ0

theorem Primes.Sides.empty (p : 0 ≤ ε) : S.Sides V C X r κ i M d ∅ e Λ ε := by
  have := V.rank_pos; have := V.degree_pos; have := C.rank_pos; have := C.degree_pos
  constructor <;> (try unfold HasHull) <;> intros <;> exact le_trans (by simpa [Setting.above]) unitHull_nonneg

theorem Primes.Sides.mono (h : S.Sides V C X r κ i M d U e Λ ε) (le : U ⊆ U') (m : MeasurableSet U) (m' : MeasurableSet U') (p : 0 < n₁ + n₂)
    (b : ∀ g, |d g| ≤ B) (small : ε + volume.real (U' \ U) * (1 + B / (n₁ + n₂)) ≤ ε') : S.Sides V C X r κ i M d U' e Λ ε' := by
  have := V.rank_pos; have := V.degree_pos; have := C.rank_pos; have := C.degree_pos
  have k := ((S.T i).above (U' \ U)).abs_le_mass_mul b
  have mass : ((S.T i).above (U' \ U)).mass = volume.real (U' \ U) := by
    rw [← prob_over (S.T i) (m'.diff m), ← Weight.mass_restrict, Weight.mass, Weight.mass, restrict_tubes]; simp
  have sum : (S.T i).above U' d = (S.T i).above U d + (S.T i).above (U' \ U) d := by
    rw [← Weight.add_apply, ← Weight.restrict_union _ (Set.disjoint_sdiff_right.preimage _), ← Set.preimage_union, Set.union_sdiff_cancel le]
  rw [mass, abs_le] at k
  rw [measureReal_sdiff le m] at k small
  have hull {r κ t x y A} (h : x ≤ unitHull (S.part i U) r κ M A e t) (l : y ≤ x) (_ : 0 < r := by positivity) (_ : 0 < κ := by positivity)
      (_ : 0 < t := by positivity) : y ≤ unitHull (S.part i U') r κ M A e t := by
    grw [l, h]; unfold unitHull Weight.hullAt; gcongr ?_ / _ / _
    refine (Weight.lenHull_le_lenHull_add _ (ε := 0) fun J _ _ => ?_).trans_eq (add_zero _)
    rw [add_zero]; gcongr _ * ?_
    exact Weight.apply_le (Weight.restrict_le_restrict _ fun _ h => le h) (fun _ => len_nonneg ..) (bdd_len ..)
  have vol : volume.real U' - ε' ≤ volume.real U - ε := by linear_combination small + (k.1 + k.2) / (n₁ + n₂) / 2
  exact ⟨hull h.area vol, fun J _ T a b c d => hull (h.row J T a b c d) (by rw [sum]; linear_combination small + k.2 / (n₁ + n₂)),
    fun J _ T a b c d => hull (h.column J T a b c d) (by rw [sum]; linear_combination small + k.1 / (n₁ + n₂)),
    fun J _ T a b c d => hull (h.both J T a b c d) vol⟩

end

theorem exists_light {γ : ℝ} (p : 0 < γ) : ∃ U : Set Lattices.Lat, MeasurableSet U ∧ 0 < volume.real U ∧ volume.real U < γ := by
  obtain ⟨x, h⟩ : ∃ x : Lattices.Lat, volume {x} = 0 := by
    by_contra! h
    have := Measure.countable_meas_level_set_pos (μ := (volume : Measure Lattices.Lat)) measurable_id
    simp only [id, Set.ofPred_eq_eq_singleton, pos_iff_ne_zero.2 (h _), Set.ofPred_true, Set.countable_univ_iff] at this
    have : Uncountable Adele := ⟨fun _ => by simpa using (Adele.cell 1).to_countable.measure_zero volume⟩
    exact not_countable (Function.Surjective.countable (f := fun x : Lattices.Lat × _ => (basis x.1 * ofInt x.2) 0 1)
      fun t => ⟨(upper t, coord (upper t)), by simp only [basis_mul_coord]; rfl⟩)
  obtain ⟨U, m, o, l⟩ := Set.exists_isOpen_lt_of_lt _ _ (h.trans_lt (ENNReal.ofReal_pos.2 p))
  exact ⟨U, o.measurableSet, ENNReal.toReal_pos (o.measure_ne_zero _ ⟨x, m rfl⟩) (measure_ne_top _ _), ENNReal.toReal_lt_of_lt_ofReal l⟩

instance [ColumnsHalf] : Counting := by
  refine ⟨fun {n₁ n₂ B ε} p₁ p₂ B0 ε0 => ?_⟩
  obtain ⟨Λ, Λ1, θ, θ0, η, η0, main⟩ := sides_of_splits p₁ p₂ B0 (half_pos ε0)
  refine ⟨Λ, Λ1, θ, θ0, η, η0, fun {I τ F K _ _ _ 𝒜 𝓛 l S X r κ M s d δ V C U} far row col m e e0 => ?_⟩
  have q : 0 < ε / 2 / (1 + B / (n₁ + n₂)) := by positivity
  obtain ⟨W, le, mW, small, k⟩ : ∃ W ⊆ U, MeasurableSet W ∧ volume.real (U \ W) ≤ ε / 2 / (1 + B / (n₁ + n₂)) ∧ (W = ∅ ∨ Splits W) := by
    obtain ⟨E, mE, pos, lt⟩ := exists_light q
    by_cases! h : volume.real U ≤ volume.real E
    · exact ⟨∅, by simpa using h.trans lt.le⟩
    refine ⟨U \ E, Set.sdiff_subset, m.diff mE, (measureReal_mono (by simp)).trans lt.le, .inr ⟨m.diff mE, ?_, ?_⟩⟩
    · linarith [le_measureReal_sdiff (μ := volume) (s₁ := U) (s₂ := E)]
    · grw [measureReal_mono (Set.sdiff_subset_compl U E), probReal_compl_eq_one_sub mE]; linarith
  have good : ∀ᶠ i in l, 0 < r i ∧ 0 < κ i ∧ ∀ g, |d i g| ≤ B := by
    filter_upwards [far.pos, far.types 1 (by simp)] with i κ0 ⟨⟨_, _, _, x, _⟩, _, b, _⟩ using ⟨x.pos, κ0, b⟩
  have : ∀ᶠ i in l, S.Sides V C X r κ i (M i true) (d i) W e Λ (6 * δ + ε / 2) := k.elim
    (· ▸ good.mono fun i h => .empty h.1 h.2.1 e0 (by positivity) (by linarith [far.nonneg])) fun k => main far row k (fun _ _ => col.mono (by simp)) e e0
  filter_upwards [this, good] with i h ⟨r0, κ0, b⟩
  exact h.mono r0 κ0 e0 (by positivity) le mW m (by positivity) b (by rw [le_div_iff₀ (by positivity)] at small; linarith)

end RankTwoForms.Congruence.Count
