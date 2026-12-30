import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Graph.Main
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Toric.SeparatingForms
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ergodic.RandomWalkMean

noncomputable section
namespace SteinbergForms.Canonical.Graph
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology MeasureTheory
open Filling hiding pw
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf (Roots Shtuka pw)
open Cover.Points (Tubular step Spreads)
open scoped NNReal MatrixGroups Pointwise
variable [SteinbergRankThree.Datum] {n q r s j : ℕ} [n.AtLeastTwo] {G I O : Type} [Group G] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K]

variable [TopologicalSpace G] {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Roots Cl} {Y : Filled Γ V out y} {U : OpenSubgroup SL(n, ℚ_[ℓ])}
  {a : Matrix (Fin n) (Fin n) ℚ_[ℓ]} {x : Y.Pt} {w : G × SL(n, ℚ_[ℓ])} {A B : Set (G × SL(n, ℚ_[ℓ]))}

theorem ae_unit [Unbounded (𝒰 : Filter I)] [IsScaled V] {D σ} (m : σ ∈ Y.forms D) (l : 1 ≤ Y.gauss.length 0 1 σ) : ∀ᶠ x in Y.gauss.mean.ae, lenIn 0 1 (σ x) = 1 := by
  classical
  obtain ⟨q, -, e⟩ := Y.exists_lattice_eq m
  obtain ⟨w, _, mean⟩ := Y.mean_eq 1 0
  rw [Y.toric.vertex_zero] at mean
  have B {K : Lin} [Tensor K] [ValuedField K] (c : Bop K) : lenIn 0 1 c ∈ Set.Icc 0 1 := by simpa using Limit.lenIn_mem 0 1 c
  have P (δ : I → ℝ) : Tendsto (fun i => w i fun z => if lenIn 0 1 (q i z) ≤ 1 - δ i then 1 else 0) 𝒰
      (𝓝 (Y.gauss.mean.prob {x | ∀ᶠ i in 𝒰, lenIn 0 1 (q i (Y.pt x i)) ≤ 1 - δ i})) :=
    (mean (F := fun x => if ∀ᶠ i in 𝒰, lenIn 0 1 (q i (x i)) ≤ 1 - δ i then 1 else 0) (fun x => tendsto_const_nhds.congr' (by
      split_ifs with h; exacts [h.mono fun _ h => (ite_eq_left h).symm, (Ultrafilter.eventually_not.2 h).mono fun _ h => (ite_eq_right h).symm]))
      ⟨1, fun _ => by dsimp only; split <;> simp⟩).trans (by simp [Weight.ite_const])
  have near {ε : ℝ} (p : 0 < ε) : ∀ᶠ x in Y.gauss.mean.ae, 1 - lenIn 0 1 (σ x) < ε :=
    ((Y.gauss.mean.eq_zero_iff fun x => sub_nonneg.2 (B (σ x)).2).1 (le_antisymm (by simpa [Frames.List.length] using l) (Weight.nonneg _ fun x => sub_nonneg.2 (B (σ x)).2))
      _ (half_pos p)).mono fun _ l => l.trans_lt (half_lt_self p)
  have T : ∀ᶠ x in Y.gauss.mean.ae, Tendsto (fun i => lenIn 0 1 (q i (Y.pt x i))) 𝒰 (𝓝 (lenIn 0 1 (σ x))) := by
    filter_upwards [Y.gauss.ae_le e, near one_pos] with x e l
    rw [lenIn, e] at l ⊢
    simpa using! Goes.tendsto (V := V) ‹IsScaled V›.1 (Limited.tends (V := V) (a := fun i => q i (Y.pt x i)) (of_not_not fun z => by simp [limFun, limitBoundedOperator_of_not V z] at l)) 0 1
  obtain ⟨δ, -, t, small⟩ := exists_slow_pos (l := (𝒰 : Filter I)) (p := fun δ i => (w i fun z => if lenIn 0 1 (q i z) ≤ 1 - δ then 1 else 0) ≤ δ) fun δ p =>
    (P fun _ => δ).eventually_le_const (lt_of_eq_of_lt (by
      simpa only [not_not] using (Weight.ae_iff _ (p := fun x => ¬∀ᶠ i in 𝒰, lenIn 0 1 (q i (Y.pt x i)) ≤ 1 - δ)).1
        ((T.and (near p)).mono fun x h l => (le_of_tendsto h.1 l).not_gt (sub_lt_comm.1 h.2))) p)
  filter_upwards [T, (Weight.ae_iff _ (p := fun x => ¬∀ᶠ i in 𝒰, lenIn 0 1 (q i (Y.pt x i)) ≤ 1 - δ i)).2 (by
    simpa only [not_not] using tendsto_nhds_unique (P δ) (squeeze_zero' (.of_forall fun _ => Weight.nonneg _ fun _ => by positivity) small t))] with x T h
  exact (B _).2.antisymm (le_of_tendsto_of_tendsto (by simpa using t.const_sub 1) T ((Ultrafilter.eventually_not.2 h).mono fun _ => le_of_not_ge))

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

def IsOpenNullBoundary (Γ : Subgroup (G × SL(n, ℚ_[ℓ]))) (A : Set (G × SL(n, ℚ_[ℓ]))) : Prop := letI := borel G; haveI : BorelSpace G := ⟨rfl⟩
  IsOpen A ∧ (∃ U, Stable Γ U A) ∧ ∀ k, ∀ᵐ g ∂Measure.haar, (g, k) ∉ frontier A

theorem exists_isOpenNullBoundary (L : Embeds Γ) (inv : ∀ γ ∈ Γ, ∀ w ∈ B, γ * w ∈ B) (m : B ∈ 𝓝 w) : ∃ A, IsOpenNullBoundary Γ A ∧ w ∈ A ∧ closure A ⊆ B := by
  let _ := borel G; have : BorelSpace G := ⟨rfl⟩; have := L.discrete
  obtain ⟨N, hN, P, hP, sub⟩ := mem_nhds_prod_iff.1 m
  obtain ⟨D, mD, lD, cD⟩ := local_compact_nhds ((continuous_const_mul w.2).tendsto' 1 _ (mul_one _) hP)
  obtain ⟨-, U, l, -⟩ := (eventually_level (a := 1) (by simp) mD).exists
  have c := cD.of_isClosed_subset U.isClosed l
  obtain ⟨Z, i, o, cZ, -, null, small⟩ := L.exists_tile .haar c w hN
  have o : IsOpen (tile Γ U Z w.2) := (o.prod (U.isOpen.smul _)).mul_left
  refine ⟨_, ⟨o, ⟨U, stable_tile⟩, fun k => (null k).mono fun _ h => by simpa [o.frontier_eq]⟩, mem_tile.2 ⟨1, one_mem _, by simpa⟩,
    (closure_minimal (Set.mul_subset_mul_left (Set.prod_mono_left subset_closure)) (Subgroup.isClosed_of_discreteTopology.mul_right_of_isCompact (cZ.prod (c.smul w.2)))).trans ?_⟩
  rintro _ ⟨γ, m, z, ⟨a, u, b, e⟩, rfl⟩; exact inv γ m z (sub ⟨small a, e ▸ lD (l b)⟩)

theorem IsNearGraph.exists_cut [NeZero q] [Unbounded (𝒰 : Filter I)] [IsScaled V] (h : IsNearGraph q r s Y a U) (L : Embeds Γ) (c : IsCompact (U : Set SL(n, ℚ_[ℓ]))) (neat : IsOpenNullBoundary Γ A) (st : Stable Γ U A) :
    ∃ e, Y.Integral ((2 * 1 : ℝ) • Divisor.term q 0) e ∧
      (∀ᶠ x in Y.gauss.mean.ae, (∀ j i, Y.ord x (.coord j i) = 0) ∧ (∃ w, Spot r Y a x w) ∧ ∀ w ∈ A, Spot r Y a x w → (e x).lattice = ball 0) ∧
        ∀ᶠ x in Y.large, (∀ w, Spot r Y a x w → w ∉ closure A) → Deep (s - Y.weight x ((2 * 1 : ℝ) • Divisor.term q 0)) (e x) := by
  let _ := borel G; have : BorelSpace G := ⟨rfl⟩
  obtain ⟨e, peaks, H⟩ := h.exists_forms L c (st.partition neat.2.2) 0 one_pos
  have ps := h.pos
  have far (p) := (H p).2.mono fun x h k => (h k).mono (sub_le_sub_right (show (s : ℝ) ≤ _ by norm_cast; simpa using Nat.le_mul_of_pos_right s (NeZero.pos q)) _)
  rw [Fintype.sum_bool] at peaks
  have int := (H true).1.add (H false).1
  refine ⟨e false, (H _).1, ?_, (far _).mono fun x h k => h fun w s m => k w s (closure_mono (by simpa using interior_subset) m)⟩
  filter_upwards [ae_unit int.mem (Limit.gauss_length peaks (by positivity) (by simp) int), Y.gauss.ae_le (eventually_all.2 far), Y.gauss.ae_le int.lattice_le,
    Y.gauss.ae_le (H false).1.lattice_le, Y.toric.vertex_zero ▸ ord_vertex (Y := Y) 0] with x unit far int low o
  choose _ _ o using o
  simp only [weight_term, o, Pi.zero_apply, sub_zero, mul_zero, add_zero, neg_zero] at far int low
  have key (l : ∀ w, Spot r Y a x w → w ∈ A) : ball 0 ≤ (e false x).lattice := nakayama (t := s) ((Filling.Limit.lattice_eq_ball (Bop.deep_iff.2 int) unit).ge.trans (by
    grw [Pi.add_apply, Bop.lattice_add_le, Bop.deep_iff.1 (far true fun w s => by simpa using neat.1.subset_interior_closure (l w s))]; simp)) (by positivity)
  refine ⟨by simp [o], by_contra fun z => ?_, fun w m spot => low.antisymm (key fun _ s => h.mem_of_spot st spot s m)⟩
  simpa [ps.ne', len_ball_ball] using len_of_le ((key fun w s => (z ⟨w, s⟩).elim).trans (Bop.deep_iff.1 (far _ fun w s => (z ⟨w, s⟩).elim)))

variable (j Y) in
def position (M : ℝ) (x : Y.Pt) : G × SL(n, ℚ_[ℓ]) := Classical.epsilon (Spot (rung M) Y (.diagonal (step j)) x)

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem Spot.move (h : Spot r Y a x w) (g) : Spot r Y a (Y.toric.move (g, 1) x) (w * (g, 1)) :=
  ⟨by simpa [Cover.Points.pt_move_fst] using h.leaf.mul_const g, by simpa [Cover.Points.pt_move_fst] using h.close⟩

omit [n.AtLeastTwo] in
theorem Close.translate {z : Shtuka Cl n} {b c : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : Close r z) (e : c * b = 1) (l : ∀ i j, ‖b i j‖₊ ≤ 1 ∧ ‖c i j‖₊ ≤ 1) :
    Close r (c • z.translate b) := fun i j => by
  rw [gap_smul c b, e, sub_self, Matrix.zero_apply, zero_smul, add_zero]
  refine Finset.sum_induction _ (Tight r) (fun _ _ => .add) .zero fun k _ => Tight.smul ?_ (l i k).2
  rw [show (z.translate b).entry k j - b k j • Roots.unity = ∑ m, b m j • gap z k m by simp [gap, smul_sub, Matrix.one_apply, Shtuka.entry_translate]]
  exact Finset.sum_induction _ (Tight r) (fun _ _ => .add) .zero fun m _ => (h k m).smul (l m j).1

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem Circle.spot_of_near {M} (h : Circle 𝒰 (fun i => (ℓ : ℚ_[ℓ])⁻¹ ^ j • y (out i)) M) (big : 8 ≤ M) :
    ∃ ε > 0, ∀ {x w}, Cover.Points.Near Y ε x w → Spot (rung M) Y (.diagonal (step j)) x w := by
  obtain ⟨m, e, l⟩ : ∃ m, ⌊M⌋₊ = m + 1 ∧ rung M + 3 ≤ m := ⟨⌊M⌋₊ - 1, by have := Nat.le_floor (n := 8) (mod_cast big); unfold rung; omega⟩
  rw [Nat.floor_eq_iff (by linarith)] at e; push_cast at e
  have N (y : Roots ℂ_[ℓ]) := eventually_all.2 fun i : Fin n => eventually_height y (step j i) (Leaf.negPower_pos (rung M + 3 : ℕ))
  obtain ⟨ε, p, small⟩ := Metric.eventually_nhds_iff.1 (N 0)
  refine ⟨ε, p, fun {x w} near => ⟨near.leaf, ?_⟩⟩
  filter_upwards [near.gap, near.base, Y.disc_subset fun _ => p, h.bounds (m := m) ⟨e.1, by linarith⟩] with i g disc sub b u v
  have x₁ := (small ((dist_zero_right _).trans_lt (((norm_le_pi_norm (Cover.Points.gap (w.2⁻¹ • (Y.pt x i).2) u) v).trans (norm_le_pi_norm _ u)).trans_lt g)) u).le
  have x₂ := (small ((dist_zero_right _).trans_lt (mem_ball_iff_norm.1 (sub disc))) 0).le
  have x₃ := Roots.height_up.trans_le (b.1.trans (Leaf.negPower_anti (Nat.cast_le.2 l)))
  refine .of_height ?_
  rw [← Roots.height_up]
  by_cases z : u = v ∧ u = 0
  · obtain ⟨rfl, rfl⟩ := z
    convert Roots.height_add_le (Roots.height_add_le x₁ x₂) x₃ using 2
    simp [gap, entry_smul (z := w.2⁻¹ • _), Matrix.diagonal_apply, Cover.Points.gap, Shtuka.diag, Shtuka.up, Cover.Points.step, smul_sub]
  · convert x₁ using 2
    obtain rfl | e := eq_or_ne u v <;> simp_all only [true_and] <;> simp [gap, entry_smul (z := w.2⁻¹ • _), Matrix.diagonal_apply, Cover.Points.gap, Shtuka.diag, Shtuka.up, z, e]
    simp [Cover.Points.step, z]

variable (j Γ) in
def Nearby (P : ∀ {I O : Type} {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K] {V : ValuedPow 𝒰 1 K} {out : I → O} {y}, Filled Γ V out y → ℝ → Prop) : Prop :=
  ∀ᶠ M in atTop, ∀ {I O : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {K : Lin} [Tensor K] [ValuedField K] {V : ValuedPow 𝒰 1 K} [IsScaled V] {out : I → O} {y}
    (Y : Filled Γ V out y), Y.Bumps → Circle 𝒰 (fun i => (ℓ : ℚ_[ℓ])⁻¹ ^ j • y (out i)) M → P Y M

theorem exists_label (big : (10 * n) ^ 6 ≤ ℓ) (L : Embeds Γ) (inv : ∀ γ ∈ Γ, ∀ w ∈ B, γ * w ∈ B) (m : B ∈ 𝓝 w) : letI D := (2 : ℝ) • Divisor.term (n := n) (ℓ ^ j) 0
    ∃ A, IsOpenNullBoundary Γ A ∧ w ∈ A ∧ Nearby j Γ fun Y M => ∃ e, Y.Integral D e ∧
      (∀ᶠ x in Y.gauss.mean.ae, position j Y M x ∈ A → (e x).lattice = ball 0) ∧ ∃ ε > 0, ∀ b c : SL(n, ℚ_[ℓ]), (∀ i j, ‖b.1 i j‖₊ ≤ 1 ∧ ‖b⁻¹.1 i j‖₊ ≤ 1) →
      Matrix.diagonal (step j) * c⁻¹.1 = b⁻¹.1 * .diagonal (step j) → ∀ᶠ x in Y.large, ∀ z, z * (1, c) ∉ B → Cover.Points.Near Y ε x z →
        Deep (M / 5 - Y.weight (Y.toric.move (1, b) x) D) (e (Y.toric.move (1, b) x)) := by
  obtain ⟨A, neat, mem, sub⟩ := exists_isOpenNullBoundary L inv m
  obtain ⟨U, st⟩ := neat.2.1
  refine ⟨A, neat, mem, ?_⟩
  filter_upwards [eventually_isNearGraph big (det_step (j := j)) U.mem_nhds_one, eventually_ge_atTop 8] with M ⟨s, U', le, c, deep, nigh⟩ large I O 𝒰 _ K _ _ V _ out y Y bumps circle
  replace nigh := nigh bumps (by simpa [Cover.Points.step] using circle)
  have st' : Stable Γ U' A := fun γ m u h => st γ m u (le h)
  obtain ⟨e, int, unit, far⟩ := nigh.exists_cut L c neat st'
  rw [mul_one] at int far
  refine ⟨e, int, unit.mono fun x h m => h.2.2 _ m (Classical.epsilon_spec h.2.1), (circle.spot_of_near (Y := Y) large).imp fun ε => And.imp_right fun spot b c h e =>
    ((Y.toric.tendsto_move (1, b)).eventually far).mono fun x far z m near => (far fun w s => ?_).mono (by gcongr)⟩
  refine nigh.mem_of_spot st'.closure.compl ⟨by simpa [Y.pt_move] using near.leaf, (spot near).close.mono fun i k => ?_⟩ s (mt (sub ·) m)
  rw [Y.pt_move, Prod.snd_mul, mul_inv_rev, mul_smul]
  change Close _ (_ • c⁻¹.1 • z.2⁻¹.1 • Shtuka.translate _ b.1)
  rw [← mul_smul, e, mul_smul, ← Shtuka.translate_smul, ← Shtuka.translate_smul (a := .diagonal _)]
  exact k.translate (congrArg Subtype.val (inv_mul_cancel b)) h

theorem prob_position [MeasurableSpace (G × SL(n, ℚ_[ℓ]))] {μ} (big : (10 * n) ^ 6 ≤ ℓ) (L : Embeds Γ) (spread : Spreads Γ μ) {C} (c : IsCompact C) (o : IsOpen B)
    (inv : ∀ γ ∈ Γ, ∀ w, γ * w ∈ B ↔ w ∈ B) (sub : C ⊆ B) {ε : ℝ} (p : 0 < ε) :
    Nearby j Γ fun Y M => Y.gauss.mean.prob {x | ∃ γ ∈ Γ, γ * position j Y M x ∈ C} ≤ μ.real B + ε := by
  obtain ⟨A, neat, mem, sub⟩ : ∃ A, IsOpenNullBoundary Γ A ∧ C ⊆ A ∧ closure A ⊆ B := by
    refine c.induction_on ⟨∅, ⟨isOpen_empty, ⟨⊤, by simp [Stable]⟩, by simp⟩, by simp⟩ (fun _ _ l => .imp fun _ h => ⟨h.1, l.trans h.2.1, h.2.2⟩) ?_ fun w m =>
      let ⟨A, h, m, l⟩ := exists_isOpenNullBoundary L (fun γ m w => (inv γ m w).2) (o.mem_nhds (sub m)); ⟨A, nhdsWithin_le_nhds (h.1.mem_nhds m), A, h, le_rfl, l⟩
    rintro _ _ ⟨A, ⟨o, ⟨U, s⟩, z⟩, a, b⟩ ⟨A', ⟨o', ⟨U', s'⟩, z'⟩, a', b'⟩
    exact ⟨A ∪ A', ⟨o.union o', ⟨U ⊓ U', fun γ m u h w => .imp (s γ m u h.1 w) (s' γ m u h.2 w)⟩, fun k => ((z k).and (z' k)).mono fun _ h m =>
      (frontier_union_subset _ _ m).elim (h.1 ·.1) (h.2 ·.2)⟩, Set.union_subset_union a a', by simp [b, b']⟩
  obtain ⟨⟨U, st⟩, D, cD, back⟩ := And.intro neat.2.1 L.compact
  obtain ⟨N, nhd, thick⟩ := compact_open_separated_mul_right (cD.inter_right isClosed_closure) o (Set.inter_subset_right.trans sub)
  obtain ⟨S, P, pos, one, bound⟩ := spread N nhd ε p
  replace bound := bound B (closure A) o inv fun w m u h => let ⟨γ, a, b⟩ := back w
    (inv γ a _).1 (thick ⟨_, ⟨b, by simpa [Prod.mk_one_one] using st.closure γ a 1 (one_mem _) w m⟩, u, h, mul_assoc ..⟩)
  filter_upwards [eventually_isNearGraph big (det_step (j := j)) U.mem_nhds_one] with M ⟨s, U', le, c, _, nigh⟩ I O 𝒰 _ K _ _ V _ out y Y bumps circle
  replace nigh := nigh bumps (by simpa [Cover.Points.step] using circle)
  have st' : Stable Γ U' A := fun γ m u h => st γ m u (le h)
  obtain ⟨e, int, unit, far⟩ := nigh.exists_cut L c neat st'
  calc _ ≤ Y.gauss.length 0 1 e := Weight.mono_ae _ (unit.mono fun x h => Set.indicator_apply_le' (fun m => by
        obtain ⟨γ, a, b⟩ := m
        simp [lenIn, len_ball_ball, h.2.2 _ (by simpa [Prod.mk_one_one] using! st _ (inv_mem a) 1 (one_mem _) _ (mem b)) (Classical.epsilon_spec h.2.1)]) fun _ => len_nonneg ..)
    _ = Y.gauss.mean fun x => ∑ g ∈ S, P g * lenIn 0 1 (e (Y.toric.move (g, 1) x)) := by
      have this (g) : (Y.gauss.mean fun x => lenIn 0 1 (e (Y.toric.move (g, 1) x))) = _ := (Y.toric.keeps g).length 0 1 int.mem
      simp [this, ← Finset.sum_mul, one]
    _ ≤ Y.gauss.mean fun _ => μ.real B + ε := Weight.mono_ae _ <| by
      filter_upwards [unit, Y.gauss.ae_le (S.eventually_all.2 fun g _ => ((Y.toric.tendsto_move (g, 1)).eventually far).and (ord_move g))] with x h far
      refine (Finset.sum_le_sum fun g m => mul_le_mul_of_nonneg_left (Set.le_indicator_apply (fun _ => (Limit.lenIn_mem ..).2.trans (by simp)) fun z => ?_) (pos g)).trans (bound (position j Y M x))
      exact (len_of_le (inf_le_of_left_le (Bop.deep_iff.1 (((far g m).1 fun w s => nigh.mem_of_spot st'.closure.compl ((Classical.epsilon_spec h.2.1).move g) s z).mono
        (by simpa only [weight_term, (far g m).2, h.1, mul_zero, add_zero, sub_zero] using Nat.one_le_cast.2 nigh.pos))))).le
    _ = _ := by simp

end SteinbergForms.Canonical.Graph
