import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.Congruences
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.PlacesByFrobenius
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Basic

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Metric

namespace Frobenius

variable {ι K : Type} {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} [Group K] [CompactGroup K] (V : Frobenius P K)
  (F : Filter ι) (q : Filter ℕ)

def pieces (g : K) : Filter (PlacePiece ι Λ) where
  sets := {s : Set (PlacePiece ι Λ) | ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ i in F, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ p : ℕ in q, ∀ u,
    ∀ d ∈ Icc 0 (V.above p (closedBall g ρ)), η * log p < size d → ∀ h, PlacePiece.mk (Moment.mk i p u) ((θ * exp u) • d) h ∈ s}
  univ_sets := by simp
  sets_of_superset h sub := by
    rw [mem_setOf_eq] at h ⊢
    exact h.mono fun _ h η pos => (h η pos).mono fun _ h => h.mono fun _ h => h.mono
      fun _ h u d hd lt pos => sub (h u d hd lt pos)
  inter_sets h h' := by
    rw [mem_setOf_eq] at h h' ⊢
    exact (h.and h').mono fun _ h η pos => ((h.1 η pos).and (h.2 η pos)).mono fun _ h =>
      (h.1.and h.2).mono fun _ h => (h.1.and h.2).mono fun _ h u d hd lt pos => ⟨h.1 u d hd lt pos, h.2 u d hd lt pos⟩

def BoundOn (C : Set K) (ε : ℝ) (cost : Moment ι → Λ → ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ i in F, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ p : ℕ in q, ∀ u, ∀ d ∈ Icc 0 (V.above p C),
    cost ⟨i, p, u⟩ ((θ * exp u) • d) ≤ θ * exp u * (ε * size d + η * log p)

variable {V F q} {g : K} {C C' : Set K} {ε : ℝ} {cost : Moment ι → Λ → ℝ} {a b : Moment ι → G.Sub} {A B : ι → ℝ → G.Sub}

theorem eventually_pieces {R : PlacePiece ι Λ → Prop} : (∀ᶠ x in V.pieces F q g, R x) ↔
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ i in F, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ p : ℕ in q, ∀ u,
      ∀ d ∈ Icc 0 (V.above p (closedBall g ρ)), η * log p < size d → ∀ h, R ⟨⟨i, p, u⟩, (θ * exp u) • d, h⟩ := Iff.rfl

theorem tendsto_index : Tendsto (fun x => x.index) (V.pieces F q g) F := fun _ h =>
  eventually_pieces.2 <| .of_forall fun _ _ _ => Eventually.mono h fun _ mem => .of_forall fun _ => .of_forall fun _ _ _ _ _ _ => mem

theorem piece_pos {θ η u : ℝ} {p : ℕ} {d : Λ} (hθ : 0 < θ) (hη : 0 < η) (hd : 0 ≤ d) (lt : η * log p < size d) :
    0 < (θ * exp u) • d :=
  have : 0 < size d := lt.trans_le' (by positivity)
  Depth.pos_of_size_pos (smul_nonneg (by positivity) hd) (by rw [size_smul]; positivity)

theorem BoundOn.upperLE (h : V.BoundOn F q C ε cost) (m : MeasurableSet C) (nhds : C ∈ 𝓝 g) :
    UpperLE (V.pieces F q g) (fun x => cost x.1 x.depth / size x.depth) ε := by
  intro c lt
  have gap := sub_pos.2 lt
  rw [eventually_pieces]
  filter_upwards [nhdsWithin_le_nhds (eventually_closedBall_subset nhds)] with ρ sub η pos
  filter_upwards [h ((c - ε) * η) (by positivity)] with i h
  filter_upwards [h, self_mem_nhdsWithin] with θ h (hθ : 0 < θ)
  filter_upwards [h] with p h u d hd big pos
  rw [div_le_iff₀ (size_pos pos), size_smul, mul_left_comm]
  refine (h u d ⟨hd.1, hd.2.trans (V.above_mono p measurableSet_closedBall m sub)⟩).trans ?_
  gcongr; nlinarith

theorem BoundOn.modLE (h : V.BoundOn F q C ε fun m δ => lengthMod δ (a m) (b m)) (m : MeasurableSet C) (nhds : C ∈ 𝓝 g) :
    ModLE (V.pieces F q g) ε a b := h.upperLE m nhds

theorem BoundOn.subset (h : V.BoundOn F q C ε cost) (m : MeasurableSet C) (m' : MeasurableSet C') (sub : C' ⊆ C) :
    V.BoundOn F q C' ε cost := fun η pos => (h η pos).mono fun _ h => h.mono fun _ h => h.mono fun p h u d hd =>
  h u d ⟨hd.1, hd.2.trans (V.above_mono p m' m sub)⟩

theorem _root_.FontaineMazurTheory.Monodromy.lengthMod_le_size' {δ : Λ} (hδ : 0 ≤ δ) (S T : G.Sub) : lengthMod δ S T ≤ size δ :=
  (lengthMod_le hδ S T).trans (mul_le_of_le_one_right (size_nonneg hδ) (relVal_le_one' S T))

theorem _root_.FontaineMazurTheory.Monodromy.lengthMod_le_of_larger {d : Λ} {t t' w : ℝ} {S T : G.Sub} (hd : 0 ≤ d) (ht : t ∈ Icc 0 t') (pos : 0 < t')
    (h : lengthMod (t' • d) S T ≤ t' * w) : lengthMod (t • d) S T ≤ t * w :=
  le_of_mul_le_mul_left ((mul_lengthMod_smul_le hd ht.1 ht.2 S T).trans
    ((mul_le_mul_of_nonneg_left h ht.1).trans_eq (mul_left_comm ..))) pos

theorem boundOn_of_total (h : ∀ η > (0 : ℝ), ∀ᶠ i in F, ∃ θ > (0 : ℝ), ∀ᶠ p : ℕ in q, ∀ u,
      lengthMod ((θ * exp u) • V.above p C) (a ⟨i, p, u⟩) (b ⟨i, p, u⟩) ≤ η * (θ * exp u * log p)) :
    V.BoundOn F q C 0 fun m δ => lengthMod δ (a m) (b m) := fun η pos => by
  filter_upwards [h η pos] with i ⟨θ', hθ', h⟩
  filter_upwards [Ioc_mem_nhdsGT hθ'] with θ ⟨hθ, le⟩
  filter_upwards [h] with p h u d hd
  refine lengthMod_le_of_larger (t' := θ' * exp u) hd.1 ⟨by positivity, by gcongr⟩ (by positivity) ?_
  exact ((lengthMod_mono (smul_le_smul_of_nonneg_left hd.2 (by positivity)) le_rfl le_rfl).trans (h u)).trans_eq (by ring)

theorem BoundOn.union (h : V.BoundOn F q C ε fun m δ => lengthMod δ (a m) (b m))
    (h' : V.BoundOn F q C' ε fun m δ => lengthMod δ (a m) (b m)) (m : MeasurableSet C) (m' : MeasurableSet C') :
    V.BoundOn F q (C ∪ C') ε fun m δ => lengthMod δ (a m) (b m) := fun η pos => by
  filter_upwards [h _ (half_pos pos), h' _ (half_pos pos)] with i h h'
  filter_upwards [h, h', self_mem_nhdsWithin] with θ h h' (hθ : 0 < θ)
  filter_upwards [h, h'] with p h h' u d hd
  have n := le_inf hd.1 (V.above_nonneg p m)
  have n' := le_inf hd.1 (V.above_nonneg p m.compl)
  have le : d ⊓ V.above p Cᶜ ≤ V.above p C' := (inf_le_inf_right _ hd.2).trans <| by
    rw [← V.above_inter p (m.union m') m.compl]
    exact V.above_mono p ((m.union m').inter m.compl) m' fun k hk => hk.1.resolve_left hk.2
  have apart := Depth.inf_eq_zero_of_le (V.above_inf_eq_zero p m m.compl disjoint_compl_right) n n' inf_le_right inf_le_right
  rw [← V.inf_above_add_inf_compl ⟨hd.1, hd.2.trans (V.above_le p (m.union m'))⟩ m, smul_add, size_add,
    lengthMod_add (Depth.smul_inf_smul_eq_zero apart (by positivity) (by positivity))]
  linarith [h u _ ⟨n, inf_le_right⟩, h' u _ ⟨n', le⟩]

theorem exists_boundOn_of_eventually (hε : 0 ≤ ε) (h : ∀ᶠ x in V.pieces F q g, x.rel (a x.1) (b x.1) ≤ ε) :
    ∃ ρ > (0 : ℝ), V.BoundOn F q (closedBall g ρ) ε fun m δ => lengthMod δ (a m) (b m) := by
  obtain ⟨ρ, h, hρ⟩ := ((eventually_pieces.1 h).and self_mem_nhdsWithin).exists
  refine ⟨ρ, hρ, fun η pos => ?_⟩
  filter_upwards [h η pos] with i h
  filter_upwards [h, self_mem_nhdsWithin] with θ h (hθ : 0 < θ)
  filter_upwards [h] with p h u d hd
  have := size_nonneg hd.1
  rcases lt_or_ge (η * log p) (size d) with big | small
  · have pos' := piece_pos (u := u) hθ pos hd.1 big
    refine ((div_le_iff₀ (size_pos pos')).1 (h u d hd big pos')).trans ?_
    rw [size_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · refine (lengthMod_le_size' (smul_nonneg (by positivity) hd.1) ..).trans ?_
    rw [size_smul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity) small) (by positivity)

theorem boundOn_of_modLE (closed : IsClosed C) (hε : 0 ≤ ε) (h : ∀ g ∈ C, ModLE (V.pieces F q g) ε a b) :
    V.BoundOn F q C ε fun m δ => lengthMod δ (a m) (b m) := fun η pos => by
  obtain ⟨U, m, sub, h⟩ : ∃ U, MeasurableSet U ∧ C ⊆ U ∧ V.BoundOn F q U (ε + η / 2) fun m δ => lengthMod δ (a m) (b m) := by
    refine closed.isCompact.induction_on
      (p := fun C => ∃ U, MeasurableSet U ∧ C ⊆ U ∧ V.BoundOn F q U (ε + η / 2) fun m δ => lengthMod δ (a m) (b m))
      ⟨∅, .empty, subset_rfl, fun η pos => .of_forall fun _ => ?_⟩ (fun _ _ sub ⟨U, m, le, h⟩ => ⟨U, m, sub.trans le, h⟩)
      (fun _ _ ⟨_, m, le, h⟩ ⟨_, m', le', h'⟩ => ⟨_, m.union m', union_subset_union le le', h.union h' m m'⟩) fun g hg => ?_
    · filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
      refine .of_forall fun p u => ?_
      simp; positivity
    · obtain ⟨ρ, hρ, h⟩ := exists_boundOn_of_eventually (by positivity) (h g hg (ε + η / 2) (by linarith))
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds g hρ), _, measurableSet_closedBall, subset_rfl, h⟩
  filter_upwards [h.subset m closed.measurableSet sub _ (half_pos pos)] with i h
  filter_upwards [h, self_mem_nhdsWithin] with θ h (hθ : 0 < θ)
  filter_upwards [h] with p h u d hd
  refine (h u d hd).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  nlinarith [(size_mono hd.2).trans (V.size_above_le p closed.measurableSet)]

theorem lengthMod_le_of_modLE {c : ℝ} (closed : IsClosed C) (hε : 0 ≤ ε) (lt : ε < c) (h : ∀ g ∈ C, ModLE (V.pieces F q g) ε a b) :
    ∀ᶠ i in F, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ p : ℕ in q, ∀ u,
      lengthMod ((θ * exp u) • V.above p C) (a ⟨i, p, u⟩) (b ⟨i, p, u⟩) ≤ c * (θ * exp u * log p) := by
  filter_upwards [boundOn_of_modLE closed hε h _ (sub_pos.2 lt)] with i h
  filter_upwards [h, self_mem_nhdsWithin] with θ h (hθ : 0 < θ)
  filter_upwards [h] with p h u
  rw [mul_left_comm]
  refine (h u _ ⟨V.above_nonneg p closed.measurableSet, le_rfl⟩).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  nlinarith [V.size_above_le p closed.measurableSet]

theorem modGood_of_fine {𝓠 𝓠' : Filter ℕ} (hA : Fine P ⊤ 𝓠 F A) (hB : Fine P ⊤ 𝓠' F B) :
    ModGood (V.pieces F atTop g) (fun m => A m.index m.u) fun m => B m.index m.u := by
  refine UpperLE.of_forall_gt fun ε hε => BoundOn.upperLE (cost := fun m δ => contact δ (A m.index m.u) (B m.index m.u))
    (fun η pos => ?_) .univ univ_mem
  filter_upwards [hA.tame (half_pos hε), hB.tame (half_pos hε)] with i ⟨α, _, hA⟩ ⟨β, _, hB⟩
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  filter_upwards [((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (mul_pos hθ pos)).eventually_ge_atTop
    (α⁻¹ + β⁻¹)] with p (hp : _ ≤ θ * η * log p) u d hd
  refine ((eventually_top.1 hA u).height.contact_le (eventually_top.1 hB u).height (smul_nonneg (by positivity) hd.1)).trans ?_
  rw [size_smul, div_eq_mul_inv (exp u), div_eq_mul_inv (exp u)]
  nlinarith [mul_le_mul_of_nonneg_left hp (exp_pos u).le]

theorem modSame_of_distAt (h : ∀ ε > (0 : ℝ), ∀ᶠ i in F, ∃ θ > (0 : ℝ), ∀ᶠ p : ℕ in q, ∀ u,
    distAt P p (θ * exp u) (a ⟨i, p, u⟩) (b ⟨i, p, u⟩) ≤ ε) : ModSame (V.pieces F q g) a b := by
  constructor <;> refine (boundOn_of_total fun η pos => ?_).modLE .univ univ_mem <;>
    filter_upwards [h η pos] with i ⟨θ, hθ, h⟩ <;> refine ⟨θ, hθ, h.mono fun p h u => ?_⟩ <;>
    rw [above_univ, lengthMod_eq_mul_relAt, mul_comm] <;> gcongr
  exacts [relAt_le_distAt.trans (h u), relAt_le_distAt'.trans (h u)]

theorem modSame_of_fine (h : Fine P ⊤ ⊤ F A) :
    ModSame (V.pieces F atTop g) (fun m => A m.index m.u) fun m => A m.index m.next := by
  refine modSame_of_distAt fun ε pos => ?_
  filter_upwards [fine_top_iff.1 h ε pos] with i ⟨θ, hθ, h⟩
  exact ⟨θ, hθ, (tendsto_natCast_atTop_atTop.eventually_ge_atTop θ⁻¹).mono fun p hp u => (eventually_top.1 h u).distAt_le p trivial hp⟩

theorem invariant_of_modLE (pos : 0 < ε) (tame : Fine P ⊤ ⊥ F A)
    (le : ∀ g, ModLE (V.pieces F atTop g) ε (fun m => A m.index m.u) fun m => A m.index m.next)
    (ge : ∀ g, ModLE (V.pieces F atTop g) ε (fun m => A m.index m.next) fun m => A m.index m.u) :
    ∀ᶠ i in F, Invariant P ⊤ univ (3 * ε) (A i) := by
  have lt : ε < 3 * ε / 2 := by linarith
  filter_upwards [tame.tame (ε := 3 * ε) (by positivity), lengthMod_le_of_modLE isClosed_univ pos.le lt fun g _ => le g,
    lengthMod_le_of_modLE isClosed_univ pos.le lt fun g _ => ge g] with i tame le ge
  obtain ⟨θ, ⟨le, ge⟩, (hθ : 0 < θ)⟩ := ((le.and ge).and self_mem_nhdsWithin).exists
  obtain ⟨N, h⟩ := eventually_atTop.1 (le.and ge)
  refine tame.of_congruent (N := N) hθ (.of_forall fun u p _ hp large => ?_)
  simp only [above_univ] at h
  obtain ⟨le, ge⟩ := h p (mod_cast large)
  exact (add_le_add ((relAt_le_iff hp (by positivity)).2 (le u)) ((relAt_le_iff hp (by positivity)).2 (ge u))).trans_eq (add_halves _)

theorem exists_tendsto_of_disjoint {K' : Type} [Group K'] [CompactGroup K'] {V' : Frobenius P K'} {g' : K'} [F.NeBot]
    (h : V.pieces F q g ⊓ V'.pieces F q g' = ⊥) : ∃ ρ > (0 : ℝ),
      Tendsto (fun p : ℕ => size (V.above p (closedBall g ρ) ⊓ V'.above p (closedBall g' ρ)) / log p) q (𝓝 0) := by
  obtain ⟨s, hs, t, ht, empty⟩ := inf_eq_bot_iff.1 h
  obtain ⟨ρ, ⟨hs, ht⟩, hρ⟩ := (((eventually_pieces.1 hs).and (eventually_pieces.1 ht)).and self_mem_nhdsWithin).exists
  have nonneg (p) := le_inf (V.above_nonneg p (measurableSet_closedBall (x := g) (ε := ρ)))
    (V'.above_nonneg p (measurableSet_closedBall (x := g') (ε := ρ)))
  refine ⟨ρ, hρ, tendsto_zero_of_eventually_le (fun p => div_nonneg (size_nonneg (nonneg p)) (by positivity)) fun η pos => ?_⟩
  obtain ⟨i, hs, ht⟩ := ((hs η pos).and (ht η pos)).exists
  obtain ⟨θ, ⟨hs, ht⟩, hθ⟩ := ((hs.and ht).and self_mem_nhdsWithin).exists
  filter_upwards [hs, ht] with p hs ht
  refine div_le_of_le_mul₀ (by positivity) pos.le (not_lt.1 fun big => ?_)
  have pos := piece_pos (u := 0) hθ pos (nonneg p) big
  exact empty.subset ⟨hs 0 _ ⟨nonneg p, inf_le_left⟩ big pos, ht 0 _ ⟨nonneg p, inf_le_right⟩ big pos⟩

theorem neBot_pieces [F.NeBot] (h : g ∈ V.support) : (V.pieces F atTop g).NeBot := by
  refine ⟨fun bot => ?_⟩
  obtain ⟨ρ, hρ, lim⟩ := exists_tendsto_of_disjoint ((inf_idem _).trans bot)
  exact h _ (closedBall_mem_nhds g hρ) (by simpa only [inf_idem, V.size_above_div _ measurableSet_closedBall] using lim)

end Frobenius

end FontaineMazurTheory.Monodromy
