import Gln.GaussianModel.Varieties.Relation.JetDimension

noncomputable section
namespace GaussianVarieties.Germs
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked MulOpposite Omega Asymptotics
open RamanujanBound (IsHard copyAlong)
variable {S : Blocks} {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [DecidableEq α] [IsHard (lin F)] [IsHard (lin R)] {γ : Germs F R}
  [γ.HasSections] {W Z : Problem S F α} {a₀ a N : ℕ} {δ : ℝ} {μ : ∀ ⦃α : Type⦄ [Fintype α], Problem S F α → ℝ}

theorem Test.unmarked (t : γ.Test S.room μ) {G : Option (needed W (a, δ)) → F} {e : GaussianFoundations.Site ↪ GaussianFoundations.Site} (model : γ.Models (·.1) (fun _ => a) N G)
    (apart : ∀ w ∈ W, ∀ a, Lies (Set.range e)ᶜ (w.2 a, γ.lift (w.2 a)))
    (big : ∀ i, (Fintype.card α + 1) * Module.finrank Qbar (S.sections (γ.round (fun _ => a) i)) ≤ N * S.volume (γ.n i)) (count : W.Countable) :
    γ.RegularFrom S.room (unmarked (copyAlong e <| G ·)) ∧ N * μ (unmarked (copyAlong e <| G ·)) = γ.dim W (fun _ => a) * μ (∅ : Problem S F Unit) := by
  obtain ⟨f, P, -, iso, lim⟩ := exists_base model apart big count
  rw [show piece _ ∅ f = ∅ ∪ .ker (.diagonal fun _ => f none) by ext; simp [piece, Conds.problem, Conds.ofTuple, Problem.ker, Option.exists, eq_comm]] at iso
  have := count.to_subtype
  replace iso := t.iso iso (Set.countable_range _) (Set.countable_empty.union (Set.countable_range _))
  obtain ⟨r, h⟩ := t.multiple (φ := .id F) (γ.regular_empty S (α := Unit)) (by simp) (f none)
  refine ⟨iso.1.2 r, ?_⟩
  rw [(iso.2 (iso.1.2 r)).trans h, ← mul_assoc, ← pair_zero (s := ∅), tendsto_nhds_unique (lim ∅ 0 0 fun _ => .zero) (((lifts_honest_of_countable count).tight.tendsto fun _ => a).congr fun i => ?_)]
  rw [Omega.both, (inf_of_le_left fun _ _ => ?_ : _ ⊓ each .. = _), solutions_oddPart, rows_inf, ← size_map (Omega.copy R far) ((lifts_honest_of_countable count).1 i),
    show γ.round (fun _ => a) i = _ from γ.round_int a i]; · rfl
  exact (Submodule.mem_iInf _).2 fun _ => mem_solutions.2 (by rintro _ ⟨_, ⟨j, -, rfl⟩, rfl⟩; simp)

theorem IsOmega.exists_jets [Nontrivial S.Ring] (o : γ.IsOmega W (a, δ) N Z) (reg : γ.RegularFrom (a + S.room) W) (ha : S.room ≤ a) (d : δ ∈ Set.Ioc 0 1) (t : γ.Test (a + S.room) μ) :
    ∃ (A I : Problem S F α) (B : ℕ → Problem S F α) (v : ℕ → ℝ), I.Countable ∧ γ.RegularFrom (a + S.room) A ∧ N * μ A = γ.dim W (fun _ => a) * μ (.shift a (∅ : Problem S F Unit)) ∧
      Tendsto (N * v ·) atTop (𝓝 (S.jetRank δ)) ∧ (∀ j, γ.RegularFrom (a + S.room) (B j) ∧ μ (B j) = v j * μ W) ∧ ∀ b : S.ι → ℝ, (∀ k, S.room ≤ b k) →
        (∀ j, γ.dim (B j) (b · + a) = v j * γ.dim W (b · + a)) ∧ (∀ ε > 0, ∀ᶠ j in atTop, γ.dim (B j ∪ I) (b · + a) ≤ ε) ∧
        γ.dim (Z.shift a ∪ (A ∪ I)) (b · + a) = γ.dim (Z.shift a) (b · + a) ∧
        (∀ w, γ.Lower W a b w δ → S.jetRank δ * w ≤ N * γ.dim A (b · + a) - N * γ.dim (A ∪ I) (b · + a)) ∧ ∀ w, ∀ V ⊆ W, V.Finite →
          (γ.Upper V a 0 b w δ → N * γ.dim A (b · + a) - N * γ.dim (Z.shift a) (b · + a) ≤ S.jetRank δ * w) ∧
          (γ.Upper V a a b w δ → ∀ j, N * (γ.dim A (b · + a) + γ.dim (B j) (b · + a) - γ.dim (graph A (B j) I) (b · + a)) ≤ S.jetRank δ * w) := by
  obtain ⟨G, e, model, apart, big, eq⟩ := o
  obtain ⟨ry, free⟩ := (t.shift le_rfl).unmarked model apart big reg.1
  replace big (i) := (Nat.le_mul_of_pos_left _ (by simp)).trans (big i)
  let σ : S.Spot ⊕ S.ι → needed W (a, δ) := Sum.elim (fun p => ⟨p.mark, .inl (.inl p), rfl⟩) (needed.corner W _)
  obtain ⟨p, hp, lim, meet⟩ := exists_generic (S := S) (γ := γ) (N := N) (G := (G <| ·.map σ)) d ha (by
    rw [← show Subtype.val ∘ σ = Sum.elim Blocks.Spot.mark (corner S (a - δ)) from Sum.comp_elim ..]
    exact IsModel.reindex model _) e
  let T (Q : Set (Sided W (a, δ) α)) := Omega.translate Q (copyAlong e <| G ·)
  have ker (c : F) : Problem.ker (S := S) (.diagonal fun _ : α => c) = .range fun k => (.zero, Pi.single k c) :=
    congrArg Set.range (funext fun k => Prod.ext rfl (funext fun j => by simp [Matrix.diagonal_apply, Pi.single_apply]))
  have union (P Q) : T (P ∪ Q) = T P ∪ T Q := by simp only [T, Omega.translate, Set.image_union]; exact Set.union_union_distrib_left ..
  have ey : Omega.unmarked (copyAlong e <| G ·) = T (frozen W _) := by simp only [T, Omega.translate, frozen, ker, ← Set.range_comp]; exact Sum.range_eq _
  have ez : T (frozen W _ ∪ diagonal W _) = Z := by
    simp only [T, Omega.translate, frozen, diagonal, ker, Set.image_union, ← Set.range_comp]
    rw [eq, problem, Sum.range_eq, Sum.range_eq]; exact congrArg _ (Set.union_comm ..)
  have ed (Q) : T (Q ∪ vanishing W _) = T Q ∪ divisible S F α a := by
    simp [T, Omega.translate, Set.image_union, Set.union_assoc, vanishing, ← Set.range_comp, divisible, Function.comp_def]
  have shift (b) := (γ.dim_shift (a := a) (b := b) (T (frozen W _))).imp_right fun h => h (ey ▸ Set.forall_mem_range.2 fun _ => rfl)
  rw [ey] at ry free
  have ca := ry.1.union (t := divisible S F α a) (Set.countable_range _)
  have ci : (T (diagonal W _)).Countable := (Set.countable_range _).union ((Set.countable_range _).image _)
  have same := t.eq_of_gap (g := 1) (ry.shift a).1 ca fun b _ => ⟨by simp, by rw [gap_one, (shift b).1, (shift b).2]; ring⟩
  have mul {μ} (t : γ.Test (S := S) (a + S.room) μ) (j) := t.multiple reg (φ := copyAlong e)
    (fun w m k c => Apart.commute ⟨_, RamanujanBound.lies_copyAlong e c, (lies_prod.1 (apart w m k)).1⟩) (1 - p j)
  simp only [rank_one_sub (hp _).1, sub_sub_cancel] at mul
  refine ⟨_, _, _, _, ci, same.1.1 (ry.shift a), same.2 (ry.shift a) ▸ free, lim, mul t, fun b hb => ?_⟩
  have high (k) : S.room ≤ b k + a := le_add_of_le_of_nonneg (hb k) (by simp)
  refine ⟨fun j => by linarith [(mul t j).2, (mul (t.sub_dim 1 (b := (b · + a)) fun k => by push_cast; linarith [hb k]) j).2], fun ε pos => ?_,
    by rw [Set.union_right_comm, ← union, ez, (γ.dim_shift Z).1], fun w h => by rw [← ed, ← union]; exact h.le_dim model apart reg.1 big d ha high,
    fun w V sub fin => ⟨fun h => ?_, fun h j => le_trans ?_ (h.dim_le model apart reg.1 big d sub fin (.inr ⟨rfl, rfl, rfl⟩)).2⟩⟩
  · obtain ⟨η, ep, lt⟩ := exists_pos_mul_lt pos (Fintype.card α)
    refine (meet _ high η ep).mono fun j h => ?_
    grw [← lt.le, ← h]
    refine γ.dim_le_card (((mul t j).1.1).union ci) countable_tuple (pos_of_high high) ?_
    rintro _ ⟨_, ⟨_ | q, rfl⟩, rfl⟩ k
    exacts [.inl (.inr (ker _ ▸ ⟨k, rfl⟩)), .inr (.inr ⟨_, ⟨(q, k), rfl⟩, Prod.ext rfl (funext fun _ => by simp [Pi.single_apply, needed.of, σ])⟩)]
  · have eq (V : Problem S F α) := (γ.shift_eq V V 0 b S.divides_room hb a).1
    rw [(shift _).2, eq, eq, ← ez]; simpa using (h.dim_le model apart reg.1 big d sub fin (.inl ⟨rfl, rfl, rfl⟩)).1
  · rw [← ed, ← mul_add, ← mul_sub]; gcongr _ * ?_
    have := reg.1.to_subtype
    refine γ.dim_graph_le ((Set.countable_range _).union (Set.countable_range _)) ((Set.countable_range _).union (Set.countable_range _)) (Set.countable_range _)
      (mul t j).1.1 (pos_of_high high) fun y z r m => ?_
    obtain ⟨m, fix⟩ := (Marked.sol_ker _ _ _ z).le m
    have kill {c} (h : p j * c = 0) (k) : y.act (op (copyAlong e c)) (r k) = 0 := by
      rw [show c = (1 - p j) * c by simp [sub_mul, h], map_mul, op_mul, map_mul, Module.End.mul_apply]
      exact (congrArg _ (congrFun ((y.mat_diagonal _).symm.trans fix) k)).trans (map_zero _)
    rw [SetLike.mem_coe, mem_conds] at m
    rw [sol_translate z]
    refine mem_markedSolutionSubmodule.2 ⟨fun k => ⟨m.1 k, kill (hp j).2.1 k⟩, ?_⟩
    rintro _ (⟨w, rfl⟩ | ⟨q, rfl⟩); · simpa using m.2 w w.2
    rw [Finset.sum_eq_single q.2 (by simp +contextual) (by simp)]; simpa [z, σ] using kill ((hp j).2.2 q.1) q.2

theorem Test.tendsto_jets (t : γ.Test (a + S.room) μ) (reg : γ.RegularFrom a₀ W) (ha : a₀ + S.room ≤ a) {N : ℝ → ℕ} {Z : ℝ → Problem S F α}
    (h : ∀ δ ∈ Set.Ioc 0 1, γ.IsOmega W (a, δ) (N δ) (Z δ) ∧ γ.RegularFrom S.room (Z δ)) :
    Tendsto (fun δ => (γ.dim W (fun _ => a) * μ (.shift a (∅ : Problem S F Unit)) - N δ * μ ((Z δ).shift a)) / S.jetRank δ) (𝓝[>] 0) (𝓝 (μ W)) := by
  obtain _ | _ := subsingleton_or_nontrivial S.Ring
  · obtain ⟨_, _, -, -, k⟩ := t
    have {α : Type} [Fintype α] (W : Problem S F α) (b) : γ.dim W b = 0 := tendsto_nhds_unique ((γ.approx W).dim b) (by simp)
    have {α : Type} [Fintype α] (W : Problem S F α) : μ W = 0 := by simpa [this] using (k W).1
    simp [this]
  choose! A I B v ci ra free lim mul dims using fun δ d => (h δ d).1.exists_jets (reg.mono (by omega)) (by omega) d t
  let l := (𝓝[>] (0 : ℝ)).curry (atTop : Filter ℕ)
  have thin : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Set.Ioc 0 1 := Ioc_mem_nhdsGT one_pos
  have all : ∀ᶠ k in l, k.1 ∈ Set.Ioc 0 1 := eventually_curry_iff.2 (thin.mono fun _ h => .of_forall fun _ => h)
  have np (δ d) : (0 : ℝ) < N δ := let ⟨_, _, m, _⟩ := (h δ d).1; m.1
  have key : Omega.Small (a + S.room) l (fun k => S.jetRank k.1 / N k.1) fun k b => letI G := graph (A k.1) (B k.1 k.2) (I k.1)
      max (max (γ.dim (B k.1 k.2 ∪ I k.1) b) (γ.gap ((Z k.1).shift a) 1 (A k.1 ∪ I k.1) b))
        (max (γ.dim (A k.1) b - γ.dim G b) (γ.dim (B k.1 k.2) b + γ.dim (A k.1 ∪ I k.1) b - γ.dim G b)) := fun b hb ε pos => by
    obtain ⟨b, rfl⟩ : ∃ c : S.ι → ℝ, b = (c · + a) := ⟨(b · - a), by simp⟩
    replace hb (k) : S.room ≤ b k := by have := hb k; push_cast at this; linarith
    have p : 0 < ε / 2 := half_pos pos
    choose V sub fin up using fun c => γ.exists_upper W (a := a) c (by omega) hb (lt_add_of_pos_right _ p)
    refine eventually_curry_iff.2 ?_
    filter_upwards [thin, nhdsWithin_le_nhds (up 0), nhdsWithin_le_nhds (up a),
      nhdsWithin_le_nhds <| reg.eventually_lower ha (fun k => (Nat.one_le_cast.2 (NeZero.pos S.room)).trans (hb k)) (sub_lt_self _ p)] with δ d x y z
    obtain ⟨eq, meet, same, low, up⟩ := dims δ d b hb
    have rp := S.jetRank_pos d.1
    have np := np δ d
    filter_upwards [meet (ε * (S.jetRank δ / N δ)) (by positivity), ((lim δ d).mul_const (γ.dim W (b · + a))).eventually_const_le (sub_lt_self _ (mul_pos rp p))] with j meet big
    replace x := (up _ _ (sub _) (fin _)).1 x; replace y := (up _ _ (sub _) (fin _)).2 y j; replace z := low _ z
    rw [mul_assoc, ← eq] at big
    rw [gap_one, same]
    refine max_le (max_le meet ?_) (max_le ?_ ?_) <;> rw [← mul_div_assoc, le_div_iff₀ np] <;> linarith
  have null {V : ℝ × ℕ → Problem S F α} (r : ∀ k, k.1 ∈ Set.Ioc 0 1 → γ.RegularFrom (a + S.room) (V k)) := key.le' (f := (γ.defect <| V ·))
    (all.mono fun k d b l => by simp [(r k d).2 b l, γ.dim_nonneg])
  have rz := null fun k d => (h _ d).2.shift a
  have one := (t.modulo (I := (I ·.1)) (all.mono fun k d => ⟨(ra _ d).1, (mul _ d k.2).1.1, ci _ d⟩) (null (ra ·.1)) (null fun k d => (mul _ d k.2).1) (key.le (by simp)) (key.le (by simp))
    (key.le (by simp))).2.sub ((t.near (g := fun _ => 1) (W' := fun k => A k.1 ∪ I k.1) (key.le (by simp [γ.dim_nonneg])) (key.le (by simp))).2 rz)
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => ?_
  filter_upwards [thin, eventually_curry_iff.1 (Metric.nhds_basis_closedBall.tendsto_right_iff.1 one.tendsto_div_nhds_zero ε pos)] with δ d small
  have rp := S.jetRank_pos d.1
  rw [← mul_div_cancel_left₀ (μ W) rp.ne']
  refine le_of_tendsto (tendsto_const_nhds.dist (((lim δ d).mul_const _).div_const _)) (small.mono fun j h => le_of_eq_of_le ?_ (Metric.mem_closedBall.1 h))
  rw [dist_eq_norm, dist_zero_right, ← free δ d, (mul δ d j).2, div_div_eq_mul_div]; congr 1; ring

end GaussianVarieties.Germs
