import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.JointPlaces

namespace FormsAsCovers.Period.Over

open FormsAsCovers.Graph Grand Grand.Place Grand.Limit Filter Topology
open Limit.Build (HasOrder maj size)
open Chow (of)

noncomputable section

section

variable {E : Type} [AddCommGroup E] {m d : ℕ} {Y : Numbers E m} {S : Set (Val E)} {D Q : Val E → ℝ} {φ ψ : ℕ → E}

theorem exists_finset (h : IsToric D) : ∃ s : Finset E, ∀ G G' : Val E, Set.EqOn G G' s → D G = D G' := by
  classical
  obtain ⟨_, _, ⟨s, a, rfl⟩, ⟨t, b, rfl⟩, rfl⟩ := h
  exact ⟨s ∪ t, fun G G' e => congrArg₂ (· - ·) (Finset.sup'_congr a rfl fun _ m => e (by simp [m])) (Finset.sup'_congr b rfl fun _ m => e (by simp [m]))⟩

theorem livesOn_of_countable (h : ∀ s : Set E, s.Countable → LivesOn Y {G | ∃ G' ∈ S, Set.EqOn G' G s}) : LivesOn Y S := fun D a b c e => by
  choose s eq using fun k => exists_finset (a k)
  exact h (⋃ k, s k) (Set.countable_iUnion fun _ => Finset.countable_toSet _) a b c fun G ⟨G', m, same⟩ =>
    (e G' m).congr fun k => eq k _ _ (same.mono (Set.subset_iUnion (fun k => (s k : Set E)) k))

variable (Y D) in
structure IsNull : Prop where
  toric : IsToric D
  nonneg : 0 ≤ D
  eq (x) : Y.num (of D * x) = 0

theorem livesOn_null (h : LivesOn Y S) {N : Set (Val E → ℝ)} (count : N.Countable) (null : ∀ D ∈ N, IsNull Y D) : LivesOn Y {G ∈ S | ∀ D ∈ N, D G = 0} := by
  obtain rfl | ne := N.eq_empty_or_nonempty
  · simpa
  obtain ⟨T, rfl⟩ := count.exists_eq_range ne
  simp only [Set.forall_mem_range] at null ⊢
  refine fun D a p anti t x n => tendsto_order.2 ⟨fun _ l => .of_forall fun k => l.trans_le (num_nonneg Y (p k) n), fun ε e => ?_⟩
  refine h.eventually_lt (T := fun k => T k.unpair.1) (N := 0) a anti (fun _ => (null _).1) (fun _ => (null _).2) n (fun _ => ((null _).3 x).le) hasSum_zero
    (fun G m u s v l => ((t G ⟨m, fun i => ?_⟩).eventually_le_const ((s.nonneg fun _ => (null _).2 G).trans_lt l)).exists) e
  simpa [Function.comp_def] using s.summable.tendsto_atTop_zero.comp (tendsto_atTop_mono (Nat.right_le_pair i) tendsto_id)

theorem exists_majorant (a : IsMajorant Y d Q φ) (b : IsMajorant Y d Q ψ) : ∃ χ, IsMajorant Y d Q χ ∧ ∀ (G : Val E) u, HasSum (fun i => |G (χ i)|) u →
    ∃ x y, HasSum (fun i => |G (φ i)|) x ∧ HasSum (fun i => |G (ψ i)|) y ∧ x + y = u := by
  obtain ⟨⟨q, M, s, a⟩, -, N, t, b⟩ := And.intro a b
  let e := Equiv.natSumNatEquivNat.symm
  refine ⟨Sum.elim φ ψ ∘ e, ⟨q, _, (e.summable_iff (f := Sum.elim M N)).2 (.sum _ s t), fun i => by dsimp; cases e i; exacts [a _, b _]⟩, fun G u h => ?_⟩
  replace h := (e.hasSum_iff (f := fun i => |G (Sum.elim φ ψ i)|)).1 h
  obtain ⟨x, l⟩ := h.summable.comp_injective Sum.inl_injective
  obtain ⟨y, r⟩ := h.summable.comp_injective Sum.inr_injective
  exact ⟨x, y, l, r, (l.sum r).unique h⟩

end

variable {n k m d : ℕ} [HasField n]

variable (n) in
abbrev Wide := Joint n × (ℕ →₀ ℝ)

def extra (y : ℕ → ℝ) : Val (ℕ →₀ ℝ) := (Finsupp.linearCombination ℝ y).toAddMonoidHom

def val (q : Pair n × (ℕ → ℝ)) : Val (Wide n) := q.1.val.coprod (extra q.2)

theorem val_smul (q) (c : ℝ) (φ : Wide n) : val q (c • φ) = c * val q φ := by
  have (φ : Joint n) : q.1.val (c • φ) = c * q.1.val φ := (congrArg₂ (· + ·) (q.1.chain.G.map_smul c φ.1.val) (q.1.det.G.map_smul c φ.2.val)).trans (mul_add c ..).symm
  simp [val, extra, this, mul_add]

theorem continuous_extra {D} (h : IsToric D) : Continuous fun y => D (extra y) := by
  have (s : Finset (ℕ →₀ ℝ)) (a) : Continuous fun y => s.sup' a (extra y) :=
    .finset_sup'_apply (f := fun φ y => extra y φ) a fun φ _ => continuous_finsetSum _ fun i _ => (continuous_apply i).const_smul (φ i)
  obtain ⟨_, _, ⟨s, a, rfl⟩, ⟨t, b, rfl⟩, rfl⟩ := h
  exact (this s a).sub (this t b)

variable {Y : Numbers (Wide n) m} {Q : Val (Wide n) → ℝ}

variable (Y d Q) in
structure Sized : Prop where
  dim : m = d + 1
  polytope : IsPolytope Q
  big : 0 < Y.num (of Q ^ m)
  old : ∃ k C, ∀ φ : Joint n, Below Y d Q (fun G => |G (φ, 0)|) (C * φ.gauge k)
  new (i) : ∀ ε > 0, ∀ᶠ t in 𝓝 0, Below Y d Q (fun G => |G (0, .single i t)|) ε

theorem Sized.livesOn (z : Sized d Y Q) {S : Set (Pair n)} (h : LivesOn Y {G | G.comp (.inl ..) ∈ Pair.val '' S}) : LivesOn Y (val '' {q | q.1 ∈ S}) := by
  refine livesOn_of_countable fun s count => ?_
  obtain ⟨φ, sub⟩ := Set.countable_iff_exists_subset_range.1 count
  obtain ⟨e⟩ : Nonempty (ℕ ≃ (ℕ × ℕ) × ℕ) := inferInstance
  have (j : ℕ) : ∃ q : ℚ, Below Y d Q (fun G => |G (0, .single (e j).1.2 (q - (φ (e j).1.1).2 (e j).1.2))|) ((1 / 2) ^ j) ∧
      dist (q - (φ (e j).1.1).2 (e j).1.2) 0 < (1 / 2) ^ j :=
    Rat.denseRange_cast.mem_nhds ((tendsto_sub_nhds_zero_iff.2 tendsto_id).eventually ((z.new (e j).1.2 ((1 / 2) ^ j) (by positivity)).and
      (Metric.ball_mem_nhds (0 : ℝ) (ε := (1 / 2) ^ j) (by positivity))))
  choose q below near using this
  refine (h.summable ⟨z.polytope, _, summable_geometric_two, below⟩ z.dim).mono ?_
  rintro G ⟨⟨p, m, old⟩, -, sum⟩
  have lin (a i) : G (0, .single i ((φ a).2 i)) = (φ a).2 i * G (0, .single i 1) := by
    have far : Tendsto (fun j => e.symm ((a, i), j)) atTop atTop := (e.symm.injective.comp (Prod.mk_right_injective _)).nat_tendsto_atTop
    have x := (squeeze_zero (fun _ => dist_nonneg) (near · |>.le) summable_geometric_two.tendsto_atTop_zero).comp far
    have y := sum.tendsto_atTop_zero.comp far
    let g : ℝ →+ ℝ := G.comp ((AddMonoidHom.inr ..).comp (Finsupp.singleAddHom i))
    have eq (t) : G (0, .single i t) = g t := rfl
    have rat (q : ℚ) : g q = q * g 1 := by simpa using map_ratCast_smul g ℝ ℝ q 1
    simp only [Function.comp_def, e.apply_symm_apply, eq, map_sub g, rat] at x y ⊢
    have := tendsto_nhds_unique (((tendsto_sub_nhds_zero_iff.1 (tendsto_iff_dist_tendsto_zero.2 x)).mul_const (g 1)).sub_const (g ((φ a).2 i))).abs y
    linarith [abs_eq_zero.1 this]
  refine ⟨_, ⟨(p, fun i => G (0, .single i 1)), m, rfl⟩, .mono sub (Set.forall_mem_range.2 fun a => ?_)⟩
  rw [val, old, ← Prod.fst_add_snd (φ a), map_add G, Prod.fst_add_snd]
  refine congrArg (G ((φ a).1, 0) + ·) (.trans ?_ ((map_finsuppSum (G.comp (.inr ..)) _ _).symm.trans (congrArg _ (φ a).2.sum_single)))
  exact Finset.sum_congr rfl fun i _ => (lin a i).symm

theorem livesOn_support {S : Set (Pair n × (ℕ → ℝ))} (h : LivesOn Y (val '' S)) :
    LivesOn Y (val '' {q ∈ S | ∀ D, IsToric D → IsNull Y (fun G => D (G.comp (.inr ..))) → D (extra q.2) = 0}) := by
  obtain ⟨N, sub, count, eq⟩ := TopologicalSpace.isOpen_biUnion_countable {D | IsToric D ∧ IsNull Y fun G => D (G.comp (.inr ..))}
    (fun D => {y | D (extra y) ≠ 0}) fun D m => isOpen_ne_fun (continuous_extra m.1) continuous_const
  refine (livesOn_null h (count.image fun D G => D (G.comp (.inr ..))) (Set.forall_mem_image.2 fun _ m => (sub m).2)).mono ?_
  rintro _ ⟨⟨q, m, rfl⟩, z⟩
  refine ⟨q, ⟨m, fun D a b => by_contra fun ne => ?_⟩, rfl⟩
  obtain ⟨D, m, ne⟩ := Set.mem_iUnion₂.1 (eq.ge (Set.mem_iUnion₂.2 ⟨D, ⟨a, b⟩, ne⟩))
  exact ne (by simpa [val] using z _ ⟨D, m, rfl⟩)

open _root_.FormsAsCovers.Graph.Measure (orders)

variable (k) in
structure Place (b : ℕ → ℝ) (S : Set (Pair n × (ℕ → ℝ))) where
  q : Pair n × (ℕ → ℝ)
  mem : q ∈ S
  chain : HasOrder (orders n k).weak q.1.chain
  det : HasOrder (orders (base n) k).weak q.1.det
  sum : Summable fun i => |b i * q.2 i|
  ne_zero : val q ≠ 0

namespace Place

variable {b : ℕ → ℝ} {S : Set (Pair n × (ℕ → ℝ))} (p : Place k b S)

def weak : ℝ := maj (orders n k).weak p.q.1.chain + maj (orders (base n) k).weak p.q.1.det + ∑' i, |b i * p.q.2 i|

def strong : ℝ := maj (orders n k).strong p.q.1.chain + maj (orders (base n) k).strong p.q.1.det + ∑' i, (1 / 2) ^ i * |b i * p.q.2 i|

theorem chain' : HasOrder (orders n k).strong p.q.1.chain := (p.chain.mono (orders n k).le).1

theorem det' : HasOrder (orders (base n) k).strong p.q.1.det := (p.det.mono (orders _ k).le).1

theorem term_le (i : ℕ) : (1 / 2) ^ i * |b i * p.q.2 i| ≤ |b i * p.q.2 i| := mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by simp) (by norm_num))

theorem sum' : Summable fun i => (1 / 2) ^ i * |b i * p.q.2 i| := p.sum.of_nonneg_of_le (fun _ => by positivity) p.term_le

theorem tsum_nonneg : 0 ≤ ∑' i, (1 / 2) ^ i * |b i * p.q.2 i| := by positivity

theorem le_weak : p.strong ≤ p.weak :=
  add_le_add_three (p.chain.mono (orders n k).le).2 (p.det.mono (orders _ k).le).2 (p.sum'.tsum_le_tsum p.term_le p.sum)

theorem abs_chain_le {φ r} (s : size (orders n k).strong φ ≤ r) : |p.q.1.chain.val φ| ≤ r * p.strong :=
  (p.chain'.abs_le s).trans (mul_le_mul_of_nonneg_left (by rw [strong]; linarith [p.det'.nonneg, p.tsum_nonneg]) ((Build.size_nonneg ..).trans s))

theorem abs_det_le {φ r} (s : size (orders (base n) k).strong φ ≤ r) : |p.q.1.det.val φ| ≤ r * p.strong :=
  (p.det'.abs_le s).trans (mul_le_mul_of_nonneg_left (by rw [strong]; linarith [p.chain'.nonneg, p.tsum_nonneg]) ((Build.size_nonneg ..).trans s))

theorem exists_le (pos : ∀ i, 0 < b i) (φ : Wide n) : ∃ M, ∀ p : Place k b S, |val p.q φ| ≤ M * p.strong := by
  refine ⟨size (orders n k).strong φ.1.1 + size (orders (base n) k).strong φ.1.2 + ∑ i ∈ φ.2.support, |φ.2 i| / ((1 / 2) ^ i * b i), fun p => ?_⟩
  rw [add_mul, add_mul, Finset.sum_mul]
  refine (abs_add_three ..).trans (add_le_add_three (p.abs_chain_le le_rfl) (p.abs_det_le le_rfl) ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)))
  have l := p.sum'.le_tsum i fun _ _ => by positivity
  have := pos i
  rw [abs_mul, abs_of_pos this] at l
  change |φ.2 i * p.q.2 i| ≤ _
  rw [abs_mul, div_mul_eq_mul_div, mul_div_assoc]
  gcongr
  rw [le_div_iff₀ (by positivity), strong]; linarith [p.chain'.nonneg, p.det'.nonneg]

theorem isLimit : Measure.IsLimit (fun p : Place k b S => val p.q) weak strong := fun ε e => by
  obtain ⟨⟨_, a, x⟩, _, c, y⟩ := And.intro ((orders n k).approx ε e) ((orders (base n) k).approx ε e)
  obtain ⟨N, small⟩ := exists_pow_lt_of_lt_one e one_half_lt_one
  have abs (φ : Wide n) : IsPolytope fun G : Val _ => |G φ| := by
    convert (isPolytope_unit φ).sup (isPolytope_unit (-φ)) using 1; ext; simp [abs_eq_max_neg]
  refine ⟨_, (((a.comp (.inl _ _)).add (c.comp (.inr _ _))).comp (.inl (Joint n) (ℕ →₀ ℝ))).add
    (.sum (s := Finset.range N) fun i _ => abs (0, .single i ((1 / 2) ^ i * b i))), fun p => ?_⟩
  rw [weak, mul_add, mul_add]
  refine (dist_add_add_le (E := ℝ) ..).trans (add_le_add ((dist_add_add_le (E := ℝ) ..).trans ?_) ?_)
  · simpa [val, Pair.val, Real.dist_eq] using add_le_add (x _ p.chain) (y _ p.det)
  have eq (i) : |val p.q (0, .single i ((1 / 2) ^ i * b i))| = (1 / 2) ^ i * |b i * p.q.2 i| := by simp [val, extra, mul_assoc, -Finsupp.single_mul]
  simp only [Finset.sum_apply, eq]
  rw [← p.sum'.sum_add_tsum_nat_add N, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity), ← tsum_mul_left]
  refine Summable.tsum_le_tsum_of_inj (· + N) (add_left_injective N) (fun _ _ => by positivity) (fun i => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    ((summable_nat_add_iff N).2 p.sum') (p.sum.mul_left ε)
  exact (pow_le_pow_of_le_one (by simp) (by norm_num) le_add_self).trans small.le

end Place

structure Realises {P : Type} [Meets d P] (x : P → Pair n × (ℕ → ℝ)) (Y : Numbers (Wide n) m) (S : Set (Pair n × (ℕ → ℝ))) : Prop where
  mem (p) : x p ∈ S
  chains : IsChains fun p => (x p).1.chain
  dets : IsChains fun p => (x p).1.det
  mem_units (u) : u ∈ units P ↔ ∃ φ, (fun p => val (x p) φ) = u
  computes : Computes Y fun p => val (x p)
  lives {T} : (∀ᶠ p in almost P, x p ∈ T) → LivesOn Y (val '' T)

theorem exists_weak {b : ℕ → ℝ} {C} (q : IsPolytope Q) (below : ∀ φ : Joint n, Below Y d Q (fun G => |G (φ, 0)|) (C * φ.gauge k))
    (small : ∀ i, Below Y d Q (fun G => |G (0, .single i (b i))|) ((1 / 2) ^ i)) :
    ∃ φ, IsMajorant Y d Q φ ∧ ∀ p u, HasSum (fun i => |val p (φ i)|) u → HasOrder (orders n k).weak p.1.chain ∧
      HasOrder (orders (base n) k).weak p.1.det ∧ (Summable fun i => |b i * p.2 i|) ∧
      maj (orders n k).weak p.1.chain + maj (orders (base n) k).weak p.1.det + ∑' i, |b i * p.2 i| ≤ u := by
  obtain ⟨φ, s, a⟩ := (orders n k).major
  obtain ⟨ψ, t, c⟩ := (orders (base n) k).major
  have z (m) : (0 : Exponent m).gauge k = 0 := by simpa [Exponent.gauge] using Test.gauge_smul (0 : ℝ) (0 : Test (Fin m) ℝ) k
  have one : IsMajorant Y d Q fun i => ((φ i, 0), 0) := ⟨q, _, s.mul_left C, fun i => by simpa only [Joint.gauge, z, add_zero] using below (φ i, 0)⟩
  have two : IsMajorant Y d Q fun i => ((0, ψ i), 0) := ⟨q, _, t.mul_left C, fun i => by simpa only [Joint.gauge, z, zero_add] using below (0, ψ i)⟩
  obtain ⟨_, j, old⟩ := exists_majorant one two
  obtain ⟨χ, j, all⟩ := exists_majorant (ψ := fun i => (0, .single i (b i))) j ⟨q, _, summable_geometric_two, small⟩
  refine ⟨χ, j, fun p u h => ?_⟩
  obtain ⟨v, w, sum, new, rfl⟩ := all (val p) u h
  obtain ⟨x, y, l, r, rfl⟩ := old (val p) v sum
  simp only [val, Pair.val, extra, AddMonoidHom.coprod_apply, map_zero, add_zero, zero_add, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single,
    smul_eq_mul] at l r new
  replace a := @a p.1.chain x l
  replace c := @c p.1.det y r
  exact ⟨a.1, c.1, new.summable, by linarith [a.2, c.2, new.tsum_eq]⟩

abbrev divisors {b : ℕ → ℝ} {S : Set (Pair n × (ℕ → ℝ))} [Nonempty (Place k b S)] (pos : ∀ i, 0 < b i) : Divisors (Place k b S) :=
  Measure.divisors (E := Wide n) (val := fun p : Place k b S => val p.q) (h := Place.strong) (w := Place.weak)
    (fun p => (add_nonneg (add_nonneg p.chain'.nonneg p.det'.nonneg) p.tsum_nonneg).lt_of_ne' fun z : p.strong = 0 =>
      p.ne_zero (AddMonoidHom.ext fun φ => by simpa [z] using (Place.exists_le pos φ).choose_spec p)) Place.le_weak
    (fun p c φ => by exact val_smul p.q c φ) Place.isLimit (Place.exists_le pos)

theorem Sized.exists_places (z : Sized d Y Q) {S} (h : LivesOn Y (val '' S)) : ∃ (P : Type) (_ : Meets d P) (x : P → _), Realises x Y S := by
  obtain ⟨dim, q, big, ⟨k, C, below⟩, new⟩ := z
  choose b pos small using fun i => (new i ((1 / 2) ^ i) (by positivity)).exists_gt
  obtain ⟨φ, j, w⟩ := exists_weak q below small
  have lives : LivesOn Y (.range fun p : Place k b S => val p.q) := (h.summable j dim).mono <| by
    rintro _ ⟨⟨p, m, rfl⟩, z, u, s⟩; exact ⟨⟨p, m, (w p u s).1, (w p u s).2.1, (w p u s).2.2.1, z⟩, rfl⟩
  have : Nonempty (Place k b S) := not_isEmpty_iff.1 fun _ => by
    obtain ⟨H, p, o, e⟩ := exists_nonneg q
    have := lives (D := fun _ => H) (fun _ => p.toric) (fun _ => o) antitone_const (by simp) (pow_mem (of_mem_nef q) d)
    simp [e, ← pow_succ', ← dim, big.ne'] at this
  let _ := divisors (k := k) (S := S) pos
  let M : Measure.Model (Place k b S) Y d Q := ⟨(val ·.q), (·.weak), dim, .rfl, Place.le_weak, (·.1), lives, φ, j, fun p u s => (w _ u s).2.2.2⟩
  let _ : Module ℚ (Wide n) := .compHom _ (algebraMap ℚ ℝ)
  obtain ⟨Λ⟩ : Nonempty M.Limits := inferInstance
  have chains {m} [HasField m] {c : Place k b S → Chain m} {s} (f : ∀ p, (c p).IsFixed) (u : ∀ ψ, ∃ φ, ∀ p, val p.q φ = (c p).val ψ)
      (b : ∀ p {φ r}, size s φ ≤ r → |(c p).val φ| ≤ r * p.strong) : IsChains c := by
    obtain ⟨l, C, -, h⟩ := Build.exists_exponent (HasField.pos m).ne' s
    choose ψ l e using h
    exact ⟨f, fun φ => (u (ψ φ)).imp fun _ k => funext fun p => (k p).trans (e ..).symm, _, C, fun φ p => by rw [e, mul_comm C]; exact b p (l φ)⟩
  exact ⟨Place k b S, Λ.meets, (·.q), @Realises.mk _ _ _ _ _ (_) _ _ _ (·.mem)
    (chains (·.q.1.fixed) (fun ψ => ⟨((ψ, 0), 0), by simp [val, Pair.val]⟩) fun p => p.abs_chain_le)
    (chains (·.q.1.det_fixed) (fun ψ => ⟨((0, ψ), 0), by simp [val, Pair.val]⟩) fun p => p.abs_det_le) (fun _ => .rfl) Λ.computes
    fun h => (Λ.livesOn h).mono (Set.image_subset_iff.2 fun _ m => ⟨_, m, rfl⟩)⟩

end

end FormsAsCovers.Period.Over
