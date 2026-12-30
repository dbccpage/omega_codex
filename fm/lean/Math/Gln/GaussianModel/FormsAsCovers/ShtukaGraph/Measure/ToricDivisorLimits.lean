import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Basic

namespace FormsAsCovers.Graph.Measure
open Grand Grand.Place Grand.Limit Filter Topology Finset
open Chow (of)
noncomputable section

theorem exists_linear {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (r : V → W → Prop) (zero : r 0 0)
    (add : ∀ {a b x y}, r a x → r b y → r (a + b) (x + y)) (smul : ∀ (c : ℝ) {a x}, r a x → r (c • a) (c • x)) (unique : ∀ x, r 0 x → x = 0) :
    ∃ f : V →ₗ[ℝ] W, (∀ a, ∃ b, r b (f a)) ∧ ∀ {a x}, r a x → f a = x := by
  let Γ : Submodule ℝ (V × W) := { carrier := {x | r x.1 x.2}, zero_mem' := zero, add_mem' := add, smul_mem' c _ := smul c }
  obtain ⟨g, e⟩ := (LinearMap.fst ℝ V W ∘ₗ Γ.subtype).exists_leftInverse_of_injective <| LinearMap.ker_eq_bot'.2 fun x (z : x.1.1 = 0) =>
    Subtype.ext (Prod.ext z (unique _ (z ▸ x.2)))
  exact ⟨.snd ℝ V W ∘ₗ Γ.subtype ∘ₗ g, fun a => ⟨_, (g a).2⟩, fun {a x} h => congrArg (·.1.2) (LinearMap.congr_fun e ⟨(a, x), h⟩)⟩

theorem exists_quotient {A : Type} [CommRing A] [Algebra ℝ A] (δ : A →ₗ[ℝ] ℝ) : ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℝ R) (κ : A →ₐ[ℝ] R)
    (f : R →ₗ[ℝ] ℝ), Function.Surjective κ ∧ (∀ x, f (κ x) = δ x) ∧ ∀ x, (∀ y, δ (x * y) = 0) → κ x = 0 := by
  let I : Ideal A :=
    { carrier := {x | ∀ y, δ (x * y) = 0}, zero_mem' := by simp, add_mem' a b y := by simp [add_mul, a y, b y]
      smul_mem' c x h y := by simpa [mul_assoc, mul_left_comm] using h (c * y) }
  obtain ⟨g, e⟩ := (Ideal.Quotient.mkₐ ℝ I).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 Ideal.Quotient.mk_surjective)
  exact ⟨_, _, _, Ideal.Quotient.mkₐ ℝ I, δ ∘ₗ g, Ideal.Quotient.mk_surjective,
    fun x => by simpa [sub_eq_zero] using Ideal.Quotient.eq.1 (LinearMap.congr_fun e (Ideal.Quotient.mk I x)) 1, fun _ h => Ideal.Quotient.eq_zero_iff_mem.2 h⟩

variable {E P : Type} [AddCommGroup E] [Divisors P] {m d : ℕ} {Y : Numbers E m} {Q D : Val E → ℝ} {T T' : ℕ → Val E → ℝ} {u v : P → ℝ}

variable (P) in
structure Model (Y : Numbers E m) (d : ℕ) (Q : Val E → ℝ) where
  val : P → Val E
  weak : P → ℝ
  dim : m = d + 1
  mem_units {u : P → ℝ} : u ∈ units P ↔ ∃ φ, (val · φ) = u
  le (p : P) : majorant p ≤ weak p
  dense {H : P → ℝ} : IsConvex H → ∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ p, |H p - Δ (val p)| ≤ ε * weak p
  lives : LivesOn Y (.range val)
  major : ∃ φ, IsMajorant Y d Q φ ∧ ∀ p u, HasSum (fun i => |val p (φ i)|) u → weak p ≤ u

def seq (T : ℕ → Val E → ℝ) (k : ℕ) : Chow E := of (T k)

namespace Model
variable (M : Model P Y d Q)

theorem pos (p) : 0 < M.weak p := (majorant_pos p).trans_le (M.le p)

theorem convex : IsPolytope D → IsConvex fun p => D (M.val p)
  | ⟨_, h, e⟩ => e ▸ .sup' h (f := fun φ p => M.val p φ) fun φ _ => .of_unit (M.mem_units.2 ⟨φ, rfl⟩)

theorem divisor : IsToric D → IsDivisor fun p => D (M.val p) | ⟨_, _, a, b, e⟩ => e ▸ (M.convex a).isDivisor.sub (M.convex b).isDivisor

theorem abs_le (h : IsDivisor u) : ∃ C > 0, ∀ p, |u p| ≤ C * M.weak p := let ⟨C, z, l⟩ := h.exists_le; ⟨C, z, fun p => by grw [l, M.le]⟩

structure Bounded (T : ℕ → Val E → ℝ) : Prop where
  polytope (k : ℕ) : IsPolytope (T k)
  le : ∃ C > 0, ∀ k p, T k (M.val p) ≤ C * M.weak p

structure Near (u : P → ℝ) (T : ℕ → Val E → ℝ) : Prop where
  divisor : IsDivisor u
  bounded : ∃ a, M.Bounded a ∧ M.Bounded (T + a)
  near : ∀ ε > 0, ∀ᶠ k in atTop, ∀ p, |u p - T k (M.val p)| ≤ ε * M.weak p

theorem bounded_const (h : IsPolytope D) : M.Bounded fun _ => D :=
  ⟨fun _ => h, (M.abs_le (M.convex h).isDivisor).imp fun _ l => ⟨l.1, fun _ p => le_of_abs_le (l.2 p)⟩⟩

theorem near_const (a : IsToric D) : M.Near (fun p => D (M.val p)) fun _ => D := let ⟨_, p, q⟩ := isToric_iff.1 a
  ⟨M.divisor a, ⟨_, M.bounded_const p, M.bounded_const q⟩, fun _ e => .of_forall fun _ p => by simpa using (mul_pos e (M.pos p)).le⟩

theorem exists_polytopes (h : IsConvex u) : ∃ T, M.Bounded T ∧ M.Near u T := by
  choose T p l using fun k : ℕ => M.dense h (1 / (k + 1)) (by positivity)
  obtain ⟨C, z, b⟩ := M.abs_le h.isDivisor
  have b : M.Bounded T := ⟨p, C + 1, by positivity, fun k p => by
    have : (1 : ℝ) / (k + 1) ≤ 1 := div_le_self zero_le_one (by simp)
    nlinarith [neg_le_of_abs_le (l k p), le_of_abs_le (b p), M.pos p]⟩
  exact ⟨T, b, h.isDivisor, ⟨0, M.bounded_const .zero, by simpa⟩, fun ε e =>
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e).mono fun k c p => (l k p).trans (mul_le_mul_of_nonneg_right c (M.pos p).le)⟩

variable {M}

theorem Bounded.add : M.Bounded T → M.Bounded T' → M.Bounded (T + T')
  | ⟨a, C, z, l⟩, ⟨b, C', z', l'⟩ => ⟨fun k => (a k).add (b k), _, add_pos z z', fun k p => add_mul C C' _ ▸ add_le_add (l k p) (l' k p)⟩

theorem Bounded.sup : M.Bounded T → M.Bounded T' → M.Bounded (T ⊔ T')
  | ⟨a, C, z, l⟩, ⟨b, C', z', l'⟩ =>
    ⟨fun k => (a k).sup (b k), _, add_pos z z', fun k p => max_le (by nlinarith [l k p, M.pos p]) (by nlinarith [l' k p, M.pos p])⟩

namespace Near
variable (h : M.Near u T) (h' : M.Near v T')
include h

theorem toric (k) : IsToric (T k) := let ⟨_, a, b⟩ := h.bounded; isToric_iff.2 ⟨_, a.1 k, b.1 k⟩

theorem neg : M.Near (-u) (-T) := let ⟨_, a, b⟩ := h.bounded
  ⟨h.1.neg, ⟨_, b, by simpa⟩, by simpa [neg_add_eq_sub, abs_sub_comm] using h.near⟩

theorem abs_le {C} (l : ∀ p, |u p| ≤ C * M.weak p) {ε} (e : 0 < ε) : ∀ᶠ k in hyperfilter ℕ, ∀ p, |T k (M.val p)| ≤ (C + ε) * M.weak p :=
  Nat.hyperfilter_le_atTop <| (h.near ε e).mono fun k n p => by have := n p; have := l p; grind

include h'

theorem add : M.Near (u + v) (T + T') := by
  obtain ⟨_, a, b⟩ := h.bounded
  obtain ⟨_, a', b'⟩ := h'.bounded
  refine ⟨h.1.add h'.1, ⟨_, a.add a', add_add_add_comm T .. ▸ b.add b'⟩, fun ε e => ?_⟩
  filter_upwards [h.near _ (half_pos e), h'.near _ (half_pos e)] with k x y p
  exact (dist_add_add_le (u p) (v p) _ _).trans ((add_le_add (x p) (y p)).trans_eq (by ring))

theorem seq_add : seq (T + T') = seq T + seq T' := funext fun k => Chow.of_add (h.toric k) (h'.toric k)

theorem sup : M.Near (u ⊔ v) (T ⊔ T') := by
  obtain ⟨_, a, b⟩ := h.bounded
  obtain ⟨_, a', b'⟩ := h'.bounded
  refine ⟨h.1.max h'.1, ⟨_, a.add a', by rw [sup_add]; convert (b.add a').sup (b'.add a) using 2 <;> ring⟩, fun ε e => ?_⟩
  filter_upwards [h.near _ e, h'.near _ e] with k x y p using (abs_max_sub_max_le_max ..).trans (max_le (x p) (y p))

end Near

variable (M)

theorem exists_near : IsDivisor u → ∃ T, M.Near u T
  | ⟨_, h⟩ => let ⟨_, _, a⟩ := M.exists_polytopes h.convex_add; let ⟨_, _, b⟩ := M.exists_polytopes h.convex; ⟨_, by convert a.add b.neg using 1; ext; simp⟩

def ring : Subalgebra ℝ (ℕ → Chow E) := Algebra.adjoin ℝ (seq '' {T | ∃ H, IsConvex H ∧ M.Near H T})

variable {M} in
theorem Near.mem (h : M.Near u T) : seq T ∈ M.ring := by
  obtain ⟨H, a⟩ := h.1
  obtain ⟨T', -, n⟩ := M.exists_polytopes a.convex
  simpa [n.seq_add h] using M.ring.sub_mem (Algebra.subset_adjoin ⟨_, ⟨_, a.convex_add, n.add h⟩, rfl⟩) (Algebra.subset_adjoin ⟨_, ⟨_, a.convex, n⟩, rfl⟩)

variable [Module ℚ E]

theorem exists_le_below {C} (z : 0 < C) : ∃ K, ∀ {D N} {Δ : Fin d → _}, Below Y d Q D N → 0 ≤ N → (∀ i, IsPolytope (Δ i)) →
    (∀ i p, Δ i (M.val p) ≤ C * M.weak p) → Y.num (of D * ∏ i, of (Δ i)) ≤ N * K := by
  obtain ⟨φ, j, w⟩ := M.major
  obtain ⟨B, -, b⟩ := M.lives.below j
  obtain ⟨K, -, k⟩ := Below.exists_bound Y d j.polytope ((d + 1) * C * B)
  refine ⟨K, fun {D N Δ} a n q l => ?_⟩
  have r := IsPolytope.sum (s := univ) fun j _ => q j
  refine k r (b (by positivity) r.toric (Set.forall_mem_range.2 fun p u s => ?_)) a n (under_sum q)
  grw [← w p u s, Finset.sum_apply, sum_le_sum fun i _ => l i p]
  simp; nlinarith [M.pos p]

theorem exists_le {C} (z : 0 < C) : ∃ K, ∀ {D ε} {Δ : Fin d → _}, 0 < ε → IsToric D → (∀ p, D (M.val p) ≤ ε * M.weak p) → (∀ i, IsPolytope (Δ i)) →
    (∀ i p, Δ i (M.val p) ≤ C * M.weak p) → Y.num (of D * ∏ i, of (Δ i)) ≤ ε * K := by
  obtain ⟨φ, j, w⟩ := M.major
  obtain ⟨B, o, b⟩ := M.lives.below j
  obtain ⟨K, k⟩ := M.exists_le_below z
  exact ⟨B * K, fun e a l => mul_assoc _ B K ▸ k (b e a (Set.forall_mem_range.2 fun p u s => by grw [l, w p u s])) (by positivity)⟩

theorem exists_abs_le {x} (h : x ∈ M.ring) : ∃ K, ∀ k {D ε}, 0 < ε → IsToric D → (∀ p, |D (M.val p)| ≤ ε * M.weak p) → |Y.num (of D * x k)| ≤ ε * K := by
  replace h : x ∈ (Algebra.adjoin ℝ (seq '' {T | M.Bounded T})).toSubmodule := by
    refine Algebra.adjoin_le ?_ h
    rintro _ ⟨T, ⟨_, -, n⟩, rfl⟩
    obtain ⟨A, a, b⟩ := n.bounded
    rw [show seq T = seq (T + A) - seq A from funext fun k => eq_sub_of_add_eq (Chow.of_add (n.toric k) (a.1 k).toric).symm]
    exact sub_mem (Algebra.subset_adjoin ⟨_, b, rfl⟩) (Algebra.subset_adjoin ⟨_, a, rfl⟩)
  rw [Algebra.adjoin_eq_span] at h
  induction h using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨K, a⟩ := a
    obtain ⟨K', b⟩ := b
    exact ⟨K + K', fun k _ _ e t l => by simpa [mul_add] using (abs_add_le ..).trans (add_le_add (a k e t l) (b k e t l))⟩
  | smul c x _ a =>
    obtain ⟨K, a⟩ := a
    exact ⟨|c| * K, fun k _ _ e t l => by simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (a k e t l) (abs_nonneg c)⟩
  | mem x n =>
    obtain ⟨j, Δ, b, rfl⟩ := exists_prod_of_mem_closure n
    simp only [Finset.prod_apply, seq]
    obtain n | rfl := ne_or_eq j d
    · exact ⟨0, fun k => by simp [num_eq_zero_of_ne Y _ (Δ · k) (by have := M.dim; omega)]⟩
    choose C _ l using fun i => (b i).le
    obtain ⟨B, c⟩ := Finite.exists_le C
    refine (M.exists_le (C := max B 1) (by simp)).imp fun K h k D ε e t a => ?_
    replace h {D} t a := h (D := D) e t a (fun i => (b i).1 k) fun i p => (l i k p).trans (mul_le_mul_of_nonneg_right (le_max_of_le_left (c i)) (M.pos p).le)
    exact abs_le'.2 ⟨h t fun p => le_of_abs_le (a p), by simpa using h t.neg fun p => (neg_le_abs _).trans (a p)⟩

variable {M} in
theorem Near.exists_bound (h : M.Near u T) {x} (m : x ∈ M.ring) : ∃ K, ∀ᶠ k in hyperfilter ℕ, |Y.num (of (T k) * x k)| ≤ K :=
  let ⟨_, b⟩ := M.exists_abs_le m; let ⟨_, z, l⟩ := M.abs_le h.1; ⟨_, (h.abs_le l one_pos).mono fun k => b k (by positivity) (h.toric k)⟩

variable {M} in
theorem Near.smul (h : M.Near u T) {c : ℝ} (z : 0 ≤ c) : ∃ q : ℕ → ℚ, Tendsto (fun k => (q k : ℝ)) atTop (𝓝 c) ∧ M.Near (c • u) fun k => (q k : ℝ) • T k := by
  obtain ⟨q, anti, lt, t⟩ := c.exists_seq_rat_strictAnti_tendsto
  have o (k) := z.trans_lt (lt k)
  have le (k) : (q k : ℝ) ≤ q 0 := mod_cast anti.antitone k.zero_le
  have s {T} : M.Bounded T → M.Bounded fun k => (q k : ℝ) • T k := fun ⟨a, C, z, l⟩ => ⟨fun k => (a k).ratCast_smul (mod_cast (o k).le), _, mul_pos (o 0) z,
    fun k p => by have := o k; have := M.pos p; grw [Pi.smul_apply, smul_eq_mul, l, le k, mul_assoc]⟩
  obtain ⟨A, a, b⟩ := h.bounded
  obtain ⟨C, -, l⟩ := M.abs_le h.1
  refine ⟨q, t, h.1.const_mul c, ⟨_, s a, by convert s b using 1; ext1; simp⟩, fun ε e => ?_⟩
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos e) (q 0 : ℝ)
  filter_upwards [h.near δ d, ((t.const_sub c).abs.mul_const C).eventually_le_const (u := ε / 2) (by simpa)] with k n r p
  have := o k; have := M.pos p
  grw [show (c • u) p - ((q k : ℝ) • T k) (M.val p) = (c - q k) * u p + q k * (u p - T k (M.val p)) by simp; ring, abs_add_le, abs_mul, abs_mul, l, n,
    abs_of_pos (o k), ← mul_assoc, r, le k, ← mul_assoc, small]
  linarith

structure Limits where
  R : Type
  [ring : CommRing R]
  [algebra : Algebra ℝ R]
  cl : (P → ℝ) →ₗ[ℝ] R
  deg : R →ₗ[ℝ] ℝ
  exists_divisor (u : P → ℝ) : ∃ v, IsDivisor v ∧ cl v = cl u
  span : Algebra.adjoin ℝ (cl '' {H | IsConvex H}) = ⊤
  zero {j : ℕ} {u : Fin j → P → ℝ} {T : Fin j → ℕ → Val E → ℝ} : (∀ i, M.Near (u i) (T i)) → (∀ k, ∏ i, of (T i k) = 0) → ∏ i, cl (u i) = 0
  tendsto {j : ℕ} {u : Fin j → P → ℝ} {T : Fin j → ℕ → Val E → ℝ} : (∀ i, M.Near (u i) (T i)) →
    Tendsto (fun k => Y.num (∏ i, of (T i k))) (hyperfilter ℕ) (𝓝 (deg (∏ i, cl (u i))))

instance : Nonempty M.Limits := by
  obtain ⟨lim, -, hl⟩ := exists_linear (fun (f : ℕ → ℝ) (a : ℝ) => Tendsto f (hyperfilter ℕ) (𝓝 a)) tendsto_const_nhds (fun a b => a.add b)
    (fun c _ _ a => a.const_smul c) fun _ t => tendsto_nhds_unique t tendsto_const_nhds
  obtain ⟨R, _, _, κ, f, onto, hf, null⟩ := exists_quotient (lim ∘ₗ Y.num.compLeft ℕ ∘ₗ M.ring.val.toLinearMap)
  replace null (x : M.ring) (h : ∀ y ∈ M.ring, Tendsto (fun k => Y.num (x.1 k * y k)) (hyperfilter ℕ) (𝓝 0)) := null x fun y => hl (h y y.2)
  let r (u x) := ∃ T, ∃ a : M.ring, M.Near u T ∧ a = seq T ∧ κ a = x
  have smul {c : ℝ} {u x} (z : 0 ≤ c) : r u x → r (c • u) (c • x) := by
    rintro ⟨T, a, h, e, rfl⟩
    obtain ⟨q, t, n⟩ := h.smul z
    refine ⟨_, ⟨_, n.mem⟩, n, rfl, ?_⟩
    rw [← map_smul, ← sub_eq_zero, ← map_sub]
    refine null _ fun y m => ?_
    simpa [e, seq, Chow.of_ratCast_smul (h.toric _), sub_mul] using
      ((tendsto_sub_nhds_zero_iff.2 t).mono_left Nat.hyperfilter_le_atTop).zero_mul_isBoundedUnder_le (g := fun k => Y.num (of (T k) * y k)) (h.exists_bound m)
  obtain ⟨cl, all, hc⟩ := exists_linear r ⟨_, 0, M.near_const .zero, funext fun _ => Chow.of_zero.symm, map_zero _⟩
    (fun ⟨_, a, h, e, x⟩ ⟨_, b, h', e', y⟩ => ⟨_, a + b, h.add h', by simp [h.seq_add h', e, e'], by simp [x, y]⟩)
    (fun c u x h => (le_total 0 c).elim (smul · h) fun z => by
      obtain ⟨T, a, h, e, k⟩ := h
      simpa using smul (x := -x) (neg_nonneg.2 z) ⟨_, -a, h.neg, by ext; simp [e, seq], by simp [k]⟩) <| by
      rintro _ ⟨T, a, h, e, rfl⟩
      refine null _ fun y m => Metric.tendsto_nhds.2 fun ε z => ?_
      obtain ⟨K, b⟩ := M.exists_abs_le m
      obtain ⟨δ, d, l⟩ := exists_pos_mul_lt z K
      filter_upwards [h.abs_le (C := 0) (by simp) d] with k n
      simpa [e, seq] using (b k d (h.toric k) (by simpa using n)).trans_lt (mul_comm K δ ▸ l)
  replace all (u) : ∃ v, IsDivisor v ∧ cl v = cl u := (all u).imp fun _ h => ⟨let ⟨_, _, n, _⟩ := h; n.1, hc h⟩
  replace hc {u T} (h : M.Near u T) : cl u = κ ⟨_, h.mem⟩ := hc ⟨_, _, h, rfl, rfl⟩
  have prod {j} {u : Fin j → _} {T : Fin j → _} (h : ∀ i, M.Near (u i) (T i)) : ∃ a : M.ring, (∀ k, a.1 k = ∏ i, of (T i k)) ∧ κ a = ∏ i, cl (u i) :=
    ⟨∏ i, ⟨_, (h i).mem⟩, by simp [seq], by simp [hc (h _)]⟩
  refine ⟨R, cl, f, all, eq_top_iff.2 fun x _ => ?_, fun h z => ?_, fun {j u T} h => ?_⟩
  · obtain ⟨⟨a, m⟩, rfl⟩ := onto x
    induction m using Algebra.adjoin_induction with
    | mem x m => obtain ⟨T, ⟨H, c, n⟩, rfl⟩ := m; exact Algebra.subset_adjoin ⟨H, c, hc n⟩
    | algebraMap c => exact (κ.commutes c).symm ▸ Subalgebra.algebraMap_mem _ c
    | add x y a b p q => exact (map_add κ ⟨x, a⟩ ⟨y, b⟩).symm ▸ add_mem (p trivial) (q trivial)
    | mul x y a b p q => exact (map_mul κ ⟨x, a⟩ ⟨y, b⟩).symm ▸ mul_mem (p trivial) (q trivial)
  · obtain ⟨a, e, k⟩ := prod h
    rw [← k, show a = 0 from Subtype.ext (funext fun k => (e k).trans (z k)), map_zero]
  obtain ⟨a, e, k⟩ := prod h
  obtain ⟨K, b⟩ : ∃ K, ∀ᶠ k in hyperfilter ℕ, |Y.num (∏ i, of (T i k))| ≤ K := by
    cases j with
    | zero => exact ⟨|Y.num 1|, by simp⟩
    | succ j => simpa [Fin.prod_univ_succ, seq] using (h 0).exists_bound (prod_mem (t := univ) fun (i : Fin j) _ => (h i.succ).mem)
  obtain ⟨c, -, t⟩ := (isCompact_Icc (a := -K) (b := K)).ultrafilter_le_nhds' ((hyperfilter ℕ).map fun k => Y.num (∏ i, of (T i k))) (b.mono fun _ => _root_.abs_le.1)
  rwa [← k, (hf a).trans (hl (x := c) (Tendsto.congr (fun k => congrArg Y.num (e k).symm) t))]

end Model
end
end FormsAsCovers.Graph.Measure
