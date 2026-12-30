import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.BrunnMinkowski.VanishingFamilies
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.BrunnMinkowski.Chains

noncomputable section

namespace SteinbergRankThree.Hodge.Minkowski
open GaussianFoundations GaussianFoundations.Galois Maass Hulls Filter Topology Set

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} (𝓈 : Scale V) {X Y : Sys Ω} {N A B : Ω.Sub Unit} {w W θ σ τ t t' Λ ε : ℝ} {n : ℕ}

def Padded (w : ℝ) (L : Sys Ω → ℝ → Prop) (X : Sys Ω) (x : ℝ) : Prop := ∃ G, 𝓈.Width G w ∧ Chain V.const L (G * X) (G.rank * x)

def Cuts (w σ : ℝ) (L : Sys Ω → ℝ → Prop) (X : Sys Ω) (t : ℝ) : Prop := ∀ ⦃m : ℕ⦄ ⦃s ε : ℝ⦄ ⦃S : Set Site⦄, 0 < s → m * 𝓈.cost * s ^ 2 = 1 → 0 < ε →
  S.Countable → ∃ T N A Z, Disjoint S T ∧ IsCut 𝓈 w (σ * s) ε X T N A Z ∧ ∀ E : Finset _, E.card ≤ m → Padded 𝓈 w L (sys (N ⊓ E.inf Z) A) (t * exc N A)

def Survives (w θ σ : ℝ) : ℕ → Sys Ω → ℝ → Prop
  | 0, X, t => X.Over V.const V.field ∧ ∃ v ∈ Ioc 0 w, t * θ * X.rank ≤ fill 𝓈 v X θ
  | n + 1, X, t => X.Over V.const V.field ∧ Cuts 𝓈 w σ (Survives w θ σ n) X t

def Counts (L : Scale V → ℝ → Sys Ω → ℝ → Prop) (Λ : ℝ) : Prop :=
  ∀ W > 0, ∀ ε > 0, ∀ᶠ w in 𝓝[>] 0, ∀ 𝓈 X t, 0 < t → L 𝓈 w X t → Λ * (t - ε) * X.rank ≤ fill 𝓈 W X Λ

variable {𝓈}

theorem Survives.over (h : Survives 𝓈 w θ σ n X t) : X.Over V.const V.field := by cases n <;> exact h.1

theorem Survives.mul (h : Survives 𝓈 (w / 2) θ σ n X t) (h' : Survives 𝓈 (w / 2) θ τ n Y t') (θ0 : 0 < θ) (σ0 : 0 < σ) (τ0 : 0 < τ) (p : 0 < t)
    (p' : 0 < t') : Survives 𝓈 w θ (σ + τ) n (X * Y) (t * t') := by
  induction n generalizing X Y t t' with
  | zero =>
    obtain ⟨x, v, m, h⟩ := h
    obtain ⟨y, v', -, h'⟩ := h'
    refine ⟨x.mul y, v, ⟨m.1, by linarith [m.1, m.2]⟩, ?_⟩
    rw [Sys.rank_mul, mul_comm X]
    linarith [fill_le_mul (𝓈 := 𝓈) y.source x.source θ0.le v, mul_le_mul_of_nonneg_left h y.pos.le,
      mul_le_mul_of_nonneg_left (h'.trans (fill_mem y.source θ0.le v').2) (mul_pos p x.pos).le]
  | succ n ih =>
    refine ⟨h.over.mul h'.over, fun m s ε S s0 mass e cS => ?_⟩
    obtain ⟨T, N, A, Z, d₁, c, h⟩ := h.2 s0 mass (half_pos e) cS
    obtain ⟨T', N', A', Z', d₂, c', h'⟩ := h'.2 s0 mass (half_pos e) (cS.union c.countable)
    obtain ⟨d₂, d⟩ := disjoint_union_left.1 d₂
    have cut := c.mul d (mul_pos σ0 s0) c' (mul_pos τ0 s0)
    refine ⟨_, _, _, _, d₁.union_right d₂, add_mul σ τ s ▸ cut, fun E card => ?_⟩
    obtain ⟨G, g, h⟩ := h E card
    obtain ⟨G', g', h'⟩ := h' E card
    have o := 𝓈.width_over g'
    have := h.mul h' (Sys.source_mem_mul o.source (Sys.source_mem_sys.2 (c'.meet_mem E))) (mul_pos o.pos (mul_pos p' c'.pos)).le
      (fun _ _ z => z.over.source) fun _ _ _ _ p p' z z' => ih z z' p p'
    rw [mul_mul_mul_comm G, sys_mul_of_disjoint d (c.on_meet E) c.on_A (c'.on_meet E) c'.on_A] at this
    refine ⟨_, add_halves w ▸ 𝓈.width_mul g g', (this.of_le (by rw [Finset.inf_inf]; order)).mono ?_⟩
    rw [Sys.rank_mul, excess_inf_sup_of_on_compl₂ c.on_N c.on_A (On.compl c'.on_N d) (On.compl c'.on_A d)]
    linarith

theorem steps {Z : V.points.Pt → Ω.Sub Unit} {s l J c R a δ : ℝ} (m : ℕ) (d : V.points.VanishingCodimGe Y s l J c) (y : Y.Over V.const V.field) (p : 0 < s)
    (c0 : 0 ≤ c) (l0 : 0 ≤ l) (J0 : 0 ≤ J) (Λ0 : 0 ≤ Λ) (n : V.const N) (ha : V.field A) (b : V.field B) (z : IsNew V.const Z)
    (small : V.points.defect s B Z ≤ δ)
    (h : ∀ E : Finset _, E.card ≤ m → R ≤ (sys (N ⊓ E.inf Z) A * Y).raw V.const Λ ∧ a ≤ exc (N ⊓ E.inf Z) (A ⊔ B)) :
    R + m * Y.rank * (a * c - J * δ) ≤ (sys N A * Y).raw V.const (Λ + m * l) := by
  classical
  induction m generalizing N with
  | zero => simpa using (h ∅ le_rfl).1
  | succ m ih =>
    have new := (IsNew.const n).inf z
    obtain ⟨x, step⟩ := (d.step (L := Λ + m * l) y p c0 l0 J0 (by positivity) n ha b new fun _ => inf_le_left).exists
    have g : a ≤ exc N (A ⊔ B) := by simpa using (h ∅ (by simp)).2
    have := y.pos
    grw [← g, Points.defect_le p b b new z inf_le_right le_rfl, small, ← ih (new.mem x) fun E e => by
      simpa only [Finset.inf_insert, Pi.inf_apply, inf_assoc] using h (insert x E) ((Finset.card_insert_le ..).trans (by omega))] at step
    rw [Nat.cast_succ, add_one_mul _ l, ← add_assoc]
    linarith

variable (sharp : V.IsSharp) {L : Scale V → ℝ → Sys Ω → ℝ → Prop}
include sharp

namespace Counts
variable (h : Counts L Λ) (l : 0 < Λ) (source : ∀ 𝓈 w X t, L 𝓈 w X t → V.const X.source)
include h l source

theorem padded (z : 0 < W) (e : 0 < ε) : ∀ᶠ w in 𝓝[>] 0, ∀ 𝓈 : Scale V, ∀ᶠ p in 𝓈.pads W, ∀ X x, V.const X.source → Padded 𝓈 w (L 𝓈 w) X x →
    p.2 * p.1.rank * (Λ * (x - ε * X.rank)) ≤ (p.1 * X).raw V.const (p.2 * Λ) := by
  have err : 0 < Λ * (ε / 4) := by positivity
  obtain ⟨η, first, n⟩ := ((eventually_guides sharp Λ err z).and self_mem_nhdsWithin).exists
  obtain ⟨v, v0, absorbs⟩ := exists_absorbs sharp l.le err n
  obtain ⟨η', second, n'⟩ := ((eventually_guides sharp Λ err v0).and self_mem_nhdsWithin).exists
  filter_upwards [h η' n' (ε / 4) (by positivity), Ioc_mem_nhdsGT v0] with w h m 𝓈
  filter_upwards [first 𝓈] with p guides X x s ⟨G, g, c⟩
  have o := 𝓈.width_over g
  refine le_trans (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ o.pos) (mul_pos guides.pos guides.over.pos).le) (guides.le_rawHull_of_fill s ⟨l.le, le_rfl⟩)
  suffices G.rank * (Λ * (x - ε / 2 * X.rank)) ≤ fill 𝓈 v (G * X) Λ by linarith [absorbs 𝓈 v ⟨v0, le_rfl⟩ G (𝓈.width_mono g m.2) X s]
  refine le_fill (Sys.source_mem_mul o.source s) l.le v0 ((second 𝓈).mono fun q g => ?_)
  have b := mul_pos (mul_pos g.pos g.over.pos) l
  have := c q.1 _ (q.2 * q.1.rank * Λ * (ε / 2)) _ g.over.source (mul_pos g.pos l).le (by positivity) b.le fun Z t t0 z => by
    rw [mul_comm Z]
    linarith [g.le_rawHull_of_fill (source _ _ _ _ z) ⟨l.le, le_rfl⟩, mul_le_mul_of_nonneg_left (h 𝓈 Z t t0 z) (mul_pos g.pos g.over.pos).le]
  rw [mul_comm (G * X), Sys.rank_mul] at this
  linarith

theorem cuts (σ0 : 0 < σ) : Counts (fun 𝓈 w => Cuts 𝓈 w σ (L 𝓈 w)) (Λ + σ ^ 2) := by
  intro W z ε ε0
  have sum : 0 < Λ + σ ^ 2 := by positivity
  obtain ⟨e, e0, e1, room⟩ := exists_small_lt (f := (5 * ·)) (g := fun _ => ε) (by fun_prop) (by fun_prop) (by simpa)
  obtain ⟨v, v0, absorbs⟩ := exists_absorbs sharp sum.le (mul_pos sum e0) z
  filter_upwards [h.padded sharp l source v0 e0, Ioc_mem_nhdsGT v0] with w count narrow 𝓈 X t t0 cuts
  have β0 := 𝓈.scale_cost_pointCodim_pos
  have lim : Tendsto (fun m : ℕ => v / σ * √(m * 𝓈.cost)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const β0)).const_mul_atTop (by positivity)
  obtain ⟨m, dear, m0⟩ := ((lim.eventually (𝓈.eventually_pads_vanishingCodimGe sharp e0)).and (eventually_gt_atTop 0)).exists
  obtain ⟨s, s0, root⟩ : ∃ s > 0, √(m * 𝓈.cost) = s⁻¹ := ⟨_, by positivity, (inv_inv _).symm⟩
  have mass : m * 𝓈.cost * s ^ 2 = 1 := by rw [← Real.sq_sqrt (x := m * 𝓈.cost) (by positivity), root]; field
  obtain ⟨J, J0, dear⟩ := dear (mul_pos σ0 s0)
  rw [root, show v / σ * s⁻¹ * (σ * s) = v by field] at dear
  obtain ⟨δ, d0, -, tiny⟩ := exists_small_lt (f := fun δ => max δ (m * J * δ / σ ^ 2)) (g := fun _ => e) (by fun_prop) (by fun_prop) (by simpa)
  rw [max_lt_iff, div_lt_iff₀ (by positivity)] at tiny
  obtain ⟨T, N, A, Z, -, c, pieces⟩ := cuts s0 mass d0 countable_empty
  obtain ⟨G, g, cov⟩ := c.covered
  obtain ⟨B, b, -, le, -, gain, small⟩ := c.vanishes
  have og := 𝓈.width_over g
  have o := og.mul c.over
  have r := c.pos
  suffices (Λ + σ ^ 2) * (t - 4 * e) * (G * X).rank ≤ fill 𝓈 v (G * X) (Λ + σ ^ 2) by
    have := this.trans (absorbs 𝓈 v ⟨v0, le_rfl⟩ G (𝓈.width_mono g narrow.2) X c.over.source)
    have more := mul_lt_mul_of_pos_left room (mul_pos sum o.pos)
    rw [Sys.rank_mul] at this more
    exact le_of_mul_le_mul_left (by linarith) og.pos
  refine le_fill o.source sum.le v0 ?_
  filter_upwards [count 𝓈, dear, 𝓈.eventually_pad v0] with q count dear ⟨oq, k⟩
  have rq := oq.pos
  have raw (E : Finset _) (card : E.card ≤ m) : q.2 * q.1.rank * Λ * ((t - e) * exc N A) ≤ (sys (N ⊓ E.inf Z) A * q.1).raw V.const (q.2 * Λ) := by
    grw [mul_comm _ q.1, ← count _ _ (Sys.source_mem_sys.2 (c.meet_mem E)) (pieces E card), Sys.rank_sys, inf_le_left]; linarith
  have share (E : Finset _) (card : E.card ≤ m) : (t - e) * exc N A ≤ exc (N ⊓ E.inf Z) A :=
    le_of_mul_le_mul_left ((raw E card).trans <| (Sys.raw_le_mul_rank (Sys.source_mem_mul (Sys.source_mem_sys.2 (c.meet_mem E)) oq.source) (by positivity)).trans_eq
      (by rw [Sys.rank_mul, Sys.rank_sys]; ring)) (by positivity)
  have all := steps (a := (t - 2 * e) * exc N A) m dear oq (mul_pos σ0 s0) (mul_nonneg (by linarith) (by positivity)) (by positivity) (by positivity)
    (by positivity) c.source c.kernel b c.new small fun E card => ⟨raw E card, by
      have split (K) := excess_inf_eq_add₂ K B A
      rw [inf_eq_right.2 le] at split
      rw [sup_eq_right.2 le]
      linarith [share E card, split N, split (N ⊓ E.inf Z), mul_lt_mul_of_pos_right tiny.1 r,
        excess_mono₃ (inf_le_inf_right B (inf_le_left : N ⊓ E.inf Z ≤ N)) (le_refl A)]⟩
  rw [show q.2 * Λ + m * (𝓈.cost * q.2 * (σ * s) ^ 2) = q.2 * (Λ + σ ^ 2) by linear_combination q.2 * σ ^ 2 * mass,
    ((Sys.over_sys.2 ⟨c.source, c.kernel, r⟩).mul oq).raw_eq_rank_mul_hull, Sys.rank_mul, Sys.rank_sys] at all
  grw [cov q.1 oq.top _ (by positivity)] at all
  have t1 : t - 2 * e ≤ 1 := le_of_mul_le_mul_right (by have := share ∅ (by simp); simp at this; nlinarith) r
  have hull : q.2 * ((Λ + σ ^ 2) * (t - 4 * e)) ≤ (G * X * q.1).hull V.const (q.2 * (Λ + σ ^ 2)) := by
    refine le_of_mul_le_mul_left ?_ (mul_pos r rq)
    linear_combination all + exc N A * q.1.rank * q.2 * (tiny.2 + e * σ ^ 2 * t1 + 3 * Λ * e0) -
      exc N A * q.1.rank * q.2 * (t - 2 * e) * (1 - e) * σ ^ 2 * mass
  rw [mul_comm q.1, (o.mul oq).raw_eq_rank_mul_hull]
  exact le_trans (by rw [Sys.rank_mul _ q.1]; linarith) (mul_le_mul_of_nonneg_left hull (o.mul oq).pos.le)

end Counts

theorem counts_survives (θ0 : 0 < θ) (σ0 : 0 < σ) (n : ℕ) : Counts (V := V) (Survives · · θ σ n) (θ + n * σ ^ 2) := by
  induction n with
  | zero =>
    intro W z ε e
    obtain ⟨v, v0, absorbs⟩ := exists_absorbs sharp θ0.le (mul_pos θ0 e) z
    filter_upwards [Ioc_mem_nhdsGT v0] with w m 𝓈 X t _ ⟨x, u, i, h⟩
    have := absorbs 𝓈 u ⟨i.1, i.2.trans m.2⟩ 1 (𝓈.width_mono 𝓈.width_one v0.le) X x.source
    simp only [Sys.rank_one, one_mul, Nat.cast_zero, zero_mul, add_zero] at this ⊢
    linarith
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul, ← add_assoc]
    exact fun W z ε e => (ih.cuts sharp (by positivity) (fun _ _ _ _ h => h.over.source) σ0 W z ε e).mono fun w h 𝓈 X t p s => h 𝓈 X t p s.2

end SteinbergRankThree.Hodge.Minkowski
