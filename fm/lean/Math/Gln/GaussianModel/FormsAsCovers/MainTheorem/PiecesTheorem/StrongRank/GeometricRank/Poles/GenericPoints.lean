import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Base.Poles

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong.Cancel
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Filter Topology Model Model.Over
open Weak (ample isConvex_of_ample)

local notation "Cvx" => Grand.Limit.IsConvex
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

section
variable {K α β γ δ : Type} [OpField K] [Fintype β] [Fintype γ] {T : Matrix α β K} {x y : Matrix α γ K} {z : Matrix α δ K}

def Spans (T : Matrix α β K) (z : Matrix α δ K) : Prop := ∃ w, z = T ⬝ w

theorem Spans.trans : Spans T x → Spans x z → Spans T z | ⟨u, a⟩, ⟨v, b⟩ => ⟨u ⬝ v, by rw [b, a, Matrix.mul_assoc]⟩

omit [Fintype γ] in
theorem Spans.add : Spans T x → Spans T y → Spans T (x + y) | ⟨u, a⟩, ⟨v, b⟩ => ⟨u + v, by rw [a, b, Matrix.mul_add]⟩

theorem Spans.zero : Spans T (0 : Matrix α δ K) := ⟨0, (Matrix.mul_zero _).symm⟩

theorem Spans.rk_le [Fintype α] : Spans T x → Mx.rk x ≤ Mx.rk T | ⟨_, e⟩ => e ▸ Mx.rk_mul_le_left ..

theorem spans_of_rk [Fintype α] {q : Matrix α α K} (e : q ⬝ T = T) (l : Mx.rk q ≤ Mx.rk T) : Spans T q := by
  classical
  obtain ⟨w, k, -⟩ := Mx.regular T
  exact (Yoneda.exists_inverse_of_rk (p := w ⬝ T) (by rw [← Matrix.mul_assoc, k]) e (Mx.rk_mul_le_right ..) l).imp fun _ k => k.2.symm

end

variable {B : Ground} {P : Type} [Limit.Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {a b e f g : Deg H} {𝓑 : ∀ n, Submodule ℚ (X.E n)}
  {R : Inner Y H A} {ε : ℝ} {s : Y.Ring} {F F' : P → ℝ} {G : ℕ → P → ℝ}

local notation "𝐡" => Tests.Space.polar H

def HasNarrowDenominator (X : Model P d) (F : P → ℝ) (G : ℕ → P → ℝ) : Prop := ∀ δ > (0 : ℝ), ∃ k n : ℕ, X.Effective (δ • Limit.majorant - (F - n • G k)⁺)

def Opens (R : Inner Y H A) (g : Deg H) : Prop := (Cvx g.1 ∧ 0 ≤ g.1) ∧ ∀ (c : B.Cell tripleUltrafilter) m {a : Deg H}, Cvx a.1 →
  Mx.rk (R.on c m a a 1) ≤ Mx.rk (R.on c m a (a + g) 1) ∧ Mx.rk (R.on c m (a + g) (a + g) 1) ≤ Mx.rk (R.on c m a (a + g) 1)

variable (R 𝓑 G) in
structure IsLoose : Prop where
  lean : R.IsLean 𝓑
  large : ∃ δ > (0 : ℝ), δ • Limit.majorant ≤ H.1
  opens (k n : ℕ) : ∃ g : Deg H, g.1 = n • G k ∧ Opens R g

theorem eventually_lower (am : ample H a) : ∀ᶠ δ : ℝ in 𝓝[>] 0, ample H (δ • 𝐡) ∧ Cvx (a - δ • 𝐡).1 := by
  obtain ⟨t, pos, cv⟩ := am
  filter_upwards [Ioc_mem_nhdsGT pos] with δ o
  exact ⟨⟨δ, o.1, by rw [Over.lower, sub_self]; exact .zero⟩, (Limit.IsConvex.add (u := a.1 - t • H.1) cv (Limit.IsConvex.const_mul H.2 (sub_nonneg.2 o.2))).congr fun _ => by
    dsimp [Tests.Space.polar]; ring⟩

theorem eventually_room (am : ample H a) (j : ℕ) (x : Deg H) : ∀ᶠ n : ℝ in atTop, ample H (a - j • n⁻¹ • x) := by
  obtain ⟨⟨t, pos, cv⟩, c, -, dom⟩ := And.intro am (j • x).2
  filter_upwards [eventually_gt_atTop 0, (tendsto_const_nhds (x := c)).div_atTop tendsto_id |>.eventually_lt_const pos] with n n0 l
  exact ⟨t - c / n, sub_pos.2 l, (Limit.IsConvex.add (u := a.1 - t • H.1) cv (Limit.IsConvex.const_mul dom (inv_pos.2 n0).le)).congr fun _ => by simp [Over.lower, Tests.Space.polar]; ring⟩

theorem exists_skoda {U V} (p : Cvx U) (q : Cvx V) (mem : s ∈ Y.all.sec ((d + 1) • (U ⊔ V))) : ∃ x ∈ Y.all.sec (U + d • (U ⊔ V)), ∃ y ∈ Y.all.sec (V + d • (U ⊔ V)), x + y = s :=
  let ⟨x, i, y, j, f, _, e⟩ := Y.all.skoda p q mem; ⟨x, i, y, j, by rwa [show Y.all.X = 0 from rfl, zero_smul, add_zero] at e⟩

namespace IsLoose
variable (k : IsLoose 𝓑 R G) (h : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter) (m : ℕ)
include k

set_option quotPrecheck false
local notation "𝐂" => R.bare h c m

theorem dim_le (p : Cvx a.1) (q : Cvx g.1) : (𝐂).dim a ≤ (𝐂).dim (a + g) :=
  ((k.lean.size c m p).trans_le (Inner.rk_mono k.lean.regular p q)).trans (k.lean.size c m (a := a + g) (p.add q)).ge

theorem thick (p : Cvx a.1) (pos : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ s ∈ Y.all.sec ↑(θ • 𝐡), IsUnit s →
    (𝐂).dim (a + θ • 𝐡) ≤ Mx.rk ((𝐂).act a (a + θ • 𝐡) s) + ε := by
  filter_upwards [k.lean.thick c a ε pos, self_mem_nhdsWithin] with θ l o s mem unit
  have q : Cvx (a + θ • 𝐡).1 := p.add (k.lean.big.smul o).convex
  replace l := l m a _ (fun _ => s) (.inl rfl) rfl ⟨p, q, fun _ => mem_step mem a⟩ ((unit.map (Pi.constRingHom ..)).map _)
  rw [← k.lean.size c m p, ← k.lean.size c m q] at l
  change (𝐂).dim a + (𝐂).dim _ - 2 * Mx.rk ((𝐂).act a (a + θ • 𝐡) s) ≤ ε at l
  linarith only [l, ((𝐂).rk_le p q (mem_step mem a)).1]

theorem generated {β : Type} [Fintype β] {T : Matrix _ β _} (am : ample H a) (cv : Cvx (b - a).1) (top : Cvx e.1) (mem : s ∈ Y.all.sec ↑(e - b))
    (low : ∀ t : Subring.center Y.Ring, t.1 ∈ Y.all.sec ↑(b - a) → Spans T ((𝐂).act a e (t * s))) : Spans T ((𝐂).act b e s) := by
  obtain ⟨n, f, cf, rfl, small⟩ : ∃ (n : ℕ) (f : Deg H), Cvx f.1 ∧ a + n • f = b ∧ Cvx (a - d • f).1 := let ⟨n, small⟩ := Robustness.Link.Wide.Cone.exists_root am (d • (b - a))
    ⟨n + 1, (n + 1 : ℝ)⁻¹ • (b - a), Limit.Divisors.smul_mem (by positivity) cv,
      by rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_succ, smul_inv_smul₀ (by positivity), add_sub_cancel], by rwa [smul_comm]⟩
  obtain ⟨z, div⟩ := Products.Lat.exists_divides Y cf
  rw [add_sub_cancel_left] at low; clear cv
  induction n generalizing s with
  | zero => rw [zero_smul, add_zero, ← one_mul s]; exact low 1 (Y.all.one (by simp))
  | succ n ih =>
  have more : Cvx (n • f).1 := nsmul_mem (S := (convex P).Convex) cf n
  have p : Cvx (a + n • f).1 := (isConvex_of_ample am).add more; have q : Cvx (a + n • f + f).1 := p.add cf
  rw [succ_nsmul] at low; rw [succ_nsmul, ← add_assoc] at mem ⊢
  obtain ⟨w, l⟩ := k.lean.onto c m (a := a + n • f) (δ := d • f) div (by rw [add_sub_right_comm]; exact small.add more) cf rfl p
  obtain ⟨v, eq⟩ := spans_of_rk (T := ∑ j, (𝐂).act (a + n • f) (a + n • f + f) (z j) ⬝ w j) (q := (𝐂).act _ _ 1)
    ((Matrix.mul_sum ..).trans (Finset.sum_congr rfl fun j _ => by rw [← Matrix.mul_assoc, (𝐂).one_act p q (mem_step (div.mem j) _)])) l
  rw [← (𝐂).act_one q top mem, eq, ← Matrix.mul_assoc, Matrix.mul_sum]
  refine .trans (Finset.sum_induction _ (Spans T) (fun _ _ => .add) .zero fun j _ => ?_) ⟨v, rfl⟩
  rw [← Matrix.mul_assoc, (𝐂).mul p q top (mem_step (div.mem j) _) mem]
  refine .trans (ih (Y.sec_le (le_of_eq (by push_cast; abel)) (Y.all.mul mem (div.mem j))) fun t i => ?_) ⟨_, rfl⟩
  rw [Subring.mem_center_iff.1 (z j).2, ← mul_assoc]; exact low (t * z j) (Y.all.mul i (div.mem j))

theorem exists_broad (fades : HasNarrowDenominator X F G) (p : Cvx a.1) (q : Cvx b.1) (pos : 0 < ε) : ∃ (g : Deg H) (s : _), (Cvx g.1 ∧ 0 ≤ g.1) ∧ s ∈ Y.all.sec g ∧ Y.IsBroad (g.1 - F) s ∧
    (𝐂).dim (b + g) ≤ (𝐂).dim b + ε ∧ (𝐂).dim b ≤ Mx.rk ((𝐂).act b (b + g) s) + ε ∧ (𝐂).dim (a + g) ≤ Mx.rk ((𝐂).act a (a + g) 1) + ε := by
  obtain ⟨⟨θ, (θ0 : 0 < θ), first, second⟩, δ, δ0, large⟩ := And.intro (eventually_mem_nhdsWithin.and ((k.thick h c m p pos).and (k.thick h c m q pos))).exists k.large
  obtain ⟨i, n, eff⟩ := fades _ (mul_pos θ0 δ0)
  obtain ⟨⟨g, eq, ⟨cv, g0⟩, loose⟩, s, unit, broad⟩ := And.intro (k.opens i n) (eff.mono (w := θ • H.1 - (F - n • G i)⁺) (by grw [mul_smul, large]) Y)
  have big := k.lean.big.smul θ0
  have mem : s ∈ Y.all.sec ↑(θ • 𝐡) := one_mul s ▸ broad.mem big.convex ((zero_add _).trans_le (sub_le_self _ (posPart_nonneg _))) (Y.all.one le_rfl)
  have key {a : Deg H} (p : Cvx a.1) {s} (mem : s ∈ Y.all.sec ↑(θ • 𝐡)) (l : (𝐂).dim (a + θ • 𝐡) ≤ Mx.rk ((𝐂).act a (a + θ • 𝐡) s) + ε) :
      (𝐂).dim (a + (θ • 𝐡 + g)) ≤ Mx.rk ((𝐂).act a (a + (θ • 𝐡 + g)) s) + ε := by
    have q : Cvx (a + θ • 𝐡).1 := p.add big.convex
    have x := ((𝐂).rk_mul (c := a + θ • 𝐡 + g) p q (mem_step mem a) (q.add cv) (mem_step (Y.all.one g0) _)).2.2
    have y : (𝐂).dim _ ≤ Mx.rk ((𝐂).act _ _ 1) ∧ (𝐂).dim _ ≤ Mx.rk ((𝐂).act _ _ 1) := loose c m q
    rw [one_mul] at x; rw [← add_assoc]; linarith only [x, y.1, y.2, l]
  have wide : s ∈ Y.all.sec ↑(θ • 𝐡 + g) := Y.sec_le (le_add_of_nonneg_right g0) mem
  have both : Cvx (θ • 𝐡 + g).1 := big.convex.add cv
  replace second := key q mem (second s mem unit)
  exact ⟨_, s, ⟨both, add_nonneg big.nonneg g0⟩, wide, broad.imp fun _ => .imp fun _ => .imp_right (.imp_right (.imp_left (·.trans 
    (by grw [← le_posPart, ← eq, sub_sub_eq_add_sub]; rfl)))),
    second.trans (add_le_add ((𝐂).rk_le (b := b + (θ • 𝐡 + g)) q (q.add both) (mem_step wide b)).1 le_rfl), (k.dim_le h c m q both).trans second,
    key p (Y.all.one big.nonneg) (first 1 (Y.all.one big.nonneg) isUnit_one)⟩

theorem rk_broad (p : ample H a) (q : ample H b) (le : a.1 ≤ b.1) (cv : Cvx g.1) (mem : s ∈ Y.all.sec g) (broad : Y.IsBroad (g.1 - (b - a).1) s) :
    Mx.rk ((𝐂).act b (b + g) s) ≤ Mx.rk ((𝐂).act (a + g) (b + g) 1) := by
  obtain ⟨δ, ⟨am, first⟩, -, second⟩ := ((eventually_lower p).and (eventually_lower q)).exists
  have r : Cvx (a + g).1 := (isConvex_of_ample p).add cv; have top : Cvx (b + g).1 := (isConvex_of_ample q).add cv
  exact (k.generated h c m (T := (𝐂).act (a + g) (b + g) 1) am second top (mem_step mem b) fun t i => ⟨(𝐂).act _ (a + g) (t * s), by
    rw [(𝐂).mul (isConvex_of_ample am) r top (broad.mem (by rw [add_sub_right_comm]; exact first.add cv) (le_of_eq (by push_cast; abel)) i)
      (mem_shift (Y.all.one (sub_nonneg.2 le)) g), one_mul]⟩).rk_le

theorem onto (p : ample H a) (q : ample H b) (le : a.1 ≤ b.1) (fades : HasNarrowDenominator X (b - a).1 G) : Spans ((𝐂).act a b 1) ((𝐂).act b b 1) := by
  have through {g s} := k.rk_broad h c m (g := g) (s := s) p q le
  replace p := isConvex_of_ample p; replace q := isConvex_of_ample q
  have one : (1 : Y.Ring) ∈ Y.all.sec ↑(b - a) := Y.all.one (sub_nonneg.2 le)
  refine spans_of_rk ((𝐂).one_act p q one) (le_of_forall_pos_le_add fun ε pos => ?_)
  obtain ⟨g, s, ⟨cv, g0⟩, mem, broad, -, x, y⟩ := k.exists_broad h c m fades p q (half_pos pos)
  have r : Cvx (a + g).1 := p.add cv; have top : Cvx (b + g).1 := q.add cv
  have z := through cv mem broad
  have u := ((𝐂).rk_mul p r (mem_step (Y.all.one g0) a) top (mem_shift one g)).2.2
  change (𝐂).dim b ≤ _
  linarith only [x, y, z, u, ((𝐂).rk_mul p q one top (mem_step (Y.all.one g0) b)).1]

set_option maxHeartbeats 800000 in
theorem both {β : Type} [Fintype β] {T : Matrix _ β _} {x y w : Deg H} (am : ample H b) (p : ample H (b - (d + 1) • x)) (q : ample H (b - (d + 1) • y)) (eq : w.1 = x.1 ⊓ y.1) (pos : 0 ≤ w.1)
    (fades : HasNarrowDenominator X ((d + 1) • w.1) G) (top : Cvx e.1) (le : b.1 ≤ e.1) (first : Spans T ((𝐂).act (b - x) e 1)) (second : Spans T ((𝐂).act (b - y) e 1)) : Spans T ((𝐂).act b e 1) := by
  obtain ⟨δ, ⟨low, u⟩, -, v⟩ := ((eventually_lower p).and (eventually_lower q)).exists
  generalize δ • 𝐡 = a at low u v
  have sup : (b - (d + 1) • w - a).1 = (b - (d + 1) • x - a).1 ⊔ (b - (d + 1) • y - a).1 := funext fun _ => by
    simp [eq, max_sub_sub_right, max_sub_sub_left, mul_min_of_nonneg _ _ (d.cast_add_one_pos (α := ℝ)).le]
  have cv : Cvx (b - (d + 1) • w - a).1 := sup ▸ Limit.Divisors.sup_mem u v
  have mid : ample H (b - (d + 1) • w) := add_sub_cancel a (b - (d + 1) • w) ▸ (ample H).add low cv
  have less : (b - (d + 1) • w).1 ≤ b.1 := sub_le_self _ (nsmul_nonneg pos _)
  obtain ⟨W, onto⟩ := k.onto h c m mid am less (by rwa [sub_sub_cancel])
  replace am := isConvex_of_ample am
  have one {a b : Deg H} (l : a.1 ≤ b.1) : (1 : Y.Ring) ∈ Y.all.sec ↑(b - a) := Y.all.one (sub_nonneg.2 l)
  rw [← (𝐂).act_one am top (one le), onto, ← Matrix.mul_assoc, (𝐂).mul (isConvex_of_ample mid) am top (one less) (one le), one_mul]
  refine .trans (k.generated h c m low cv top (one (less.trans le)) fun t mem => ?_) ⟨_, rfl⟩
  have z : (0 : ℝ) ≤ (d + 1 : ℝ)⁻¹ := by positivity
  have root : (d + 1 : ℝ)⁻¹ • (b - (d + 1) • x - a).1 ⊔ (d + 1 : ℝ)⁻¹ • (b - (d + 1) • y - a).1 = (d + 1 : ℝ)⁻¹ • (b - (d + 1) • w - a).1 :=
    sup ▸ funext fun _ => (mul_max_of_nonneg _ _ z).symm
  obtain ⟨s₁, m₁, s₂, m₂, sum⟩ := exists_skoda (s := t.1) (Limit.Divisors.smul_mem z u) (Limit.Divisors.smul_mem z v)
    (by rwa [root, ← Nat.cast_smul_eq_nsmul ℝ (d + 1), Nat.cast_succ, smul_inv_smul₀ (by positivity)])
  rw [root] at m₁ m₂
  have key {x : Deg H} {s} (p : ample H (b - (d + 1) • x)) (x0 : w.1 ≤ x.1) (sub : Spans T ((𝐂).act (b - x) e 1))
      (mem : s ∈ Y.all.sec ((d + 1 : ℝ)⁻¹ • (b - (d + 1) • x - a).1 + d • (d + 1 : ℝ)⁻¹ • (b - (d + 1) • w - a).1)) : s ∈ Y.all.sec ↑(e - a) ∧ Spans T ((𝐂).act a e s) := by
    replace mem : s ∈ Y.all.sec ↑(b - x - a) := Y.sec_le (le_of_eq_of_le (by push_cast; match_scalars <;> field) (sub_le_self _ (nsmul_nonneg pos d))) mem
    have cv : Cvx (b - x).1 := (((isConvex_of_ample p).add (am.const_mul d.cast_nonneg)).const_mul z).congr fun _ => by simp; field
    have l : (b - x).1 ≤ e.1 := (sub_le_self _ (pos.trans x0)).trans le
    exact ⟨Y.sec_le (sub_le_sub_right l _) mem, sub.trans ⟨(𝐂).act a (b - x) s, by rw [(𝐂).mul (isConvex_of_ample low) cv top mem (one l), one_mul]⟩⟩
  obtain ⟨i, j⟩ := And.intro (key p (eq.trans_le inf_le_left) first m₁) (key q (eq.trans_le inf_le_right) second m₂)
  rw [mul_one, ← sum, (𝐂).add (isConvex_of_ample low) top i.1 j.1]; exact i.2.add j.2

set_option maxHeartbeats 800000 in
theorem dim_le_rank_act_band {w : Deg H} (p : ample H a) (q : ample H (a + f)) (f0 : 0 ≤ f.1) (cg : Cvx g.1 ∧ 0 ≤ g.1) (kills : ∀ a : Deg H, Cvx a.1 → (𝐂).act a (a + g) 1 = 0)
    (eq : w.1 = f.1 ⊓ g.1) (fades : ∀ t ≥ (0 : ℝ), HasNarrowDenominator X (t • w.1) G) : (𝐂).dim (a + g + f) ≤ Mx.rk ((𝐂).act (a + g) (a + g + f) 1) := by
  obtain ⟨δ, ⟨am, u⟩, -, v⟩ := ((eventually_lower p).and (eventually_lower q)).exists
  obtain ⟨n, (n0 : (0 : ℝ) < n), small⟩ : ∃ n : ℕ, (0 : ℝ) < n ∧ ∀ x ∈ ({f, g} : Set _), ample H (δ • 𝐡 - (d + 1) • (n : ℝ)⁻¹ • x) :=
    (tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop 0).and ((Set.toFinite _).eventually_all.2 fun x _ => eventually_room am (d + 1) x))).exists
  generalize δ • 𝐡 = b at am u v small
  obtain ⟨row, er⟩ : ∃ row : ℕ → ℕ → Deg H, ∀ i j, row i j = a + (i / n : ℝ) • f + (j / n : ℝ) • g := ⟨_, fun _ _ => rfl⟩
  have part {i : ℕ} (l : i ≤ n) : (i / n : ℝ) ≤ 1 := (div_le_one n0).2 (mod_cast l)
  have rest {i} (l : i ≤ n) (j) : Cvx (row i j - b).1 := (((u.const_mul (sub_nonneg.2 (part l))).add (v.const_mul (c := i / n) (by positivity))).add
    (cg.1.const_mul (c := j / n) (by positivity))).congr fun _ => by rw [er]; dsimp; ring
  have large {i} (l : i ≤ n) (j) : ample H (row i j) := add_sub_cancel b (row i j) ▸ (ample H).add am (rest l j)
  have le {i j i' j'} (l : i ≤ i') (o : j ≤ j') : (row i j).1 ≤ (row i' j').1 := fun x => by have := f0 x; have := cg.2 x; rw [er, er]; dsimp; gcongr <;> assumption
  have cv {i} (l : i ≤ n) (j) := isConvex_of_ample (large l j)
  have via {i j} (l : i ≤ n) (o : j ≤ n) : (𝐂).act (row i j) (row n n) 1 = (𝐂).act (row i n) (row n n) 1 ⬝ (𝐂).act (row i j) (row i n) 1 := by
    rw [(𝐂).mul (cv l j) (cv l n) (cv le_rfl n) (Y.all.one (sub_nonneg.2 (le le_rfl o))) (Y.all.one (sub_nonneg.2 (le l le_rfl))), one_mul]
  suffices ∀ i ≤ n, ∀ j ≤ n, Spans ((𝐂).act (row 0 n) (row n n) 1) ((𝐂).act (row i j) (row n n) 1) by
    rw [show a + g + f = row n n by rw [er, div_self n0.ne']; module, show a + g = row 0 n by simp [er, div_self n0.ne']]; exact (this n le_rfl n le_rfl).rk_le
  intro i
  induction i with
  | zero => exact fun l j o => ⟨_, via l o⟩
  | succ i first =>
  intro l j
  induction j with
  | zero =>
    have := kills _ (cv l 0)
    rw [show row (i + 1) 0 + g = row (i + 1) n by simp [er, div_self n0.ne']] at this
    exact fun o => by rw [via l o, this, Matrix.mul_zero]; exact .zero
  | succ j second =>
  have room {x} (mem : x ∈ ({f, g} : Set _)) : ample H (row (i + 1) (j + 1) - (d + 1) • (n : ℝ)⁻¹ • x) := by convert (ample H).add (small x mem) (rest l (j + 1)) using 1; abel
  intro o
  refine k.both h c m (x := (n : ℝ)⁻¹ • f) (y := (n : ℝ)⁻¹ • g) (w := (n : ℝ)⁻¹ • w) (large l _) (room (.inl rfl)) (room (.inr rfl))
    (funext fun x => (congrArg (_ * ·) (congrFun eq x)).trans (mul_min_of_nonneg _ _ (inv_pos.2 n0).le)) (smul_nonneg (inv_pos.2 n0).le ((le_inf f0 cg.2).trans eq.ge))
    (by rw [Submodule.coe_smul, ← smul_assoc]; exact fades _ (by positivity)) (cv le_rfl n) (le l o) ?_ ?_
  · rw [show row (i + 1) (j + 1) - (n : ℝ)⁻¹ • f = row i (j + 1) by rw [er, er]; module]; exact first (by omega) _ o
  rw [show row (i + 1) (j + 1) - (n : ℝ)⁻¹ • g = row (i + 1) j by rw [er, er]; module]; exact second (by omega)

end IsLoose

end FormsAsCovers.Summit.Prime.Strong.Cancel
