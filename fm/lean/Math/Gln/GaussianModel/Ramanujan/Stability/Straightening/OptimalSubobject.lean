import Gln.GaussianModel.Ramanujan.Stability.Straightening.Defs
import Mathlib.Algebra.Order.Group.Bounds

noncomputable section
namespace RamanujanBound.Straightening
open CategoryTheory Limits Real Slicing ZeroObject Filter Topology Set

theorem exists_chain {α : Type*} {R : ℕ → α → α → Prop} (h : ∀ n x, ∃ y, R n x y) (x : α) : ∃ s : ℕ → α, s 0 = x ∧ ∀ n, R n (s n) (s (n + 1)) := by
  choose f h using h
  exact ⟨Nat.rec x f, rfl, fun _ => h ..⟩

theorem exists_maximal {α : Type*} {R : α → α → Prop} {r : α → ℝ} {c : ℝ} (rf : ∀ x, R x x) (tr : ∀ {x y z}, R x y → R y z → R x z)
    (b : ∀ x, r x ≤ c) (m : ∀ {x y}, R x y → r x ≤ r y) (u : ∀ s : ℕ → α, (∀ n, R (s n) (s (n + 1))) → ∃ y, ∀ n, R (s n) y) (x : α) :
    ∃ y, R x y ∧ ∀ z, R y z → r z ≤ r y := by
  have (n : ℕ) (x) : ∃ y, R x y ∧ ∀ z, R x z → r z ≤ r y + 1 / (n + 1) := by
    have k := isLUB_csSup (s := r '' {y | R x y}) ⟨_, x, rf x, rfl⟩ ⟨c, forall_mem_image.2 fun _ _ => b _⟩
    obtain ⟨_, ⟨y, h, rfl⟩, l, -⟩ := k.exists_between_sub_self (Nat.one_div_pos_of_nat (n := n))
    exact ⟨y, h, fun z e => by linarith [k.1 ⟨z, e, rfl⟩]⟩
  obtain ⟨s, rfl, h⟩ := exists_chain this x
  obtain ⟨y, k⟩ := u s fun n => (h n).1
  refine ⟨y, k 0, fun z e => le_of_forall_pos_le_add fun ε p => ?_⟩
  obtain ⟨n, l⟩ := exists_nat_one_div_lt p
  linarith [(h n).2 z (tr (k n) e), m (k (n + 1))]

theorem summable_steps {r : ℕ → ℝ} {c : ℝ} (p : ∀ n, r n ≤ r (n + 1)) (b : ∀ n, r n ≤ c) : Summable fun n => r (n + 1) - r n :=
  summable_of_sum_range_le (c := c - r 0) (fun n => sub_nonneg.2 (p n)) fun n => by rw [Finset.sum_range_sub]; linarith [b n]

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {S : Sketch D} {θ : ℝ}

namespace Sketch.Window
variable (W : S.Window θ) {A B A' B' E X Y : D}

theorem wide (t : IsExt A E B) (p : W.P A) (q : W.Q B) : S.Wide θ A E B := have := W.le; ⟨t, (W.below p).mono, (W.above q).mono⟩

theorem coneLE {f : A ⟶ E} {g : E ⟶ B} {f' : A' ⟶ E} {g' : E ⟶ B'} (t : IsTri f g) (t' : IsTri f' g') {u : A ⟶ A'} (e : u ≫ f' = f)
    (a : S.ρ.below (θ + W.γ + π) A) (a' : S.ρ.below (θ + W.γ) A') (b : S.ρ.above (θ - W.γ) B) (b' : S.ρ.above (θ - W.γ - π) B') :
    ConeLE S.μ u (W.r A' - W.r A) := by
  subst e
  obtain ⟨C, v, s⟩ := IsTri.cone u
  obtain ⟨_, _, s', -⟩ := s.exists_octahedron t' t
  exact ⟨C, v, s, by linarith [W.additive s.isExt, W.le_r ⟨s'.isExt.above₁ b b', s.isExt.below₃ a a'⟩]⟩

structure Part (E : D) where
  {A B : D}
  {f : A ⟶ E}
  {g : E ⟶ B}
  tri : IsTri f g
  p : W.P A
  q : W.Q B

instance : Preorder (W.Part E) where
  le x y := ∃ u, u ≫ y.f = x.f
  le_refl _ := ⟨𝟙 _, by simp⟩
  le_trans _ _ _ := fun ⟨u, a⟩ ⟨v, b⟩ => ⟨u ≫ v, by simp [a, b]⟩

namespace Part
variable {W} (x : W.Part E) {y z : W.Part E}

theorem coneLE {u : y.A ⟶ z.A} (e : u ≫ z.f = y.f) : ConeLE S.μ u (W.r z.A - W.r y.A) :=
  W.coneLE y.tri z.tri e (W.below y.p).mono (W.below z.p) (W.above y.q) (W.above z.q).mono

theorem r_mono : y ≤ z → W.r y.A ≤ W.r z.A := fun ⟨_, e⟩ => sub_nonneg.1 ((abs_nonneg _).trans (S.I_near θ (coneLE e)))

theorem bottom : |S.I θ x.A - S.I θ (S.ρ.lo (θ - W.γ) E)| ≤ W.r x.A - W.r (S.ρ.lo (θ - W.γ) E) := by
  have c := S.ρ.isCut (θ - W.γ) E
  have := W.nonneg
  obtain ⟨u, e⟩ := x.tri.lift (S.ρ.loι _ E) (c.2.perp (W.above x.q) le_rfl _)
  exact S.I_near θ (W.coneLE c.1 x.tri e c.2.mono (W.below x.p) c.3 (W.above x.q).mono)

theorem le_r : W.r (S.ρ.lo (θ - W.γ) E) ≤ W.r x.A := sub_nonneg.1 ((abs_nonneg _).trans x.bottom)

theorem r_le : W.r x.A ≤ W.r (S.ρ.lo (θ + W.γ) E) := by
  have c := S.ρ.isCut (θ + W.γ) E
  have := W.nonneg
  obtain ⟨u, e⟩ := c.lift (W.below x.p) x.f
  exact sub_nonneg.1 ((abs_nonneg _).trans (S.I_near θ (W.coneLE x.tri c.1 e (W.below x.p).mono c.2 (W.above x.q) c.3.mono)))

theorem bounded (s : ℕ → W.Part E) : S.ρ.Bounded fun n => (s n).A :=
  have ⟨a, h⟩ := S.ρ.exists_above E
  ⟨min a (θ - W.γ + π), _, fun n => ⟨(s n).tri.isExt.above₁ (h.mono (min_le_left ..)) (W.above (s n).q) (min_le_right ..), W.below (s n).p⟩⟩

theorem up (t : IsExt X x.B Y) (p : W.P X) (q : W.Q Y) : ∃ y, x ≤ y ∧ IsExt x.A y.A X := by
  obtain ⟨_, g, t⟩ := t
  obtain ⟨A, f, s⟩ := IsTri.cocone (x.g ≫ g)
  obtain ⟨u, _, k, e, -⟩ := x.tri.octahedral_cocone t s
  exact ⟨⟨s, W.closedP.ext k.isExt x.p p, q⟩, ⟨u, e⟩, k.isExt⟩

theorem down (t : IsExt X x.A Y) (p : W.P X) (q : W.Q Y) : ∃ y ≤ x, y.A = X := by
  obtain ⟨f, _, t⟩ := t
  obtain ⟨B, g, s⟩ := IsTri.cone (f ≫ x.f)
  obtain ⟨_, _, k, -⟩ := t.exists_octahedron x.tri s
  exact ⟨⟨s, p, W.closedQ.ext k.isExt q x.q⟩, ⟨f, rfl⟩, rfl⟩

theorem exists_sup (s : ℕ → W.Part E) (h : ∀ n, s n ≤ s (n + 1)) :
    ∃ y, (∀ n, s n ≤ y) ∧ Tendsto (fun n => S.I θ (s n).A) atTop (𝓝 (S.I θ y.A)) := by
  have m := summable_steps (fun n => r_mono (h n)) fun n => (s n).r_le
  choose u e using h
  obtain ⟨L, i, -, c, d⟩ := S.complete.colimit _ u (bounded s) m fun n => coneLE (e n)
  obtain ⟨f, d⟩ := d E (fun n => (s n).f) e
  obtain ⟨B, g, t⟩ := IsTri.cone f
  refine ⟨⟨t, W.closedP.limit fun ε p => ?_, W.closedQ.limit fun ε p => ?_⟩, fun n => ⟨_, d n⟩, ?_⟩
  · obtain ⟨n, k⟩ := (c ε p).exists
    exact ⟨_, (s n).p, .inl ⟨_, k⟩⟩
  · obtain ⟨n, C, _, k, l⟩ := (c ε p).exists
    obtain ⟨_, v, k, -⟩ := k.exists_octahedron t (d n ▸ (s n).tri)
    exact ⟨_, (s n).q, .inl ⟨v, (S.isNorm.coneLE_iff' k).2 l⟩⟩
  · exact Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (c ε p).mono fun n k => Metric.mem_closedBall'.2 (S.I_near θ k)

theorem exists_inf (s : ℕ → W.Part E) (h : ∀ n, s (n + 1) ≤ s n) :
    ∃ y, (∀ n, y ≤ s n) ∧ Tendsto (fun n => S.I θ (s n).A) atTop (𝓝 (S.I θ y.A)) := by
  have m := summable_steps (r := fun n => -W.r (s n).A) (c := -W.r (S.ρ.lo (θ - W.γ) E)) (fun n => neg_le_neg (r_mono (h n))) fun n => neg_le_neg (s n).le_r
  choose u e using h
  obtain ⟨L, i, d, c, -⟩ := S.complete.limit _ u (bounded s) m fun n => (coneLE (e n)).mono (by linarith)
  have d (n) : i n ≫ (s n).f = i 0 ≫ (s 0).f := by
    induction n with
    | zero => rfl
    | succ n k => rw [← e, reassoc_of% d, k]
  obtain ⟨B, g, t⟩ := IsTri.cone (i 0 ≫ (s 0).f)
  refine ⟨⟨t, W.closedP.limit fun ε p => ?_, W.closedQ.limit fun ε p => ?_⟩, fun n => ⟨_, d n⟩, ?_⟩
  · obtain ⟨n, k⟩ := (c ε p).exists
    exact ⟨_, (s n).p, .inr ⟨_, k⟩⟩
  · obtain ⟨n, C, _, k, l⟩ := (c ε p).exists
    obtain ⟨_, v, k, -⟩ := k.exists_octahedron (s n).tri (d n ▸ t)
    exact ⟨_, (s n).q, .inr ⟨v, (S.isNorm.coneLE_iff' k).2 l⟩⟩
  · exact Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (c ε p).mono fun n k => S.I_near θ k

theorem exists_high : ∃ y : W.Part E, S.I θ y.A ≤ S.I θ x.A ∧ S.High θ y.B := by
  obtain ⟨y, h, m⟩ := exists_maximal (R := fun x y : W.Part E => x ≤ y ∧ S.I θ y.A ≤ S.I θ x.A) (by simp)
    (fun a b => ⟨a.1.trans b.1, b.2.trans a.2⟩) r_le (fun a => r_mono a.1) (fun s h =>
      have ⟨y, a, b⟩ := exists_sup s fun n => (h n).1
      ⟨y, fun n => ⟨a n, (antitone_nat_of_succ_le fun n => (h n).2).le_of_tendsto b n⟩⟩) x
  refine ⟨y, h.2, (W.wide y.tri.isExt y.p y.q).3, fun t k => ?_⟩
  obtain ⟨X, Y, t, p, q, l, e⟩ := t.improve W.lt
  have p := W.of_below p
  have q := W.of_above q
  obtain ⟨z, a, s⟩ := y.up t p q
  have : IsZero X := S.isNorm.isZero <| by
    linarith [m z ⟨a, by linarith [S.I_add θ s]⟩, W.additive s, W.le_r ⟨t.above₁ (W.above y.q) (W.above q), W.below p⟩]
  exact e (by rwa [(S.I_add θ).zero this]) this

theorem exists_low : ∃ y : W.Part E, S.I θ y.A ≤ S.I θ x.A ∧ S.Low θ y.A := by
  obtain ⟨y, h, m⟩ := exists_maximal (R := fun x y : W.Part E => y ≤ x ∧ S.I θ y.A ≤ S.I θ x.A) (by simp)
    (fun a b => ⟨b.1.trans a.1, b.2.trans a.2⟩) (fun x => neg_le_neg x.le_r) (fun a => neg_le_neg (r_mono a.1)) (fun s h =>
      have ⟨y, a, b⟩ := exists_inf s fun n => (h n).1
      ⟨y, fun n => ⟨a n, (antitone_nat_of_succ_le fun n => (h n).2).le_of_tendsto b n⟩⟩) x
  refine ⟨y, h.2, (W.wide y.tri.isExt y.p y.q).2, fun w => not_lt.1 fun k => ?_⟩
  obtain ⟨X, Y, t, p, q, l, -⟩ := w.improve W.lt
  obtain ⟨z, a, rfl⟩ := y.down t (W.of_below p) (W.of_above q)
  have := S.I_add θ w.1
  linarith [m z ⟨a, by linarith⟩, le_of_abs_le (S.I_near θ (coneLE a.choose_spec))]

theorem exists_better (h : ∀ F, S.High θ F → Perp x.A F) (z : W.Part E) :
    ∃ y, x ≤ y ∧ S.I θ y.A ≤ S.I θ z.A ∧ ∀ F, S.High θ F → Perp y.A F := by
  obtain ⟨H, l, k⟩ := z.exists_high
  obtain ⟨u, e⟩ := H.tri.lift x.f (h _ k _)
  obtain ⟨C, _, s⟩ := IsTri.cone u
  obtain ⟨_, _, s', -⟩ := s.exists_octahedron H.tri (e ▸ x.tri)
  have p : W.P C := W.closedP.ext s.isExt.rot H.p (W.of_below ((W.below x.p).shift 1 (by push_cast; linarith [W.le, W.lt, S.nonneg, pi_pos])))
  obtain ⟨c, l', k'⟩ := exists_low (W := W) ⟨IsTri.id_zero C (isZero_zero D), p, W.of_above (.zero (isZero_zero D))⟩
  obtain ⟨Y, a, b⟩ := c.tri.isExt.assoc s'.isExt
  obtain ⟨y, o, t⟩ := x.up a c.p (W.closedQ.ext b c.q H.q)
  exact ⟨y, o, by linarith [S.I_add θ t, S.I_add θ s.isExt], fun F f => t.perp_left (h F f) (k'.perp f)⟩

end Part

include W in
theorem exists_cut (E : D) : ∃ A B, IsExt A E B ∧ S.Low θ A ∧ S.High θ B := by
  have := S.nonneg.trans_lt W.lt
  obtain ⟨x, -, h⟩ := Part.exists_low (W := W) ⟨S.ρ.isTri θ E, W.of_below (S.ρ.below_lo θ E).mono, W.of_above (S.ρ.above_hi θ E).mono⟩
  obtain ⟨m, k⟩ := Real.exists_isGLB (s := range fun x : W.Part E => S.I θ x.A) ⟨_, x, rfl⟩
    ⟨S.I θ (S.ρ.lo (θ - W.γ) E) + W.r (S.ρ.lo (θ - W.γ) E) - W.r (S.ρ.lo (θ + W.γ) E),
      forall_mem_range.2 fun x => by linarith [x.r_le, neg_le_of_abs_le x.bottom]⟩
  obtain ⟨s, -, c⟩ := exists_chain (α := {x : W.Part E // ∀ F, S.High θ F → Perp x.A F})
    (R := fun n x y => x.1 ≤ y.1 ∧ S.I θ y.1.A ≤ m + 1 / (n + 1)) (fun n x => by
      obtain ⟨_, ⟨z, rfl⟩, -, l⟩ := k.exists_between_self_add (Nat.one_div_pos_of_nat (n := n))
      obtain ⟨y, a, b, c⟩ := x.1.exists_better x.2 z
      exact ⟨⟨y, c⟩, a, b.trans l.le⟩) ⟨x, fun _ => h.perp⟩
  obtain ⟨z, -, t⟩ := Part.exists_sup (fun n => (s n).1) fun n => (c n).1
  have l := le_of_tendsto_of_tendsto' (t.comp (tendsto_add_atTop_nat 1)) (tendsto_one_div_add_atTop_nhds_zero_nat.const_add m) fun n => (c n).2
  obtain ⟨y, l', h⟩ := z.exists_high
  refine ⟨_, _, y.tri.isExt, ⟨(W.wide y.tri.isExt y.p y.q).2, fun w => ?_⟩, h⟩
  obtain ⟨X, Y, t, p, q, o, -⟩ := w.improve W.lt
  obtain ⟨v, -, rfl⟩ := y.down t (W.of_below p) (W.of_above q)
  linarith [S.I_add θ w.1, k.1 ⟨v, rfl⟩]

end Sketch.Window
end RamanujanBound.Straightening
