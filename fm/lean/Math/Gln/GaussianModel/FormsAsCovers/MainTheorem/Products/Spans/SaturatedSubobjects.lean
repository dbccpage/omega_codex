import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.AbstractRankLimit

namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing MeasureTheory FormsAsCovers.Hall FormsAsCovers.Hall.Angles FormsAsCovers.Hall.Angles.Regular
open Ordinary (Total Computes)
variable {r : ℕ} {s : Setting r} {τ : Stability s.D} {z : CentralCharge r} {K β δ θ e : ℝ} {t u : ℚ} {X Y Z X' : s.D}

theorem rk_le_of_below (h : τ.below (-θ) X) (m : θ ∈ Icc 0 (π / 2)) : τ.rk 0 X ≤ cos θ * τ.mass X :=
  (integral_mono_of_nonneg (.of_forall fun _ => Stability.arch_nonneg _) (integrable_const (cos θ)) ((τ.below_iff_ae.1 h).mono fun t l =>
    cos_le_cos_of_nonneg_of_le_pi m.1 (min_le_of_right_le (by angles)) (le_min (le_abs.2 (.inr (by linarith))) m.2))).trans (by simp [mul_comm])

theorem near_rank {ρ : ∀ {A B : s.D}, (A ⟶ B) → ℝ} (le : ∀ {A B} (f : A ⟶ B), |ρ f| ≤ ρ (𝟙 A)) (iso : ∀ {A B}, (A ≅ B) → ρ (𝟙 A) = ρ (𝟙 B))
    (exact : ∀ {A B C} {f : A ⟶ B} {g : B ⟶ C}, IsTri f g → ρ f + ρ g = ρ (𝟙 B)) (h : Computes τ 0 e fun X => ρ (𝟙 X)) (f : X ⟶ Y) (p : 0 ≤ e) :
    |ρ f - (τ.rankFn 0).r f| ≤ 3 * e * (τ.mass X + τ.mass Y) := by
  let E X := |ρ (𝟙 X) - τ.rk 0 X|
  let Tail (X : s.D) (a : ℝ) := ∀ n, ∑ j ∈ .range n, E ((·⟦(1 : ℤ)⟧)^[j] X) ≤ a
  have next {X a} (h : Tail X a) : Tail (X⟦(1 : ℤ)⟧) (a - E X) := fun n => le_sub_iff_add_le.2 ((Finset.sum_range_succ' _ n).symm.trans_le (h (n + 1)))
  have pos {X a} (h : Tail X a) : 0 ≤ a := h 0
  have tail (X) : Tail X (e * τ.mass X) := fun n => le_trans (by
    have i (j : ℕ) : (·⟦(1 : ℤ)⟧)^[j] X ≅ X⟦(j : ℤ)⟧ := j.rec ((shiftFunctorZero _ ℤ).app X).symm fun j i =>
      eqToIso (Function.iterate_succ_apply' ..) ≪≫ (shiftFunctor _ _).mapIso i ≪≫ (shiftAdd X (j : ℤ) 1).symm
    simp [E, iso (i _), τ.rk_iso (i _), τ.rk_shift]; rfl) (h X ((Finset.range n).map Nat.castEmbedding))
  have step {A B C} {f : A ⟶ B} {g : B ⟶ C} (t : IsTri f g) : |ρ f - (τ.rankFn 0).r f| ≤ E B + |ρ g - (τ.rankFn 0).r g| :=
    le_trans (le_of_eq (congrArg _ (by linarith [exact t, dim_rankFn τ 0 B ▸ (τ.rankFn 0).exact t]))) (abs_sub _ _)
  have main (n : ℕ) : ∀ {A B C} {f : A ⟶ B} {g : B ⟶ C} {a b c}, IsTri f g → τ.below (n * π - π / 2) A → Tail A a → Tail B b → Tail C c →
      |ρ f - (τ.rankFn 0).r f| ≤ 2 * a - E A + b + c := by
    induction n with intro A B C f g a b c t l ha hb hc
    | zero =>
      have z : τ.rk 0 A = 0 := τ.rk_of_below l (by simp)
      have : |ρ f| ≤ E A := (le f).trans (by simpa [E, z] using le_abs_self _)
      rw [((τ.rankFn 0).nonneg f).antisymm' (by simpa [z] using (τ.rankFn 0).le_src f), sub_zero]; linarith [pos (next ha), pos hb, pos hc]
    | succ n ih =>
      have ⟨k, d⟩ := t
      have t₁ : IsTri g k := isTri_of_mem (Pretriangulated.rot_of_distTriang _ d)
      have t₂ : IsTri k (-f⟦(1 : ℤ)⟧') := isTri_of_mem (Pretriangulated.rot_of_distTriang _ (Pretriangulated.rot_of_distTriang _ d))
      linarith [step t, step t₁, step (neg_neg (f⟦(1 : ℤ)⟧') ▸ t₂.neg_right), ih (t.shift 1) (l.shift 1 (by push_cast; linarith)) (next ha) (next hb) (next hc),
        show 0 ≤ E A from abs_nonneg _]
  obtain ⟨Z, g, t⟩ := IsTri.cone f
  obtain ⟨b, -, -, l⟩ := τ.exists_between X
  obtain ⟨n, big⟩ := exists_nat_ge ((b + π / 2) / π)
  grw [main n t (l.mono (by linarith [(div_le_iff₀ pi_pos).1 big])) (tail _) (tail _) (tail _), τ.isNorm.le₃ t.isExt]
  linarith [show 0 ≤ E X from abs_nonneg _, mul_nonneg p (τ.mass_nonneg Y)]

theorem le_rank_lo (m : δ ∈ Icc 0 1) (y : Y ⟶ X) : (τ.rankFn 0).r y ≤ (τ.rankFn 0).r (τ.loι (π / 2 - δ) Y ≫ y) + δ * τ.mass Y := by
  obtain ⟨_, _⟩ := m
  have : τ.rk 0 (τ.hi (π / 2 - δ) Y) ≤ δ * τ.mass (τ.hi (π / 2 - δ) Y) :=
    (integral_mono_of_nonneg (.of_forall fun _ => Stability.arch_nonneg _) (integrable_const δ) ((τ.ae_of_above (τ.above_hi (π / 2 - δ) Y)).mono fun t l =>
      (cos_le_cos_of_nonneg_of_le_pi (x := π / 2 - δ) (by linarith [two_le_pi]) (min_le_of_right_le (by angles)) (le_min (le_abs.2 (.inl (by linarith))) (by angles))).trans
        ((cos_pi_div_two_sub δ).trans_le (sin_le ‹_›)))).trans (by simp [mul_comm])
  grw [τ.mass_hi_le, ← dim_rankFn, ← (τ.rankFn 0).le_tgt (τ.hiπ _ Y)] at this
  linarith [(τ.rankFn 0).sylvester (τ.loι (π / 2 - δ) Y) y, (τ.rankFn 0).exact (τ.isCut (π / 2 - δ) Y).tri]

theorem rank_quot {f : X ⟶ Y} {g : Y ⟶ Z} (F : RankFn s.D) (h : IsTri f g) {y : X' ⟶ Y} {k} (e : k ≫ y = f) : F.r (y ≫ g) = F.r y - F.r f := by
  have := F.frobenius k y g
  rw [reassoc_of% e, e, h.zero, F.zero] at this; linarith [F.sylvester y g, F.exact h]

variable (τ) in
noncomputable abbrev rowRank (t : ℚ) : RankFn s.D := (τ.rankFn 0).comap (s.T t)

theorem rowRank_zero (f : X ⟶ Y) : (rowRank τ 0).r f = (τ.rankFn 0).r f :=
  ((τ.rankFn 0).comp_iso _ (s.zero.hom.app Y)).symm.trans (s.zero.hom.naturality f ▸ RankFn.iso_comp ..)

variable (τ) in
structure Drops (K : ℝ) (u : ℚ) (β : ℝ) : Prop where
  good : ∃ z, Good τ z K
  narrow : Narrow r K u
  mem : β ∈ Ioc 0 (1 / 2)
  drop {X : s.D} : τ.below (π / 2 + β) X → τ.below (π / 2 - β) ((s.T u).obj X)

variable (τ) in
structure Sat (u : ℚ) (X : s.D) where
  {obj quot : s.D}
  ι : obj ⟶ X
  p : X ⟶ quot
  tri : IsTri ι p
  below : τ.below (π / 2) obj
  above : τ.above (-(π / 2)) ((s.T u).obj quot)

namespace Drops
variable (h : Drops τ K u β)
include h

theorem speed : Speed τ (speed r K) := h.good.choose_spec.speed
theorem turns : τ.Turns τ.toSlicing (s.T u).obj (1 / 2) := h.good.choose_spec.turns u (h.narrow.mem ⟨h.narrow.1.le, le_rfl⟩)
theorem mass_twist (m : t ∈ Icc 0 u) (X) : τ.mass ((s.T t).obj X) ≤ 2 * τ.mass X := h.good.choose_spec.mass_twist (h.narrow.mem m) X
theorem mass_le (X) : τ.mass X ≤ 2 * τ.mass ((s.T u).obj X) := (τ.mass_iso (s.cancel X)).ge.trans (h.good.choose_spec.mass_twist h.narrow.neg _)
theorem up (m : t ∈ Icc 0 u) (l : τ.below θ X) : τ.below θ ((s.T t).obj X) := h.speed.up (speed_nonneg ..) m.1 l
theorem down (m : t ∈ Icc 0 u) (l : τ.above θ ((s.T u).obj X)) : τ.above θ ((s.T t).obj X) := h.speed.above (speed_nonneg ..) l m.2
theorem first : 0 ∈ Icc 0 u := ⟨le_rfl, h.narrow.1.le⟩
theorem last : u ∈ Icc 0 u := ⟨h.narrow.1.le, le_rfl⟩
theorem above (l : τ.above θ ((s.T u).obj X)) : τ.above θ X := (h.down h.first l).of_iso (s.nil X)
theorem sin_pos : 0 < sin β := sin_pos_of_pos_of_lt_pi h.mem.1 (by linarith [two_le_pi, h.mem.2])

theorem mass_le_rows (total : Total (fun j => τ.rk (j * π) X + τ.rk (j * π) ((s.T u).obj X)) e) : sin β * τ.mass X ≤ 2 * e := by
  have := two_le_pi; obtain ⟨_, _⟩ := h.mem; have := h.sin_pos
  have inner {θ Y} (b : τ.Between (θ - (π / 2 - β)) (θ + (π / 2 - β)) Y) : sin β * τ.mass Y ≤ τ.rk θ Y := by
    rw [τ.rk_eq_proj b.mono, mul_comm, ← cos_pi_div_two_sub]; exact τ.mass_mul_cos_le b (by angles)
  let m (j : ℤ) := τ.mass (τ.lo (j * π - (π / 2 - β)) X)
  have step (j : ℤ) : sin β * (m (j + 1) - m j) ≤ 2 * (τ.rk (j * π) X + τ.rk (j * π) ((s.T u).obj X)) := by
    have a := (inner (θ := j * π) (τ.between_slice _ _ X)).trans ((τ.rk_hi_le ..).trans (τ.rk_lo_le ..))
    have w := τ.between_slice (j * π + (π / 2 - β)) ((j + 1) * π - (π / 2 - β)) X
    have b := inner (θ := j * π) ⟨(h.turns.above w.1).mono, below.of_shift (n := j) ((h.drop (w.2.shift j)).of_iso (((s.T u).commShiftIso j).app _))⟩
    have c := τ.rk_le₃ ((τ.cuts_lo (a := j * π + (π / 2 - β)) (b := (j + 1) * π - (π / 2 - β)) (by angles) X).1.map (s.T u)) (j * π)
    have d := τ.rk_le₁ ((τ.isCut ((j + 1) * π - (π / 2 - β)) X).tri.isExt.map (s.T u)) (j * π)
    rw [τ.rk_of_below (θ := j * π + π) (h.up h.last (τ.below_lo ..))] at c
    rw [τ.rk_of_above (θ := j * π - π) (h.turns.above (τ.above_hi ..))] at d
    have k := mul_le_mul_of_nonneg_left (h.mass_le (τ.slice (j * π + (π / 2 - β)) ((j + 1) * π - (π / 2 - β)) X)) this.le
    rw [τ.mass_slice (by angles)] at a k
    simp only [m]; push_cast; linarith [τ.rk_nonneg (j * π) X]
  obtain ⟨b, -, lo, hi⟩ := τ.exists_between X
  obtain ⟨i, l⟩ := exists_int_le (-b / π)
  obtain ⟨n, k⟩ := exists_nat_ge ((b + π) / π - i)
  rw [le_div_iff₀ pi_pos] at l; rw [sub_le_iff_le_add, div_le_iff₀ pi_pos] at k
  grw [← total ((Finset.range n).map (Nat.castEmbedding.trans (addLeftEmbedding i))), Finset.sum_map, Finset.mul_sum, ← Finset.sum_le_sum fun j _ => step _, ← Finset.mul_sum]
  have sum := Finset.sum_range_sub (fun j => m (i + j)) n
  have z : m i = 0 := τ.mass_lo_eq_zero.2 lo.mono
  have top := τ.mass_lo_add_hi ((i + n : ℤ) * π - (π / 2 - β)) X
  rw [τ.mass_hi_eq_zero.2 (hi.mono (by push_cast; linarith)), add_zero] at top
  simp only [Nat.cast_add_one, ← add_assoc, Nat.cast_zero, add_zero, z, sub_zero] at sum
  exact (congrArg _ (sum.trans top)).ge

theorem rk_twist (m : t ∈ Icc 0 u) (l : τ.below (1 - π / 2) X) : τ.rk 0 ((s.T t).obj X) ≤ 2 * τ.rk 0 X := by
  have := two_le_pi
  have thin {w : ℝ} (p : 0 ≤ w) (n : ℕ) : n * w ≤ 1 → ∀ X, τ.below (n * w - π / 2) X → τ.rk 0 ((s.T t).obj X) ≤ 2 * τ.rk 0 X + 2 * τ.mass X * w := by
    induction n with intro le X l
    | zero => rw [τ.rk_of_below (h.up m l) (by simp)]; have := τ.rk_nonneg 0 X; have := τ.mass_nonneg X; positivity
    | succ n ih =>
      push_cast at le l
      have c := (τ.isCut (n * w - π / 2) X).cuts; have b := l.between_hi (n * w - π / 2); have := mul_nonneg n.cast_nonneg p
      generalize τ.lo _ X = A, τ.hi _ X = B at *
      have lo := τ.mass_mul_cos_le (θ := 0) (w := π / 2 - n * w) b.mono (by angles)
      have hi := (rk_le_of_below (θ := π / 2 - (n + 1) * w) (h.up m b.2).mono ⟨by angles, by angles⟩).trans
        (mul_le_mul_of_nonneg_left (h.mass_twist m B) (cos_nonneg_of_mem_Icc ⟨by angles, by angles⟩))
      have lip := (le_abs_self _).trans ((abs_cos_sub_cos_le (π / 2 - (n + 1) * w) (π / 2 - n * w)).trans (abs_le (b := w).2 ⟨by linarith, by linarith⟩))
      rw [τ.rk_cuts c, τ.mass_cuts c, τ.rk_eq_proj (θ := 0) b.mono]
      linarith [ih (by linarith) A c.2, τ.rk_le₂ (c.1.map (s.T t)) 0, mul_le_mul_of_nonneg_left lip (τ.mass_nonneg B)]
  refine ge_of_tendsto' (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * τ.mass X)).const_add (2 * τ.rk 0 X)) fun n : ℕ => ?_
  have e : (n + 1 : ℕ) * (n + 1 : ℝ)⁻¹ = 1 := by push_cast; field_simp
  exact thin (by positivity) _ e.le X (by rwa [e])

theorem exists_closure (y : Y ⟶ X) (l : τ.below θ Y) (m : θ ∈ Icc 0 (π / 2)) : ∃ A : Sat τ u X, (∀ B : Sat τ u X, A.ι ≫ B.p = 0 ↔ y ≫ B.p = 0) ∧ τ.below θ A.obj ∧
    τ.mass A.obj ≤ 5 * (τ.mass Y + τ.mass X) ∧
    (rowRank τ u).r A.ι ≤ (rowRank τ u).r y ∧ ∀ t ∈ Icc 0 u, (rowRank τ t).r A.ι - (rowRank τ t).r y ≤ 2 * ((rowRank τ 0).r A.ι - (rowRank τ 0).r y) := by
  have := two_le_pi; obtain ⟨_, _⟩ := m
  obtain ⟨B, g, tri⟩ := IsTri.cone y
  obtain ⟨N, Q, ⟨i, p, tri'⟩, cut⟩ := exists_cut_twist τ u (-(π / 2)) B
  obtain ⟨C, x, whole⟩ := IsTri.cocone (g ≫ p)
  obtain ⟨a, b, piece, e, f⟩ := tri.octahedral_cocone tri' whole
  have low : τ.below (1 - π / 2) N := (((h.good.choose_spec.turns _ h.narrow.neg).below cut.2).of_iso (s.cancel N)).mono
  have top := piece.isExt.below₂ l low.mono
  have key (t) : (rowRank τ t).r x - (rowRank τ t).r y = (rowRank τ t).r (b ≫ i) := by rw [← rank_quot _ tri e, f]
  have le (t) : (rowRank τ t).r (b ≫ i) ≤ τ.rk 0 ((s.T t).obj N) := (RankFn.left ..).trans ((RankFn.le_tgt ..).trans (by simp))
  refine ⟨⟨x, _, whole, top.mono, cut.3⟩, fun F => ⟨fun o => by rw [← e, Category.assoc, o, comp_zero], fun o => ?_⟩, top, ?_,
    by linarith [key u, le u, τ.rk_of_below (θ := 0) cut.2], fun t m => ?_⟩
  · obtain ⟨k, e⟩ := tri.desc _ o
    rw [← e, ← reassoc_of% f, (Perp.map_iff (s.T u)).1 (cut.2.perp F.above) (i ≫ k), comp_zero]
  · linarith [τ.isNorm.le_add piece.isExt, h.mass_le N, τ.mass_cuts cut, τ.mass_nonneg ((s.T u).obj Q), h.mass_twist h.last B, τ.isNorm.le₃ tri.isExt, τ.mass_nonneg X]
  grw [key, key, le, h.rk_twist m low, rowRank_zero, RankFn.comp_inj _ _ (rank_of_above (θ := 0) tri' (h.above cut.3)), rank_of_below' (θ := 0) piece l, dim_rankFn]

theorem exists_piece {A B : Sat τ u X} (le : A.ι ≫ B.p = 0) : ∃ (P : s.D) (a : A.obj ⟶ B.obj) (p : _ ⟶ P) (i : P ⟶ A.quot) (b : _ ⟶ B.quot),
    IsTri a p ∧ IsTri i b ∧ a ≫ B.ι = A.ι ∧ p ≫ i = B.ι ≫ A.p ∧ ∀ t ∈ Icc 0 u, τ.Between (-(π / 2)) (π / 2) ((s.T t).obj P) := by
  obtain ⟨a, e⟩ := B.tri.lift _ le
  obtain ⟨P, p, tri⟩ := IsTri.cone a
  obtain ⟨i, b, tri', f, -⟩ := tri.exists_octahedron B.tri (e ▸ A.tri)
  exact ⟨P, a, p, i, b, tri, tri', e, f, fun t m => ⟨(tri'.isExt.map _).above₁ (h.down m A.above) (h.down m B.above).mono,
    h.up m (tri.isExt.below₃ A.below.mono B.below)⟩⟩

theorem compare {A B : Sat τ u X} {A' B' : Sat τ u X'} (f : X ⟶ X') (le : A.ι ≫ B.p = 0) (le' : A'.ι ≫ B'.p = 0) (ha : A.ι ≫ f ≫ A'.p = 0) (hb : B.ι ≫ f ≫ B'.p = 0)
    (m : t ∈ Icc 0 u) : letI d t := (rowRank τ t).r (B.ι ≫ A.p) + (rowRank τ t).r (B'.ι ≫ A'.p) - 2 * (rowRank τ t).r (B.ι ≫ f ≫ A'.p)
    sin β * d t ≤ 8 * (d 0 + d u) := by
  obtain ⟨P, a, p, i, _, t₁, t₂, e₁, e₂, heart⟩ := h.exists_piece le
  obtain ⟨P', _, p', i', _, t₃, t₄, -, e₃, heart'⟩ := h.exists_piece le'
  obtain ⟨b, e⟩ := B'.tri.lift (B.ι ≫ f) (by simpa)
  obtain ⟨k, e₄⟩ := t₁.desc (b ≫ p') (t₄.cancel_left (A.below.perp ((h.above B'.above).shift (θ := π / 2) (-1))) (by simp [e₃, reassoc_of% e, reassoc_of% e₁, ha]))
  obtain ⟨Z, g, tri⟩ := IsTri.cone k
  have key {t} (m : t ∈ Icc 0 u) : (rowRank τ t).r (B.ι ≫ A.p) + (rowRank τ t).r (B'.ι ≫ A'.p) - 2 * (rowRank τ t).r (B.ι ≫ f ≫ A'.p) =
      τ.rk 0 ((s.T t).obj Z) + τ.rk (-π) ((s.T t).obj Z) := by
    have r₁ := rank_of_below' (θ := 0) (t₁.map (s.T t)) (h.up m A.below); have r₂ := rank_of_above (θ := 0) (t₂.map (s.T t)) (h.down m B.above)
    have r₃ := rank_of_below' (θ := 0) (t₃.map (s.T t)) (h.up m A'.below); have r₄ := rank_of_above (θ := 0) (t₄.map (s.T t)) (h.down m B'.above)
    rw [← reassoc_of% e, ← e₂, ← e₃, ← reassoc_of% e₄]
    simp only [RankFn.comap_r, Functor.map_comp, RankFn.onto_comp _ r₁, RankFn.comp_inj _ _ r₄, r₂, r₃]
    replace tri := tri.map (s.T t)
    obtain ⟨_, left⟩ := tri.inv
    have := rank_of_above (θ := 0) left (heart' t m).1
    simp only [dim_rankFn _ _ (_⟦_⟧), τ.rk_shift, Int.cast_neg, Int.cast_one, neg_one_mul, zero_add] at this
    linarith [(τ.rankFn 0).exact tri, (τ.rankFn 0).exact left, rank_of_below' (θ := 0) tri (heart t m).2, dim_rankFn τ 0 ((s.T t).obj Z)]
  have total {t} (m : t ∈ Icc 0 u) : Total (fun j => τ.rk (j * π) ((s.T t).obj Z)) (τ.rk 0 ((s.T t).obj Z) + τ.rk (-π) ((s.T t).obj Z)) := fun J => by
    refine (sum_le_hasSum J (by simp) (hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := {0, -1}) fun j n => ?_)).trans (by simp)
    obtain l | l : j ≤ -2 ∨ 1 ≤ j := by grind
    · rify at l; exact τ.rk_of_above ((tri.isExt.map _).above₃ (θ := -(3 * π / 2)) (heart t m).1.mono (heart' t m).1.mono) (by nlinarith [pi_pos])
    · rify at l; exact τ.rk_of_below ((tri.isExt.map _).below₃ (heart t m).2.mono (heart' t m).2) (by nlinarith [pi_pos])
  have bound := h.mass_le_rows (X := Z) (((total h.first).add (total h.last)).mono (fun j => by rw [τ.rk_iso (s.nil Z)]) le_rfl)
  have := h.sin_pos
  dsimp only; rw [key m, key h.first, key h.last]; grw [τ.rk_le_mass 0 ((s.T t).obj Z), τ.rk_le_mass _ ((s.T t).obj Z), h.mass_twist m]; linarith

theorem torsion (y : Y ⟶ X) (l : τ.below (π / 2) Y) {B : Sat τ u X} (le : y ≫ B.p = 0) (m : t ∈ Icc 0 u) :
    sin β * ((rowRank τ t).r B.ι - (rowRank τ t).r y) ≤ 8 * ((rowRank τ 0).r B.ι - (rowRank τ 0).r y + ((rowRank τ u).r B.ι - (rowRank τ u).r y)) := by
  obtain ⟨A, least, -, -, -, bound⟩ := h.exists_closure y l ⟨by angles, le_rfl⟩
  have main := h.compare (A := A) (B := B) (A' := B) (B' := B) 0 ((least B).2 le) B.tri.zero (by simp) (by simp) m
  have low (t) : (rowRank τ t).r y ≤ (rowRank τ t).r A.ι := (A.tri.lift y ((least A).1 A.tri.zero)).choose_spec ▸ RankFn.right ..
  simp only [rank_quot _ A.tri (B.tri.lift _ ((least B).2 le)).choose_spec, B.tri.zero, zero_comp, comp_zero, RankFn.zero] at main
  nlinarith [bound t m, low 0, low u, h.sin_pos, sin_le_one β]

end Drops
end FormsAsCovers.Summit.Products.Spans
