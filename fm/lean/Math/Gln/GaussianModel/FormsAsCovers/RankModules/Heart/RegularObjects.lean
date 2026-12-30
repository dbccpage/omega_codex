import Gln.GaussianModel.FormsAsCovers.RankModules.Heart.Defs
import Gln.GaussianModel.FormsAsCovers.RankModules.Heart.Rank

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing FormsAsCovers.Shear

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D]

namespace Twists
set_option linter.unusedSectionVars false
variable {σ : Stability D} {J : Type} {β θ l : ℝ} {size : ℝ → ℕ} (W : Twists σ J β size) {A B E M : D}

include W in
theorem margin_mem : margin β ∈ Ioc 0 (β / 240) := by
  obtain ⟨p, l⟩ := W.small
  unfold margin
  exact ⟨by positivity, by nlinarith [pow_le_pow_left₀ p.le l 3]⟩

theorem tilt_additive (l : ℝ) : TriAdditive (W.tilt l) := ((rank_additive σ).comp _).sub ((rank_additive σ).const_mul l)

theorem above_of_twist (h : σ.above θ ((W.T W.last).obj E)) : σ.above θ E := (W.above_of_last W.first h).of_iso (W.unit.app E)

theorem below_of_twist (h : σ.below θ ((W.T W.last).obj E)) : σ.below (θ + 1) E :=
  σ.below_iff.2 fun _ b => (Perp.map_iff (W.T W.last)).1 (h.perp (W.above_last b))

theorem exists_cut (θ : ℝ) (E : D) : ∃ (N Q : D) (f : N ⟶ E) (g : E ⟶ Q), IsTri f g ∧ σ.below θ ((W.T W.last).obj N) ∧ σ.above θ ((W.T W.last).obj Q) :=
  have ⟨N, Q, f, g, t⟩ := (σ.toSlicing.comap (W.T W.last)).exists_isCut θ E
  ⟨N, Q, f, g, t.1, t.2, t.3⟩

theorem abs_rank_twist (a : J) (E : D) : |β * Shear.rank σ ((W.T a).obj E)| ≤ σ.mass E := by
  have := W.small.1
  grw [abs_mul, abs_of_pos this, (isTest_rank σ).bound, one_mul, W.mass_twist]

theorem dim_twist (a : J) (E : D) : β * (σ.rankFn 0).dim ((W.T a).obj E) ≤ σ.mass E := by
  have := W.small.1
  grw [dim_le_mass, W.mass_twist]

theorem steep_bottom (h : σ.Between (-(π / 2)) (-(π / 2) + β) E) : β * σ.mass E ≤ -Shear.rank σ ((W.T W.last).obj E) := by
  have := W.small.1
  have a := W.steep (h.shift (-1))
  rw [σ.isNorm.shift] at a
  exact a.trans (((rank_additive σ).comp (W.T W.last)).shift_neg_one E).le

private theorem arith {m m' t t' r r' : ℝ} (s : β ∈ Ioc 0 (1 / 2)) (a : β * m' ≤ t') (b : |β * t| ≤ m) (c : β * m ≤ 2 * r) (d : 0 ≤ r') :
    β ^ 3 * (m + m') ≤ 3 * (r + r') + β ^ 2 * (t + t') := by
  obtain ⟨p, l⟩ := s
  have : 0 ≤ m := (abs_nonneg _).trans b
  have e : β ^ 2 ≤ 1 / 2 := by nlinarith
  linear_combination β ^ 2 * a + β * (abs_le.1 b).1 + 3 / 2 * c + 3 * d + β * m * e

variable {W}

namespace Regular

theorem heart (h : W.Regular E) : InHeart σ E := ⟨W.above_of_twist h.above, h.below⟩

theorem twist (h : W.Regular E) (a : J) : InHeart σ ((W.T a).obj E) := ⟨W.above_of_last a h.above, W.below_twist a h.below⟩

theorem sub (h : W.Regular M) (t : IsExt A M B) (a : σ.below (π / 2) A) (b : σ.above (-(π / 2)) B) : W.Regular A :=
  ⟨a, (t.map (W.T W.last)).above₁ h.above (W.above_last b) (by linarith [two_le_pi])⟩

theorem mass_le (h : W.Regular E) : β ^ 3 * σ.mass E ≤ 3 * Shear.rank σ E + Shear.rank σ ((W.T W.last).obj E) := by
  obtain ⟨p, l⟩ := W.small
  have b : σ.above (-(π / 2) + β) E := isZero_lo.1 <| σ.isZero_of_mass <| by
    nlinarith [W.steep_bottom (h.heart.above.between_lo (-(π / 2) + β)),
      rank_nonneg_of_heart ((h.sub (σ.isExt (-(π / 2) + β) E) (h.below.lo _) (σ.above_hi (-(π / 2) + β) E).mono).twist W.last)]
  have t := σ.cuts (π / 2 - β) E
  have := arith W.small (W.steep (h.below.between_hi (π / 2 - β)).mono) (W.abs_rank_twist W.last _) (mass_le_of_middle (b.between_lo _) W.small)
    (rank_nonneg_of_heart (Between.hi h.heart (π / 2 - β)))
  rw [← σ.mass_cuts t, ← rank_additive σ t.1, ← rank_additive σ (t.1.map (W.T W.last))] at this
  linarith [mul_le_of_le_one_left (rank_nonneg_of_heart (h.twist W.last)) (show β ^ 2 ≤ 1 by nlinarith)]

end Regular

theorem mass_le_neg_tilt (a : σ.above (-(π / 2)) E) (b : σ.below (-(π / 2)) ((W.T W.last).obj E)) (hl : 1 / 4 ≤ l) :
    2 * margin β * σ.mass E ≤ -W.tilt l E := by
  obtain ⟨p, s⟩ := W.small
  have := two_le_pi
  have c := W.below_of_twist b
  have h : InHeart σ E := ⟨a, c.mono⟩
  have t := σ.cuts (-(π / 2) + β) E
  have k := arith (t := -Shear.rank σ ((W.T W.last).obj (σ.hi (-(π / 2) + β) E))) W.small (W.steep_bottom (a.between_lo _))
    (by simpa only [mul_neg, abs_neg] using W.abs_rank_twist W.last (σ.hi (-(π / 2) + β) E))
    (mass_le_of_middle (c.between_hi (-(π / 2) + β)).mono W.small) (rank_nonneg_of_heart (Between.lo h (-(π / 2) + β)))
  rw [add_comm, ← σ.mass_cuts t, add_comm (Shear.rank σ _), ← rank_additive σ t.1, ← neg_add_rev, ← rank_additive σ (t.1.map (W.T W.last))] at k
  have n := σ.proj_nonneg (θ := 0 - π) ⟨(W.above_last a).mono, b.mono⟩
  rw [σ.proj_sub_pi, ← rank_eq_proj] at n
  have m : 0 ≤ β ^ 3 * σ.mass E := by have := σ.mass_nonneg E; positivity
  unfold margin tilt
  linarith [mul_le_of_le_one_left n (show β ^ 2 ≤ 1 by nlinarith), mul_le_mul_of_nonneg_right hl (rank_nonneg_of_heart h), mul_le_mul_of_nonneg_right s m]

theorem mass_le_neg_delta {t : D → ℝ} (test : IsTest σ t (margin β)) (a : σ.above (-(π / 2)) E) (b : σ.below (-(π / 2)) ((W.T W.last).obj E))
    (hl : 1 / 4 ≤ l) : margin β * σ.mass E ≤ -(W.tilt l E + t E) := by
  linarith [mass_le_neg_tilt a b hl, test.le E]

variable (W) in
theorem exists_regular (h : InHeart σ M) : ∃ N Q, IsExt N M Q ∧ InHeart σ N ∧ W.Regular Q ∧ ∀ l ≥ 1 / 4, 2 * margin β * σ.mass N ≤ -W.tilt l N := by
  obtain ⟨N, Q, f, g, t, b, a⟩ := W.exists_cut (-(π / 2)) M
  have n : InHeart σ N := ⟨t.isExt.above₁ h.above (W.above_of_twist a), (W.below_of_twist b).mono (by linarith [two_le_pi])⟩
  exact ⟨N, Q, t.isExt, n, ⟨t.isExt.below₃ n.below h.below, a⟩, fun _ => mass_le_neg_tilt n.above b⟩

theorem regular_of_semistable {t : D → ℝ} (test : IsTest σ t (margin β)) (hl : 1 / 4 ≤ l) (h : InHeart σ M)
    (semi : ∀ A B, IsExt A M B → InHeart σ A → InHeart σ B → 0 ≤ W.tilt l A + t A) : W.Regular M := by
  obtain ⟨N, Q, e, n, q, le⟩ := W.exists_regular h
  obtain ⟨i⟩ := e.nonempty_iso₂₃ (σ.isZero_of_mass (by nlinarith [le l hl, semi _ _ e n q.heart, test.le N, W.margin_mem.1]))
  exact ⟨h.below, q.above.of_iso ((W.T W.last).mapIso i.symm)⟩

namespace Good
open ZeroObject
variable {B C : W.Good M}

theorem le_iff : B ≤ C ↔ B.ι ≫ C.p = 0 := ⟨fun ⟨f, e⟩ => by simp [← e, C.tri.zero], C.tri.lift _⟩

def zero (h : W.Regular M) : W.Good M := ⟨(0 : 0 ⟶ M), 𝟙 M, .zero_id (isZero_zero D) M, .zero (isZero_zero D), h.above⟩

def whole (h : W.Regular M) : W.Good M := ⟨𝟙 M, (0 : M ⟶ 0), .id_zero M (isZero_zero D), h.below, .zero (Functor.map_isZero _ (isZero_zero D))⟩

theorem zero_le (h : W.Regular M) (C : W.Good M) : zero h ≤ C := ⟨0, zero_comp⟩

theorem le_whole (h : W.Regular M) (C : W.Good M) : C ≤ whole h := ⟨C.ι, Category.comp_id _⟩

theorem regular (C : W.Good M) (h : W.Regular M) : W.Regular C.obj := h.sub C.tri.isExt C.below (W.above_of_twist C.above)

theorem regular_quot (C : W.Good M) (h : W.Regular M) : W.Regular C.quot := ⟨C.tri.isExt.below₃ C.below h.below, C.above⟩

theorem regular_piece {f : B.obj ⟶ C.obj} {g : C.obj ⟶ E} (t : IsTri f g) (e : f ≫ C.ι = B.ι) : W.Regular E :=
  have ⟨_, _, o, _⟩ := t.exists_octahedron C.tri (e ▸ B.tri)
  ⟨t.isExt.below₃ B.below C.below, (o.isExt.map (W.T W.last)).above₁ B.above C.above⟩

theorem mass_le (C : W.Good M) (h : W.Regular M) :
    β ^ 3 * (σ.mass C.obj + σ.mass C.quot) ≤ 3 * Shear.rank σ M + Shear.rank σ ((W.T W.last).obj M) := by
  linarith [(C.regular h).mass_le, (C.regular_quot h).mass_le, rank_additive σ C.tri.isExt, rank_additive σ (C.tri.isExt.map (W.T W.last))]

end Good

variable (W) in
theorem exists_closure {f : A ⟶ M} {g : M ⟶ B} (t : IsTri f g) (h : σ.below (π / 2) A) : ∃ (C : W.Good M) (N : D),
    (∀ C' : W.Good M, C ≤ C' ↔ f ≫ C'.p = 0) ∧ IsExt A C.obj N ∧ IsExt N B C.quot ∧ σ.below (-(π / 2)) ((W.T W.last).obj N) ∧
      ∀ {Q} (q : _ ⟶ Q), (σ.rankFn 0).r ((W.T W.last).map C.ι ≫ q) = (σ.rankFn 0).r ((W.T W.last).map f ≫ q) := by
  obtain ⟨N, Q, i, p, c, b, a⟩ := W.exists_cut (-(π / 2)) B
  obtain ⟨S, s, t'⟩ := IsTri.cocone (g ≫ p)
  obtain ⟨u, v, o, rfl, -⟩ := t.octahedral_cocone c t'
  refine ⟨⟨s, g ≫ p, t', o.isExt.below₂ h ((W.below_of_twist b).mono (by linarith [two_le_pi])), a⟩, N,
    fun C => Good.le_iff.trans ⟨fun (e : s ≫ _ = 0) => by simp [e], fun e => ?_⟩, o.isExt, c.isExt, b, fun q => ?_⟩
  · obtain ⟨w, e⟩ := o.desc (s ≫ C.p) (by simpa using e)
    exact e.symm.trans (by simp [(Perp.map_iff (W.T W.last)).1 (b.perp C.above) w])
  · rw [Functor.map_comp, Category.assoc, (σ.rankFn 0).onto_comp (Hall.Angles.rank_of_below (o.map (W.T W.last)) b)]

variable (W) in
theorem exists_good {f : A ⟶ M} {g : M ⟶ B} (t : IsTri f g) (a : InHeart σ A) (b : InHeart σ B) : ∃ (C : W.Good M) (N : D),
    f ≫ C.p = 0 ∧ IsExt A C.obj N ∧ InHeart σ N ∧ ∀ l ≥ 1 / 4, W.tilt l C.obj + 2 * margin β * σ.mass N ≤ W.tilt l A := by
  obtain ⟨C, N, least, e, e', n, -⟩ := W.exists_closure t a.below
  have h := e'.above₁ b.above (W.above_of_twist C.above)
  exact ⟨C, N, (least C).1 le_rfl, e, ⟨h, (W.below_of_twist n).mono (by linarith [two_le_pi])⟩,
    fun l hl => by linarith [mass_le_neg_tilt h n hl, W.tilt_additive l e]⟩

variable (W) in
theorem exists_good_le {t : D → ℝ} (test : IsTest σ t (margin β)) (hl : 1 / 4 ≤ l) (e : IsExt A M B) (a : InHeart σ A) (b : InHeart σ B) :
    ∃ C : W.Good M, W.tilt l C.obj + t C.obj ≤ W.tilt l A + t A := by
  obtain ⟨f, g, e⟩ := e
  obtain ⟨C, N, -, e, -, le⟩ := W.exists_good e a b
  exact ⟨C, by linarith [le l hl, test.additive e, test.le N, mul_nonneg W.margin_mem.1.le (σ.mass_nonneg N)]⟩

end Twists
end FormsAsCovers.Labels
