import Gln.GaussianModel.RankTwo.Descent.Sides.NearClasses.Defs
import Gln.GaussianModel.RankTwo.Descent.Sides.Volumes.SystemClasses
import Gln.GaussianModel.RankTwo.Descent.Classes.Values
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Basic

noncomputable section
namespace RankTwoForms.Descent
open Filter Topology MeasureTheory
variable {U : Set Lattices.Lat} {s : ℝ × ℝ} {ε : ℝ}

def Near.fine : Filter (ℝ × ℝ × ℝ × ℝ) := (𝓝[>] 0).curry (atTop.curry late)

instance Near.neBot_curry {α β : Type*} (l : Filter α) (m : Filter β) [l.NeBot] [m.NeBot] : (l.curry m).NeBot :=
  ⟨fun h => (eventually_curry_iff.1 (eventually_false_iff_eq_bot.2 h)).exists.elim fun _ h => h.exists.elim fun _ => id⟩

instance Near.neBot_eventualFilter : late.NeBot := neBot_curry ..
instance : Near.fine.NeBot := Near.neBot_curry ..

theorem Near.eventually_le (e : 0 < ε) : ∀ᶠ z in fine, z.1 ≤ ε :=
  eventually_curry_iff.2 (((eventually_le_nhds e).filter_mono nhdsWithin_le_nhds).mono fun _ h => .of_forall fun _ => h)

theorem nearDegrees_add (u : MeasurableSet U) : nearDegrees s U + nearDegrees s Uᶜ = ![3 * s.1, 3 * s.2] := by
  ext i; fin_cases i <;> simp [nearDegrees, measureReal_compl u] <;> ring

end RankTwoForms.Descent

namespace RankTwoForms.Points.Quadrics
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Descent MeasureTheory Near
open scoped RealInnerProductSpace
variable {Ω K K' : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K}
  {Q : Quadrics S f} {U U' : Set Lattices.Lat} {s : ℝ × ℝ} {ε δ a c x α β α' β' : ℝ} {p : ℝ × ℝ} {X : Sys (Fun K)} {M : Samp K.Res Q.P} {ν ν' : (S.surf.map f).SystemClass₂}
  {σ : SitedFieldEmbedding K K'}

theorem HasRect.mono (h : Q.HasRect M x U a p α β δ) (a0 : 0 ≤ a) (l : δ ≤ ε) (u : α' ≤ α) (v : β' ≤ β) : Q.HasRect M x U a p α' β' ε :=
  h.imp fun _ h => ⟨h.1.trans l, h.2.mono (by gcongr) (by gcongr)⟩

theorem Typed.mono (h : Q.Typed s X U a p δ) (s0 : 0 < s.1 ∧ 0 < s.2) (a0 : 0 ≤ a) (l : δ ≤ ε) : Q.Typed s X U a p ε :=
  have ⟨_, _⟩ := s0
  ⟨h.fixed, by linarith [h.degree], h.lattice.imp fun _ h => ⟨h.1, h.2.1.mono a0 l (by gcongr) (by gcongr), h.2.2.mono a0 l (by gcongr) (by gcongr)⟩⟩

protected theorem HasRect.map {M : Samp K Q.P} (h : Q.HasRect (M.map red) x U a p α β ε) (t : IsScalingEmbedding σ c) :
    (Q.map t).HasRect ((M.map σ.toPoint).map red) x U a p α β ε := by
  obtain ⟨e, l, r, Y, u, k, h⟩ := h
  have b (a b) : (Q.map t).blockFibre p a b = (Q.blockFibre p a b).map t.res.toPoint := by
    rw [← t.map_toPoint_map_red, ← Sample.plain_map]
  refine ⟨e, l, ?_⟩
  rw [b, b, t.map_toPoint_map_red]
  exact ⟨by simpa only [Samp.RankLE, Samp.surplus, Samp.rank_map] using r, Y.map t.res.toPoint, u, by simpa only [Samp.rank_map] using k.map t.res, h.map _⟩

protected theorem Typed.map (h : Q.Typed s X U a p ε) (t : IsScalingEmbedding σ c) : (Q.map t).Typed s (Fun.sys σ.toPoint X) U a p ε := by
  have k := S.surf.along (f := f) σ rfl
  have e : Fun.sys σ.toPoint X = (Fun.map σ).sysMap X := congrArg₂ sys (funPoint_toPoint ..) (funPoint_toPoint ..)
  obtain ⟨M, m, u, v⟩ := h.lattice
  refine ⟨k.fixed h.fixed, ?_, _, e ▸ m.map σ, ?_⟩
  · exact congr(($(k.cl_cls h.fixed)).1 0 / s.1 + ($(k.cl_cls h.fixed)).1 1 / s.2).ge.trans h.degree
  · rw [show (Fun.sys σ.toPoint X).rank = X.rank by simp [e]]; exact ⟨u.map t, v.map t⟩

protected theorem IsNear.map (h : Q.IsNear s U ν) (t : IsScalingEmbedding σ c) : (Q.map t).IsNear s U ((S.surf.along σ rfl).cl ν) := fun ε e =>
  (h ε e).mono fun _ h => h.mono fun _ ⟨_, _, x, y, d⟩ => ⟨_, _, x.map t, y.map t, by
    rw [← (S.surf.along σ rfl).cl_cls x.fixed]; simpa [Prod.dist_eq] using d⟩

theorem IsNear.nef (h : Q.IsNear s U ν) : Surf.Nef ν := Metric.mem_closure_range_iff.2 fun _ e =>
  let ⟨_, h⟩ := (h _ (half_pos e)).exists
  let ⟨_, X, _, _, _, d⟩ := h.exists
  ⟨X, by rw [dist_comm]; linarith⟩

theorem IsNear.fine (h : Q.IsNear s U ν) :
    ∀ᶠ z in fine, ∃ X Y, Q.Typed s X U z.2.1 z.2.2 z.1 ∧ Q.Typed s Y Uᶜ z.2.1 z.2.2 z.1 ∧ dist ((S.surf.map f).cls X) ν ≤ z.1 :=
  eventually_curry_iff.2 (eventually_mem_nhdsWithin.mono h)

section
variable (Q) (s0 : 0 < s.1 ∧ 0 < s.2) (u : MeasurableSet U)
include s0 u

theorem fine_gram (u' : MeasurableSet U') (e : 0 < ε) : ∀ᶠ z in fine, ∀ ⦃X Y X' Y'⦄, Q.Typed s X U z.2.1 z.2.2 z.1 → Q.Typed s Y Uᶜ z.2.1 z.2.2 z.1 →
    Q.Typed s X' U' z.2.1 z.2.2 z.1 → Q.Typed s Y' U'ᶜ z.2.1 z.2.2 z.1 → dist ((S.surf.map f).cls X).1 (nearDegrees s U) ≤ ε ∧
      |⟪((S.surf.map f).cls X).2, ((S.surf.map f).cls X').2⟫ - s.1 * s.2 * (volume.real (U ∩ U') - volume.real U * volume.real U')| ≤ ε := by
  obtain ⟨δ, d, h⟩ := Q.exists_gram s0 u u' e
  refine eventually_curry_iff.2 (((eventually_le_nhds d).filter_mono nhdsWithin_le_nhds).mono fun _ l => eventually_curry_iff.2 ?_)
  filter_upwards [h, eventually_ge_atTop 0] with a h a0
  exact h.mono fun p h _ _ _ _ x y x' y' => h _ _ _ _ (x.mono s0 a0 l) (y.mono s0 a0 l) (x'.mono s0 a0 l) (y'.mono s0 a0 l)

theorem fine_add (e : 0 < ε) : ∀ᶠ z in fine, ∀ ⦃X Y⦄, Q.Typed s X U z.2.1 z.2.2 z.1 → Q.Typed s Y Uᶜ z.2.1 z.2.2 z.1 →
    dist ((S.surf.map f).cls X) (nearSum s - (S.surf.map f).cls Y) ≤ ε := by
  have m : 0 < min (ε / 2) (ε ^ 2 / 4) := by positivity
  filter_upwards [Q.fine_gram s0 u u m, Q.fine_gram s0 u u.compl m, Q.fine_gram s0 u.compl u.compl m] with z a b c X Y x y
  simp only [compl_compl, le_min_iff, abs_le, Set.inter_self, Set.inter_compl_self, measureReal_empty, probReal_compl_eq_one_sub u] at a b c
  specialize a x y x y; specialize b x y y x; specialize c y x y x
  rw [← dist_add_right _ _ ((S.surf.map f).cls Y), sub_add_cancel, nearSum, ← nearDegrees_add u]
  refine max_le ((dist_add_add_le ..).trans (by linarith [a.1, c.1])) (le_of_sq_le_sq ?_ e.le)
  rw [dist_zero_right, Prod.snd_add, ← real_inner_self_eq_norm_sq, real_inner_add_add_self]
  linarith [a.2.2.2, b.2.2.2, c.2.2.2]

theorem fine_dist (e : 0 < ε) : ∀ᶠ z in fine, ∀ ⦃X X' Y β β'⦄, Q.Typed s X U z.2.1 z.2.2 z.1 → Q.Typed s X' U z.2.1 z.2.2 z.1 →
    Q.Typed s Y Uᶜ z.2.1 z.2.2 z.1 → dist ((S.surf.map f).cls X) β ≤ z.1 → dist ((S.surf.map f).cls X') β' ≤ z.1 → dist β β' ≤ ε := by
  have m : 0 < ε / 4 := by positivity
  filter_upwards [Q.fine_add s0 u m, Near.eventually_le m] with z h l X X' Y β β' x x' y b b'
  have := (dist_triangle_right ..).trans (add_le_add (h x y) (h x' y))
  linarith [dist_triangle4 β ((S.surf.map f).cls X) ((S.surf.map f).cls X') β', dist_comm β ((S.surf.map f).cls X)]

end

namespace IsNear
variable (h : Q.IsNear s U ν) (s0 : 0 < s.1 ∧ 0 < s.2) (u : MeasurableSet U)
include h s0 u

theorem unique (h' : Q.IsNear s U ν') : ν = ν' := eq_of_forall_dist_le fun _ e =>
  let ⟨_, k, ⟨_, _, x, y, d⟩, _, _, x', _, d'⟩ := ((Q.fine_dist s0 u e).and (h.fine.and h'.fine)).exists
  k x x' y d d'

theorem eventually_dist_le (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ a in atTop, ∀ᶠ p in late, ∀ X, Q.Typed s X U a p δ → dist ((S.surf.map f).cls X) ν ≤ ε := by
  filter_upwards [eventually_curry_iff.1 ((Q.fine_dist s0 u e).and h.fine), self_mem_nhdsWithin] with δ k (d : 0 < δ)
  exact (eventually_curry_iff.1 k).mono fun _ k => k.mono fun _ ⟨k, _, _, x', y, l⟩ _ x => k x x' y (by simpa using d.le) l

theorem gram (h' : Q.IsNear s U' ν') (u' : MeasurableSet U') (e : 0 < ε) :
    dist ν.1 (nearDegrees s U) ≤ ε ∧ |⟪ν.2, ν'.2⟫ - s.1 * s.2 * (volume.real (U ∩ U') - volume.real U * volume.real U')| ≤ ε := by
  refine IsClosed.closure_subset (s := {q : (S.surf.map f).SystemClass₂ × (S.surf.map f).SystemClass₂ | dist q.1.1 _ ≤ ε ∧ |⟪q.1.2, q.2.2⟫ - _| ≤ ε}) (a := (ν, ν'))
    ((isClosed_le (by fun_prop) continuous_const).and (isClosed_le (by fun_prop) continuous_const)) (Metric.mem_closure_iff.2 fun δ d => ?_)
  obtain ⟨_, ⟨k, l⟩, ⟨_, _, x, y, a⟩, _, _, x', y', b⟩ := (((Q.fine_gram s0 u u' e).and (Near.eventually_le (half_pos d))).and (h.fine.and h'.fine)).exists
  exact ⟨(_, _), k x y x' y', by rw [dist_comm]; exact (max_le a b).trans_lt (by linarith)⟩

theorem fst : ν.1 = nearDegrees s U := eq_of_forall_dist_le fun _ e => (h.gram s0 u h u e).1

protected theorem inner (h' : Q.IsNear s U' ν') (u' : MeasurableSet U') : ⟪ν.2, ν'.2⟫ = s.1 * s.2 * (volume.real (U ∩ U') - volume.real U * volume.real U') :=
  eq_of_forall_dist_le fun _ e => (h.gram s0 u h' u' e).2

protected theorem compl : Q.IsNear s Uᶜ (nearSum s - ν) := fun ε e => by
  obtain ⟨δ, k⟩ := (eventually_curry_iff.1 (((Q.fine_add s0 u (half_pos e)).and (Near.eventually_le (half_pos e))).and h.fine)).exists
  filter_upwards [eventually_curry_iff.1 k, eventually_ge_atTop 0] with a k a0
  refine k.mono fun p ⟨⟨k, l⟩, X, Y, x, y, d⟩ => ⟨Y, X, y.mono s0 a0 (by linarith), (compl_compl U).symm ▸ x.mono s0 a0 (by linarith), ?_⟩
  have := (dist_triangle_left ..).trans (add_le_add d (k x y))
  rw [dist_eq_norm] at this ⊢
  rw [sub_sub_eq_add_sub, add_comm, ← sub_sub_eq_add_sub]; linarith

end IsNear
end RankTwoForms.Points.Quadrics
