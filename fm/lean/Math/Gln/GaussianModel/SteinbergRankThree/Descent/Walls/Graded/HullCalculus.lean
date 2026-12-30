import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.PositiveWidthHull
import Gln.GaussianModel.RankTwo.BaseChange.Slopes.Absorption

noncomputable section
namespace SteinbergRankThree.Descent.Graded
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties RankTwoForms Pieces Filter Topology

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {X Y M : Sys (Fun k)} {N A B : (Fun k).Sub Unit} {a c w Λ : ℝ}

theorem hull_le_hull_mul (x : X.Over S.V.const S.V.field) (y : Y.Over S.V.const S.V.field) (p : 0 < a) (l : 0 ≤ Λ) :
    S.V.hull X (fun _ => a) Λ ≤ S.V.hull (X * Y) (fun _ => a) Λ := by
  obtain ⟨W, w⟩ := S.V.family.exists_box (a := fun _ => a) fun _ => p.le
  have o := w.even.over.mul (Variety.modest x).over
  have h := hullOver_le_mul (s := .univ) o (Variety.modest y).over l
  rw [hullOver_univ o l, hullOver_univ (o.mul (Variety.modest y).over) l, mul_assoc] at h
  rwa [← S.V.hullAt_family, ← S.V.hullAt_family, (Variety.modest x).hullAt_eq w (fun _ => p) l, (Variety.modest (x.mul y)).hullAt_eq w (fun _ => p) l]

theorem wide_le_add (n : S.V.const N) (f : S.V.field A) (g : S.V.field B) (u : 0 < exc N A) (v : 0 < exc N B) (m : M.Over S.V.const S.V.field)
    (p : 0 < a) (l : 0 ≤ Λ) : wide S (sys N A * M) a Λ ≤ wide S (sys N B * M) a Λ + Λ * (exc (N ⊓ B) A * M.rank) := by
  have o (j) : S.V.family.Over fun _ => sys N (bif j then A else B) * M :=
    (Variety.modest ((Sys.over_sys.2 (by cases j; exacts [⟨n, g, v⟩, ⟨n, f, u⟩])).mul m)).over
  obtain ⟨T, κ, t, h⟩ := exists_isPad o fun _ => p
  have lim j := (tendsto_hullIn (t.box.even.over.mul (o j)) t.unit_pos l).trans_eq (congrArg _ (((h j).2 Λ l).trans (S.V.hullAt_family ..)))
  refine le_of_tendsto_of_tendsto (Tendsto.const_mul _ (lim true)) ((Tendsto.const_mul _ (lim false)).add_const _) (t.box.even.over.mono fun i o => ?_)
  replace o : (T i).Over S.V.const S.V.field := o
  have := t.unit_pos i; have := o.pos; have := m.pos
  simp only [Pi.mul_apply, Bool.cond_true, Bool.cond_false, mul_left_comm (T i), Sys.hull_eq_div, Sys.rank_mul, Sys.rank_sys, Varieties.const, Variety.family_term]
  grw [Sys.mul_le_add_inf n (o.mul m).1 (by positivity) A B]
  rw [Sys.rank_mul]; apply le_of_eq; field_simp

theorem eventually_le_wide {T κ} (s : Spare S.V T κ fun _ => a) (t : S.V.family.Over T) (x : X.Over S.V.const S.V.field) (p : 0 < a) (l : 0 ≤ Λ)
    (z : 0 ≤ w) (h : w + c < S.V.hull X (fun _ => a) Λ) : ∀ᶠ n in hyperfilter ℕ, ∀ Y : Sys _, Y.IsSub S.V.const (T n * X) →
      (T n * X).size - Y.size ≤ c * κ n * (T n * X).rank → w * (T n * X).rank ≤ wide S Y a Λ := by
  by_contra bad
  simp only [← Ultrafilter.eventually_not, not_forall, exists_prop, not_le] at bad
  obtain ⟨Y, y⟩ := Filter.skolem.1 bad
  have o : ∀ᶠ n in hyperfilter ℕ, (T n * X).Over S.V.const S.V.field := t.mono fun _ t => Sys.Over.mul t x
  obtain ⟨σ, m, lim⟩ := (isCompact_Icc (a := 0) (b := 1)).ultrafilter_le_nhds' ((hyperfilter ℕ).map fun n => (Y n).rank / (T n * X).rank) <|
    (y.and o).mono fun n ⟨y, o⟩ => ⟨div_nonneg (Sys.rank_nonneg _) o.pos.le, (div_le_one o.pos).2 y.1.rank_le⟩
  replace lim : Tendsto (fun n => (Y n).rank / (T n * X).rank) (hyperfilter ℕ) (𝓝 σ) := lim
  have key := s.le x l (y.mono fun _ y => ⟨y.1, y.2.1⟩) lim
  obtain rfl | pos := m.1.eq_or_lt
  · linarith
  have v : S.V.family.Over Y := by
    filter_upwards [y, o, lim.eventually_const_lt pos] with n y o p using y.1.over o ((div_pos_iff_of_pos_right o.pos).1 p)
  grw [hull_le_hullAt v (fun _ => p) l, le_of_tendsto (lim.mul (RankTwoForms.Slopes.tendsto_hullAt S.V v (fun _ => p) l)) (b := w)] at key
  · linarith
  filter_upwards [y, o] with n y o
  rw [div_mul_eq_mul_div, div_le_iff₀ o.pos]; exact y.2.2.le

end SteinbergRankThree.Descent.Graded
