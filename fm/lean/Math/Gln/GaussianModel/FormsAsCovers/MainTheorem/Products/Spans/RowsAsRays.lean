import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.RowsFromHeart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.RowSumsKoszul
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.FlandersKernel

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory RamanujanBound RamanujanBound.Slicing Grand.Limit Products.Lat Products.Lat.Stage Topology Real Products.Union FormsAsCovers.Hall.Angles
open Filter hiding principal map comap
open HeartRankSequence.Space (Wide)
open Order.Ideal (principal principal_le_iff)
variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {x : F.Axis} {g e : Point} {u : ℚ≥0} {β : ℝ}

structure RowRelationData (W : Stage F) (x : F.Axis) where
  K : ℝ
  c : ℚ≥0
  low : Point
  rel : W.Sub
  Op (n : ι) : ∀ ⦃s : Deg H⦄, Shifted (W.M n) s → Prop
  central (n : ι) (s : Deg H) (z : Subring.center ((W.Y n).all.Alg H)) : Op n (.central _ s z)
  tame {g : Point} : (∀ i, low i < g i) → rel.IsTame g
  deg : ι → ℚ →+ Deg H
  deg_eq (n : ι) (t : ℚ≥0) : deg n (c * t) = F.deg (x.i.by t) n
  spanning (n : ι) {t : ℚ≥0} : 0 < t → Spanning ((W.Y n).all.deg H) (deg n) (c * t) fun j => (W.Y n).all.cen (F.deg (x.i.by t) n) ((W.vertex x t j).1 n)

structure RowRelationData.Place (p : RowRelationData W x) (g : Point) where
  a : ι → Deg H
  near : F.Near g a
  high (n : ι) : IsConvex (a n - F.deg p.low n).1
  has (i : Dir) : p.low i < g i

structure Scene (p : RowRelationData W x) (u : ℚ≥0) (β : ℝ) where
  Z : W.Sub
  (ε ν : ι → ℝ)
  null : F.Null ε
  pos (n : ι) : 0 < ν n
  S (n : ι) : Sight d (W.Y n).C p.K (ε n) (ν n)
  drops (n : ι) : Drops (S n).τ p.K (p.c * u) β
  view (n : ι) : View (S n) (Z n) (p.Op n) (p.deg n) {a | IsConvex (a - F.deg p.low n).1} ((Subring.center _).comap (W.Y n).all.value)
  le : p.rel ≤ Z
  near {g : Point} (a : p.Place g) : F.Null (term a.a Z p.rel)

variable {p : RowRelationData W x}

namespace RowRelationData.Place
theorem pos (a : p.Place g) : g.Pos := fun i => (a.has i).pos
abbrev of (h : ∀ i, p.low i < g i) : p.Place g := ⟨F.deg g, F.near_deg g, fun n => by simpa using F.convex_sub (s := 1) (t := 1) (fun i => by simpa using (h i).le) n, h⟩
abbrev plus (a : p.Place g) {δ} (h : F.Near e (a.a + δ)) (c : ∀ n, IsConvex (δ n).1) (l : g ≤ e) : p.Place e :=
  ⟨a.a + δ, h, fun n => by rw [Pi.add_apply, add_sub_right_comm]; exact Divisors.add_mem (a.high n) (c n), fun i => (a.has i).trans_le (l i)⟩
abbrev add (a : p.Place g) (e : Point) : p.Place (g + e) := a.plus (a.near.near_add (F.near_deg e)) (F.convex_deg e) le_self_add
abbrev row (a : p.Place g) (n : ι) : {a : Deg H | IsConvex (a - F.deg p.low n).1} := ⟨a.a n, a.high n⟩
end RowRelationData.Place

theorem toReal_elength_quotient {K V : Type} [GaussianFoundations.Laurent.OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] (A : Submodule Kᵐᵒᵖ V) : (elen (ModuleCat.of Kᵐᵒᵖ (V ⧸ A))).toReal = xs ⊤ A := by
  simpa using! relLength_map_left A.mkQ ⊤ ⊥

namespace Scene
variable (S : Scene p u β)

abbrev rowRankSequence : HeartRankSequence ι :=
  { 𝒰 := F.𝒰, c := p.c, u, β, k n := (W.Y n).C, ε := S.ε, ν := S.ν, unit n := W.unit n / S.ν n, null := S.null, pos n := ⟨S.pos n, div_pos (W.pos n) (S.pos n)⟩, S := S.S,
    drops := S.drops, Scalar t := W.Scalar (x.i.by t) }

def twist (a : p.Place g) (t : ℚ≥0) (n) := (S.view n).twist (a := a.row n) (b := (a.add (x.i.by t)).row n) (t := p.c * t) (congrArg _ (p.deg_eq n t))

theorem bounded (a : p.Place g) : S.rowRankSequence.Bounded fun n => (S.view n).ob (a.row n) := by
  obtain ⟨C, h⟩ := W.bounded (a.near.near_below a.pos)
  obtain ⟨C', h'⟩ := W.bounded ((a.add (x.i.by u)).near.near_below (a.pos.add _))
  have pos : 0 < sin β := S.rowRankSequence.sin_pos
  refine ⟨4 * (C + C') / sin β, ?_⟩
  filter_upwards [h, h', S.null.eventually_le_const (show 0 < sin β / 12 by positivity)] with n h h' small
  have main := (S.drops n).mass_le_rows (X := (S.view n).ob (a.row n))
    ((((S.view n).pure (a.row n)).add ((S.view n).pure ((a.add (x.i.by u)).row n))).mono (fun j => by rw [Stability.rk_iso _ (S.twist a u n)]) le_rfl)
  replace h := (div_le_iff₀ (W.pos n)).1 ((term_eq ..).ge.trans (h ⊤ S.Z)); replace h' := (div_le_iff₀ (W.pos n)).1 ((term_eq ..).ge.trans (h' ⊤ S.Z))
  rw [toReal_elength_quotient, toReal_elength_quotient, ← Stability.mass_iso _ (S.twist a u n)] at main
  have := (S.S n).τ.mass_nonneg
  have := mul_le_mul_of_nonneg_left ((S.drops n).mass_twist (S.drops n).last ((S.view n).ob (a.row n))) pos.le
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  linear_combination 2 * main + 4 * div_le_div_of_nonneg_right (show xs ⊤ _ ≤ _ from h) (S.pos n).le + 4 * div_le_div_of_nonneg_right (show xs ⊤ _ ≤ _ from h') (S.pos n).le + this / 3 +
    4 * mul_le_mul_of_nonneg_right small (add_nonneg ((S.S n).τ.mass_nonneg ((S.view n).ob (a.row n))) ((S.S n).τ.mass_nonneg (((S.S n).s.T (p.c * u)).obj ((S.view n).ob (a.row n)))))

abbrev space (a : p.Place g) : S.rowRankSequence.Space := ⟨fun n => (GradedSubmodules.quot (S.Z n)).obj (a.a n), _, fun n => (S.view n).iso (a.row n), S.bounded a⟩

theorem natural (a : p.Place g) (t : ℚ≥0) (n) {z : Subring.center _} (m : z.1 ∈ (W.Y n).all.deg H (F.deg (x.i.by t) n)) :
    (GenericFibreTheory.Rational.toQuot _).map ((GradedSubmodules.quot (S.Z n)).act (a.a n) _ z) ≫ ((S.view n).iso ((a.add (x.i.by t)).row n) ≪≫ (S.S n).H.mapIso (S.twist a t n).symm).hom =
      ((S.view n).iso (a.row n)).hom ≫ (S.S n).H.map (((S.view n).times z (p.c * t)).app _) := by
  rw [Iso.trans_hom, reassoc_of% (S.view n).scalar_eq z (a.row n) ((a.add (x.i.by t)).row n), Functor.mapIso_hom, ← Functor.map_comp]
  exact _ ≫= congrArg _ ((Iso.comp_inv_eq _).2 ((S.view n).times_eq _ (by rwa [p.deg_eq])).symm)

abbrev ray (a : p.Place g) : Ray S.rowRankSequence where
  P := S.space a
  V t n := (GradedSubmodules.quot (S.Z n)).obj ((a.add (x.i.by t)).a n)
  iso t n := (S.view n).iso ((a.add (x.i.by t)).row n) ≪≫ (S.S n).H.mapIso (S.twist a t n).symm
  act t z n := (GradedSubmodules.quot (S.Z n)).act _ _ ((W.Y n).all.cen (F.deg (x.i.by t) n) (z.1 n))
  natural t _ n := ⟨_, S.natural a t n (Tests.Filtration.of_mem ..)⟩
  spans t δ pos := by
    obtain z | l := (S.rowRankSequence.mem t).1.eq_or_lt'
    · have e (n) : F.deg (x.i.by t) n = 0 := (p.deg_eq n t).symm.trans ((congrArg _ z).trans (map_zero _))
      refine ⟨1, fun _ => ⟨1, fun n => (W.Y n).all.one (by simp [e])⟩, fun n => ⟨_, fun _ => S.natural a t n (Tests.Filtration.of_mem ..), fun {Y _} q _ _ h => ?_⟩⟩
      have : Epi (((S.view n).times ((W.Y n).all.cen (F.deg (x.i.by t) n) 1) (p.c * t.1)).app Y) := by
        rw [e, show (W.Y n).all.cen (0 : Deg H) 1 = 1 from Subtype.ext Tests.Filtration.of_one, show (p.c * t.1 : ℚ) = 0 from z]; exact (S.view n).zero Y
      exact @Limits.zero_of_epi_comp _ _ _ _ _ _ _ _ this (h 0)
    obtain ⟨w, w0, small⟩ := exists_pos_rat_lt (div_pos pos (two_pos.trans_le (Regular.two_le_speed d p.K)))
    rw [lt_div_iff₀ (two_pos.trans_le (Regular.two_le_speed d p.K))] at small
    choose z mem h using fun n => (S.view n).spans l w0
    simp only [p.deg_eq] at mem
    refine ⟨_, fun i => ⟨fun n => ⟨_, (mem n i).2⟩, fun n => Tests.Filtration.value_mem (mem n i).1⟩, fun n => ⟨_, fun _ => S.natural a t n (Tests.Filtration.of_mem ..),
      fun q lo hi o => h n q (fun i => ?_) fun b m j k => ?_⟩⟩
    · rw [← o i]; congr 3; exact Subtype.ext (Tests.Filtration.of_value (mem n i).1).symm
    have speed := (S.drops n).speed; have := Regular.speed_nonneg d p.K
    obtain l | l := le_total b 0
    · exact speed.perp this (a := w) lo hi (by linarith) b ⟨m.1, l.trans w0.le⟩ j k
    · exact ((speed.up this l lo).shift (θ := -(π / 2)) j (by rify at k; nlinarith only [k, pi_pos, pos])).perp hi

end Scene
end FormsAsCovers.Summit.Products.Spans
