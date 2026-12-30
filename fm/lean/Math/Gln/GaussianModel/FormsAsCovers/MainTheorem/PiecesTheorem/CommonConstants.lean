import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AmalgamationClosure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Constants.SimultaneousExchange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.TameSequence

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Near Near.Second CategoryTheory
open Products.Lat (Stage)

variable {P ι K : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [OpField K] [Algebra ℚ K]

variable (X) in
structure Upon (e : X.k →ₒ K) where
  F : Type
  [field : OpField F]
  [consts : Consts K F]
  [points : HasPoints K F]
  change : Change X.k X.F K F
  eq : change.j = e

attribute [instance] Upon.field Upon.consts Upon.points

abbrev Upon.base {e : X.k →ₒ K} (Z : Upon X e) : X.Over := ⟨K, Z.F, Z.change⟩

theorem exists_double_upon (big : X.IsBig H) (j : Y.C →ₒ K) {e} (eq : j.comp Y.full.change.j = e) (n₀) (E : Y.Sheaf H) :
    ∃ (D : Double n₀ E) (Z : Upon X e), D.Y' = Z.base.flat := by
  obtain ⟨M, f, ext, t⟩ := Products.exists_tidy E
  have tidy : Tidy M := ⟨t.steady, t.thick, E.regular.of_iso f t.iso⟩
  obtain ⟨⟨A⟩, first, -⟩ := And.intro tidy.shown (Products.Extends.exists_copy (n₀ := n₀) ext t.iso)
  obtain ⟨G, _, _, _, c, rfl⟩ := exists_change Y.Fn j
  let W : X.Over := ⟨K, G, Y.full.change.trans c⟩
  obtain ⟨C, q⟩ := EvenSiteBaseChange.exists_conversion (Y := Y) ⟨W, c.trans ((Change.ultra _ _ late).trans (.ultra _ _ late)), fun _ => rfl,
    (twice K).toRingHom.comp c.j.toRingHom, fun a => (congrArg (twice K) (map_ev c.j a)).trans (map_ev ..), fun o => (twice K).lies_iff.2 (c.j.lies_iff.2 o)⟩ big c.j.toRingHom (twice K) rfl
  exact ⟨double C A tidy c.j.lies_iff.2 t first, ⟨G, W.change, eq⟩, q⟩

theorem exists_common {F : Products.Lat.Frame ι X H} (final : IsFinal X.k) (above : ∀ n, ∃ δ > (0 : ℝ), δ • H.1 ≤ F.deg 1 n) {J : Type} (E : J → Stage F) :
    ∃ (R : Type) (_ : OpField R) (e : X.k →ₒ R), ∀ {K : Type} [OpField K] [Algebra ℚ K] (j : R →ₒ K) (l),
      ∃ (Z : ι → Upon X (j.comp e)) (M : _) (tame : _), Nonempty (Products.Lat.Copy (E l) ⟨(Z · |>.base.flat), (E l).unit, M, (E l).pos, tame⟩) := by
  obtain ⟨R, _, e, h⟩ := final fun p : J × ι => ((E p.1).Y p.2).full.change.j
  refine ⟨R, ‹_›, e, fun j l => ?_⟩
  replace h n : ∃ f : ((E l).Y n).C →ₒ R, ∀ a, f (((E l).Y n).full.change.j a) = e a := h (l, n)
  generalize E l = E at h
  choose f eq using h
  choose D Z same using fun n => exists_double_upon F.big (j.comp (f n)) (e := j.comp e) (OpHom.ext fun a => congrArg j (eq n a)) F.n₀ (sheafAt E n)
  refine ⟨Z, ?_⟩
  suffices ∀ Y, (D · |>.Y') = Y → ∃ M tame, Nonempty (Products.Lat.Copy E ⟨Y, E.unit, M, E.pos, tame⟩) from this _ (funext same)
  rintro _ rfl
  exact ⟨_, isTame_double E D above, ⟨stageCopy (fun _ => ⟨𝟙 _, 𝟙 _, fun _ _ => rfl⟩) _⟩⟩

end FormsAsCovers.Summit.Prime
