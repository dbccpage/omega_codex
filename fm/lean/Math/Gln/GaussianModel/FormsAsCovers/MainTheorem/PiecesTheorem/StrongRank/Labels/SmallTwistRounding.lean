import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.DyadicRates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.AmpleSemistability

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Strong
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Filter Topology Transport Products Products.Generic
open Products.Rough (ex ex_mono ex_map_le ex_triangle ex_of_le)
open Products.Rough.Remote (Agrees)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P ι : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {S : Products.Generic.Site W}
  {ν : ι → Deg H} {κ δ : ℝ}

theorem eventually_tiny (pos : S.g.Pos) (slow : S.g .slow = 1) (tiny : F.Tiny ν) (cv : ∀ n, Cvx (ν n).1 ∧ 0 ≤ (ν n).1) (κ0 : 0 < κ) (δ0 : 0 < δ) (μ : ℝ) :
    ∀ᶠ n in F.𝒰, ∀ᶠ i in atTop, ∀ ⦃Q π⦄ ⦃Z : GradedSubmodules (W.M n)⦄ ⦃x y b⦄, F.deg (S.far i) n + ν n = b → Rough.IsTame (F.deg 1 n) κ (μ * W.unit n) Q → 0 ≤ y →
      Agrees (π : W.M n ⟶ Frame.rowsOf Q) (F.deg (S.far i) n) (Z.1 _) x → ex ⊤ (Z.1 (F.deg (S.far i) n)) ≤ ex ⊤ (Z.1 b) + y → Agrees π b (Z.1 b) (x + 2 * (y + δ * S.unit n i)) := by
  obtain ⟨θ, θ0, loss⟩ := (eventually_mem_nhdsWithin.and (eventually_lossAt S κ0 δ0 μ)).exists
  filter_upwards [tiny θ θ0, Products.Generic.Site.coker_le (z := fun _ => 1) S slow pos tiny (cv · |>.1) (fun n => (W.Y n).all.one (cv n).2) (fun _ => isUnit_one) (fun _ _ => add_comm ..) δ0] with n dom onto
  filter_upwards [onto]; rintro i onto Q π Z x y _ rfl tame y0 agrees le
  refine agrees_near (s := (W.Y n).all.of (ν n) 1) agrees (le_add_of_nonneg_of_le y0 (loss tame dom ⟨_, 1, (W.Y n).all.one (cv n).2, isUnit_one, rfl⟩ (Tests.Filtration.of_mem ..) i))
    (le_add_of_nonneg_of_le y0 onto) ?_
  have keeps : (Z.1 _).map ((W.M n).act (F.deg (S.far i) n) (F.deg (S.far i) n + ν n) ((W.Y n).all.of (ν n) 1)).hom ≤ Z.1 _ :=
    Submodule.map_le_iff_le_comap.2 fun _ m => GradedSubmodules.act_mem Z m ..
  change ex ⊤ ((W.M n).act (F.deg (S.far i) n) (F.deg (S.far i) n + ν n) ((W.Y n).all.of (ν n) 1)).hom.range ≤ _ at onto
  generalize ((W.M n).act (F.deg (S.far i) n) (F.deg (S.far i) n + ν n) ((W.Y n).all.of (ν n) 1)).hom = f at keeps onto
  have := ex_map_le f ⊤ (Z.1 _); rw [Submodule.map_top] at this
  linarith only [this, onto, le, ex_triangle ⊤ f.range ((Z.1 _).map f), ex_of_le keeps, ex_of_le (le_top (a := (Z.1 _).map f)), ex_of_le (le_top (a := Z.1 (F.deg (S.far i) n + ν n)))]

theorem eventually_same {T : ℕ → W.Sub} (family : IsFamily S.L S.g T) (slow : S.g .slow = 1) (tiny : F.Tiny ν) (pos : 0 < δ) : ∀ᶠ n in F.𝒰, ∀ᶠ i in atTop,
    xs ⊤ (S.space T n i) ≤ xs ⊤ ((T (2 ^ i) n).1 (F.deg (S.far i) n + ν n)) + δ * S.unit n i := by
  have top := IsFamily.const (W := W) (L := S.L) (.top family.3.pos)
  filter_upwards [S.length_near slow top family tiny (fun _ _ => add_comm ..) (half_pos pos), S.length top family slow (half_pos pos)] with n x y
  filter_upwards [x, y] with i x y
  linarith! only [(abs_le.1 x).1, (abs_le.1 y).2]

theorem agrees_gap {Y : X.Over} {M : Y.Mod H} [Rough.HasLengths M] {Q : Y.Cx H} {p : M ⟶ Frame.rowsOf Q} {a U V x} (h : Agrees p a U δ) (le : ex V U + ex U V ≤ x) : Agrees p a V (δ + x) := by
  have := Rough.ex_nonneg U V; have := Rough.ex_nonneg V U
  exact ⟨by linarith [h.1], by linarith [h.2, ex_triangle V U (p.app a).hom.ker], by linarith [h.3, ex_triangle (p.app a).hom.ker U V]⟩

end FormsAsCovers.Summit.Strong
