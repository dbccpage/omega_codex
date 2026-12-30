import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.BoxLabels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.StrongTestOfKernel

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety
open FormsAsCovers.Summit.Fibres.Finer.FibreRefinement (DensityRay faceCostConst)
open scoped Matrix
local notation "Cvx" => Grand.Limit.IsConvex
variable {P ι Ω : Type} [Grand.Limit.Divisors P] [OpField Ω] {d N : ℕ} [NeZero d] [NeZero N] {X : Summit.Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H}
  {W : Products.Lat.Stage F} {S : Products.Generic.Site W} {n : ι} {V : View S n} {g z z' b o : Deg H} {𝒱 : Ultrafilter ℕ} {θ : ℕ → ℕ → Transport.Test H} {c : ℝ} {ω : DensityRay X 𝒱 g z z' θ c}
  {α β : ℕ} (dyadic : ∀ i, ∃ a b : ℕ, ω.u i + ω.p i = (β + 1) * 2 ^ a ∧ ω.u i = (α + 1) * 2 ^ b)
include dyadic

theorem whole_of (i) : ∃ u v : ℕ, ω.u i + ω.p i = u ∧ ω.u i = v := let ⟨a, b, x, y⟩ := dyadic i; ⟨(β + 1) * 2 ^ a, (α + 1) * 2 ^ b, mod_cast x, mod_cast y⟩

theorem View.Labels.bracket {U} {J : Face o (M := V.M) U V.Z} {γ y δ η e t : ℝ} (labels : V.Labels J ω b γ y δ) {φ : V.K →ₒ Ω} {Γ : Yoneda.Plane V.E φ V.T.reserved}
    {Θ : Prime.Strong.Ray (W.Y n) H N} (ray : Fibres.Finer.FibreRefinement.IsPencilRay V.T Θ z z') (pencils : Γ.HasPencils) (fit : Fibres.Finer.FibreRefinement.AllFit o V.T) (start : Cvx o.1)
    {E : (W.Y n).Sheaf H} (taut : Model.Over.IsTaut E.M) (tidy : E.IsTidy (𝟙 E.M)) {L : Model.Over.Flat fun _ => E.M} {k : Deg H → ℕ}
    {R : ∀ a : Deg H, Cvx a.1 → V.Z.Row L (a + o) (k a)} {π : (Yoneda.Sites.inner R).Map J.inner} {f : E.M ⟶ V.M} (onto : ∀ a, Function.Surjective (f.app a))
    (mat : ∀ a p, ∃ Z, Yoneda.NearSectionPair.IsMatrix (f ≫ J.π) (R a p).1.1 (J.R a p).1.1 Z ∧
      (π.app a).map V.A.ι = ((J.R a p).U.map (emb _ (Yoneda.Up V.K)) * Z * (R a p).V.map (emb _ (Yoneda.Up V.K))).map V.Z.Φ) {A' : V.B.Tame tripleUltrafilter} {j : Op A'.L →+* Yoneda.Up Γ.E}
    (near : ∃ x, ω.Values j R b (fun a => (π.app a *ᵥ · = 0)) η x ∧ |t - ∑ r, Summit.Generic.twistWeights d (d + 2) r * x r| ≤ e) :
    |t - y| ≤ e + (3 * faceCostConst X * (c * max η γ) + δ) := by
  obtain ⟨⟨x, values, near⟩, _, slant, two⟩ := And.intro near ray.slant
  have : Products.Rough.HasLengths E.M := (⟨taut.isOver · |>.finite⟩)
  exact (abs_sub_le ..).trans (add_le_add near (labels (π := π.app) f values (le_max_left ..) (le_max_right ..)
    ⟨taut, pencils, ⟨V.Z.order⟩, fun b k => ((fit E L tidy).2 b k).1, start, (fit E L tidy).1, slant, two, ray.legs, ω.ray, α, β, dyadic⟩ onto mat))

end FormsAsCovers.Summit.Prime.Interior
