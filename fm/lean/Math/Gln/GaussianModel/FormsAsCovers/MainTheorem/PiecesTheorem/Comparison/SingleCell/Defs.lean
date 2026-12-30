import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.RoundAgreement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Rank.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda Prime.Hulls
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat steady_mem)
open Prime.Strong (Shuts)
open Matrix (replicateCol blockDiagonal')
open scoped Matrix
open Prime.Strong (splits_top)
open Summit.Generic (Scale)
variable {P F Ω' ι : Type} [OpField F] [OpField Ω'] [Divisors P] [Fintype ι] [DecidableEq ι] {d n : ℕ} [NeZero d] [NeZero n] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {a b o : Deg H} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω'} (Γ : Plane S φ T.reserved) {B : Prime.Ground} {A : B.Tame tripleUltrafilter} (N : Sites T A)
  {𝓢 : Subring (Up Γ.E)} (loc : 𝓢 →+* N.splits.ring) (A' : B.Tame tripleUltrafilter) (cell : Bool → B.Cell tripleUltrafilter)

def Finally (𝒰 : Ultrafilter ℕ) (p : ℕ → ℕ → ℝ → ℝ → Prop) : Prop :=
  ∀ᶠ m : ℕ in 𝒰, ∀ᶠ n in atTop, ∀ u ∈ Set.Icc ((m + 1 : ℕ) / 2 : ℝ) (m + 1 : ℕ), ∀ᶠ v in atTop, p m n u v

variable (o) in
def TiedOnGerms (cell : B.Cell tripleUltrafilter) (D : Scale ℕ (Y.all.rich H)) (g z z' : Deg H) (Θ : ℕ → ℕ → Transport.Test H) (cost cost' : ℝ) : Prop :=
  ∀ ⦃E : Y.Sheaf H⦄ ⦃L : Flat fun _ => E.M⦄ ⦃a : Deg H⦄ ⦃k : Deg H → ℕ⦄
  ⦃R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)⦄ ⦃x : Fin (k a) → Op A.L⦄ (germ : Sites.Germ Γ R x), E.IsTidy (CategoryTheory.CategoryStruct.id E.M) →
    ∃ U₀ : Set Site, U₀.Countable ∧ ∀ V ⊇ U₀, ∀ (count : V.Countable) {J₀ M} {C : Prime.Strong.Chart ((Sites.inner R).acts N.splits J₀) N.splits.ring.subtype M} {Z w},
      Gives C loc germ V Z w → 0 < w → ∀ {b : Deg H} {y I η}, IsInside (b - a) → Lat.Divides Y y g (d • g.1) → 0 ≤ I →
      (∀ e ≤ roundingFlawIndex d (twistCount d), w * genericSpanFlaw (Sites.inner R) V x y g (b + e • g) ≤ I) → cost * I < η →
      ∀ {K : ℕ → Type} [∀ m, OpField (K m)] [∀ m, Algebra ℚ (K m)] (ρ : ∀ m, Prime.Strong.Rep (K m) N.splits.ring) {W : ∀ m, _}
        (chart : ∀ m, Prime.Strong.Chart ((Sites.inner R).acts N.splits J₀) (ρ m).ψ (W m)),
        (∀ m, (chart m).IsFull ∧ (ρ m).bot = ⊥ ∧ (ρ m).top = ⊤ ∧ ∃ θ : _ →+* K m, (ρ m).ψ = θ.comp (N.splits.loc cell m)) → ∀ {v : ℕ → ℝ},
        (D.HasValues (R := fun m => (K m)ᵐᵒᵖ) η (fun m => ((C.special N.splits.matrices (ρ m) (chart m) Z).mod ⊥).twist b) v) →
        ∀ ⦃J : Site ↪ Site⦄, .range J ⊆ Vᶜ → ∃ (near : _) (Z : _) (ρ : _) (Q : Subquotient L (J.trans T.free) near), Q.N = germ.span count ∧ Q.K = T.generic ⊥ ∧ Q.IsTrue a o T Z ρ ∧
          ∀ ε > 0, ∃ ω, Tendsto ω (nhdsWithin 0 (.Ioi 0)) (nhds 0) ∧ Finally D.𝒰 fun m n u p => ∀ c : NNReal, c = (p * u)⁻¹ →
            ∃ R : Summit.Strong.Rounded Y (g + FibreRefinement.twists 0 z z' (u, u + p, u)) (cost' * η / w) ω, Mirrors R c (part Q.upper) (part Q.lower) (b + o) ∧
              |w * (p * u * Θ m n R.chi) - v m| ≤ Scale.slack d * η + ε

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
