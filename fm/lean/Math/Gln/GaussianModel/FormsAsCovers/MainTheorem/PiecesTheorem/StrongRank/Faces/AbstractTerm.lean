import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.AbstractValues

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open Filter GaussianFoundations.Laurent
local notation "Cvx" => Grand.Limit.IsConvex
variable {P ι : Type} [Grand.Limit.Divisors P] {d N : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F}
  (ground : Option (Fin 2) → Summit.Generic.Test (X.self.all.axes H) → Prop) (θ : Option (Fin 2) → ℝ → Deg H → ℕ → ℕ → (Deg H → ℝ) → ℝ)

def Term.RegularPieceModule.AdaptedRay.TermValueCondition {K : Type} [OpField K] {Y : X.Over} [Grand.Variety.Consts Y.C K] [Grand.Variety.Serves Y.C K] {𝕊 : Yoneda.Exchange Y.C K} {T : Yoneda.NearSectionPair H 𝕊} {B : Ground}
    {A : B.Tame tripleUltrafilter} {Z : Yoneda.Sites T A} {M : Y.Mod H} {U : Products.GradedSubmodules M} {ω o h s} {V : Term.Piece Z U ω o h s} {j} {Λ : Term.RegularPieceModule V j} (aim : Λ.AdaptedRay N) (c : B.Cell tripleUltrafilter)
    (u v : Deg H) : Prop := ∃ A', ∀ ⦃k t⦄ ⦃o g : Deg H⦄ ⦃l⦄ ⦃τ : ℕ → ℕ → Transport.Test H⦄, ground k t → Transport.IsAmple (Y.all.rich H) g → (∃ δ > (0 : ℝ), δ • H.1 ≤ g.1) →
  0 < X.vol g → 0 < l → (∀ (b : ℕ) e, Cvx (e - g).1 → ∀ {R : Type} [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] {E : (Y.all.axes H).Mod R},
    (Summit.Generic.kind Y aim.Θ.z (b • aim.Θ.W)).Has e E → |t.shifted Y o E| ≤ l * Transport.size e E) → (∀ m j χ, τ m j χ = θ k l o m j χ) →
  aim.IsLent A' c u v g aim.Θ.β N (t.shifted Y o) l τ

def Interior.View.HasAdaptedRay {𝒬 : Term.Query E} {x : 𝒬.Spot} {n} (V : View x.own n) (Θ : Strong.Ray X.self H N) (c : V.B.Cell tripleUltrafilter) (p : Products.Lat.Point) (α β : ℕ) : Prop :=
  ∃ (o o' u v h : Deg H) (σ : ℝ) (M : (E.Y n).Mod H) (U : Products.GradedSubmodules M) (ω : Term.Windows) (s : ℕ) (𝓥 : Term.Piece V.Z U ω o' h s) (j : _) (Λ : Term.RegularPieceModule 𝓥 j) (aim : Λ.AdaptedRay N),
    aim.Θ = Θ ∧ V.HasCorner o u v α β σ ∧ o + F.deg p n = o' ∧ aim.TermValueCondition ground θ c u v ∧ (∃ f : Λ.E.M ⟶ V.M, ∀ a, Function.Surjective (f.app a)) ∧
      ∀ {σ} (J : Face o' (V.odd.ker σ) V.Z), Cvx σ.e.1 → ∀ {u y}, (Λ.inner.allPoles V.Z.splits).Mem u y → (J.inner.allPoles V.Z.splits).Mem u y

end FormsAsCovers.Summit.Prime
