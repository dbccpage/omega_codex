import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Theorems
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Ideals

namespace QuaternionForms.Global
open GaussianFoundations.Laurent Set Filter MeasureTheory
variable {L : Type} [CField L] {Z : GaussianFoundations.Flow} {α : Translations L Z} {κ : Measure Z}

theorem Ideals.mem_periodic (Γ : Ideals α) (P) (z : RankType (Entire L)) (h : ∀ f ∈ Γ.I P, z.rank ((Var.id L).pair (.id L) f) = 0) :
    z ∈ α.periodic (tsupport P) := by
  obtain ⟨E, _, x, rfl⟩ := z.exists_eq_type
  let y : Var (x.comp (entire L).ofConst) := ⟨x, fun _ => rfl⟩
  by_contra n
  obtain ⟨f, m, e⟩ := Γ.exists_ne_zero (x := y) (y := y) (P := P) fun σ m e => n ⟨σ, m, fun a => by
    simpa [sub_eq_zero, y] using (congrArg (·.hom a) e).symm⟩
  exact e ((Var.map_pair x y y f (x := .id L) (y := .id L) (fun _ => rfl) fun _ => rfl).symm.trans (by simpa using h f m))

theorem Rules.crossing (R : Rules α κ) {B₀ B₁ C₀ C₁ : Profile Z} : B₀ ⋐ B₁ → C₀ ⋐ C₁ → Disjoint (tsupport B₁) (tsupport C₁) →
    ∃ B ∈ Icc B₀ B₁, ∃ C ∈ Icc C₀ C₁,
      (∀ w, ∀ P ∈ ({B, C} : Set _), ∃ u : ℕ → Poly (Entire L), (∀ l n, (u l n : L) ∈ R.T.tame) ∧ .span _ (range u) = R.T.lat P w) ∧
      (∀ᶠ w in atTop, R.T.colength w (R.T.lat B w ⊔ R.T.lat C w) ≤ ∫⁻ σ, .ofReal (B.adj.conv C σ) ∂κ) ∧
      ∀ b : Entire L, (b : L) ∈ R.T.tame → (∀ z ∈ α.periodic (tsupport (B.adj.conv C)), z.rank b < 1) →
        ∀ r < ∫⁻ σ, .ofReal (B.adj.conv C σ) ∂κ, ∃ n, ∀ c, IsPow b n c → c ⫫ R.T.frame → c ⫫ R.T.swap • R.T.frame →
          ∀ᶠ w in atTop, r < R.T.colength w (R.T.lat B w ⊔ R.T.lat C w ⊔ .span _ ((Finsupp.single · c) '' Iio w)) :=
  R.crossing_of R.ideals.mem_periodic

end QuaternionForms.Global
