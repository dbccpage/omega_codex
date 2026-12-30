import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.StableLatticeOnModel
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.ComparisonMap

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry CategoryTheory UnitarySimilitudeShimura PadicHodge

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.SimpleWeightsOverQp

variable {p : ℕ} [Fact p.Prime]

theorem of_alpha
    (weights : ∀ {d N : ℕ} {Y : Scheme.{0}} {f : Y ⟶ Spec (.of ℤ_[p])}, IsModel d N f → ∀ k i : ℕ,
      HasWeights (Finset.Ico (-i : ℤ) k) (PeriodSheafCohomology f k i))
    (inj : ∀ {d N : ℕ} {Y : Scheme.{0}} {f : Y ⟶ Spec (.of ℤ_[p])}, IsModel d N f → ∀ (k i : ℕ) {r : ℕ}
      (x : Fin r → EtaleCohomologyTheory.IntegralAdicCohomology p (bc f (φp p)) i), LinearIndependent ℤ_[p] x →
      ∃ e : ℕ, ∀ (n : ℕ) (b : Fin r → Ainf p), ∑ l, b l • alpha f k i n ((x l).1 n) = 0 → ∀ l, (p : Ainf p) ^ e * b l ∈ (AinfSetting p).J k n)
    {X : Scheme.{0}} {f : X ⟶ Spec (.of ℚ_[p])} {d : ℕ} (h : IsVariety d f) (i : ℕ) :
    ∃ (r : ℕ) (ρ : PadicHodge.Γ p →* Matrix (Fin r) (Fin r) ℤ_[p])
      (b : Module.Basis (Fin r) ℚ_[p] ((EtaleCohomologyTheory.W p).H (bc f (algebraMap ℚ_[p] (PadicAlgCl p))) i)), Continuous ρ ∧
      (∀ g : PadicHodge.Γ p, LinearMap.toMatrix b b ((EtaleCohomologyTheory.W p).pull (galMap f (algebraMap ℚ_[p] (PadicAlgCl p)) (g : PadicAlgCl p →+* PadicAlgCl p)) i) =
        (ρ g).map (algebraMap ℤ_[p] ℚ_[p])) ∧
      ∀ k : ℕ, HasWeights (Finset.Ico (-i : ℤ) k) ((AinfSetting p).lat ρ k) :=
  of_model (P := fun ρ => ∀ k : ℕ, HasWeights (Finset.Ico (-i : ℤ) k) ((AinfSetting p).lat ρ k)) h i fun {_ _ _ f₀} model ρ x li hx k =>
    hasWeights_lat (weights model k i) (fun g : PadicHodge.Γ p => galMap f₀ (φp p) (g : Qp p →+* Qp p)) ρ k x hx
      (alpha f₀ k i) (alpha_add f₀ k i) (alpha_smul f₀ k i) (alpha_act f₀ k i) (fun n _ ha => smul_eq_zero_of_mem f₀ k i n ha)
      (inj model k i x li)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.SimpleWeightsOverQp
