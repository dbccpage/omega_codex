import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.StableLattice
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.ProjectiveModel
import Gln.Reciprocity.AllWeights.RigidGeometry.EtaleCharts.SchemeTheoreticClosure

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry CategoryTheory UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.SimpleWeightsOverQp

variable {p : ℕ} [Fact p.Prime] {X : Scheme.{0}} {f : X ⟶ Spec (.of ℚ_[p])} {d : ℕ}

theorem exists_model (h : IsVariety d f) : ∃ (N : ℕ) (Y : Scheme.{0}) (f₀ : Y ⟶ Spec (.of ℤ_[p])) (j : X ⟶ Y),
    IsModel d N f₀ ∧ IsPullback j f f₀ (spectrumMap₂ (algebraMap ℤ_[p] ℚ_[p])) := by
  obtain ⟨N, Y, e, f₀, j, closed, base, square, smooth⟩ := exists_closure h
  exact ⟨N, Y, f₀, j, ⟨⟨e, closed, by rw [Functor.π_eq]; exact base⟩, smooth⟩, square⟩

theorem of_model {P : ∀ {r : ℕ}, (Gal(PadicAlgCl p/ℚ_[p]) → Matrix (Fin r) (Fin r) ℤ_[p]) → Prop} (h : IsVariety d f) (i : ℕ)
    (hP : ∀ {N r : ℕ} {Y : Scheme.{0}} {f₀ : Y ⟶ Spec (.of ℤ_[p])}, IsModel d N f₀ →
      ∀ (ρ : Gal(PadicAlgCl p/ℚ_[p]) → Matrix (Fin r) (Fin r) ℤ_[p]) (x : Fin r → EtaleCohomologyTheory.IntegralAdicCohomology p (bc f₀ (algebraMap ℤ_[p] (PadicAlgCl p))) i),
      LinearIndependent ℤ_[p] x → (∀ (g : Gal(PadicAlgCl p/ℚ_[p])) l,
        integralCohomologyPullback p (galMap f₀ (algebraMap ℤ_[p] (PadicAlgCl p)) (g : PadicAlgCl p →+* PadicAlgCl p)) i (x l) = ∑ c, ρ g c l • x c) → P ρ) :
    ∃ (r : ℕ) (ρ : Gal(PadicAlgCl p/ℚ_[p]) →* Matrix (Fin r) (Fin r) ℤ_[p])
      (b : Module.Basis (Fin r) ℚ_[p] ((EtaleCohomologyTheory.W p).H (bc f (algebraMap ℚ_[p] (PadicAlgCl p))) i)), Continuous ρ ∧
      (∀ g : Gal(PadicAlgCl p/ℚ_[p]),
        LinearMap.toMatrix b b ((EtaleCohomologyTheory.W p).pull (galMap f (algebraMap ℚ_[p] (PadicAlgCl p)) (g : PadicAlgCl p →+* PadicAlgCl p)) i) =
        (ρ g).map (algebraMap ℤ_[p] ℚ_[p])) ∧ P ρ := by
  obtain ⟨N, Y, f₀, j, model, square⟩ := exists_model h
  obtain ⟨r, ρ, b, x, cont, hb, li, hx⟩ :=
    exists_basis p h.sp square (IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (PadicAlgCl p)).symm i
  exact ⟨r, ρ, b, cont, hb, hP model ρ x li hx⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.SimpleWeightsOverQp
