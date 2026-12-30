import Gln.GaussianModel.FormsAsCovers.Period.Cover
import Gln.GaussianModel.FormsAsCovers.Period.RelativeHermite.Main
import Gln.GaussianModel.FormsAsCovers.Period.GenericModules.Main

namespace FormsAsCovers.Period

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers FormsAsCovers.Close LanglandsGroupTheory Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place DegOne)

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {Θ : Integers.Theta L} {Y₀ Z : Flow} {N : Cover Θ Z} {Λ : Labels N F} {Fr : DegOne F → flow Λ}

def HasRankOver (π₀ : (flow Λ).Hom Y₀) (d : ℕ) (f : flow Λ → ℝ) : Prop :=
  ∃ ρ : Hermite.ker π₀ →ₜ* Matrix.unitaryGroup (Fin d) ℂ, ∀ h, ρ h = 1 → ∀ σ, f (h * σ) = f σ

variable [Integers.Large L] (eq : Equipped L) (abs : IsAbsolute N) (c : IsChebotarev Fr) (R : Recurrence F) (S : Finset (Place F)) (π₀ : (flow Λ).Hom Y₀)
  (lie : Y₀.Lie) (d : ℕ) {ε : ℝ} (pos : 0 < ε)
include eq abs c lie pos

theorem equicontinuous : ∀ᶠ η in 𝓝 1, ∀ ⦃f σ b⦄, IsSolution R Fr S f → HasRankOver π₀ d f → 0 < b →
    (∀ z, |(flow Λ).pos z - (flow Λ).pos σ| ≤ 1 → |f z| ≤ b) → |f (η * σ) - f σ| ≤ b * ε := by
  obtain ⟨Y, π, lie, -, all⟩ := Relative.exists_flow eq abs c R S π₀ lie le_rfl d
  filter_upwards [((map_continuous π).tendsto' 1 1 (map_one π)).eventually (R.exists_lift c π lie pos)]
  rintro η ⟨η', e, near⟩ f σ b s ⟨ρ, k⟩ p l
  have := near (b⁻¹ • f) σ (s.1.smul _) fun z m => by simpa [abs_of_pos p, inv_mul_le_one₀ p] using l z m
  obtain ⟨g, rfl⟩ := all ρ f s.1 k s.2
  simpa [← mul_sub, e, abs_of_pos p, inv_mul_le_iff₀ p] using this

theorem exists_narrow : ∃ U ∈ 𝓝 (1 : flow Λ), ∀ ⦃f σ b⦄, IsSolution R Fr S f → HasRankOver π₀ d f → 0 < b →
    (∀ z, |(flow Λ).pos z - (flow Λ).pos σ| ≤ 1 → |f z| ≤ b) →
      ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {X : Flow} {A : Type} (B : Pieces.Box Ω X A) ⦃g τ⦄, Continuous g →
        (∀ x, B.ψ x ≠ 0 → ∃ η ∈ U, g x = f (η * σ)) → B.IsAdditive τ → B.IsContinuous τ → B.HasDensity τ g →
          ∀ ⦃P' P⦄, B.IsMod P' P → |τ P' P - f σ * B.len P' P| ≤ b * ε * B.len P' P :=
  ⟨_, equicontinuous eq abs c R S π₀ lie d pos, fun _ _ _ s k p l _ _ _ _ _ _ B _ _ cont narrow x y z _ _ m =>
    Pieces.Box.near cont x y z m B.profile le_rfl (by simp) fun x n => let ⟨_, u, e⟩ := narrow x n; e ▸ u s k p l⟩

end FormsAsCovers.Period
