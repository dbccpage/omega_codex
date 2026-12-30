import Gln.Reciprocity.FontaineMazur.WeightMonodromyStatement
import Gln.Reciprocity.FontaineMazur.Local.Periods.Invariants

open NumberField IsDedekindDomain Polynomial Matrix Topology

namespace FontaineMazurTheory

open Local.Periods Local.Periods.Range

def CrystallineWeightMonodromy : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (j : E →+* PadicAlgCl ℓ) (w r : ℕ) (ρ₀ : Gal(AlgebraicClosure F/F) →* GL (Fin r) ℚ_[ℓ])
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]),
    let ρ := (GeneralLinearGroup.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).comp ρ₀
    Continuous ρ₀ →
    (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
      (∀ σ ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ σ = 1) ∧
      ∀ σ : Gal(AlgebraicClosure F/F),
        (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        (ρ σ⁻¹).val.charpoly = (P 𝔭).map j) →
    (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) →
    (∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots,
      ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) →
    IsDeRham ρ →
    ∀ e : AlgebraicClosure F →+* PadicAlgCl ℓ,
      ∃ (k : Constants ℓ) (ι : k.K →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (M : ℕ) (A : Matrix (Fin r) (Fin r) (Bmax ℓ)[X])
        (Φ N : Matrix (Fin r) (Fin r) k.K),
        A.det ≠ 0 ∧
        (∀ᶠ g : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) in 𝓝 1, ∃ σ : Gal(AlgebraicClosure F/F), (∀ x, e (σ x) = g (e x)) ∧
          (ρ₀ σ).val.map (algebraMap ℚ_[ℓ] (Bmax ℓ)[X]) * A.map (polynomialGaloisAction (ℓ := ℓ) g) = chi g ^ M • A) ∧
        A.map (frX ℓ k.degree) = A * Φ.map (fun x => C (k.j x)) ∧
        A.map (derivative (R := Bmax ℓ)) = A * N.map (fun x => C (k.j x)) ∧
        let V (i : ℤ) := weightSpace (Φ.map ι) (ℓ ^ k.degree) ((w + 2 * M : ℕ) + i)
        ⨆ i, V i = ⊤ ∧ ∀ i : ℕ, Set.BijOn (N.map ι ^ i).mulVec (V i) (V (-i))

end FontaineMazurTheory
