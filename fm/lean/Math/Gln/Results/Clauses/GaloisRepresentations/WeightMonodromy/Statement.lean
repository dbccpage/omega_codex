import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.Statement
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Statement
import Gln.Results.Clauses.LFunctions.Poles.Statement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.Statement
import Gln.Reciprocity.FontaineMazur.WeightMonodromyStatement

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix Filter FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime

section

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ))
  (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))

def IsWeilDeligneAt (x : WeilDeligneTheory.Pt) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r) : Prop :=
  ((ℓ : 𝓞 x.k) ∉ x.v.asIdeal ∧ WeilDeligneTheory.IsAttachedWeilDeligne x.k x.P (matrixOf R) V) ∨ ((ℓ : 𝓞 x.k) ∈ x.v.asIdeal ∧ IsFontaine x (matrixOf R) V)

def AtEveryPrime (C : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ) → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ) → ℕ → Prop) : Prop :=
  ∀ x : WeilDeligneTheory.Pt, x.k = F → (∃ V, IsWeilDeligneAt R x V) ∧ (∃ Φ : x.W, WeilDeligneTheory.deg x.k x.P Φ = -1) ∧
    ∀ V, IsWeilDeligneAt R x V → ∀ Φ : x.W, WeilDeligneTheory.deg x.k x.P Φ = -1 → C (V.ρ Φ) V.N (Ideal.absNorm x.v.asIdeal)

def IsArithmetic (w : ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* PadicAlgCl ℓ) (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → Polynomial E),
    (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → (∀ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g = 1) ∧
      ∀ g : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) → (ρ g⁻¹).val.charpoly = (P 𝔭).map j) ∧
    (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) ∧
    ∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots, ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)

def HasArithmeticTwist (w : ℤ) (m : ℕ) : Prop :=
  ∃ (u : ℕ) (τ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)),
    (u : ℤ) = w + 2 * m ∧ (∀ g, (τ g).val = tateCharacter F ℓ m g • (ρ g).val) ∧ IsArithmetic τ u

end

def Geometric : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)),
    0 < r → IsGeometric (R.comp c.autCongr.symm.toMonoidHom) →
    (IsIrreducible R ∨ ∃ e : PadicAlgCl ℓ →+* ℂ, ∃ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
      ∀ g : Gal(CharactersWithLocalConditions.Qb/F), (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
      ∀ α β, (R g⁻¹).val.charpoly.IsRoot α → (R g⁻¹).val.charpoly.IsRoot β → ‖e α‖ = ‖e β‖) →
    ∃ (w : ℤ) (m : ℕ), (∀ w', AtEveryPrime R (ReciprocityAllWeights.WeightMonodromy₂.IsPure · · · w') ↔ w' = w) ∧ (∀ σ w', IsPure σ R w' ↔ w' = w) ∧
      (AtEveryPrime R fun Φ _ q => ∀ α, Φ.charpoly.IsRoot α → IsIntegral ℤ ((q : PadicAlgCl ℓ) ^ m * α)) ∧
      HasArithmeticTwist (R.comp c.autCongr.symm.toMonoidHom) w m ∧ (∀ σ, IsAutomorphic c σ R w) ∧
      (IsSemisimple R → AtEveryPrime R fun Φ _ _ => Module.End.IsSemisimple Φ.mulVecLin)

def Arithmetic : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (r w : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous ρ → IsArithmetic ρ w → FontaineMazurTheory.IsDeRham ρ ∨ IsSemisimple ρ →
    AtEveryPrime (ρ.comp c.autCongr.toMonoidHom) fun Φ N q =>
      let V (i : ℤ) := FontaineMazurTheory.weightSpace Φ q (w + i)
      ⨆ i, V i = ⊤ ∧ ∀ i : ℕ, Set.BijOn (N ^ i).mulVec (V i) (V (-i))

def FontaineMazur : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous ρ → IsSemisimple ρ →
    List.TFAE [IsGeometric ρ,
      ∃ A, IsLAlgebraic A ∧ Matches σ ρ A,
      ∃ A wt, IsExact σ (ρ.comp c.autCongr.toMonoidHom) A wt,
      ∃ 𝒮 : CompatibleSystem F r, 𝒮.IsMember c σ ρ ∧ ∀ (ℓ₁ : ℕ) [Fact ℓ₁.Prime] (σ₁ : PadicAlgCl ℓ₁ ≃+* ℂ), ∃ ρ₁, 𝒮.IsMember c σ₁ ρ₁,
      ∃ (ℓ₁ : ℕ) (_ : Fact ℓ₁.Prime) (σ₁ : PadicAlgCl ℓ₁ ≃+* ℂ) (ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁)), IsGeometric ρ₁ ∧
        ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
          ∀ g : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) →
            (ρ g⁻¹).val.charpoly.map σ.toRingHom = (ρ₁ g⁻¹).val.charpoly.map σ₁.toRingHom,
      ∃ (k : ℕ) (n : Fin k → ℕ) (τ : ∀ j, Gal(AlgebraicClosure F/F) →* GL (Fin (n j)) (PadicAlgCl ℓ)),
        (∀ g, (ρ g).val.charpoly = ∏ j, (τ j g).val.charpoly) ∧ ∀ j, Continuous (τ j) ∧ IsIrreducible (τ j) ∧ ∃ w m, HasArithmeticTwist (τ j) w m] ∧
    ∀ w, IsGeometric ρ ∧ IsPure σ (ρ.comp c.autCongr.toMonoidHom) w ↔ ∃ m, HasArithmeticTwist ρ w m

def Result : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ (∀ (F : CharactersWithLocalConditions.Fld) [NumberField F], Nonempty (CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F)) ∧
  (∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (PadicAlgCl ℓ ≃+* ℂ)) ∧ Geometric ∧ Arithmetic ∧ FontaineMazur

end MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime
