import Gln.Results.Clauses.Motives.Correspondences.CohomologicalSteps

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

def St_hyper : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → Nonempty (Hyper ℓ κ)

def St_prime : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → ∀ (d : ℕ) (Z : Scheme.{0}),
  (∀ z : Z ⟶ Sp κ, IsPrime d z → IsTrace z (primeTrace ℓ d z) ∧ (∀ t, IsTrace z t → t = primeTrace ℓ d z) ∧ Function.Bijective (primeTrace ℓ d z) ∧
    ∀ (Z' : Scheme.{0}) (ρ : Z' ⟶ Z), IsPrime d (ρ ≫ z) → IsBirational ρ → primeTrace ℓ d (ρ ≫ z) ∘ₗ pull ρ (2 * d) = primeTrace ℓ d z) ∧
  ∀ (φ : Z ⟶ Space κ d) [IsFinite φ] (C : Cycle d (φ ≫ Space.π κ d)), C.IsSheets → ∀ y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ Z (2 * d),
    ∃ (c : ℤ_[ℓ]) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ (Space κ d) (2 * d)), c ≠ 0 ∧ Pushes φ (c • y) x ∧ rat x = (c : ℚ_[ℓ]) • C.trace ℓ (rat y)

def St_degree : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (d : ℕ) (Z : Scheme.{0}) (z : Z ⟶ Sp κ), IsPrime d z → ∀ D : Fin d → Div z, ∃ r : ℚ,
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → ∀ h : Hyper ℓ κ, primeTrace ℓ d z (prod d fun i => h.cl (D i)) = (r : ℚ_[ℓ]) • prod d fun _ => h.h d

def St_strata : Prop := ∀ (κ : Type) [Field κ] (S : Scheme.{0}) (t : S ⟶ Sp κ) (r n : ℕ) C, Splits t r n C → ∃ D : Fin r → Div t,
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ κ) (E : Scheme.{0}) (π : E ⟶ S) (k : E ⟶ Space κ n), k ≫ Space.π κ n = π ≫ t →
    (∀ (L : Type) [Field L] (s : Sp L ⟶ E), ∃ w ∈ C L (s ≫ π), HasCoords (B := .of L) (s ≫ k) w) → prod r (fun i => pull k 2 (h.h n) - pull π 2 (h.cl (D i))) = 0

def St_key : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → ∀ (d : ℕ) (X S Y B U : Scheme.{0}) (f : X ⟶ Sp κ), IsVariety d f →
  ∀ (b : S ⟶ X) [IsIntegral S] [IsProper b] (p₁ : Y ⟶ X) (p₂ : Y ⟶ S), IsPullback p₁ p₂ f (b ≫ f) → ∀ (γ : S ⟶ Y), γ ≫ p₁ = b → γ ≫ p₂ = 𝟙 S →
  ∀ (j : U ⟶ Y) [IsOpenImmersion j], Set.range j = (Set.range γ)ᶜ → ∀ (n : ℕ) (c : B ⟶ pullback (p₁ ≫ f) (Space.π κ n)) [IsClosedImmersion c] (s : U ⟶ B),
  IsPullback s (𝟙 U) (c ≫ pullback.fst _ _) j → ∀ (t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (D : Dual d t) (M : H ℓ Y (2 * d)) (R : H ℓ B (2 * d)),
    pull (pullback.fst (c ≫ pullback.fst _ _) γ) _ R = 0 → pull s _ R = pull j _ M →
    ∃ a : ℚ_[ℓ], pull (c ≫ pullback.fst _ _) _ (M - a • D.diag p₁ (p₂ ≫ b)) = R ∧ pull γ _ (M - a • D.diag p₁ (p₂ ≫ b)) = 0

def St_formula : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (d n : ℕ) (X : Scheme.{0}) (e : X ⟶ Space κ n) [IsClosedImmersion e], SmoothOfRelativeDimension d (e ≫ Space.π κ n) →
  ∀ (S : Scheme.{0}) (b : S ⟶ X), IsPrime d (b ≫ e ≫ Space.π κ n) → (Splits (b ≫ e ≫ Space.π κ n) d (sq n) fun L _ s => tangents e L (s ≫ b)) →
  ∃ A : Fin d → Div (b ≫ e ≫ Space.π κ n), ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → ∀ (h : Hyper ℓ κ) (t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (D : Dual d t), ∃ c : ℚ_[ℓ],
    ∀ (T : Scheme.{0}) [IsIntegral T] (π : T ⟶ S) (a : T ⟶ X), a ≫ e ≫ Space.π κ n = π ≫ b ≫ e ≫ Space.π κ n →
      let M := prod d fun i => pull (π ≫ b ≫ e) 2 (h.h n) + pull (a ≫ e) 2 (h.h n) - pull π 2 (h.cl (A i))
      (a = π ≫ b → c • D.diag a (π ≫ b) = M) ∧
      ∀ (k : T ⟶ Space κ (sq n)) (O : T.Opens), k ≫ Space.π κ _ = a ≫ e ≫ Space.π κ n → Nonempty O → IsSecant (O.ι ≫ π ≫ b ≫ e) (O.ι ≫ a ≫ e) (O.ι ≫ k) →
        c • D.diag a (π ≫ b) = M - prod d fun i => pull k 2 (h.h _) - pull π 2 (h.cl (A i))

def St_nonzero : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (d n : ℕ) (X : Scheme.{0}) (e : X ⟶ Space κ n) [IsClosedImmersion e], 0 < d →
  SmoothOfRelativeDimension d (e ≫ Space.π κ n) → ∀ x : Sp κ ⟶ X, x ≫ e ≫ Space.π κ n = 𝟙 _ →
    ∃ (T : Scheme.{0}) (a : T ⟶ X) (k : T ⟶ Space κ (sq n)) (O : T.Opens), IsIntegral T ∧ Nonempty O ∧ k ≫ Space.π κ _ = a ≫ e ≫ Space.π κ n ∧
      IsSecant (O.ι ≫ (a ≫ e ≫ Space.π κ n) ≫ x ≫ e) (O.ι ≫ a ≫ e) (O.ι ≫ k) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → ∀ h : Hyper ℓ κ, (prod d fun _ => pull (a ≫ e) 2 (h.h n)) ≠ prod d fun _ => pull k 2 (h.h _)

def St_core : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (d : ℕ) (X Z : Scheme.{0}) (f : X ⟶ Sp κ), IsVariety d f → ∀ (a b : Z ⟶ X), a ≫ f = b ≫ f →
  ∀ (C : Cycle d f) (C' : Cycle d (b ≫ f)), ∃ r : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → ∀ (ω : H ℓ (Space κ d) (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (D : Dual d (ω ∘ₗ C.trace ℓ)),
    ω (C'.trace ℓ (D.diag a b)) = r

def St_natural : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → ∀ (d : ℕ) (σ : κ ≃+* κ),
  (∃ m : Space κ d ⟶ Space κ d, IsIso m ∧ m ≫ Space.π κ d = Space.π κ d ≫ spectrumMap₂ σ.toRingHom) ∧
  ∀ (m : Space κ d ⟶ Space κ d) [IsIso m], m ≫ Space.π κ d = Space.π κ d ≫ spectrumMap₂ σ.toRingHom → ∀ (Z Z' : Scheme.{0}) (z : Z ⟶ Sp κ) (z' : Z' ⟶ Sp κ) (γ : Z' ⟶ Z) [IsIso γ],
    IsPure d z → IsPure d z' → γ ≫ z = z' ≫ spectrumMap₂ σ.toRingHom → trace ℓ d z' ∘ₗ pull γ (2 * d) = pull m (2 * d) ∘ₗ trace ℓ d z

def St_duality : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) (X : Scheme.{0}) (f : X ⟶ Sp CharactersWithLocalConditions.Qb), IsVariety d f →
  Module.finrank ℚ_[ℓ] (H ℓ (Space CharactersWithLocalConditions.Qb d) (2 * d)) = 1 ∧
  (∀ i j (h : i + j = 2 * d) (x : H ℓ X i), (∀ y, trace ℓ d f (adicCupProduct _ h x y) = 0) → x = 0) ∧
  (∀ (Z : Scheme.{0}) (b : Z ⟶ X) (i : ℕ), ∃! G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ X i, IsGysin d f b G) ∧
  ∀ ω : H ℓ (Space CharactersWithLocalConditions.Qb d) (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Function.Injective ω → ∃ D : Dual d (ω ∘ₗ trace ℓ d f), ∀ (Z : Scheme.{0}) (a b : Z ⟶ X),
    ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * LinearMap.trace ℚ_[ℓ] _ (gysin ℓ d f b i ∘ₗ pull a i) = ω (trace ℓ d (b ≫ f) (D.diag a b))

def St_commute : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f →
  ∀ (c : Correspondence d f) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) g, Commute (c.act ℓ i) (Projector.galois f ℓ i g)

def St_special : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (w : HeightOneSpectrum (𝓞 k)) (v : UnitarySimilitudeShimura.Over k w) (d : ℕ),
  ∃ θ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], H ℓ (Space CharactersWithLocalConditions.Qb d) (2 * d) →ₗ[ℚ_[ℓ]] H ℓ (Space (UnitarySimilitudeShimura.primeResidueField v.P) d) (2 * d),
    (∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : CharactersWithLocalConditions.Zb) ∉ v.P → Function.Bijective (θ ℓ)) ∧ ∀ (Z : Scheme.{0}) (g : Z ⟶ Sp (UnitarySimilitudeShimura.LocalizedIntegers w)), Spread d g →
      ∃ C : Cycle d (pullback.snd g (spectrumMap₂ v.toRes)), ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : CharactersWithLocalConditions.Zb) ∉ v.P → ∀ y : H ℓ (UnitarySimilitudeShimura.bc g v.toO) (2 * d),
        θ ℓ (trace ℓ d (pullback.snd g (spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))) (pull (EtaleCohomologyTheory.Van.gη v g) _ y)) = C.trace ℓ (pull (EtaleCohomologyTheory.Van.gs v g) _ y)

def St_count : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f →
  ∀ (c : Correspondence d f) v g, Extends c v → Projector.IsFrobenius v g → ∃ N : ℕ → ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 k) ∉ v.asIdeal → ∀ r,
    ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * LinearMap.trace ℚ_[ℓ] _ (c.act ℓ i * Projector.galois f ℓ i g⁻¹ ^ r) = N r

def St_finiteEtale : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) (X Z : Scheme.{0}) (f : X ⟶ Sp CharactersWithLocalConditions.Qb) (b : Z ⟶ X), IsVariety d f → IsVariety d (b ≫ f) →
  IsFinite b → Etale b → ∀ i, gysin ℓ d f b i = (EtaleCohomologyTheory.W ℓ).tr b i

end MainClauses.ArithmeticGeometry.Chow
