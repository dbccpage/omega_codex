import Gln.Results.Clauses.Motives.Correspondences.AdicCoefficientSteps

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

def St_flag' : Prop := ∀ (κ : Type) [Field κ] (d d' n : ℕ) (X : Scheme.{0}) (e : X ⟶ Space κ n) [IsClosedImmersion e], SmoothOfRelativeDimension d (e ≫ Space.π κ n) →
  ∀ (Z : Scheme.{0}) (b : Z ⟶ X), IsPrime d' (b ≫ e ≫ Space.π κ n) → ∃ (S : Scheme.{0}) (ρ : S ⟶ Z), IsPrime d' (ρ ≫ b ≫ e ≫ Space.π κ n) ∧ IsBirational ρ ∧
    Splits (ρ ≫ b ≫ e ≫ Space.π κ n) d (sq n) fun L _ s => tangents e L (s ≫ ρ ≫ b)

def St_formula' : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (d d' n : ℕ) (X : Scheme.{0}) (e : X ⟶ Space κ n) [IsClosedImmersion e], SmoothOfRelativeDimension d (e ≫ Space.π κ n) →
  ∀ (S : Scheme.{0}) (b : S ⟶ X), IsPrime d' (b ≫ e ≫ Space.π κ n) → (Splits (b ≫ e ≫ Space.π κ n) d (sq n) fun L _ s => tangents e L (s ≫ b)) →
  ∃ A : Fin d → Div (b ≫ e ≫ Space.π κ n), ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → ∀ (h : Hyper ℓ κ) (t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (D : Dual d t), ∃ c : ℚ_[ℓ],
    ∀ (T : Scheme.{0}) [IsIntegral T] (π : T ⟶ S) (a : T ⟶ X), a ≫ e ≫ Space.π κ n = π ≫ b ≫ e ≫ Space.π κ n →
      let M := prod d fun i => pull (π ≫ b ≫ e) 2 (h.h n) + pull (a ≫ e) 2 (h.h n) - pull π 2 (h.cl (A i))
      (a = π ≫ b → c • D.diag a (π ≫ b) = M) ∧
      ∀ (k : T ⟶ Space κ (sq n)) (O : T.Opens), k ≫ Space.π κ _ = a ≫ e ≫ Space.π κ n → Nonempty O → IsSecant (O.ι ≫ π ≫ b ≫ e) (O.ι ≫ a ≫ e) (O.ι ≫ k) →
        c • D.diag a (π ≫ b) = M - prod d fun i => pull k 2 (h.h _) - pull π 2 (h.cl (A i))

def St_split : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (d d' : ℕ) (X Z : Scheme.{0}) (f : X ⟶ Sp κ), IsVariety d f → ∀ (a b : Z ⟶ X), a ≫ f = b ≫ f → IsPrime d' (b ≫ f) →
  ∀ C : Cycle d f, ∃ (T : Scheme.{0}) (ρ : T ⟶ Z) (A A' : Fin d → Div (ρ ≫ b ≫ f)) (r r' : ℚ), IsPrime d' (ρ ≫ b ≫ f) ∧ IsBirational ρ ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → ∀ (h : Hyper ℓ κ) (ω : H ℓ (Space κ d) (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (D : Dual d (ω ∘ₗ C.trace ℓ)), ω (prod d fun _ => h.h d) = 1 →
      D.diag (ρ ≫ a) (ρ ≫ b) = (r : ℚ_[ℓ]) • prod d (fun i => h.cl (A i)) + (r' : ℚ_[ℓ]) • prod d fun i => h.cl (A' i)

def St_product : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (d d' : ℕ) (Z Z' : Scheme.{0}) (z : Z ⟶ Sp κ) (z' : Z' ⟶ Sp κ), IsPrime d z → IsPrime d' z' →
  IsPrime (d + d') (pullback.fst z z' ≫ z) ∧ ∃ r : ℚ, r ≠ 0 ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → (∀ i, 2 * d < i → Subsingleton (H ℓ Z i)) ∧
    ∀ (h : Hyper ℓ κ) x x' (s s' : ℚ_[ℓ]), primeTrace ℓ d z x = s • prod d (fun _ => h.h d) → primeTrace ℓ d' z' x' = s' • prod d' (fun _ => h.h d') →
      primeTrace ℓ (d + d') (pullback.fst z z' ≫ z) (adicCupProduct _ (by omega) (pull (pullback.fst z z') _ x) (pull (pullback.snd z z') _ x')) =
        (r * s * s') • prod (d + d') fun _ => h.h _

def St_section : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (c d n : ℕ) (T : Scheme.{0}) (e : T ⟶ Space κ n) [IsClosedImmersion e], IsPrime (c + d) (e ≫ Space.π κ n) →
  ∃ C : Cycle d (e ≫ Space.π κ n), ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → ∀ (h : Hyper ℓ κ) (w : H ℓ T (2 * d)) (s : ℚ_[ℓ]), C.trace ℓ w = s • prod d (fun _ => h.h d) →
    primeTrace ℓ (c + d) (e ≫ Space.π κ n) (adicCupProduct _ (by omega) (prod c fun _ => pull e 2 (h.h n)) w) = s • prod (c + d) fun _ => h.h _

def St_cap : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (c d : ℕ) (T : Scheme.{0}) (t : T ⟶ Sp κ), IsPrime (c + d) t → ∀ A : Fin c → Div t,
  ∃ (C : Cycle d t) (q : C.I → ℚ), ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → ∀ (h : Hyper ℓ κ) (w : H ℓ T (2 * d)) (s : C.I → ℚ_[ℓ]),
    (∀ i, primeTrace ℓ d (C.ι i ≫ t) (pull (C.ι i) _ w) = s i • prod d fun _ => h.h d) → letI := C.fin
    primeTrace ℓ (c + d) t (adicCupProduct _ (by omega) (prod c fun i => h.cl (A i)) w) = (∑ i, q i * s i) • prod (c + d) fun _ => h.h _

def IsAlgebraic (d : ℕ) {X : Scheme.{0}} (f : X ⟶ Sp CharactersWithLocalConditions.Qb) (u : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), Module.End ℚ_[ℓ] (H ℓ X i)) : Prop :=
  ∃ (C : Cycle d f) (a : ∀ j, C.Z j ⟶ X) (q : C.I → ℚ), (∀ j, a j ≫ f = C.ι j ≫ f) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), letI := C.fin
    u ℓ i = ∑ j, (q j : ℚ_[ℓ]) • (gysin ℓ d f (C.ι j) i ∘ₗ pull (a j) i)

def St_compose : Prop := ∀ (d : ℕ) (X : Scheme.{0}) (f : X ⟶ Sp CharactersWithLocalConditions.Qb), IsVariety d f →
  (∀ (Z : Scheme.{0}) (a b : Z ⟶ X), a ≫ f = b ≫ f → IsPure d (b ≫ f) → IsAlgebraic d f fun ℓ _ i => gysin ℓ d f b i ∘ₗ pull a i) ∧
  ∀ u u', IsAlgebraic d f @u → IsAlgebraic d f @u' → IsAlgebraic d f fun ℓ _ i => u ℓ i * u' ℓ i

def St_orbit : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (X : Scheme.{0}) (f : X ⟶ Sp k) (d : ℕ), IsVariety d f → ∀ (T : Scheme.{0}) (a b : T ⟶ UnitarySimilitudeShimura.bc f (algebraMap k CharactersWithLocalConditions.Qb)),
  a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _ → IsPrime d (b ≫ pullback.snd _ _) → ∃ (c : Correspondence d f) (ι : T ⟶ UnitarySimilitudeShimura.bc c.g (algebraMap k CharactersWithLocalConditions.Qb)),
    IsClosedImmersion ι ∧ ι ≫ UnitarySimilitudeShimura.bcMap _ c.a c.ha = a ∧ ι ≫ UnitarySimilitudeShimura.bcMap _ c.b c.hb = b ∧ Set.range ι ∈ irreducibleComponents _ ∧
    ∀ C ∈ irreducibleComponents (UnitarySimilitudeShimura.bc c.g (algebraMap k CharactersWithLocalConditions.Qb)), ∃ g : Gal(CharactersWithLocalConditions.Qb/k),
      UnitarySimilitudeShimura.galMap c.g (algebraMap k CharactersWithLocalConditions.Qb) (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb) ⁻¹' C = Set.range ι

def St_descent : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (X : Scheme.{0}) (f : X ⟶ Sp k) (d : ℕ), IsVariety d f →
  ∀ u, IsAlgebraic d (pullback.snd f (spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb))) @u → (∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) g, Commute (u ℓ i) (Projector.galois f ℓ i g)) →
    ∃ p : Correspondence d f →₀ ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), u ℓ i = p.sum fun c q => (q : ℚ_[ℓ]) • c.act ℓ i

end MainClauses.ArithmeticGeometry.Chow
