import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain Filter Matrix Polynomial
open scoped ComplexConjugate Classical

def RealStructure : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (c : GaloisGroup K), IsConjugation c →
  ∃ (Λ : HomologyLattice A) (C : Matrix (Fin (2 * Λ.g)) (Fin (2 * Λ.g)) ℤ) (J : Matrix (Fin (2 * Λ.g)) (Fin (2 * Λ.g)) ℝ),
    J * J = -1 ∧ C.map (Int.cast : ℤ → ℝ) * J = -(J * C.map Int.cast) ∧ (∀ φ, IsMonHom φ → (Λ.r φ).map (Int.cast : ℤ → ℝ) * J = J * (Λ.r φ).map Int.cast) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (T : Tate ℓ A), ∃ e : (Fin (2 * Λ.g) → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] (Fin T.N → ℚ_[ℓ]),
      (∀ φ, IsMonHom φ → ∀ x, T.p (.ofAdd (e ((Λ.r φ).map Int.cast *ᵥ x))) = T.p (.ofAdd (e x)) ≫ φ) ∧ ∀ x, e (C.map Int.cast *ᵥ x) = (T.ρ c).val *ᵥ e x

def ShimuraTaniyamaFormula : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair K ℂ) (τ : K →+* ℂ), ∃ m : ℕ, P.LieDim τ m ∧
  ∀ (N : Type) [Field N] [NumberField N] [IsGalois ℚ N] (j : N →+* ℂ) (τ₀ : K →+* N) (φ₀ : P.E →+* N), j.comp τ₀ = τ → j.comp φ₀ = P.E.subtype →
    ∀ᶠ 𝔓 : Place N in cofinite, (ResidueFieldCard₂ 𝔓).Prime → ∀ v : Place K, (∀ x : 𝓞 K, x ∈ v.asIdeal ↔ 𝔓.valuation N (τ₀ x) < 1) →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 K) ∉ v.asIdeal → ∀ (ψ : P.E →+* PadicAlgCl ℓ) (n d : ℕ) (t : Rep K ℓ n) (σ : GaloisGroup K) (δ : P.E),
        Constituent P.A (P.lam ψ) d t → IsFrobeniusAt v σ → (t σ).val.det = ψ δ → 𝔓.valuation N (φ₀ δ) ^ d = 𝔓.valuation N (ResidueFieldCard₂ 𝔓 : N) ^ m

def St_conjugation : Prop := ∀ (K : Type) [Field K] [NumberField K] (τ : K →+* ℂ), ComplexEmbedding.IsReal τ →
  ∃ (c : GaloisGroup K) (κ : AlgebraicClosure K →+* ℂ), κ.comp (algebraMap K _) = τ ∧ ∀ x, κ (c x) = conj (κ x)
def St_involution : Prop := ∀ (g : ℕ) (D : Subalgebra ℚ (Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ)) (C : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ) (J : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ),
  (∀ x ∈ D, x ≠ 0 → ∃ y ∈ D, x * y = 1) → C * C = 1 → (∀ x ∈ D, C * x = x * C) → J * J = -1 → C.map (Rat.castHom ℝ) * J = -(J * C.map (Rat.castHom ℝ)) →
  (∀ x ∈ D, x.map (Rat.castHom ℝ) * J = J * x.map (Rat.castHom ℝ)) → Module.finrank ℚ D ∣ g ∧ ∀ x ∈ D, (C * x).trace = 0
def St_part_trace : Prop := ∀ (E k : Type) [Field E] [NumberField E] [Field k] [CharZero k] [IsAlgClosed k] (N n d : ℕ) (z : E →ₐ[ℚ] Matrix (Fin N) (Fin N) ℚ) (ψ : E →+* k)
  (u : Matrix (Fin N) (Fin N) k) (s : Matrix (Fin n) (Fin n) k) (j : (Fin d → Fin n → k) →ₗ[k] (Fin N → k)), 0 < d → Function.Injective j → LinearMap.range j = part z ψ →
  (∀ x, j (fun a => s *ᵥ x a) = u *ᵥ j x) → (∀ a, (u * (z a).map (Rat.castHom k)).trace = 0) → s.trace = 0
def St_real : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair K ℂ) (α : System K) (m d : ℕ) (c : GaloisGroup K),
  MatchesSystem P α → IsCompatible α m 1 → P.Index d → IsConjugation c → 2 * d ∣ m ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ψ : P.E →+* PadicAlgCl ℓ) (n d' : ℕ) (t : Rep K ℓ n), Constituent P.A (fun e => ψ (P.toImageField e)) d' t → (t c).val.trace = 0

section
variable {K : Type} [Field K] [NumberField K]
structure HeckeCharacter (ω : (AdeleRing (𝓞 K) K)ˣ →* ℂ) (a : Place K → ℂ) (s : (K →+* ℂ) → ℂ) : Prop where
  cont : Continuous ω
  principal (x : Kˣ) : ω (Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom x) = 1
  finite : ∀ᶠ v in cofinite, ∀ z : (AdeleRing (𝓞 K) K)ˣ, z.val.1 = 1 → (∀ w, w ≠ v → z.val.2 w = 1) → Valued.v (z.val.2 v) = WithZero.exp (-1 : ℤ) → ω z = a v
  infinite (z : (AdeleRing (𝓞 K) K)ˣ) (L : InfinitePlace K → ℂ) : z.val.2 = 1 → (∀ w, w.IsReal → (L w).im = 0) →
    (∀ w, InfinitePlace.Completion.extensionEmbedding w (z.val.1 w) = Complex.exp (L w)) →
    ω z = Complex.exp (∑ w : InfinitePlace K, if w.IsReal then s w.embedding * L w else s w.embedding * L w + s (ComplexEmbedding.conjugate w.embedding) * conj (L w))
def DeterminantType (α : System K) (k : (K →+* ℂ) → ℕ) : Prop := ∀ᶠ v in cofinite, ∀ (x : 𝓞 K) (h : ℕ), Ideal.span {x} = v.asIdeal ^ h →
  ∃ M : ℕ, 0 < M ∧ ((α v).map fun z => (√(ResidueFieldCard₂ v : ℝ) : ℂ) * z).prod ^ (h * M) = (∏ τ : K →+* ℂ, τ x ^ k τ) ^ M
end

def St_no_small : Prop := ∀ c : ℂ, (∀ n : ℤ, ‖c ^ n - 1‖ < 1) → c = 1
def St_unit_ideles : Prop := ∀ (K : Type) [Field K] [NumberField K] (ω : (AdeleRing (𝓞 K) K)ˣ →* ℂ) (x : 𝓞 K) (z : (AdeleRing (𝓞 K) K)ˣ), Continuous ω → z.val.1 = 1 →
  (∀ w : Place K, z.val.2 w = 1 ∨ (z.val.2 w = algebraMap K (w.adicCompletion K) x ∧ x ∉ w.asIdeal)) → ∃ M : ℕ, 0 < M ∧ ω z ^ M = 1
def St_product_formula : Prop := ∀ (K : Type) [Field K] [NumberField K] (ω : (AdeleRing (𝓞 K) K)ˣ →* ℂ) (α : System K) (n : ℕ) (k : (K →+* ℂ) → ℕ),
  (∀ᶠ v in cofinite, (α v).card = n) → HeckeCharacter ω (fun v => (α v).prod) (fun τ => (n : ℂ) / 2 - (k τ : ℂ)) → DeterminantType α k
def St_one_parameter : Prop := (∀ (χ : Multiplicative ℂ →* ℂ) (x y : ℂ), HasDerivAt (fun t : ℝ => χ (.ofAdd t)) x 0 → HasDerivAt (fun t : ℝ => χ (.ofAdd (t * Complex.I))) y 0 →
    ∀ z : ℂ, χ (.ofAdd z) = Complex.exp ((x - Complex.I * y) / 2 * z + (x + Complex.I * y) / 2 * conj z)) ∧
  ∀ (χ : Multiplicative ℝ →* ℂ) (x : ℂ), HasDerivAt (fun t : ℝ => χ (.ofAdd t)) x 0 → ∀ t : ℝ, χ (.ofAdd t) = Complex.exp (x * t)

def St_degree_one : Prop := ∀ (N : Type) [Field N] [NumberField N], {𝔓 : Place N | (ResidueFieldCard₂ 𝔓).Prime}.Infinite
def St_separate : Prop := ∀ (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] (τ τ' : K →+* N), τ ≠ τ' →
  ∀ᶠ 𝔓 : Place N in cofinite, (ResidueFieldCard₂ 𝔓).Prime → ¬ ∀ x : 𝓞 K, 𝔓.valuation N (τ x) < 1 ↔ 𝔓.valuation N (τ' x) < 1
def St_below : Prop := ∀ (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] (τ₀ : K →+* N), ∃ b : Place N → Place K, Tendsto b cofinite cofinite ∧
  ∀ 𝔓, (∀ v, (∀ x : 𝓞 K, x ∈ v.asIdeal ↔ 𝔓.valuation N (τ₀ x) < 1) ↔ v = b 𝔓) ∧ ((ResidueFieldCard₂ 𝔓).Prime → ResidueFieldCard₂ (b 𝔓) = ResidueFieldCard₂ 𝔓)
def St_closure : Prop := ∀ (K : Type) [Field K] [NumberField K] (E : Subfield ℂ), NumberField E →
  ∃ (N : Type) (_ : Field N) (_ : NumberField N) (_ : IsGalois ℚ N) (j : N →+* ℂ) (φ₀ : E →+* N), j.comp φ₀ = E.subtype ∧ Function.Bijective fun τ₀ : K →+* N => j.comp τ₀
def St_valuation : Prop := ∀ (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] (j : N →+* ℂ) (α : System K) (k : (K →+* ℂ) → ℕ) (τ₀ : K →+* N),
  (Function.Bijective fun τ : K →+* N => j.comp τ) → DeterminantType α k → ∀ᶠ 𝔓 : Place N in cofinite, (ResidueFieldCard₂ 𝔓).Prime →
    ∀ v : Place K, (∀ x : 𝓞 K, x ∈ v.asIdeal ↔ 𝔓.valuation N (τ₀ x) < 1) → ∀ y : N, j y = ((α v).map fun z => (√(ResidueFieldCard₂ v : ℝ) : ℂ) * z).prod →
      𝔓.valuation N y = 𝔓.valuation N (ResidueFieldCard₂ 𝔓 : N) ^ k (j.comp τ₀)
def St_frobenius_exists : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : Place K), ∃ σ, IsFrobeniusAt v σ
def St_hodge : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair K ℂ) (α : System K) (k : (K →+* ℂ) → ℕ) (d : ℕ) (τ : K →+* ℂ),
  MatchesSystem P α → P.Index d → DeterminantType α k → P.LieDim τ (d * k τ)

def St_height_one : Prop := ∀ (k R : Type) [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] [Module.Finite k R] (p : ℕ), 0 < p →
  Function.Surjective (algebraMap k (IsLocalRing.ResidueField R)) → (∀ x ∈ IsLocalRing.maximalIdeal R, x ^ p = 0) →
  Module.finrank k R ≤ p ^ Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R)
def St_idempotent : Prop := ∀ (R : Type) [CommRing R] [Module.Finite ℤ R] (p M : ℕ) (w : Ideal R), p.Prime → w.IsMaximal → (p : R) ∈ w →
  ∃ a c : R, a * (1 - a) = p ^ M * c ∧ 1 - a ∈ w ∧ ∀ w' : Ideal R, w'.IsMaximal → (p : R) ∈ w' → w' ≠ w → a ∈ w'

def Infinity : Prop := St_conjugation ∧ St_real ∧ St_hodge ∧ St_product_formula
def InfinityFromPremises : Prop := CitedAbelianVarietyFacts → Weil → ClassicalFacts → Core → RealStructure → ShimuraTaniyamaFormula → Infinity

theorem infinity_of (h₁ : St_conjugation) (h₂ : St_real) (h₃ : St_hodge) (h₄ : St_product_formula) : Infinity := ⟨h₁, h₂, h₃, h₄⟩

end MainClauses.AbelianCuspForms
