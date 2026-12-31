import Gln.Results.AllFields.Purity.Companions
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.FontaineMazurEquivalences

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Filter

namespace MainClauses.ArithmeticGeometry.FiniteType.Parts

open Purity (IsCompanion)
open _root_.MainClauses.ArithmeticGeometry.Field (IsGaloisSide inputs st_galois)

variable {F : Type} [Field F] [NumberField F] {ℓ ℓ₁ r : ℕ} [Fact ℓ.Prime] [Fact ℓ₁.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ} {ι₁ : PadicAlgCl ℓ₁ ≃+* ℂ}
  {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁)}
  {χ : Gal(AlgebraicClosure F/F) → PadicAlgCl ℓ} {χ₁ χ₂ : Gal(AlgebraicClosure F/F) → PadicAlgCl ℓ₁}

variable (ι ι₁ χ χ₁) in
def Agree : Prop := ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
  ∀ g : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → ι (χ g⁻¹) = ι₁ (χ₁ g⁻¹)

theorem Agree.unique (h : Agree ι ι₁ χ χ₁) (h' : Agree ι ι₁ χ χ₂) (x : Continuous χ₁) (y : Continuous χ₂) (g) : χ₁ g = χ₂ g :=
  congrFun (ReciprocityAllWeights.GaloisAwayFromEll.eq_of_frobenius x y ((h.and h').mono fun _ h 𝔓 p q g f => ι₁.injective ((h.1 𝔓 p q g f).symm.trans (h.2 𝔓 p q g f)))) g

theorem Agree.sum {c : ℕ} {φ : Fin c → Gal(AlgebraicClosure F/F) → PadicAlgCl ℓ} {φ₁ : Fin c → Gal(AlgebraicClosure F/F) → PadicAlgCl ℓ₁}
    (h : ∀ a, Agree ι ι₁ (φ a) (φ₁ a)) (μ : Fin c → ℕ) : Agree ι ι₁ (fun g => ∑ a, μ a * φ a g) fun g => ∑ a, μ a * φ₁ a g :=
  (eventually_all.2 h).mono fun _ h 𝔓 p q g f => by simp only [map_sum, map_mul, map_natCast, fun a => h a 𝔓 p q g f]

theorem trace_eq (M : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) : ι M.trace = (M.charpoly.map ι.toRingHom).roots.sum := by
  rw [← Matrix.charpoly_map, ← Matrix.trace_eq_sum_roots_charpoly]
  exact AddMonoidHom.map_trace ι.toRingHom M

theorem agree (h : IsCompanion ι ρ ι₁ ρ₁) : Agree ι ι₁ (fun g => (ρ g).val.trace) fun g => (ρ₁ g).val.trace :=
  h.mono fun _ ⟨_, x, y⟩ 𝔓 p q g f => (trace_eq _).trans ((congrArg Multiset.sum ((x 𝔓 p q g f).trans (y 𝔓 p q g f).symm)).trans (trace_eq _).symm)

omit [NumberField F] in
theorem continuous_trace (h : Model.Geometric ρ) : Continuous fun g => (ρ g).val.trace := (Units.continuous_val.comp h.continuous).matrix_trace

theorem weight_unique {w w' : ℤ} (pos : 0 < r) (geo : Model.Geometric ρ) (p : Field.IsPure ι ρ w) (p' : Field.IsPure ι ρ w') : w' = w := by
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F inputs
  obtain ⟨θ, t⟩ := (st_galois F k σ).2.2.2.1
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  have W := (((st_galois F k σ).2.2.2.2 θ t).2.2 ℓ r ρ).2.1 ι
  exact WeightMonodromyEveryPrime.weight_unique c pos ((Field.geometric_iff st_galois t c).1 geo) ((W w).1 p) ((W w').1 p')

theorem companion {a ε rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) {ψ w w₁ D D₁ m m₁} (h : IsGaloisSide rec w ψ D m ι ρ) (h₁ : IsGaloisSide rec w₁ ψ D₁ m₁ ι₁ ρ₁) :
    IsCompanion ι ρ ι₁ ρ₁ := by
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F inputs
  obtain ⟨θ, t⟩ := (st_galois F k σ).2.2.2.1
  obtain ⟨A, x⟩ := h.models k σ θ t
  have iso := ((Field.forms inputs L σ).isobaric r ψ).2.1.2 ⟨A, x.has⟩
  have self := (((Field.forms inputs L σ).unique r ψ A x.has).2.1 ψ).1 x.has
  exact Purity.companion_of x.has ((h.matching ψ iso).2 self) ((h₁.matching ψ iso).2 self)

end MainClauses.ArithmeticGeometry.FiniteType.Parts
