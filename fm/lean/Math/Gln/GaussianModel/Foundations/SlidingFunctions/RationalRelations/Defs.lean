import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Defs

namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Matrix Systems
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ}

def System.FrobPow (S : System k ℓ) (σ : GalQ) : Prop := ∃ (p : ℕ) (F : GalQ) (j : ℕ), S.Good p ∧ IsFrobMod p F ∧ (F ^ j)⁻¹ * σ ∈ inertia p

theorem System.Good.frobPow {p F} (g : S.Good p) (h : IsFrobMod p F) : S.FrobPow F := ⟨p, F, 1, g, h, by simp⟩

theorem System.FrobPow.pow {σ} (h : S.FrobPow σ) (n : ℕ) : S.FrobPow (σ ^ n) := by
  obtain ⟨p, F, j, g, f, e⟩ := h
  refine ⟨p, F, j * n, g, f, QuotientGroup.eq.1 ?_⟩
  rw [pow_mul, QuotientGroup.mk_pow, QuotientGroup.eq.2 e, QuotientGroup.mk_pow]

structure Coefs.IntClass (M : Coefs ℓ) (S : System k ℓ) (x : Fin M.s → ℤ_[ℓ]) : Prop where
  integral : M.IsIntegral x
  int (i) {σ} : S.FrobPow σ → M.form i σ ⬝ᵥ x = M.int x i σ
  small {p F} : S.Good p → IsFrobMod p F → ∃ C : ℝ, ∀ j > 0, M.Small x (F ^ j) (C ^ j)
  vanish (i) {σ} : σ ∉ k.fixingSubgroup → M.form i σ ⬝ᵥ x = 0
  conj (i σ) {g} : g ∈ k.fixingSubgroup → M.form i (g * σ * g⁻¹) ⬝ᵥ x = M.form i σ ⬝ᵥ x

section
variable (S) (ι : ℚ_[ℓ] →+* ℂ)
set_option quotPrecheck false in
local notation "𝓤" => pieces k.fixingSubgroup (S.char ι)

structure System.Conjugates (τ : ℂ ≃+* ℂ) (u u' : GalQ → ℂ) : Prop where
  mem : u' ∈ 𝓤
  eq {σ} : S.FrobPow σ → mult k.fixingSubgroup (S.char ι) u * τ (u σ) = mult k.fixingSubgroup (S.char ι) u' * u' σ

def System.Spans (M : Coefs ℓ) (𝔠 : M.TypeIndex → (GalQ → ℂ) → ℂ) (u : GalQ → ℂ) : Prop :=
  ∃ (n : ℕ) (x : Fin n → Fin M.s → ℤ_[ℓ]) (a : Fin n → ℂ), (∀ i σ, 𝔠 i u * u σ = ∑ j, a j * ι (M.form i σ ⬝ᵥ x j : ℤ_[ℓ])) ∧
    ∀ j, M.IntClass S (x j) ∧ ∃ b : (GalQ → ℂ) → ℂ, (∀ v, b v ≠ 0 → ∃ τ, S.Conjugates ι τ u v) ∧
      ∀ i σ, ι (M.form i σ ⬝ᵥ x j : ℤ_[ℓ]) = ∑ v ∈ parts k.fixingSubgroup (S.char ι), b v * 𝔠 i v * v σ

structure System.HasRelations : Prop where
  frobPow {𝔭} {σ : k.fixingSubgroup} : S.GoodAt 𝔭 → IsFrobAt 𝔭 σ → S.FrobPow σ
  spans {M : Coefs ℓ} : M.IsModuleOfSystem S → M.t = 0 → ∀ u ∈ 𝓤, S.Spans ι M 1 u
  field : ∃ E : Subfield ℂ, NumberField E ∧ ∀ u ∈ 𝓤, ∀ σ, S.FrobPow σ → u σ ∈ E
  conjugates (τ) : ∀ u ∈ 𝓤, ∃ u', S.Conjugates ι τ u u'
  eigen {τ u u' σ} (z) : u ∈ 𝓤 → S.Conjugates ι τ u u' → S.FrobPow σ → σ ∈ k.fixingSubgroup → (τ z ∈ eigen u' σ ↔ z ∈ eigen u σ)
  power {τ u} (j : ℤ) : u ∈ 𝓤 → S.Conjugates ι τ u (unit k.fixingSubgroup * cyclo ι ^ j) → u = unit k.fixingSubgroup * cyclo ι ^ j
  orbit : ∀ u ∈ 𝓤, ∃ S' : System k ℓ, (∀ p, S.Good p → S'.Good p) ∧ u ∈ pieces k.fixingSubgroup (S'.char ι) ∧
    (∀ v, v ∈ pieces k.fixingSubgroup (S'.char ι) ↔ ∃ τ, S.Conjugates ι τ u v) ∧
    ∀ v ∈ pieces k.fixingSubgroup (S'.char ι), ∀ v' ∈ pieces k.fixingSubgroup (S'.char ι), ∃ τ, S'.Conjugates ι τ v v'
  separate {M₀ : Coefs ℓ} : M₀.IsModuleOfSystem S → ∃ M : Coefs ℓ, M.IsModuleOfSystem S ∧ M.Integral ∧ M.s = M₀.s ∧ M.t ≤ 1 ∧ ∃ 𝔠, 𝔠 0 = 1 ∧
    (∀ u ∈ 𝓤, S.Spans ι M 𝔠 u) ∧ ∃ i, Set.InjOn (𝔠 i) {u | u ∈ 𝓤}

end

class Relations : Prop where
  out {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (S : System k ℓ) (ι) : S.HasRelations ι

theorem System.relations [Relations] (S : System k ℓ) (ι) : S.HasRelations ι := Relations.out S ι

class Tate {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {R : Digits L ℓ} (T : Tower D Z)
    (c : Lead R) : Prop where
  out {S : System ⊥ ℓ} {M : Coefs ℓ} {α : ℂ} (ι) : M.IsModuleOfSystem S → M.t = 0 → T.Slide c M (fun _ ζ => (α * Z.pos ζ).exp.re) →
    T.Slide c M (fun _ ζ => (α * Z.pos ζ).exp.im) → ∃ j : ℤ, α = j ∧ cyclo ι ^ j ∈ pieces ⊤ (S.char ι)

end GaussianFoundations.SlidingFunctions
