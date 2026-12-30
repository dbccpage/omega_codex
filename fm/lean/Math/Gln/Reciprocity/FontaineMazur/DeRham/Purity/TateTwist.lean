import Gln.Reciprocity.FontaineMazur.DeRham.Purity.Defs
import Gln.Reciprocity.FontaineMazur.Traces.Galois.Cyclotomic
import Gln.Reciprocity.FontaineMazur.Traces.Galois.BaseField

noncomputable section

open NumberField Filter FontaineMazurTheory.Traces.Galois

namespace FontaineMazurTheory.DeRham.Purity

@[simps] def scale {Γ R n : Type} [Monoid Γ] [CommRing R] [Fintype n] [DecidableEq n] (χ : Γ →* R)
    (M : Γ →* Matrix n n R) : Γ →* Matrix n n R where
  toFun g := χ g • M g
  map_one' := by simp
  map_mul' a b := by rw [map_mul, map_mul, smul_mul_smul_comm]

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω] {ℓ r : ℕ} [Fact ℓ.Prime]

variable (ℓ) in
def toClosure : ℤ_[ℓ] →+* PadicAlgCl ℓ := (algebraMap ℚ_[ℓ] _).comp PadicInt.Coe.ringHom

theorem algebraMap_coe (x : ℤ_[ℓ]) : algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) x = toClosure ℓ x := rfl

theorem continuous_toClosure : Continuous (toClosure ℓ) :=
  (continuous_algebraMap ℚ_[ℓ] _).comp continuous_subtype_val

def overClosure {Γ n : Type} [Monoid Γ] [Fintype n] [DecidableEq n] (M : Γ →* Matrix n n ℤ_[ℓ]) :
    Γ →* Matrix n n (PadicAlgCl ℓ) := (toClosure ℓ).mapMatrix.toMonoidHom.comp M

@[simp] theorem overClosure_apply {Γ n : Type} [Monoid Γ] [Fintype n] [DecidableEq n]
    (M : Γ →* Matrix n n ℤ_[ℓ]) (g : Γ) (a b : n) : overClosure M g a b = toClosure ℓ (M g a b) := rfl

variable (ρ : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ)) (t : ℕ)

def tateTwist : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ) :=
  (scale (((toClosure ℓ).toMonoidHom.comp (normCharacter Ω ℓ)).comp (inclusion Ω K) ^ t)
    ((Units.coeHom _).comp ρ)).toHomUnits

theorem val_tateTwist (σ : Gal(Ω/K)) :
    (tateTwist ρ t σ).val = toClosure ℓ (normCharacter Ω ℓ (inclusion Ω K σ)) ^ t • (ρ σ).val := rfl

theorem val_tateTwist_of_acts [IsAlgClosed Ω] {𝔓 : Ideal (𝓞 Ω)} [𝔓.IsPrime] (away : (ℓ : 𝓞 Ω) ∉ 𝔓)
    {σ : Gal(Ω/K)} {m : ℕ} (acts : ∀ x : 𝓞 Ω, σ • x - x ^ m ∈ 𝔓) :
    (tateTwist ρ t σ⁻¹).val = (m : PadicAlgCl ℓ) ^ t • (ρ σ⁻¹).val := by
  rw [val_tateTwist, normCharacter_eq (m := m) away (by rw [map_inv, inv_inv]; exact acts), map_natCast]

variable [IsGalois ℚ Ω]

variable {ρ} in
theorem continuous_tateTwist (hρ : Continuous ρ) : Continuous (tateTwist ρ t) := by
  have : Continuous fun σ => (tateTwist ρ t σ).val :=
    ((continuous_toClosure.comp ((continuous_normCharacter Ω ℓ).comp
      (isOpenEmbedding_inclusion Ω K).continuous)).pow t).smul (Units.continuous_val.comp hρ)
  exact Units.continuous_iff.2 ⟨this, this.comp continuous_inv⟩

theorem _root_.FontaineMazurTheory.DeRham.HasIntegralTwist.exists_hasIntegralTraces [IsAlgClosed Ω] {n : Type} [Fintype n]
    [DecidableEq n] {M : Gal(Ω/ℚ) →* Matrix n n ℤ_[ℓ]} (h : HasIntegralTwist M) :
    ∃ t : ℕ, HasIntegralTraces (scale (normCharacter Ω ℓ ^ t) M) := by
  obtain ⟨t, E, _, _, ι, exceptions, few, small⟩ := h.traces
  obtain ⟨first, unramified⟩ := h.unramified
  refine ⟨t, ((continuous_normCharacter Ω ℓ).pow t).smul h.continuous, ⟨first + (ℓ + 1), ?_⟩,
    E, inferInstance, inferInstance, ι, exceptions, few, fun ε pos => ?_⟩
  · intro p hp le 𝔓 max mem σ hσ
    have h₁ : M σ = 1 := unramified p hp (by omega) 𝔓 max mem hσ
    have h₂ : normCharacter Ω ℓ σ = 1 := unramifiedFrom_normCharacter p hp (by omega) 𝔓 max mem hσ
    simp [h₁, h₂]
  · filter_upwards [small ε pos, eventually_ne_atTop ℓ] with p small ne hp good
    simpa [normCharacter_of_isFrobenius hp ne (Primes.isFrobenius_frob Ω hp)] using small hp good

end FontaineMazurTheory.DeRham.Purity
