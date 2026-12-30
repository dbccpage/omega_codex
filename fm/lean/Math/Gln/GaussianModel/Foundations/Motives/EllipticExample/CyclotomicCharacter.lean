import Gln.GaussianModel.Foundations.Statement.GaloisSystems

noncomputable section
namespace GaussianFoundations.Motives
open NumberField Polynomial Filter

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

def System.trivial (r : ℕ) : System ℓ r where
  ρ := 1
  β := 0
  χ _ := (X - 1) ^ r
  pure := .of_forall fun p hp => ⟨hp, fun _ => rfl, fun _ => by simp [Matrix.charpoly_one], fun z h => by
    have := (mem_aroots.1 h).2
    simp [sub_eq_zero] at this
    simp [this.1]⟩

theorem Example.cyclotomic_eq {p n : ℕ} (hp : p.Prime) (ne : p ≠ ℓ) {σ : GalQ} {𝔭 : Ideal (𝓞 Qbar)} [𝔭.IsPrime] (m : (p : 𝓞 Qbar) ∈ 𝔭)
    (h : ∀ x, σ • x - x ^ n ∈ 𝔭) : (cyclotomicCharacter Qbar ℓ σ.toRingEquiv).1 = n := by
  refine PadicInt.ext_of_toZModPow.1 fun k => ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar (ℓ ^ k)
  let f := Ideal.Quotient.mk 𝔭
  have : CharP (𝓞 Qbar ⧸ 𝔭) p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m)
  have : NeZero ((ℓ ^ k : ℕ) : 𝓞 Qbar ⧸ 𝔭) := .of_not_dvd _ (p := p) fun e => ne (Nat.prime_eq_prime_of_dvd_pow hp hℓ.out e)
  have prim : IsPrimitiveRoot (f hζ.toInteger) (ℓ ^ k) := isRoot_cyclotomic_iff.1 <| by
    simpa only [map_cyclotomic] using (hζ.toInteger_isPrimitiveRoot.isRoot_cyclotomic (NeZero.pos _)).map (f := f)
  have e := Ideal.Quotient.eq.2 (h hζ.toInteger)
  rw [show σ • hζ.toInteger = hζ.toInteger ^ _ from Subtype.ext (cyclotomicCharacter.spec ℓ σ.toRingEquiv ζ hζ.pow_eq_one), map_pow, map_pow,
    (prim.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← prim.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at e
  simpa using e

def System.cyclotomic : System ℓ 1 where
  ρ := {
    toFun σ := Matrix.diagonal fun _ => ((cyclotomicCharacter Qbar ℓ σ.toRingEquiv).1 : ℚ_[ℓ])
    map_one' := by simp [show (1 : GalQ).toRingEquiv = 1 from rfl]
    map_mul' σ τ := by simp [show (σ * τ).toRingEquiv = σ.toRingEquiv * τ.toRingEquiv from rfl]
    continuous_toFun := .matrix_diagonal <| continuous_pi fun _ => by
      have := Units.continuous_val.comp (cyclotomicCharacter.continuous ℓ ℚ Qbar)
      exact continuous_subtype_val.comp this }
  β := 1
  χ p := X - C (p : ℤ)
  pure := (eventually_ne_atTop ℓ).mono fun p ne hp => by
    refine ⟨hp, fun {σ} ⟨𝔭, _, m, h⟩ => ?_, fun {σ} ⟨𝔭, _, m, h⟩ => ?_, fun z h => ?_⟩
    · change Matrix.diagonal _ = _
      rw [Example.cyclotomic_eq ℓ (n := 1) hp ne m (by simpa using h)]
      simp
    · change (Matrix.diagonal _).charpoly = _
      rw [Example.cyclotomic_eq ℓ hp ne m h, Matrix.charpoly_diagonal]
      simp
    · have := (mem_aroots.1 h).2
      simp [sub_eq_zero] at this
      simp [this]

end GaussianFoundations.Motives
