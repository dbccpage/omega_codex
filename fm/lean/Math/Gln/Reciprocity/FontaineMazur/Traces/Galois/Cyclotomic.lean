import Gln.Reciprocity.FontaineMazur.Traces.Galois.Inertia

noncomputable section

open NumberField

namespace FontaineMazurTheory.Traces.Galois

theorem eq_of_pow_eq_one_of_sub_mem {R : Type} [CommRing R] [IsDomain R] {P : Ideal R} [P.IsPrime]
    {n : ℕ} (hn : (n : R) ∉ P) {x y : R} (hx : x ^ n = 1) (hy : y ^ n = 1) (mem : x - y ∈ P) :
    x = y := by
  have := geom_sum₂_mul x y n
  rw [hx, hy, sub_self] at this
  refine sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left fun zero => hn ?_)
  have unit : IsUnit y := .of_pow_eq_one hy fun h => hn (by simp [h])
  have := congrArg (Ideal.Quotient.mk P) zero
  simp only [map_sum, map_mul, map_pow, Ideal.Quotient.eq.2 mem, geom_sum₂_self, map_zero] at this
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ((unit.map _).pow _).mul_left_eq_zero.1 this

theorem natCast_notMem_of_ne {R : Type} [CommRing R] {P : Ideal R} (hP : P ≠ ⊤) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (mem : (p : R) ∈ P) : (q : R) ∉ P := fun mem' => by
  obtain ⟨a, b, eq⟩ : IsCoprime (p : R) q := ((Nat.coprime_primes hp hq).2 ne).cast
  exact hP (P.eq_top_iff_one.2 (eq ▸ P.add_mem (P.mul_mem_left a mem) (P.mul_mem_left b mem')))

variable (Ω : Type) [Field Ω] [CharZero Ω] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

def normCharacter : Gal(Ω/ℚ) →* ℤ_[ℓ] :=
  (Units.coeHom _).comp ((cyclotomicCharacter Ω ℓ).comp (MulSemiringAction.toRingAut Gal(Ω/ℚ) Ω))⁻¹

theorem continuous_normCharacter : Continuous (normCharacter Ω ℓ) :=
  Units.continuous_coe_inv.comp (cyclotomicCharacter.continuous ℓ ℚ Ω)

variable {Ω ℓ} [IsAlgClosed Ω]

theorem normCharacter_eq {𝔓 : Ideal (𝓞 Ω)} [prime : 𝔓.IsPrime] (away : (ℓ : 𝓞 Ω) ∉ 𝔓)
    {σ : Gal(Ω/ℚ)} {m : ℕ} (acts : ∀ x : 𝓞 Ω, σ⁻¹ • x - x ^ m ∈ 𝔓) : normCharacter Ω ℓ σ = m := by
  have eq : normCharacter Ω ℓ σ = cyclotomicCharacter Ω ℓ (MulSemiringAction.toRingAut _ Ω σ⁻¹) := by
    rw [map_inv, map_inv]
    rfl
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (ℓ ^ n)
  have one : hζ.toInteger ^ ℓ ^ n = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have h₁ : σ⁻¹ • hζ.toInteger = hζ.toInteger ^ m :=
    eq_of_pow_eq_one_of_sub_mem (P := 𝔓) (n := ℓ ^ n)
      (fun h => away (prime.mem_of_pow_mem n (by rwa [Nat.cast_pow] at h)))
      (by rw [← smul_pow', one, smul_one]) (by rw [pow_right_comm, one, one_pow]) (acts _)
  have h₂ := cyclotomicCharacter.spec ℓ (MulSemiringAction.toRingAut _ Ω σ⁻¹) ζ hζ.pow_eq_one
  rw [← eq] at h₂
  have := (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq.1
    (h₂.symm.trans (congrArg RingOfIntegers.val h₁ : _ = ζ ^ m))
  rw [← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at this
  simpa using this

theorem normCharacter_of_isFrobenius {p : ℕ} (hp : p.Prime) (ne : p ≠ ℓ) {σ : Gal(Ω/ℚ)}
    (h : Primes.IsFrobenius p σ) : normCharacter Ω ℓ σ = p := by
  obtain ⟨𝔓, max, mem, acts⟩ := h
  exact normCharacter_eq (natCast_notMem_of_ne max.ne_top hp hℓ.out ne mem) acts

theorem unramifiedFrom_normCharacter : UnramifiedFrom (ℓ + 1) (normCharacter Ω ℓ).ker := by
  intro p hp le 𝔓 max mem σ hσ
  simpa using normCharacter_eq (m := 1) (σ := σ)
    (natCast_notMem_of_ne max.ne_top hp hℓ.out (by omega) mem)
    fun x => by rw [pow_one]; exact inv_mem hσ x

end FontaineMazurTheory.Traces.Galois
