import Gln.Reciprocity.FontaineMazur.SatoTate.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Character.Reduction
import Gln.Reciprocity.FontaineMazur.DeRham.Purity.FrobeniusPolynomials

noncomputable section

open NumberField IsDedekindDomain Filter FontaineMazurTheory.Traces.Galois

namespace FontaineMazurTheory.SatoTate

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [Algebra F Ω] {ℓ r : ℕ} [Fact ℓ.Prime]
  {𝔭 : HeightOneSpectrum (𝓞 F)} {φ φ' : Gal(Ω/F)} {ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ)}

instance isGalois_rat_algebraicClosure : @IsGalois ℚ _ (AlgebraicClosure F) _ DivisionRing.toRatAlgebra :=
  have key (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] : IsGalois ℚ Ω :=
    have : IsAlgClosure ℚ Ω := ⟨‹_›, .trans ℚ F Ω⟩
    inferInstance
  key _

variable (F Ω ℓ) in
def tate : Gal(Ω/F) →* PadicAlgCl ℓ := (Character.inverseCyclotomic Ω ℓ).comp (inclusion Ω F)

variable (Ω 𝔭) in
def frob : Gal(Ω/F) := Classical.epsilon (IsFrobenius 𝔭)

variable (F ℓ) in
theorem eventually_natCast_notMem : ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite, (ℓ : 𝓞 F) ∉ 𝔭.asIdeal :=
  (DeRham.Purity.eventually_residueChar_notMem F {ℓ}).mono fun 𝔭 h mem =>
    h (Finset.mem_singleton.2 ((𝔭.residueChar_eq_iff Fact.out).2 mem))

variable [IsGalois ℚ Ω] [IsAlgClosed Ω]

theorem cyclotomic_eq (σ : Gal(Ω/F)) : cyclotomic ℓ σ = (tate F Ω ℓ σ)⁻¹ := by
  have := Character.inverseCyclotomic_pow_eq (ℓ := ℓ) (.id Ω) (g := inclusion Ω F σ) (g' := σ.toRingEquiv) (fun _ => rfl) 1
  rw [pow_one, Nat.cast_one, zpow_neg_one] at this
  exact (inv_eq_iff_eq_inv.2 this).symm

variable (Ω 𝔭) in
theorem isFrobenius_frob : IsFrobenius 𝔭 (frob Ω 𝔭) := by
  have : IsGalois F Ω := .tower_top_of_isGalois ℚ F Ω
  let : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  have : ContinuousSMul Gal(Ω/F) (𝓞 Ω) := continuousSMul_iff_stabilizer_isOpen.2 fun x =>
    Subgroup.isOpen_mono (fun _ h => RingOfIntegers.ext h) (stabilizer_isOpen_of_isIntegral (x : Ω))
  have : Algebra.IsInvariant (𝓞 F) (𝓞 Ω) Gal(Ω/F) := ⟨fun x fixed => by
    obtain ⟨a, eq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (x : Ω)).2
      fun τ => congrArg RingOfIntegers.val (fixed τ)
    exact ⟨⟨a, (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F Ω).injective).1 (by rw [eq]; exact x.isIntegral_coe)⟩,
      RingOfIntegers.ext eq⟩⟩
  have : SMulCommClass Gal(Ω/F) (𝓞 F) (𝓞 Ω) := ⟨fun σ a x => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    exact congrArg (· * σ • x) (RingOfIntegers.ext (σ.commutes a))⟩
  obtain ⟨𝔓, max, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Ω) 𝔭.asIdeal
  let := Ideal.Quotient.field 𝔓
  let := Ideal.Quotient.field 𝔭.asIdeal
  let := Fintype.ofFinite (𝓞 F ⧸ 𝔭.asIdeal)
  obtain ⟨σ, eq⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(Ω/F)) 𝔭.asIdeal 𝔓
    (FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 Ω ⧸ 𝔓))
  refine Classical.epsilon_spec (p := IsFrobenius 𝔭) ⟨σ.1⁻¹, 𝔓, max, lies, fun x => ?_⟩
  rw [inv_inv, ← Ideal.Quotient.eq, map_pow]
  exact (DFunLike.congr_fun eq (Ideal.Quotient.mk 𝔓 x)).trans
    (congrArg (Ideal.Quotient.mk 𝔓 x ^ ·) Fintype.card_eq_nat_card)

theorem IsFrobenius.tate_eq (h : IsFrobenius 𝔭 φ) (hℓ : (ℓ : 𝓞 F) ∉ 𝔭.asIdeal) :
    tate F Ω ℓ φ = Ideal.absNorm 𝔭.asIdeal := by
  obtain ⟨𝔓, max, lies, acts⟩ := h
  rw [𝔓.mem_of_liesOver, map_natCast] at hℓ
  exact (congrArg (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) (normCharacter_eq (σ := inclusion Ω F φ) hℓ acts)).trans (map_natCast ..)

theorem IsFrobenius.exists_conj (h : IsFrobenius 𝔭 φ) (h' : IsFrobenius 𝔭 φ') (hρ : IsUnramified ρ 𝔭) :
    ∃ γ, ρ φ' = ρ (γ * φ * γ⁻¹) := by
  have : IsGalois F Ω := .tower_top_of_isGalois ℚ F Ω
  obtain ⟨𝔓, max, lies, acts⟩ := h
  obtain ⟨𝔔, max', lies', acts'⟩ := h'
  obtain ⟨γ, rfl⟩ := DeRham.Purity.exists_smul_eq_of_liesOver lies' lies
  have one := hρ 𝔔 max' lies' (γ⁻¹ * φ⁻¹ * γ * φ') fun x => by
    simpa [mul_smul, smul_sub] using
      𝔔.sub_mem (Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 (acts (γ • φ' • x))) (acts' (φ' • x))
  exact ⟨γ⁻¹, ρ.eq_iff.2 (by simpa only [MonoidHom.mem_ker, mul_inv_rev, inv_inv, mul_assoc] using one)⟩

end FontaineMazurTheory.SatoTate
