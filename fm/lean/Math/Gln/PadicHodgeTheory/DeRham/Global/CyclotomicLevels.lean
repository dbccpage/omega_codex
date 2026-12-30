import Gln.PadicHodgeTheory.DeRham.LocalIdentity.Gluing
import Gln.PadicHodgeTheory.DeRham.Global.CongruenceSubgroups
import Gln.Reciprocity.FontaineMazur.WittVectors.CrystallinePeriods

noncomputable section

open MeasureTheory NumberField Filter Function FontaineMazurTheory FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods FontaineMazurTheory.Fine FontaineMazurTheory.Witt
open Real (exp log)

namespace GlobalDeRham

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]

variable (Ω ℓ) in
def cycLevel (n : ℕ) : Level Ω where
  toSubgroup := ((PadicInt.toZModPow n).toMonoidHom.comp ((Units.coeHom ℤ_[ℓ]).comp (cyclo ℓ))).ker
  isOpen' := isOpen_ker_modPow (cyclo ℓ : Gal(Ω/ℚ) →* ℤ_[ℓ]ˣ) (cyclotomicCharacter.continuous ℓ ℚ Ω) n

theorem mem_cycLevel {n : ℕ} {γ : Gal(Ω/ℚ)} :
    γ ∈ cycLevel Ω ℓ n ↔ ‖((cyclo ℓ γ : ℤ_[ℓ]) : ℚ_[ℓ]) - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ n :=
  mem_ker_modPow (cyclo ℓ : Gal(Ω/ℚ) →* ℤ_[ℓ]ˣ)
theorem index_cycLevel (n : ℕ) : (cycLevel Ω ℓ n).toSubgroup.index ≤ ℓ ^ n :=
  index_ker_modPow (cyclo ℓ : Gal(Ω/ℚ) →* ℤ_[ℓ]ˣ) n
theorem relIndex_cycLevel {n : ℕ} (pos : 1 ≤ n) (i : ℕ) :
    (cycLevel Ω ℓ (n + i)).toSubgroup.relIndex (cycLevel Ω ℓ n).toSubgroup ≤ ℓ ^ i :=
  relIndex_ker_modPow (cyclo ℓ : Gal(Ω/ℚ) →* ℤ_[ℓ]ˣ) n i
theorem cyclo_restrict_eq (e : Ω →+* PadicAlgCl ℓ) (g : DeRhamLocal.PadicAbsoluteGaloisGroup₃ ℓ) : cyclo ℓ (Periods.restrict e g) = DeRhamLocal.chi ℓ g :=
  Periods.cyclo_restrict e g

theorem prime_turned_restrict_mul {E : Type} [Field E] [NumberField E] [Algebra E Ω] (e : Ω →+* PadicAlgCl ℓ)
    (g : DeRhamLocal.PadicAbsoluteGaloisGroup₃ ℓ) (τ : Gal(Ω/ℚ)) :
    Character.Adic.prime (turned E e (Periods.restrict e g * τ)) = Character.Adic.prime (turned E e τ) := by
  refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun a => ?_)
  rw [Character.Adic.mem_prime, Character.Adic.mem_prime]
  have eq : ‖e (Periods.restrict e g (τ (algebraMap E Ω a)))‖ = ‖e (τ (algebraMap E Ω a))‖ :=
    (congrArg norm (Periods.restrict_apply e g _)).trans (Witt.norm_galois g _)
  exact (congrArg (· < 1) eq).to_iff

theorem exists_prime_turned_cyclo {E : Type} [Field E] [NumberField E] [Algebra E Ω] [IsGalois ℚ E] (e : Ω →+* PadicAlgCl ℓ)
    {𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 E)} (mem : (ℓ : 𝓞 E) ∈ 𝔓.asIdeal) :
    ∃ τ : Gal(Ω/ℚ), cyclo ℓ τ = 1 ∧ Character.Adic.prime (turned E e τ) = 𝔓 := by
  obtain ⟨τ, eq⟩ := exists_prime_turned e mem
  obtain ⟨g, hg⟩ := DeRhamLocal.chi_surjective (p := ℓ) (cyclo ℓ τ)⁻¹
  refine ⟨Periods.restrict e g * τ, ?_, (prime_turned_restrict_mul e g τ).trans eq⟩
  rw [map_mul, cyclo_restrict_eq, hg, inv_mul_cancel]

theorem exists_level (e : Ω →+* PadicAlgCl ℓ) (k : ℕ) (N₀ : Level Ω) {X : Set (WittVector ℓ (PadicAlgClosureIntegers₄ ℓ))} (hX : X.Finite)
    {Z : Set (𝓞 Ω)} (hZ : Z.Finite) : ∃ N₁ : Level Ω, N₁ ≤ N₀ ∧
      (∀ x ∈ X, ∀ τ, ∃ b, WittVector.map (ringOfIntegersToZbar (turned N₁.Fixed e τ)) b ≡ x [SMOD half ℓ k]) ∧
      ∀ a ∈ Z, ∀ τ, ∃ b, ringOfIntegersToZbar (turned N₁.Fixed e τ) b = ringOfIntegersToZbar e a := by
  have : Nonempty (Level Ω) := ⟨N₀⟩
  exact ((eventually_le_atBot N₀).and ((hX.eventually_all.2 fun x _ => eventually_exists_modEq e k x).and
    (hZ.eventually_all.2 fun a _ => eventually_exists_eq e a))).exists

theorem map_entries_descend {k : ℕ} {N₁ N₂ : Level Ω} {σ : 𝓞 N₁.Fixed →+* 𝓞 N₂.Fixed}
    (comm : ∀ a, algebraMap _ (𝓞 Ω) (σ a) = algebraMap _ _ a) {b : WittVector ℓ (𝓞 Ω)} (fixed : ∀ ν ∈ N₁, conj ν b = b)
    (γ : Gal(Ω/ℚ)) (j : Fin k) : σ (entries k (descend N₁ (conj γ b)) j) =
      AlgEquiv.restrictNormalHom N₂.Fixed γ • σ (entries k (descend N₁ (conj (1 : Gal(Ω/ℚ)) b)) j) := by
  apply RingOfIntegers.algebraMap.injective _ Ω
  rw [show ∀ z : 𝓞 N₂.Fixed, algebraMap _ (𝓞 Ω) (AlgEquiv.restrictNormalHom N₂.Fixed γ • z) = γ • algebraMap _ _ z from
    fun z => RingOfIntegers.ext (γ.restrictNormal_commutes _ z.1), comm, comm, entries_descend fixed, entries_descend fixed,
    one_smul]

variable [Registers G] (T : Tower K Ω G)

theorem exists_bands {M : Window.Models} (windows : Window.HasWindows G T.places M) (e : Ω →+* PadicAlgCl ℓ) (k : ℕ)
    (N₀ : Level Ω) {X : Set (WittVector ℓ (PadicAlgClosureIntegers₄ ℓ))} (hX : X.Finite) {Z : Set (𝓞 Ω)} (hZ : Z.Finite) :
    ∃ (N₁ : Level Ω) (W : ℝ → Stacks (Fin k → 𝓞 N₁.Fixed) (ℓ ^ k) G.points) (ι : Type) (_ : Finite ι)
      (A : ι → Set T.Place), N₁ ≤ N₀ ∧
      (∀ (m n : Type) [Fintype m] [Fintype n] (Ψ : Matrix m n (WittVector ℓ (𝓞 Ω))) (N : Level Ω) (B : ℝ), N₀ ≤ N →
        (∀ ν ∈ N, ∀ i j, conj ν (Ψ i j) = Ψ i j) →
        (∀ γ : Gal(Ω/ℚ), FreeRows (Ψ.map fun b => entries k (descend N₁ (conj γ b)))) →
        2 ^ 20 * ((Fintype.card m + Fintype.card n) * k * ℓ + 1) ≤ B → T.IsRegular (T.gauge N 1) 1 B fun x =>
          Registers.Point.filt ((W x.u).solutionGroupPoint (Ψ.map fun b => entries k (descend N₁ (conj (T.gal x.sheet) b))))) ∧
      (∀ i, MeasurableSet (A i)) ∧ (∀ᵐ v, T.prime v = ℓ → ∃ i, v ∈ A i) ∧
      ∀ B, T.IsBand ℓ B → (∃ i, B ⊆ A i) → ∃ τ : Gal(Ω/ℚ), cyclo ℓ τ = 1 ∧
        OnBand W (fun δ => G.pairingAt (δ • T.depth B)) (ringOfIntegersToZbar (turned N₁.Fixed e τ)) ∧
        (∀ x ∈ X, ∃ b, WittVector.map (ringOfIntegersToZbar (turned N₁.Fixed e τ)) b ≡ x [SMOD half ℓ k]) ∧
        ∀ a ∈ Z, ∃ b, ringOfIntegersToZbar (turned N₁.Fixed e τ) b = ringOfIntegersToZbar e a := by
  obtain ⟨N₁, le, inX, inZ⟩ := exists_level e k N₀ hX hZ
  obtain ⟨N₂, σ, comm, roots, roots'⟩ := exists_level_hasRoots ℓ k N₁
  have inj : Injective σ := fun a b eq => RingOfIntegers.algebraMap.injective _ Ω (by rw [← comm, eq, comm])
  obtain ⟨W⟩ := windows N₂.Fixed (T.emb.comp (algebraMap _ Ω))
  obtain ⟨A, meas, cover, depth⟩ := exists_sets ℓ T (T.places.field (T.emb.comp (algebraMap N₂.Fixed Ω)))
  refine ⟨N₁, stacksAt W inj ℓ k, _, inferInstance, A, le, fun m n _ _ Ψ N B le' fixed free large => ?_, meas, cover,
    fun B band ⟨𝔓, sub⟩ => ?_⟩
  · refine isRegular_filt_stacksAt_crude T 1 W inj (E := fun γ => Ψ.map fun b => entries k (descend N₁ (conj γ b))) free
      (fun γ a b j => map_entries_descend comm (fun ν h => fixed ν (le' (le h)) a b) γ j) (fun γ h => ?_) one_pos le_rfl
      (by rwa [one_pow, mul_one])
    refine Matrix.ext fun a b => ?_
    exact congrArg (fun x => entries k (descend N₁ x)) ((fixed γ h a b).trans (Witt.conj_one _).symm)
  obtain ⟨τ, one, eq⟩ := exists_prime_turned_cyclo e (𝔓 := 𝔓.1) ((𝔓.1.one_le_ord_algebraMap_iff (K := N₂.Fixed)
    (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)).1 (one_le_ord (pow_one _) 𝔓.2))
  have laws := onBand T W inj roots roots' (turned N₂.Fixed e τ) band (eq ▸ depth 𝔓 B band sub)
  rw [show (ringOfIntegersToZbar (turned N₂.Fixed e τ)).comp σ = ringOfIntegersToZbar (turned N₁.Fixed e τ) from
    RingHom.ext fun a => congrArg (fun z => ringOfIntegersToZbar e (τ • z)) (comm a)] at laws
  exact ⟨τ, one, laws, fun x hx => inX x hx τ, fun a ha => inZ a ha τ⟩

end GlobalDeRham
