import Gln.Motives.Weights.Statement
import Gln.Motives.AbelianVarieties.Weights.NumberField.GaloisGroup
import Gln.GaussianModel.Foundations.MotivesFromCodes
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Calculus

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace AbelianMotives.ModelBaseHypothesis
open NumberField Filter Polynomial Weights.Statement Weights.Field
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.SlidingFunctions (normOf IsFrobAt InInertiaAt SmallTraces)
open GaussianFoundations.SlidingFunctions.Systems (usual)

theorem usual_of_densityOne {P : ℕ → Prop} (h : DensityOne (fun p : Nat.Primes => p.val) fun p => P p.val) :
    ∀ᶠ p in usual, P p := by
  rw [densityOne_iff tendsto_primeVal] at h
  have card (x : ℕ) : ({p : Nat.Primes | p.val ≤ x ∧ ¬ P p.val}.ncard : ℝ) = {p | ¬ P p ∧ p.Prime ∧ p ≤ x}.ncard := by
    rw [← Set.ncard_image_of_injective _ Nat.Primes.coe_nat_injective]
    congr 2
    ext p
    constructor
    · rintro ⟨q, ⟨a, b⟩, rfl⟩
      exact ⟨b, q.2, a⟩
    · rintro ⟨a, b, c⟩
      exact ⟨⟨p, b⟩, ⟨c, a⟩, rfl⟩
  have up : (fun x : ℕ => ({p : Nat.Primes | p.val ≤ x}.ncard : ℝ)) =O[atTop] fun x => (x : ℝ) / Real.log x := by
    refine .of_bound (Real.log 4 + 1) ?_
    filter_upwards [(Chebyshev.eventually_primeCounting_le one_pos).natCast_atTop] with x hx
    rw [Nat.floor_natCast, mul_div_assoc] at hx
    refine le_trans ?_ (hx.trans (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (by positivity)))
    rw [Real.norm_natCast, Nat.cast_le, ← Nat.primesLE_card_eq_primeCounting, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn Subtype.val (fun p m => Nat.mem_primesLE.2 ⟨m, p.2⟩)
      Subtype.val_injective.injOn (Finset.finite_toSet _)
  exact Filter.mem_comk.2 ((h.congr_left card).trans_isBigO up)

variable {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V] {θ C : ℝ} {p : ℕ}

theorem smallRoots_of_isFrobAt {k : IntermediateField ℚ Qbar} [NumberField k] (ρ : Representation ℚ_[ℓ] k.fixingSubgroup V)
    (cont : IsContinuous ρ)
    (unram : ∀ᶠ q : ℕ in atTop, q.Prime → ∀ τ : k.fixingSubgroup, IsInertia q τ.1 → ρ τ = 1)
    (small : DensityOne (fun q : Nat.Primes => q.val) fun q =>
      ∀ τ : k.fixingSubgroup, IsFrobenius q.val τ.1 → SmallTrace (ρ τ) (C * (q.val : ℝ) ^ θ))
    (hp : p.Prime) (ne : p ≠ ℓ) (good : ∀ τ, IsInertia p τ → ∃ h : τ ∈ k.fixingSubgroup, ρ ⟨τ, h⟩ = 1)
    {𝔭 : Place k} (m : (p : 𝓞 k) ∈ 𝔭.asIdeal) {σ : k.fixingSubgroup} (f : IsFrobAt 𝔭 σ) :
    SmallRoots (ρ σ) ((normOf 𝔭 : ℝ) ^ θ) := by
  obtain ⟨d, ⟨b⟩⟩ : ∃ d, Nonempty (Module.Basis (Fin d) ℚ_[ℓ] V) := ⟨_, ⟨Module.finBasis _ _⟩⟩
  obtain ⟨A, hA⟩ : ∃ A : k.fixingSubgroup →ₜ* Matrix (Fin d) (Fin d) ℚ_[ℓ], ∀ τ, A τ = LinearMap.toMatrix b b (ρ τ) :=
    ⟨⟨⟨⟨fun τ => LinearMap.toMatrix b b (ρ τ), by simp⟩, by simp [LinearMap.toMatrix_mul]⟩,
      continuous_matrix fun i j => (cont (b j) (b.coord i)).congr fun τ => (LinearMap.toMatrix_apply b b (ρ τ) i j).symm⟩,
      fun _ => rfl⟩
  have one (τ) (h : ρ τ = 1) : A τ = 1 := by rw [hA, h, LinearMap.toMatrix_one]
  have tr (τ) : (A τ).trace = LinearMap.trace ℚ_[ℓ] V (ρ τ) := by rw [hA, LinearMap.trace_eq_matrix_trace _ b]
  have sm : SmallTraces A θ := by
    refine ⟨C, GaussianFoundations.SlidingFunctions.Systems.Densities.densityOne_iff.2 ((usual_of_densityOne (P := fun q =>
      ∀ τ : k.fixingSubgroup, IsFrobenius q τ.1 → SmallTrace (ρ τ) (C * (q : ℝ) ^ θ)) small).mono ?_)⟩
    rintro _ h 𝔮 rfl τ g
    rw [tr]
    exact h τ (GaussianFoundations.SlidingFunctions.Systems.isFrobenius_normOf g)
  have un : ∀ᶠ 𝔮 in cofinite, ∀ τ, InInertiaAt 𝔮 τ → A τ = 1 := by
    refine ((tendsto_below (K := k)).eventually unram).mono ?_
    rintro 𝔮 h τ ⟨𝔓, i, o, g⟩
    exact one τ (h (below_prime 𝔮) τ ⟨𝔓, i, by simpa using o.1.le (below_mem 𝔮), g⟩)
  obtain ⟨S, -, e⟩ := GaussianFoundations.Fourth.basics.semisimplify k ℓ d A un ⟨θ, sm⟩
  obtain ⟨Q, poly, le⟩ := GaussianFoundations.Fourth.integer_traces k ℓ S 𝔭
    ⟨p, ⟨hp, ne, fun {τ} i => (good τ i).imp fun h e' => (e _).2.2 (one _ e')⟩, m⟩
  have eq : (ρ σ).charpoly = Q.map (Int.castRingHom _) := by
    rw [← poly σ f, (e σ).2.1, hA, LinearMap.charpoly_toMatrix]
  have Q0 : Q ≠ 0 := by
    rintro rfl
    exact (ρ σ).charpoly_monic.ne_zero (by simpa using eq)
  exact ⟨Q, eq, fun z hz => le θ (by simpa only [SmallTraces, (e _).1] using sm) z (mem_aroots.2 ⟨Q0, hz⟩)⟩

theorem smallRoots_of_isOpen {H : Subgroup AbsoluteGaloisGroupOfRationals} (o : IsOpen (H : Set AbsoluteGaloisGroupOfRationals)) (ρ : Representation ℚ_[ℓ] H V)
    (cont : IsContinuous ρ)
    (unram : ∀ᶠ q : ℕ in atTop, q.Prime → ∀ τ : H, IsInertia q τ.1 → ρ τ = 1)
    (small : DensityOne (fun q : Nat.Primes => q.val) fun q =>
      ∀ τ : H, IsFrobenius q.val τ.1 → SmallTrace (ρ τ) (C * (q.val : ℝ) ^ θ))
    (hp : p.Prime) (ne : p ≠ ℓ) (good : ∀ τ, IsInertia p τ → ∃ h : τ ∈ H, ρ ⟨τ, h⟩ = 1)
    {σ : H} (f : IsFrobenius p σ.1) : SmallRoots (ρ σ) ((p : ℝ) ^ θ) := by
  obtain ⟨k, _, rfl⟩ := GaussianFoundations.SlidingFunctions.Systems.exists_field o
  obtain ⟨𝔭, e, g⟩ := GaussianFoundations.SlidingFunctions.Systems.exists_degree_one hp f σ.2
  have := smallRoots_of_isFrobAt ρ cont unram small hp ne good ((natCast_mem_iff hp 𝔭).2 (below_eq_of_placeNorm_eq hp e)) g
  rwa [e] at this

theorem smallRoots_of_isOpen_of_eventually {H : Subgroup AbsoluteGaloisGroupOfRationals} (o : IsOpen (H : Set AbsoluteGaloisGroupOfRationals)) (ρ : Representation ℚ_[ℓ] H V)
    (cont : IsContinuous ρ)
    (unram : ∀ᶠ q : ℕ in atTop, q.Prime → ∀ τ : H, IsInertia q τ.1 → ρ τ = 1)
    (small : ∀ᶠ q : ℕ in atTop, q.Prime → ∀ τ : H, IsFrobenius q τ.1 → SmallTrace (ρ τ) (C * (q : ℝ) ^ θ))
    (hp : p.Prime) (ne : p ≠ ℓ) (good : ∀ τ, IsInertia p τ → ∃ h : τ ∈ H, ρ ⟨τ, h⟩ = 1)
    {σ : H} (f : IsFrobenius p σ.1) : SmallRoots (ρ σ) ((p : ℝ) ^ θ) :=
  smallRoots_of_isOpen o ρ cont unram
    (densityOne_of_eventually tendsto_primeVal ((tendsto_primeVal.eventually small).mono fun q h => h q.2)) hp ne good f

theorem mostPrimesBoundEveryPrime_holds (ℓ p₀ : ℕ) [Fact ℓ.Prime] : Weights.Statement.MostPrimesBoundEveryPrime ℓ p₀ := by
  rintro V _ _ _ ρ θ gal ⟨-, C, small⟩ p σ ⟨hp, -, ne, good⟩ f
  exact smallRoots_of_isOpen (H := ⊤) (C := C) isOpen_univ (ρ.comp (⊤ : Subgroup AbsoluteGaloisGroupOfRationals).subtype)
    (fun v l => (gal.continuous v l).comp continuous_subtype_val) (gal.unramified.mono fun q h hq τ => h hq τ.1)
    (densityOne_mono tendsto_primeVal small (.of_forall fun q h τ => h τ.1)) hp ne (fun τ i => ⟨trivial, good τ i⟩)
    (σ := ⟨σ, trivial⟩) f

section
variable {K : Type} [Field K] [NumberField K]

variable (K) in
theorem exists_image : ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k) (e : K ≃+* k), ∀ x, (e x : Qbar) = embed K x :=
  ⟨(embed K).toRatAlgHom.fieldRange, .of_ringEquiv K _ (embed K).toRatAlgHom.equivFieldRange.toRingEquiv,
    (embed K).toRatAlgHom.equivFieldRange.toRingEquiv, fun _ => rfl⟩

variable {k : IntermediateField ℚ Qbar} {e : K ≃+* k}

theorem fixingSubgroup_image (he : ∀ x, (e x : Qbar) = embed K x) : k.fixingSubgroup = (toQ K).range := by
  ext τ
  rw [mem_range_toQ, IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h x => h _ (he x ▸ (e x).2), fun h x m => ?_⟩
  have := h (e.symm ⟨x, m⟩)
  rwa [← he, RingEquiv.apply_symm_apply] at this

theorem exists_isFrobAt [NumberField k] (he : ∀ x, (e x : Qbar) = embed K x) {v : Place K} {σ : NumberFieldGaloisGroup K} (f : IsFrobeniusAt v σ)
    (m : toQ K σ ∈ k.fixingSubgroup) : ∃ 𝔭 : Place k, normOf 𝔭 = ResidueFieldSize v ∧ IsFrobAt 𝔭 ⟨toQ K σ, m⟩ := by
  obtain ⟨P, hP, hl, h⟩ := f
  let 𝔓 : Ideal (𝓞 Qbar) := P.comap (intEquiv K).symm
  have mem (x) : intEquiv K x ∈ 𝔓 ↔ x ∈ P := by rw [Ideal.mem_comap, RingEquiv.symm_apply_apply]
  have hv : (below v : 𝓞 Qbar) ∈ 𝔓 := Ideal.mem_comap.2 (by simpa using hl.1.le (below_mem v))
  let 𝔭 : Place k := placeOf (algebraMap (𝓞 k) (𝓞 Qbar)) 𝔓 (below_prime v) hv
  let ε : 𝓞 K →+* 𝓞 k := (RingOfIntegers.mapRingEquiv e).toRingHom
  have key (x) : algebraMap (𝓞 k) (𝓞 Qbar) (ε x) = intEquiv K (algebraMap _ _ x) := RingOfIntegers.ext (he (x : K))
  have eq : v.asIdeal = 𝔭.asIdeal.comap ε := by
    ext x
    change _ ↔ algebraMap (𝓞 k) (𝓞 Qbar) (ε x) ∈ 𝔓
    rw [key, mem, hl.1, Ideal.mem_comap]
  have n : normOf 𝔭 = ResidueFieldSize v := by
    change ResidueFieldSize 𝔭 = ResidueFieldSize v
    rw [norm_eq_card_residueField, norm_eq_card_residueField]
    exact (Nat.card_eq_of_bijective (Ideal.quotientMap 𝔭.asIdeal ε eq.le)
      ⟨Ideal.quotientMap_injective' eq.ge, Ideal.quotientMap_surjective (RingOfIntegers.mapRingEquiv e).surjective⟩).symm
  refine ⟨𝔭, n, 𝔓, inferInstance, ⟨rfl⟩, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := (intEquiv K).surjective x
  change toQ K σ • intEquiv K x - intEquiv K x ^ normOf 𝔭 ∈ 𝔓
  rw [n, toQ_smul, ← map_pow, ← map_sub, mem]
  exact h x

end

theorem firstWeightTheoremNumberField_of_prime (ℓ p₀ : ℕ) [Fact ℓ.Prime] : Weights.Statement.MostPrimesBoundEveryPrimeNumberField ℓ p₀ := by
  rintro K V _ _ _ _ _ ρ θ gal ⟨-, C, small⟩ v σ ⟨p, hp, -, ne, m, hd, good⟩ f
  obtain ⟨k, _, e, he⟩ := exists_image K
  have fix := fixingSubgroup_image he
  obtain ⟨s, hs⟩ : ∃ s : k.fixingSubgroup →* NumberFieldGaloisGroup K, ∀ τ, toQ K (s τ) = τ.1 :=
    ⟨((MulEquiv.subgroupCongr fix).trans (MonoidHom.ofInjective toQ_injective).symm).toMonoidHom,
      fun τ => MonoidHom.apply_ofInjective_symm toQ_injective (MulEquiv.subgroupCongr fix τ)⟩
  have cs : Continuous s :=
    (isOpenEmbedding_toQ K).isInducing.continuous_iff.2 (continuous_subtype_val.congr fun τ => (hs τ).symm)
  have ms : toQ K σ ∈ k.fixingSubgroup := fix.ge ⟨σ, rfl⟩
  obtain ⟨𝔭, n, g⟩ := exists_isFrobAt he f ms
  have un : ∀ᶠ q : ℕ in atTop, q.Prime → ∀ τ : k.fixingSubgroup, IsInertia q τ.1 → ρ (s τ) = 1 := by
    have := ((eventually_cofinite.1 gal.unramified).image below).eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at this
    refine this.mono fun q h hq τ i => ?_
    obtain ⟨u, hu, j⟩ := of_isInertia_toQ hq (σ := s τ) (by rwa [hs])
    by_contra c
    exact h ⟨u, fun a => c (a _ j), hu⟩
  have sm : DensityOne (fun q : Nat.Primes => q.val) fun q =>
      ∀ τ : k.fixingSubgroup, IsFrobenius q.val τ.1 → SmallTrace (ρ (s τ)) (C * (q.val : ℝ) ^ θ) := by
    refine densityOne_mono tendsto_primeVal (densityOne_primes small) (.of_forall fun q h τ i => ?_)
    obtain ⟨u, hu, j⟩ := of_isFrobenius_toQ q.2 (σ := s τ) (by rwa [hs])
    rw [← hu]
    exact h u hu _ j
  have gd (τ) (i : IsInertia p τ) : ∃ h : τ ∈ k.fixingSubgroup, ρ (s ⟨τ, h⟩) = 1 := by
    have h : τ ∈ k.fixingSubgroup := fix.ge (inertia_mem_range hp hd i)
    obtain ⟨u, hu, j⟩ := of_isInertia_toQ hp (σ := s ⟨τ, h⟩) (by rwa [hs])
    exact ⟨h, good u ((natCast_mem_iff hp u).2 hu) _ j⟩
  have lies : (p : 𝓞 k) ∈ 𝔭.asIdeal :=
    (natCast_mem_iff hp 𝔭).2 ((congrArg Nat.minFac n).trans ((natCast_mem_iff hp v).1 m))
  have : SmallRoots (ρ (s ⟨toQ K σ, ms⟩)) ((normOf 𝔭 : ℝ) ^ θ) :=
    smallRoots_of_isFrobAt (C := C) (ρ.comp s) (fun x l => (gal.continuous x l).comp cs) un sm hp ne gd lies g
  rwa [n, toQ_injective (hs ⟨toQ K σ, ms⟩)] at this

end AbelianMotives.ModelBaseHypothesis
