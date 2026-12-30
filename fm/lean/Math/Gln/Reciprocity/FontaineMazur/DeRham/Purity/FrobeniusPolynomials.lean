import Gln.Reciprocity.FontaineMazur.Character.Galois
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Character.Reduction.Trace

noncomputable section

open NumberField IsDedekindDomain Polynomial Filter FontaineMazurTheory.Traces.Galois FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler
open scoped Pointwise

namespace FontaineMazurTheory.DeRham.Purity

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] {ℓ r : ℕ} [Fact ℓ.Prime]

def IsFrobeniusAt (𝔭 : HeightOneSpectrum (𝓞 K)) (σ : Gal(Ω/K)) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭.asIdeal ∧
    ∀ x : 𝓞 Ω, σ⁻¹ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓

variable (ρ : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ))

def NoStableSubspace : Prop :=
  ∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ),
    (∀ σ, ∀ v ∈ W, (ρ σ).val.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

def HasWeight (w : ℕ) : Prop :=
  ∀ᶠ 𝔭 in cofinite, ∀ σ, IsFrobeniusAt 𝔭 σ →
    ∀ α ∈ (ρ σ).val.charpoly.roots, IsPure (Ideal.absNorm 𝔭.asIdeal ^ w) α

def HasIntegralPolynomials : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* PadicAlgCl ℓ), ∀ᶠ 𝔭 in cofinite,
    ∃ P : E[X], (∀ n, IsIntegral ℤ (P.coeff n)) ∧ ∀ σ, IsFrobeniusAt 𝔭 σ → (ρ σ).val.charpoly = P.map j

def IsArithmeticOfWeight (w : ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* PadicAlgCl ℓ)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (P : HeightOneSpectrum (𝓞 K) → E[X]),
    HasPolynomials S ρ (fun 𝔭 => (P 𝔭).map j) ∧ (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) ∧
    ∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots,
      ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)

variable (K) in
theorem eventually_residueChar_notMem (bad : Finset ℕ) :
    ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 K) in cofinite, 𝔭.residueChar ∉ bad :=
  (primesAbove K bad).eventually_cofinite_notMem.mono fun _ => mt mem_primesAbove.2

theorem exists_smul_eq_of_liesOver [IsGalois K Ω] {I : Ideal (𝓞 K)} {𝔓 𝔔 : Ideal (𝓞 Ω)} [𝔓.IsPrime]
    [𝔔.IsPrime] (h : 𝔓.LiesOver I) (h' : 𝔔.LiesOver I) : ∃ γ : Gal(Ω/K), 𝔔 = γ • 𝔓 := by
  let : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  have : ContinuousSMul Gal(Ω/K) (𝓞 Ω) := continuousSMul_iff_stabilizer_isOpen.2 fun x =>
    Subgroup.isOpen_mono (fun _ h => RingOfIntegers.ext h) (stabilizer_isOpen_of_isIntegral (x : Ω))
  have : Algebra.IsInvariant (𝓞 K) (𝓞 Ω) Gal(Ω/K) := ⟨fun x fixed => by
    obtain ⟨a, eq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (x : Ω)).2
      fun τ => congrArg RingOfIntegers.val (fixed τ)
    have int : IsIntegral ℤ a := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap K Ω).injective).1
      (by rw [eq]; exact x.isIntegral_coe)
    exact ⟨⟨a, int⟩, RingOfIntegers.ext eq⟩⟩
  have : SMulCommClass Gal(Ω/K) (𝓞 K) (𝓞 Ω) := ⟨fun σ a x => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    exact congrArg (· * σ • x) (RingOfIntegers.ext (σ.commutes a))⟩
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 K) 𝔓 𝔔 (h.over.symm.trans h'.over)

variable [CharZero Ω] {𝔭 : HeightOneSpectrum (𝓞 K)} {σ σ' : Gal(Ω/K)} {bad : Finset ℕ} {w : ℕ}
  {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}

theorem eigenvalues_extendedTrace (σ : Gal(Ω/K)) :
    eigenvalues (extendedTrace ρ) (inclusion Ω K σ) = (ρ σ).val.charpoly.roots := by
  rw [← rangeRep_apply, ← eigenvalues_eq_roots _ (extendedTrace_eq ρ)]

theorem inclusion_mem_inertiaOutside (good : 𝔭.residueChar ∉ bad) {𝔓 : Ideal (𝓞 Ω)} (max : 𝔓.IsMaximal)
    (lies : 𝔓.LiesOver 𝔭.asIdeal) (mem : σ ∈ 𝔓.inertia Gal(Ω/K)) : inclusion Ω K σ ∈ inertiaOutside Ω bad :=
  inertia_le_inertiaOutside good 𝔭.residueChar_prime max (residueChar_mem lies) mem

variable {ρ} [IsGalois ℚ Ω]

variable (K Ω) in
theorem eventually_exists_isFrobeniusAt : ∀ᶠ 𝔭 in cofinite, ∃ (σ : Gal(Ω/K)) (φ : Gal(Ω/ℚ)),
    IsFrobeniusAt 𝔭 σ ∧ Primes.IsFrobenius 𝔭.residueChar φ ∧ φ ^ residueDegree 𝔭 = inclusion Ω K σ := by
  filter_upwards [eventually_residueChar_notMem K (Primes.ramified K)] with 𝔭 good
  obtain ⟨φ, hφ⟩ := exists_isFrobeniusOver Ω 𝔭
  obtain ⟨σ, eq, hσ⟩ := hφ.exists_pow_eq (Primes.not_dvd_discr 𝔭.residueChar_prime good)
  exact ⟨σ⁻¹, φ, hσ, hφ.imp fun _ h => ⟨h.1, residueChar_mem h.2.1, h.2.2⟩, eq⟩

theorem IsFrobeniusAt.apply_pow_eq (hσ : IsFrobeniusAt 𝔭 σ) (hσ' : IsFrobeniusAt 𝔭 σ')
    (h : IsPureTrace bad (inclusion Ω K).range w τ) (good : 𝔭.residueChar ∉ bad) (i : ℕ) :
    τ (inclusion Ω K σ ^ i) = τ (inclusion Ω K σ' ^ i) := by
  have : IsGalois K Ω := .tower_top_of_isGalois ℚ K Ω
  obtain ⟨𝔓, max, lies, acts⟩ := hσ
  obtain ⟨𝔔, max', lies', acts'⟩ := hσ'
  obtain ⟨γ, rfl⟩ := exists_smul_eq_of_liesOver lies' lies
  have mem := inclusion_mem_inertiaOutside (σ := γ⁻¹ * σ⁻¹ * γ * σ') good max' lies' fun x => by
    simpa [mul_smul, smul_sub] using
      𝔔.sub_mem (Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 (acts (γ • σ' • x))) (acts' (σ' • x))
  rw [← h.isTrace.conj _ ⟨γ, rfl⟩, ← inv_mul_mul_pow]
  refine h.apply_eq_of_coe_eq ?_
  rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow]
  refine congrArg (· ^ i) (QuotientGroup.eq.2 ?_)
  simpa only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc] using mem

theorem hasWeight_of_isPureTrace (h : IsPureTrace bad (inclusion Ω K).range w (extendedTrace ρ)) :
    HasWeight ρ w := by
  filter_upwards [eventually_exists_isFrobeniusAt K Ω, eventually_residueChar_notMem K bad]
  rintro 𝔭 ⟨σ', φ, hσ', hφ, eq⟩ good σ hσ
  rw [← eigenvalues_extendedTrace, eigenvalues_eq_of_forall (hσ.apply_pow_eq hσ' h good), ← eq,
    ← pow_residueDegree, ← pow_mul]
  exact h.pure ⟨𝔭.residueChar_prime, good, hφ⟩ _ ⟨σ', eq.symm⟩

variable (K Ω ℓ) in
def rationalTraces : AddSubmonoid (Gal(Ω/ℚ) → PadicAlgCl ℓ) where
  carrier := {τ | ∃ E : IntermediateField ℚ (PadicAlgCl ℓ), FiniteDimensional ℚ E ∧ ∀ᶠ 𝔭 in cofinite,
    ∃ Z : Multiset (PadicAlgCl ℓ), (∀ α ∈ Z, IsIntegral ℤ α) ∧ ∀ σ, IsFrobeniusAt 𝔭 σ → ∀ i : ℕ,
      τ (inclusion Ω K σ ^ i) ∈ E ∧ τ (inclusion Ω K σ ^ i) = (Z.map (· ^ i)).sum}
  zero_mem' := ⟨⊥, inferInstance, .of_forall fun _ => ⟨0, by simp⟩⟩
  add_mem' := by
    rintro τ τ' ⟨E, _, h⟩ ⟨E', _, h'⟩
    refine ⟨E ⊔ E', inferInstance, ?_⟩
    filter_upwards [h, h'] with 𝔭 ⟨Z, int, h⟩ ⟨Z', int', h'⟩
    refine ⟨Z + Z', fun α hα => (Multiset.mem_add.1 hα).elim (int α) (int' α), fun σ hσ i =>
      ⟨add_mem (le_sup_left (a := E) (h σ hσ i).1) (le_sup_right (b := E') (h' σ hσ i).1), ?_⟩⟩
    rw [Pi.add_apply, (h σ hσ i).2, (h' σ hσ i).2, Multiset.map_add, Multiset.sum_add]

theorem mem_rationalTraces (h : IsArithmetic bad (inclusion Ω K).range w τ) : τ ∈ rationalTraces K Ω ℓ := by
  obtain ⟨E, finite, mem⟩ := h.rational
  refine ⟨E, finite, ?_⟩
  filter_upwards [eventually_exists_isFrobeniusAt K Ω, eventually_residueChar_notMem K bad]
  rintro 𝔭 ⟨σ', φ, hσ', hφ, eq⟩ good
  have hφ : IsGoodFrobenius bad _ φ := ⟨𝔭.residueChar_prime, good, hφ⟩
  refine ⟨_, fun α hα => (h.pure hφ _ ⟨σ', eq.symm⟩ α hα).isIntegral, fun σ hσ i => ?_⟩
  rw [hσ.apply_pow_eq hσ' h.toIsPureTrace good, ← eq]
  exact ⟨pow_mul φ _ _ ▸ mem hφ _, h.isTrace.apply_pow ⟨σ', eq.symm⟩ i⟩

theorem hasIntegralPolynomials_of_mem (h : extendedTrace ρ ∈ rationalTraces K Ω ℓ) :
    HasIntegralPolynomials ρ := by
  obtain ⟨E, _, h⟩ := h
  refine ⟨E, inferInstance, .of_module_finite ℚ E, algebraMap E _, ?_⟩
  filter_upwards [h, eventually_exists_isFrobeniusAt K Ω] with 𝔭 ⟨Z, int, h⟩ ⟨σ, _, hσ, _⟩
  have roots {σ} (hσ : IsFrobeniusAt 𝔭 σ) := eigenvalues_eq fun i => (h σ hσ i).2
  have mem := (isTrace_extendedTrace ρ).coeff_mem ⟨σ, rfl⟩ E.toSubfield fun i => (h σ hσ i).1
  rw [roots hσ] at mem
  obtain ⟨P, eq⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := algebraMap E (PadicAlgCl ℓ))
    (Z.map (X - C ·)).prod).2 fun n => ⟨⟨_, mem n⟩, rfl⟩)
  refine ⟨P, fun n => ?_, fun σ hσ => ?_⟩
  · rw [← CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap E (PadicAlgCl ℓ)).injective, ← coeff_map, eq]
    have : (Z.map (X - C ·)).prod ∈ lifts (algebraMap (integralClosure ℤ (PadicAlgCl ℓ)) _) :=
      multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun α hα => ⟨X - C ⟨α, int α hα⟩, by simp⟩)
    obtain ⟨a, ha⟩ := (lifts_iff_coeff_lifts _).1 this n
    exact ha ▸ a.2
  · rw [eq, ← roots hσ, eigenvalues_extendedTrace]
    exact (IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _)

omit [NumberField K] [CharZero Ω] [IsGalois ℚ Ω] in
theorem NoStableSubspace.eq_one (irr : NoStableSubspace ρ)
    (h : ∀ g, (ρ (g * σ)).val.trace = (ρ g).val.trace) : ρ σ = 1 := by
  cases isEmpty_or_nonempty (Fin r)
  · exact Subsingleton.elim _ _
  have span := Linear.span_range_comp
    (Linear.IsSimple.span_eq_top (ρ := Linear.onColumns ((Units.coeHom _).comp ρ)) irr)
    Matrix.toLinAlgEquiv'.symm
  have := LinearMap.ext_on_range span (f := Matrix.traceLinearMap _ _ _ ∘ₗ .mulRight _ (ρ σ).val)
    (g := Matrix.traceLinearMap _ _ _) fun g => by simpa [Linear.onColumns] using h g
  exact Units.ext (Matrix.ext_iff_trace_mul_left.2 fun A => by simpa using LinearMap.congr_fun this A)

theorem NoStableSubspace.isArithmeticOfWeight (irr : NoStableSubspace ρ)
    (h : IsArithmetic bad (inclusion Ω K).range w (extendedTrace ρ)) : IsArithmeticOfWeight ρ w := by
  obtain ⟨E, _, _, j, poly⟩ := hasIntegralPolynomials_of_mem (mem_rationalTraces h)
  obtain ⟨S, finite, all⟩ := hasBasis_cofinite.eventually_iff.1 <| (eventually_residueChar_notMem K bad).and <|
    (eventually_exists_isFrobeniusAt K Ω).and <| Eventually.and (hasWeight_of_isPureTrace h.toIsPureTrace) poly
  obtain ⟨S, rfl⟩ := finite.exists_finset_coe
  choose! P int eq using fun 𝔭 (h𝔭 : 𝔭 ∉ S) => (all h𝔭).2.2.2
  refine ⟨E, inferInstance, inferInstance, j, S, P, fun 𝔭 h𝔭 𝔓 max lies =>
    ⟨fun σ hσ => irr.eq_one fun g => ?_, fun σ acts => eq 𝔭 h𝔭 _ ⟨𝔓, max, lies, acts⟩⟩, int, fun 𝔭 h𝔭 e => ?_⟩
  · rw [← extendedTrace_inclusion, ← extendedTrace_inclusion, map_mul,
      h.unramified _ (inclusion_mem_inertiaOutside (all h𝔭).1 max lies hσ)]
  · obtain ⟨-, ⟨σ, -, hσ, -⟩, pure, -⟩ := all h𝔭
    obtain ⟨e, rfl⟩ := exists_complexEmbedding j e
    rw [← Polynomial.map_map, ← eq 𝔭 h𝔭 σ hσ, (IsAlgClosed.splits _).roots_map, Multiset.forall_mem_map_iff]
    intro α hα
    rw [(pure σ hσ α hα).norm_eq_pow, Real.rpow_div_two_eq_sqrt _ (Nat.cast_nonneg _), Real.rpow_natCast]

end FontaineMazurTheory.DeRham.Purity
