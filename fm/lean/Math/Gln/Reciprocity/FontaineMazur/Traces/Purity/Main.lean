import Gln.Reciprocity.FontaineMazur.Traces.Purity.Statement
import Gln.Reciprocity.FontaineMazur.Traces.Purity.RestrictionOfScalars
import Gln.Reciprocity.FontaineMazur.Traces.Purity.Weights
import Gln.Reciprocity.FontaineMazur.DeRham.Purity.FrobeniusPolynomials

noncomputable section

open Finset Filter NumberField IsDedekindDomain FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.DeRham.Purity FontaineMazurTheory.Traces.Galois

namespace FontaineMazurTheory.Traces.Purity

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ (PadicAlgCl ℓ)}

theorem IsSmallInteger.sum {J : Type} [Fintype J] {B : ℝ} {a : J → PadicAlgCl ℓ}
    (h : ∀ j, IsSmallInteger E B (a j)) : IsSmallInteger E (Fintype.card J * B) (∑ j, a j) :=
  ⟨sum_mem fun j _ => (h j).1, .sum _ fun j _ => (h j).2, fun σ => by
    simpa using norm_sum_le_of_le univ fun j _ => (h j).3 σ⟩

theorem isTrace_top {G n : Type} [Group G] [Fintype n] [DecidableEq n] (M : G →* Matrix n n (PadicAlgCl ℓ)) :
    IsTrace ⊤ fun g => (M g).trace :=
  Linear.isTrace (M.comp (Subgroup.subtype ⊤)) (by simp) fun _ => rfl

theorem exists_isSummand_top [FiniteDimensional ℚ E] (U : UPlus) {n : Type} [Fintype n] [DecidableEq n]
    {M : Gal(Ω/ℚ) →* Matrix n n (PadicAlgCl ℓ)} (continuous : Continuous M) {first : ℕ}
    (unramified : UnramifiedFrom first M.ker) (moderate : Moderate E fun p => (M (Primes.frob Ω p)).trace) {χ}
    (irreducible : IsIrreducibleTrace ⊤ χ) (summand : IsSummand ⊤ χ fun g => (M g).trace) :
    ∃ bad w T, IsArithmetic bad ⊤ w T ∧ IsSummand ⊤ χ T := by
  classical
  obtain ⟨J, _, s, ⟨j, fixed⟩, lattice⟩ := exists_restriction M continuous
    (inertiaOutside_le_of_isClosed (bad := .range first) (isClosed_singleton.preimage continuous)
      fun p good prime => unramified p prime (by simpa using good))
  obtain ⟨bad, weights, T, arithmetic, total, -⟩ :=
    lattice.exists_sum (E := IntermediateField.normalClosure ℚ E (PadicAlgCl ℓ)) U <|
      moderate.imp (Fintype.card J) 0 <| .of_forall fun p _ B _ small => by
        rw [Real.rpow_zero, mul_one, Finset.sum_apply]
        exact .sum fun j => ⟨((s j).toRatAlgHom.comp E.val).fieldRange_le_normalClosure ⟨⟨_, small.1⟩, rfl⟩,
          small.2.map (s j).toIntAlgHom, fun σ => small.3 (σ.comp (s j))⟩
  have inside : IsSummand ⊤ (fun g => (M g).trace) (∑ j, fun g => s j (M g).trace) := by
    refine ⟨isTrace_top M, ?_⟩
    rw [← add_sum_erase _ _ (mem_univ j), funext fixed, add_sub_cancel_left]
    refine sum_induction _ _ (fun _ _ => .add) isTrace_zero fun j _ => ?_
    simp only [AddMonoidHom.map_trace]
    exact isTrace_top ((s j).mapMatrix.toMonoidHom.comp M)
  obtain ⟨r, ρ, eq⟩ := lattice.isTrace.exists_rep
  rw [total] at eq inside
  have coefficient : IsCoefficientOn ⊤ (∑ w ∈ weights, T w) (ρ.comp Subgroup.topEquiv.symm.toMonoidHom) :=
    ⟨Matrix.traceLinearMap .., fun g h => eq ⟨g, h⟩⟩
  obtain ⟨w, h⟩ := (coefficient.of_isSummand (summand.trans inside)).exists_isSummand irreducible (s := weights)
    (fun w => (arithmetic w).isTrace) fun g h => (eq ⟨g, h⟩).symm.trans (Finset.sum_apply ..)
  exact ⟨bad, w, _, arithmetic w, h⟩

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K Ω] {r : ℕ}
  {ρ : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ)} {j : F →+* PadicAlgCl ℓ} {exceptions : Set (HeightOneSpectrum (𝓞 K))}

variable (ρ j exceptions) in
structure HasSmallTraces : Prop where
  continuous : Continuous ρ
  ramified : {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
    ∃ σ ∈ 𝔓.inertia Gal(Ω/K), ρ σ ≠ 1}.Finite
  few : ∃ c < (1 : ℝ), ∀ᶠ X : ℝ in atTop, ({𝔭 ∈ exceptions | (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ X}.ncard : ℝ) ≤ X ^ c
  small : ∀ ε > (0 : ℝ), ∀ᶠ 𝔭 in cofinite, 𝔭 ∉ exceptions → ∀ σ, IsFrobeniusAt 𝔭 σ → ∃ a : 𝓞 F,
    j a = (ρ σ).val.trace ∧ house (a : F) ≤ Real.exp ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ε)

namespace HasSmallTraces

variable (h : HasSmallTraces ρ j exceptions)
include h

theorem moderate :
    Moderate j.toRatAlgHom.fieldRange fun p => ind (inclusion Ω K).range (extendedTrace ρ) (Primes.frob Ω p) := by
  let norm (𝔭 : HeightOneSpectrum (𝓞 K)) := Ideal.absNorm 𝔭.asIdeal
  refine ⟨norm '' exceptions, ?_, fun ε pos => ?_⟩
  · refine h.few.imp fun c => .imp_right fun few => few.mono fun X => le_trans ?_
    have finite : {𝔭 ∈ exceptions | (norm 𝔭 : ℝ) ≤ X}.Finite :=
      ((Ideal.finite_setOf_absNorm_le (S := 𝓞 K) ⌊X⌋₊).preimage (f := HeightOneSpectrum.asIdeal)
        fun _ _ _ _ => HeightOneSpectrum.ext).subset fun 𝔭 h => Nat.le_floor h.2
    exact Nat.cast_le.2 (le_of_eq_of_le (congrArg _ (Set.image_inter_preimage norm exceptions {p | p ≤ X}).symm)
      (Set.ncard_image_le finite))
  have := finiteIndex_of_isOpen_galois (H := (inclusion Ω K).range) (isOpenEmbedding_inclusion Ω K).isOpen_range
  obtain ⟨m, x, hx⟩ := exists_isTransversal (le_top (a := (inclusion Ω K).range))
  filter_upwards [eventually_mul_exp_le m 0 pos,
    Nat.cofinite_eq_atTop ▸ (Primes.ramified K).eventually_cofinite_notMem,
    Nat.cofinite_eq_atTop ▸ ((eventually_cofinite.1 (h.small _ (half_pos pos))).image norm).eventually_cofinite_notMem]
    with p room unramified large prime outside
  rw [hx.ind_eq (isTrace_extendedTrace ρ).conj]
  refine (IsSmallInteger.sum (B := Real.exp ((p : ℝ) ^ (ε / 2))) fun i => ?_).mono (by simpa using room)
  have frobenius := ((isGoodFrobenius_frob Ω prime unramified).conj (x i)).isFrobenius
  generalize (x i)⁻¹ * Primes.frob Ω p * x i = φ at frobenius
  by_cases mem : φ ∈ (inclusion Ω K).range
  swap
  · rw [extendedTrace_of_notMem ρ φ mem]
    exact ⟨zero_mem _, isIntegral_zero, by simp [Real.exp_nonneg]⟩
  obtain ⟨𝔭, rfl, above⟩ := exists_prime_below K prime frobenius
  have good := Primes.not_dvd_discr prime unramified
  have degree : residueDegree 𝔭 = 1 := Nat.dvd_one.1 ((above.pow_mem_iff good 1).1 (by rwa [pow_one]))
  have same : Ideal.absNorm 𝔭.asIdeal = 𝔭.residueChar := by rw [← pow_residueDegree, degree, pow_one]
  obtain ⟨σ, eq, acts⟩ := above.exists_pow_eq good
  rw [degree, pow_one] at eq
  by_contra no
  refine large ⟨𝔭, fun small => no ?_, same⟩
  obtain ⟨a, value, le⟩ := small (fun h => outside ⟨𝔭, h, same⟩) σ⁻¹ acts
  rw [eq, extendedTrace_inclusion, ← value, ← same]
  exact (isSmallInteger_map j a).mono le

theorem exists_isSummand (U : UPlus) {τ} (irreducible : IsIrreducibleTrace (inclusion Ω K).range τ)
    (summand : IsSummand (inclusion Ω K).range τ (extendedTrace ρ)) :
    ∃ bad w T, IsArithmetic bad (inclusion Ω K).range w T ∧ IsSummand (inclusion Ω K).range τ T := by
  have embedding := isOpenEmbedding_inclusion Ω K
  have isOpen : IsOpen ((inclusion Ω K).range : Set Gal(Ω/ℚ)) := embedding.isOpen_range
  have := finiteIndex_of_isOpen_galois isOpen
  obtain ⟨first, unramified⟩ := exists_unramifiedFrom_inducedKernel ρ h.ramified
  obtain ⟨m, M, continuous, le, coefficient, trace⟩ := exists_induced (N := inducedKernel ρ) isOpen (rangeRep ρ)
    (embedding.isEmbedding.toHomeomorph.comp_continuous_iff'.1
      ((Units.continuous_val.comp h.continuous).congr fun σ => (rangeRep_apply ρ σ).symm))
    ((Subgroup.normalCore_le _).trans <| by
      rintro _ ⟨σ, one, rfl⟩
      exact ⟨⟨_, σ, rfl⟩, (rangeRep_apply ρ σ).trans (congrArg Units.val one), rfl⟩)
    (extendedTrace_of_notMem ρ) (extendedTrace_eq ρ)
  obtain ⟨n, χ, blocks, total⟩ := (isTrace_top M).exists_eq_sum
  obtain ⟨b, inside⟩ := (coefficient.of_isSummand summand).exists_isSummand irreducible (s := univ)
    (fun b => (blocks b).1.isTrace.restrict le_top) fun g mem => by
      simpa only [res_of_mem mem, Finset.sum_apply] using congrFun total g
  obtain ⟨bad, w, T, arithmetic, part⟩ := exists_isSummand_top (E := j.toRatAlgHom.fieldRange) U continuous
    (unramified.mono le_rfl le) (by simpa only [trace] using h.moderate) (blocks b).1 (blocks b).2
  obtain ⟨bad', inertia, sub⟩ := ((eventually_inertiaOutside_le isOpen).and (eventually_ge_atTop bad)).exists
  exact ⟨bad', w, _, (arithmetic.mono sub).restrict le_top isOpen inertia, inside.trans (part.restrict le_top)⟩

theorem exists_hasWeight (U : UPlus) {s s' : ℕ} {π : Gal(Ω/K) →* GL (Fin s) (PadicAlgCl ℓ)}
    {π' : Gal(Ω/K) →* GL (Fin s') (PadicAlgCl ℓ)} (pos : 0 < s) (irreducible : NoStableSubspace π)
    (sum : ∀ σ, (ρ σ).val.trace = (π σ).val.trace + (π' σ).val.trace) : ∃ w, HasWeight π w := by
  have rest : extendedTrace ρ - extendedTrace π = extendedTrace π' := by
    funext g
    by_cases mem : g ∈ (inclusion Ω K).range
    · obtain ⟨σ, rfl⟩ := mem
      simp only [Pi.sub_apply, extendedTrace_inclusion, sum, add_sub_cancel_left]
    · simp only [Pi.sub_apply, extendedTrace_of_notMem _ g mem, sub_self]
  obtain ⟨bad, w, T, arithmetic, summand⟩ := h.exists_isSummand U
    (isIrreducibleTrace_extendedTrace pos irreducible) ⟨isTrace_extendedTrace π, rest ▸ isTrace_extendedTrace π'⟩
  exact ⟨w, hasWeight_of_isPureTrace (arithmetic.toIsPureTrace.of_isSummand summand)⟩

end HasSmallTraces

theorem integralTracesImplyPurity (U : UPlus) : IntegralTracesImplyPurity := by
  intro K E _ _ _ _ ℓ _ j r ρ exceptions _ continuous ramified few small s s' π π' pos irreducible sum
  have galois (Ω : Type) [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω] : IsGalois ℚ Ω :=
    have : IsAlgClosure ℚ Ω := .ofAlgebraic ℚ K Ω
    inferInstance
  have := galois (AlgebraicClosure K)
  refine (HasSmallTraces.exists_hasWeight ⟨continuous, ramified, few, small⟩ U pos irreducible sum).imp
    fun w h => h.mono fun 𝔭 h σ hσ α mem => ⟨(h σ hσ α mem).isIntegral, fun z root => ?_⟩
  obtain ⟨e, rfl⟩ := exists_embedding (h σ hσ α mem).isIntegral (Polynomial.mem_aroots.1 root).2
  exact_mod_cast (h σ hσ α mem).norm_sq e

end FontaineMazurTheory.Traces.Purity
