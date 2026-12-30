import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurePairs
import Gln.Reciprocity.FontaineMazur.DeRham.Main
import Gln.Reciprocity.FontaineMazur.Automorphy.Galois.Realisation

set_option synthInstance.maxHeartbeats 200000

open NumberField IsDedekindDomain Filter Matrix

namespace ReciprocityAllWeights.WeightMonodromy₂

open FontaineMazurTheory FontaineMazurTheory.Traces.Galois FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.DeRham FontaineMazurTheory.DeRham.Purity FontaineMazurTheory.DeRham.Kummer FontaineMazurTheory.Automorphy.Completion

variable {Ω K : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Field K] [NumberField K] [Algebra K Ω] {ℓ r : ℕ} [Fact ℓ.Prime]
  {ρ : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem exists_twist (cont : Continuous ρ) (ramified : {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ σ ∈ 𝔓.inertia Gal(Ω/K), ρ σ ≠ 1}.Finite) (deRham : CoefficientsIn (ℓ := ℓ) ⊤ ρ) :
    ∃ t : ℕ, ∀ χ, IsIrreducibleTrace (inclusion Ω K).range χ → IsSummand (inclusion Ω K).range χ (extendedTrace (tateTwist ρ t)) →
      ∃ bad w, IsArithmetic bad (inclusion Ω K).range w χ := by
  obtain ⟨n, M, contM, unramified, periods, coeff⟩ := deRham.exists_lattice le_top cont ramified
  obtain ⟨t, integral⟩ := (latticesAreIntegral.hasIntegralTwist contM unramified periods).exists_hasIntegralTraces
  obtain ⟨c, eq⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 coeff
  have whole : IsCoefficientOn (inclusion Ω K).range (extendedTrace (tateTwist ρ t)) (overClosure (scale (normCharacter Ω ℓ ^ t) M)) :=
    ⟨∑ a, c a • Matrix.entryLinearMap _ _ a.1 a.2, by
      rintro _ ⟨σ, rfl⟩
      rw [extendedTrace_inclusion, val_tateTwist, Matrix.trace_smul, ← congrFun eq σ]
      simp [Finset.mul_sum, mul_left_comm, algebraMap_coe]⟩
  refine ⟨t, fun χ irr summand => ?_⟩
  obtain ⟨bad, w, τ, arithmetic, part⟩ := integral.exists_isSummand uPlus (isOpenEmbedding_inclusion Ω K).isOpen_range irr (whole.of_isSummand summand)
  exact ⟨bad, w, arithmetic.of_isSummand part⟩

def OneModulus (ρ : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ)) : Prop :=
  ∃ σ : PadicAlgCl ℓ →+* ℂ, ∃ᶠ 𝔭 : HeightOneSpectrum (𝓞 K) in cofinite, ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
    ∀ g : Gal(Ω/K), (∀ x : 𝓞 Ω, g • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
    ∀ α β, (ρ g⁻¹).val.charpoly.IsRoot α → (ρ g⁻¹).val.charpoly.IsRoot β → ‖σ α‖ = ‖σ β‖

theorem OneModulus.twist (h : OneModulus ρ) (t : ℕ) : OneModulus (tateTwist ρ t) := by
  refine h.imp fun σ h => h.mono fun 𝔭 k 𝔓 max lies g acts α β hα hβ => ?_
  have ne := ((((Group.isUnit (inclusion Ω K g⁻¹)).map (normCharacter Ω ℓ)).map (toClosure ℓ)).pow t).ne_zero
  rw [val_tateTwist] at hα hβ
  obtain ⟨a, ha, rfl⟩ := exists_root_of_smul ne hα
  obtain ⟨b, hb, rfl⟩ := exists_root_of_smul ne hβ
  rw [map_mul, map_mul, norm_mul, norm_mul, k 𝔓 max lies g acts a b ha hb]

theorem OneModulus.isArithmetic (h : OneModulus ρ) (pos : 0 < r)
    (each : ∀ χ, IsIrreducibleTrace (inclusion Ω K).range χ → IsSummand (inclusion Ω K).range χ (extendedTrace ρ) →
      ∃ bad w, IsArithmetic bad (inclusion Ω K).range w χ) : ∃ bad w, IsArithmetic bad (inclusion Ω K).range w (extendedTrace ρ) := by
  obtain ⟨n, χ, parts, sum⟩ := (isTrace_extendedTrace ρ).exists_eq_sum
  choose bad w ar using fun i => each (χ i) (parts i).1 (parts i).2
  replace ar (i) := (ar i).mono (Finset.le_sup (f := bad) (Finset.mem_univ i))
  obtain ⟨σ, h⟩ := h
  obtain ⟨v, same, good, unramified⟩ := (h.and_eventually (tendsto_residueChar.eventually
    ((Finset.univ.sup bad).eventually_cofinite_notMem.and (eventually_not_dvd_discr K)))).exists
  obtain ⟨φ, hφ⟩ := exists_isFrobeniusOver Ω v
  obtain ⟨g, pow, 𝔓, max, lies, acts⟩ := hφ.exists_pow_eq unramified
  have mem : φ ^ residueDegree v ∈ (inclusion Ω K).range := ⟨_, pow.symm⟩
  have roots : eigenvalues (extendedTrace ρ) (φ ^ residueDegree v) = (ρ g⁻¹).val.charpoly.roots := eigenvalues_eq fun i => by
    rw [pow, ← map_pow, extendedTrace_inclusion, map_pow, Units.val_pow_eq_pow_val, Linear.trace_pow]
  have root (i) : ∃ α, (ρ g⁻¹).val.charpoly.IsRoot α ∧ ‖σ α‖ ^ 2 = (v.residueChar ^ (residueDegree v * w i) : ℕ) := by
    obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero (s := eigenvalues (χ i) (φ ^ residueDegree v)) fun zero =>
      (parts i).1.one_ne_zero (by simpa [zero] using (parts i).2.left.apply_pow mem 0)
    exact ⟨α, Polynomial.isRoot_of_mem_roots (roots ▸ Multiset.mem_of_le ((parts i).2.eigenvalues_le mem) hα),
      ((ar i).pure (isGoodFrobenius_of_over hφ good) _ mem α hα).norm_sq σ⟩
  have equal (i j) : w i = w j := by
    obtain ⟨α, hα, a⟩ := root i
    obtain ⟨β, hβ, b⟩ := root j
    rw [same 𝔓 max lies g acts α β hα hβ, b, Nat.cast_inj] at a
    exact Nat.eq_of_mul_eq_mul_left (residueDegree_pos v) (Nat.pow_right_injective v.residueChar_prime.two_le a.symm)
  obtain ⟨i⟩ : Nonempty (Fin n) := by
    by_contra! empty
    have one := extendedTrace_inclusion ρ 1
    rw [sum, Finset.univ_eq_empty, Finset.sum_empty, map_one ρ] at one
    have zero : (0 : PadicAlgCl ℓ) = r := by simpa using one
    exact pos.ne' (Nat.cast_eq_zero.1 zero.symm)
  refine ⟨Finset.univ.sup bad, w i, ?_⟩
  rw [sum]
  exact Finset.sum_induction_nonempty _ (IsArithmetic _ _ (w i)) (fun _ _ => IsArithmetic.add) ⟨i, Finset.mem_univ i⟩ fun j _ => equal j i ▸ ar j

theorem exists_isArithmetic (cont : Continuous ρ) (pos : 0 < r) (ramified : {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ σ ∈ 𝔓.inertia Gal(Ω/K), ρ σ ≠ 1}.Finite) (deRham : CoefficientsIn (ℓ := ℓ) ⊤ ρ) (h : NoStableSubspace ρ ∨ OneModulus ρ) :
    ∃ t bad w, IsArithmetic bad (inclusion Ω K).range w (extendedTrace (tateTwist ρ t)) := by
  obtain ⟨t, each⟩ := exists_twist cont ramified deRham
  exact ⟨t, h.elim (fun irr => each _ (isIrreducibleTrace_extendedTrace pos (irr.twist t)) ⟨isTrace_extendedTrace _, by rw [sub_self]; exact isTrace_zero⟩)
    fun h => (h.twist t).isArithmetic pos each⟩

end ReciprocityAllWeights.WeightMonodromy₂
