import Gln.Reciprocity.FontaineMazur.Local.Parameters.Statement
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Basic
import Gln.Reciprocity.FontaineMazur.Local.Parameters.HaarMean
import Gln.Reciprocity.FontaineMazur.Character.Galois

open Filter Topology Polynomial NumberField FontaineMazurTheory.Character
open scoped Matrix

namespace FontaineMazurTheory.Local.Parameters

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ r w : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}
  {p : Nat.Primes} {𝔓 : PrimeAbove Ω p} {φ : 𝔓.group}

theorem eventually_good (bad : Finset ℕ) : ∀ᶠ p : Nat.Primes in cofinite, (p : ℕ) ∉ bad :=
  Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually bad.eventually_cofinite_notMem

theorem HasDegree.isGoodFrobenius (h : HasDegree 1 φ) (good : (p : ℕ) ∉ bad) : IsGoodFrobenius bad p φ.val :=
  ⟨p.2, good, 𝔓.ideal, 𝔓.isMaximal, 𝔓.mem, fun x => by simpa using h x⟩

theorem HasDegree.mem_inertiaOutside (h : HasDegree 0 φ) (good : (p : ℕ) ∉ bad) : φ.val ∈ inertiaOutside Ω bad :=
  inertia_le_inertiaOutside good p.2 𝔓.isMaximal 𝔓.mem (isFrobeniusPow_zero.1 h)

theorem exists_matrices (h : IsIrreducibleTrace ⊤ τ) : ∃ r > 0, ∃ ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ),
    (fun g => (ρ g).trace) = τ ∧ Submodule.span (PadicAlgCl ℓ) (.range ρ) = ⊤ ∧ (Continuous τ → Continuous ρ) ∧
      ∀ s, (∀ g, τ (g * s) = τ g) → ρ s = 1 := by
  obtain ⟨r, pos, ρ₀, span, eq⟩ := h.exists_rep
  let ρ := ρ₀.comp Subgroup.topEquiv.symm.toMonoidHom
  replace eq g : τ g = (ρ g).trace := eq ⟨g, trivial⟩
  replace span : Submodule.span (PadicAlgCl ℓ) (.range ρ) = ⊤ := (congrArg _ (Subgroup.topEquiv.symm.surjective.range_comp ρ₀)).trans span
  have comb A : ∃ c : Gal(Ω/ℚ) →₀ PadicAlgCl ℓ, ∀ g, (A * ρ g).trace = ∑ x ∈ c.support, c x * τ (x * g) := by
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (span ▸ Submodule.mem_top (x := A))
    exact ⟨c, by simp [Finsupp.sum, Finset.sum_mul, eq]⟩
  choose c entry using fun i j => comb (.single j i 1)
  simp only [Matrix.trace_single_mul, one_smul] at entry
  refine ⟨r, pos, ρ, (funext eq).symm, span, fun cont => continuous_matrix fun i j => ?_, fun s k => ?_⟩
  · simp only [entry]; fun_prop
  · rw [← map_one ρ]; ext i j; simp only [entry, k, mul_one]

theorem eigenvalues_trace (ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) (g) :
    eigenvalues (fun g => (ρ g).trace) g = (ρ g).charpoly.roots :=
  eigenvalues_eq_roots (H := ⊤) (τ := fun g => (ρ g).trace) (ρ.comp (Subgroup.subtype _)) (fun _ => rfl) ⟨g, trivial⟩

variable {ρ : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem IsIrreducibleArithmetic.isIrreducibleTrace (h : IsIrreducibleArithmetic ρ w) : IsIrreducibleTrace ⊤ fun g => (ρ g).val.trace :=
  isIrreducibleTrace_of_irreducible h.pos ((Units.coeHom _).comp (ρ.comp (Subgroup.subtype _)))
    (fun W k => h.irreducible W fun g => k ⟨g, trivial⟩) (by simp) fun _ => rfl

theorem IsIrreducibleArithmetic.isArithmetic (h : IsIrreducibleArithmetic ρ w) : ∃ bad, IsArithmetic bad ⊤ w fun g => (ρ g).val.trace := by
  obtain ⟨E, _, _, j, poly⟩ := h.polynomials
  obtain ⟨S, fin, poly⟩ := hasBasis_cofinite.eventually_iff.1 poly
  let bad := insert ℓ (fin.toFinset.image fun p : Nat.Primes => (p : ℕ))
  have out {p : Nat.Primes} (good : (p : ℕ) ∉ bad) : p ∈ Sᶜ := fun m =>
    good (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (fin.mem_toFinset.2 m)))
  let R := (Units.coeHom _).comp ρ
  have tr : IsTrace ⊤ fun g => (R g).trace := ⟨by simp, r, R.comp (Subgroup.subtype _), fun _ => rfl⟩
  have inertia : inertiaOutside Ω bad ≤ ρ.ker := inertiaOutside_le_of_isClosed (isClosed_eq h.continuous continuous_const)
    fun p good hp 𝔓 max mem g m =>
      let 𝔓 : PrimeAbove Ω ⟨p, hp⟩ := ⟨𝔓, max, mem⟩
      (poly (out good) 𝔓 ⟨g, 𝔓.mem_group (isFrobeniusPow_zero.2 m)⟩).1 (isFrobeniusPow_zero.2 m)
  have frob {p φ} (k : IsGoodFrobenius bad p φ) : ∃ f : E[X], (R φ).charpoly = f.map j ∧ (∀ n, IsIntegral ℤ (f.coeff n)) ∧
      ∀ e : E →+* ℂ, ∀ α ∈ (f.map e).roots, ‖α‖ = √p ^ w := by
    obtain ⟨hp, good, 𝔓, max, mem, e⟩ := k
    have deg : IsFrobeniusPow 𝔓 p 1 φ := by simpa [IsFrobeniusPow] using e
    let 𝔓 : PrimeAbove Ω ⟨p, hp⟩ := ⟨𝔓, max, mem⟩
    exact (poly (out good) 𝔓 ⟨φ, 𝔓.mem_group deg⟩).2 deg
  have sums φ (i : ℕ) : (R (φ ^ i)).trace = ((R φ).charpoly.roots.map (· ^ i)).sum := by rw [map_pow, Linear.trace_pow]
  refine ⟨bad, ⟨Finset.mem_insert_self .., isOpen_univ, le_top, tr, (Units.continuous_val.comp h.continuous).matrix_trace,
    fun s m g => by simp [MonoidHom.mem_ker.1 (inertia m)], fun {p φ} k i _ => ?_⟩,
    j.toRatAlgHom.fieldRange, j.toRatAlgHom.toLinearMap.finiteDimensional_range, fun {p φ} k i => ?_⟩
  · obtain ⟨f, eq, int, norm⟩ := frob k
    have e : eigenvalues (fun g => (ρ g).val.trace) (φ ^ i) = (R φ).charpoly.roots.map (· ^ i) := Linear.eq_of_powerSums fun n =>
      (tr.apply_pow trivial n).symm.trans (by rw [← pow_mul, sums]; simp [pow_mul])
    rw [e, Multiset.forall_mem_map_iff, pow_mul']
    refine fun α m => IsPure.pow ⟨?_, fun σ => ?_⟩ i
    · refine IsIntegral.of_aeval_monic_of_isIntegral_coeff (R φ).charpoly_monic (by simpa using h.pos.ne')
        (by rw [(isRoot_of_mem_roots m).eq_zero]; exact isIntegral_zero) fun n => ?_
      rw [eq, coeff_map]; exact (int n).map j.toIntAlgHom
    · rw [norm (σ.comp j) (σ α), pow_right_comm, Real.sq_sqrt p.cast_nonneg, Nat.cast_pow]
      rw [← Polynomial.map_map, ← eq, (IsAlgClosed.splits _).roots_map]; exact Multiset.mem_map_of_mem _ m
  · obtain ⟨f, eq, -⟩ := frob k
    have monic : f.Monic := monic_of_injective j.injective (eq ▸ (R φ).charpoly_monic)
    let b := AdjoinRoot.powerBasis monic.ne_zero
    let A := Algebra.leftMulMatrix b.basis b.gen
    have same : (A.map j).charpoly = (R φ).charpoly := by
      rw [Matrix.charpoly_map, charpoly_leftMulMatrix, AdjoinRoot.minpoly_powerBasis_gen_of_monic monic, eq]
    refine ⟨(A ^ i).trace, Eq.trans ?_ (sums φ i).symm⟩
    rw [← same, ← Linear.trace_pow, ← Matrix.map_pow]; exact AddMonoidHom.map_trace j _

variable [IsGalois ℚ Ω]

theorem exists_isIrreducibleArithmetic (ar : IsArithmetic bad ⊤ w τ) (irr : IsIrreducibleTrace ⊤ τ) :
    ∃ (r : ℕ) (ρ : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)), IsIrreducibleArithmetic ρ w ∧ (fun g => (ρ g).val.trace) = τ := by
  have top : ind ⊤ τ = τ := funext fun g => by
    have := QuotientGroup.subsingleton_quotient_top (G := Gal(Ω/ℚ))
    rw [ind, finsum_eq_single _ 1 fun _ k => (k (Subsingleton.elim ..)).elim, ar.isTrace.conj _ trivial]
  obtain ⟨r, pos, ρ, rfl, span, cont, one⟩ := exists_matrices irr
  refine ⟨r, ρ.toHomUnits, ⟨Units.continuous_iff.2 ⟨cont ar.continuous, (cont ar.continuous).comp continuous_inv⟩, pos, fun W k => ?_, ?_⟩, rfl⟩
  · refine or_iff_not_imp_left.2 fun ne => eq_top_iff.2 fun y _ => ?_
    obtain ⟨v, m, ne⟩ := W.ne_bot_iff.1 ne
    obtain ⟨i, ne⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 ne
    have all A : A *ᵥ v ∈ W := by
      obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (span ▸ Submodule.mem_top (x := A))
      simp only [Finsupp.sum, Matrix.sum_mulVec, Matrix.smul_mulVec]
      exact sum_mem fun g _ => W.smul_mem _ (k g v m)
    simpa [Matrix.vecMulVec_mulVec, ne] using all (.vecMulVec y (Pi.single i (v i)⁻¹))
  obtain ⟨E, _, poly⟩ := ar.exists_field
  have : NumberField E := .of_module_finite ℚ E
  refine ⟨E, _, this, algebraMap E _, (eventually_good bad).mono fun p good 𝔓 φ =>
    ⟨fun deg => Units.ext (one _ (ar.unramified _ (deg.mem_inertiaOutside good))), fun deg => ?_⟩⟩
  obtain ⟨f, eq⟩ := poly E (algebraMap E _) (fun x m => ⟨⟨x, m⟩, rfl⟩) p
  replace eq := (eq _ (deg.isGoodFrobenius good)).1
  rw [top, eigenvalues_trace, ← (IsAlgClosed.splits _).eq_prod_roots_of_monic (ρ φ).charpoly_monic, ← Polynomial.map_map] at eq
  refine ⟨_, eq.symm, fun n => by rw [coeff_map]; exact (f.coeff n).isIntegral_coe, fun e => ?_⟩
  obtain ⟨σ, rfl⟩ := exists_complexEmbedding (algebraMap E (PadicAlgCl ℓ)) e
  rw [← Polynomial.map_map _ σ, eq, (IsAlgClosed.splits _).roots_map, Multiset.forall_mem_map_iff]
  intro α m
  simpa using (ar.pure (deg.isGoodFrobenius good) 1 trivial α (by rwa [pow_one, eigenvalues_trace])).norm_eq_pow σ

theorem IsSystem.isComplete {𝔔 : ∀ p, PrimeAbove Ω p} {σ : PadicAlgCl ℓ →+* ℂ} {𝒮 : Set (Parameter 𝔔)} (h : IsSystem 𝒮)
    (all : MatchesAll σ 𝒮) : IsComplete σ 𝒮 := ⟨h, fun ar irr => by
  obtain ⟨r, ρ, k, rfl⟩ := exists_isIrreducibleArithmetic ar irr
  exact all _ _ ρ k⟩

end FontaineMazurTheory.Local.Parameters
