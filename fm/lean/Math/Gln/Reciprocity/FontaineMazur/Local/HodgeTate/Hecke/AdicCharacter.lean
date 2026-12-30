import Gln.Reciprocity.FontaineMazur.Character.Reduction.Trace
import Gln.ForMathlib.NumberTheory.RayClassFields.Theorems

noncomputable section

open NumberField IsDedekindDomain Filter Topology Science.RayClassFields FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler
open FontaineMazurTheory.Traces.Galois (inclusion eventually_fixes)

namespace FontaineMazurTheory.Local.Hodge.ComplexMultiplicationCharacters

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {ψ : Ideal (𝓞 F) →* 𝓞 F}

section

variable {R : Type} [Field R] [NumberField R] [Algebra F R] [IsAbelianGalois F R] {m : Ideal (𝓞 F)}

theorem sub_mem_of_symbol (ray : IsRayClassField m R) (hm : m ≠ ⊥) (cong : ∀ a, a - 1 ∈ m → ψ (.span {a}) - 1 ∈ m)
    {I J : Ideal (𝓞 F)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (cI : IsCoprime I m) (cJ : IsCoprime J m)
    (e : artinSymbol R I = artinSymbol R J) : ψ I - ψ J ∈ m := by
  obtain ⟨a, b, -, -, ca, -, sub, -, eq⟩ := (inv_mul_mem_rayIdeals_iff hm hI hJ).1 ((ray.artinSymbol_eq_iff hI hJ cI cJ).1 e)
  obtain ⟨x, mx, y, my, one⟩ := ca.exists
  obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton'.1 mx
  have ha : a' * a - 1 ∈ m := by convert neg_mem my using 1; linear_combination one
  have hb : a' * b - 1 ∈ m := by convert sub_mem ha (m.mul_mem_left a' sub) using 1; ring
  have : ψ (.span {a' * a}) * ψ I = ψ (.span {a' * b}) * ψ J := by
    simp only [← map_mul, ← Ideal.span_singleton_mul_span_singleton, mul_assoc, eq]
  convert sub_mem (m.mul_mem_right (ψ J) (cong _ hb)) (m.mul_mem_right (ψ I) (cong _ ha)) using 1
  linear_combination this

theorem symbol_one : artinSymbol R (1 : Ideal (𝓞 F)) = 1 := by
  have := artinSymbol_mul (H := R) (one_ne_zero (α := Ideal (𝓞 F))) one_ne_zero
  rwa [mul_one, left_eq_mul] at this

theorem restrict_eq [Algebra R Ω] [IsScalarTower F R Ω] {𝔭 : HeightOneSpectrum (𝓞 F)} {𝔓 : Ideal (𝓞 Ω)} [𝔓.IsMaximal]
    (lies : 𝔓.LiesOver 𝔭.asIdeal) (unram : Algebra.IsUnramifiedIn (𝓞 R) 𝔭.asIdeal) :
    (∀ σ ∈ 𝔓.inertia Gal(Ω/F), AlgEquiv.restrictNormalHom R σ = 1) ∧ ∀ σ : Gal(Ω/F),
      (∀ x : 𝓞 Ω, σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) → AlgEquiv.restrictNormalHom R σ = artinSymbol R 𝔭.asIdeal := by
  have below : (𝔓.under (𝓞 R)).under (𝓞 F) = 𝔭.asIdeal := (Ideal.under_under 𝔓).trans lies.1.symm
  let w : HeightOneSpectrum (𝓞 R) := ⟨𝔓.under (𝓞 R), inferInstance, fun e => 𝔭.ne_bot (by rw [← below, e, Ideal.under_bot])⟩
  have under : w.under (𝓞 F) = 𝔭 := HeightOneSpectrum.ext below
  have comm (σ : Gal(Ω/F)) (x : 𝓞 R) : algebraMap _ (𝓞 Ω) (AlgEquiv.restrictNormalHom R σ • x) = σ • algebraMap _ (𝓞 Ω) x :=
    RingOfIntegers.ext (σ.restrictNormal_commutes R x)
  refine ⟨fun σ h => ?_, fun σ h => ?_⟩
  · refine ((AlgebraicNumberTheory.isUnramifiedIn_under_iff_inertia_eq_bot (K := F) w).1 (by rwa [under])).le fun x => ?_
    change algebraMap (𝓞 R) (𝓞 Ω) (AlgEquiv.restrictNormalHom R σ • x - x) ∈ 𝔓
    rw [map_sub, comm]; exact h _
  rw [artinSymbol, ClassFieldTheory.ofIdeal_asIdeal, ClassFieldTheory.artinMap_ofPrime]
  refine ((ClassFieldTheory.isFrobeniusAbove_iff_frobeniusElement_eq 𝔭 unram _).1 ⟨w, under, fun x => ?_⟩).symm
  change algebraMap (𝓞 R) (𝓞 Ω) (AlgEquiv.restrictNormalHom R σ • x - x ^ Ideal.absNorm ((𝔓.under (𝓞 R)).under (𝓞 F))) ∈ 𝔓
  rw [map_sub, map_pow, comm, below]; exact h _

end

variable [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem exists_compact (j : 𝓞 F →+* PadicAlgCl ℓ) : ∃ C, IsCompact C ∧ ∀ a, j a ∈ C := by
  let b := RingOfIntegers.basis F
  have cont : Continuous fun z : ℤ_[ℓ] => (z : ℚ_[ℓ]) := continuous_subtype_val
  refine ⟨Set.range fun z : _ → ℤ_[ℓ] => ∑ i, (z i : ℚ_[ℓ]) • j (b i),
    isCompact_range (continuous_finset_sum _ fun i _ => (cont.comp (continuous_apply i)).smul continuous_const), fun a => ⟨fun i => b.repr a i, ?_⟩⟩
  conv_rhs => rw [← b.sum_repr a, map_sum]
  simp [Algebra.smul_def]

variable (Ω) (cong : ∀ (n : ℕ) (a : 𝓞 F), (n : 𝓞 F) ∣ a - 1 → (n : 𝓞 F) ∣ ψ (.span {a}) - 1)
include cong

variable (ℓ) in
theorem exists_approximations : ∃ f : ℕ → Gal(Ω/F) → 𝓞 F, (∀ x y n, (ℓ : 𝓞 F) ^ n ∣ f n (x * y) - f n x * f n y) ∧
    (∀ n, ∀ᶠ x in 𝓝 1, ∀ k ≥ n, (ℓ : 𝓞 F) ^ n ∣ f k x - 1) ∧
    ∀ 𝔭 : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ 𝔭.asIdeal → ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → ∀ n,
      (∀ σ ∈ 𝔓.inertia Gal(Ω/F), (ℓ : 𝓞 F) ^ n ∣ f n σ - 1) ∧
      ∀ σ : Gal(Ω/F), (∀ x : 𝓞 Ω, σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) → (ℓ : 𝓞 F) ^ n ∣ f n σ - ψ 𝔭.asIdeal := by
  have : IsGalois F Ω := .tower_top_of_isGalois ℚ F Ω
  let m (n : ℕ) := Ideal.span {(ℓ : 𝓞 F) ^ n}
  have m0 n : m n ≠ ⊥ := by simp [m, hℓ.out.ne_zero]
  choose R _ _ _ _ ray using fun n => exists_isRayClassField (m0 n)
  have ex n : ∃ _ : Algebra (R n) Ω, IsScalarTower F (R n) Ω :=
    let e : R n →ₐ[F] Ω := IsAlgClosed.lift
    ⟨e.toAlgebra, .of_algHom e⟩
  choose _ tower using ex
  choose I I0 cop symbol using fun n (x : Gal(Ω/F)) => exists_artinSymbol_eq (R n) (m0 n) (AlgEquiv.restrictNormalHom (R n) x)
  have key n {I J : Ideal (𝓞 F)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (cI : IsCoprime I (m n)) (cJ : IsCoprime J (m n))
      (e : artinSymbol (R n) I = artinSymbol (R n) J) : (ℓ : 𝓞 F) ^ n ∣ ψ I - ψ J :=
    Ideal.mem_span_singleton.1 (sub_mem_of_symbol (ray n) (m0 n)
      (by simpa only [m, Ideal.mem_span_singleton, Nat.cast_pow] using cong (ℓ ^ n)) hI hJ cI cJ e)
  have one n {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (cI : IsCoprime I (m n)) (e : artinSymbol (R n) I = 1) : (ℓ : 𝓞 F) ^ n ∣ ψ I - 1 := by
    rw [← map_one ψ]; exact key n hI one_ne_zero cI isCoprime_one_left (e.trans symbol_one.symm)
  refine ⟨fun n x => ψ (I n x), fun x y n => ?_, fun n => ?_, fun 𝔭 out 𝔓 _ lies n => ?_⟩
  · rw [← map_mul]
    exact key n (I0 _ _) (mul_ne_zero (I0 _ _) (I0 _ _)) (cop ..) ((cop ..).mul_left (cop ..))
      (by rw [artinSymbol_mul (I0 _ _) (I0 _ _), symbol, symbol, symbol, map_mul])
  · filter_upwards [eventually_all.2 fun e : R n →+* Ω => eventually_fixes F e] with x fixes k le
    have sub : m k ≤ m n := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ le)
    obtain ⟨i⟩ := (ray n).nonempty_algHom (ray k) (m0 k) sub
    refine one n (I0 k x) ((cop k x).of_isCoprime_of_dvd_right (Ideal.dvd_iff_le.2 sub)) (AlgEquiv.ext fun y => i.injective ?_)
    refine (algHom_artinMap i (ray k).unramified ((ofIdeal_mem_coprimeIdeals_iff (I0 k x)).2 (cop k x)) y).trans ?_
    refine (DFunLike.congr_fun (symbol k x) _).trans ((algebraMap (R k) Ω).injective ?_)
    exact (x.restrictNormal_commutes (R k) _).trans (fixes ((algebraMap (R k) Ω).comp i.toRingHom) y)
  have off : ¬m n ≤ 𝔭.asIdeal := fun le => out (𝔭.isPrime.mem_of_pow_mem n (le (Ideal.mem_span_singleton_self _)))
  obtain ⟨inertia, frob⟩ := restrict_eq lies ((ray n).unramified 𝔭 (mt Ideal.le_of_dvd off))
  exact ⟨fun σ h => one n (I0 _ _) (cop ..) ((symbol ..).trans (inertia σ h)), fun σ h => key n (I0 _ _) 𝔭.ne_bot (cop ..)
    (Ideal.isCoprime_iff_sup_eq.2 (𝔭.isMaximal.out.2 _ (left_lt_sup.2 off))) ((symbol ..).trans (frob σ h))⟩

theorem exists_character (j : 𝓞 F →+* PadicAlgCl ℓ) : ∃ χ : Gal(Ω/F) →* PadicAlgCl ℓ, Continuous χ ∧
    ∀ 𝔭 : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ 𝔭.asIdeal → ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
      (∀ σ ∈ 𝔓.inertia Gal(Ω/F), χ σ = 1) ∧
      ∀ σ : Gal(Ω/F), (∀ x : 𝓞 Ω, σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) → χ σ = j (ψ 𝔭.asIdeal) := by
  obtain ⟨f, mul, near, primes⟩ := exists_approximations Ω ℓ cong
  obtain ⟨C, compact, mem⟩ := exists_compact j
  obtain ⟨B, bound⟩ := compact.isBounded.exists_norm_le
  obtain ⟨U, large⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have ex x : ∃ z ∈ C, Tendsto (fun n => j (f n x)) U (𝓝 z) :=
    compact.ultrafilter_le_nhds (U.map fun n => j (f n x)) (tendsto_principal.2 (.of_forall fun _ => mem _))
  choose χ _ lim using ex
  have small : Tendsto (fun n : ℕ => ‖(ℓ : PadicAlgCl ℓ)‖ ^ n * B) atTop (𝓝 0) := by
    rw [← zero_mul B, ← map_natCast (algebraMap ℚ_[ℓ] _), norm_algebraMap']
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one).mul_const B
  have le {n : ℕ} {a b} : (ℓ : 𝓞 F) ^ n ∣ a - b → dist (j a) (j b) ≤ ‖(ℓ : PadicAlgCl ℓ)‖ ^ n * B := fun ⟨c, e⟩ => by
    rw [dist_eq_norm, ← map_sub, e, map_mul, map_pow, map_natCast, norm_mul, norm_pow]
    gcongr; exact bound _ (mem c)
  have eq {x z} {b : ℕ → 𝓞 F} (h : ∀ n, (ℓ : 𝓞 F) ^ n ∣ f n x - b n) (k : Tendsto (fun n => j (b n)) U (𝓝 z)) : χ x = z :=
    dist_le_zero.1 (le_of_tendsto_of_tendsto' ((lim x).dist k) (small.mono_left large) fun n => le (h n))
  refine ⟨⟨⟨χ, (eq (fun n => (near n).self_of_nhds n le_rfl) tendsto_const_nhds).trans (map_one j)⟩,
    fun x y => eq (mul x y) (by simpa only [map_mul] using (lim x).mul (lim y))⟩, ?_, fun 𝔭 out 𝔓 max lies =>
    ⟨fun σ h => (eq (fun n => (primes 𝔭 out 𝔓 max lies n).1 σ h) tendsto_const_nhds).trans (map_one j),
      fun σ h => eq (fun n => (primes 𝔭 out 𝔓 max lies n).2 σ h) tendsto_const_nhds⟩⟩
  refine continuous_of_tendsto_nhds_one _ (Metric.tendsto_nhds.2 fun ε pos => ?_)
  obtain ⟨n, lt⟩ := (small.eventually_lt_const pos).exists
  filter_upwards [near n] with x h
  change dist (χ x) 1 < ε
  rw [← map_one j]
  exact (le_of_tendsto ((lim x).dist tendsto_const_nhds) (large ((eventually_ge_atTop n).mono fun k ge => le (h k ge)))).trans_lt lt

open Polynomial in
theorem exists_trace (j : F →+* PadicAlgCl ℓ) {N : ℕ} (pure : ∀ I (e : F →+* ℂ), ‖e (ψ I)‖ = Ideal.absNorm I ^ N) :
    ∃ bad τ, IsArithmetic bad (inclusion Ω F).range (2 * N) τ ∧ τ 1 = 1 ∧ (∀ p ∉ bad, ¬(p : ℤ) ∣ NumberField.discr F) ∧
      ∀ (𝔭 : HeightOneSpectrum (𝓞 F)) φ, 𝔭.residueChar ∉ bad → IsFrobeniusOver 𝔭 φ →
        ∀ i, residueDegree 𝔭 ∣ i → τ (φ ^ i) = j (ψ 𝔭.asIdeal) ^ (i / residueDegree 𝔭) := by
  obtain ⟨χ, cont, primes⟩ := exists_character Ω cong (j.comp (algebraMap (𝓞 F) F))
  let r : Gal(Ω/F) →* Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ) :=
    (Matrix.scalar (Fin 1)).toMonoidHom.comp ⟨⟨fun x => χ x⁻¹, by simp⟩, fun x y => by simp [mul_comm]⟩
  have cr : Continuous r := (continuous_pi fun _ => cont.comp continuous_inv).matrix_diagonal
  have fin := Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 F)}) (by simp [hℓ.out.ne_zero])
  have poly : HasPolynomials fin.toFinset r.toHomUnits fun 𝔭 => (X - C (ψ 𝔭.asIdeal : F)).map j := fun 𝔭 out 𝔓 max lies => by
    obtain ⟨inertia, frob⟩ := primes 𝔭 (by simpa using out) 𝔓 max lies
    refine ⟨fun σ h => Units.ext ?_, fun σ h => ?_⟩
    · change Matrix.scalar (Fin 1) (χ σ⁻¹) = 1
      rw [inertia _ (inv_mem h), map_one]
    · change (Matrix.diagonal fun _ : Fin 1 => χ σ⁻¹⁻¹).charpoly = _
      rw [inv_inv, frob σ h, Matrix.charpoly_diagonal]; simp
  refine ⟨_, _, poly.isArithmetic (Units.continuous_iff.2 ⟨cr, cr.comp continuous_inv⟩) (fun 𝔭 _ n => ?_) fun 𝔭 _ e α m => ?_,
    (extendedTrace_one _).trans Nat.cast_one, fun p => not_dvd_discr, fun 𝔭 φ good h i dvd => ?_⟩
  · rw [show X - C (ψ 𝔭.asIdeal : F) = (X - C (ψ 𝔭.asIdeal)).map (algebraMap (𝓞 F) F) by simp, coeff_map]
    exact RingOfIntegers.isIntegral_coe _
  · rw [Polynomial.map_sub, map_X, map_C, roots_X_sub_C, Multiset.mem_singleton] at m
    have card : Ideal.absNorm 𝔭.asIdeal = 𝔭.residueChar ^ residueDegree 𝔭 := card_residueField ..
    rw [m, pure, card, mul_left_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _), pow_mul, Nat.cast_pow]
  · simp [poly.extendedTrace_pow good h, powerSum, dvd]

end FontaineMazurTheory.Local.Hodge.ComplexMultiplicationCharacters
