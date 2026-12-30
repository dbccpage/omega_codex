import Gln.Reciprocity.FontaineMazur.Comparison.DeRham.Reformulation

open NumberField IsDedekindDomain Polynomial Matrix Filter
open FontaineMazurTheory.Checks.ArtinExamples (ramified)
open FontaineMazurTheory.Checks.TateTwistExamples (chi chi_frob exists_frob frob_iff NoSubspace Hypotheses)
open scoped FontaineMazurTheory.Checks.TateTwistExamples

noncomputable section

namespace FontaineMazurTheory.Checks.DeRhamExamples

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {F : Type} [Field F] [NumberField F] {r : ℕ}
  {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem exists_cyclotomic_period (e : AlgebraicClosure F →+* PadicAlgCl ℓ) :
    ∃ t : PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]), Irreducible t ∧ ∀ g : (localField e).fixingSubgroup,
      action g.1 (PeriodRingTheory.toB ℓ _ t) =
        algebraMap ℚ_[ℓ] (DeRhamPeriods ℓ) (chi F ℓ (restrict e g)).val * PeriodRingTheory.toB ℓ _ t := by
  obtain ⟨ε, t, hε, hprim, -, hlog, hfil⟩ :=
    PeriodRingTheory.exists_eps (p := ℓ) (R := PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) (PeriodRingTheory.CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ])
  refine ⟨t, PeriodRingTheory.irreducible_of_fil hfil, fun g => ?_⟩
  rw [action_apply, PeriodRingTheory.act_toB,
    PeriodRingTheory.deRhamPlusAction_cyclotomicPeriod (PeriodRingTheory.CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ]) hε hlog g.1 (chi F ℓ (restrict e g)).val, map_mul]
  · rfl
  intro n
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) (ℓ ^ n)
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ((PeriodRingTheory.toC ℤ_[ℓ] ℚ_[ℓ]).comp e).injective).eq_pow_of_pow_eq_one
    (hprim n).pow_eq_one
  rw [← hi, ← map_pow, ← map_pow, RingHom.comp_apply, PeriodRingTheory.smul_toCompletion, ← restrict_spec]
  exact congrArg ((PeriodRingTheory.toC ℤ_[ℓ] ℚ_[ℓ]).comp e) (cyclotomicCharacter.spec ℓ (restrict e g).toRingEquiv _
    (by rw [pow_right_comm, hζ.pow_eq_one, one_pow]))

theorem isDeRham_twist (h : IsDeRham ρ) (k : ℤ) : IsDeRham (twist ρ k) := by
  refine (isDeRham_iff _).2 fun e => ?_
  obtain ⟨t, ht, hg⟩ := exists_cyclotomic_period e
  have := Spanned.twist (B := DeRhamPeriods ℓ) ((isDeRham_iff _).1 h e)
    (IsFractionRing.to_map_eq_zero_iff.not.2 ht.ne_zero) hg k
  have h2 : localRep e (twist ρ k) = fun g => ((chi F ℓ (restrict e g)).val : ℚ_[ℓ]) ^ k • localRep e ρ g :=
    funext fun g => LinearMap.ext fun v => by
      simp only [localRep, twist_val, LinearMap.smul_apply, LinearMap.restrictScalars_apply,
        mulVecLin_apply, Matrix.smul_mulVec]
  rw [DeRhamAt, h2]
  exact this

theorem Geometric.twist (h : Geometric ρ) (k : ℤ) : Geometric (twist ρ k) :=
  (geometric_iff _).2 ⟨continuous_twist h.1 k,
    (finite_ramified_iff _).2 ((h.2.1.and (eventually_notMem ℓ F)).mono fun _ h => h.1.twist h.2 k),
    isDeRham_twist ((geometric_iff _).1 h).2.2 k⟩

theorem geometric_artin (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K]
    [IsGalois F K] (ρ₀ : Gal(K/F) →* GL (Fin r) (PadicAlgCl ℓ)) :
    Geometric (ρ₀.comp (AlgEquiv.restrictNormalHom K)) := by
  obtain ⟨h1, h2, -⟩ := ArtinExamples.artin K ρ₀ _ rfl
  refine (geometric_iff _).2 ⟨h1, h2, (isDeRham_iff _).2 fun e => ?_⟩
  refine spanned_of_finite (B := DeRhamPeriods ℓ) (F := F) (embedding.comp (e.comp (algebraMap K _)))
    (fun s v => (ρ₀ s).val *ᵥ v) (by simp) fun g =>
    ⟨AlgEquiv.restrictNormalHom K (restrict e g), fun x => ?_, fun u v => by simp [localRep]⟩
  simp only [RingHom.comp_apply]
  rw [action_embedding, ← restrict_spec]
  exact congrArg (embedding.comp e) (AlgEquiv.restrictNormal_commutes _ K x).symm

theorem twist_twist_neg (k : ℤ) : twist (twist ρ k) (-k) = ρ :=
  MonoidHom.ext fun σ => Units.ext <| by
    rw [twist_val, twist_val, _root_.zpow_neg,
      inv_smul_smul₀ (zpow_ne_zero _ (PadicInt.coe_ne_zero.2 (chi F ℓ σ).ne_zero))]

theorem conclusion_artin_twist (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K]
    [IsGalois F K] (E : Type) [Field E] [hE : NumberField E] (j : E →+* PadicAlgCl ℓ)
    (ρ₀ : Gal(K/F) →* GL (Fin r) E) (k : ℕ) :
    Conclusion (twist (((GeneralLinearGroup.map j).comp ρ₀).comp (AlgEquiv.restrictNormalHom K)) k) := by
  obtain ⟨h1, h2, -⟩ := (geometric_iff _).1
    ((geometric_artin K ((GeneralLinearGroup.map j).comp ρ₀)).twist k)
  refine (conclusion_iff h1 h2).2 ⟨E, _, hE, j, k, 0, ?_⟩
  rw [twist_twist_neg]
  exact TateTwistExamples.hypotheses_artin F ℓ K E j ρ₀

theorem conclusion_rank_zero (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 0) (PadicAlgCl ℓ)) :
    Conclusion ρ := by
  refine ⟨ℚ, _, inferInstance, Rat.castHom _, 0, 0, ∅, 1, by simp, fun _ _ n => ?_, by simp⟩
  rw [Pi.one_apply, coeff_one]
  split_ifs
  exacts [isIntegral_one, isIntegral_zero]

variable (ℓ) in
theorem exists_fractional_power :
    ∃ f : ℤ_[ℓ]ˣ →* ℤ_[ℓ], Continuous f ∧ ∀ u, f u ^ (ℓ + 1) = u.val ^ (ℓ - 1) := by
  choose f h1 h2 using fun u : ℤ_[ℓ]ˣ => PeriodRingTheory.exists_root (a := u.val ^ (ℓ - 1))
    (by rw [map_pow]; exact ZMod.pow_card_sub_one_eq_one (u.isUnit.map _).ne_zero)
  have key (u) {y : ℤ_[ℓ]} (hy : y.toZMod = 1) (h : y ^ (ℓ + 1) = u.val ^ (ℓ - 1)) : f u = y := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← PeriodRingTheory.norm_pow_succ_sub (h1 u) hy, h2, h, sub_self, norm_zero]
  refine ⟨⟨⟨f, key _ (by simp) (by simp)⟩, fun u v => key _ (by simp [h1]) (by simp [mul_pow, h2])⟩,
    continuous_iff_continuousAt.2 fun u => tendsto_iff_norm_sub_tendsto_zero.2 ?_, h2⟩
  refine (tendsto_iff_norm_sub_tendsto_zero.1 ((Units.continuous_val.pow (ℓ - 1)).tendsto u)).congr
    fun v => ?_
  exact Eq.trans (by simp [h2]) (PeriodRingTheory.norm_pow_succ_sub (h1 v) (h1 u))

def ofCharacter (ψ : Gal(AlgebraicClosure F/F) →* ℤ_[ℓ]) :
    Gal(AlgebraicClosure F/F) →* GL (Fin 1) (PadicAlgCl ℓ) :=
  ((ArtinExamples.toMatrix ℓ).toMonoidHom.comp ψ).toHomUnits

theorem ofCharacter_val (ψ : Gal(AlgebraicClosure F/F) →* ℤ_[ℓ]) (σ) :
    (ofCharacter ψ σ).val = diagonal fun _ => algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (ψ σ) := rfl

theorem dvd_of_eq_unit {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {t : R} (ht : Irreducible t) {x : K} (hx : x ≠ 0) {a b : ℕ} {u : Rˣ}
    (h : x ^ a * algebraMap R K t ^ b = algebraMap R K u) : a ∣ b := by
  obtain ⟨y, z, hz, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hz' := (div_ne_zero_iff.1 hx).2
  have h' : y ^ a * t ^ b = u * z ^ a := IsFractionRing.injective R K (by
    simp only [map_mul, map_pow, ← h, div_pow]; field_simp)
  obtain ⟨m, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := y)
    (by rintro rfl; simp at hx) ht
  obtain ⟨n, w, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hz) ht
  have := IsDiscreteValuationRing.unit_mul_pow_congr_pow ht ht (v ^ a) (u * w ^ a) (a * m + b) (a * n)
    (by push_cast; linear_combination h')
  exact (Nat.dvd_add_right (dvd_mul_right a m)).1 ⟨n, this⟩

theorem dvd_of_isDeRham {ψ : Gal(AlgebraicClosure F/F) →* ℤ_[ℓ]} {a b : ℕ}
    (hψ : ∀ σ, ψ σ ^ a = (chi F ℓ σ).val ^ b) (h : IsDeRham (ofCharacter ψ)) : a ∣ b := by
  obtain ⟨e⟩ := nonempty_embedding (F := F) (AlgebraicClosure F) (PadicAlgCl ℓ)
  obtain ⟨t, ht, hg⟩ := exists_cyclotomic_period e
  obtain ⟨x, hx, hgx⟩ := Spanned.exists_period (B := DeRhamPeriods ℓ) ((isDeRham_iff _).1 h e)
    (c := fun g => (ψ (restrict e g) : ℚ_[ℓ])) fun g v => by
      ext i; simp [localRep, ofCharacter_val, Algebra.smul_def]
  have hne (K : Type) [Field K] (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) : x ^ a * y ^ b ≠ 0 := by simp [hx, hy]
  obtain ⟨u, hu⟩ := PeriodRingTheory.exists_unit_of_fixed (p := ℓ) (O := ℤ_[ℓ]) (localField e).fixingSubgroup
    (localField e).fixingSubgroup_isOpen (x := x ^ a * PeriodRingTheory.toB ℓ _ t ^ b)
    (hne (DeRhamPeriods ℓ) _ _ hx (IsFractionRing.to_map_eq_zero_iff.not.2 ht.ne_zero))
    fun g hmem => by
      have h1 := congrArg (fun z : ℤ_[ℓ] => algebraMap ℚ_[ℓ] (DeRhamPeriods ℓ) z) (hψ (restrict e ⟨g, hmem.1⟩))
      simp only [PadicInt.coe_pow, map_pow] at h1
      conv_rhs => rw [← hgx ⟨g, hmem.1⟩]
      rw [← action_apply, map_mul, map_pow, map_pow, hg ⟨g, hmem.1⟩, mul_pow, mul_pow, h1]
      ring
  exact dvd_of_eq_unit ht hx hu

scoped instance instInfiniteHeightOneSpectrumRingOfIntegers : Infinite (HeightOneSpectrum (𝓞 F)) := by
  have : Infinite (HeightOneSpectrum ℤ) := Rat.HeightOneSpectrum.primesEquiv.infinite_iff.2 inferInstance
  choose P h1 h2 using fun p : HeightOneSpectrum ℤ =>
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) p.asIdeal
  refine .of_injective (fun p => ⟨P p, (h1 p).isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _⟩)
    fun p q h => HeightOneSpectrum.ext ?_
  rw [(h2 p).over, (h2 q).over]
  exact congrArg (·.asIdeal.under ℤ) h

theorem dvd_of_conclusion {ψ : Gal(AlgebraicClosure F/F) →* ℤ_[ℓ]}
    {a b : ℕ} (hψ : ∀ σ, ψ σ ^ a = (chi F ℓ σ).val ^ b) (h : Conclusion (ofCharacter ψ)) : a ∣ 2 * b := by
  obtain ⟨E, _, _, j, m, w, S, P, h1, -, h3⟩ := h
  obtain ⟨𝔭, hS, hl⟩ := (S.eventually_cofinite_notMem.and (eventually_notMem ℓ F)).exists
  obtain ⟨𝔓, σ, hmax, hover, hσ⟩ := exists_frob (AlgebraicClosure F) 𝔭
  have hP := h1 𝔭 hS 𝔓 hmax hover σ ((frob_iff 𝔭 𝔓 σ).2 hσ)
  rw [ofCharacter_val, ← diagonal_smul, charpoly_diagonal, Fin.prod_univ_one, Pi.smul_apply, smul_eq_mul] at hP
  have hN : (1 : ℝ) < Ideal.absNorm 𝔭.asIdeal := mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  have hinv : ψ σ⁻¹ ^ a * (Ideal.absNorm 𝔭.asIdeal : ℤ_[ℓ]) ^ b = 1 := by
    rw [← chi_frob hl hσ, ← hψ, ← mul_pow, ← map_mul]; simp
  specialize h3 𝔭 hS
  generalize Ideal.absNorm 𝔭.asIdeal = N at *
  obtain ⟨α, hα⟩ : ∃ α, j α = (N : PadicAlgCl ℓ) ^ m * algebraMap ℚ_[ℓ] _ (ψ σ⁻¹ : ℚ_[ℓ]) :=
    ⟨-(P 𝔭).coeff 0, by rw [map_neg, ← coeff_map, ← hP, coeff_sub, coeff_C_zero]; simp⟩
  have hP' : P 𝔭 = X - C α := Polynomial.map_injective j j.injective (by rw [← hP, ← hα]; simp)
  have h4 : α ^ a * (N : E) ^ b = N ^ (a * m) := j.injective <| by
    have := congrArg (fun z : ℤ_[ℓ] => algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) z) hinv
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_one, map_mul,
      map_pow, map_natCast, map_one, hα] at this ⊢
    linear_combination (N : PadicAlgCl ℓ) ^ (a * m) * this
  obtain ⟨ι⟩ : Nonempty (E →+* ℂ) := inferInstance
  have h5 : ‖ι α‖ ^ 2 = (N : ℝ) ^ w := by
    rw [h3 ι (ι α) (by simp [hP']), ← Real.rpow_mul_natCast N.cast_nonneg]; simp
  have h6 : ‖ι α‖ ^ a * (N : ℝ) ^ b = N ^ (a * m) := by simpa using congrArg (‖ι ·‖) h4
  have h7 : (N : ℝ) ^ (w * a + 2 * b) = N ^ (a * m * 2) := by
    rw [pow_mul _ (a * m), ← h6, pow_add, pow_mul, ← h5]; ring
  refine (Nat.dvd_add_right (dvd_mul_left a w)).1 ⟨m * 2, ?_⟩
  rw [← mul_assoc]
  exact (pow_right_strictMono₀ hN).injective h7

variable (F ℓ) in
theorem exists_not_deRham : ∃ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 1) (PadicAlgCl ℓ),
    Continuous ρ ∧ NoSubspace (fun σ => (ρ σ).val) ∧ (ramified ρ).Finite ∧ ¬ IsDeRham ρ ∧
      (ℓ ≠ 3 → ¬ Conclusion ρ) := by
  obtain ⟨f, hf, hpow⟩ := exists_fractional_power ℓ
  have h2 := hℓ.out.two_le
  refine ⟨ofCharacter (f.comp (chi F ℓ)), ?_, fun W _ => ?_, ?_, fun h => ?_, fun h3 h => ?_⟩
  · exact Continuous.of_coeHom_comp (Continuous.matrix_diagonal (continuous_pi fun _ =>
      (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp (continuous_subtype_val.comp
        (hf.comp (cyclotomicCharacter.continuous ℓ F (AlgebraicClosure F))))))
  · have := is_simple_module_of_finrank_eq_one (K := PadicAlgCl ℓ) (A := PadicAlgCl ℓ)
      (V := Fin 1 → PadicAlgCl ℓ) (by simp)
    exact eq_bot_or_eq_top W
  · exact (finite_ramified_iff _).2 ((eventually_notMem ℓ F).mono fun 𝔭 h𝔭 𝔓 a b σ hσ =>
      Units.ext (by simp [ofCharacter_val, chi_inertia h𝔭 a b hσ]))
  · have := Nat.le_of_dvd (by omega) (dvd_of_isDeRham (fun σ => hpow (chi F ℓ σ)) h)
    omega
  · have := Nat.eq_of_dvd_of_lt_two_mul (by omega) (dvd_of_conclusion (fun σ => hpow (chi F ℓ σ)) h) (by omega)
    omega

end FontaineMazurTheory.Checks.DeRhamExamples
