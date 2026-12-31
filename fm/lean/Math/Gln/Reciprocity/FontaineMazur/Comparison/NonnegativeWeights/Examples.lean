import Gln.Reciprocity.FontaineMazur.Comparison.NonnegativeWeights.Weights

open NumberField IsDedekindDomain Polynomial Matrix Filter TensorProduct FontaineMazurTheory.Checks.DeRhamExamples
open FontaineMazurTheory.Checks.ArtinExamples (ramified)
open FontaineMazurTheory.Checks.TateTwistExamples (chi chi_frob exists_frob frob_iff NoSubspace Hypotheses)
open scoped FontaineMazurTheory.Checks.TateTwistExamples

noncomputable section

namespace FontaineMazurTheory.Checks.NonnegWeightExamples

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {F : Type} [Field F] [NumberField F] {r : ℕ}
  {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem chi_ne_zero (σ) : ((chi F ℓ σ).val : ℚ_[ℓ]) ≠ 0 := PadicInt.coe_ne_zero.2 (chi F ℓ σ).ne_zero

theorem twist_twist (k j : ℤ) : twist (twist ρ k) j = twist ρ (j + k) :=
  MonoidHom.ext fun σ => Units.ext (by simp only [twist_val, smul_smul, zpow_add₀ (chi_ne_zero σ)])

theorem noSubspace_twist (h : NoSubspace fun σ => (ρ σ).val) (k : ℤ) :
    NoSubspace fun σ => (twist ρ k σ).val := fun W hW => h W fun σ v hv => by
  have := hW σ v hv
  simp only [twist_val, Matrix.smul_mulVec] at this
  exact (W.smul_mem_iff (zpow_ne_zero k (chi_ne_zero σ))).1 this

variable (F ℓ) in
def powers (k : Fin r → ℤ) : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ) :=
  MonoidHom.toHomUnits
    { toFun := fun σ => diagonal fun i => algebraMap ℚ_[ℓ] _ (((chi F ℓ σ).val : ℚ_[ℓ]) ^ k i)
      map_one' := by simp
      map_mul' := fun σ τ => by simp [mul_zpow] }

theorem localRep_powers (e : AlgebraicClosure F →+* PadicAlgCl ℓ) (k : Fin r → ℤ) (g i x) :
    localRep e (powers ℓ F k) g (Pi.single i x) = localChi e g ^ k i • Pi.single i x := by
  rw [← Pi.single_smul, Algebra.smul_def]
  exact diagonal_mulVec_single _ _ _

theorem isWeight_powers (e : AlgebraicClosure F →+* PadicAlgCl ℓ) (k : Fin r → ℤ) (i) :
    IsWeight e (powers ℓ F k) (-k i) := by
  refine ⟨1 ⊗ₜ Pi.single i 1, fun g => ?_, by simp⟩
  rw [map_tmul, localRep_twist, LinearMap.smul_apply, localRep_powers, _root_.zpow_neg,
    inv_smul_smul₀ (zpow_ne_zero _ (chi_ne_zero _))]
  simp

theorem powers_iff (k : Fin r → ℤ) : HasNonnegativeWeights (powers ℓ F k) ↔ ∀ i, k i ≤ 0 := by
  refine ⟨fun h i => ?_, fun h => (iff_positive _).2 fun e => eq_top_of_single fun i x => ?_⟩
  · obtain ⟨e⟩ := nonempty_embedding (F := F) (AlgebraicClosure F) (PadicAlgCl ℓ)
    exact neg_nonneg.1 (((iff_weights _).1 h).2 e _ (isWeight_powers e k i))
  · obtain ⟨t, H⟩ := exists_reduction e
    obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat (h i)
    exact H.tmul_mem (n := n) fun g => hn ▸ localRep_powers e k g i x

theorem artin_iff [NeZero r] (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K]
    [IsGalois F K] (ρ₀ : Gal(K/F) →* GL (Fin r) (PadicAlgCl ℓ)) (k : ℤ) :
    HasNonnegativeWeights (twist (ρ₀.comp (AlgEquiv.restrictNormalHom K)) k) ↔ k ≤ 0 := by
  have key (e : AlgebraicClosure F →+* PadicAlgCl ℓ) (g : (localField e).fixingSubgroup) (x : K) :
      g.1 (e (algebraMap K _ x)) = e (algebraMap K _ (AlgEquiv.restrictNormalHom K (restrict e g) x)) := by
    rw [← restrict_spec]
    exact congrArg e (AlgEquiv.restrictNormal_commutes _ K x).symm
  refine ⟨fun h => ?_, fun h => (iff_positive _).2 fun e => ?_⟩
  · obtain ⟨e⟩ := nonempty_embedding (F := F) (AlgebraicClosure F) (PadicAlgCl ℓ)
    refine neg_nonneg.1 (((iff_weights _).1 h).2 e _ ?_)
    have h1 : Spanned (fun g : (localField e).fixingSubgroup => completedAction g.1)
        (localRep e (ρ₀.comp (AlgEquiv.restrictNormalHom K))) :=
      spanned_of_finite (F := F) ((algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp (e.comp (algebraMap K _)))
        (fun s v => (ρ₀ s).val *ᵥ v) (by simp) fun g => ⟨AlgEquiv.restrictNormalHom K (restrict e g),
          fun x => (smul_coe g.1 _).trans (congrArg _ (key e g x)), fun u v => by simp [localRep]⟩
    rw [IsWeight, twist_twist_neg]
    by_contra! hno
    exact bot_ne_top ((Submodule.span_eq_bot.2 hno).symm.trans h1)
  · obtain ⟨t, H⟩ := exists_reduction e
    obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat h
    rw [localRep_twist]
    exact H.positive_twist (positive_of_finite (B := DeRhamPeriods ℓ) (F := F)
      (embedding.comp (e.comp (algebraMap K _))) (fun x => ⟨_, rfl⟩) (fun s v => (ρ₀ s).val *ᵥ v) (by simp)
      fun g => ⟨AlgEquiv.restrictNormalHom K (restrict e g),
        fun x => (action_embedding g.1 _).trans (congrArg _ (key e g x)), fun u v => by simp [localRep]⟩) n

variable (ρ) in
def IntegralPure : Prop :=
  ∃ (w : ℕ) (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* PadicAlgCl ℓ), ∃ S P, Hypotheses j w ρ S P

theorem effective_iff : EffectiveRepresentationsAreArithmetic ↔
    ∀ (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
      (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous ρ →
      NoSubspace (fun σ => (ρ σ).val) → (ramified ρ).Finite → HasNonnegativeWeights ρ → IntegralPure ρ := by
  constructor <;> intro h F _ _ ℓ _ r ρ h1 h2 h3 h4 <;>
    obtain ⟨w, E, _, hE, j, S, P, h5⟩ := h F ℓ r ρ h1 h2 h3 h4
  exacts [⟨w, E, _, hE, j, S, P, h1, h5⟩, ⟨w, E, _, hE, j, S, P, h5.2⟩]

theorem chi_inv (σ) : ((chi F ℓ σ⁻¹).val : ℚ_[ℓ]) = ((chi F ℓ σ).val : ℚ_[ℓ])⁻¹ := by
  rw [map_inv]; exact map_units_inv PadicInt.Coe.ringHom _

theorem integralPure_power_iff (k : ℤ) : IntegralPure (powers ℓ F fun _ : Fin 1 => k) ↔ k ≤ 0 := by
  have hval (σ) : (powers ℓ F (fun _ : Fin 1 => k) σ).val =
    diagonal fun _ => algebraMap ℚ_[ℓ] _ (((chi F ℓ σ).val : ℚ_[ℓ]) ^ k) := rfl
  constructor
  · rintro ⟨w, E, _, _, j, S, P, -, h1, -, h3⟩
    obtain ⟨𝔭, hS, hl⟩ := (S.eventually_cofinite_notMem.and (eventually_notMem ℓ F)).exists
    obtain ⟨𝔓, σ, hmax, hover, hσ⟩ := exists_frob (AlgebraicClosure F) 𝔭
    have hP := (h1 𝔭 hS 𝔓 hmax hover).2 σ ((frob_iff 𝔭 𝔓 σ).2 hσ)
    rw [hval, charpoly_diagonal, Fin.prod_univ_one, chi_inv, chi_frob hl hσ] at hP
    have hN : (1 : ℝ) < Ideal.absNorm 𝔭.asIdeal := mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
    specialize h3 𝔭 hS
    generalize Ideal.absNorm 𝔭.asIdeal = N at *
    have hP' : P 𝔭 = X - C ((N : E) ^ (-k)) := Polynomial.map_injective j j.injective (by rw [← hP]; simp)
    obtain ⟨ι⟩ : Nonempty (E →+* ℂ) := inferInstance
    have h4 := h3 ι ((N : ℂ) ^ (-k)) (by simp [hP'])
    rw [norm_zpow, Complex.norm_natCast] at h4
    exact neg_nonneg.1 ((one_le_zpow_iff_right₀ hN).1 (h4 ▸ Real.one_le_rpow hN.le (by positivity)))
  · intro h
    obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat h
    have h1 : (powers ℓ F fun _ : Fin 1 => (-n : ℤ)) = TateTwistExamples.tate F ℓ n :=
      MonoidHom.ext fun σ => Units.ext <| by
        rw [hval, _root_.zpow_neg, zpow_natCast]
        refine congrArg (fun x => diagonal fun _ : Fin 1 => algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) x) ?_
        exact Eq.trans (by simp; rfl) (map_units_inv PadicInt.Coe.ringHom (chi F ℓ σ ^ n)).symm
    have h2 := eventually_cofinite.1 (eventually_notMem ℓ F)
    rw [h1]
    exact ⟨_, ℚ, _, inferInstance, _, _, _, TateTwistExamples.hypotheses_tate F ℓ n h2.toFinset (by simp)⟩

theorem exists_conjugate {K L : Type} [Field K] [Field L] [Algebra F K] [Normal F K] (e e' : K →+* L)
    (h : e.comp (algebraMap F K) = e'.comp (algebraMap F K)) : ∃ s : Gal(K/F), ∀ x, e' (s x) = e x := by
  algebraize [e', e'.comp (algebraMap F K)]
  let f : K →ₐ[F] L := ⟨e, RingHom.congr_fun h⟩
  exact ⟨f.restrictNormal' K, f.restrictNormal_commutes K⟩

theorem exists_twist (h : IsDeRham ρ) : ∃ m : ℕ, HasNonnegativeWeights (twist ρ (-m)) := by
  let P (e : AlgebraicClosure F →+* PadicAlgCl ℓ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) :=
    Positive (Plus ℓ) (fun g : (localField e).fixingSubgroup => action g.1) (localRep e ρ)
  have one (e) : ∀ᶠ m : ℕ in atTop, P e (twist ρ (-m)) := by
    obtain ⟨t, H⟩ := exists_reduction e
    filter_upwards [eventually_all.2 fun i : Fin r =>
      H.eventually_mem (spanned_iff.1 ((isDeRham_iff _).1 h e) (Pi.single i 1))] with m hm
    rw [← localRep_twist] at hm
    exact eq_top_of_single fun i x => tmul_mem_of_map (hm i) (x • LinearMap.id)
      (fun g => ⟨g, rfl, fun v => by simp [localRep]⟩) (by simp [← Pi.single_smul])
  have conj (e e' : AlgebraicClosure F →+* PadicAlgCl ℓ) (ρ)
      (he : e.comp (algebraMap F _) = e'.comp (algebraMap F _)) (hP : P e ρ) : P e' ρ := by
    obtain ⟨s, hs⟩ := exists_conjugate e e' he
    refine eq_top_of_tmul fun v => tmul_mem_of_map (u := (ρ s)⁻¹.val *ᵥ v) (Submodule.eq_top_iff'.1 hP _)
      ((ρ s).val.mulVecLin.restrictScalars ℚ_[ℓ]) (fun g => ?_) ?_
    · obtain ⟨hg, hres⟩ := exists_eq_restrict e (g := g.1) (σ := s⁻¹ * (restrict e' g * s))
        fun x => by rw [← hs]; simp [restrict_spec, hs]
      refine ⟨⟨_, hg⟩, rfl, fun v => ?_⟩
      simp only [localRep, hres, LinearMap.restrictScalars_apply, mulVecLin_apply, mulVec_mulVec,
        ← Units.val_mul, ← map_mul, mul_inv_cancel_left]
    · rw [LinearMap.restrictScalars_apply, mulVecLin_apply, mulVec_mulVec, Units.mul_inv, one_mulVec]
  obtain ⟨m, hm⟩ := (eventually_all.2 fun f : Set.range fun e : AlgebraicClosure F →+* PadicAlgCl ℓ =>
    e.comp (algebraMap F _) => one f.2.choose).exists
  exact ⟨m, (iff_positive _).2 fun e => conj _ e _ (Exists.choose_spec
    (p := fun e' : AlgebraicClosure F →+* PadicAlgCl ℓ => e'.comp (algebraMap F _) = e.comp (algebraMap F _)) _)
    (hm ⟨_, e, rfl⟩)⟩

theorem geometric_of_effective (h : EffectiveRepresentationsAreArithmetic) :
    GeometricRepresentationsAreArithmetic := fun F _ _ ℓ _ r ρ h1 h2 h3 h4 => by
  obtain ⟨m, hm⟩ := exists_twist h4
  obtain ⟨h5, h6, -⟩ := (geometric_iff _).1 (((geometric_iff ρ).2 ⟨h1, h3, h4⟩).twist (-m))
  obtain ⟨w, E, _, hE, j, h7⟩ := effective_iff.1 h F ℓ r _ h5 (noSubspace_twist h2 _) h6 hm
  exact (conclusion_iff h1 h3).2 ⟨E, _, hE, j, m, w, h7⟩

theorem effective_words (h : EffectiveRepresentationsAreArithmetic) (hρ : Geometric ρ)
    (hirr : NoSubspace fun σ => (ρ σ).val) (hw : ∀ e k, IsWeight e ρ k → 0 ≤ k) : Arithmetic ρ := by
  obtain ⟨h1, h2, h3⟩ := (geometric_iff ρ).1 hρ
  obtain ⟨w, E, _, _, j, S, P, h4⟩ := effective_iff.1 h F ℓ r ρ h1 hirr h2 ((iff_weights ρ).2 ⟨h3, hw⟩)
  exact arithmetic_of_hypotheses h4

theorem norm_dvd_trace [NeZero r] (h : EffectiveRepresentationsAreArithmetic) (hρ : Geometric ρ)
    (hirr : NoSubspace fun σ => (ρ σ).val) (hw : ∀ e k, IsWeight e ρ k → 1 ≤ k) :
    ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite, ∀ (𝔓 : Ideal (𝓞 (AlgebraicClosure F)))
      (σ : Gal(AlgebraicClosure F/F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → IsArithFrobAt (𝓞 F) σ 𝔓 →
      ∃ a : PadicAlgCl ℓ, IsIntegral ℤ a ∧ (ρ σ⁻¹).val.trace = Ideal.absNorm 𝔭.asIdeal * a := by
  obtain ⟨-, E, _, _, j, w, h1⟩ := effective_words h (hρ.twist 1) (noSubspace_twist hirr 1) fun e k hk => by
    rw [IsWeight, twist_twist] at hk
    have := hw e _ hk
    omega
  filter_upwards [h1, eventually_notMem ℓ F] with 𝔭 h2 hl 𝔓 σ hmax hover hσ
  obtain ⟨a, ha⟩ := (h2.2 𝔓 σ hmax hover hσ).1 (Fintype.card (Fin r) - 1)
  have h3 := twist_frob (ρ := twist ρ 1) hl hσ 1
  rw [Nat.cast_one, twist_twist_neg, pow_one] at h3
  exact ⟨_, (map_isIntegral_int j a.isIntegral_coe).neg, by
    rw [h3, trace_smul, trace_eq_neg_charpoly_coeff, ha, smul_eq_mul]⟩

end FontaineMazurTheory.Checks.NonnegWeightExamples
