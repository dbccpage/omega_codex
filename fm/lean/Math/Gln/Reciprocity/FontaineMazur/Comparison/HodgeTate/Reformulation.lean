import Gln.Reciprocity.FontaineMazur.Comparison.HodgeTate.Filtration

open NumberField IsDedekindDomain Polynomial Matrix Filter FontaineMazurTheory.Checks.DeRhamExamples
open FontaineMazurTheory.Checks.TateTwistExamples (Hypotheses tate)
open scoped FontaineMazurTheory.Checks.TateTwistExamples

noncomputable section

namespace FontaineMazurTheory.Checks.HodgeTateExamples

section Semisimple

variable {G K : Type} [Group G] [Field K] {r : ℕ} (ρ : G →* GL (Fin r) K)

def rep : Representation K G (Fin r → K) where
  toFun σ := (ρ σ).val.mulVecLin
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' σ τ := by simp [Module.End.mul_eq_comp]

def Complemented : Prop :=
  ∀ W : Submodule K (Fin r → K), (∀ σ, ∀ v ∈ W, (ρ σ).val *ᵥ v ∈ W) →
    ∃ W' : Submodule K (Fin r → K), (∀ σ, ∀ v ∈ W', (ρ σ).val *ᵥ v ∈ W') ∧ IsCompl W W'

theorem complemented_iff : Complemented ρ ↔ (rep ρ).IsSemisimpleRepresentation := by
  have key (W W' : Subrepresentation (rep ρ)) : IsCompl W W' ↔ IsCompl W.toSubmodule W'.toSubmodule := by
    simp only [isCompl_iff, disjoint_iff, codisjoint_iff, ← Subrepresentation.toSubmodule_injective.eq_iff]
    rfl
  refine ⟨fun h => ⟨fun W => ?_⟩, fun h W hW => ?_⟩
  · obtain ⟨W', h1, h2⟩ := h W.toSubmodule fun σ v hv => W.apply_mem_toSubmodule σ hv
    exact ⟨⟨W', h1⟩, (key _ _).2 h2⟩
  · obtain ⟨W', h1⟩ := h.exists_isCompl ⟨W, hW⟩
    exact ⟨W'.toSubmodule, fun σ v hv => W'.apply_mem_toSubmodule σ hv, (key _ _).1 h1⟩

end Semisimple

theorem exists_conjugate_root {E L : Type} [Field E] [NumberField E] [Field L] [CharZero L] [IsAlgClosed L]
    (j : E →+* L) (ι : E →+* ℂ) {P : E[X]} {z : ℂ} (hz : z ∈ (P.map ι).roots) :
    ∃ α, (P.map j).IsRoot α ∧ z ∈ (minpoly ℚ α).aroots ℂ := by
  algebraize [j, ι]
  obtain ⟨h0, hz⟩ := (mem_aroots (p := P) (a := z)).1 hz
  have hi : IsIntegral E z := IsAlgebraic.isIntegral ⟨P, h0, hz⟩
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero L (minpoly E z) (minpoly.degree_pos hi).ne'
  have hm := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) hα (minpoly.monic hi)
  have hiα : IsIntegral ℚ α := isIntegral_trans (A := E) α ⟨_, minpoly.monic hi, hα⟩
  refine ⟨α, (eval_map _ _).trans (aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd E z hz) hα),
    mem_aroots.2 ⟨minpoly.ne_zero hiα, minpoly.aeval_of_isScalarTower ℚ (K := E) α z ?_⟩⟩
  rw [← hm, minpoly.aeval]

theorem one_le_of_roots {E : Type} [Field E] [NumberField E] {P : E[X]} (hP : P.Monic) (hd : P.natDegree ≠ 0)
    (hi : IsIntegral ℤ (P.coeff 0)) {c : ℝ} (hc : 0 < c) (h : ∀ ι : E →+* ℂ, ∀ z ∈ (P.map ι).roots, ‖z‖ = c) :
    1 ≤ c := by
  have key (ι : E →+* ℂ) : ‖ι (P.coeff 0)‖ = c ^ P.natDegree := by
    have hs := IsAlgClosed.splits (P.map ι)
    rw [← coeff_map, hs.coeff_zero_eq_prod_roots_of_monic (hP.map ι), norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, ← normHom_apply, map_multiset_prod, Multiset.map_congr (f := ⇑normHom) (g := fun _ => c) rfl (h ι)]
    simp [← hs.natDegree_eq_card_roots]
  obtain ⟨ι⟩ : Nonempty (E →+* ℂ) := inferInstance
  obtain ⟨ι, hι⟩ := exists_conjugate_one_le_norm (K := E) (α := ⟨_, hi⟩) fun h0 => (pow_pos hc P.natDegree).ne' <| by
    rw [← key ι, show P.coeff 0 = 0 from congrArg Subtype.val h0, map_zero, norm_zero]
  exact (one_le_pow_iff_of_nonneg hc.le hd).1 (hι.trans_eq (key ι))

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem range_iff : HodgeTateRangeForPureRepresentations ↔
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
      (j : E →+* PadicAlgCl ℓ) (w r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (S P),
      Hypotheses j w ρ S P → Complemented ρ → IsDeRham ρ → HasNonnegativeWeights ρ ∧ HasWeightsAtMost ρ w :=
  ⟨fun h F E _ _ _ _ ℓ _ j w r ρ S P H => h F E ℓ j w r ρ S P H.1 H.2.1 H.2.2.1 H.2.2.2,
    fun h F E _ _ _ _ ℓ _ j w r ρ S P a b c d => h F E ℓ j w r ρ S P ⟨a, b, c, d⟩⟩

def OfWeight (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ) : Prop :=
  Continuous ρ ∧ (rep ρ).IsSemisimpleRepresentation ∧
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* PadicAlgCl ℓ),
    ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite,
      ∃ (𝔓 : Ideal (𝓞 (AlgebraicClosure F))) (σ : Gal(AlgebraicClosure F/F)) (Q : (𝓞 E)[X]),
        𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭.asIdeal ∧ (∀ τ ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ τ = 1) ∧
        IsArithFrobAt (𝓞 F) σ 𝔓 ∧ (ρ σ⁻¹).val.charpoly = (Q.map (algebraMap _ E)).map j ∧
        ∀ α ∈ spectrum (PadicAlgCl ℓ) (ρ σ⁻¹).val, ∀ z ∈ (minpoly ℚ α).aroots ℂ,
          ‖z‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)

theorem OfWeight.hypotheses {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {w : ℤ}
    (h : OfWeight ρ w) (hr : r ≠ 0) : ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : NumberField E)
      (j : E →+* PadicAlgCl ℓ), w = n ∧ ∃ S P, Hypotheses j n ρ S P := by
  obtain ⟨hc, -, E, _, hE, j, h⟩ := h
  obtain ⟨S, hS⟩ := (eventually_cofinite.1 h).exists_finset
  choose! 𝔓 σ Q h1 h2 h3 h4 h5 h6 using fun 𝔭 (h : 𝔭 ∉ S) => not_not.1 ((hS 𝔭).not.1 h)
  let P 𝔭 := (Q 𝔭).map (algebraMap _ E)
  have good 𝔭 (h : 𝔭 ∉ S) : TateTwistExamples.GoodAt ρ 𝔭 ((P 𝔭).map j) :=
    (TateTwistExamples.goodAt_iff _ _ _).2 ⟨_, _, h1 𝔭 h, h2 𝔭 h, h3 𝔭 h, h4 𝔭 h, h5 𝔭 h⟩
  have int 𝔭 n : IsIntegral ℤ ((P 𝔭).coeff n) := by rw [coeff_map]; exact RingOfIntegers.isIntegral_coe _
  have pure 𝔭 (h : 𝔭 ∉ S) (ι : E →+* ℂ) z (hz : z ∈ ((P 𝔭).map ι).roots) :
      ‖z‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2) := by
    obtain ⟨α, hα, hz⟩ := exists_conjugate_root j ι hz
    exact h6 𝔭 h α (mem_spectrum_iff_isRoot_charpoly.2 (h5 𝔭 h ▸ hα)) z hz
  obtain ⟨𝔭, h𝔭⟩ := S.exists_notMem
  have hN : (1 : ℝ) < Ideal.absNorm 𝔭.asIdeal := mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  have := one_le_of_roots (good 𝔭 h𝔭).monic.1 (by rw [← natDegree_map j, ← h5 𝔭 h𝔭]; simpa) (int 𝔭 0)
    (by positivity) (pure 𝔭 h𝔭)
  rw [← Real.rpow_zero (Ideal.absNorm 𝔭.asIdeal : ℝ), Real.rpow_le_rpow_left_iff hN] at this
  lift w to ℕ using (by exact_mod_cast (by linarith : (0 : ℝ) ≤ w))
  exact ⟨w, E, _, hE, j, rfl, S, P, hc, good, fun 𝔭 _ => int 𝔭, by simpa only [Int.cast_natCast] using pure⟩

theorem words (h : HodgeTateRangeForPureRepresentations) {L : Type} [Field L] [Algebra ℚ_[ℓ] L]
    [FiniteDimensional ℚ_[ℓ] L] (j : L →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) L)
    {w : ℤ} (hρ : OfWeight ((GeneralLinearGroup.map j.toRingHom).comp ρ) w)
    (dR : ∀ e : AlgebraicClosure F →+* PadicAlgCl ℓ, Fontaine (localField e) (localRep e ρ))
    (e : AlgebraicClosure F →+* PadicAlgCl ℓ) : Fil e ρ 0 = periods e ρ ∧ Fil e ρ (w + 1) = {0} := by
  rw [fil_eq_periods_iff, fil_eq_zero_iff, ← forall₂_and]
  rcases eq_or_ne r 0 with rfl | hr
  · intro i hi
    obtain ⟨d, -, -, hd⟩ := (mem_jumps e ρ).1 hi
    exact (hd (Subsingleton.elim 0 d ▸ Submodule.zero_mem _)).elim
  obtain ⟨n, E, _, _, i, rfl, S, P, H⟩ := hρ.hypotheses hr
  rw [← jumps_map e ρ j]
  exact ((HodgeTateExamples.conclusion_iff _ n).1 (range_iff.1 h F E ℓ i n r _ S P H
    ((complemented_iff _).2 hρ.2.1) ((isDeRham_iff_fontaine j ρ).2 dR))).2 e

theorem tate_eq (k : ℕ) : tate F ℓ k = NonnegWeightExamples.powers ℓ F fun _ => -(k : ℤ) := by
  refine MonoidHom.ext fun σ => Units.ext (congrArg (fun c : ℚ_[ℓ] => diagonal fun _ : Fin 1 => algebraMap _ (PadicAlgCl ℓ) c)
    (?_ : PadicInt.Coe.ringHom ((TateTwistExamples.chi F ℓ σ ^ k)⁻¹).val = ((TateTwistExamples.chi F ℓ σ).val : ℚ_[ℓ]) ^ (-(k : ℤ))))
  rw [map_units_inv, Units.val_pow_eq_pow_val, map_pow, _root_.zpow_neg, zpow_natCast]
  rfl

theorem tate_example (k : ℕ) : (∃ S P, Hypotheses (Rat.castHom _) (2 * k) (tate F ℓ k) S P) ∧
    Complemented (tate F ℓ k) ∧ IsDeRham (tate F ℓ k) ∧
    HasNonnegativeWeights (tate F ℓ k) ∧ HasWeightsAtMost (tate F ℓ k) (2 * k) := by
  have h := (powers_iff (ℓ := ℓ) (F := F) (fun _ : Fin 1 => -(k : ℤ)) (2 * k)).2 fun _ => by omega
  rw [← tate_eq] at h
  obtain ⟨S, hS⟩ := (eventually_cofinite.1 (eventually_notMem ℓ F)).exists_finset
  refine ⟨⟨S, _, TateTwistExamples.hypotheses_tate F ℓ k S fun 𝔭 h => not_not.1 ((hS 𝔭).not.1 h)⟩, fun W _ => ?_,
    ((nonnegative_iff _).1 h.1).1, h⟩
  refine W.exists_isCompl.imp fun W' hW' => ⟨fun σ v hv => ?_, hW'⟩
  convert W'.smul_mem ((tate F ℓ k σ).val 0 0) hv
  ext i
  simp [mulVec, dotProduct, Subsingleton.elim i 0]

theorem artin_example (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K] [IsGalois F K]
    (E : Type) [Field E] [NumberField E] (j : E →+* PadicAlgCl ℓ) (ρ₀ : Gal(K/F) →* GL (Fin r) E)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (hρ : ρ = ((GeneralLinearGroup.map j).comp ρ₀).comp (AlgEquiv.restrictNormalHom K)) :
    (∃ S P, Hypotheses j 0 ρ S P) ∧ Complemented ρ ∧ IsDeRham ρ := by
  subst hρ
  refine ⟨TateTwistExamples.hypotheses_artin F ℓ K E j ρ₀, fun W hW => ?_, ((geometric_iff _).1 (geometric_artin K _)).2.2⟩
  have : NeZero (Nat.card Gal(K/F) : PadicAlgCl ℓ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  exact ((complemented_iff ((GeneralLinearGroup.map j).comp ρ₀)).2 inferInstance W
    ((AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)).forall.2 hW)).imp fun _ h => ⟨fun _ => h.1 _, h.2⟩

end FontaineMazurTheory.Checks.HodgeTateExamples
