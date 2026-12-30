import Gln.Results.AllFields.ArchimedeanComponents.CuspidalHilbertSpace
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped InnerProductSpace

noncomputable section
namespace MainClauses.ArithmeticGeometry.Infinity
namespace Global
open AutomorphicRepresentationsGL (Cusp G1 Γ1)
open RamanujanSelberg (G GK RationalTimesCentre IsAdelicModelComparison ipK isoB)
open RamanujanSelberg.CentralEquivariantCoefficient (F F_meas F_smul F_gam dia_rank_eq_scalar)

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {e : G K n ≃ₜ* GK K n}

theorem quotient (he : IsAdelicModelComparison e) {μ₁ : Measure (G1 K (Fin n))} {D : Set (G1 K (Fin n))} (hμ : μ₁.IsHaarMeasure) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K _) D μ₁) :
    ∃ (μ : Measure (G K n ⧸ RationalTimesCentre K n)) (κ : ℂ), κ ≠ 0 ∧ IsProbabilityMeasure μ ∧ SMulInvariantMeasure (G K n) _ μ ∧
      ∀ P : G K n → ℂ, Continuous P → (∀ u ∈ RationalTimesCentre K n, ∀ g, P (u * g) = P g) →
        ∫ y, P y.out⁻¹ ∂μ = κ * ∫ y in D, P (e.symm y.1) ∂μ₁ := by
  have hf := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ₁ D hμ hD).1
  have := WhittakerFunctionals.right_of_lattice μ₁ hD hf
  have hD' : IsFundamentalDomain (Γ1 K (Fin n)) D μ₁ := hD
  have d0 : μ₁ D ≠ 0 := hD'.measure_ne_zero (NeZero.ne μ₁)
  have dT := hf.ne
  refine ⟨((μ₁ D)⁻¹ • μ₁.restrict D).map (F e), (((μ₁ D).toReal)⁻¹ : ℝ), ?_, ⟨?_⟩, ⟨fun c s hs => ?_⟩, fun P cP hP => ?_⟩
  · exact_mod_cast inv_ne_zero (ENNReal.toReal_ne_zero.2 ⟨d0, dT⟩)
  · rw [Measure.map_apply F_meas MeasurableSet.univ]
    simp [ENNReal.inv_mul_cancel d0 dT]
  · have hA : MeasurableSet (F e ⁻¹' s) := F_meas hs
    have hc : Measurable fun q : G K n ⧸ RationalTimesCentre K n => c • q := (continuous_const_smul c).measurable
    have hA' : MeasurableSet ((· * AutomorphicRepresentationsGL.pj (e c⁻¹)) ⁻¹' (F e ⁻¹' s)) := (measurable_mul_const _) hA
    have key : F e ⁻¹' ((fun q => c • q) ⁻¹' s) = (· * AutomorphicRepresentationsGL.pj (e c⁻¹)) ⁻¹' (F e ⁻¹' s) := by
      ext y; simp [F_smul isoB he]
    rw [Measure.map_apply F_meas (hc hs), Measure.map_apply F_meas hs, key, Measure.smul_apply, Measure.smul_apply]
    congr 1
    rw [← lintegral_indicator_one hA', ← lintegral_indicator_one hA]
    have := SymplecticTransfer.WhittakerL2Bounds.setLIntegral_fundamentalDomain_mul_right (μ := μ₁) hD' (f := (F e ⁻¹' s).indicator 1)
      (fun γ hγ g => by classical simp only [Set.indicator, Set.mem_preimage, F_gam isoB he γ hγ, Pi.one_apply]) (AutomorphicRepresentationsGL.pj (e c⁻¹))
    exact this
  · have out : ∀ g : G K n, P ((g : G K n ⧸ RationalTimesCentre K n).out⁻¹) = P g⁻¹ := fun g => by
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (RationalTimesCentre K n) g
      rw [hh, _root_.mul_inv_rev, hP _ (inv_mem h.2)]
    have hQ : Continuous fun q : G K n ⧸ RationalTimesCentre K n => P q.out⁻¹ := by
      refine (isQuotientMap_quotient_mk' (s := QuotientGroup.leftRel (RationalTimesCentre K n))).continuous_iff.2 ?_
      have : Continuous fun g : G K n => P ((g : G K n ⧸ RationalTimesCentre K n).out⁻¹) := by
        simp only [out]
        exact cP.comp continuous_inv
      exact this
    have eq : ∀ y, P ((F e y).out⁻¹) = P (e.symm y.1) := fun y => (out _).trans (congrArg P (inv_inv _))
    refine (integral_map (μ := (μ₁ D)⁻¹ • μ₁.restrict D) (F_meas (e := e)).aemeasurable
      (f := fun q : G K n ⧸ RationalTimesCentre K n => P q.out⁻¹) hQ.aestronglyMeasurable).trans ?_
    rw [integral_smul_measure]
    simp only [eq]
    rw [ENNReal.toReal_inv, Complex.real_smul]

theorem invariant (he : IsAdelicModelComparison e) {π : Cusp K (Fin n)} (hu : π.Unitary) {φ ψ : GK K n → ℂ} (hφ : φ ∈ π.1) (hψ : ψ ∈ π.1) :
    ∀ u ∈ RationalTimesCentre K n, ∀ g, φ (e (u * g)) * star (ψ (e (u * g))) = φ (e g) * star (ψ (e g)) := by
  let H : Subgroup (G K n) :=
    { carrier := {u | ∀ g, φ (e (u * g)) * star (ψ (e (u * g))) = φ (e g) * star (ψ (e g))}
      mul_mem' := fun {a b} ha hb g => by rw [mul_assoc, ha, hb]
      one_mem' := fun g => by rw [one_mul]
      inv_mem' := fun {a} ha g => by rw [← ha (a⁻¹ * g), mul_inv_cancel_left] }
  obtain ⟨ω, hω⟩ := π.exists_cc
  have : RationalTimesCentre K n ≤ H := sup_le (by
    rintro _ ⟨γ, rfl⟩ g
    rw [map_mul, (isoB K n e he).1, π.rat hφ, π.rat hψ]) (by
    rintro _ ⟨t, rfl⟩ g
    obtain ⟨z, hz⟩ := (isoB K n e he).2.2.2.2.2 t
    have c1 : (ω.χ z : ℂ) * star (ω.χ z : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, RankinSelbergTheory.UnitaryExponents.norm_centralCharacter_eq_one_of_unitary hu hω]; simp
    rw [← dia_rank_eq_scalar, map_mul, hz, hω φ hφ, hω ψ hψ, star_mul']
    linear_combination (φ (e g) * star (ψ (e g))) * c1)
  exact fun u hu => this hu

theorem unique (e : G K n ≃ₜ* GK K n) (μ μ' : Measure (G K n ⧸ RationalTimesCentre K n)) (p : IsProbabilityMeasure μ) (p' : IsProbabilityMeasure μ')
    (i : SMulInvariantMeasure (G K n) _ μ) (i' : SMulInvariantMeasure (G K n) _ μ') : μ = μ' :=
  have : LocallyCompactSpace (G K n) := e.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  have : SecondCountableTopology (G K n) := e.toHomeomorph.secondCountableTopology
  CyclicBaseChange.V.invariantProbMeasureUnique_holds (G K n) (RationalTimesCentre K n) μ μ' p p' i i'

theorem re_zero {π : Cusp K (Fin n)} (hu : π.Unitary) {s : ℂ} (hc : AutomorphicRepresentationsGL.Cen π.1 s) : s.re = 0 := by
  obtain ⟨s', s0, hs'⟩ := hu
  obtain ⟨φ, p, g, q⟩ := π.exists_ne
  have a := mul_right_cancel₀ q ((hc φ p 1 g).symm.trans (hs' φ p 1 g))
  have : ‖Complex.exp (s * ((1 : ℝ) : ℂ))‖ = ‖Complex.exp (s' * ((1 : ℝ) : ℂ))‖ := by rw [a]
  rw [Complex.norm_exp, Complex.norm_exp] at this
  simpa [s0] using this
end Global

open Global in
theorem s_global (b : St_bridge) (_ : St_module) : St_global := fun K _ _ n ρ c u => by
  have hn := c.1
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  obtain ⟨π, o⟩ := AutomorphicRepComparison.dnR K n e he ρ c
  have hu := (AutomorphicRepComparison.ofR K n e he hn ρ π o).2.2.1.1 u
  obtain ⟨D, hc, μ₁, Dm, hμ, hD, -, ip⟩ := CyclicBaseChange.V.HilbertDerivativeAdmissibility.dat' π
  have hs := re_zero hu hc
  obtain ⟨μ, κ, κ0, p, v, q⟩ := quotient he hμ hD
  obtain ⟨i, hi⟩ := D.i.exists_extend
  replace hi : ∀ φ : π.1, i φ.1 = D.i φ := DFunLike.congr_fun hi
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, a⟩ := AutomorphicRepComparison.e0 K n e he
  have g := (a _).2 (good D)
  have V : ρ.V = (AutomorphicRepComparison.fin π).map (LinearMap.funLeft ℂ ℂ e.toMulEquiv) := o.2
  have main : ∀ (𝕜 : Type) [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* RamanujanSelberg.G K n), Good D (e.toMulEquiv.toMonoidHom.comp j) →
      (∃ σ, Spans σ j ρ.V) ∧ ∃ R i, Unitarised j ρ.V R i ∧
        ∀ μ : Measure (RamanujanSelberg.G K n ⧸ RamanujanSelberg.RationalTimesCentre K n), IsProbabilityMeasure μ → SMulInvariantMeasure (RamanujanSelberg.G K n) _ μ → ∃ κ : ℂ, κ ≠ 0 ∧
          ∀ φ ∈ ρ.V, ∀ ψ ∈ ρ.V, ∀ g, ∫ y, φ (y.out⁻¹ * j g) * star (ψ y.out⁻¹) ∂μ = κ * ⟪i ψ, R.ρ g (i φ)⟫_ℂ := fun 𝕜 _ j h => by
    rw [V]
    refine ⟨(spans D hs b hn h).imp fun σ => spans_comp _ j, _, _, unitarised_comp _ j (unitarised D hs hn h hi),
      fun μ' p' v' => ⟨κ, κ0, ?_⟩⟩
    obtain rfl := unique e μ μ' p p' v v'
    rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ g
    replace hφ : φ ∈ π.1 := ((AutomorphicRepComparison.u1 K n hn π).1.le hφ).1
    replace hψ : ψ ∈ π.1 := ((AutomorphicRepComparison.u1 K n hn π).1.le hψ).1
    have m := π.rinv (e (j g)) _ hφ
    have := q (fun x => SymplecticTransfer.rt (e (j g)) φ (e x) * star (ψ (e x)))
      (((π.cont m).comp e.continuous).mul (continuous_star.comp ((π.cont hψ).comp e.continuous))) (invariant he hu m hψ)
    simp only [e.apply_symm_apply] at this
    rw [LinearMap.comp_apply, LinearMap.comp_apply, back, back, hi ⟨φ, hφ⟩, hi ⟨ψ, hψ⟩, CyclicBaseChange.V.HilbertDerivativeAdmissibility.RR_rho_i_eq_i_rt]
    refine .trans (.trans ?_ this) (congrArg (κ * ·) (ip ⟨_, m⟩ ⟨ψ, hψ⟩).symm)
    exact integral_congr_ae (.of_forall fun y => congrArg (fun x => φ x * star (ψ (e y.out⁻¹))) (map_mul e _ _))
  exact ⟨⟨μ, ⟨p, v⟩, fun μ' h => unique e μ' μ h.1 p h.2 v⟩,
    fun w => ⟨fun f => main _ _ ((g w).1 f), fun f cf => main _ _ ((g w).2 f cf)⟩⟩

end MainClauses.ArithmeticGeometry.Infinity
