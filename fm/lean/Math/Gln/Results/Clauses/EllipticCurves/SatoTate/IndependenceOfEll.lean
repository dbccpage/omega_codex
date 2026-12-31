import Gln.Results.Clauses.EllipticCurves.SatoTate.Statement
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.Eigenvalues
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.UnitaryPart
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.GeometricRepresentations
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.GaloisStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Statement

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Filter Polynomial FontaineMazurTheory.SatoTate
open GeneralLinearForms.MainStatements₂ (Equidistributed Shifted Isobaric IsLAlgebraic₂ OverField ComplexUnitaryGroup₂ unitaryMatrixEigenvalues)

namespace MainClauses.ArithmeticGeometry.Law

namespace Indep

section
variable {r : ℕ} {M M' : Matrix (Fin r) (Fin r) ℂ}

theorem continuous_coefficients : Continuous (coefficients (r := r)) := continuous_pi fun i => by
  have e (M : Matrix (Fin r) (Fin r) ℂ) := M.charpoly_coeff_eq_sum_minors (r - i) (by simp)
  simp only [Fintype.card_fin, Nat.sub_sub_self i.2.le] at e
  simp only [coefficients, e]
  exact continuous_const.mul (continuous_finsetSum _ fun s _ => (continuous_id.matrix_submatrix _ _).matrix_det)

theorem degree_eq (M : Matrix (Fin r) (Fin r) ℂ) : M.charpoly.natDegree = r := M.charpoly_natDegree_eq_dim.trans (Fintype.card_fin r)

theorem coefficients_eq_iff : coefficients M = coefficients M' ↔ M.charpoly = M'.charpoly := by
  refine ⟨fun h => Polynomial.ext fun n => ?_, fun h => funext fun i => congrArg (·.coeff i) h⟩
  rcases lt_trichotomy n r with lt | rfl | gt
  · exact congrFun h ⟨n, lt⟩
  · have a := M.charpoly_monic.coeff_natDegree
    have b := M'.charpoly_monic.coeff_natDegree
    rw [degree_eq] at a b
    rw [a, b]
  · rw [coeff_eq_zero_of_natDegree_lt ((degree_eq M).trans_lt gt), coeff_eq_zero_of_natDegree_lt ((degree_eq M').trans_lt gt)]

theorem charpoly_eq (h : M.charpoly.roots = M'.charpoly.roots) : M.charpoly = M'.charpoly := by
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq M.charpoly_monic IsAlgClosed.card_roots_eq_natDegree, h,
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq M'.charpoly_monic IsAlgClosed.card_roots_eq_natDegree]

end

section
variable {F K K' : Type} [Field F] [NumberField F] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [Group K'] [TopologicalSpace K'] [IsTopologicalGroup K'] [CompactSpace K'] {r : ℕ}
  {x : HeightOneSpectrum (𝓞 F) → K} {x' : HeightOneSpectrum (𝓞 F) → K'}

variable (K) in
theorem exists_haar [MeasurableSpace K] [BorelSpace K] : ∃ ν : Measure K, ν.IsHaarMeasure ∧ IsProbabilityMeasure ν :=
  ⟨Measure.haarMeasure ⊤, inferInstance, ⟨by
    rw [← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self⟩⟩

theorem isEquidistributed (h : Equidistributed x) : IsEquidistributed x := by
  let _ := borel K
  have : BorelSpace K := ⟨rfl⟩
  obtain ⟨ν, haar, prob⟩ := exists_haar K
  refine ⟨ν, haar, prob, fun f hf cl => ?_⟩
  refine ((h.1 ν f hf cl).comp tendsto_natCast_atTop_atTop).congr fun X => ?_
  have e : {v : RamanujanSelberg.Pl F | RamanujanSelberg.q v ≤ (X : ℝ)} = primesUpTo F X := Set.ext fun v => Nat.cast_le (α := ℝ) (m := Ideal.absNorm v.asIdeal) (n := X)
  simp only [Function.comp, e]

theorem equidistributed_map (h : Equidistributed x) (p : K →ₜ* K') (onto : Function.Surjective p) : Equidistributed fun v => p (x v) := by
  refine ⟨fun μ _ _ f hf cl => ?_, fun d s => ?_⟩
  · let _ := borel K
    have : BorelSpace K := ⟨rfl⟩
    obtain ⟨ν, haar, prob⟩ := exists_haar K
    have hp : Continuous p := map_continuous p
    have : (ν.map p).IsHaarMeasure := Measure.isHaarMeasure_map_of_isFiniteMeasure ν p.toMonoidHom hp onto
    have := Measure.isProbabilityMeasure_map (μ := ν) hp.measurable.aemeasurable
    rw [Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ (ν.map p), integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]
    exact h.1 ν (fun k => f (p k)) (hf.comp hp) fun g k => by rw [map_mul, map_mul, map_inv, cl]
  · have e : (GeneralLinearForms.MainStatements₂.fixedDim fun y => (s y).val) = GeneralLinearForms.MainStatements₂.fixedDim fun y => (s.comp p y).val :=
      congrArg (Set.finrank ℂ) (Set.ext fun _ => onto.forall)
    rw [e]
    exact h.2 d (s.comp p)

theorem mean (h : IsEquidistributed x) (m : K →* Matrix (Fin r) (Fin r) ℂ) (hm : Continuous m) [inst : MeasurableSpace K] [BorelSpace K] (ν : Measure K)
    [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (f : (Fin r → ℂ) → ℂ) (hf : Continuous f) :
    HasNaturalMean (fun v => f (coefficients (m (x v)))) (∫ c, f c ∂ν.map fun k => coefficients (m k)) := by
  obtain rfl : inst = borel K := BorelSpace.measurable_eq
  let _ := borel K
  obtain ⟨μ, haar, prob, h⟩ := h
  obtain rfl := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ ν
  have hc : Continuous fun k => coefficients (m k) := continuous_coefficients.comp hm
  rw [integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable]
  refine h (fun k => f (coefficients (m k))) (hf.comp hc) fun g k => congrArg f (coefficients_eq_iff.2 ?_)
  rw [map_mul, Matrix.charpoly_mul_comm, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]

variable (h : IsEquidistributed x) (h' : IsEquidistributed x') (m : K →* Matrix (Fin r) (Fin r) ℂ) (hm : Continuous m)
  (m' : K' →* Matrix (Fin r) (Fin r) ℂ) (hm' : Continuous m') (same : ∀ᶠ v in cofinite, (m (x v)).charpoly = (m' (x' v)).charpoly)
include h h' hm hm' same

theorem law_eq [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    [MeasurableSpace K'] [BorelSpace K'] (ν' : Measure K') [ν'.IsHaarMeasure] [IsProbabilityMeasure ν'] :
    (ν.map fun k => coefficients (m k)) = ν'.map fun k => coefficients (m' k) := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => Complex.ofReal_injective ?_
  have hf : Continuous fun c => (f c : ℂ) := Complex.continuous_ofReal.comp f.continuous
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact tendsto_nhds_unique ((mean h m hm ν _ hf).congr (same.mono fun v e => by rw [coefficients_eq_iff.2 e])) (mean h' m' hm' ν' _ hf)

theorem range_subset : (Set.range fun k => (m k).charpoly) ⊆ Set.range fun k => (m' k).charpoly := by
  let _ := borel K
  have : BorelSpace K := ⟨rfl⟩
  let _ := borel K'
  have : BorelSpace K' := ⟨rfl⟩
  obtain ⟨ν, _, _⟩ := exists_haar K
  obtain ⟨ν', _, _⟩ := exists_haar K'
  have hc : Continuous fun k => coefficients (m k) := continuous_coefficients.comp hm
  have hc' : Continuous fun k => coefficients (m' k) := continuous_coefficients.comp hm'
  have o := (isCompact_range hc').isClosed.isOpen_compl
  have e := congrArg (· (Set.range fun k => coefficients (m' k))ᶜ) (law_eq h h' m hm m' hm' same ν ν')
  simp only [Measure.map_apply hc.measurable o.measurableSet, Measure.map_apply hc'.measurable o.measurableSet] at e
  rw [Set.preimage_compl (f := fun k => coefficients (m' k)), Set.preimage_range, Set.compl_univ, measure_empty] at e
  rintro _ ⟨k, rfl⟩
  obtain ⟨k', hk⟩ := not_not.1 (Set.eq_empty_iff_forall_notMem.1 ((o.preimage hc).eq_empty_of_measure_zero e) k)
  exact ⟨k', coefficients_eq_iff.1 hk⟩

end

theorem isAlgebraic_unit {w : ℂ} (h : IsAlgebraic ℚ w) : IsAlgebraic ℚ (w / ‖w‖) := by
  rw [div_eq_mul_inv]
  refine h.mul (IsAlgebraic.of_pow two_pos ?_).inv
  rw [← Complex.mul_conj']
  exact h.mul (h.algHom (Complex.conjAe.toAlgHom.restrictScalars ℚ))

theorem unit_mul {z : ℂ} {t : ℝ} (hz : ‖z‖ = 1) (ht : 0 < t) : z * t / ‖z * t‖ = z := by
  rw [norm_mul, hz, one_mul, Complex.norm_of_nonneg ht.le, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 ht.ne')]

variable {F : Type} [Field F] [NumberField F]

theorem roots_unit (O : OverField F) (P : Shifted F) (alg : IsLAlgebraic₂ P) : ∀ᶠ v in cofinite,
    Isobaric.roots (P.map Prod.fst) v = (P.roots v).map (fun α : ℂ => α / ‖α‖) ∧ ∀ z ∈ P.roots v, IsAlgebraic ℚ z := by
  have each (y) (hy : y ∈ P) : ∀ᶠ v in cofinite, ∀ z ∈ y.1.roots v, ‖z‖ = 1 ∧ IsAlgebraic ℚ (z * (RamanujanSelberg.q v ^ (-y.2) : ℝ)) := by
    obtain ⟨k, hk⟩ := (O.algebraicity y.1 y.2 fun y' e => alg y' (Multiset.mem_singleton.1 e ▸ hy)).pure
    filter_upwards [hk, (O.foundations.invariants y.1).unramified] with v a u z hz
    refine ⟨(O.ramanujan.1 y.1).unramified v u.1 z hz, ?_⟩
    have i := (a _ (Multiset.mem_bind.2 ⟨_, Multiset.mem_singleton_self _, Multiset.mem_map_of_mem _ hz⟩)).1
    have ne : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
    have e : (RamanujanSelberg.q v : ℂ) = (Ideal.absNorm v.asIdeal : ℕ) := Complex.ofReal_natCast _
    rw [e] at i
    exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.2 ne))) ((isAlgebraic_natCast _).pow k)
      (i.tower_top (A := ℚ)).isAlgebraic
  filter_upwards [(eventually_all_finite P.finite_toSet).2 each] with v h
  have pos : 0 < RamanujanSelberg.q v := Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))
  refine ⟨?_, fun w hw => ?_⟩
  · refine (Multiset.bind_map _ _ _).trans (Eq.trans (Multiset.bind_congr fun y hy => ?_) (Multiset.map_bind _ _ _).symm)
    rw [Multiset.map_map]
    exact (Multiset.map_id _).symm.trans (Multiset.map_congr rfl fun z hz => (unit_mul (h y hy z hz).1 (Real.rpow_pos_of_pos pos _)).symm)
  · obtain ⟨y, hy, hw⟩ := Multiset.mem_bind.1 hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    exact (h y hy z hz).2

theorem exists_group (N : GeneralLinearForms.MainStatements₂.Result ∧ GeneralLinearForms.MainStatements₂.AllFieldsComplements) (P : Shifted F) (alg : IsLAlgebraic₂ P) (r : ℕ) (rank : ∃ᶠ v in cofinite, (P.roots v).card = r) :
    ∃ (Γ : Subgroup (ComplexUnitaryGroup₂ r)) (x : RamanujanSelberg.Pl F → Γ), CompactSpace Γ ∧ Equidistributed x ∧
      ∀ᶠ v in cofinite, (x v).val.val.charpoly.roots = (P.roots v).map fun α : ℂ => α / ‖α‖ := by
  have u := roots_unit (N.1.fields F) P alg
  obtain ⟨D, -⟩ := (N.2.fields F).sato.components Unit (fun _ => P.map Prod.fst) fun _ => Or.inr (u.mono fun v h z hz => by
    rw [h.1] at hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    exact isAlgebraic_unit (h.2 w hw))
  have roots : ∀ᶠ v in cofinite, ((D.g v).val ()).val.charpoly.roots = (P.roots v).map fun α : ℂ => α / ‖α‖ :=
    (D.roots.and u).mono fun v h => (h.1 ()).trans h.2.1
  obtain ⟨v, rk, e⟩ := (rank.and_eventually roots).exists
  have e' := congrArg Multiset.card e
  rw [IsAlgClosed.card_roots_eq_natDegree, degree_eq, Multiset.card_map, rk] at e'
  subst e'
  let p : D.Γ →* ComplexUnitaryGroup₂ (Isobaric.rank (P.map Prod.fst)) := (Pi.evalMonoidHom _ ()).comp D.Γ.subtype
  have hp : Continuous p := (continuous_apply ()).comp continuous_subtype_val
  have : CompactSpace p.range := isCompact_iff_compactSpace.1 (isCompact_range hp)
  exact ⟨p.range, _, this, equidistributed_map D.law ⟨p.rangeRestrict, hp.subtype_mk _⟩ p.rangeRestrict_surjective, roots⟩

theorem frobenius {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}
    {A : AutomorphicTensorProduct.Isob F} (mat : Matches σ ρ A) : ∀ᶠ v in cofinite, ∃ φ, IsFrobenius v φ ∧ ((ρ φ).val.map σ.toRingHom).charpoly.roots = AutomorphicTensorProduct.satI A v := by
  have := FontaineMazurTheory.DeRham.Kummer.isGalois_rat F (AlgebraicClosure F)
  filter_upwards [mat] with v m
  have fr := isFrobenius_frob (AlgebraicClosure F) v
  refine ⟨_, fr, ?_⟩
  obtain ⟨𝔓, max, lies, acts⟩ := fr
  have e := m.2 𝔓 max lies _ acts
  rwa [inv_inv, ← Matrix.charpoly_map] at e

end Indep

open Indep in
theorem independence_of (geometric : SatoTateMaximalCompact.Geometric) (isobaric : SatoTateMaximalCompact.Isobaric) (D : GaloisRepDefinitionsComparison) (N : GeneralLinearForms.MainStatements₂.Result ∧ GeneralLinearForms.MainStatements₂.AllFieldsComplements) :
    Independence := by
  intro F _ A alg
  obtain ⟨P, same, -⟩ := (D F).1.2.1 A
  obtain ⟨σ₀⟩ := SatoTateMaximalCompact.GeometricRepresentations₃.nonempty_ringEquiv 2
  obtain ⟨ρ₀, -, -, mat₀, -⟩ := (isobaric F A alg).1 2 σ₀
  have := infinite_primes F
  obtain ⟨Γ, x, compact, equi, roots⟩ := exists_group N P ((((D F).1.2.2 P A).2 same).2.2 alg) (AutomorphicTensorProduct.rank A)
    (((frobenius mat₀).and same).mono fun v ⟨⟨φ, _, e⟩, s⟩ => by
      rw [← s, ← e, IsAlgClosed.card_roots_eq_natDegree, degree_eq]).frequently
  have roots' : ∀ᶠ v in cofinite, (x v).val.val.charpoly.roots = (AutomorphicTensorProduct.satI A v).map fun α : ℂ => α / ‖α‖ :=
    (roots.and same).mono fun v h => by rw [h.1, h.2]
  have equi' := isEquidistributed equi
  let m : Γ →* Matrix (Fin (AutomorphicTensorProduct.rank A)) (Fin (AutomorphicTensorProduct.rank A)) ℂ := (Submonoid.subtype _).comp Γ.subtype
  have hm : Continuous m := continuous_subtype_val.comp continuous_subtype_val
  obtain ⟨i, b⟩ : ∃ i : MeasurableSpace Γ, @BorelSpace Γ _ i := ⟨borel Γ, @BorelSpace.mk _ _ (borel Γ) rfl⟩
  obtain ⟨μ, _, _⟩ := exists_haar Γ
  refine ⟨Γ, x, μ.map fun k => coefficients (m k), compact, equi', equi, roots',
    Measure.isProbabilityMeasure_map (continuous_coefficients.comp hm).measurable.aemeasurable, mean equi' m hm μ, ?_, fun ℓ _ =>
    ⟨SatoTateMaximalCompact.GeometricRepresentations₃.nonempty_ringEquiv ℓ, fun σ => ⟨((isobaric F A alg).1 ℓ σ).imp fun ρ h => ⟨h.1, h.2.2.1⟩, fun ρ geo mat => ?_⟩⟩⟩
  · intro i' b' ν _ _
    obtain rfl : i' = i := b'.measurable_eq.trans b.measurable_eq.symm
    rw [Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν μ]
    rfl
  have law := geometric F ℓ σ.toRingHom _ ρ geo
  refine ⟨law, fun G hG => ?_⟩
  obtain ⟨y, classes, hy⟩ := law.equidistributed G hG
  have : CompactSpace G := isCompact_iff_compactSpace.1 hG.prop.2
  let n : G →* Matrix (Fin (AutomorphicTensorProduct.rank A)) (Fin (AutomorphicTensorProduct.rank A)) ℂ := (Units.coeHom _).comp G.subtype
  have hn : Continuous n := Units.continuous_val.comp continuous_subtype_val
  have eq : ∀ᶠ v in cofinite, (n (y v)).charpoly = (m (x v)).charpoly := by
    filter_upwards [roots', frobenius mat, SatoTateMaximalCompact.GeometricRepresentations₃.eventually_isUnramified geo.2, eventually_natCast_notMem F ℓ] with v e ⟨φ, fr, s⟩ unr away
    obtain ⟨g, -, h⟩ := (classes v away unr φ fr (y v)).2 (IsConj.refl _)
    have k := SatoTateMaximalCompact.Unitary.roots_part SatoTateMaximalCompact.st_part ((SatoTateMaximalCompact.isUnitaryPart_iff _ _).1 h)
    rw [SatoTateMaximalCompact.Unitary.charpoly_conj, s, ← e] at k
    exact charpoly_eq k
  exact ⟨(range_subset hy equi' n hn m hm eq).antisymm (range_subset equi' hy m hm n hn (eq.mono fun _ => Eq.symm)),
    fun ν _ _ => law_eq hy equi' n hn m hm eq ν μ⟩

end MainClauses.ArithmeticGeometry.Law
