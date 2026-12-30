import Gln.Results.AllFields.SatoTateIndependence.Steps
import Gln.Results.AllFields.Lifts.ChartsGaloisGroups
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.GenericGaloisGroup
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Main
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.CompactUnitaryGroups
import Gln.Reciprocity.LocalLanglands.WeilGroups.LocalMaps

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter Topology Function
open GeneralLinearForms.Unique (Cpt)

namespace SectionsAndComplements.Close.Gr.Two
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open Transfer (Grp)
open Joint (HasLogarithmicMean)

theorem s_generic : St_generic := fun F _ _ => by
  obtain ⟨a, ε, rec, L⟩ := models.2.1.2.2.1
  obtain ⟨k, _, ⟨σ⟩⟩ := (Field.result.2.2 a ε rec L F).1.1
  obtain ⟨J, lies⟩ := FunctorialLifts.exists_lies σ
  have c₁ := FunctorialLifts.continuous_galOf_symm lies
  have c₂ := FunctorialLifts.continuous_galOf lies
  have : SecondCountableTopology GQ := (⟨GaussianFoundations.Motives.GalQ⟩ : Cpt).sc
  have : SecondCountableTopology Gal(AlgebraicClosure F/F) := (Homeomorph.mk (FunctorialLifts.galOf lies).symm.toEquiv c₁ c₂).isEmbedding.secondCountableTopology
  refine ⟨inferInstance, inferInstance, this, GeneralLinearForms.Unique.t_generic (AuxiliaryCompactGroup F) (Name.Generic.wreath _ c₁ c₂
    (GeneralLinearForms.MainStatements₂.Unique3.ModelsModuloCentre.wreath (Γ := ⟨GaussianFoundations.Motives.GalQ⟩) GeneralLinearForms.Unique.t_kummer (Gal k) k.fixingSubgroup_isOpen)), fun D k _ σ θ ⟨J, lies, t⟩ => ?_⟩
  exact ⟨⟨(FunctorialLifts.galOf lies).toMonoidHom.comp (D.gal.subgroupComap (Gal k)), (FunctorialLifts.continuous_galOf lies).comp (((WeilAux.gal_cont D).comp continuous_subtype_val).subtype_mk _)⟩,
    ⟨J, lies, t⟩, fun z => AlgEquiv.ext (J.surjective.forall.2 fun y => (FunctorialLifts.galOf_apply lies _ y).trans (t (k.fixingSubgroupEquiv ⟨D.gal z, z.2⟩) y).symm)⟩

namespace System
variable {F : Type} [Field F] [NumberField F]

theorem mean_zero {a : RamanujanSelberg.Pl F → ℂ} (h : ∀ᶠ v in cofinite, a v = 0) : HasLogarithmicMean a 0 := by
  have : ContinuousMul ℂ := NonUnitalSeminormedRing.toContinuousMul (α := ℂ)
  have t : Tendsto (fun x : ℝ => (∑ᶠ v ∈ {v | ¬a v = 0}, a v * Real.log (RamanujanSelberg.q v) / RamanujanSelberg.q v) * (((Real.log x)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (_ * ((0 : ℝ) : ℂ))) :=
    tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp Real.tendsto_log_atTop.inv_tendsto_atTop)
  rw [Complex.ofReal_zero, mul_zero] at t
  refine t.congr' (((eventually_all_finite h).2 fun v _ => eventually_ge_atTop (RamanujanSelberg.q v)).mono fun x m => ?_)
  have s {v} (n : v ∈ support fun v => a v * Real.log (RamanujanSelberg.q v) / RamanujanSelberg.q v) : ¬a v = 0 := fun z => n (by simp [z])
  dsimp only
  rw [Complex.ofReal_inv, ← div_eq_mul_inv]
  exact congrArg (· / _) (finsum_mem_inter_support_eq _ _ _ (Set.ext fun v => ⟨fun n => ⟨m v n.1, n.2⟩, fun n => ⟨s n.2, n.2⟩⟩))

theorem frequently {G : Cpt} {x : RamanujanSelberg.Pl F → G} [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (h : ∀ f : G → ℂ, Continuous f → (∀ a b, f (a * b * a⁻¹) = f b) → HasLogarithmicMean (fun v => f (x v)) (∫ g, f g ∂μ)) {O : Set G} (o : IsOpen O) {g₀} (h₀ : g₀ ∈ O) :
    ∃ᶠ v in cofinite, ∃ y, y * x v * y⁻¹ ∈ O := fun none => by
  obtain ⟨φ, zero, one, mem⟩ := exists_continuous_zero_one_of_isClosed o.isClosed_compl (isClosed_singleton (x := g₀)) (Set.disjoint_singleton_right.2 fun a => a h₀)
  have c (k : G) : Continuous fun g : G => φ (g⁻¹ * k * g) := φ.continuous.comp (by fun_prop)
  let f : G → ℝ := fun k => ∫ g, φ (g⁻¹ * k * g) ∂μ
  have hf : Continuous f := continuous_of_dominated (bound := fun _ => 1) (fun k => (c k).aestronglyMeasurable)
    (fun k => .of_forall fun g => (Real.norm_of_nonneg (mem _).1).trans_le (mem _).2) (integrable_const _) (.of_forall fun g => φ.continuous.comp (by fun_prop))
  have cl (a k : G) : f (a * k * a⁻¹) = f k := by
    refine Eq.trans ?_ (integral_mul_left_eq_self (μ := μ) (fun g : G => φ (g⁻¹ * k * g)) a⁻¹)
    refine congrArg (integral μ) (funext fun g => congrArg φ ?_)
    group
  have pos₀ : 0 < f g₀ := (c g₀).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (.of_compactSpace _) (fun g => (mem _).1)
    (by rw [inv_one, one_mul, mul_one, one (Set.mem_singleton g₀)]; exact one_ne_zero)
  have pos : 0 < ∫ k, f k ∂μ := hf.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _) (fun k => integral_nonneg fun g => (mem _).1) pos₀.ne'
  have e := tendsto_nhds_unique (h (fun k => (f k : ℂ)) (Complex.continuous_ofReal.comp hf) fun a k => congrArg _ (cl a k)) (mean_zero (none.mono fun v hv => show (f (x v) : ℂ) = 0 by
    have z (g : G) : φ (g⁻¹ * x v * g) = 0 := zero fun a => hv ⟨g⁻¹, by rwa [inv_inv]⟩
    simp only [f, z, integral_zero, Complex.ofReal_zero]))
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at e
  exact pos.ne' e

variable [CompactSpace Gal(AlgebraicClosure F/F)] [T2Space Gal(AlgebraicClosure F/F)] [SecondCountableTopology Gal(AlgebraicClosure F/F)]
  {D D' : Datum} {k k' : Fld} [NumberField k] [NumberField k'] {σ : k ≃+* F} {σ' : k' ≃+* F} {θ : Gal(Qb/k) ≃* Gal(AlgebraicClosure F/F)} {θ' : Gal(Qb/k') ≃* Gal(AlgebraicClosure F/F)}
  {γ : Grp D k →ₜ* AuxiliaryCompactGroup F} {γ' : Grp D' k' →ₜ* AuxiliaryCompactGroup F}

omit [NumberField F] [NumberField k] in
theorem exists_chart (t : Along σ θ γ) : ∃ (J : Qb ≃+* AlgebraicClosure F) (lies : ∀ a : k, J a = algebraMap F _ (σ a)), ∀ z, γ z = FunctorialLifts.galOf lies ⟨D.gal z, z.2⟩ :=
  have ⟨⟨J, lies, e⟩, a⟩ := t
  ⟨J, lies, fun z => (a z).trans (AlgEquiv.ext (J.surjective.forall.2 fun y => (e _ y).trans (FunctorialLifts.galOf_apply lies ⟨D.gal z, z.2⟩ y).symm))⟩

omit [NumberField k] [NumberField k'] in
theorem same_frobenius (t : Along σ θ γ) (t' : Along σ' θ' γ') {v z'} (f : Gb.IsFrobenius σ' v z') : ∃ z, Gb.IsFrobenius σ v z ∧ γ z = γ' z' := by
  obtain ⟨J, lies, e⟩ := exists_chart t
  obtain ⟨J', lies', e'⟩ := exists_chart t'
  obtain ⟨p', x', g, c, W', q⟩ := f
  let u : GQ := (J.trans J'.symm).toRatAlgEquiv
  have Ju (y) : J' (u y) = J y := J'.apply_symm_apply _
  have emb (a) : u (Gb.embedding σ a) = Gb.embedding σ' a := J'.injective ((Ju _).trans ((lies (σ.symm a)).trans (.trans (by rw [σ.apply_symm_apply, σ'.apply_symm_apply]) (lies' (σ'.symm a)).symm)))
  have := (WeilAux.prime_max D' p' x').1
  obtain ⟨p, x, P⟩ := WeilAux.prime_onto D ((D'.prime p' x').comap (MulSemiringAction.toRingHom GQ (𝓞 Qb) u)) (Ideal.comap_isMaximal_of_surjective _ fun a => ⟨u⁻¹ • a, smul_inv_smul _ _⟩)
  have key (b : 𝓞 Qb) : b ∈ D.prime p x ↔ u • b ∈ D'.prime p' x' := P ▸ Iff.rfl
  have W : D.Weil (Gb.embedding σ) v p x (u⁻¹ * g * u) (-1) := by
    obtain ⟨w, w', i, j, s, d⟩ := W'
    refine ⟨fun a => (w a).trans ?_, fun a => u.symm_apply_eq.2 ((congrArg g (emb a)).trans ((w' a).trans (emb a).symm)), i, j, s, fun b => (key _).2 ?_⟩
    · rw [key, show u • RingOfIntegers.mapRingHom (Gb.embedding σ) a = RingOfIntegers.mapRingHom (Gb.embedding σ') a from RingOfIntegers.ext (emb a)]
    · rw [smul_sub, smul_pow', smul_pow', mul_smul, mul_smul, smul_inv_smul]
      exact d _
  have l := WeilAux.loc_gal D p x _ 1 (WeilAux.inW_of_weil D F _ v p x _ _ W)
  have l' : D'.gal z' = g := q ▸ WeilAux.loc_gal D' p' x' _ c (WeilAux.inW_of_weil D' F _ v p' x' _ _ W')
  refine ⟨⟨D.loc p x _ 1, show D.gal _ ∈ Gal k from l.symm ▸ FunctorialLifts.mem_gal.2 (σ.symm.surjective.forall.2 W.2.1)⟩, ⟨p, x, _, 1, W, rfl⟩, ?_⟩
  rw [e, e']
  refine AlgEquiv.ext (J.surjective.forall.2 fun y => (FunctorialLifts.galOf_apply lies _ y).trans ?_)
  rw [← Ju y, FunctorialLifts.galOf_apply, ← Ju]
  dsimp only
  rw [l, l']
  exact congrArg J' (u.apply_symm_apply _)

end System
end SectionsAndComplements.Close.Gr.Two
