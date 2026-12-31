import Gln.Results.AllFields.WeilDeligneOperations.Characters
import Gln.Results.AllFields.WeilDeligneOperations.ExactnessAboveEll
import Gln.Results.AllFields.WeilDeligneOperations.EulerProducts
import Gln.Results.Clauses.AutomorphicForms.Functoriality.Main
import Gln.Results.Clauses.LFunctions.Growth.Main
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex FontaineMazurTheory.Automorphy.CMFields

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob)
open MainClauses.ArithmeticGeometry.FunctorialOperations (ComplexWeilDeligne Rep IsComplexWeilDeligneOf Weights Corresponds)

section
variable {x : Pt} {φ ψ : WeilDeligneTheory.Par x}

theorem eq_of_character_eq_of_no_monodromy (a : Unr φ) (b : Unr ψ) (h : chP x φ = chP x ψ) : φ = ψ := by
  have key {φ : WeilDeligneTheory.Par x} (a : Unr φ) : ((φ.map fun c => (c.1.1, c.2)).map fun c => c.1.1 * nrm x.k x.P c.2).sum = chP x φ ∧
      (φ.map fun c => (c.1.1, c.2)).map (fun c => ((c.1, 0), c.2)) = φ := by
    rw [Multiset.map_map, Multiset.map_map]
    refine ⟨congrArg Multiset.sum (Multiset.map_congr rfl fun c m => ?_), (Multiset.map_congr rfl fun c m => ?_).trans (Multiset.map_id _)⟩
    · have z : c.1.2 = 0 := (a c m).1
      simp [seg, z]
    · exact Prod.ext (Prod.ext rfl (a c m).1.symm) rfl
  rw [← (key a).2, ← (key b).2, words.2.2.2.1.constituents.inj x ((key a).1.trans (h.trans (key b).1.symm))]

theorem differentiable_parameterLFactorInv (φ : WeilDeligneTheory.Par x) : Differentiable ℂ (ParameterLFactorInv φ) := by
  have q : (x.q : ℂ) ≠ 0 := Loc.q_ne x
  refine Two.differentiable_multiset_prod₂ φ (fun a s => (locOf x).Linv a.1 (s + a.2)) fun a _ => ?_
  by_cases u : IsUnramifiedIrreducible a.1.1
  · have : (fun s : ℂ => (locOf x).Linv a.1 (s + a.2)) = fun s => 1 - a.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + a.2 + (a.1.2 : ℂ) / 2)) :=
      funext fun _ => ite_eq_left u
    rw [this]
    exact ((Differentiable.const_cpow (by fun_prop) (.inl q)).const_mul _).const_sub _
  · have : (fun s : ℂ => (locOf x).Linv a.1 (s + a.2)) = fun _ => 1 := funext fun _ => ite_eq_right u
    rw [this]
    exact differentiable_const _

theorem parameterLFactorInv_ne {s : ℂ} (h : ∀ a ∈ φ, 1 - a.2 < s.re) : ParameterLFactorInv φ s ≠ 0 := by
  refine Multiset.prod_ne_zero fun m => ?_
  obtain ⟨a, m, e⟩ := Multiset.mem_map.1 m
  have q : 1 < x.q := (weil.phi x).2.2.1
  by_cases u : IsUnramifiedIrreducible a.1.1
  · have e' : 1 - a.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + a.2 + (a.1.2 : ℂ) / 2)) = 0 := (ite_eq_left u).symm.trans e
    have n := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.1 e')
    beta_reduce at n
    rw [norm_one, norm_mul, u.norm weil x, one_mul, norm_natCast_cpow_of_pos (by omega)] at n
    refine (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast q) ?_).ne' n
    have := h a m
    have : (0 : ℝ) ≤ a.1.2 := Nat.cast_nonneg _
    simp only [neg_re, add_re, div_ofNat_re, natCast_re, ofReal_re]
    linarith
  · exact one_ne_zero ((ite_eq_right u).symm.trans e)

end

variable {F : Fld} [NumberField F] {i : Qb ≃ₐ[F] AlgebraicClosure F} {ℓ n : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {ρ ρ' : Rep F ℓ n} {A : Isob F}

omit [NumberField F] in
theorem back (ρ : Rep F ℓ n) : (ρ.comp i.autCongr.toMonoidHom).comp i.autCongr.symm.toMonoidHom = ρ :=
  MonoidHom.ext fun g => congrArg ρ (i.autCongr.apply_symm_apply g)

theorem geo (h : IsGeometric ρ) : PureGeometricRepresentations.Geo i (ρ.comp i.autCongr.toMonoidHom) := by
  rwa [PureGeometricRepresentations.Geo, back]

theorem matches_congr (h : ∀ g, (ρ' g).val.charpoly = (ρ g).val.charpoly) : MainClauses.ArithmeticGeometry.Matches σ ρ' A ↔ MainClauses.ArithmeticGeometry.Matches σ ρ A := by
  simp only [MainClauses.ArithmeticGeometry.Matches, h]

theorem pure_congr (h : ∀ g, (ρ' g).val.charpoly = (ρ g).val.charpoly) {w} : PureOf i σ ρ' w ↔ PureOf i σ ρ w := by
  simp only [PureOf, IsPure, MonoidHom.comp_apply, h]

theorem weights_congr (g : IsGeometric ρ') (h : ∀ g, (ρ' g).val.charpoly = (ρ g).val.charpoly) {e a} (k : Weights i ρ e a) : Weights i ρ' e a := by
  have ext : FontaineMazurTheory.Character.Euler.extendedTrace (ρ'.comp i.autCongr.toMonoidHom) = FontaineMazurTheory.Character.Euler.extendedTrace (ρ.comp i.autCongr.toMonoidHom) := by
    rw [Above.extendedTrace_eq_trace, Above.extendedTrace_eq_trace]
    exact funext (PureGeometricRepresentations.trace_matrixOf fun g => PureGeometricRepresentations.trace_eq (h _))
  obtain ⟨b, hb⟩ := (PureGeometricRepresentations.st_geo F i ℓ n _).2.1 (geo g) e
  obtain rfl : a = b := k.hasWeightsAt.unique (ext ▸ hb.hasWeightsAt)
  exact hb

theorem good (g : IsGeometric ρ) : ∀ᶠ v : AutomorphicTensorProduct.Pl F in cofinite, (ℓ : 𝓞 F) ∉ v.asIdeal ∧
    ∀ s ∈ (ptV F v).P.inertia Gal(CharactersWithLocalConditions.Qb/F), ρ.comp i.autCongr.toMonoidHom s = 1 := by
  refine (PureGeometricRepresentations.eventually_away F ℓ).and ?_
  refine (((PureGeometricRepresentations.st_geo F i ℓ n _).1.1 (geo g)).2.1.preimage (f := IsDedekindDomain.HeightOneSpectrum.asIdeal)
    fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext).subset fun v hv => ?_
  refine ⟨_, (ptV F v).max, ⟨(ptV F v).ov.symm⟩, ?_⟩
  by_contra k
  exact hv fun g hg => not_not.1 fun ne => k ⟨g, hg, ne⟩

theorem pure_iff (c : Corresponds i σ ρ A) (w : ℤ) : PureOf i σ ρ w ↔ Growth.exponents A ⊆ {-(w : ℝ) / 2} := by
  obtain ⟨wt, ex⟩ := c.exact
  obtain ⟨-, same, temp⟩ := PureGeometricRepresentations.st_members PureGeometricRepresentations.st_geo compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ F i ℓ σ n _ A wt (geo c.geometric) ex
  obtain ⟨v⟩ := Growth.place F
  refine ⟨fun p => ?_, fun h => ?_⟩
  · rw [Growth.exponents_eq A v]
    rintro _ ⟨a, m, rfl⟩
    exact temp w (same w p) v a m
  · have := PureGeometricRepresentations.infinite_primes F
    refine Eventually.frequently (((good (i := i) c.geometric).and (Transfer.Finite.unr_ae A)).mono fun v ⟨k, u⟩ 𝔓 max lies g frob α root => ?_)
    have mem := (Polynomial.mem_roots ((charpoly_monic _).map σ.toRingHom).ne_zero).2 (root.map (f := σ.toRingHom))
    rw [(PureGeometricRepresentations.at_unramified compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ ex k.1 k.2).2 𝔓 max lies g frob, ← u.2] at mem
    have norm : ‖σ α‖ = _ := PureGeometricRepresentations.norm_of_mem_sat u.1 (fun a m => h ((Growth.exponents_eq A v).ge ⟨a, m, rfl⟩)) _ mem
    have q : (ptV F v).q = Ideal.absNorm v.asIdeal := (weil.phi (ptV F v)).2.2.2
    rw [norm, q, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show -(-(w : ℝ) / 2) * (2 : ℕ) = w by push_cast; ring, Real.rpow_intCast]

variable [away : Fact St_character]

theorem isPair (g : IsGeometric ρ) (m : MainClauses.ArithmeticGeometry.Matches σ ρ A) : IsPair i σ ρ A := by
  have ex := (exactOperations.2.2.1 F i ℓ σ).2 n
  have par := words.2.2.2.1.classes
  obtain ⟨R', ss, im, fontaine⟩ := exists_semisimplification i ((PureGeometricRepresentations.st_geo F i ℓ n _).1.1 (geo (i := i) g)).1
  have g₀ := ((PureGeometricRepresentations.st_image F i ℓ n n R' _).2 im).1 (geo g)
  have s₀ : IsSemisimplification ρ (R'.comp i.autCongr.symm.toMonoidHom) := ⟨PureGeometricRepresentations.semisimple_comp i ss.2.2, fun s =>
    (ss.2.1 _).trans (congrArg (fun t => (ρ t).val.charpoly) (i.autCongr.apply_symm_apply s))⟩
  have all (ρ') (s : IsSemisimplification ρ ρ') : Corresponds i σ ρ' A := by
    obtain ⟨T, hT⟩ := IsobaricReciprocityDirectSums.st_brauerNesbitt IsobaricReciprocityDirectSums.st_decompose _ _ n _ ρ' s₀.1 s.1 fun t => PureGeometricRepresentations.trace_eq ((s₀.2 t).trans (s.2 t).symm)
    refine ((ex ρ' (MainClauses.ArithmeticGeometry.FunctorialOperations.Galois.geometric_image ⟨LinearMap.mulRight _ (T⁻¹).val ∘ₗ LinearMap.mulLeft _ T.val, fun t => ?_⟩ g₀) s.1).2 A).2
      ((matches_congr s.2).2 m)
    rw [hT]
    rfl
  have c₀ := all _ s₀
  have weil (v V) (hV : IsComplexWeilDeligneOf i σ ρ v V) : ch V.ρ = chP (ptV F v) (finiteParameter (ptV F v) A) := by
    obtain ⟨V, hV, rfl⟩ := hV
    obtain ⟨wt, exact⟩ := c₀.exact
    rw [PureGeometricRepresentations.comp_comp] at exact
    obtain ⟨U, hU, traces⟩ : ∃ U, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R' v U ∧ ∀ s, (U.ρ s).trace = (V.ρ s).trace := by
      rcases hV with ⟨k, hV⟩ | ⟨k, hV⟩
      · obtain ⟨U, hU⟩ := (exact.finite v).1
        refine ⟨U, hU, fun s => ?_⟩
        have hU' := (hU.resolve_right fun h => k h.1).2
        exact (away.out (ptV F v) ℓ n _ _ hU' s).symm.trans
          ((PureGeometricRepresentations.trace_matrixOf (fun t => PureGeometricRepresentations.trace_eq (ss.2.1 t)) _).trans (away.out (ptV F v) ℓ n _ _ hV s))
      · exact (fontaine g₀.deRham v V hV).imp fun U h => ⟨.inr ⟨k, h.1⟩, h.2⟩
    rw [← (exact.finite v).2 U hU]
    refine .trans (congrArg subgroupExtendByZero₃ (funext fun s => ?_)) (par.chP (ptV F v) n (U.map σ.toRingHom)).symm
    exact (AddMonoidHom.map_trace σ.toRingHom (V.ρ s)).symm.trans ((congrArg σ.toRingHom (traces s).symm).trans (AddMonoidHom.map_trace σ.toRingHom (U.ρ s)))
  have parameter : ∀ᶠ v in cofinite, ∀ V, IsComplexWeilDeligneOf i σ ρ v V → V.par = finiteParameter (ptV F v) A := by
    filter_upwards [good (i := i) g, Transfer.Finite.unr_ae A] with v k u V hV
    refine eq_of_character_eq_of_no_monodromy (x := ptV F v) ?_ u.1 ((par.chP _ n V).trans (weil v V hV))
    obtain ⟨V, hV, rfl⟩ := hV
    have u := (ReciprocityAllWeights.LocalGlobalCompatibility.isUnramifiedWeilDeligne_map (σ := σ)).2 ((ReciprocityAllWeights.LocalGlobalCompatibility.isUnramifiedWeilDeligne_iff k.1 (hV.resolve_right fun h => k.1 h.1).2
      (ptV F v).max ⟨(ptV F v).ov.symm⟩).2 k.2)
    exact (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_of _ u.1 u.2).1
  refine ⟨g, m, ⟨⟨_, s₀⟩, fun ρ' s => ⟨all ρ' s, fun e h => ⟨weights_congr (all ρ' s).geometric s.2, weights_congr g fun t => (s.2 t).symm⟩⟩⟩,
    fun v => ⟨(IsobaricReciprocityDirectSums.st_exists F i ℓ n ρ g v).elim fun V hV => ⟨_, V, hV, rfl⟩, weil v⟩, parameter, fun V hV => ?_,
    fun w => ⟨(pure_congr s₀.2).symm.trans (pure_iff c₀ w), fun p => ⟨?_, ?_⟩⟩⟩
  · have L (v) : (V v).InverseLFactor₂ = ParameterLFactorInv (l := locOf (ptV F v)) (V v).par := funext fun s => (par.L _ n _ s).symm
    have ae : ∀ᶠ v in cofinite, (V v).InverseLFactor₂ = localLFactorInv A v := parameter.mono fun v h => (L v).trans (congrArg ParameterLFactorInv (h _ (hV v)))
    obtain ⟨⟨Ξ, f, -, -, c, -⟩, -⟩ := Growth.result.2.2.1 F A
    let S := (eventually_cofinite.1 ae).toFinset
    have mer {f : ℂ → ℂ} (h : Differentiable ℂ f) (s) : MeromorphicAt f s := (h.analyticAt s).meromorphicAt
    refine ⟨ae, fun s => f s / ((Growth.allPoles A).map (s - 1 - ·)).prod * ((∏ v ∈ S, localLFactorInv A v s) / ∏ v ∈ S, (V v).InverseLFactor₂ s), fun s _ => ?_, fun s hs => ?_⟩
    · exact ((mer c.finite.1 s).fun_div (mer (Two.differentiable_multiset_prod₂ _ (fun z s => s - 1 - z) fun _ _ => by fun_prop) s)).fun_mul
        ((mer (Differentiable.fun_finsetProd fun v _ => differentiable_parameterLFactorInv _) s).fun_div
          (mer (Differentiable.fun_finsetProd fun v _ => L v ▸ differentiable_parameterLFactorInv _) s))
    · have ne (v) : localLFactorInv A v s ≠ 0 := parameterLFactorInv_ne fun a m => hs _ ((Growth.exponents_eq A v).ge ⟨a, m, rfl⟩)
      exact hasProd_change (c.product s hs).2 S ne fun v h => congrFun (not_not.1 (mt (eventually_cofinite.1 ae).mem_toFinset.2 h)) s
  · obtain ⟨B, -, -, e, u⟩ := (pureMotives.2.2.2.1 F i ℓ σ n _ w (geo g) p).form
    exact u A (.inl (by rwa [back])) ▸ e
  · have := (functionalEquation.2.2.2.2.1 F i ℓ σ n _ w (geo g) p).2.2.2.2
    rwa [back] at this

theorem existence : Existence := fun F _ i ℓ n _ σ ρ g => by
  obtain ⟨A, -, m, u⟩ := pureMotives.2.2.2.2.2 F ℓ σ n ρ g
  exact ⟨⟨A, isPair g m, fun B h => u B h.weak⟩, fun A => ⟨fun h => h.weak, isPair g⟩⟩

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
