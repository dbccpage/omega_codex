import Gln.Results.Clauses.EllipticCurves.Modularity.IrreducibilityLemmas
import Gln.Results.Clauses.EtaleCohomology.Automorphy.WeilDeligneIndependence
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.FontaineSemisimplification
import Gln.Reciprocity.FontaineMazur.EllipticCurves.SatoTate.Main

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Polynomial Matrix Filter Complex ReciprocityAllWeights.EtaleCohomologyOfVarieties
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Elliptic

open Etale FontaineMazurTheory.Elliptic

theorem modularity_of (bridge : St_bridge) (away : St_away) (bad : St_bad) (conductor : St_conductor) (hodge : St_hodge) (series : St_series)
    (main : Variety.ArithmeticRepresentations) (pole : PolesOfGaloisRepresentations) (grand : GrandRiemannWithPoles) (rec : ReciprocityAllWeights.GaloisAwayFromEll.Reciprocity) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists)
    (root : LocalLanglandsTheory.RootNumber) (art : TotallyRealModularity.EllipticConductor.EpsilonExponentArtinConductor) : Modularity := by
  intro k _ W _
  have := isGalois k
  have par := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1
  obtain ⟨shape, lseries⟩ := series k W
  have poly (v) (g : TotallyRealModularity.Good W v) : (factor W v).reverse = X ^ 2 - C (TotallyRealModularity.a W v) * X + C (TotallyRealModularity.q v : ℤ) := by
    have t : traceAt W v = TotallyRealModularity.a W v := by
      rw [traceAt, ((shape v).1 g).2, coeff_add, coeff_sub, coeff_C_mul_X, coeff_C_mul_X_pow, coeff_one]
      simp
    rw [((shape v).1 g).1.reverse, t]
    rfl
  obtain ⟨c₀⟩ := nonempty_equiv k
  obtain ⟨σ₀⟩ := nonempty_ringEquiv 2
  obtain ⟨ρ₀, tate₀⟩ := exists_isTateRep 2 W
  obtain ⟨R₀, ss₀, -⟩ := PureGeometricRepresentations.st_above k c₀ 2 2 _ (sys_of c₀ tate₀).1
  have sys₀ := (sys_of c₀ tate₀).ss ss₀
  obtain ⟨g₀, ⟨⟨A, alg, sat₀, exact₀, -⟩, -⟩, fss₀⟩ := sys₀.arithmetic c₀ main ss₀.2.2 σ₀
  obtain ⟨D, linv, eps, factors₀, done⟩ := Factor.exists_factors Factor.away Factor.involution Factor.embeddings S root exact₀
  obtain ⟨m, -, odd, -, -, complete⟩ := (pole k 2 σ₀ _ _ A g₀.continuous alg sat₀).2 (1 : ℕ)
  obtain rfl := odd odd_one
  obtain ⟨N, η, Λ₀, completes, zeros⟩ := complete (Factor.unit exact₀)
  obtain ⟨Λ, done⟩ : ∃ Λ, IsCompleted D (1 : ℕ) (Multiset.replicate 0 0) N η Λ := ⟨_, done _ N η Λ₀ completes zeros⟩
  obtain ⟨f, fin, exponent, rfl⟩ := Factor.conductor art k 2 σ₀ 2 R₀ D _ _ N η Λ (factors₀ 2 σ₀ R₀ exact₀) done
  choose V₀ hV₀ using fun v => (exact₀.finite v).1
  have parameter (v) : ((V₀ v).map σ₀.toRingHom).IsFrobeniusSemisimple ∧ ((V₀ v).map σ₀.toRingHom).par = LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) A :=
    ⟨ReciprocityAllWeights.FrobeniusSemisimplicity₂.frobeniusSemisimple_map_complex (x := WeilDeligneTheory.ptV k v) (fss₀ v _ (hV₀ v)) _, (exact₀.finite v).2 _ (hV₀ v)⟩
  have ae := (sys₀.matches_iff c₀ σ₀ A).1 sat₀
  have each (ℓ : ℕ) [Fact ℓ.Prime] (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) (R : PureGeometricRepresentations.Rep k ℓ 2) (sys : HasCurveFrobeniusPolynomials W R) (ss : IsSemisimple R) :
      IsGeometric (R.comp c.autCongr.symm.toMonoidHom) ∧ IsRealization 1 A (fun v => (V₀ v).map σ₀.toRingHom) D 0 c σ R ∧
        ∀ v V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V → (V.map σ.toRingHom).Iso ((V₀ v).map σ₀.toRingHom) := by
    have sat := (sys.matches_iff c σ A).2 ae
    obtain ⟨g, ⟨⟨A', -, -, exact, one⟩, -⟩, fss⟩ := sys.arithmetic c main ss σ
    obtain rfl := one A (.inl sat)
    refine ⟨g, ⟨sat, exact, (card_eq_one_iff rec c g alg sat).trans (isIrreducible_comp c), fun v V hV => ⟨(par.fss (WeilDeligneTheory.ptV k v) _ _).1, fun V' h => ?_⟩,
      factors₀ ℓ σ R exact, fun _ => rfl, fun _ _ _ e => by omega⟩, fun v V hV => (par.inj (WeilDeligneTheory.ptV k v) _ _ _).2
        (ReciprocityAllWeights.FrobeniusSemisimplicity₂.frobeniusSemisimple_map_complex (x := WeilDeligneTheory.ptV k v) (fss v V hV) _) (parameter v).1 (((exact.finite v).2 V hV).trans (parameter v).2.symm)⟩
    obtain ⟨a, e⟩ := (par.fss (WeilDeligneTheory.ptV k v) _ _).2 _ h
    exact (par.inj (WeilDeligneTheory.ptV k v) _ _ _).2 a (parameter v).1 ((e.trans ((exact.finite v).2 V hV)).trans (parameter v).2.symm)
  have cusp (ℓ : ℕ) [Fact ℓ.Prime] (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) (H : PureGeometricRepresentations.Rep k ℓ 2) (sys : HasCurveFrobeniusPolynomials W H) :
      A.card = 1 ↔ IsIrreducible H :=
    ⟨fun one => (isIrreducible_comp c).1 (isIrreducible_of_card rec c (sys.1.comp (continuous_autCongr_symm c)) alg ((sys.matches_iff c σ A).2 ae) one),
      fun irr => (each ℓ c σ H sys (self_of_irreducible sys.1 irr).2.2).2.1.cuspidal.2 irr⟩
  have generic (no : ∀ (e : k →+* ℂ) α, ¬HasComplexMultiplier (W.map e) α) : A.card = 1 := by
    obtain ⟨ℓ, prime, large, image⟩ := exists_containsSpecialLinear W no
    have : Fact ℓ.Prime := ⟨prime⟩
    obtain ⟨σ⟩ := nonempty_ringEquiv ℓ
    obtain ⟨ρ, tate⟩ := exists_isTateRep ℓ W
    refine (cusp ℓ c₀ σ _ (sys_of c₀ tate)).2 (isIrreducible_of fun v h => tate.eq_zero_of_finiteIndex image large ⊤ fun g _ => ?_)
    obtain ⟨g, rfl⟩ := c₀.autCongr.surjective g
    exact h g
  have loc (ℓ : ℕ) [Fact ℓ.Prime] (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) (H : PureGeometricRepresentations.Rep k ℓ 2) (sys : HasCurveFrobeniusPolynomials W H) (dual : IsDualTate W H)
      (v : HeightOneSpectrum (𝓞 k)) (no : (ℓ : 𝓞 k) ∉ v.asIdeal) (V) (hV : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne H v V) : (V.map σ.toRingHom).par = LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) A := by
    by_cases j : TotallyRealModularity.IsJIntegralAt₂ W v
    · obtain ⟨R, ss, im, -⟩ := PureGeometricRepresentations.st_above k c ℓ 2 H sys.1
      obtain ⟨⟨V', hV'⟩, e⟩ := (each ℓ c σ R (sys.ss ss) ss.2.2).2.1.compatible.finite v
      exact ((((away k W).2 ℓ σ H v sys.1 no).2 R dual j im ss.2.1 V V' (hV.resolve_right fun e => no e.1).2 (hV'.resolve_right fun e => no e.1).2).trans (e V' hV'))
    · have irr := (cusp ℓ c σ H sys).1 (generic fun e α h => j ((away k W).1 e α h v))
      exact ((each ℓ c σ H sys (self_of_irreducible sys.1 irr).2.2).2.1.compatible.finite v).2 V hV
  have data (v : HeightOneSpectrum (𝓞 k)) (ℓ : ℕ) [Fact ℓ.Prime] (no : (ℓ : 𝓞 k) ∉ v.asIdeal) : ∃ (σ : PadicAlgCl ℓ ≃+* ℂ) (H : PureGeometricRepresentations.Rep k ℓ 2)
      (V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P (PadicAlgCl ℓ) 2), HasCurveFrobeniusPolynomials W H ∧ IsDualTate W H ∧ WeilDeligneTheory.IsAttachedWeilDeligne k (WeilDeligneTheory.ptV k v).P (FontaineMazurTheory.Automorphy.CMFields.matrixOf H) V ∧
      (V.map σ.toRingHom).par = LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) A ∧ D.linv v = (V.map σ.toRingHom).InverseLFactor₂ ∧ IsArtinExponent (V.map σ.toRingHom) (f v) := by
    obtain ⟨σ⟩ := nonempty_ringEquiv ℓ
    obtain ⟨ρ, tate⟩ := exists_isTateRep ℓ W
    obtain ⟨V, hV⟩ := ((away k W).2 ℓ σ _ v (sys_of c₀ tate).1 no).1
    have e := loc ℓ c₀ σ _ (sys_of c₀ tate) (bridge k W ℓ c₀ ρ tate) v no V (.inl ⟨no, hV⟩)
    refine ⟨σ, _, V, sys_of c₀ tate, bridge k W ℓ c₀ ρ tate, hV, e, funext fun s => ?_,
      isArtinExponent_congr art (x := WeilDeligneTheory.ptV k v) ((parameter v).2.trans e.symm) (exponent v _ (hV₀ v))⟩
    rw [linv, LocalLanglandsTheory.localLFactorInv, ← e]
    exact par.L (WeilDeligneTheory.ptV k v) 2 _ s
  have good (v) (g : TotallyRealModularity.Good W v) : (∀ π ∈ A, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α) ∧ AutomorphicTensorProduct.satI A v = (factor W v).reverse.aroots ℂ ∧ f v = 0 ∧
      ∀ s, D.linv v s = aeval ((TotallyRealModularity.q v : ℂ) ^ (-s)) (factor W v) := by
    obtain ⟨ℓ, prime, no⟩ := exists_away v
    have : Fact ℓ.Prime := ⟨prime⟩
    obtain ⟨σ, H, V, sys, -, hV, e, l, a⟩ := data v ℓ no
    obtain ⟨𝔓, s, max, lies, frob⟩ := exists_frobenius CharactersWithLocalConditions.Qb v
    have has := sys.2 v ((shape v).1 g).1 no 𝔓 max lies
    have u := (ReciprocityAllWeights.LocalGlobalCompatibility.isUnramifiedWeilDeligne_iff no hV max lies).2 has.1
    have u' := (Variety.unramified_iff S e).2 u
    obtain ⟨Φ, deg, eq⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_charpoly_eq hV u max lies frob
    refine ⟨u', ?_, ((conductor k v ℓ σ V _ a).1 u.2).1 u.1, fun z => ?_⟩
    · rw [Polynomial.aroots_def, ← Variety.map_int σ, ← has.2 s frob, eq, Variety.charpoly_eq S e u' Φ deg]
      exact (Polynomial.roots_multiset_prod_X_sub_C _).symm
    · obtain ⟨Q, hQ, value⟩ := Factor.away k ℓ σ 2 H v V hV
      rw [l, value, Variety.eq_charpoly (hQ 𝔓 max lies s frob) fun y t ht => by rw [has.1 t ht, Units.val_one, one_mulVec], has.2 s frob, roots_map,
        ← eval_map_algebraMap, ← eval_eulerPolynomial]
      exact congrArg _ (map_factor W v).symm
  have ill (v) (g : ¬TotallyRealModularity.Good W v) : ¬(∀ π ∈ A, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α) ∧ (∀ s, D.linv v s = aeval ((TotallyRealModularity.q v : ℂ) ^ (-s)) (factor W v)) ∧
      ((TotallyRealModularity.minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers k) → f v = 1) := by
    obtain ⟨ℓ, prime, no⟩ := exists_away v
    have : Fact ℓ.Prime := ⟨prime⟩
    obtain ⟨σ, H, V, -, dual, hV, e, l, a⟩ := data v ℓ no
    obtain ⟨ram, value, mul, -⟩ := bad k W ℓ σ H v V dual no g hV
    refine ⟨fun u => ram ((Variety.unramified_iff S e).1 u), fun s => ?_, fun h => ((conductor k v ℓ σ V _ a).1 (mul h).2).2 (mul h).1⟩
    rw [l, value, (shape v).2 g]
    simp
  have euler (v s) : D.linv v s = aeval ((TotallyRealModularity.q v : ℂ) ^ (-s)) (factor W v) := (em (TotallyRealModularity.Good W v)).elim (fun g => (good v g).2.2.2 s) fun g => (ill v g).2.1 s
  have unr (v) : TotallyRealModularity.Good W v ↔ ∀ π ∈ A, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α := ⟨fun g => (good v g).1, fun u => by_contra fun g => (ill v g).1 u⟩
  obtain ⟨types, field⟩ := hodge k W 2 σ₀ R₀ A exact₀ (ae.mono fun v h => ⟨h.1, by rw [← h.2, poly v ((unr v).2 h.1)]⟩)
  have types' (τ) : D.hodge τ = {0, 1} := (congrFun (hodge_eq exact₀ (factors₀ 2 σ₀ R₀ exact₀)) τ).trans (types τ)
  refine ⟨A, _, D, f, ⟨⟨alg, parameter, fun v => ?_, fun v => ⟨(factor W v).map (algebraMap ℤ ℚ), fun s => ?_⟩, _, η, Λ, done⟩, exact₀.rank, ⟨linv, eps⟩,
    fun v s => ⟨euler v s, ?_⟩, fun v => ⟨unr v, fun g => poly v g ▸ (good v g).2.1⟩, types',
    ⟨fin, fun v => exponent v _ (hV₀ v), fun v => ⟨fun g => (good v g).2.2.1, fun h => (ill v h.not_hasGoodReduction).2.2 h, fun h ℓ prime two no => ?_⟩⟩, ?_,
    fun h => h.elim generic field⟩, ⟨c₀⟩, fun ℓ _ => ⟨nonempty_ringEquiv ℓ, exists_isTateRep ℓ W, fun c σ ρ tate => ?_⟩⟩
  · have iso (γ : ℂ ≃+* ℂ) : (((V₀ v).map σ₀.toRingHom).map γ.toRingHom).Iso ((V₀ v).map σ₀.toRingHom) :=
      (each 2 c₀ (σ₀.trans γ) R₀ sys₀ ss₀.2.2).2.2 v _ (hV₀ v)
    exact ⟨iso, fun g => rational_of_fixed fun γ =>
      (AddMonoidHom.map_trace γ.toRingHom _).trans (trace_eq_of_iso (x := WeilDeligneTheory.ptV k v) (iso γ) g)⟩
  · rw [aeval_map_algebraMap]
    exact euler v s
  · rw [euler, coefficient]
    split_ifs with g
    · have q0 : (TotallyRealModularity.q v : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
      rw [((shape v).1 g).2, show 1 - 2 * s = 1 + (-s + -s) by ring, cpow_add _ _ q0, cpow_add _ _ q0, cpow_one, ← sq]
      simp
    · rw [(shape v).2 g]
      simp
  · have : Fact ℓ.Prime := ⟨prime⟩
    obtain ⟨σ, H, V, -, dual, hV, -, -, a⟩ := data v ℓ no
    exact (conductor k v ℓ σ V _ a).2 W H dual two no hV ((bad k W ℓ σ H v V dual no h.not_hasGoodReduction hV).2.2.2 h)
  · obtain ⟨L, diff, growth, -, prod⟩ := Variety.growth grand S (Factor.unit exact₀) linv done
    have prod' (s : ℂ) (h : 3 / 2 < s.re) : HasProd (fun v => (D.linv v s)⁻¹) (L s) := by
      simpa only [pow_zero, div_one] using prod s (by push_cast; linarith)
    obtain ⟨entire, value⟩ := completed_eq done (gamma_eq types' (factors₀ 2 σ₀ R₀ exact₀).middle) diff prod'
    obtain ⟨sign, eq⟩ := Variety.sign done fun v s => by
      rw [euler, euler, ← map_neg, ← Complex.ofReal_natCast, Variety.cpow_conj_of_pos (Nat.cast_nonneg _)]
      exact (Polynomial.aeval_algHom_apply (starRingEnd ℂ).toIntAlgHom _ _).symm
    refine ⟨_, L, Λ, η, rfl, diff, growth, entire, fun s h => ⟨(prod' s h).unique ?_, prod' s h⟩, fun s h => ?_, sign, fun s => ?_, fun s h => ?_, done⟩
    · simpa only [euler] using lseries s h
    · rw [value s h, ofReal_natCast]
      rfl
    · rw [eq s]
      norm_num
    · rw [done.zeros s h]
      norm_num
  have sys := sys_of c tate
  have dual := bridge k W ℓ c ρ tate
  generalize (cohomology ρ).comp c.autCongr.toMonoidHom = H at sys dual
  have sat := (sys.matches_iff c σ A).2 ae
  refine ⟨fun B => ⟨fun h => IsobaricReciprocityDirectSums.form_unique h sat, fun h => h ▸ sat⟩,
    fun v no => ⟨((away k W).2 ℓ σ H v sys.1 no).1.imp fun _ h => .inl ⟨no, h⟩, loc ℓ c σ H sys dual v no⟩,
    ⟨(PureGeometricRepresentations.st_above k c ℓ 2 H sys.1).imp fun _ => And.left, fun R ss => each ℓ c σ R (sys.ss ss) ss.2.2⟩, fun R v e ss mem along => ?_,
    cusp ℓ c σ H sys, fun one => self_of_irreducible sys.1 ((cusp ℓ c σ H sys).1 one)⟩
  obtain ⟨geo, real, -⟩ := each ℓ c σ R (sys.ss ss) ss.2.2
  obtain ⟨⟨V, hV⟩, eq⟩ := real.compatible.finite v
  refine ((unr v).trans (Variety.unramified_iff S (eq V hV))).trans ?_
  obtain ⟨e₀, G, ι, b, hV⟩ := (hV.resolve_left fun e => e.1 mem).2
  have dR : FontaineMazurTheory.DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ R := fun e φ y => by
    obtain ⟨t, mem, eq⟩ := geo.deRham.coefficientsIn (e.comp c.symm.toRingEquiv.toRingHom) φ y
    refine ⟨t, mem, fun g s hs => ?_⟩
    have := eq g (c.autCongr s) fun x => by simpa using hs (c.symm x)
    rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this
  have same (z : 𝓞 k) : ‖e₀ (algebraMap k CharactersWithLocalConditions.Qb z)‖ < 1 ↔ ‖e (algebraMap k CharactersWithLocalConditions.Qb z)‖ < 1 :=
    (hV.mem_iff (algebraMap (𝓞 k) CharactersWithLocalConditions.Zb z)).symm.trans ((SetLike.ext_iff.1 (WeilDeligneTheory.ptV k v).ov z).trans (along z))
  exact ⟨fun u => (ReciprocityAllWeights.LocalGlobalCompatibility.isCrystalline_of_isUnramifiedWeilDeligne ss.1 dR hV u).move same,
    fun h => ReciprocityAllWeights.LocalGlobalCompatibility.isUnramifiedWeilDeligne_of_isCrystalline ss.1 dR hV (h.move fun z => (same z).symm)⟩

end MainClauses.ArithmeticGeometry.Elliptic
