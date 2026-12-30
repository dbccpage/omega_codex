import Gln.Results.Clauses.LFunctions.Varieties.Statement
import Gln.Results.Clauses.LFunctions.Varieties.SignAndGrowth
import Gln.Results.Clauses.LFunctions.Varieties.EulerFactors
import Gln.Results.Clauses.EtaleCohomology.Automorphy.HasseWeil
import Gln.Results.Clauses.LFunctions.SerreFactors.EulerFactorsAwayFromEll
import Gln.Results.Clauses.EtaleCohomology.Automorphy.CommonIsobaricSum
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Statement
import Gln.PadicHodgeTheory.DeRham.Global.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.GoodPlaces
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.Statement

set_option autoImplicit false

open NumberField IsDedekindDomain AlgebraicGeometry Matrix Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Variety

open Etale

section

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {A : AutomorphicTensorProduct.Isob F} {v : HeightOneSpectrum (𝓞 F)}
  {V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (h : WeilDeligneTheory.WeilDeligneRep₂.par (V.map σ.toRingHom) = LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV F v) A)
include S h

theorem unramified_iff : (∀ π ∈ A, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α) ↔ ReciprocityAllWeights.LocalGlobalCompatibility.IsUnramifiedWeilDeligne V := by
  have iff (π : AutomorphicTensorProduct.CF F) := (LocalCoefficients.Det.parOps S _ (WeilDeligneTheory.ptV F v) π.f).2.2.2.2.2.1
  refine .trans ⟨fun u => AutomorphicRepresentationsGL.GaloisRepresentationBasics.of_unr _ fun a mem => ?_, fun u π mem => ReciprocityAllWeights.LocalGlobalCompatibility.exists_heckeM ((iff π).2 fun a ha => ?_)⟩ (ReciprocityAllWeights.LocalGlobalCompatibility.isUnramifiedWeilDeligne_map (σ := σ))
  · obtain ⟨π, hπ, ha⟩ := Multiset.mem_bind.1 (h ▸ mem : a ∈ LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV F v) A)
    obtain ⟨α, hα⟩ := u π hπ
    exact (iff π).1 hα.1 a ha
  · refine (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_of _ u.1 u.2).1 a ?_
    rw [h]
    exact Multiset.mem_bind.2 ⟨π, mem, ha⟩

theorem charpoly_eq (u : ∀ π ∈ A, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α) (Φ : (WeilDeligneTheory.ptV F v).W) (deg : WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P Φ = -1) :
    (V.ρ Φ).charpoly.map σ.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (AutomorphicTensorProduct.satI A v) := by
  have u' := (ReciprocityAllWeights.LocalGlobalCompatibility.isUnramifiedWeilDeligne_map (σ := σ)).2 ((unramified_iff S h).1 u)
  have poly := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_of _ u'.1 u'.2).2
  have same := AutomorphicRepresentationsGL.GaloisRepresentationBasics.rho_eq (x := WeilDeligneTheory.ptV F v) (V.map σ.toRingHom).ρ u'.2 Φ
  rw [show WeilDeligneTheory.deg (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P Φ = -1 from deg, neg_neg, zpow_one] at same
  rw [h] at poly
  rw [← Matrix.charpoly_map]
  refine (congrArg Matrix.charpoly same).trans (poly.trans (congrArg AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((Multiset.map_bind ..).trans (Multiset.bind_congr fun π mem => ?_))))
  obtain ⟨α, hα⟩ := u π mem
  exact (AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf (LocalCoefficients.Det.locP S) (x := WeilDeligneTheory.ptV F v) (LocalCoefficients.locF_holds _ _ π.f v).1.1 hα).2.trans (IsobaricReciprocityDirectSums.sat_eq hα).symm

end

theorem map_int {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (P : Polynomial ℤ) :
    (P.map (Int.castRingHom (PadicAlgCl ℓ))).map σ.toRingHom = P.map (algebraMap ℤ ℂ) := by
  rw [Polynomial.map_map, RingHom.ext_int (σ.toRingHom.comp _) (algebraMap ℤ ℂ)]

theorem hasseWeilSerre_of (weil : Etale.WeilConjectures) (wd : IndependenceAtEveryPlace) (etale : EtaleCohomology) (aut : SerreFactorsAreAutomorphic)
    (artin : ArtinConductor) (grand : GrandRiemannWithPoles) (wm : FontaineMazurTheory.WeightMonodromyForPureRepresentations) (pure : PureAtAllPlaces) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : HasseWeilSerre := by
  intro k _ X f d hf
  have := isGalois k
  obtain ⟨b, P, h⟩ := weil k X f d hf
  refine ⟨b, P, h, fun i => ?_⟩
  obtain ⟨n, A, U, D, m, system, ⟨c₀⟩, all⟩ := wd k X f d hf i
  obtain ⟨ρ₀, coh₀⟩ := h.cohomology 2 i
  obtain rfl := (all 2).2.2.1 _ ρ₀ coh₀
  obtain ⟨σ₀⟩ := (all 2).1
  have real₀ := (all 2).2.2.2 c₀ σ₀ ρ₀ coh₀
  obtain ⟨linv, eps, -⟩ := aut k 2 σ₀ _ ρ₀ A i real₀.compatible D real₀.factors
  obtain ⟨C, η, Λ, done⟩ := system.completed
  have good (v) (g : HasGoodReduction d f v) :
      (∀ π ∈ A, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α) ∧ AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (AutomorphicTensorProduct.satI A v) = (P i v).map (algebraMap ℤ ℂ) := by
    obtain ⟨ℓ, prime, away⟩ := exists_away v
    have : Fact ℓ.Prime := ⟨prime⟩
    obtain ⟨⟨σ⟩, ⟨ρ, coh⟩, -, each⟩ := all ℓ
    obtain ⟨⟨V, hV⟩, par⟩ := (each c₀ σ ρ coh).compatible.finite v
    have hV' := (hV.resolve_right fun e => away e.1).2
    obtain ⟨𝔓, s, max, lies, frob⟩ := exists_frobenius CharactersWithLocalConditions.Qb v
    have has := (h.independent ℓ i _ ρ coh).2.2 v g away 𝔓 max lies
    have u := (ReciprocityAllWeights.LocalGlobalCompatibility.isUnramifiedWeilDeligne_iff away hV' max lies).2 has.1
    have u' := (unramified_iff S (par V hV)).2 u
    obtain ⟨Φ, deg, eq⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_charpoly_eq hV' u max lies frob
    exact ⟨u', by rw [← charpoly_eq S (par V hV) u' Φ deg, ← eq, has.2 s frob, map_int]⟩
  refine ⟨A, U, D, m, ⟨system, ⟨linv, eps⟩, fun v => ?_, fun v g => ⟨(good v g).1, ?_⟩, ⟨C, η, Λ, done, ?_⟩, ?_⟩, ⟨c₀⟩,
    fun ℓ _ => ⟨(all ℓ).1, fun c σ ρ coh => ?_⟩⟩
  · obtain ⟨ℓ, prime, away⟩ := exists_away v
    have : Fact ℓ.Prime := ⟨prime⟩
    obtain ⟨⟨σ⟩, ⟨ρ, coh⟩, -, each⟩ := all ℓ
    obtain ⟨Q, hQ, eq⟩ := (each c₀ σ ρ coh).factors.away v away
    obtain ⟨T, cont, frob, int, size⟩ := h.hypotheses coh c₀
    obtain ⟨𝔔, s, max', lies', acts'⟩ := exists_frobenius (AlgebraicClosure k) v
    obtain ⟨span, N, nil, ⟨τ, hτ, exp⟩, -, bij⟩ := wm k ℚ ℓ (algebraMap ℚ _) i _ _ T _ cont frob int size v 𝔔 s away max' lies' acts'
    obtain ⟨𝔓, max, lies, inert, acts⟩ := exists_prime c₀ max' lies'
    replace acts := acts s _ acts'
    replace hQ := hQ 𝔓 max lies _ acts
    have one := NumberField.HeightOneSpectrum.one_lt_absNorm v
    have each (z) (hz : z ∈ (Q.map σ.toRingHom).roots) : IsIntegral ℤ z ∧ ∃ j ≤ i, ‖z‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ j := by
      obtain ⟨α, rfl⟩ := σ.surjective z
      have hQ' := hQ
      rw [← map_inv] at hQ'
      refine (weights one span (fun n => (bij n).injOn) hQ' (fun y hy => (Factor.exp_mulVec_eq_iff nil).1 ?_) σ.toRingHom
        (Polynomial.IsRoot.of_map (f := σ.toRingHom) (Polynomial.isRoot_of_mem_roots hz) σ.injective)).imp_left (map_isIntegral_int σ)
      rw [← exp]
      exact hy _ (inert τ hτ)
    obtain ⟨Q₀, rat⟩ := system.euler v
    obtain ⟨Z, monic, roots⟩ := exists_integer one (fun z hz => (each z hz).1) fun s => (eq s).symm.trans (rat s)
    refine ⟨Z, monic, roots ▸ eq, fun z hz => (each z (roots ▸ hz)).2, fun g => Polynomial.map_injective (algebraMap ℤ ℂ) (RingHom.injective_int _) ?_⟩
    have has := (h.independent ℓ i _ ρ coh).2.2 v g away 𝔓 max lies
    rw [eq_charpoly hQ fun y t ht => by rw [has.1 t ht, Units.val_one, one_mulVec], has.2 _ acts, map_int] at roots
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (monic.map _), (IsAlgClosed.splits _).eq_prod_roots_of_monic ((h.monic i v g).1.map _), ← roots]
  · rw [Polynomial.aroots_def, ← (good v g).2]
    exact (Polynomial.roots_multiset_prod_X_sub_C _).symm
  · refine Int.cast_natCast (R := ℂ) i ▸ sign done fun v s => ?_
    obtain ⟨Q, e⟩ := system.euler v
    rw [e, e, ← map_neg, ← Complex.ofReal_natCast, cpow_conj_of_pos (Nat.cast_nonneg _)]
    exact (Polynomial.aeval_algHom_apply (starRingEnd ℂ).toRatAlgHom _ Q).symm
  · simpa only [Int.cast_natCast] using growth grand S (Factor.unit real₀.compatible) linv done
  have real := (all ℓ).2.2.2 c σ ρ coh
  obtain ⟨geo, ⟨⟨A', -, -, -, one⟩, one', -⟩, -⟩ := (etale k c X f d hf ℓ σ i).2 _ ρ coh
  have unr (v V) (g : HasGoodReduction d f v) (hV : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne ρ v V) := (unramified_iff S ((real.compatible.finite v).2 V hV)).1 (good v g).1
  refine ⟨geo, real, ⟨fun B hB => (one B (.inl hB)).trans (one A (.inl real.satake)).symm, fun D' hD => one'.unique hD real.factors⟩,
    fun C η Λ => artin k ℓ σ _ ρ D i _ C η Λ real.factors, pure k X f d hf ℓ i _ ρ coh,
    fun v V g hV => ⟨unr v V g hV, fun Φ deg => Polynomial.map_injective σ.toRingHom σ.injective ?_⟩, fun v e g mem along => ?_⟩
  · rw [charpoly_eq S ((real.compatible.finite v).2 V hV) (good v g).1 Φ deg, (good v g).2, map_int]
  · obtain ⟨V, hV⟩ := (real.compatible.finite v).1
    obtain ⟨e₀, place, crys⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_isCrystalline (h.independent ℓ i _ ρ coh).2.1 (fun e φ y => by
      obtain ⟨t, mem, eq⟩ := geo.deRham.coefficientsIn (e.comp c.symm.toRingEquiv.toRingHom) φ y
      refine ⟨t, mem, fun g s hs => ?_⟩
      have := eq g (c.autCongr s) fun x => by simpa using hs (c.symm x)
      rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this) (hV.resolve_left fun e => e.1 mem).2 (unr v V g hV)
    exact crys.move fun z => (place (algebraMap (𝓞 k) CharactersWithLocalConditions.Zb z)).symm.trans ((SetLike.ext_iff.1 (WeilDeligneTheory.ptV k v).ov z).trans (along z))

theorem arithmetic_of (deRham : GlobalDeRham.ArithmeticRepresentationsAreDeRham) (pure : PureRepresentations) (poles : SerrePolesOfExact)
    (artin : ArtinConductor) (recip : IsobaricReciprocity) : ArithmeticRepresentations := by
  intro F E _ _ _ ℓ _ j w r ρ S P cont frob int size ss
  have geo : IsGeometric ρ := by
    refine ⟨cont, (S.finite_toSet.image HeightOneSpectrum.asIdeal).subset fun 𝔭 ⟨𝔓, max, lies, g, hg, ne⟩ => ?_,
      deRham F E ℓ j w r ρ S P cont frob int size ss⟩
    have : 𝔭.IsMaximal := lies.over ▸ Ideal.isMaximal_under_of_isIntegral_of_isMaximal 𝔓
    exact ⟨⟨𝔭, this.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField this (RingOfIntegers.not_isField F)⟩,
      by_contra fun out => ne ((frob _ out 𝔓 max lies).1 g hg), rfl⟩
  refine ⟨geo, nonempty_equiv F, nonempty_ringEquiv ℓ, fun c σ => ?_⟩
  have back : (ρ.comp c.autCongr.toMonoidHom).comp c.autCongr.symm.toMonoidHom = ρ := MonoidHom.ext fun g => congrArg ρ (c.autCongr.apply_symm_apply g)
  have a : IsAutomorphic c σ (ρ.comp c.autCongr.toMonoidHom) w := by
    have := infinite_places F
    refine pure F c ℓ σ r _ w (back.symm ▸ geo) (Eventually.frequently (S.eventually_cofinite_notMem.mono fun 𝔭 out 𝔔 max' lies' g acts' α root => ?_))
    obtain ⟨𝔓, max, lies, -, acts⟩ := exists_prime c.symm max' lies'
    have eq := (frob 𝔭 out 𝔓 max lies).2 _ (acts g _ acts')
    rw [← map_inv] at eq
    have mem : σ α ∈ ((P 𝔭).map (σ.toRingHom.comp j)).roots := by
      rw [← Polynomial.map_map, ← eq]
      exact (Polynomial.mem_roots ((Matrix.charpoly_monic _).map _).ne_zero).2 (root.map (f := σ.toRingHom))
    rw [size 𝔭 out _ _ mem, ← sq_rpow, Int.cast_natCast]
  obtain ⟨A, alg, sat, exact, -⟩ := a.form
  rw [back] at sat
  exact ⟨a, (recip.2 F c ℓ σ).frobenius r ρ geo ss, poles F ℓ σ r _ ρ A w exact cont alg sat, fun D => artin F ℓ σ r _ D w⟩

end MainClauses.ArithmeticGeometry.Variety
