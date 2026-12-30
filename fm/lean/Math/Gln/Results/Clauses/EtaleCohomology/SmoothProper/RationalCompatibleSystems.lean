import Gln.Results.Clauses.EtaleCohomology.SmoothProper.LFunctionSteps
import Gln.Results.Clauses.LFunctions.Varieties.Main
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Main

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Matrix Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Proper

section

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {ℓ r w : ℕ} [Fact ℓ.Prime] {ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem IsPureGeometric.isPure (h : IsPureGeometric ρ w) (σ) : IsPure σ ρ w :=
  have := Etale.infinite_places k
  Eventually.frequently (h.2.mono fun _ p 𝔓 max lies g frob α root => (p g ⟨𝔓, max, lies, frob⟩ α root σ).trans (zpow_natCast _ w).symm)

theorem IsPureGeometric.isAutomorphic (h : IsPureGeometric ρ w) (c σ) : IsAutomorphic c σ ρ w :=
  pureMotives.2.2.2.1 k c ℓ σ r ρ w (h.1 c) (h.isPure σ)

end

namespace System

open Etale

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {w b : ℕ} {P : HeightOneSpectrum (𝓞 k) → Polynomial ℤ}
  {M : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin b) (PadicAlgCl ℓ)) → Prop}
  (ex : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ ρ, M ℓ ρ)
  (mot : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ρ), M ℓ ρ → IsPureGeometric ρ w)
  (has : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ ρ), M ℓ ρ → Projector.Has σ ρ fun v => (P v).map (algebraMap ℤ ℂ))
include ex mot has

theorem exists_rationalSystem : ∃ A U D m, IsRationalSystem (b := b) w A U D m ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (c σ ρ), M ℓ ρ → IsRealization w A U D m c σ ρ := by
  have := isGalois k
  have par := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1
  have pole := poles_main.2.2.2.2
  obtain ⟨c₀⟩ := nonempty_equiv k
  obtain ⟨σ₀⟩ := nonempty_ringEquiv 2
  obtain ⟨ρ₀, mem₀⟩ := ex 2
  have g₀ := (mot 2 ρ₀ mem₀).1 c₀
  obtain ⟨A, alg, sat₀, exact₀, -⟩ := ((mot 2 ρ₀ mem₀).isAutomorphic c₀ σ₀).form
  obtain ⟨unr, pol₀⟩ := (Projector.matches_iff c₀).1 sat₀
  obtain ⟨D, -, -, factors, done⟩ := Factor.exists_factors Factor.away Factor.involution Factor.embeddings LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
    Collection.Top.langlandsGroup.2.2.rootNumber exact₀
  obtain ⟨m, poles₀, -, -, -, complete⟩ := (pole k 2 σ₀ _ _ A g₀.continuous alg sat₀).2 w
  obtain ⟨C, η, Λ, completes, zeros⟩ := complete (Factor.unit exact₀)
  choose V₀ hV₀ using fun v => (exact₀.finite v).1
  choose U hU using fun v => (par.fss (WeilDeligneTheory.ptV k v) _ ((V₀ v).map σ₀.toRingHom)).1
  have parameter (v) : (U v).IsFrobeniusSemisimple ∧ (U v).par = LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) A :=
    ((par.fss (WeilDeligneTheory.ptV k v) _ _).2 _ (hU v)).imp_right fun e => e.trans ((exact₀.finite v).2 _ (hV₀ v))
  have each (ℓ : ℕ) [Fact ℓ.Prime] (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ)
      (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin b) (PadicAlgCl ℓ)) (mem : M ℓ ρ) : IsRealization w A U D m c σ ρ := by
    have sat := (Projector.matches_iff c).2 ⟨unr, (has 2 σ₀ ρ₀ mem₀).congr pol₀ (has ℓ σ ρ mem)⟩
    have g := (mot ℓ ρ mem).1 c
    obtain ⟨A', -, -, exact, one⟩ := ((mot ℓ ρ mem).isAutomorphic c σ).form
    obtain rfl := one A (.inl sat)
    obtain ⟨m', poles', -, -, tate, -⟩ := (pole k ℓ σ _ _ A g.continuous alg sat).2 w
    obtain rfl : m = m' := Multiset.replicate_left_injective _ (poles₀.symm.trans poles')
    refine ⟨sat, exact, (card_eq_one_iff Collection.Top.reciprocity.1 c g alg sat).trans (isIrreducible_comp c), fun v V hV => ?_,
      factors ℓ σ ρ exact, tate w rfl⟩
    refine ⟨(par.fss (WeilDeligneTheory.ptV k v) _ _).1, fun V' fss => ?_⟩
    obtain ⟨a, e⟩ := (par.fss (WeilDeligneTheory.ptV k v) _ _).2 _ fss
    exact (par.inj (WeilDeligneTheory.ptV k v) _ _ _).2 a (parameter v).1 ((e.trans ((exact.finite v).2 V hV)).trans (parameter v).2.symm)
  refine ⟨A, U, D, m, ⟨alg, parameter, fun v => ?_, fun v => ?_, C, η, _, done _ C η Λ completes zeros⟩, each⟩
  · have iso (γ : ℂ ≃+* ℂ) : ((U v).map γ.toRingHom).Iso (U v) :=
      ((each 2 c₀ (σ₀.trans γ) ρ₀ mem₀).weilDeligne v _ (hV₀ v)).2 _ (isFrobeniusSemisimplification_map (x := WeilDeligneTheory.ptV k v) (hU v) γ.toRingHom)
    exact ⟨iso, fun g => rational_of_fixed fun γ =>
      (AddMonoidHom.map_trace γ.toRingHom _).trans (trace_eq_of_iso (x := WeilDeligneTheory.ptV k v) (iso γ) g)⟩
  · obtain ⟨ℓ, prime, away⟩ := exists_away v
    have : Fact ℓ.Prime := ⟨prime⟩
    obtain ⟨σ⟩ := nonempty_ringEquiv ℓ
    obtain ⟨ρ, mem⟩ := ex ℓ
    obtain ⟨𝔓, g, max, lies, frob⟩ := exists_frobenius CharactersWithLocalConditions.Qb v
    obtain ⟨Q, hQ, eq⟩ := (each ℓ c₀ σ ρ mem).factors.away v away
    obtain ⟨Q₀, e⟩ := exists_rational (Z := (Q.map σ.toRingHom).roots) (q := Ideal.absNorm v.asIdeal)
      (NumberField.HeightOneSpectrum.one_lt_absNorm v) fun γ s => by
        obtain ⟨Q', hQ', eq'⟩ := (each ℓ c₀ (σ.trans γ) ρ mem).factors.away v away
        obtain ⟨_, a⟩ := hQ 𝔓 max lies g frob
        obtain ⟨_, a'⟩ := hQ' 𝔓 max lies g frob
        obtain rfl : Q = Q' := a.symm.trans a'
        rw [← ReciprocityAllWeights.GaloisConjugates.roots_trans, ← eq, ← eq']
    exact ⟨Q₀, fun s => (eq s).trans (e _)⟩

open _root_.MainClauses.ArithmeticGeometry.Variety hiding IsLFunction IsGaloisSide in
theorem exists_system : ∃ S A U D m, IsLFunction (b := b) S P w A U D m ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (c σ ρ), M ℓ ρ → IsGaloisSide S P w A U D m c σ ρ := by
  have := isGalois k
  have sch := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  obtain ⟨A, U, D, m, system, all⟩ := exists_rationalSystem ex mot has
  obtain ⟨c₀⟩ := nonempty_equiv k
  obtain ⟨σ₀⟩ := nonempty_ringEquiv 2
  obtain ⟨ρ₀, mem₀⟩ := ex 2
  have real₀ := all 2 c₀ σ₀ ρ₀ mem₀
  obtain ⟨linv, eps⟩ := finite_eq real₀.compatible real₀.factors
  obtain ⟨C, η, Λ, done⟩ := system.completed
  have most : ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite,
      ((∀ π ∈ A, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α) ∧ AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (AutomorphicTensorProduct.satI A v) = (P v).map (algebraMap ℤ ℂ)) ∧
      (P v).Monic ∧ (P v).natDegree = b ∧ ∀ α ∈ (P v).aroots ℂ, ‖α‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ ((w : ℝ) / 2) := by
    obtain ⟨unr, pol⟩ := (Projector.matches_iff c₀).1 real₀.satake
    filter_upwards [unr, pol, has 2 σ₀ ρ₀ mem₀, (mot 2 ρ₀ mem₀).2] with v unr pol has pure
    obtain ⟨g, frob⟩ := Projector.exists_isFrobenius v
    have eq := has g frob
    refine ⟨⟨unr, (pol g frob).symm.trans eq⟩, Polynomial.monic_of_injective (f := algebraMap ℤ ℂ) (RingHom.injective_int _) ?_, ?_, fun z hz => ?_⟩
    · rw [← eq]
      exact (Matrix.charpoly_monic _).map _
    · rw [← Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℂ)), ← eq, Polynomial.natDegree_map,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    · obtain ⟨α, rfl⟩ := σ₀.surjective z
      rw [Polynomial.aroots_def, ← eq] at hz
      have size := pure g frob α (Polynomial.IsRoot.of_map (f := σ₀.toRingHom) (Polynomial.isRoot_of_mem_roots hz) σ₀.injective) σ₀
      rw [← zpow_natCast _ w, ← sq_rpow, Int.cast_natCast] at size
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 size
  have fin := Filter.eventually_cofinite.1 most
  have good (v) (out : v ∉ fin.toFinset) := not_not.1 (mt fin.mem_toFinset.2 out)
  generalize fin.toFinset = S at good
  have unr (ℓ : ℕ) [Fact ℓ.Prime] (ρ) (mem : M ℓ ρ) (v V) (g : v ∉ S) (hV : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne ρ v V) : ReciprocityAllWeights.LocalGlobalCompatibility.IsUnramifiedWeilDeligne V ∧
      ∀ Φ : (WeilDeligneTheory.ptV k v).W, WeilDeligneTheory.deg k (WeilDeligneTheory.ptV k v).P Φ = -1 → (V.ρ Φ).charpoly = (P v).map (Int.castRingHom _) := by
    obtain ⟨σ⟩ := nonempty_ringEquiv ℓ
    have par := ((all ℓ c₀ σ ρ mem).compatible.finite v).2 V hV
    refine ⟨(unramified_iff sch par).1 (good v g).1.1, fun Φ deg => Polynomial.map_injective σ.toRingHom σ.injective ?_⟩
    rw [charpoly_eq sch par (good v g).1.1 Φ deg, (good v g).1.2, map_int]
  have poly (ℓ : ℕ) [Fact ℓ.Prime] (ρ) (mem : M ℓ ρ) (v) (g : v ∉ S) (away : (ℓ : 𝓞 k) ∉ v.asIdeal) : HasPolynomial ρ v (P v) := fun 𝔓 max lies => by
    obtain ⟨σ⟩ := nonempty_ringEquiv ℓ
    obtain ⟨V, hV⟩ := ((all ℓ c₀ σ ρ mem).compatible.finite v).1
    have hV' := (hV.resolve_right fun e => away e.1).2
    obtain ⟨u, e⟩ := unr ℓ ρ mem v V g hV
    refine ⟨(ReciprocityAllWeights.LocalGlobalCompatibility.isUnramifiedWeilDeligne_iff away hV' max lies).1 u, fun s frob => ?_⟩
    obtain ⟨Φ, deg, eq⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_charpoly_eq hV' u max lies frob
    exact eq.trans (e Φ deg)
  refine ⟨S, A, U, D, m, ⟨system, fun v g => (good v g).2, ⟨linv, eps⟩, fun v => ?_, fun v g => ⟨(good v g).1.1, ?_⟩, ⟨C, η, Λ, done, ?_⟩, ?_⟩,
    fun ℓ _ c σ ρ mem => ?_⟩
  · obtain ⟨ℓ, prime, away⟩ := exists_away v
    have : Fact ℓ.Prime := ⟨prime⟩
    obtain ⟨σ⟩ := nonempty_ringEquiv ℓ
    obtain ⟨ρ, mem⟩ := ex ℓ
    obtain ⟨Q, hQ, eq⟩ := (all ℓ c₀ σ ρ mem).factors.away v away
    have fin' := Filter.eventually_cofinite.1 (S.eventually_cofinite_notMem.and (GoodReductionPurity.eventually_away k prime.ne_zero))
    have out (𝔭) (out : 𝔭 ∉ fin'.toFinset) := not_not.1 (mt fin'.mem_toFinset.2 out)
    obtain ⟨𝔔, s, max', lies', acts'⟩ := exists_frobenius (AlgebraicClosure k) v
    obtain ⟨span, N, nil, ⟨τ, hτ, exp⟩, -, bij⟩ := FontaineMazurTheory.weightMonodromyForPureRepresentations k ℚ ℓ (algebraMap ℚ _) w _ _ fin'.toFinset
      (fun 𝔭 => (P 𝔭).map (Int.castRingHom ℚ)) ((mot ℓ ρ mem).1 c₀).continuous
      (fun 𝔭 o 𝔓 max lies => ((poly ℓ ρ mem 𝔭 (out 𝔭 o).1 (out 𝔭 o).2).autCongr c₀ 𝔓 max lies).imp_right fun frob t ht => (frob t ht).trans (by
        rw [Polynomial.map_map]
        exact congrArg (Polynomial.map · (P 𝔭)) (RingHom.ext_int _ _)))
      (fun 𝔭 _ n => by
        rw [Polynomial.coeff_map]
        exact isIntegral_algebraMap (R := ℤ))
      (fun 𝔭 o e α root => (good 𝔭 (out 𝔭 o).1).2.2.2 α (roots_rat e _ ▸ root)) v 𝔔 s away max' lies' acts'
    obtain ⟨𝔓, max, lies, inert, acts⟩ := exists_prime c₀ max' lies'
    replace acts := acts s _ acts'
    replace hQ := hQ 𝔓 max lies _ acts
    have one := NumberField.HeightOneSpectrum.one_lt_absNorm v
    have each (z) (hz : z ∈ (Q.map σ.toRingHom).roots) : IsIntegral ℤ z ∧ ∃ j ≤ w, ‖z‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ j := by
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
    have has := poly ℓ ρ mem v g away 𝔓 max lies
    rw [eq_charpoly hQ fun y t ht => by rw [has.1 t ht, Units.val_one, one_mulVec], has.2 _ acts, map_int] at roots
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (monic.map _), (IsAlgClosed.splits _).eq_prod_roots_of_monic ((good v g).2.1.map _), ← roots]
  · rw [Polynomial.aroots_def, ← (good v g).1.2]
    exact (Polynomial.roots_multiset_prod_X_sub_C _).symm
  · refine Int.cast_natCast (R := ℂ) w ▸ sign done fun v s => ?_
    obtain ⟨Q, e⟩ := system.euler v
    rw [e, e, ← map_neg, ← Complex.ofReal_natCast, cpow_conj_of_pos (Nat.cast_nonneg _)]
    exact (Polynomial.aeval_algHom_apply (starRingEnd ℂ).toRatAlgHom _ Q).symm
  · simpa only [Int.cast_natCast] using growth poles_main.2.1 sch (Factor.unit real₀.compatible) linv done
  have real := all ℓ c σ ρ mem
  have geo := (mot ℓ ρ mem).1 c
  obtain ⟨⟨A', -, -, -, one⟩, one', -⟩ := (mot ℓ ρ mem).isAutomorphic c σ
  have wm := pureWeilDeligne k c ℓ σ b ρ w geo ((mot ℓ ρ mem).isPure σ)
  refine ⟨geo, poly ℓ ρ mem, real, ⟨fun B hB => (one B (.inl hB)).trans (one A (.inl real.satake)).symm, fun D' hD => one'.unique hD real.factors⟩,
    fun C η Λ => artinConductor k ℓ σ _ ρ D w _ C η Λ real.factors,
    ⟨fun v away => ⟨(wm v).1.imp fun V hV => (hV.resolve_right fun e => away e.1).2, fun V hV => (wm v).2 V (.inl ⟨away, hV⟩)⟩,
      fun v above => ⟨(wm v).1.imp fun V hV => (hV.resolve_left fun e => e.1 above).2, fun V hV => (wm v).2 V (.inr ⟨above, hV⟩)⟩⟩,
    unr ℓ ρ mem, fun v e g above along => ?_⟩
  obtain ⟨V, hV⟩ := (real.compatible.finite v).1
  have cont : Continuous ρ := (geo.continuous.comp (continuous_autCongr_symm c.symm)).congr fun g => congrArg ρ (c.autCongr.symm_apply_apply g)
  obtain ⟨e₀, place, crys⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_isCrystalline cont (fun e φ y => by
    obtain ⟨t, mem, eq⟩ := geo.deRham.coefficientsIn (e.comp c.symm.toRingEquiv.toRingHom) φ y
    refine ⟨t, mem, fun g s hs => ?_⟩
    have := eq g (c.autCongr s) fun x => by simpa using hs (c.symm x)
    rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this) (hV.resolve_left fun e => e.1 above).2 (unr ℓ ρ mem v V g hV).1
  exact crys.move fun z => (place (algebraMap (𝓞 k) CharactersWithLocalConditions.Zb z)).symm.trans ((SetLike.ext_iff.1 (WeilDeligneTheory.ptV k v).ov z).trans (along z))

end System

theorem system : St_System := fun _ _ _ _ _ _ => System.exists_system

end MainClauses.ArithmeticGeometry.Proper
