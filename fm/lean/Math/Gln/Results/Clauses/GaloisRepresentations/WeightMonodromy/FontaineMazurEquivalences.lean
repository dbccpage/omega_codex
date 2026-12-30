import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.Steps
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.Main
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Main
import Gln.Results.Clauses.LFunctions.Varieties.Main
import Gln.Results.Clauses.Motives.Projectors.PureFrobeniusSystem

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Matrix Filter FontaineMazurTheory.Automorphy.CMFields ReciprocityAllWeights.LocalGlobalCompatibility

namespace MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime

open _root_.MainClauses.ArithmeticGeometry.PureGeometricRepresentations

section

variable {k n : Type} [Field k] [Fintype n] [DecidableEq n] {Φ : Matrix n n k} {α : k} {Q : ℕ} {w : ℤ}

theorem exists_eigenvector (h : Φ.charpoly.IsRoot α) : ∃ y ≠ 0, Φ *ᵥ y = α • y := by
  rw [← Matrix.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at h
  obtain ⟨y, hy⟩ := h.exists_hasEigenvector
  exact ⟨y, hy.2, hy.apply_eq_smul⟩

variable [IsAlgClosed k]

theorem mem_of_top {S : Set k} (top : ReciprocityAllWeights.EtaleCohomologyOfVarieties.Extension.part Φ S = ⊤) {y : n → k} (ne : y ≠ 0) (eigen : Φ *ᵥ y = α • y) : α ∈ S := by
  by_contra no
  have bot := ReciprocityAllWeights.EtaleCohomologyOfVarieties.Extension.part_inf (A := Φ) (Set.disjoint_singleton_left.2 no)
  rw [top, inf_top_eq] at bot
  exact ne ((Submodule.eq_bot_iff _).1 bot y (mem_part (Set.mem_singleton α) eigen))

theorem norm_of_zero (h : ReciprocityAllWeights.WeightMonodromy₂.IsPure Φ 0 Q w) (root : Φ.charpoly.IsRoot α) (e : k →+* ℂ) : ‖e α‖ ^ 2 = (Q : ℝ) ^ w := by
  obtain ⟨y, ne, eigen⟩ := exists_eigenvector root
  obtain ⟨i, hi⟩ := exists_weight h ne eigen
  have mem : y ∈ ReciprocityAllWeights.WeightMonodromy₂.weightPart Φ Q (w + i) := mem_part (S := {β : k | ∀ e : k →+* ℂ, ‖e β‖ ^ 2 = (Q : ℝ) ^ (w + i)}) hi eigen
  rcases lt_trichotomy i 0 with lt | rfl | lt
  · obtain ⟨c, rfl⟩ : ∃ c : ℕ, i = -(c + 1 : ℕ) := ⟨(-i - 1).toNat, by omega⟩
    obtain ⟨z, -, rfl⟩ := (h.2 (c + 1)).surjOn mem
    simp at ne
  · simpa using hi e
  · obtain ⟨c, rfl⟩ : ∃ c : ℕ, i = (c + 1 : ℕ) := ⟨(i - 1).toNat, by omega⟩
    exact absurd ((h.2 (c + 1)).injOn mem (zero_mem _) (by simp)) ne

end

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {R R' : Rep F ℓ r}
  {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {w w' : ℤ} {m u : ℕ} {A : AutomorphicTensorProduct.Isob F}

omit [NumberField F] in
theorem exists_rep (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) : ∃ R : Rep F ℓ r, ρ = R.comp c.autCongr.symm.toMonoidHom :=
  ⟨ρ.comp c.autCongr.toMonoidHom, MonoidHom.ext fun g => congrArg ρ (c.autCongr.apply_symm_apply g).symm⟩

omit [NumberField F] in
theorem isTwist_iff : IsTwist w R R' ↔
    ∀ g, (R'.comp c.autCongr.symm.toMonoidHom g).val = tateCharacter F ℓ w g • (R.comp c.autCongr.symm.toMonoidHom g).val := by
  refine c.autCongr.symm.surjective.forall.trans (forall_congr' fun g => ?_)
  have eq : cyclotomicCharacter CharactersWithLocalConditions.Qb ℓ ((c.autCongr.symm g).restrictScalars ℚ).toRingEquiv = cyclotomicCharacter _ ℓ g.toRingEquiv :=
    Twist.cyclotomic_congr ℓ c.toRingEquiv.toRingHom (g' := g.toRingEquiv) fun x => c.apply_symm_apply (g (c x))
  rw [kappa, eq, tateCharacter, _root_.inv_zpow']
  rfl

theorem IsArithmetic.isPure (h : IsArithmetic (R.comp c.autCongr.symm.toMonoidHom) u) : IsPure σ R u := by
  obtain ⟨E, _, _, j, S, P, frob, -, size⟩ := h
  have := infinite_primes F
  refine Eventually.frequently (S.eventually_cofinite_notMem.mono fun 𝔭 out 𝔔 max' lies' g acts' α root => ?_)
  obtain ⟨𝔓, max, lies, -, acts⟩ := Variety.exists_prime c.symm max' lies'
  have eq := (frob 𝔭 out 𝔓 max lies).2 _ (acts g _ acts')
  rw [← map_inv] at eq
  replace eq : (R g⁻¹).val.charpoly = _ := (congrArg (fun t => (R t).val.charpoly) (c.autCongr.symm_apply_apply g⁻¹)).symm.trans eq
  have mem : σ α ∈ ((P 𝔭).map (σ.toRingHom.comp j)).roots := by
    rw [← Polynomial.map_map, ← eq]
    exact (Polynomial.mem_roots ((Matrix.charpoly_monic _).map _).ne_zero).2 (root.map (f := σ.toRingHom))
  rw [size 𝔭 out _ _ mem, ← Variety.sq_rpow, Int.cast_natCast]

theorem weight_unique (pos : 0 < r) (geo : Geo c R) (p : IsPure σ R w) (p' : IsPure σ R w') : w' = w := by
  obtain ⟨A, -, -, ex, -⟩ := (pureMotives.2.2.2.1 F c ℓ σ r R w geo p).form
  obtain ⟨π, mem⟩ := Multiset.exists_mem_of_ne_zero (s := A) fun e => by
    have := ex.rank
    rw [e] at this
    exact pos.ne this
  exact ((st_members st_geo LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal F c ℓ σ r R A _ geo ex).2.1 w' p' π mem).symm

theorem isPure_of (geo : Geo c R) (h : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ v.asIdeal → ∃ V, WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf R) V ∧
    ∀ Φ : (WeilDeligneTheory.ptV F v).W, WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P Φ = -1 → ReciprocityAllWeights.WeightMonodromy₂.IsPure (V.ρ Φ) V.N (Ideal.absNorm v.asIdeal) w) : IsPure σ R w := by
  have := infinite_primes F
  have fin := ((st_geo F c ℓ r R).1.1 geo).2.1.preimage (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext
  refine Eventually.frequently (((eventually_away F ℓ).and fin.compl_mem_cofinite).mono fun v ⟨away, out⟩ 𝔓 max lies g frob α root => ?_)
  obtain ⟨V, hV, pure⟩ := h v away
  have un := (isUnramifiedWeilDeligne_iff away hV max lies).2 fun t ht => by_contra fun ne => out ⟨𝔓, max, lies, t, ht, ne⟩
  obtain ⟨Φ, deg, eq⟩ := exists_charpoly_eq hV un max lies frob
  have := pure Φ deg
  rw [show V.N = 0 from un.1] at this
  exact norm_of_zero this (eq ▸ root) σ.toRingHom

theorem isArithmetic_of (geo : Geo c R) (p : IsPure σ R u) (int : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal →
    𝔓.LiesOver v.asIdeal → ∀ g : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) →
      ∀ α, (R.comp c.autCongr.symm.toMonoidHom g⁻¹).val.charpoly.IsRoot α → IsIntegral ℤ α) : IsArithmetic (R.comp c.autCongr.symm.toMonoidHom) u := by
  have ar := Collection.Top.reciprocity.2.2.2.1
  obtain ⟨A, alg, mat, ex, -⟩ := (pureMotives.2.2.2.1 F c ℓ σ r R u geo p).form
  obtain ⟨E, fd, -, coeff⟩ := System.exists_field ar alg
  have nf : NumberField E := { to_finiteDimensional := fd }
  have fin := geo.ramified.preimage (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext
  have bad := eventually_cofinite.1 (Eventually.and mat (int.and fin.compl_mem_cofinite))
  have good (v) (out : v ∉ bad.toFinset) := not_not.1 (mt bad.mem_toFinset.2 out)
  have lift (v) : ∃ P : Polynomial E, v ∉ bad.toFinset → P.map (algebraMap E ℂ) = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (AutomorphicTensorProduct.satI A v) := by
    by_cases out : v ∈ bad.toFinset
    · exact ⟨0, fun no => absurd out no⟩
    · exact ((Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun n =>
        ⟨⟨_, coeff v (fun π mem => ((good v out).1.1 π mem).elim fun _ a => a.1) n⟩, rfl⟩)).imp fun _ e _ => e
  choose P hP using lift
  have back : σ.toRingHom.comp (σ.symm.toRingHom.comp (algebraMap E ℂ)) = algebraMap E ℂ := RingHom.ext fun a => σ.apply_symm_apply _
  refine ⟨E, inferInstance, nf, σ.symm.toRingHom.comp (algebraMap E ℂ), bad.toFinset, P, fun v out 𝔓 max lies =>
    ⟨fun t ht => by_contra fun ne => (good v out).2.2 ⟨𝔓, max, lies, t, ht, ne⟩, fun g frob => Polynomial.map_injective σ.toRingHom σ.injective ?_⟩,
    fun v out n => ?_, fun v out e α root => ?_⟩
  · rw [Polynomial.map_map, back, hP v out]
    exact (System.pol_iff ((Matrix.charpoly_monic _).map _)).2 ((good v out).1.2 𝔓 max lies g frob)
  · obtain ⟨𝔓, g, max, lies, frob⟩ := Etale.exists_frobenius (AlgebraicClosure F) v
    have mem : AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (AutomorphicTensorProduct.satI A v) ∈ Polynomial.lifts (algebraMap (integralClosure ℤ ℂ) ℂ) := by
      refine multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun z hz => ?_)
      rw [← (good v out).1.2 𝔓 max lies g frob] at hz
      obtain ⟨β, rfl⟩ := σ.surjective z
      have := map_isIntegral_int σ ((good v out).2.1 𝔓 max lies g frob β
        (Polynomial.IsRoot.of_map (f := σ.toRingHom) (Polynomial.isRoot_of_mem_roots hz) σ.injective))
      exact ⟨Polynomial.X - Polynomial.C ⟨_, this⟩, by simp⟩
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 mem n
    rw [← hP v out, Polynomial.coeff_map] at hy
    exact (isIntegral_algebraMap_iff (B := ℂ)).1 (hy ▸ y.2)
  · have : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ)
    obtain ⟨γ, hγ⟩ := ReciprocityAllWeights.GaloisConjugates.extension E (algebraMap E ℂ) e
    obtain ⟨z, rfl⟩ := γ.surjective α
    rw [show e = γ.toRingHom.comp (algebraMap E ℂ) from RingHom.ext fun a => (hγ a).symm, ← Polynomial.map_map, hP v out] at root
    have hz : z ∈ AutomorphicTensorProduct.satI A v := by
      rw [← Polynomial.roots_multiset_prod_X_sub_C (AutomorphicTensorProduct.satI A v)]
      exact (Polynomial.mem_roots (Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _).ne_zero).2
        (Polynomial.IsRoot.of_map (f := γ.toRingHom) (Polynomial.isRoot_of_mem_roots root) γ.injective)
    obtain ⟨π, mem, hz⟩ := Multiset.mem_bind.1 hz
    obtain ⟨a, ha⟩ := (good v out).1.1 π mem
    obtain ⟨t, inf, pure⟩ := (ar F _ π.f π.2 (alg π mem)).pure
    let e₀ : CharactersWithLocalConditions.Qb →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := CharactersWithLocalConditions.Qb) (M := ℂ)).toRingHom
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (π.2.trans_eq (ReciprocityAllWeights.GaloisAwayFromEll.card_archimedeanParameter π.f (e₀.comp (algebraMap F CharactersWithLocalConditions.Qb))).symm)
    have eq := (System.snd_eq ex mem e₀ x hx).symm.trans (inf _ x hx)
    obtain rfl : t = u := by
      have : (t : ℂ) = (u : ℤ) := by linear_combination (2 : ℂ) * eq
      exact_mod_cast this
    simpa using pure v a ha z (IsobaricReciprocityDirectSums.sat_eq ha ▸ hz) γ

theorem exists_twist (geo : Geo c R) (p : IsPure σ R w) : ∃ (m u : ℕ) (R' : Rep F ℓ r), (u : ℤ) = w + 2 * m ∧ IsTwist m R R' ∧
    IsArithmetic (R'.comp c.autCongr.symm.toMonoidHom) u := by
  classical
  obtain ⟨A, alg, mat, -⟩ := (pureMotives.2.2.2.1 F c ℓ σ r R w geo p).form
  choose! t ht using fun π (mem : π ∈ A) => (Collection.Top.reciprocity.2.2.2.1 F _ π.f π.2 (alg π mem)).integral
  obtain ⟨m, big, le⟩ : ∃ m : ℕ, 0 ≤ w + 2 * m ∧ ∀ π ∈ A, t π ≤ m :=
    ⟨(A.map t).sum + w.natAbs, by omega, fun π mem => le_add_right (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem t mem))⟩
  obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le big
  obtain ⟨⟨R', tw⟩, each⟩ := st_twist F c ℓ r R m
  refine ⟨m, u, R', hu.symm, tw, isArithmetic_of c ((each R' tw).1 geo) (hu ▸ (each R' tw).2 σ w p) ?_⟩
  filter_upwards [mat, (eventually_all_finite A.finite_toSet).2 ht, LFunctionPoles.tateCharacter_frobenius F ℓ m] with v ⟨_, sat⟩ int tate 𝔓 max lies g frob α root
  rw [(isTwist_iff c).1 tw, tate 𝔓 max lies g frob, zpow_natCast] at root
  obtain ⟨β, hβ, rfl⟩ := ReciprocityAllWeights.WeightMonodromy₂.exists_root_of_smul (pow_ne_zero m (Nat.cast_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))) root
  obtain ⟨π, mem, hz⟩ := Multiset.mem_bind.1 (Multiset.mem_of_le (sat 𝔓 max lies g frob).le
    ((Polynomial.mem_roots ((Matrix.charpoly_monic _).map _).ne_zero).2 (hβ.map (f := σ.toRingHom))))
  obtain ⟨a, ha, int⟩ := int π mem
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (le π mem)
  have := map_isIntegral_int σ.symm (int _ (IsobaricReciprocityDirectSums.sat_eq ha ▸ hz))
  rw [map_mul, map_pow, map_natCast] at this
  rw [pow_add, mul_assoc, ← σ.symm_apply_apply β]
  exact ((isIntegral_natCast _).pow d).mul this

theorem has_of (geo : IsGeometric ρ) (p : IsPure σ (ρ.comp c.autCongr.toMonoidHom) w) : ∃ m, HasArithmeticTwist ρ w m := by
  obtain ⟨R, rfl⟩ := exists_rep c ρ
  rw [comp_comp] at p
  obtain ⟨m, u, R', sum, tw, ar⟩ := exists_twist c geo p
  exact ⟨m, u, _, sum, (isTwist_iff c).1 tw, ar⟩

theorem of_has (cont : Continuous ρ) (ss : IsSemisimple ρ) (h : HasArithmeticTwist ρ w m) : IsGeometric ρ ∧ IsPure σ (ρ.comp c.autCongr.toMonoidHom) w := by
  obtain ⟨u, τ, sum, tw, ar⟩ := h
  have ne (g) : tateCharacter F ℓ m g ≠ 0 := ((Group.isUnit g).map (LFunctionPoles.tateHom F ℓ m)).ne_zero
  have val : Continuous fun g => (τ g).val := by
    simp only [tw]
    exact (LFunctionPoles.continuous_tateCharacter F ℓ m).smul (Units.continuous_val.comp cont)
  have geo : IsGeometric τ := by
    obtain ⟨E, _, _, j, S, P, a, b, d⟩ := ar
    refine (Variety.result.2.2.2.2 F E ℓ j u r τ S P (Units.continuous_iff.2 ⟨val, ?_⟩) a b d fun W st => ?_).1
    · simpa only [← map_inv, Function.comp_def] using val.comp continuous_inv
    · refine (ss W fun g v mem => ?_).imp fun W' h => ⟨fun g v mem => ?_, h.2⟩
      · have := st g v mem
        rwa [tw, smul_mulVec, W.smul_mem_iff (ne g)] at this
      · rw [tw, smul_mulVec]
        exact W'.smul_mem _ (h.1 g v mem)
  obtain ⟨R, rfl⟩ := exists_rep c ρ
  obtain ⟨R', rfl⟩ := exists_rep c τ
  obtain ⟨a, b⟩ := (st_twist F c ℓ r R' (-m)).2 R ((isTwist_iff c).2 tw).symm
  rw [comp_comp, show w = u + 2 * -(m : ℤ) by omega]
  exact ⟨a geo, b σ u (ar.isPure c)⟩

theorem geometric_of (move : St_move) (ar : Arithmetic) : Geometric := by
  intro F _ c ℓ _ r R pos geo hyp
  obtain ⟨σ₀⟩ := Etale.nonempty_ringEquiv ℓ
  obtain ⟨w, pure⟩ : ∃ w, ∀ σ, IsPure σ R w := by
    obtain ⟨cont, ram, dR⟩ := (st_geo F c ℓ r R).1.1 geo
    obtain ⟨m, u, R', tw, all⟩ := ReciprocityAllWeights.WeightMonodromy₂.weightMonodromy F c ℓ r R cont pos ram dR (hyp.imp_left And.right)
    replace tw : IsTwist m R R' := fun g => by
      rw [zpow_natCast]
      exact tw g
    exact ⟨_, fun σ => ((st_twist F c ℓ r R' (-m)).2 R tw.symm).2 σ u (isPure_of c (((st_twist F c ℓ r R m).2 R' tw).1 geo) fun v away =>
      ((all v).1 away).1.imp fun V hV => ⟨hV, ((all v).1 away).2 V hV⟩)⟩
  obtain ⟨m, u, R', sum, tw, a⟩ := exists_twist c geo (pure σ₀)
  have geo' := ((st_twist F c ℓ r R m).2 R' tw).1 geo
  have wm := pureWeilDeligne F c ℓ σ₀ r R w geo (pure σ₀)
  refine ⟨w, m, fun w' => ⟨fun h => weight_unique c pos geo (pure σ₀) (isPure_of c geo fun v away => ?_), fun e => e ▸ move F ℓ r R _ (fun T Φ N q h => ?_) wm⟩,
    fun σ w' => ⟨weight_unique c pos geo (pure σ), fun e => e ▸ pure σ⟩, move F ℓ r R _ (fun T Φ N q h α root => h α ?_) fun v => ⟨(wm v).1, fun V hV Φ deg α root => ?_⟩,
    ⟨u, _, sum, (isTwist_iff c).1 tw, a⟩, fun σ => pureMotives.2.2.2.1 F c ℓ σ r R w geo (pure σ),
    fun ss => move F ℓ r R _ (fun T Φ N q h => ?_) fun v => ⟨(wm v).1, fun V hV Φ deg => ?_⟩⟩
  · obtain ⟨⟨V, hV⟩, -, all⟩ := h (WeilDeligneTheory.ptV F v) rfl
    exact ⟨V, (hV.resolve_right fun k => away k.1).2, all V hV⟩
  · exact h.of_retract (X := T⁻¹.val) (Y := T.val) T.mul_inv (by rw [← mul_assoc, T.inv_mul_cancel_left]) (T.inv_mul_cancel_right _)
      (by rw [← mul_assoc, T.inv_mul_cancel_left]) (T.inv_mul_cancel_right _)
  · rwa [Matrix.charpoly_mul_comm, T.inv_mul_cancel_left] at root
  · obtain ⟨V', t⟩ := exists_isTateTwistWeilDeligne₂ (v := v) m V
    have all := ar F c ℓ r u _ geo'.continuous a (.inl geo'.deRham) (WeilDeligneTheory.ptV F v) rfl
    rw [comp_comp] at all
    have top := (all.2.2 V' (hV.imp (fun k => ⟨k.1, tw.isWeilDeligne_tateTwist t k.1 k.2⟩) fun k => ⟨k.1, tw.isFontaine t k.2⟩) Φ deg).1
    obtain ⟨y, ne, eigen⟩ := exists_eigenvector root
    have size : GaloisComparison.qq (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P = Ideal.absNorm v.asIdeal := (WeilDeligneTheory.weil.phi (WeilDeligneTheory.ptV F v)).2.2.2
    refine mem_of_top (Φ := V'.ρ Φ) (S := {β | IsIntegral ℤ β}) (top_unique (top.ge.trans (iSup_le fun i => iSup₂_le fun β hβ => ?_))) ne ?_
    · exact le_iSup₂_of_le β hβ.1 le_rfl
    · rw [t.2, show WeilDeligneTheory.deg (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P Φ = -1 from deg, size, _root_.zpow_neg_one, inv_inv, zpow_natCast, smul_mulVec, eigen, smul_smul]
  · refine (LinearEquiv.isSemisimple_iff _ _ (Matrix.GeneralLinearGroup.toLin T).toLinearEquiv (LinearMap.ext fun y => ?_)).1 h
    change T.val *ᵥ (Φ *ᵥ y) = (T.val * Φ * T⁻¹.val) *ᵥ (T.val *ᵥ y)
    rw [mulVec_mulVec, mulVec_mulVec, T.inv_mul_cancel_right]
  · rw [← comp_comp c R] at hV
    refine (isobaricReciprocity.2 F c ℓ σ₀).frobenius r _ geo (semisimple_comp c ss) v V hV Φ fun mem => ?_
    exact absurd (deg.symm.trans ((WeilDeligneTheory.weil.ker (WeilDeligneTheory.ptV F v) _ Φ.2).1.2 mem)) (by decide)

omit [NumberField F] in
theorem semisimple_of_irreducible (irr : IsIrreducible ρ) : IsSemisimple ρ := fun W st => by
  obtain rfl | rfl := irr.2 W st
  · exact ⟨⊤, fun _ _ _ => trivial, isCompl_bot_top⟩
  · exact ⟨⊥, fun _ v hv => by rw [(Submodule.mem_bot _).1 hv, mulVec_zero]; exact zero_mem _, isCompl_top_bot⟩

theorem fontaineMazur : FontaineMazur := by
  intro F _ c ℓ _ σ r ρ cont ss
  have rc := isobaricReciprocity.2 F c ℓ σ
  refine ⟨?_, fun w => ⟨fun h => has_of c h.1 h.2, fun ⟨_, h⟩ => of_has c cont ss h⟩⟩
  tfae_have 1 → 3 := fun g => by
    obtain ⟨A, -, m⟩ := rc.automorphic r ρ g ss
    exact ⟨A, (rc.compatible r ρ A g ss m).2.2⟩
  tfae_have 3 → 2 := fun ⟨A, wt, ex⟩ => by
    refine ⟨A, fun π mem τ z hz => ?_, ?_⟩
    · obtain ⟨e, rfl⟩ := (Factor.embeddings F).1 ℓ σ τ
      obtain ⟨⟨b, hb, -⟩, all⟩ := ex.weights e
      obtain ⟨a, -, par⟩ := all b hb
      rw [ReciprocityAllWeights.GaloisAwayFromEll.infinitesimalCharacter_eq_of_archimedeanParameter, par π mem, AutomorphicRepresentationsGL.pz, Multiset.map_map] at hz
      obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hz
      exact ⟨-x, by simp only [Function.comp_apply]; push_cast; ring⟩
    · filter_upwards [eventually_away F ℓ, (eventually_all_finite A.finite_toSet).2 fun π _ => BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π.f] with v away sph
      obtain ⟨⟨V, hV⟩, par⟩ := ex.finite v
      have un := isUnramifiedWeilDeligne_map.1 ((System.unramified_iff LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal (par V hV)).1 sph)
      have k := (at_unramified LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal ex away ((isUnramifiedWeilDeligne_iff away (hV.resolve_right fun k => away k.1).2 (WeilDeligneTheory.ptV F v).max
        ⟨(WeilDeligneTheory.ptV F v).ov.symm⟩).1 un)).2
      refine ⟨fun π mem => exists_heckeM (sph π mem), fun 𝔔 max' lies' g acts' => ?_⟩
      obtain ⟨𝔓, max, lies, -, acts⟩ := Variety.exists_prime c max' lies'
      have := k 𝔓 max lies _ (acts g _ acts')
      rwa [← map_inv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at this
  tfae_have 2 → 1 := fun ⟨A, alg, m⟩ => by
    obtain rfl := rc.rank r ρ A m
    obtain ⟨ρ₁, g, s, m₁⟩ := rc.galois A alg
    obtain ⟨T, hT⟩ := (rc.representation_unique _ ρ₁ ρ A g.1 s cont ss m₁).1 m
    obtain ⟨R, rfl⟩ := exists_rep c ρ
    obtain ⟨R₁, rfl⟩ := exists_rep c ρ₁
    refine ((st_image F c ℓ _ _ R R₁).2 ⟨LinearMap.mulRight _ T⁻¹.val ∘ₗ LinearMap.mulLeft _ T.val, c.autCongr.symm.surjective.forall.2 fun t => ?_⟩).1 g
    exact congrArg Units.val (hT t)
  tfae_have 1 → 4 := fun g => (compatibleSystems F c ℓ σ r ρ g ss).imp fun _ h => ⟨h.1, fun ℓ₁ _ σ₁ => (h.2.2 ℓ₁ σ₁).imp fun _ k => k.1⟩
  tfae_have 4 → 5 := fun ⟨_, h, _⟩ => ⟨ℓ, inferInstance, σ, ρ, h.geometric, .of_forall fun _ _ _ _ _ _ => rfl⟩
  tfae_have 5 → 2 := fun ⟨ℓ₁, _, σ₁, ρ₁, g, same⟩ => by
    obtain ⟨A, alg, m, -⟩ := pureMotives.2.2.2.2.2 F ℓ₁ σ₁ r ρ₁ g
    refine ⟨A, alg, ?_⟩
    filter_upwards [m, same] with v ⟨un, sat⟩ same
    exact ⟨un, fun 𝔓 max lies t acts => (congrArg Polynomial.roots (same 𝔓 max lies t acts)).trans (sat 𝔓 max lies t acts)⟩
  tfae_have 1 → 6 := fun g => by
    obtain ⟨k, n, D, τ, rep, irr⟩ := IsobaricReciprocityDirectSums.st_decompose _ _ r ρ ss
    have gs := (IsobaricReciprocityDirectSums.st_geometric F ℓ r k n D ρ τ rep).1 g
    refine ⟨k, n, τ, fun t => ((IsobaricReciprocityDirectSums.st_charpoly _ _ _ _ D).2 _ _ (rep t)).1, fun j => ⟨(gs j).1, irr j, ?_⟩⟩
    have gj := gs j
    have ij := irr j
    obtain ⟨R, e⟩ := exists_rep c (τ j)
    rw [e] at gj ij ⊢
    obtain ⟨w, p⟩ := DualFunctionalEquation.exists_weight (σ := σ) c isobaricReciprocity LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal gj ⟨ij.1, fun W st => ij.2 W fun t => st _⟩
    exact ⟨w, has_of c gj (by rwa [comp_comp])⟩
  tfae_have 6 → 2 := fun ⟨k, n, τ, char, each⟩ => by
    have ex (j) : ∃ A, IsLAlgebraic A ∧ Matches σ (τ j) A := by
      obtain ⟨a, b, w, m, d⟩ := each j
      exact rc.automorphic _ _ (of_has (σ := σ) c a (semisimple_of_irreducible b) d).1 (semisimple_of_irreducible b)
    choose A alg m using ex
    refine ⟨∑ j, A j, fun π mem => (Multiset.mem_sum.1 mem).elim fun j h => alg j π h.2, ?_⟩
    filter_upwards [eventually_all.2 m] with v h
    refine ⟨fun π mem => (Multiset.mem_sum.1 mem).elim fun j a => (h j).1 π a.2, fun 𝔓 max lies t acts => ?_⟩
    rw [char, Polynomial.map_prod, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => ((charpoly_monic _).map _).ne_zero)]
    refine (Multiset.bind_congr fun j _ => (h j).2 𝔓 max lies t acts).trans ?_
    exact (Multiset.bind_assoc (s := Finset.univ.val) (f := A)).symm
  tfae_finish

end MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime
