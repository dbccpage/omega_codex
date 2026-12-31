import Gln.Results.AllFields.ProperMotives.Statement
import Gln.Results.AllFields.ProperMotives.SubquotientCharpoly
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.LFunctionMain
import Gln.Results.Clauses.Motives.Projectors.PureFrobeniusSystem

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain AlgebraicGeometry Filter Polynomial ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Complete

open Proper (IsSmoothProper HasBettiNumber)
open _root_.MainClauses.ArithmeticGeometry.Field (toModel inputs st_galois st_factors)

namespace Sub

theorem charpoly_smul {K : Type} [Field K] (σ : K →+* ℂ) {n : ℕ} (M : Matrix (Fin n) (Fin n) K) {c : K} (ne : c ≠ 0) :
    (c • M).charpoly.map σ = (M.charpoly.map σ).scaleRoots (σ c) := by
  refine ((IsAlgClosed.splits _).eq_prod_roots_of_monic ((Matrix.charpoly_monic _).map σ)).trans
    (.trans ?_ ((IsAlgClosed.splits _).eq_prod_roots_of_monic ((monic_scaleRoots_iff _).2 ((Matrix.charpoly_monic _).map σ))).symm)
  rw [ReciprocityAllWeights.GaloisConjugates.roots_charpoly_smul σ M ne, roots_scaleRoots _ ((map_ne_zero σ).2 ne).isUnit]

variable {k : CharactersWithLocalConditions.Fld} [NumberField k]

theorem exists_system {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} {d : ℕ} (hf : IsSmoothProper d f) (i : ℕ) (m : ℤ) : ∃ (b : ℕ) (A U D t : _), HasBettiNumber CharactersWithLocalConditions.Qb f i b ∧
    (∃ C η Λ, IsCompleted D (i + 2 * m) (Multiset.replicate t 0) C η Λ ∧ (η = 1 ∨ η = -1) ∧ ∀ s, Λ s = η * Λ (i + 2 * m + 1 - s)) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (c σ) (R₀ R : PureGeometricRepresentations.Rep k ℓ b), IsCohomology f i R₀ → ReciprocityAllWeights.LocalGlobalCompatibility.IsTwist m R₀ R → Projector.IsGaloisSide (i + 2 * m) A U D t c σ R := by
  obtain ⟨b, W, -, A₀, U₀, D₀, t₀, S, P, Z, side⟩ := Proper.lFunctions.1.2.2.2.2.1 k X f d hf i
  have ne (v : HeightOneSpectrum (𝓞 k)) : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
  obtain ⟨Q, eq⟩ : ∃ Q : HeightOneSpectrum (𝓞 k) → ℚ[X], ∀ v ∉ S,
      (Q v).map (algebraMap ℚ ℂ) = ((P v).map (algebraMap ℤ ℂ)).scaleRoots ((Ideal.absNorm v.asIdeal : ℂ) ^ m) := by
    refine ⟨fun v => ((P v).map (algebraMap ℤ ℚ)).scaleRoots ((Ideal.absNorm v.asIdeal : ℚ) ^ m), fun v g => ?_⟩
    rw [map_scaleRoots _ _ _ ((_root_.map_ne_zero (algebraMap ℚ ℂ)).2 (leadingCoeff_ne_zero.2 ((Z.polynomial v g).1.map (algebraMap ℤ ℚ)).ne_zero)), Polynomial.map_map, map_zpow₀, map_natCast,
      RingHom.ext_int ((algebraMap ℚ ℂ).comp _) (algebraMap ℤ ℂ)]
  have mem (ℓ : ℕ) [prime : Fact ℓ.Prime] (c σ) (R₀ R : PureGeometricRepresentations.Rep k ℓ b) (coh : IsCohomology f i R₀) (tw : ReciprocityAllWeights.LocalGlobalCompatibility.IsTwist m R₀ R) :
      PureGeometricRepresentations.Geo c R ∧ Projector.Has σ R fun v => (Q v).map (algebraMap ℚ ℂ) := by
    have s := side ℓ c σ R₀ coh
    refine ⟨((PureGeometricRepresentations.st_twist k c ℓ b R₀ m).2 R tw).1 s.geometric, ?_⟩
    filter_upwards [S.eventually_cofinite_notMem, GoodReductionPurity.eventually_away k prime.out.ne_zero] with v good away g ⟨𝔓, max, lies, acts⟩
    rw [eq v good, tw, PureGeometricRepresentations.kappa_frobenius away max lies acts, charpoly_smul _ _ (zpow_ne_zero m (Nat.cast_ne_zero.2 (ne v))),
      (s.polynomial v good away 𝔓 max lies).2 g acts, Variety.map_int, map_zpow₀, map_natCast]
  have size : ∀ᶠ v in cofinite, ∀ α ∈ ((Q v).map (algebraMap ℚ ℂ)).roots, ‖α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ (i + 2 * m : ℤ) := by
    filter_upwards [S.eventually_cofinite_notMem] with v good α root
    rw [eq v good, roots_scaleRoots _ (zpow_ne_zero m (Nat.cast_ne_zero.2 (ne v))).isUnit] at root
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 root
    have norm : ‖β‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ (i : ℤ) := by
      rw [← Variety.sq_rpow, Int.cast_natCast]
      exact congrArg (· ^ 2) ((Z.polynomial v good).2.2 β hβ)
    rw [norm_mul, mul_pow, norm, norm_zpow, Complex.norm_natCast, zpow_add₀ (Nat.cast_ne_zero.2 (ne v)), mul_comm, mul_comm 2 m, _root_.zpow_mul, zpow_ofNat]
  obtain ⟨c₀⟩ := Etale.nonempty_equiv k
  obtain ⟨σ₀⟩ := Etale.nonempty_ringEquiv 2
  obtain ⟨R₀, coh⟩ := (W 2).1
  obtain ⟨R, tw⟩ := PureGeometricRepresentations.exists_isTwist R₀ m
  obtain ⟨A, U, D, t, system, each⟩ := Projector.exists_lFunction ⟨pureMotives, poles_main, Collection.Top.reciprocity.1, isobaricReciprocity, LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal,
    Collection.Top.langlandsGroup.2.2.rootNumber, artinConductor, pureWeilDeligne⟩ c₀ (mem 2 c₀ σ₀ R₀ R coh tw).1 (mem 2 c₀ σ₀ R₀ R coh tw).2 size
  obtain ⟨C, η, Λ, done⟩ := system.completed
  refine ⟨b, A, U, D, t, W, ⟨C, η, Λ, done, ?_⟩, fun ℓ _ c σ R₀ R coh tw => each ℓ c σ R (mem ℓ c σ R₀ R coh tw).1 (mem ℓ c σ R₀ R coh tw).2⟩
  have sign := Variety.sign done fun v s => by
    obtain ⟨Q, e⟩ := system.euler v
    rw [e, e, ← map_neg, ← Complex.ofReal_natCast, Variety.cpow_conj_of_pos (Nat.cast_nonneg _)]
    exact (Polynomial.aeval_algHom_apply (starRingEnd ℂ).toRatAlgHom _ Q).symm
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using sign

variable {ℓ r a b : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k}
  {R : PureGeometricRepresentations.Rep k ℓ r} {S : PureGeometricRepresentations.Rep k ℓ a} {T : PureGeometricRepresentations.Rep k ℓ b} {A B : AutomorphicTensorProduct.Isob k} {π : AutomorphicTensorProduct.CF k}

theorem matches_add (h : ∀ g, (R g).val.charpoly = (S g).val.charpoly * (T g).val.charpoly) (x : Matches σ (S.comp c.autCongr.symm.toMonoidHom) A)
    (y : Matches σ (T.comp c.autCongr.symm.toMonoidHom) B) : Matches σ (R.comp c.autCongr.symm.toMonoidHom) (A + B) := by
  filter_upwards [x, y] with v x y
  refine ⟨fun π mem => (Multiset.mem_add.1 mem).elim (x.1 π) (y.1 π), fun 𝔓 max lies g acts => ?_⟩
  rw [MonoidHom.comp_apply, h, Polynomial.map_mul, roots_mul (((Matrix.charpoly_monic _).map _).mul ((Matrix.charpoly_monic _).map _)).ne_zero]
  exact (congrArg₂ (· + ·) (x.2 𝔓 max lies g acts) (y.2 𝔓 max lies g acts)).trans (Multiset.add_bind ..).symm

theorem geo (h : IsSubquotient T R) (g : PureGeometricRepresentations.Geo c R) : PureGeometricRepresentations.Geo c T := ((PureGeometricRepresentations.st_image k c ℓ b r T R).2 (PureGeometricRepresentations.isImage_of_isSubquotient h)).1 g

theorem le_of_isSubquotient (h : IsSubquotient T R) (g : PureGeometricRepresentations.Geo c R) (x : Matches σ (R.comp c.autCongr.symm.toMonoidHom) A)
    (y : Matches σ (T.comp c.autCongr.symm.toMonoidHom) B) : B ≤ A := by
  obtain ⟨_, _, _, W, U, Q, u, q, e, e'⟩ := exists_complement h
  obtain ⟨A₁, -, u, -⟩ := pureMotives.2.2.2.2.2 k ℓ σ _ _ (geo u g)
  obtain ⟨A₂, -, q, -⟩ := pureMotives.2.2.2.2.2 k ℓ σ _ _ (geo q g)
  rw [IsobaricReciprocityDirectSums.form_unique x (matches_add e' (matches_add e u y) q)]
  exact (Multiset.le_add_left _ _).trans (Multiset.le_add_right _ _)

theorem exists_constituent (g : PureGeometricRepresentations.Geo c R) (x : Matches σ (R.comp c.autCongr.symm.toMonoidHom) A) (mem : π ∈ A) :
    ∃ (n : ℕ) (T : PureGeometricRepresentations.Rep k ℓ n), IsSubquotient T R ∧ IsIrreducible T ∧ Matches σ (T.comp c.autCongr.symm.toMonoidHom) {π} := by
  induction r using Nat.strong_induction_on generalizing A with
  | _ r ih =>
  by_cases irr : IsIrreducible R
  · obtain ⟨A', alg, -, one⟩ := pureMotives.2.2.2.2.2 k ℓ σ _ _ g
    obtain rfl := one A x
    obtain ⟨π', rfl⟩ := Multiset.card_eq_one.1 ((Etale.card_eq_one_iff Collection.Top.reciprocity.1 c g alg x).2 ((Etale.isIrreducible_comp c).2 irr))
    obtain rfl := Multiset.mem_singleton.1 mem
    exact ⟨r, R, refl, irr, x⟩
  have pos : 0 < r := (lt_of_lt_of_le (b := π.rk) π.2 (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ mem))).trans_eq (IsobaricReciprocityDirectSums.rank_eq x)
  obtain ⟨a, ha, b, hb, S, T, s, t, e⟩ := exists_smaller pos irr
  obtain ⟨A₁, -, x₁, -⟩ := pureMotives.2.2.2.2.2 k ℓ σ _ _ (geo s g)
  obtain ⟨A₂, -, x₂, -⟩ := pureMotives.2.2.2.2.2 k ℓ σ _ _ (geo t g)
  rw [IsobaricReciprocityDirectSums.form_unique x (matches_add e x₁ x₂)] at mem
  rcases Multiset.mem_add.1 mem with mem | mem
  · exact (ih a ha (geo s g) x₁ mem).imp fun _ => Exists.imp fun _ h => ⟨trans h.1 s, h.2⟩
  · exact (ih b hb (geo t g) x₂ mem).imp fun _ => Exists.imp fun _ h => ⟨trans h.1 t, h.2⟩

theorem isAutomorphic {w U D t} (h : IsSubquotient T R) (s : Projector.IsGaloisSide w A U D t c σ R) : IsAutomorphic c σ T w :=
  pureMotives.2.2.2.1 k c ℓ σ b T w (geo h s.geometric) (((PureGeometricRepresentations.st_image k c ℓ b r T R).2 (PureGeometricRepresentations.isImage_of_isSubquotient h)).2 σ w
    (DualFunctionalEquation.isPure_of_exact c LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal s.geometric s.compatible fun _ _ => rfl))

theorem exists_comp {G G' H : Type} [Group G] [Group G'] [Group H] (θ : G ≃* G') (R : G →* H) : ∃ ρ : G' →* H, ρ.comp θ.toMonoidHom = R :=
  ⟨R.comp θ.symm.toMonoidHom, MonoidHom.ext fun g => congrArg R (θ.symm_apply_apply g)⟩

end Sub

open _root_.MainClauses.ArithmeticGeometry.Complete.Sub

theorem twists (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (F : Type) [Field F] [NumberField F] : Twists ε rec F := fun X f d hf i m => by
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F inputs
  obtain ⟨-, -, -, ⟨θ, t⟩, rest⟩ := st_galois F k σ
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨ι₀⟩ := Etale.nonempty_ringEquiv 2
  obtain ⟨b, A, U, D, p, W, ⟨C, η, Λ, done, sign⟩, side⟩ := exists_system (hf.toModel σ) i m
  have W := W.of_toModel σ
  obtain ⟨D, rfl⟩ := (st_factors F k σ).1.2 D
  have some (ℓ : ℕ) [Fact ℓ.Prime] : ∃ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin b) (PadicAlgCl ℓ), IsTwistedCohomology f i m ρ := by
    obtain ⟨ρ₀, coh⟩ := (W ℓ).1
    obtain ⟨R, tw⟩ := PureGeometricRepresentations.exists_isTwist (ρ₀.comp θ.toMonoidHom) m
    obtain ⟨ρ, rfl⟩ := exists_comp θ R
    exact ⟨ρ, ρ₀, coh, (((rest θ t).2.2 ℓ b ρ₀).2.2.1 m ρ).2 tw⟩
  have side (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ) (q : IsTwistedCohomology f i m ρ) :
      Projector.IsGaloisSide (i + 2 * m) A U (D.along σ) p c ι (ρ.comp θ.toMonoidHom) :=
    q.elim fun ρ₀ q => side ℓ c ι _ _ ((Field.Geometry.chart σ t ℓ b i ρ₀).1 q.1) ((((rest θ t).2.2 ℓ b ρ₀).2.2.1 m ρ).1 q.2)
  obtain ⟨ρ₀, q₀⟩ := some 2
  obtain ⟨ψ, has⟩ := Field.exists_family inputs L σ (side 2 ι₀ ρ₀ q₀).compatible.rank
  have each (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ) (q : IsTwistedCohomology f i m ρ) :=
    Field.core inputs st_galois st_factors L t c has (side ℓ ι ρ q).geometric (side ℓ ι ρ q).compatible (side ℓ ι ρ q).factors ⟨C, η, Λ, done⟩
  obtain ⟨main, s₀⟩ := each 2 ι₀ ρ₀ q₀
  exact ⟨b, ψ, D, p, W, main, ⟨C, η, Λ, ((((st_factors F k σ).2 D _).1 ((s₀.factors D).2 rfl).1.symm).2.2 _ C η Λ).1 done, sign⟩,
    fun ℓ _ => ⟨some ℓ, fun ι ρ q => (each ℓ ι ρ q).2⟩⟩

theorem subquotients (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (F : Type) [Field F] [NumberField F] : TateTwistSubquotients ε rec F := by
  rintro X f d hf i m ℓ r n _ ι ρ τ q ⟨S, u, top, sub⟩
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F inputs
  obtain ⟨-, -, -, ⟨θ, t⟩, rest⟩ := st_galois F k σ
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨b, A, U, D₀, p₀, W, -, side⟩ := exists_system (hf.toModel σ) i m
  have rank (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (q : IsTwistedCohomology f i m ρ) : b = r :=
    q.elim fun ρ₀ q => ((W.of_toModel σ ℓ).2 r ρ₀ q.1).symm
  have side (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ) (q : IsTwistedCohomology f i m ρ) :
      Projector.IsGaloisSide (i + 2 * m) A U D₀ p₀ c ι (ρ.comp θ.toMonoidHom) :=
    q.elim fun ρ₀ q => side ℓ c ι _ _ ((Field.Geometry.chart σ t ℓ b i ρ₀).1 q.1) ((((rest θ t).2.2 ℓ b ρ₀).2.2.1 m ρ).1 q.2)
  obtain rfl := rank ℓ r ρ q
  have s := side ℓ ι ρ q
  replace sub : IsSubquotient (τ.comp θ.toMonoidHom) (ρ.comp θ.toMonoidHom) := ⟨S, u, top, fun g => sub (θ g)⟩
  have g := geo sub s.geometric
  obtain ⟨B, alg, sat, ex, -⟩ := (isAutomorphic sub s).form
  obtain ⟨D, -, -, factors, -⟩ := Factor.exists_factors Factor.away Factor.involution Factor.embeddings LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal Collection.Top.langlandsGroup.2.2.rootNumber ex
  obtain ⟨p, -, -, done⟩ := serrePolesOfExact k ℓ ι n _ _ B _ ex g.continuous alg sat
  replace done := done D (factors ℓ ι _ ex)
  obtain ⟨D, rfl⟩ := (st_factors F k σ).1.2 D
  obtain ⟨ψ, has⟩ := Field.exists_family inputs L σ ex.rank
  obtain ⟨x, y⟩ := Field.core inputs st_galois st_factors L t c has g ex (factors ℓ ι _ ex) done
  refine ⟨ψ, D, p, x, y, fun irr ℓ' r' _ ι' ρ' q' => ?_⟩
  obtain rfl := rank ℓ' r' ρ' q'
  have s' := side ℓ' ι' ρ' q'
  obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 ((Etale.card_eq_one_iff Collection.Top.reciprocity.1 c g alg sat).2
    ((Etale.isIrreducible_comp c).2 ((Model.semisimple_iff θ τ).2.2 irr)))
  obtain ⟨n', T, sub', irr', sat'⟩ := exists_constituent s'.geometric s'.satake (Multiset.singleton_le.1 (le_of_isSubquotient sub s.geometric s.satake sat))
  obtain rfl : n = n' := ex.rank.symm.trans (IsobaricReciprocityDirectSums.rank_eq sat')
  obtain ⟨τ', rfl⟩ := exists_comp θ T
  obtain ⟨B', -, -, ex', one⟩ := (isAutomorphic sub' s').form
  obtain rfl := one _ (.inl sat')
  refine ⟨τ', ?_, (Model.semisimple_iff θ τ').2.1 irr', (Field.core inputs st_galois st_factors L t c has (geo sub' s'.geometric) ex' (factors ℓ' ι' _ ex') done).2⟩
  obtain ⟨S', u', top', sub'⟩ := sub'
  exact ⟨S', u', top', θ.surjective.forall.2 sub'⟩

end MainClauses.ArithmeticGeometry.Complete
