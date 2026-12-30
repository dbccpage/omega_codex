import Gln.Results.AllFields.ProperMotives.Statement
import Gln.Results.AllFields.ProperMotives.ProjectorMain
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.LFunctionMain
import Gln.Results.Clauses.Motives.TraceMap.Naturality

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Complete

namespace Motive

section

open Etale
open Projector hiding Correspondence Correspondence.act Traces Result Endomorphisms eventually_charpoly

theorem inputs : Inputs := ⟨pureMotives, poles_main, Collection.Top.reciprocity.1, isobaricReciprocity, LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal,
  Collection.Top.langlandsGroup.2.2.rootNumber, artinConductor, pureWeilDeligne⟩

variable {k : CharactersWithLocalConditions.Fld} {X : Scheme.{0}} {d i : ℕ} {f : X ⟶ Spec (.of k)}

theorem commute (ℓ : ℕ) [Fact ℓ.Prime] (e : End (Over.mk f)) (g) : Commute (pullBack ℓ i e) (galois f ℓ i g) :=
  ((EtaleCohomologyTheory.weilCoh ℓ).pull_comp _ _ i).symm.trans ((congrArg ((EtaleCohomologyTheory.W ℓ).pull · i)
    (Chow.Natural.gal_map (f := f) (g := f) (Chow.Natural.fixes g) (Over.w e)).symm).trans ((EtaleCohomologyTheory.weilCoh ℓ).pull_comp _ _ i))

variable [NumberField k] {E : Type} [Field E] [NumberField E] {I : Type 1} (u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], I → Module.End ℚ_[ℓ] (Cohomology f ℓ i)) (p : I →₀ E) (m : ℤ)
  (comm : ∀ (ℓ : ℕ) [Fact ℓ.Prime] c g, Commute (u ℓ c) (galois f ℓ i g))
  (tr : ∀ c ∈ p.support, ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∀ g, IsFrobenius v g → ∀ r : ℕ, ∃ t : ℚ,
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 k) ∉ v.asIdeal → LinearMap.trace ℚ_[ℓ] _ (u ℓ c * galois f ℓ i g⁻¹ ^ r) = t)
include comm tr

theorem eventually_charpoly (ex : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∀ g, IsFrobenius v g → ∃ Q : Polynomial E,
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j n) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)), IsRealisation (combination (u ℓ) p j) m R →
      (ℓ : 𝓞 k) ∉ v.asIdeal → (R g⁻¹).val.charpoly = Q.map j := by
  filter_upwards [(eventually_all_finset p.support).2 tr] with v h g frob
  choose! t ht using fun c mem => h c mem g frob
  obtain ⟨Q, hQ⟩ := st_image.2.2 E fun s => ((Ideal.absNorm v.asIdeal : E) ^ m) ^ s * p.sum fun c a => a * t c s
  refine ⟨Q, fun ℓ _ j n R ⟨idem, T, hT, twist⟩ away => hQ _ j n _ fun s => ?_⟩
  obtain ⟨𝔓, max, lies, acts⟩ := frob
  obtain ⟨r, ρ, coh⟩ := ex ℓ
  rw [twist, PureGeometricRepresentations.kappa_frobenius away max lies acts, smul_pow, Matrix.trace_smul, smul_eq_mul,
    ((st_image.1 k X f ℓ i r ρ E _ _ p j coh (comm ℓ) idem).2 n T hT).2, map_mul, map_pow, map_zpow₀, map_natCast,
    map_finsuppSum]
  refine congrArg _ (Finsupp.sum_congr fun c mem => ?_)
  rw [ht c mem s ℓ away, map_mul, map_ratCast, map_ratCast]

theorem motive (hf : Proper.IsSmoothProper d f) (ℓ₀ : ℕ) [prime₀ : Fact ℓ₀.Prime] (j₀) (idem₀ : IsIdempotentElem (combination (u ℓ₀) p j₀)) :
    ∃ n P, IsAutomorphicMotive (fun ℓ _ => combination (u ℓ) p) m n P := by
  have := infinite_places k
  obtain ⟨b, betti, -, _, _, _, _, S, W, Z, side⟩ := Proper.lFunctions.1.2.2.2.2.1 k X f d hf i
  have some (ℓ : ℕ) [Fact ℓ.Prime] (j) (idem : IsIdempotentElem (combination (u ℓ) p j)) :
      ∃ (n : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)), IsRealisation (combination (u ℓ) p j) m R := by
    obtain ⟨ρ, coh⟩ := (betti ℓ).1
    obtain ⟨n, T, hT⟩ := (st_image.1 k X f ℓ i _ ρ E _ _ p j coh (comm ℓ) idem).1
    obtain ⟨R, twist⟩ := PureGeometricRepresentations.exists_isTwist T m
    exact ⟨n, R, idem, T, hT, twist⟩
  have sub (ℓ : ℕ) [Fact ℓ.Prime] (j n) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) (h : IsRealisation (combination (u ℓ) p j) m R) :
      ∃ (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin b) (PadicAlgCl ℓ)) (T : _), IsCohomology f i ρ ∧ PureGeometricRepresentations.IsImage T ρ ∧ ReciprocityAllWeights.LocalGlobalCompatibility.IsTwist m T R := by
    obtain ⟨ρ, coh⟩ := (betti ℓ).1
    obtain ⟨idem, T, hT, twist⟩ := h
    exact ⟨ρ, T, coh, PureGeometricRepresentations.isImage_of_isSubquotient
      ((st_image.1 k X f ℓ i _ ρ E _ _ p j coh (comm ℓ) idem).2 n T hT).1, twist⟩
  have geo (ℓ : ℕ) [Fact ℓ.Prime] (j n) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) (h : IsRealisation (combination (u ℓ) p j) m R)
      (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) : IsGeometric (R.comp c.autCongr.symm.toMonoidHom) := by
    obtain ⟨ρ, T, coh, im, twist⟩ := sub ℓ j n R h
    obtain ⟨σ⟩ := nonempty_ringEquiv ℓ
    exact ((PureGeometricRepresentations.st_twist k c ℓ n T m).2 R twist).1 (((PureGeometricRepresentations.st_image k c ℓ n _ T ρ).2 im).1 (side ℓ c σ ρ coh).geometric)
  obtain ⟨n, R₀, real₀⟩ := some ℓ₀ j₀ idem₀
  obtain ⟨c₀⟩ := nonempty_equiv k
  have away₀ := GoodReductionPurity.eventually_away k prime₀.out.ne_zero
  obtain ⟨P, hP⟩ : ∃ P : HeightOneSpectrum (𝓞 k) → Polynomial E, ∀ᶠ v in cofinite, ∀ g, IsFrobenius v g →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j n) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)), IsRealisation (combination (u ℓ) p j) m R →
        (ℓ : 𝓞 k) ∉ v.asIdeal → (R g⁻¹).val.charpoly = (P v).map j := by
    obtain ⟨σ⟩ := nonempty_ringEquiv ℓ₀
    obtain ⟨A, -, sat, -⟩ := pureMotives.2.2.2.2.2 k ℓ₀ σ n _ (geo ℓ₀ j₀ n R₀ real₀ c₀)
    refine Eventually.choice (r := fun v (Q : Polynomial E) => ∀ g, IsFrobenius v g →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j n) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)), IsRealisation (combination (u ℓ) p j) m R →
        (ℓ : 𝓞 k) ∉ v.asIdeal → (R g⁻¹).val.charpoly = Q.map j) ?_
    filter_upwards [eventually_charpoly u p m comm tr fun ℓ _ => ⟨b, (betti ℓ).1⟩, ((matches_iff c₀).1 sat).2, away₀] with v h same away
    obtain ⟨g₀, frob₀⟩ := exists_isFrobenius v
    obtain ⟨Q₀, hQ₀⟩ := h g₀ frob₀
    refine ⟨Q₀, fun g frob => ?_⟩
    obtain ⟨Q, hQ⟩ := h g frob
    obtain rfl : Q = Q₀ := Polynomial.map_injective j₀ j₀.injective (Polynomial.map_injective σ.toRingHom σ.injective (by
      rw [← hQ ℓ₀ j₀ n R₀ real₀ away, ← hQ₀ ℓ₀ j₀ n R₀ real₀ away, same g frob, same g₀ frob₀]))
    exact hQ
  have rank (ℓ : ℕ) [prime : Fact ℓ.Prime] (j r) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ))
      (h : IsRealisation (combination (u ℓ) p j) m R) : r = n := by
    obtain ⟨v, hv, a₀, a⟩ := (hP.and (away₀.and (GoodReductionPurity.eventually_away k prime.out.ne_zero))).exists
    obtain ⟨g, frob⟩ := exists_isFrobenius v
    have e := congrArg Polynomial.natDegree (hv g frob ℓ j r R h a)
    have e₀ := congrArg Polynomial.natDegree (hv g frob ℓ₀ j₀ n R₀ real₀ a₀)
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Polynomial.natDegree_map] at e e₀
    exact e.trans e₀.symm
  have size : ∀ᶠ v in cofinite, ∀ τ : E →+* ℂ, ∀ α ∈ ((P v).map τ).roots, ‖α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ (i + 2 * m : ℤ) := by
    filter_upwards [hP, away₀, S.eventually_cofinite_notMem] with v hv away good τ α mem
    obtain ⟨σ, hσ⟩ := exists_ringEquiv j₀ τ
    obtain ⟨g, 𝔓, max, lies, acts⟩ := exists_isFrobenius v
    obtain ⟨ρ, T, coh, im, twist⟩ := sub ℓ₀ j₀ n R₀ real₀
    obtain ⟨α, rfl⟩ := σ.surjective α
    have ne : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
    rw [show τ = σ.toRingHom.comp j₀ from (RingHom.ext hσ).symm, ← Polynomial.map_map, ← hv g ⟨𝔓, max, lies, acts⟩ ℓ₀ j₀ n R₀ real₀ away, twist,
      PureGeometricRepresentations.kappa_frobenius away max lies acts] at mem
    obtain ⟨β, root, rfl⟩ := ReciprocityAllWeights.WeightMonodromy₂.exists_root_of_smul (zpow_ne_zero m (Nat.cast_ne_zero.2 ne))
      (Polynomial.IsRoot.of_map (f := σ.toRingHom) (Polynomial.isRoot_of_mem_roots mem) σ.injective)
    have mem' := (Polynomial.mem_roots ((Matrix.charpoly_monic _).map _).ne_zero).2 ((im.isRoot _ root).map (f := σ.toRingHom))
    rw [((side ℓ₀ c₀ σ ρ coh).polynomial v good away 𝔓 max lies).2 g acts, roots_map] at mem'
    have norm : ‖σ β‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ (i : ℤ) := by
      rw [← Variety.sq_rpow, Int.cast_natCast]
      exact congrArg (· ^ 2) ((Z.polynomial v good).2.2 _ mem')
    rw [map_mul, norm_mul, mul_pow, norm, map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast,
      zpow_add₀ (Nat.cast_ne_zero.2 ne), mul_comm, mul_comm 2 m, _root_.zpow_mul, zpow_ofNat]
  have has (τ : E →+* ℂ) (ℓ : ℕ) [prime : Fact ℓ.Prime] (j) (σ : PadicAlgCl ℓ ≃+* ℂ) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ))
      (hσ : ∀ a, σ (j a) = τ a) (h : IsRealisation (combination (u ℓ) p j) m R) : Has σ R fun v => (P v).map τ := by
    filter_upwards [hP, GoodReductionPurity.eventually_away k prime.out.ne_zero] with v hv away g frob
    rw [hv g frob ℓ j n R h away, Polynomial.map_map, show σ.toRingHom.comp j = τ from RingHom.ext hσ]
  refine ⟨n, P, fun ℓ _ j idem => ?_, rank, ?_, ⟨⟨c₀⟩, ⟨(IsAlgClosed.lift (R := ℚ) (S := E) (M := ℂ)).toRingHom⟩, fun ℓ _ =>
    ⟨⟨(IsAlgClosed.lift (R := ℚ) (S := E) (M := PadicAlgCl ℓ)).toRingHom⟩, exists_ringEquiv⟩⟩, fun τ => ?_⟩
  · obtain ⟨r, R, h⟩ := some ℓ j idem
    obtain rfl := rank ℓ j r R h
    exact ⟨R, h⟩
  · filter_upwards [size, hP, S.eventually_cofinite_notMem] with v size hv good
    refine ⟨size, fun ℓ _ j R h away 𝔓 max lies => ⟨fun g mem => Units.ext ?_, fun g acts => hv g ⟨𝔓, max, lies, acts⟩ ℓ j n R h away⟩⟩
    obtain ⟨ρ, T, coh, im, twist⟩ := sub ℓ j n R h
    obtain ⟨σ⟩ := nonempty_ringEquiv ℓ
    have one := PureGeometricRepresentations.kappa_frobenius (q := 1) (g := g⁻¹) away max lies fun x => by
      rw [pow_one]
      exact inv_mem mem x
    rw [inv_inv] at one
    rw [twist, one, im.eq_one (((side ℓ c₀ σ ρ coh).polynomial v good away 𝔓 max lies).1 g mem), Nat.cast_one, _root_.one_zpow, one_smul]
  · obtain ⟨σ₀, hσ₀⟩ := exists_ringEquiv j₀ τ
    obtain ⟨A, U, D, t, system, each⟩ := exists_lFunction inputs c₀ (geo ℓ₀ j₀ n R₀ real₀ c₀) (has τ ℓ₀ j₀ σ₀ R₀ hσ₀ real₀) (size.mono fun v h => h τ)
    exact ⟨A, U, D, t, system, fun ℓ _ j c σ R hσ h => each ℓ c σ R (geo ℓ j n R h c) (has τ ℓ j σ R hσ h)⟩

omit comm tr in
theorem periodic (T : Traces) (hf : Proper.IsSmoothProper d f) (p : End (Over.mk f) →₀ E) (per : ∀ e ∈ p.support, IsPeriodic e) (ℓ₀ : ℕ) [Fact ℓ₀.Prime] (j₀)
    (idem₀ : IsIdempotentElem (combination (pullBack ℓ₀ i) p j₀)) : ∃ n P, IsAutomorphicMotive (fun ℓ _ => combination (pullBack ℓ i) p) m n P := by
  classical
  have eq (ℓ : ℕ) [Fact ℓ.Prime] : combination (fun c : ULift.{1} (End (Over.mk f)) => pullBack ℓ i c.down) (p.mapDomain ULift.up) = combination (pullBack ℓ i) p :=
    combination_mapDomain (fun _ => rfl) p
  obtain ⟨n, P, h⟩ := motive (fun ℓ _ (c : ULift.{1} (End (Over.mk f))) => pullBack ℓ i c.down) (p.mapDomain ULift.up) m (fun ℓ _ c => commute ℓ c.down)
    (fun c mem => by
      obtain ⟨e, mem', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support mem)
      exact (T k X f d hf e (per e mem') i).2.mono fun v h g ⟨𝔓, max, lies, acts⟩ => h 𝔓 max lies g acts) hf ℓ₀ j₀ (by rw [eq]; exact idem₀)
  exact ⟨n, P, h.congr eq⟩

end

open Rest.Proj UnitarySimilitudeShimura

variable {F : Type} [Field F] {k : CharactersWithLocalConditions.Fld} {σ : k ≃+* F} {X : Scheme.{0}} {f : X ⟶ Spec (.of F)}

variable (σ) in
def model : End (Over.mk f) →* End (Over.mk (f ≫ spectrumMap₂ σ.toRingHom)) := (Over.map (spectrumMap₂ σ.toRingHom)).mapEnd (Over.mk f)

theorem model_periodic {e : End (Over.mk f)} (h : IsPeriodic e) : IsPeriodic (model σ e) :=
  (h.image (model σ)).subset (by rintro _ ⟨n, rfl⟩; exact ⟨_, ⟨n, rfl⟩, map_pow _ _ _⟩)

variable {J : CharactersWithLocalConditions.Qb ≃+* AlgebraicClosure F} (hJ : ∀ a, J (algebraMap k _ a) = algebraMap F _ (σ a)) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)
include hJ

theorem exists_equiv' {W : Coh ℓ} (hW : WeilCoh W) :
    ∃ b : W.H (bc (f ≫ spectrumMap₂ σ.toRingHom) (algebraMap k CharactersWithLocalConditions.Qb)) i ≃ₗ[ℚ_[ℓ]] W.H (bc f (algebraMap F (AlgebraicClosure F))) i,
    (∀ (g : Gal(CharactersWithLocalConditions.Qb/k)) (g' : Gal(AlgebraicClosure F/F)), (∀ z, g' (J z) = J (g z)) →
      Carries b (W.pull (galMap f _ (g' : AlgebraicClosure F →+* AlgebraicClosure F)) i) (W.pull (galMap _ _ (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)) i)) ∧
    ∀ (e : X ⟶ X) (h : e ≫ f = f) (h' : e ≫ f ≫ spectrumMap₂ σ.toRingHom = f ≫ spectrumMap₂ σ.toRingHom), Carries b (W.pull (bcMap _ e h) i) (W.pull (bcMap _ e h') i) := by
  refine ⟨LinearEquiv.ofLinearMap (W.pull (Rest.Proj.fibre hJ f).hom i) (W.pull (Rest.Proj.fibre hJ f).inv i) (by rw [← hW.pull_comp, Iso.hom_inv_id, hW.pull_id])
    (by rw [← hW.pull_comp, Iso.inv_hom_id, hW.pull_id]), fun g g' h => ?_, fun e h h' => ?_⟩
  · exact LinearMap.congr_fun ((hW.pull_comp _ _ i).symm.trans ((congrArg (W.pull · i) (fibre_gal hJ h)).trans (hW.pull_comp _ _ i)))
  · exact LinearMap.congr_fun ((hW.pull_comp _ _ i).symm.trans ((congrArg (W.pull · i) (fibre_map hJ h h').symm).trans (hW.pull_comp _ _ i)))

theorem exists_equiv : ∃ b : Projector.Cohomology (f ≫ spectrumMap₂ σ.toRingHom) ℓ i ≃ₗ[ℚ_[ℓ]] Cohomology f ℓ i,
    (∀ g g', (∀ z, g' (J z) = J (g z)) → Carries b (galois f ℓ i g') (Projector.galois _ ℓ i g)) ∧
    ∀ e : End (Over.mk f), Carries b (pullBack ℓ i e) (Projector.pullBack ℓ i (model σ e)) := by
  obtain ⟨b, gal, act⟩ := exists_equiv' (f := f) hJ ℓ i (EtaleCohomologyTheory.weilCoh ℓ)
  refine ⟨b, fun g g' h => ?_, fun e => ?_⟩
  · rw [galois, Projector.galois]
    exact gal g g' h
  · rw [pullBack, Projector.pullBack]
    exact act e.left (Over.w e) (Over.w (model σ e))

omit hJ in
theorem move_of {θ : Gal(CharactersWithLocalConditions.Qb/k) ≃* Gal(AlgebraicClosure F/F)} (hθ : ∀ g z, θ g (J z) = J (g z)) {f' : X ⟶ Spec (.of k)} {I I' : Type}
    {u : I → Module.End ℚ_[ℓ] (Cohomology f ℓ i)} {u' : I' → Module.End ℚ_[ℓ] (Projector.Cohomology f' ℓ i)} (φ : I → I')
    (e : Projector.Cohomology f' ℓ i ≃ₗ[ℚ_[ℓ]] Cohomology f ℓ i) (gal : ∀ g g', (∀ z, g' (J z) = J (g z)) → Carries e (galois f ℓ i g') (Projector.galois f' ℓ i g))
    (act : ∀ c, Carries e (u c) (u' (φ c))) {E : Type} [Field E] (p : I →₀ E) (j : E →+* PadicAlgCl ℓ) :
    (IsIdempotentElem (combination u p j) ↔ IsIdempotentElem (Projector.combination u' (p.mapDomain φ) j)) ∧
    ∀ (n : ℕ) (T : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), IsImage (combination u p j) T ↔
      Projector.IsImage (Projector.combination u' (p.mapDomain φ) j) (T.comp θ.toMonoidHom) := by
  have h := carries_sum (PadicAlgCl ℓ) act p j
  exact ⟨⟨h.symm.idempotent, h.idempotent⟩, fun n T => ⟨h.symm.image (θ := θ) (fun g => ((gal g _ (hθ g)).baseChange _).symm) fun _ => rfl,
    h.image (θ := θ.symm) (fun g => (gal _ g fun z => by rw [← hθ, θ.apply_symm_apply]).baseChange _) fun g => congrArg T (θ.apply_symm_apply g).symm⟩⟩

theorem move {θ : Gal(CharactersWithLocalConditions.Qb/k) ≃* Gal(AlgebraicClosure F/F)} (hθ : ∀ g z, θ g (J z) = J (g z)) {E : Type} [Field E] (p : End (Over.mk f) →₀ E) (j : E →+* PadicAlgCl ℓ) :
    (IsIdempotentElem (combination (pullBack ℓ i) p j) ↔ IsIdempotentElem (Projector.combination (Projector.pullBack ℓ i) (p.mapDomain (model σ)) j)) ∧
    ∀ (n : ℕ) (T : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), IsImage (combination (pullBack ℓ i) p j) T ↔
      Projector.IsImage (Projector.combination (Projector.pullBack ℓ i) (p.mapDomain (model σ)) j) (T.comp θ.toMonoidHom) := by
  obtain ⟨e, gal, act⟩ := exists_equiv (f := f) hJ ℓ i
  exact move_of ℓ i hθ (model σ) e gal act p j

omit hJ in
theorem exists_sum {θ} (t : Field.IsChart σ θ) {d : ℕ} (hf : Proper.IsSmoothProper d f) {E : Type} [Field E] (p : End (Over.mk f) →₀ E) (per : ∀ e ∈ p.support, IsPeriodic e) :
    ∃ (f' : X ⟶ Spec (.of k)) (p' : End (Over.mk f') →₀ E), (∀ (ℓ : ℕ) [Fact ℓ.Prime] (j),
      (IsIdempotentElem (combination (pullBack ℓ i) p j) ↔ IsIdempotentElem (Projector.combination (Projector.pullBack ℓ i) p' j)) ∧
      ∀ (n : ℕ) (T : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), IsImage (combination (pullBack ℓ i) p j) T ↔
        Projector.IsImage (Projector.combination (Projector.pullBack ℓ i) p' j) (T.comp θ.toMonoidHom)) ∧ Proper.IsSmoothProper d f' ∧ ∀ e ∈ p'.support, IsPeriodic e := by
  classical
  obtain ⟨J, hJ, hθ⟩ := t
  refine ⟨_, p.mapDomain (model σ), fun ℓ _ j => move hJ ℓ i hθ p j, hf.toModel σ, fun c mem => ?_⟩
  obtain ⟨e, mem', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support mem)
  exact model_periodic (per e mem')

end Motive

theorem endomorphisms (T : Traces) : Endomorphisms := by
  intro k _ X f d hf E _ _ p per i m
  have all (idem) (ℓ : ℕ) [Fact ℓ.Prime] (j) := Projector.st_image.2.1 k X f ℓ i E p j idem
  refine ⟨all, ?_⟩
  rintro (idem | ⟨ℓ, _, j, idem⟩)
  · exact Motive.periodic m T hf _ per 2 (IsAlgClosed.lift (R := ℚ) (S := E) (M := PadicAlgCl 2)).toRingHom (all idem 2 _)
  · exact Motive.periodic m T hf _ per ℓ j idem

open Rest.Proj in
theorem endomorphismsOver (T : Traces) (a ε rec) (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (F : Type) [Field F] [NumberField F] : EndomorphismsOver ε rec F := by
  intro X f d hf E _ _ p per i m
  have all (idem) (ℓ : ℕ) [Fact ℓ.Prime] (j) := idempotent ℓ i p j idem
  refine ⟨all, fun one => ?_⟩
  obtain ⟨ℓ₀, _, j₀, idem⟩ : ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (j : E →+* PadicAlgCl ℓ), IsIdempotentElem (combination (pullBack ℓ i) p.coeff j) :=
    one.elim (fun idem => ⟨2, inferInstance, (IsAlgClosed.lift (R := ℚ) (S := E) (M := PadicAlgCl 2)).toRingHom, all idem 2 _⟩) id
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F Field.inputs
  obtain ⟨θ, t⟩ := (Field.st_galois F k σ).2.2.2.1
  obtain ⟨f', p', same, hf', per'⟩ := Motive.exists_sum i t hf p.coeff per
  obtain ⟨n, P, h⟩ := Motive.periodic m T hf' p' per' ℓ₀ j₀ ((same ℓ₀ j₀).1.1 idem)
  have key := transfer L (u := fun ℓ _ => combination (pullBack ℓ i) p.coeff) (u' := fun ℓ _ => Projector.combination (Projector.pullBack ℓ i) p')
    (ℓ₀ := ℓ₀) (j₀ := j₀) t h same idem
  exact ⟨n, _, key⟩

end MainClauses.ArithmeticGeometry.Complete
