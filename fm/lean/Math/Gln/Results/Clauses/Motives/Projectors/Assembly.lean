import Gln.Results.Clauses.Motives.Projectors.PureFrobeniusSystem
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Subquotients
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.TateTwists

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Projector

open Etale

variable (finite : St_finite) (model : St_model) (count : St_count) (separate : St_separate) (image : St_image) (I : Inputs)

section

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {X : Scheme.{0}} {d : ℕ} {f : X ⟶ Spec (.of k)} (hf : IsVariety d f)

include finite model count separate hf in
theorem eventually_trace (c : Correspondence d f) (i : ℕ) : ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∀ g, IsFrobenius v g → ∀ r : ℕ, ∃ t : ℚ,
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 k) ∉ v.asIdeal → LinearMap.trace ℚ_[ℓ] _ (c.act ℓ i * galois f ℓ i g⁻¹ ^ r) = t := by
  obtain ⟨b, P, h⟩ := weilConjectures k X f d hf
  filter_upwards [model finite k X f d c hf, h.good] with v ext good g frob
  obtain ⟨N, hN⟩ := (count k X f d hf).2.2 c v g ext frob
  exact separate k X f d b P h (fun ℓ _ i => c.act ℓ i) v g N good frob hN i

variable {E : Type} [Field E] [NumberField E] (p : Correspondence d f →₀ E) (i : ℕ) (m : ℤ)

include finite model count separate image hf in
theorem eventually_charpoly : ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∀ g, IsFrobenius v g → ∃ Q : Polynomial E,
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j n) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)), IsRealisation (combination (Correspondence.act ℓ i) p j) m R →
      (ℓ : 𝓞 k) ∉ v.asIdeal → (R g⁻¹).val.charpoly = Q.map j := by
  filter_upwards [(eventually_all_finset p.support).2 fun c _ => eventually_trace finite model count separate hf c i] with v h g frob
  choose! t ht using fun c mem => h c mem g frob
  obtain ⟨Q, hQ⟩ := image.2.2 E fun s => ((Ideal.absNorm v.asIdeal : E) ^ m) ^ s * p.sum fun c a => a * t c s
  refine ⟨Q, fun ℓ _ j n R ⟨idem, T, hT, twist⟩ away => hQ _ j n _ fun s => ?_⟩
  obtain ⟨𝔓, max, lies, acts⟩ := frob
  obtain ⟨r, ρ, coh⟩ := exists_isCohomology ℓ CharactersWithLocalConditions.Qb hf.sp i
  rw [twist, PureGeometricRepresentations.kappa_frobenius away max lies acts, smul_pow, Matrix.trace_smul, smul_eq_mul,
    ((image.1 k X f ℓ i r ρ E _ _ p j coh (fun c => (count k X f d hf).1 c ℓ i) idem).2 n T hT).2, map_mul, map_pow, map_zpow₀, map_natCast,
    map_finsuppSum]
  refine congrArg _ (Finsupp.sum_congr fun c mem => ?_)
  rw [ht c mem s ℓ away, map_mul, map_ratCast, map_ratCast]

end

include finite model count separate in
theorem traces_of : Traces := by
  intro k _ X f d hf c i
  have := infinite_places k
  have some (ℓ : ℕ) [prime : Fact ℓ.Prime] : ∃ a : ℚ, LinearMap.trace ℚ_[2] _ (c.act 2 i) = a ∧ LinearMap.trace ℚ_[ℓ] _ (c.act ℓ i) = a := by
    obtain ⟨v, h, away, away'⟩ := ((eventually_trace finite model count separate hf c i).and
      ((GoodReductionPurity.eventually_away k two_ne_zero).and (GoodReductionPurity.eventually_away k prime.out.ne_zero))).exists
    obtain ⟨g, frob⟩ := exists_isFrobenius v
    obtain ⟨a, ha⟩ := h g frob 0
    simp only [pow_zero, mul_one] at ha
    exact ⟨a, ha 2 away, ha ℓ away'⟩
  obtain ⟨a, ha, -⟩ := some 2
  refine ⟨a, fun ℓ _ => ⟨?_, (count k X f d hf).1 c ℓ i, ?_⟩⟩
  · obtain ⟨r, ρ, b, -⟩ := exists_isCohomology ℓ CharactersWithLocalConditions.Qb hf.sp i
    exact .of_basis b
  · obtain ⟨a', two, eq⟩ := some ℓ
    rw [eq, Rat.cast_injective (two.symm.trans ha)]

include finite model count separate image I in
theorem correspondences_of : Correspondences := by
  rintro k _ X f d hf E _ _ p i m ⟨ℓ₀, prime₀, j₀, idem₀⟩
  have := infinite_places k
  obtain ⟨b, W, weil⟩ := weilConjectures k X f d hf
  have some (ℓ : ℕ) [Fact ℓ.Prime] (j) (idem : IsIdempotentElem (combination (Correspondence.act ℓ i) p j)) :
      ∃ (n : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)), IsRealisation (combination (Correspondence.act ℓ i) p j) m R := by
    obtain ⟨ρ, coh⟩ := weil.cohomology ℓ i
    obtain ⟨n, T, hT⟩ := (image.1 k X f ℓ i _ ρ E _ _ p j coh (fun c => (count k X f d hf).1 c ℓ i) idem).1
    obtain ⟨R, twist⟩ := PureGeometricRepresentations.exists_isTwist T m
    exact ⟨n, R, idem, T, hT, twist⟩
  have sub (ℓ : ℕ) [Fact ℓ.Prime] (j n) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) (h : IsRealisation (combination (Correspondence.act ℓ i) p j) m R) :
      ∃ (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin (b i)) (PadicAlgCl ℓ)) (T : _), IsCohomology f i ρ ∧ PureGeometricRepresentations.IsImage T ρ ∧ ReciprocityAllWeights.LocalGlobalCompatibility.IsTwist m T R := by
    obtain ⟨ρ, coh⟩ := weil.cohomology ℓ i
    obtain ⟨idem, T, hT, twist⟩ := h
    exact ⟨ρ, T, coh, PureGeometricRepresentations.isImage_of_isSubquotient
      ((image.1 k X f ℓ i _ ρ E _ _ p j coh (fun c => (count k X f d hf).1 c ℓ i) idem).2 n T hT).1, twist⟩
  have geo (ℓ : ℕ) [Fact ℓ.Prime] (j n) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) (h : IsRealisation (combination (Correspondence.act ℓ i) p j) m R)
      (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) : IsGeometric (R.comp c.autCongr.symm.toMonoidHom) := by
    obtain ⟨ρ, T, coh, im, twist⟩ := sub ℓ j n R h
    obtain ⟨σ⟩ := nonempty_ringEquiv ℓ
    exact ((PureGeometricRepresentations.st_twist k c ℓ n T m).2 R twist).1 (((PureGeometricRepresentations.st_image k c ℓ n _ T ρ).2 im).1 ((I.pure.2.2.2.2.1 k c X f d hf ℓ σ i).2 _ ρ coh).1)
  obtain ⟨n, R₀, real₀⟩ := some ℓ₀ j₀ idem₀
  obtain ⟨c₀⟩ := nonempty_equiv k
  have away₀ := GoodReductionPurity.eventually_away k prime₀.out.ne_zero
  obtain ⟨P, hP⟩ : ∃ P : HeightOneSpectrum (𝓞 k) → Polynomial E, ∀ᶠ v in cofinite, ∀ g, IsFrobenius v g →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j n) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)), IsRealisation (combination (Correspondence.act ℓ i) p j) m R →
        (ℓ : 𝓞 k) ∉ v.asIdeal → (R g⁻¹).val.charpoly = (P v).map j := by
    obtain ⟨σ⟩ := nonempty_ringEquiv ℓ₀
    obtain ⟨A, -, sat, -⟩ := I.pure.2.2.2.2.2 k ℓ₀ σ n _ (geo ℓ₀ j₀ n R₀ real₀ c₀)
    refine Eventually.choice (r := fun v (Q : Polynomial E) => ∀ g, IsFrobenius v g →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j n) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)), IsRealisation (combination (Correspondence.act ℓ i) p j) m R →
        (ℓ : 𝓞 k) ∉ v.asIdeal → (R g⁻¹).val.charpoly = Q.map j) ?_
    filter_upwards [eventually_charpoly finite model count separate image hf p i m, ((matches_iff c₀).1 sat).2, away₀] with v h same away
    obtain ⟨g₀, frob₀⟩ := exists_isFrobenius v
    obtain ⟨Q₀, hQ₀⟩ := h g₀ frob₀
    refine ⟨Q₀, fun g frob => ?_⟩
    obtain ⟨Q, hQ⟩ := h g frob
    obtain rfl : Q = Q₀ := Polynomial.map_injective j₀ j₀.injective (Polynomial.map_injective σ.toRingHom σ.injective (by
      rw [← hQ ℓ₀ j₀ n R₀ real₀ away, ← hQ₀ ℓ₀ j₀ n R₀ real₀ away, same g frob, same g₀ frob₀]))
    exact hQ
  have rank (ℓ : ℕ) [prime : Fact ℓ.Prime] (j r) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ))
      (h : IsRealisation (combination (Correspondence.act ℓ i) p j) m R) : r = n := by
    obtain ⟨v, hv, a₀, a⟩ := (hP.and (away₀.and (GoodReductionPurity.eventually_away k prime.out.ne_zero))).exists
    obtain ⟨g, frob⟩ := exists_isFrobenius v
    have e := congrArg Polynomial.natDegree (hv g frob ℓ j r R h a)
    have e₀ := congrArg Polynomial.natDegree (hv g frob ℓ₀ j₀ n R₀ real₀ a₀)
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Polynomial.natDegree_map] at e e₀
    exact e.trans e₀.symm
  have size : ∀ᶠ v in cofinite, ∀ τ : E →+* ℂ, ∀ α ∈ ((P v).map τ).roots, ‖α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ (i + 2 * m : ℤ) := by
    filter_upwards [hP, away₀, weil.good] with v hv away good τ α mem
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
    rw [((weil.independent ℓ₀ i _ ρ coh).2.2 v good away 𝔓 max lies).2 g acts, roots_map] at mem'
    have norm : ‖σ β‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ (i : ℤ) := by
      rw [← Variety.sq_rpow, Int.cast_natCast]
      exact congrArg (· ^ 2) (weil.pure i v good _ mem')
    rw [map_mul, norm_mul, mul_pow, norm, map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast,
      zpow_add₀ (Nat.cast_ne_zero.2 ne), mul_comm, mul_comm 2 m, _root_.zpow_mul, zpow_ofNat]
  have has (τ : E →+* ℂ) (ℓ : ℕ) [prime : Fact ℓ.Prime] (j) (σ : PadicAlgCl ℓ ≃+* ℂ) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ))
      (hσ : ∀ a, σ (j a) = τ a) (h : IsRealisation (combination (Correspondence.act ℓ i) p j) m R) : Has σ R fun v => (P v).map τ := by
    filter_upwards [hP, GoodReductionPurity.eventually_away k prime.out.ne_zero] with v hv away g frob
    rw [hv g frob ℓ j n R h away, Polynomial.map_map, show σ.toRingHom.comp j = τ from RingHom.ext hσ]
  refine ⟨n, P, fun ℓ _ j idem => ?_, rank, ?_, ⟨⟨c₀⟩, ⟨(IsAlgClosed.lift (R := ℚ) (S := E) (M := ℂ)).toRingHom⟩, fun ℓ _ =>
    ⟨⟨(IsAlgClosed.lift (R := ℚ) (S := E) (M := PadicAlgCl ℓ)).toRingHom⟩, exists_ringEquiv⟩⟩, fun τ => ?_⟩
  · obtain ⟨r, R, h⟩ := some ℓ j idem
    obtain rfl := rank ℓ j r R h
    exact ⟨R, h⟩
  · filter_upwards [size, hP, weil.good] with v size hv good
    refine ⟨size, fun ℓ _ j R h away 𝔓 max lies => ⟨fun g mem => Units.ext ?_, fun g acts => hv g ⟨𝔓, max, lies, acts⟩ ℓ j n R h away⟩⟩
    obtain ⟨ρ, T, coh, im, twist⟩ := sub ℓ j n R h
    have one := PureGeometricRepresentations.kappa_frobenius (q := 1) (g := g⁻¹) away max lies fun x => by
      rw [pow_one]
      exact inv_mem mem x
    rw [inv_inv] at one
    rw [twist, one, im.eq_one (((weil.independent ℓ i _ ρ coh).2.2 v good away 𝔓 max lies).1 g mem), Nat.cast_one, _root_.one_zpow, one_smul]
  · obtain ⟨σ₀, hσ₀⟩ := exists_ringEquiv j₀ τ
    obtain ⟨A, U, D, t, system, each⟩ := exists_lFunction I c₀ (geo ℓ₀ j₀ n R₀ real₀ c₀) (has τ ℓ₀ j₀ σ₀ R₀ hσ₀ real₀) (size.mono fun v h => h τ)
    exact ⟨A, U, D, t, system, fun ℓ _ j c σ R hσ h => each ℓ c σ R (geo ℓ j n R h c) (has τ ℓ j σ R hσ h)⟩

theorem combination_mapDomain {k : CharactersWithLocalConditions.Fld} {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} {ℓ i : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] {I J : Type*}
    {u : I → Module.End ℚ_[ℓ] (Cohomology f ℓ i)} {u' : J → Module.End ℚ_[ℓ] (Cohomology f ℓ i)} {c : J → I} (h : ∀ e, u (c e) = u' e) (p : J →₀ E) :
    combination u (p.mapDomain c) = combination u' p := by
  obtain rfl : (fun e => u (c e)) = u' := funext h
  exact funext fun j => Finsupp.sum_mapDomain_index (fun _ => by rw [map_zero, zero_smul]) fun _ _ _ => by rw [map_add, add_smul]

theorem IsAutomorphicMotive.congr {k : CharactersWithLocalConditions.Fld} [NumberField k] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} {E : Type} [Field E] {i n : ℕ} {m : ℤ} {P}
    {u u' : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (E →+* PadicAlgCl ℓ) → Operator f ℓ i} (h : IsAutomorphicMotive @u m n P) (eq : ∀ (ℓ : ℕ) [Fact ℓ.Prime], u ℓ = u' ℓ) :
    IsAutomorphicMotive @u' m n P := by
  obtain rfl : @u = @u' := funext fun ℓ => funext fun _ => eq ℓ
  exact h

include count image in
theorem endomorphisms_of (main : Correspondences) : Endomorphisms := by
  intro k _ X f d hf E _ _ p idem i m
  have all (ℓ : ℕ) [Fact ℓ.Prime] (j) := image.2.1 k X f ℓ i E p j idem
  choose c hc using (count k X f d hf).2.1
  have eq (ℓ : ℕ) [Fact ℓ.Prime] : combination (Correspondence.act ℓ i) (p.coeff.mapDomain c) = combination (pullBack ℓ i) p.coeff :=
    combination_mapDomain (fun e => hc e ℓ i) _
  obtain ⟨n, P, h⟩ := main k X f d hf E (p.coeff.mapDomain c) i m
    ⟨2, inferInstance, (IsAlgClosed.lift (R := ℚ) (S := E) (M := PadicAlgCl 2)).toRingHom, by rw [eq 2]; exact all 2 _⟩
  exact ⟨all, n, P, h.congr eq⟩

include finite model count separate image I in
theorem result_of : Result :=
  have main := correspondences_of finite model count separate image I
  ⟨I.pure.1, I.pure.2.1, I.pure.2.2.1, EtaleCohomologyTheory.weilCoh, endomorphisms_of count image main, main, traces_of finite model count separate⟩

end MainClauses.ArithmeticGeometry.Projector
