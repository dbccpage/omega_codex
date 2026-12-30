import Gln.Results.AllFields.Purity.Basic
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.FontaineMazurEquivalences
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.ArithmeticRepresentations
import Gln.Results.Clauses.IntegralRepresentations.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Filter Polynomial Matrix

namespace MainClauses.ArithmeticGeometry.Purity
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentationsGL (plE)
open Model (Geometric Eigenvalues)
open IntegralRep (Rep LiesOver IsPrimeOver IsFrobenius IsUnramifiedAt IsWeilInteger)
open Basic

namespace UnramifiedPlacesAwayFromEll
variable {F : Type} [Field F] [NumberField F] {ℓ ℓ₁ r d w : ℕ} [Fact ℓ.Prime] [Fact ℓ₁.Prime] {v : HeightOneSpectrum (𝓞 F)}
  {τ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {ρ : Rep F ℓ r} {U : Rep F ℓ d} {g : Gal(AlgebraicClosure F/F)}

omit [NumberField F] in
theorem constituent (c : ρ.Series) (i) : (c.factor i).IsConstituent ρ := ⟨c.irreducible i, _, (c.quotient i).imp fun _ => And.left⟩

theorem weil_of_exp {Φ N : Matrix (Fin d) (Fin d) (PadicAlgCl ℓ)} {q : ℕ} (span : ⨆ i : ℤ, FontaineMazurTheory.weightSpace Φ q (w + i) = ⊤) (nil : IsNilpotent N)
    (exp : IsNilpotent.exp N = 1) (bij : ∀ i : ℕ, Set.BijOn (N ^ i).mulVec (FontaineMazurTheory.weightSpace Φ q (w + i)) (FontaineMazurTheory.weightSpace Φ q (w + -i))) {z}
    (root : Φ.charpoly.IsRoot z) : IsWeilInteger q w z := by
  obtain ⟨ι⟩ := Etale.nonempty_embedding ℓ
  obtain rfl : N = 0 := ext_iff_mulVec.2 fun y => ((Factor.exp_mulVec_eq_iff nil).1 (by rw [exp, one_mulVec])).trans (zero_mulVec y).symm
  have i (α) := WeightMonodromyEveryPrime.Arith.isIntegral_of_span (α := α) span
  simp only [WeightMonodromyEveryPrime.Arith.weightSpace_eq ι i, ← sub_eq_add_neg] at span bij
  refine ⟨i z root, fun y hy => ?_⟩
  obtain ⟨e, rfl⟩ := (WeightMonodromyEveryPrime.Arith.mem_aroots_iff ι (i z root).tower_top).1 hy
  have := WeightMonodromyEveryPrime.norm_of_zero (w := w) ⟨span, bij⟩ root e
  rw [← Variety.sq_rpow, Int.cast_natCast] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 this

theorem weil_constituent (ar : St_arithmetic) (int : ρ.IsIntegral) (con : U.IsConstituent ρ) (wt : ρ.HasWeight U w) (away : ¬ LiesOver v ℓ)
    (un : IsUnramifiedAt U.toHom v) (frob : IsFrobenius v g) {z} (root : (U.mat g).charpoly.IsRoot z) : IsWeilInteger (IntegralRep.norm v) w z := by
  obtain ⟨E, _, _, j, S, P, a, b, c⟩ := ar F ℓ r d ρ U w int con wt
  obtain ⟨𝔓, o, acts⟩ := frob
  obtain ⟨span, N, nil, ⟨u, hu, exp⟩, -, bij⟩ := FontaineMazurTheory.weightMonodromyForPureRepresentations F E ℓ j w d (dual U.toHom.toMonoidHom) S P
    (continuous_dual U.toHom.continuous) a b c v 𝔓 g away (isPrimeOver_iff.1 o).1 o.2 acts
  refine weil_of_exp span nil (exp.symm.trans (congrArg Units.val (dual_eq_one (τ := U.toHom.toMonoidHom) (un 𝔓 o u hu)))) bij ?_
  rw [charpoly_dual_inv]
  exact root

theorem exists_factor (ss : SemisimplificationExists) (un : IsUnramifiedAt U.toHom v) {z} (root : (U.mat g).charpoly.IsRoot z) :
    ∃ (e : ℕ) (T : Rep F ℓ e), T.IsConstituent U ∧ IsUnramifiedAt T.toHom v ∧ (T.mat g).charpoly.IsRoot z := by
  obtain ⟨c⟩ := (IntegralRep.main F ℓ).basics.series U
  obtain ⟨_, -, -, e, -⟩ := ss F ℓ d U c
  rw [e, isRoot_prod] at root
  obtain ⟨i, -, root⟩ := root
  exact ⟨_, _, constituent c i, fun 𝔓 a s b => IntegralRep.AdicJordanHolder.factor_eq_one c s (un 𝔓 a s b) i, root⟩

theorem weil (ss : SemisimplificationExists) (ar : St_arithmetic) (int : ρ.IsIntegral) (p : U.IsPiece ρ w) (away : ¬ LiesOver v ℓ)
    (un : IsUnramifiedAt U.toHom v) (frob : IsFrobenius v g) {z} (root : (U.mat g).charpoly.IsRoot z) : IsWeilInteger (IntegralRep.norm v) w z := by
  obtain ⟨e, T, a, b, c⟩ := exists_factor ss un root
  exact weil_constituent ar int (p e T a).1 (p e T a).2 away b frob c

theorem exists_integer {p : (PadicAlgCl ℓ)[X]} {Q : ℂ[X]} (monic : p.Monic) (int : ∀ z, p.IsRoot z → IsIntegral ℤ z)
    (h : ∀ ι : PadicAlgCl ℓ ≃+* ℂ, p.map ι.toRingHom = Q) : ∃ P : ℤ[X], p = P.map (Int.castRingHom _) := by
  obtain ⟨ι⟩ := Etale.nonempty_ringEquiv ℓ
  have mem : p ∈ lifts (algebraMap (integralClosure ℤ (PadicAlgCl ℓ)) (PadicAlgCl ℓ)) := by
    rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic monic]
    exact multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun z hz => ⟨X - C ⟨z, int z (isRoot_of_mem_roots hz)⟩, by simp⟩)
  refine ((mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n => ?_)).imp fun _ => Eq.symm
  obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).1 mem n
  obtain ⟨a, e⟩ := Etale.rational_of_fixed (z := ι (p.coeff n)) fun γ => by
    simpa using congrArg (·.coeff n) ((h (ι.trans γ)).trans (h ι).symm)
  replace e : algebraMap ℚ _ a = p.coeff n := ι.injective ((map_ratCast ι a).trans e.symm)
  have k : IsIntegral ℤ (p.coeff n) := hy ▸ y.2
  rw [← e, isIntegral_algebraMap_iff] at k
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral k
  exact ⟨z, .trans (by simp) e⟩

variable (τ) in
def Has (ι : PadicAlgCl ℓ ≃+* ℂ) (S : Set (HeightOneSpectrum (𝓞 F))) (Q : HeightOneSpectrum (𝓞 F) → ℂ[X]) : Prop :=
  ∀ v, ¬ LiesOver v ℓ → ∀ 𝔓, IsPrimeOver 𝔓 v → (v ∉ S ↔ ∀ g, IntegralRep.InInertiaOf 𝔓 g → τ g = 1) ∧
    (v ∉ S → ∀ g, IntegralRep.IsFrobeniusOf 𝔓 v g → (τ g⁻¹).val.charpoly.map ι.toRingHom = Q v)

theorem has {k : Fld} [NumberField k] {σ : k ≃+* F} {θ} (t : Field.IsChart σ θ) {c : Qb ≃ₐ[k] AlgebraicClosure k} {𝒮 : CompatibleSystem k r} {ι R}
    (m : 𝒮.IsMember c ι R) (i : ReciprocityAllWeights.GaloisAwayFromEll.Isomorphic R ((τ.comp θ.toMonoidHom).comp c.autCongr.symm.toMonoidHom)) :
    Has τ ι {v | plE σ v ∈ 𝒮.S} fun v => 𝒮.P (plE σ v) := fun v away 𝔓 o => by
  have G := Field.st_galois F k σ
  obtain ⟨T, i⟩ := i
  replace i (s) : τ (θ s) = T * R (c.autCongr s) * T⁻¹ := (congrArg (fun x => τ (θ x)) (c.autCongr.symm_apply_apply s)).symm.trans (i _)
  obtain ⟨𝔔, max, lies, acts⟩ := (G.2.2.2.2 θ t).2.1 v 𝔓 (isPrimeOver_iff.1 o).1 o.2
  obtain ⟨a, b⟩ := m.away _ (mt ((G.1 v).2 ℓ).1 away) 𝔔 max lies
  refine ⟨a.trans (θ.surjective.forall.trans (forall_congr' fun s => imp_congr ?_ ?_)).symm, fun out => θ.surjective.forall.2 fun s f => ?_⟩
  · have e := acts s 1
    simp only [pow_one] at e
    exact e
  · rw [i, conj_eq_one_iff]
  · rw [← map_inv, i, Units.val_mul, Units.val_mul, charpoly_mul_comm, T.inv_mul_cancel_left]
    exact b out s ((G.1 v).1 ▸ (acts s _).1 f)

theorem system (geo : Geometric τ) (ss : IsSemisimple τ) (h : ∀ᶠ v in cofinite, ∃ P, Etale.HasPolynomial τ v P) : ∃ S Q, (∀ ι, Has τ ι S Q) ∧
    ∀ (ℓ₁ : ℕ) [Fact ℓ₁.Prime] (ι₁), ∃ τ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁), Geometric τ₁ ∧ IsSemisimple τ₁ ∧ Has τ₁ ι₁ S Q := by
  have G := Field.st_galois
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F Field.inputs
  obtain ⟨θ, t⟩ := (G F k σ).2.2.2.1
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨ι₀⟩ := Etale.nonempty_ringEquiv ℓ
  replace geo := (Field.geometric_iff G t c).1 geo
  replace ss := (Model.semisimple_iff c.autCongr.symm _).1.2 ((Model.semisimple_iff θ τ).1.2 ss)
  obtain ⟨𝒮, m, -, all⟩ := compatibleSystems k c ℓ ι₀ r _ geo ss
  refine ⟨_, _, fun ι => (all ℓ ι).elim fun R a => has t a.1 ((a.2.2 _ geo.1 ss).1 ?_), fun ℓ₁ _ ι₁ => ?_⟩
  · filter_upwards [m.polynomials, (Model.eventually_equiv (plE σ) fun v => ∃ P, Etale.HasPolynomial (τ.comp θ.toMonoidHom) v P).1
      (h.mono fun v => Exists.imp fun P => ((((G F k σ).2.2.2.2 θ t).2.2 ℓ r τ).2.2.2.1 v P).1)] with v a ⟨P, b⟩ 𝔓 max lies s f
    rw [← a 𝔓 max lies s f, (b.autCongr c 𝔓 max lies).2 s f, Variety.map_int, Variety.map_int]
  · obtain ⟨R, a, -⟩ := all ℓ₁ ι₁
    obtain ⟨τ₁, rfl⟩ : ∃ τ₁ : Gal(AlgebraicClosure F/F) →* _, R = (τ₁.comp θ.toMonoidHom).comp c.autCongr.symm.toMonoidHom :=
      ⟨R.comp (c.autCongr.symm.trans θ).symm.toMonoidHom, MonoidHom.ext fun s => congrArg R ((c.autCongr.symm.trans θ).symm_apply_apply s).symm⟩
    exact ⟨τ₁, (Field.geometric_iff G t c).2 a.geometric, (Model.semisimple_iff θ τ₁).1.1 ((Model.semisimple_iff c.autCongr.symm _).1.1 a.semisimple),
      has t a ⟨1, fun _ => by simp⟩⟩

variable {P : HeightOneSpectrum (𝓞 F) → ℤ[X]} {ρ₁ : Rep F ℓ₁ r}

theorem charpoly_eq (h : ∀ᶠ v in cofinite, ρ.localPolynomial v = (P v).map (Int.castRingHom _)) :
    ∀ᶠ v in cofinite, ∀ g, IsFrobenius v g → (ρ.mat g).charpoly = (P v).map (Int.castRingHom _) :=
  (h.and ρ.unramified).mono fun _ a _ f => (IntegralRep.FrobeniusElements.localPolynomial_eq ρ a.2 f).symm.trans a.1

theorem eigenvalues (h : ∀ᶠ v in cofinite, ρ.localPolynomial v = (P v).map (Int.castRingHom _)) (ι) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, Eigenvalues ι ρ.toHom.toMonoidHom v.asIdeal (((P v).aroots ℂ).map (·⁻¹)) :=
  (charpoly_eq h).mono fun v a 𝔓 max lies s f => by
    rw [← charpoly_dual, DualFunctionalEquation.roots_dual, ← Etale.roots_map ι.toRingHom, ← a s ⟨𝔓, ⟨max.isPrime, lies⟩, f⟩]
    rfl

theorem exponent (h : ∀ᶠ v in cofinite, ρ.localPolynomial v = (P v).map (Int.castRingHom _))
    (h₁ : ∀ᶠ v in cofinite, ρ₁.localPolynomial v = (P v).map (Int.castRingHom _)) {t} : ρ.HasExponent t → ρ₁.HasExponent t := Exists.imp fun C e => by
  refine IntegralRep.BPlaces.densityOne_mono ?_
    (IntegralRep.BPlaces.densityOne_inter e (IntegralRep.BPlaces.densityOne_cofinite (mem_cofinite.1 ((charpoly_eq h).and (charpoly_eq h₁)))))
  refine fun v ⟨a, b, b₁⟩ s f => (a s f).imp fun n => And.imp_left fun y => ?_
  rw [trace_eq_neg_charpoly_nextCoeff, b s f, nextCoeff_map (RingHom.injective_int _), ← map_neg] at y
  rw [trace_eq_neg_charpoly_nextCoeff, b₁ s f, nextCoeff_map (RingHom.injective_int _), ← map_neg]
  exact congrArg Int.cast (Int.cast_injective y)

end UnramifiedPlacesAwayFromEll
open UnramifiedPlacesAwayFromEll

theorem st_unramified : St_unramified := fun ss ar piece F _ _ ℓ r _ ρ int => by
  have M := IntegralRep.main F ℓ
  obtain ⟨c⟩ := M.basics.series ρ
  obtain ⟨wt, pure⟩ := M.purity r ρ int c
  obtain ⟨U, s, char, -, one, geo⟩ := ss F ℓ r ρ c
  replace char (g) : (dual U.toHom.toMonoidHom g⁻¹).val.charpoly = (ρ.mat g).charpoly := (charpoly_dual_inv _ g).trans (char g)
  replace one (g) (h : ρ.toHom g = 1) : dual U.toHom.toMonoidHom g = 1 := dual_eq_one (one g h)
  obtain ⟨S, Q, own, all⟩ := system (geometric_dual (geo fun i => ((piece F ℓ r _ ρ _ int).1 (constituent c i)).elim fun w p =>
    (((piece F ℓ r _ ρ _ int).2 w p).2 (.inl (isSemisimple_of_isIrreducible (c.irreducible i)))).1)) (Dict.isSemisimple_dual s) (by
      filter_upwards [ρ.unramified, eventually_cofinite.2 (M.basics.good ρ)] with v un good
      exact (pure.integral v good).imp fun P h 𝔓 max lies => ⟨fun g i => one g (un 𝔓 ⟨max.isPrime, lies⟩ g i),
        fun g f => (char g).trans (h g ⟨𝔓, ⟨max.isPrime, lies⟩, f⟩)⟩)
  have key (v) (away : ¬ LiesOver v ℓ) (un : IsUnramifiedAt ρ.toHom v) (ι : PadicAlgCl ℓ ≃+* ℂ) : v ∉ S ∧ (ρ.localPolynomial v).map ι.toRingHom = Q v := by
    obtain ⟨g, 𝔓, o, f⟩ := M.basics.frobenius v
    obtain ⟨a, b⟩ := own ι v away 𝔓 o
    have out := a.2 fun s i => one s (un 𝔓 o s i)
    exact ⟨out, by rw [M.basics.unramified ρ v g un ⟨𝔓, o, f⟩, ← char, b out g f]⟩
  have lift (v) (away : ¬ LiesOver v ℓ) (un : IsUnramifiedAt ρ.toHom v) : ∃ P : ℤ[X], ρ.localPolynomial v = P.map (Int.castRingHom _) := by
    obtain ⟨g, f⟩ := M.basics.frobenius v
    have e := M.basics.unramified ρ v g un f
    refine exists_integer (e ▸ charpoly_monic _) (fun z root => ?_) fun ι => (key v away un ι).2
    obtain ⟨d, T, a, b, root⟩ := exists_factor ss un (e ▸ root)
    obtain ⟨w, p⟩ := (piece F ℓ r d ρ T int).1 a
    exact (weil ss ar int p away b f root).1
  choose! P hP using lift
  refine ⟨P, hP, fun d T w p v away un z root => ?_, fun ℓ₁ _ => ?_⟩
  · obtain ⟨g, f⟩ := M.basics.frobenius v
    exact weil ss ar int p away un f (M.basics.unramified T v g un f ▸ isRoot_of_mem_roots root)
  obtain ⟨ι⟩ := Etale.nonempty_ringEquiv ℓ
  obtain ⟨ι₁⟩ := Etale.nonempty_ringEquiv ℓ₁
  obtain ⟨τ, geo₁, s₁, h⟩ := all ℓ₁ ι₁
  have most := (PureGeometricRepresentations.eventually_away F ℓ).and ((PureGeometricRepresentations.eventually_away F ℓ₁).and ρ.unramified)
  have un₁ (v) (away away₁ un) : IsUnramifiedAt (dual τ) v := fun 𝔓 o g i => dual_eq_one ((h v away₁ 𝔓 o).1.1 (key v away un ι).1 g i)
  let ρ₁ : Rep F ℓ₁ r := ⟨⟨dual τ, continuous_dual geo₁.1⟩, most.mono fun v a => un₁ v a.1 a.2.1 a.2.2⟩
  have pol (v) (away : ¬ LiesOver v ℓ) (away₁ : ¬ LiesOver v ℓ₁) (un : IsUnramifiedAt ρ.toHom v) : ρ₁.localPolynomial v = (P v).map (Int.castRingHom _) := by
    obtain ⟨g, 𝔓, o, f⟩ := M.basics.frobenius v
    obtain ⟨out, e⟩ := key v away un ι
    refine map_injective ι₁.toRingHom ι₁.injective ?_
    rw [IntegralRep.FrobeniusElements.localPolynomial_eq ρ₁ (un₁ v away away₁ un) ⟨𝔓, o, f⟩, Variety.map_int, ← Variety.map_int ι, ← hP v away un, e,
      ← (h v away₁ 𝔓 o).2 out g f, ← charpoly_dual τ g]
    rfl
  have x := most.mono fun v a => hP v a.1 a.2.2
  have y := most.mono fun v a => pol v a.1 a.2.1 a.2.2
  exact ⟨ρ₁, geometric_dual geo₁, Dict.isSemisimple_dual s₁, fun j j₁ => ((eigenvalues x j).and (eigenvalues y j₁)).mono fun v a => ⟨_, a⟩,
    fun t => ⟨exponent y x, exponent x y⟩, fun v a b c => ⟨un₁ v a b c, pol v a b c⟩⟩

end MainClauses.ArithmeticGeometry.Purity
