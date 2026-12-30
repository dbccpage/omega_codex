import Gln.Results.Clauses.Motives.Projectors.Statement
import Gln.Results.Clauses.Motives.Projectors.Steps
import Gln.Results.Clauses.EtaleCohomology.Automorphy.WeilDeligneIndependence
import Gln.Results.Clauses.LFunctions.Varieties.SignAndGrowth
import Gln.Results.Clauses.LFunctions.Varieties.EulerFactors
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.WeightMonodromy
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Statement

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Polynomial Filter

namespace MainClauses.ArithmeticGeometry.Projector

open Etale

section

variable {E : Type} [Field E] [NumberField E] {τ : E →+* ℂ}

theorem mem_of_fixed {z : ℂ} (h : ∀ γ : ℂ ≃+* ℂ, (∀ a, γ (τ a) = τ a) → γ z = z) : ∃ a, z = τ a := by
  have : FiniteDimensional ℚ τ.toRatAlgHom.fieldRange := τ.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  obtain ⟨a, e⟩ := ReciprocityAllWeights.GaloisConjugates.mem_of_fixed ReciprocityAllWeights.GaloisConjugates.extension τ.toRatAlgHom.fieldRange fun γ k => h γ fun a => k _ ⟨a, rfl⟩
  exact ⟨a, e.symm⟩

theorem exists_euler {Z : Multiset ℂ} {q : ℕ} (one : 1 < q) (h : ∀ γ : ℂ ≃+* ℂ, (∀ a, γ (τ a) = τ a) → ∀ s : ℂ,
    ((Z.map γ).map fun α => 1 - α * (q : ℂ) ^ (-s)).prod = (Z.map fun α => 1 - α * (q : ℂ) ^ (-s)).prod) :
    ∃ Q : E[X], ∀ t : ℂ, (Z.map fun α => 1 - α * t).prod = Q.eval₂ τ t := by
  have fixed (γ : ℂ ≃+* ℂ) (k : ∀ a, γ (τ a) = τ a) : (eulerPolynomial Z).map γ.toRingHom = eulerPolynomial Z := by
    rw [map_eulerPolynomial]
    refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((q ^ n : ℕ) : ℂ))
      (Nat.cast_injective.comp (Nat.pow_right_injective one)) fun n => ?_)
    have := h γ k (-n)
    rw [neg_neg, Complex.cpow_natCast, ← Nat.cast_pow] at this
    exact (eval_eulerPolynomial _ _).trans (this.trans (eval_eulerPolynomial _ _).symm)
  have mem : eulerPolynomial Z ∈ Polynomial.lifts τ := by
    refine (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ?_
    obtain ⟨a, e⟩ := mem_of_fixed (τ := τ) (z := (eulerPolynomial Z).coeff n) fun γ k =>
      (Polynomial.coeff_map γ.toRingHom n).symm.trans (congrArg (Polynomial.coeff · n) (fixed γ k))
    exact ⟨a, e.symm⟩
  obtain ⟨Q, hQ⟩ := (Polynomial.mem_lifts _).1 mem
  exact ⟨Q, fun t => by rw [← eval_eulerPolynomial, ← hQ, eval_map]⟩

theorem exists_ringEquiv {ℓ : ℕ} [Fact ℓ.Prime] (j : E →+* PadicAlgCl ℓ) (τ : E →+* ℂ) : ∃ σ : PadicAlgCl ℓ ≃+* ℂ, ∀ a, σ (j a) = τ a := by
  have : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨σ⟩ := nonempty_ringEquiv ℓ
  obtain ⟨γ, e⟩ := ReciprocityAllWeights.GaloisConjugates.extension E (σ.toRingHom.comp j) τ
  exact ⟨σ.trans γ, e⟩

end

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {ℓ n : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)}
  {Q : HeightOneSpectrum (𝓞 k) → ℂ[X]} {A : AutomorphicTensorProduct.Isob k} {w : ℤ}

variable (σ R Q) in
def Has : Prop := ∀ᶠ v in cofinite, ∀ g, IsFrobenius v g → (R g⁻¹).val.charpoly.map σ.toRingHom = Q v

theorem exists_isFrobenius (v : HeightOneSpectrum (𝓞 k)) : ∃ g, IsFrobenius v g := by
  have := isGalois k
  obtain ⟨𝔓, g, h⟩ := exists_frobenius CharactersWithLocalConditions.Qb v
  exact ⟨g, 𝔓, h⟩

theorem matches_iff (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) : Matches σ (R.comp c.autCongr.symm.toMonoidHom) A ↔
    (∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∀ π ∈ A, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α) ∧ Has σ R fun v => ((AutomorphicTensorProduct.satI A v).map (X - C ·)).prod := by
  refine Iff.trans ?_ eventually_and
  refine eventually_congr (.of_forall fun v => and_congr_right fun _ => ?_)
  constructor
  · rintro e g ⟨𝔔, max', lies', acts'⟩
    obtain ⟨𝔓, max, lies, -, acts⟩ := Variety.exists_prime (𝔭 := v.asIdeal) c.symm max' lies'
    have eq := e 𝔓 max lies _ (acts g _ acts')
    rw [← map_inv, show (R.comp c.autCongr.symm.toMonoidHom) (c.symm.autCongr.symm g⁻¹) = R g⁻¹ from
      congrArg R (c.autCongr.symm_apply_apply g⁻¹)] at eq
    beta_reduce
    rw [← eq]
    exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq ((Matrix.charpoly_monic _).map _) IsAlgClosed.card_roots_eq_natDegree).symm
  · intro e 𝔔 max' lies' g acts'
    obtain ⟨𝔓, max, lies, -, acts⟩ := Variety.exists_prime (𝔭 := v.asIdeal) c max' lies'
    have eq := e _ ⟨𝔓, max, lies, acts g _ acts'⟩
    rw [← map_inv] at eq
    exact (congrArg roots eq).trans (roots_multiset_prod_X_sub_C _)

theorem Has.congr {ℓ' n' : ℕ} [Fact ℓ'.Prime] {σ' : PadicAlgCl ℓ' ≃+* ℂ} {R' : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n') (PadicAlgCl ℓ')} {Q'}
    (h : Has σ R Q) (h' : Has σ R Q') (a : Has σ' R' Q) : Has σ' R' Q' := by
  filter_upwards [h, h', a] with v h h' a g frob
  rw [a g frob, ← h g frob, h' g frob]

theorem Has.isPure (h : Has σ R Q) (pure : ∀ᶠ v in cofinite, ∀ α ∈ (Q v).roots, ‖α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ w) : IsPure σ R w := by
  have := infinite_places k
  refine Eventually.frequently ?_
  filter_upwards [h, pure] with v h pure 𝔓 max lies g acts α root
  refine pure _ ?_
  rw [← h g ⟨𝔓, max, lies, acts⟩]
  exact (mem_roots ((Matrix.charpoly_monic _).map _).ne_zero).2 (root.map (f := σ.toRingHom))

variable {E : Type} [Field E] {τ : E →+* ℂ} {P : HeightOneSpectrum (𝓞 k) → E[X]}

theorem Has.trans (h : Has σ R fun v => (P v).map τ) {γ : ℂ ≃+* ℂ} (fix : ∀ a, γ (τ a) = τ a) : Has (σ.trans γ) R fun v => (P v).map τ := by
  filter_upwards [h] with v h g frob
  have := congrArg (Polynomial.map γ.toRingHom) (h g frob)
  rwa [Polynomial.map_map, Polynomial.map_map, show γ.toRingHom.comp τ = τ from RingHom.ext fix] at this

structure Inputs : Prop where
  pure : PureMotives
  poles : Poles
  reciprocity : ReciprocityAllWeights.GaloisAwayFromEll.Reciprocity
  isobaric : IsobaricReciprocity
  scholze : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists
  root : LocalLanglandsTheory.RootNumber
  artin : ArtinConductor
  monodromy : PureWeilDeligne

theorem exists_lFunction [NumberField E] (I : Inputs) (c₀ : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (g₀ : IsGeometric (R.comp c₀.autCongr.symm.toMonoidHom))
    (has₀ : Has σ R fun v => (P v).map τ) (size : ∀ᶠ v in cofinite, ∀ α ∈ ((P v).map τ).roots, ‖α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ w) :
    ∃ A U D t, IsLFunction (n := n) τ w A U D t ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ)
      (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)), IsGeometric (R.comp c.autCongr.symm.toMonoidHom) → (Has σ R fun v => (P v).map τ) →
      IsGaloisSide w A U D t c σ R := by
  have par := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1
  have pole := I.poles.2.2.2.2
  obtain ⟨A, alg, sat₀, exact₀, -⟩ := (I.pure.2.2.2.1 k c₀ ℓ σ n R w g₀ (has₀.isPure size)).form
  obtain ⟨unr, pol₀⟩ := (matches_iff c₀).1 sat₀
  obtain ⟨D, linv, eps, factors, done⟩ := Factor.exists_factors Factor.away Factor.involution Factor.embeddings I.scholze I.root exact₀
  obtain ⟨t, poles₀, -, -, -, complete⟩ := (pole k ℓ σ _ _ A g₀.continuous alg sat₀).2 w
  obtain ⟨C, η, Λ, completes, zeros⟩ := complete (Factor.unit exact₀)
  replace done := done _ C η Λ completes zeros
  choose V₀ hV₀ using fun v => (exact₀.finite v).1
  choose U hU using fun v => (par.fss (WeilDeligneTheory.ptV k v) _ ((V₀ v).map σ.toRingHom)).1
  have parameter (v) : (U v).IsFrobeniusSemisimple ∧ (U v).par = LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) A :=
    ((par.fss (WeilDeligneTheory.ptV k v) _ _).2 _ (hU v)).imp_right fun e => e.trans ((exact₀.finite v).2 _ (hV₀ v))
  have each (ℓ : ℕ) [Fact ℓ.Prime] (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ))
      (g : IsGeometric (R.comp c.autCongr.symm.toMonoidHom)) (has : Has σ R fun v => (P v).map τ) : IsGaloisSide w A U D t c σ R := by
    have sat := (matches_iff c).2 ⟨unr, has₀.congr pol₀ has⟩
    have aut := I.pure.2.2.2.1 k c ℓ σ n R w g (has.isPure size)
    obtain ⟨A', -, -, exact, one⟩ := aut.form
    obtain rfl := one A (.inl sat)
    obtain ⟨t', poles', odd, even, -⟩ := (pole k ℓ σ _ _ A g.continuous alg sat).2 w
    obtain rfl : t = t' := Multiset.replicate_left_injective _ (poles₀.symm.trans poles')
    refine ⟨g, aut, sat, exact, (card_eq_one_iff I.reciprocity c g alg sat).trans (isIrreducible_comp c), fun v V hV => ?_,
      fun v => (I.monodromy k c ℓ σ n R w g (has.isPure size) v).2, factors ℓ σ R exact, ⟨odd, even⟩,
      fun C η Λ => I.artin k ℓ σ n R D w _ C η Λ (factors ℓ σ R exact)⟩
    refine ⟨(par.fss (WeilDeligneTheory.ptV k v) _ _).1, fun V' fss => ?_⟩
    obtain ⟨a, e⟩ := (par.fss (WeilDeligneTheory.ptV k v) _ _).2 _ fss
    exact (par.inj (WeilDeligneTheory.ptV k v) _ _ _).2 a (parameter v).1 ((e.trans ((exact.finite v).2 V hV)).trans (parameter v).2.symm)
  refine ⟨A, U, D, t, ⟨alg, parameter, fun v => ?_, ⟨linv, eps⟩, fun v => ?_, ⟨C, η, _, done⟩,
    Variety.growth I.poles.2.1 I.scholze (Factor.unit exact₀) linv done⟩, each⟩
  · have iso (γ : ℂ ≃+* ℂ) (fix : ∀ a, γ (τ a) = τ a) : ((U v).map γ.toRingHom).Iso (U v) :=
      ((each ℓ c₀ (σ.trans γ) R g₀ (has₀.trans fix)).weilDeligne v _ (hV₀ v)).2 _ (isFrobeniusSemisimplification_map (x := WeilDeligneTheory.ptV k v) (hU v) γ.toRingHom)
    exact ⟨iso, fun g => mem_of_fixed fun γ fix =>
      (AddMonoidHom.map_trace γ.toRingHom _).trans (trace_eq_of_iso (x := WeilDeligneTheory.ptV k v) (iso γ fix) g)⟩
  · obtain ⟨ℓ₁, prime, away⟩ := exists_away v
    have : Fact ℓ₁.Prime := ⟨prime⟩
    obtain ⟨σ₁⟩ := nonempty_ringEquiv ℓ₁
    obtain ⟨ρ, g₁, -, sat₁⟩ : ∃ ρ : Gal(AlgebraicClosure k/k) →* GL (Fin n) (PadicAlgCl ℓ₁), IsGeometric ρ ∧ IsSemisimple ρ ∧ Matches σ₁ ρ A :=
      exact₀.rank ▸ (I.isobaric.2 k c₀ ℓ₁ σ₁).galois A alg
    obtain ⟨R₁, rfl⟩ : ∃ R₁ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ₁), ρ = R₁.comp c₀.autCongr.symm.toMonoidHom :=
      ⟨ρ.comp c₀.autCongr.toMonoidHom, MonoidHom.ext fun g => congrArg ρ (c₀.autCongr.apply_symm_apply g).symm⟩
    have has₁ := pol₀.congr has₀ ((matches_iff c₀).1 sat₁).2
    obtain ⟨g, 𝔓, max, lies, frob⟩ := exists_isFrobenius v
    obtain ⟨Q, hQ, eq⟩ := (each ℓ₁ c₀ σ₁ R₁ g₁ has₁).factors.away v away
    obtain ⟨Q₀, e⟩ := exists_euler (τ := τ) (Z := (Q.map σ₁.toRingHom).roots) (q := Ideal.absNorm v.asIdeal)
      (NumberField.HeightOneSpectrum.one_lt_absNorm v) fun γ fix s => by
        obtain ⟨Q', hQ', eq'⟩ := (each ℓ₁ c₀ (σ₁.trans γ) R₁ g₁ (has₁.trans fix)).factors.away v away
        obtain ⟨_, a⟩ := hQ 𝔓 max lies g frob
        obtain ⟨_, a'⟩ := hQ' 𝔓 max lies g frob
        obtain rfl : Q = Q' := a.symm.trans a'
        rw [← ReciprocityAllWeights.GaloisConjugates.roots_trans, ← eq, ← eq']
    exact ⟨Q₀, fun s => (eq s).trans (e _)⟩

end MainClauses.ArithmeticGeometry.Projector
