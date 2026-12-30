import Gln.Results.Clauses.EtaleCohomology.Automorphy.CommonIsobaricSum
import Gln.Results.Clauses.EtaleCohomology.Automorphy.HasseWeil
import Gln.Results.Clauses.LFunctions.SerreFactors.EulerFactorsAwayFromEll
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Statement
import Gln.Results.Clauses.LFunctions.Poles.Statement

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry Matrix Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Etale

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {X : Scheme.{0}} {d : ℕ} {f : X ⟶ Spec (.of k)} {b : ℕ → ℕ}
  {P : ℕ → HeightOneSpectrum (𝓞 k) → Polynomial ℤ} {ℓ i r : ℕ} [prime : Fact ℓ.Prime] {ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem IsWeilSystem.matches_iff (h : IsWeilSystem d f b P) (coh : IsCohomology f i ρ) (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k)
    (σ : PadicAlgCl ℓ ≃+* ℂ) (A : AutomorphicTensorProduct.Isob k) : Matches σ (ρ.comp c.autCongr.symm.toMonoidHom) A ↔
      ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, (∀ π ∈ A, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α) ∧ (P i v).aroots ℂ = AutomorphicTensorProduct.satI A v := by
  refine eventually_congr ?_
  filter_upwards [h.good, GoodReductionPurity.eventually_away k prime.out.ne_zero] with v good away
  have has := ((h.independent ℓ i r ρ coh).2.2 v good away).autCongr c
  refine and_congr_right fun _ => ⟨fun e => ?_, fun e 𝔓 max lies g frob => ?_⟩
  · obtain ⟨𝔓, g, max, lies, frob⟩ := exists_frobenius (AlgebraicClosure k) v
    rw [← e 𝔓 max lies g frob, (has 𝔓 max lies).2 g frob, roots_map]
  · rw [(has 𝔓 max lies).2 g frob, roots_map, e]

omit [NumberField k] in
theorem isIrreducible_comp (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) : IsIrreducible (ρ.comp c.autCongr.symm.toMonoidHom) ↔ IsIrreducible ρ := by
  refine and_congr_right fun _ => forall_congr' fun W => imp_congr_left ⟨fun hW g => ?_, fun hW g => hW _⟩
  have := hW (c.autCongr g)
  rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this

theorem independenceAtEveryPlace_of (etale : EtaleCohomology) (pole : PolesOfGaloisRepresentations) (rec : ReciprocityAllWeights.GaloisAwayFromEll.Reciprocity) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists)
    (root : LocalLanglandsTheory.RootNumber) : IndependenceAtEveryPlace := by
  intro k _ X f d hf i
  have := isGalois k
  have par := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1
  obtain ⟨b, P, h⟩ := weilConjectures k X f d hf
  obtain ⟨c₀⟩ := nonempty_equiv k
  obtain ⟨σ₀⟩ := nonempty_ringEquiv 2
  obtain ⟨ρ₀, coh₀⟩ := h.cohomology 2 i
  obtain ⟨g₀, ⟨⟨A, alg, sat₀, exact₀, -⟩, -⟩, -⟩ := (etale k c₀ X f d hf 2 σ₀ i).2 _ ρ₀ coh₀
  obtain ⟨D, -, -, factors₀, done⟩ := Factor.exists_factors Factor.away Factor.involution Factor.embeddings S root exact₀
  obtain ⟨m, poles₀, -, -, -, complete⟩ := (pole k 2 σ₀ _ _ A g₀.continuous alg sat₀).2 i
  obtain ⟨C, η, Λ, completes, zeros⟩ := complete (Factor.unit exact₀)
  choose V₀ hV₀ using fun v => (exact₀.finite v).1
  choose U hU using fun v => (par.fss (WeilDeligneTheory.ptV k v) _ ((V₀ v).map σ₀.toRingHom)).1
  have parameter (v) : (U v).IsFrobeniusSemisimple ∧ (U v).par = LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) A :=
    ((par.fss (WeilDeligneTheory.ptV k v) _ _).2 _ (hU v)).imp_right fun e => e.trans ((exact₀.finite v).2 _ (hV₀ v))
  have each (ℓ : ℕ) [Fact ℓ.Prime] (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ)
      (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin (b i)) (PadicAlgCl ℓ)) (coh : IsCohomology f i ρ) : IsRealization i A U D m c σ ρ := by
    have sat := (h.matches_iff coh c σ A).2 ((h.matches_iff coh₀ c₀ σ₀ A).1 sat₀)
    obtain ⟨g, ⟨⟨A', -, -, exact, one⟩, ⟨D', factors, -⟩, -⟩, -⟩ := (etale k c X f d hf ℓ σ i).2 _ ρ coh
    obtain rfl := one A (.inl sat)
    obtain rfl := factors_eq exact₀ exact (factors₀ 2 σ₀ ρ₀ exact₀) factors
    obtain ⟨m', poles', -, -, tate, -⟩ := (pole k ℓ σ _ _ A g.continuous alg sat).2 i
    obtain rfl : m = m' := Multiset.replicate_left_injective _ (poles₀.symm.trans poles')
    refine ⟨sat, exact, (card_eq_one_iff rec c g alg sat).trans (isIrreducible_comp c), fun v V hV => ?_, factors, tate i rfl⟩
    refine ⟨(par.fss (WeilDeligneTheory.ptV k v) _ _).1, fun V' fss => ?_⟩
    obtain ⟨a, e⟩ := (par.fss (WeilDeligneTheory.ptV k v) _ _).2 _ fss
    exact (par.inj (WeilDeligneTheory.ptV k v) _ _ _).2 a (parameter v).1 ((e.trans ((exact.finite v).2 V hV)).trans (parameter v).2.symm)
  refine ⟨b i, A, U, D, m, ⟨alg, parameter, fun v => ?_, fun v => ?_, C, η, _, done _ C η Λ completes zeros⟩, ⟨c₀⟩,
    fun ℓ _ => ⟨nonempty_ringEquiv ℓ, h.cohomology ℓ i, fun r ρ coh => (h.independent ℓ i r ρ coh).1, each ℓ⟩⟩
  · have iso (γ : ℂ ≃+* ℂ) : ((U v).map γ.toRingHom).Iso (U v) :=
      ((each 2 c₀ (σ₀.trans γ) ρ₀ coh₀).weilDeligne v _ (hV₀ v)).2 _ (isFrobeniusSemisimplification_map (x := WeilDeligneTheory.ptV k v) (hU v) γ.toRingHom)
    exact ⟨iso, fun g => rational_of_fixed fun γ =>
      (AddMonoidHom.map_trace γ.toRingHom _).trans (trace_eq_of_iso (x := WeilDeligneTheory.ptV k v) (iso γ) g)⟩
  · obtain ⟨ℓ, prime, away⟩ := exists_away v
    have : Fact ℓ.Prime := ⟨prime⟩
    obtain ⟨σ⟩ := nonempty_ringEquiv ℓ
    obtain ⟨ρ, coh⟩ := h.cohomology ℓ i
    obtain ⟨𝔓, g, max, lies, frob⟩ := exists_frobenius CharactersWithLocalConditions.Qb v
    obtain ⟨Q, hQ, eq⟩ := (each ℓ c₀ σ ρ coh).factors.away v away
    obtain ⟨Q₀, e⟩ := exists_rational (Z := (Q.map σ.toRingHom).roots) (q := Ideal.absNorm v.asIdeal)
      (NumberField.HeightOneSpectrum.one_lt_absNorm v) fun γ s => by
        obtain ⟨Q', hQ', eq'⟩ := (each ℓ c₀ (σ.trans γ) ρ coh).factors.away v away
        obtain ⟨_, a⟩ := hQ 𝔓 max lies g frob
        obtain ⟨_, a'⟩ := hQ' 𝔓 max lies g frob
        obtain rfl : Q = Q' := a.symm.trans a'
        rw [← ReciprocityAllWeights.GaloisConjugates.roots_trans, ← eq, ← eq']
    exact ⟨Q₀, fun s => (eq s).trans (e _)⟩

end MainClauses.ArithmeticGeometry.Etale
