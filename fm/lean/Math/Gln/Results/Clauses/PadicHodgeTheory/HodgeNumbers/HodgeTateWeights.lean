import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.Steps
import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.SatakeFromPointCounts
import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.GammaFactor
import Gln.Results.Clauses.EtaleCohomology.Automorphy.WeilConjectures
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Statement
import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.Main

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter Finset ReciprocityAllWeights.EtaleCohomologyOfVarieties GeneralLinearForms.MainStatements₂
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Hodge

theorem nonempty_equiv (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (_ : IsAlgClosure K Ω) : Nonempty (Ω ≃ₐ[K] AlgebraicClosure K) :=
  ⟨IsAlgClosure.equiv K _ _⟩

theorem exists_lift {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (_ : IsAlgClosure K Ω) (τ : K →+* ℂ) : ∃ j : Ω →+* ℂ, ∀ x, j (algebraMap K Ω x) = τ x := by
  let _ := τ.toAlgebra
  let j : Ω →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨j.toRingHom, j.commutes⟩

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {X : Scheme.{0}}

theorem roots_eq (O : OverField k) {V : Variety k} {P : ℕ → Isobaric k} (aut : V.IsAutomorphic P) {f : X ⟶ Spec (.of k)} {b : ℕ → ℕ}
    {Q : ℕ → HeightOneSpectrum (𝓞 k) → Polynomial ℤ} (weil : Etale.IsWeilSystem V.d f b Q) {Y : Scheme.{0}} {n : ℕ} {e₀ : Y ⟶ Space (𝓞 k) n}
    (model : Etale.IsIntegralModel f e₀)
    (count : ∀ (K : Type) [Field K] (φ : 𝓞 k →+* K), Nat.card (Points (e₀ ≫ Space.π (𝓞 k) n) φ) = (V.points φ).ncard) {i : ℕ} (hi : i ≤ 2 * V.d) :
    ∀ᶠ v in cofinite, (Q i v).aroots ℂ = ((P i).roots v).map fun a => (SymplecticTransfer.qv v : ℂ) ^ (-(-((i : ℂ) / 2))) * a := by
  have all : ∀ᶠ v in cofinite, ∀ j ∈ range (2 * V.d + 1), ∀ z ∈ (P j).roots v, ‖z‖ = 1 :=
    (Filter.eventually_all_finset _).2 fun j _ => (eventually_roots O (P j)).mono fun _ h => h.2
  filter_upwards [all, aut.count, weil.good, weil.trace Y n e₀ model] with v unit left good right
  have one : 1 < √(Ideal.absNorm v.asIdeal : ℝ) := Real.lt_sqrt_of_sq_lt (by rw [one_pow]; exact LocalLanglandsTheory.Dict.one_lt_qv₄ v)
  have := eq_of_alternating (d := V.d) one (E := fun j => (Q j v).aroots ℂ)
    (A := fun j => ((P j).roots v).map fun a => ((√(Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) ^ j * a)
    (fun j _ z hz => by rw [weil.pure j v good z hz, GoodReductionPurity.sqrt_pow]) (fun j hj z hz => ?_) (fun m pos => ?_) hi
  · refine this.trans (Multiset.map_congr rfl fun a _ => ?_)
    rw [← Complex.ofReal_pow, GoodReductionPurity.sqrt_pow, Complex.ofReal_cpow (Nat.cast_nonneg _), neg_neg, SymplecticTransfer.qv]
    push_cast
    rfl
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, unit j (mem_range.2 (Nat.lt_succ_of_le hj)) a ha, mul_one, norm_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  · have := v.isMaximal
    let _ := Ideal.Quotient.field v.asIdeal
    have : Finite (𝓞 k ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
    obtain ⟨K, _, j, card⟩ := exists_extension (𝓞 k ⧸ v.asIdeal) pos
    have : Finite K := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ Nat.card_pos.ne')
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply] at card
    have ker : RingHom.ker (j.comp (Ideal.Quotient.mk v.asIdeal)) = v.asIdeal := by
      rw [RingHom.ker_comp_of_injective _ j.injective, Ideal.mk_ker]
    rw [← (right K _ m ker card).1, count, left K _ m ker card, alternating]
    refine sum_congr rfl fun j _ => ?_
    rw [Multiset.map_map, mul_assoc, powerSum, ← Multiset.sum_map_mul_left]
    simp only [Function.comp_apply, mul_pow, pow_mul, RamanujanSelberg.q]

theorem exists_embedding {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (τ : k →+* ℂ) :
    ∃ ε : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, σ.toRingHom.comp (ε.comp (algebraMap k CharactersWithLocalConditions.Qb)) = τ := by
  obtain ⟨j, h⟩ := exists_lift (Etale.isAlgClosure k) τ
  exact ⟨σ.symm.toRingHom.comp j, RingHom.ext fun x => (σ.apply_symm_apply _).trans (h x)⟩

theorem exists_equiv {ℓ : ℕ} [Fact ℓ.Prime] (σ₀ : PadicAlgCl ℓ ≃+* ℂ) (ε : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) (τ : k →+* ℂ) :
    ∃ σ : PadicAlgCl ℓ ≃+* ℂ, σ.toRingHom.comp (ε.comp (algebraMap k CharactersWithLocalConditions.Qb)) = τ := by
  have : Countable k := (Module.finBasis ℚ k).equivFun.injective.countable
  obtain ⟨γ, h⟩ := ReciprocityAllWeights.GaloisConjugates.extension k (σ₀.toRingHom.comp (ε.comp (algebraMap k CharactersWithLocalConditions.Qb))) τ
  exact ⟨σ₀.trans γ, RingHom.ext h⟩

structure Reflected {n : ℕ} (e : X ⟶ Space k n) (i : ℕ) : Prop where
  sum (τ : k →+* ℂ) : FiniteDimensional ℂ (DeRham.cohomology (cone e τ) i) ∧ DeRham.cohomology (cone e τ) i = ⨆ a, DeRham.piece (cone e τ) i a
  weights (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) : IsCohomology (e ≫ Space.π k n) i R →
    (∀ τ : k →+* ℂ, r = betti (cone e τ) i) ∧ ∀ (σ : PadicAlgCl ℓ ≃+* ℂ) ε h, ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R ε h →
      h = (hodgeTypes (cone e (σ.toRingHom.comp (ε.comp (algebraMap k CharactersWithLocalConditions.Qb)))) i).map ((i : ℤ) - ·)

theorem reflected (equations : Equations) (vanish : St_vanish) (I : AutomorphicTensorProduct.In) (U : RamanujanSelberg.Dn) (O : OverField k) (etale : EtaleCohomology) {n d : ℕ}
    (e : X ⟶ Space k n) [IsClosedImmersion e] [SmoothOfRelativeDimension d (e ≫ Space.π k n)] (i : ℕ) : Reflected e i := by
  obtain ⟨d, c, S, rfl, smooth, forms, jacobian, zeros, Y, e₀, model, count⟩ := equations k X n d e
  have variety : IsVariety d (e ≫ Space.π k _) := ⟨smooth, _, e, inferInstance, rfl⟩
  obtain ⟨b, Q, weil⟩ := Etale.weilConjectures k X _ d variety
  rcases le_or_gt i (2 * d) with hi | hi
  · let V : Variety k := ⟨d, c, S, forms, jacobian _⟩
    obtain ⟨P, aut⟩ := O.varieties V
    have same (τ : k →+* ℂ) : cone e τ = V.cone τ := zeros ℂ τ
    have roots := roots_eq O aut weil model count hi
    refine ⟨fun τ => same τ ▸ ⟨(aut.betti i hi τ).1, (aut.betti i hi τ).2.1⟩, fun ℓ prime r R coh => ?_⟩
    obtain ⟨rfl, -, has⟩ := weil.independent ℓ i r R coh
    refine ⟨fun τ => ?_, fun σ ε h hw => ?_⟩
    · have := Etale.infinite_places k
      obtain ⟨v, good, eq, card, -⟩ := (weil.good.and (roots.and (eventually_roots O (P i)))).exists
      rw [← (weil.monic i v good).2, ← IsAlgClosed.card_aroots_eq_natDegree (B := ℂ), eq, Multiset.card_map, card, same]
      exact (aut.betti i hi τ).2.2
    · obtain ⟨c⟩ := nonempty_equiv k CharactersWithLocalConditions.Qb (Etale.isAlgClosure k)
      obtain ⟨A, -, -, exact, unique⟩ := ((etale k c X _ d variety ℓ σ i).2 _ R coh).2.1.form
      obtain ⟨B, sat, inf⟩ := exists_sum I U O (P i) (σ.toRingHom.comp (ε.comp (algebraMap k CharactersWithLocalConditions.Qb))) (-((i : ℂ) / 2))
      obtain rfl : B = A := unique B (.inl (by
        filter_upwards [sat, roots, weil.good, GoodReductionPurity.eventually_away k prime.out.ne_zero] with v hv eq good away
        refine ⟨hv.1, fun 𝔓 max lies g frob => ?_⟩
        rw [((has v good away).autCongr c 𝔓 max lies).2 g frob, Etale.roots_map, eq, hv.2]))
      rw [inf_eq exact hw, aut.hodge i hi, ← same] at inf
      exact eq_of_exponents _ i inf
  · have zero (τ : k →+* ℂ) : DeRham.cohomology (cone e τ) i = ⊥ ∧ ∀ a, DeRham.piece (cone e τ) i a = ⊥ := by
      let _ := τ.toAlgebra
      refine vanish k d c (MvPolynomial.map (algebraMap (𝓞 k) k) '' S) _ ?_ (fun x hx => ?_) i hi
      · rintro _ ⟨F, mem, rfl⟩
        exact (forms F mem).imp fun _ h => h.map _
      · rw [zeros] at hx
        have on : ∀ F ∈ MvPolynomial.map (algebraMap (𝓞 k) k) '' S, MvPolynomial.aeval x F = 0 := by
          rintro _ ⟨F, mem, rfl⟩
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
          exact hx.2 F mem
        exact ⟨hx.1, on, jacobian ℂ x hx.1 on⟩
    refine ⟨fun τ => ⟨(zero τ).1 ▸ inferInstance, by simp only [zero τ, iSup_bot]⟩, fun ℓ prime r R coh => ?_⟩
    obtain rfl : r = 0 := (weil.independent ℓ i r R coh).1.trans (weil.above i hi)
    refine ⟨fun τ => by rw [betti, (zero τ).1, finrank_bot], fun σ ε h hw => ?_⟩
    rw [Multiset.card_eq_zero.1 (card_weights hw), eq_comm, Multiset.map_eq_zero]
    exact sum_eq_zero fun a _ => by rw [hodgeNumber, (zero _).2, finrank_bot, Multiset.replicate_zero]

theorem glue (equations : Equations) (vanish : St_vanish) (I : AutomorphicTensorProduct.In) (U : RamanujanSelberg.Dn) (edition : GeneralLinearForms.MainStatements₂.Result) (etale : EtaleCohomology) : HodgeTate := by
  intro k _ X f d variety
  refine ⟨variety.2, fun n e closed base i => ?_⟩
  subst base
  have := variety.1
  have O := edition.fields k
  have main := reflected equations vanish I U O etale (d := d) e i
  obtain ⟨c⟩ := nonempty_equiv k CharactersWithLocalConditions.Qb (Etale.isAlgClosure k)
  have serre (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) (coh : IsCohomology (e ≫ Space.π k n) i R) (σ) :
      HasSerreLFunction σ R i := ((etale k c X _ d variety ℓ σ i).2 _ R coh).2.1.serre
  have every (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) (coh : IsCohomology (e ≫ Space.π k n) i R) (ε τ h)
      (hw : ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R ε h) : h = (hodgeTypes (cone e τ) i).map ((i : ℤ) - ·) := by
    obtain ⟨σ, rfl⟩ := exists_equiv (O.reciprocity ℓ).1.some ε τ
    exact (main.weights ℓ r R coh).2 σ ε h hw
  obtain ⟨σ₂⟩ := (O.reciprocity 2).1
  obtain ⟨r₂, R₂, coh₂⟩ := (etale k c X _ d variety 2 σ₂ i).1
  obtain ⟨D₂, h₂, -⟩ := (serre 2 r₂ R₂ coh₂ σ₂).1
  have two (τ' τ) : D₂.hodge τ' = (hodgeTypes (cone e τ) i).map ((i : ℤ) - ·) ∧ (D₂.hodge τ').card = r₂ := by
    obtain ⟨ε, rfl⟩ := exists_embedding σ₂ τ'
    exact ⟨every 2 r₂ R₂ coh₂ ε τ _ (h₂.weights ε), card_weights (h₂.weights ε)⟩
  have symm (τ : k →+* ℂ) : (hodgeTypes (cone e τ) i).map ((i : ℤ) - ·) = hodgeTypes (cone e τ) i := by
    have := h₂.symm τ
    rw [(two _ τ).1, (two _ τ).1] at this
    exact (Multiset.map_injective sub_right_injective this).symm
  refine ⟨fun τ => ⟨(main.sum τ).1, (main.sum τ).2, ?_, fun a => symm_of_map _ i (symm τ)⟩, fun ℓ _ => ?_⟩
  · rw [← (main.weights 2 r₂ R₂ coh₂).1 τ, ← card_hodgeTypes, ← symm, ← (two τ τ).1, (two τ τ).2]
  obtain ⟨σ₀⟩ := (O.reciprocity ℓ).1
  refine ⟨(etale k c X _ d variety ℓ σ₀ i).1, (exists_embedding (k := k) σ₀ (Classical.arbitrary _)).nonempty, ⟨σ₀⟩, fun r R coh =>
    ⟨(main.weights ℓ r R coh).1, fun ε τ h => ⟨fun hw => (every ℓ r R coh ε τ h hw).trans (symm τ), ?_⟩, fun σ => ⟨serre ℓ r R coh σ, fun D hD => ?_⟩⟩⟩
  · rintro rfl
    obtain ⟨D, hD, -⟩ := (serre ℓ r R coh σ₀).1
    exact (every ℓ r R coh ε τ _ (hD.weights ε)).trans (symm τ) ▸ hD.weights ε
  · have types (τ : k →+* ℂ) : D.hodge τ = hodgeTypes (cone e τ) i := by
      obtain ⟨ε, rfl⟩ := exists_embedding σ τ
      exact (every ℓ r R coh ε _ _ (hD.weights ε)).trans (symm _)
    exact ⟨types, fun v => (hD.middle v).trans ((gamma_eq e i D types).1 v), (gamma_eq e i D types).2⟩

end MainClauses.ArithmeticGeometry.Hodge
