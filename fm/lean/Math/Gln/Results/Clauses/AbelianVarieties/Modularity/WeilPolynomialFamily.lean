import Gln.Results.Clauses.AbelianVarieties.Modularity.Steps
import Gln.Results.Clauses.Motives.Projectors.PureFrobeniusSystem
import Gln.Results.Clauses.LFunctions.Varieties.Main
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Main
import Gln.Results.Clauses.LFunctions.Poles.Main
import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.HypothesisClasses
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.HodgeTateWeights
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.HodgeTate.Main

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Filter Polynomial Complex

namespace MainClauses.ArithmeticGeometry.AbelianModularity

namespace System

open CharactersWithLocalConditions (Fld Qb)
open Etale FontaineMazurTheory.Character.Euler

variable {k : Fld} [NumberField k] {E : Type} [Field E] {P : RamanujanSelberg.Pl k → E[X]} {ℓ n : ℕ} [Fact ℓ.Prime] {j : E →+* PadicAlgCl ℓ}
  {R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)} (c : Qb ≃ₐ[k] AlgebraicClosure k)

theorem exists_finset (weil : IsWeil P) {p : RamanujanSelberg.Pl k → Prop} (h : ∀ᶠ v in cofinite, p v) : ∃ S : Finset (HeightOneSpectrum (𝓞 k)), (∀ v ∉ S, p v) ∧
    (∀ v ∉ S, ∀ i, IsIntegral ℤ ((P v).coeff i)) ∧ ∀ v ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P v).map e).roots, ‖α‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (((1 : ℕ) : ℝ) / 2) := by
  have fin := eventually_cofinite.1 (h.and weil)
  have good (v) (out : v ∉ fin.toFinset) := not_not.1 (mt fin.mem_toFinset.2 out)
  refine ⟨fin.toFinset, fun v out => (good v out).1, fun v out => (good v out).2.1, fun v out e α root => ?_⟩
  rw [(good v out).2.2 e α root, Real.sqrt_eq_rpow, Nat.cast_one]
  rfl

theorem move {S Q} (h : HasPolynomials S R Q) : HasPolynomials S (R.comp c.autCongr.symm.toMonoidHom) Q := fun v out 𝔔 max' lies' => by
  obtain ⟨𝔓, max, lies, inert, acts⟩ := Variety.exists_prime c max' lies'
  refine ⟨fun g hg => (h v out 𝔓 max lies).1 _ (inert g hg), fun g hg => ?_⟩
  have := (h v out 𝔓 max lies).2 _ (acts g _ hg)
  rw [← map_inv] at this
  exact this

theorem has {τ : E →+* ℂ} {σ : PadicAlgCl ℓ ≃+* ℂ} (along : ∀ a, σ (j a) = τ a) (h : IsMember P j R) : Projector.Has σ R fun v => (P v).map τ :=
  h.2.2.mono fun v e g ⟨𝔓, max, lies, acts⟩ => by
    rw [(e 𝔓 max lies).2 g acts, Polynomial.map_map, show σ.toRingHom.comp j = τ from RingHom.ext along]

variable [NumberField E]

theorem arithmetic (weil : IsWeil P) (h : IsMember P j R) :
    IsGeometric (R.comp c.autCongr.symm.toMonoidHom) ∧ ∀ v V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V → V.IsFrobeniusSemisimple := by
  obtain ⟨S, frob, int, size⟩ := exists_finset weil h.2.2
  obtain ⟨geo, -, ⟨σ⟩, all⟩ := Variety.result.2.2.2.2 k E ℓ j 1 n _ S P (h.1.comp (ReciprocityAllWeights.EtaleCohomologyOfVarieties.continuous_autCongr_symm c))
    (move c (Q := fun v => (P v).map j) frob) int size (PureGeometricRepresentations.semisimple_comp c h.2.1)
  obtain ⟨-, b, -⟩ := all c σ
  rw [PureGeometricRepresentations.comp_comp] at b
  exact ⟨geo, b⟩

include c in
theorem nonneg (weil : IsWeil P) (h : IsMember P j R) {e a} (w : ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R e a) : ∀ x ∈ a, 0 ≤ x := by
  obtain ⟨_, _, _⟩ := ReciprocityAllWeights.AdmissibleFields₃.classes
  obtain ⟨S, frob, int, size⟩ := exists_finset weil h.2.2
  obtain ⟨σ⟩ := nonempty_embedding ℓ
  have geo := (arithmetic c weil h).1
  have ar := HasPolynomials.isArithmetic (w := 1) (S := S) (ρ := R) frob h.1 int fun v out e α root => by
    rw [size v out e α root, ← pow_residueDegree, Real.sqrt_eq_rpow, Nat.cast_pow,
      ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast (by positivity)]
    congr 1; push_cast; ring
  rw [← PureGeometricRepresentations.comp_comp c R] at ar
  obtain ⟨Q, belongs⟩ := (FontaineMazurTheory.Automorphy.CMFields.isComplete σ).exists_belongs ar.induce
  obtain ⟨-, ⟨m, all, -⟩, -⟩ := FontaineMazurTheory.Automorphy.Serre.exists_totalWeights FontaineMazurTheory.Automorphy.CMFields.isComplete c geo.continuous geo.deRham ar belongs
  obtain ⟨x, b, -, near⟩ := all (e.comp c.symm.toRingEquiv.toRingHom)
  have tate : FontaineMazurTheory.HasTateWeights R e (Finset.univ.val.map b) := ⟨x, b, rfl, near.mono fun g ⟨s, hs, acts⟩ => ⟨c.autCongr.symm s, fun y =>
    (hs (c y)).trans (congrArg (fun z => g (e z)) (c.symm_apply_apply y)), acts⟩⟩
  rw [w.unique (ReciprocityAllWeights.LocalGlobalCompatibility.hasWeights_of_hasTateWeights tate)]
  intro y hy
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
  exact Int.natCast_nonneg z

theorem gamma_eq {D : LocalFactors k} (hodge : ∀ ι, ∀ a ∈ D.hodge ι, a = 0 ∨ a = 1) (card : ∀ ι, (D.hodge ι).card = n)
    (symm : ∀ ι, D.hodge (ComplexEmbedding.conjugate ι) = (D.hodge ι).map (1 - ·))
    (middle : ∀ v : AutomorphicRepresentationsGL.RP k, D.plus v + D.minus v = (D.hodge v.1.embedding).countP (2 * · = 1)) :
    ∃ m : ℕ, 2 * m = n * Module.finrank ℚ k ∧ ∀ s, D.gamma 1 s = Gammaℂ s ^ m := by
  classical
  have zero (v) : D.plus v = 0 ∧ D.minus v = 0 := by
    have := middle v
    rw [Multiset.countP_eq_zero.2 fun a _ => by omega] at this
    omega
  have half (v : AutomorphicRepresentationsGL.RP k) : 2 * (D.lower 1 v).card = n := by
    have e := congrArg (Multiset.countP fun a : ℤ => 2 * a < 1) (symm v.1.embedding)
    rw [ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 v.2), Multiset.countP_map, Multiset.countP_eq_card_filter,
      Multiset.filter_congr (p := fun a : ℤ => 2 * (1 - a) < 1) (q := fun a => ¬2 * a < 1) fun a _ => by omega] at e
    have s := congrArg Multiset.card (Multiset.filter_add_not (fun a : ℤ => 2 * a < 1) (D.hodge v.1.embedding))
    rw [Multiset.card_add, ← e, card, ← two_mul] at s
    exact s
  refine ⟨∑ v : AutomorphicRepresentationsGL.RP k, (D.lower 1 v).card + ∑ _ : AutomorphicRepresentationsGL.CP k, n, ?_, fun s => ?_⟩
  · rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl fun v _ => half v, ← InfinitePlace.card_add_two_mul_card_eq_rank, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Finset.card_univ, smul_eq_mul, smul_eq_mul, mul_add, mul_comm n, mul_comm n, mul_assoc]
    congr!
  · rw [pow_add, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, LocalFactors.gamma]
    refine congrArg₂ _ (Finset.prod_congr (by congr!) fun v _ => ?_) (Finset.prod_congr (by congr!) fun v _ => ?_)
    · rw [(zero v).1, (zero v).2, pow_zero, pow_zero, one_mul, one_mul, Multiset.map_congr (g := fun _ => Gammaℂ s) rfl fun a ha => ?_,
        Multiset.map_const', Multiset.prod_replicate]
      obtain ⟨mem, lt⟩ := Multiset.mem_filter.1 ha
      obtain rfl : a = 0 := by have := hodge _ a mem; omega
      rw [Int.cast_zero, sub_zero]
    · rw [Multiset.map_congr (g := fun _ => Gammaℂ s) rfl fun a ha => ?_, Multiset.map_const', Multiset.prod_replicate, card]
      rw [show min a (1 - a) = 0 by have := hodge _ a ha; omega, Int.cast_zero, sub_zero]

end System

open AbelianModularity.System Etale in
theorem st_system : St_system := by
  intro k _ E _ _ τ n P weil ℓ₀ _ j₀ R₀ mem₀
  have par := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1
  obtain ⟨c₀⟩ := nonempty_equiv k
  obtain ⟨σ₀, along₀⟩ := Projector.exists_ringEquiv j₀ τ
  have g₀ := (arithmetic c₀ weil mem₀).1
  obtain ⟨B, U, D, t, main, each⟩ := Projector.exists_lFunction (w := 1) ⟨pureMotives, poles_main, Collection.Top.reciprocity.1, isobaricReciprocity, LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal,
    Collection.Top.langlandsGroup.2.2.rootNumber, artinConductor, pureWeilDeligne⟩ c₀ g₀ (has along₀ mem₀) (weil.mono fun v h α root => by
      rw [h.2 τ α root, zpow_one]
      exact Real.sq_sqrt (Nat.cast_nonneg _))
  have side₀ := each ℓ₀ c₀ σ₀ R₀ g₀ (has along₀ mem₀)
  obtain rfl := side₀.pole.1 odd_one
  have weights (ι) : ∃ e, ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R₀ e (D.hodge ι) := by
    obtain ⟨e, rfl⟩ := (Factor.embeddings k).1 ℓ₀ σ₀ ι
    exact ⟨e, side₀.factors.weights e⟩
  have low (ι) : ∀ a ∈ D.hodge ι, 0 ≤ a := (weights ι).elim fun _ => nonneg c₀ weil mem₀
  have hodge (ι) (a) (ha : a ∈ D.hodge ι) : a = 0 ∨ a = 1 := by
    have := low ι a ha
    have := low _ (1 - a) (side₀.factors.symm ι ▸ Multiset.mem_map_of_mem _ ha)
    omega
  refine ⟨B, U, D, ⟨main, hodge, gamma_eq hodge (fun ι => ?_) side₀.factors.symm side₀.factors.middle, fun v => ?_⟩, fun ℓ _ c σ j R along mem => ?_⟩
  · obtain ⟨_, _, a, e, -⟩ := weights ι
    simp [← e]
  · obtain ⟨ℓ, prime, away⟩ := exists_away v
    have : Fact ℓ.Prime := ⟨prime⟩
    obtain ⟨σ⟩ := nonempty_ringEquiv ℓ
    obtain ⟨ρ, g, -, sat⟩ : ∃ ρ : Gal(AlgebraicClosure k/k) →* GL (Fin n) (PadicAlgCl ℓ), IsGeometric ρ ∧ IsSemisimple ρ ∧ Matches σ ρ B :=
      side₀.compatible.rank ▸ (isobaricReciprocity.2 k c₀ ℓ σ).galois B main.algebraic
    obtain ⟨R, rfl⟩ : ∃ R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ), ρ = R.comp c₀.autCongr.symm.toMonoidHom :=
      ⟨ρ.comp c₀.autCongr.toMonoidHom, MonoidHom.ext fun g => congrArg ρ (c₀.autCongr.apply_symm_apply g).symm⟩
    have has₁ := ((Projector.matches_iff c₀).1 side₀.satake).2.congr (has along₀ mem₀) ((Projector.matches_iff c₀).1 sat).2
    obtain ⟨Q, hQ, eq⟩ := (each ℓ c₀ σ R g has₁).factors.away v away
    have unr := (g.ramified.preimage (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext).eventually_cofinite_notMem
    obtain ⟨S, good, int, size⟩ := exists_finset weil (unr.and has₁)
    obtain ⟨𝔔, s, max', lies', acts'⟩ := exists_frobenius (AlgebraicClosure k) v
    obtain ⟨span, N, nil, ⟨u, hu, exp⟩, -, bij⟩ := FontaineMazurTheory.weightMonodromyForPureRepresentations k E ℓ (σ.symm.toRingHom.comp τ) 1 n _ S P g.continuous
      (fun x out 𝔔 max' lies' => ⟨fun y hy => by_contra fun ne => (good x out).1 ⟨𝔔, max', lies', y, hy, ne⟩, fun y hy => by
        obtain ⟨𝔓, max, lies, -, acts⟩ := Variety.exists_prime c₀ max' lies'
        have e := (good x out).2 _ ⟨𝔓, max, lies, acts y _ hy⟩
        rw [← map_inv] at e
        refine Polynomial.map_injective σ.toRingHom σ.injective (e.trans ?_)
        rw [Polynomial.map_map, show σ.toRingHom.comp (σ.symm.toRingHom.comp τ) = τ from RingHom.ext fun a => σ.apply_symm_apply _]⟩)
      int size v 𝔔 s away max' lies' acts'
    obtain ⟨𝔓, max, lies, inert, acts⟩ := Variety.exists_prime c₀ max' lies'
    replace hQ := hQ 𝔓 max lies _ (acts s _ acts')
    rw [← map_inv] at hQ
    refine ⟨_, eq, fun z hz => ?_⟩
    obtain ⟨α, rfl⟩ := σ.surjective z
    refine (Variety.weights (NumberField.HeightOneSpectrum.one_lt_absNorm v) span (fun n => (bij n).injOn) hQ (fun y hy => (Factor.exp_mulVec_eq_iff nil).1 ?_)
      σ.toRingHom (Polynomial.IsRoot.of_map (f := σ.toRingHom) (Polynomial.isRoot_of_mem_roots hz) σ.injective)).imp_left (map_isIntegral_int σ)
    rw [← exp]
    exact hy _ (inert u hu)
  · obtain ⟨g, fss⟩ := arithmetic c weil mem
    have side := each ℓ c σ R g (has along mem)
    exact ⟨side, fun v V hV => (par.inj (WeilDeligneTheory.ptV k v) _ _ _).2 (ReciprocityAllWeights.FrobeniusSemisimplicity₂.frobeniusSemisimple_map_complex (x := WeilDeligneTheory.ptV k v) (fss v V hV) _) (main.parameter v).1
      (((side.compatible.finite v).2 V hV).trans (main.parameter v).2.symm)⟩

end MainClauses.ArithmeticGeometry.AbelianModularity
