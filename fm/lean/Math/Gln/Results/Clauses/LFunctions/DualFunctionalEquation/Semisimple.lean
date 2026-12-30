import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Steps
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Assembly
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.SemisimpleDecomposition
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.BrauerNesbitt
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.GeometricDirectSum
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.WeilDeligneDirectSum
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.FontaineDirectSum
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.SatakeParametersWeights
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.GeometricRepresentations
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Matrix Filter

namespace MainClauses.ArithmeticGeometry.DualFunctionalEquation

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r k : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {n : Fin k → ℕ}
  {R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F)

omit [NumberField F] in
theorem comp_symm_comp (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) :
    (R.comp c.autCongr.symm.toMonoidHom).comp c.autCongr.toMonoidHom = R :=
  MonoidHom.ext fun g => congrArg R (c.autCongr.symm_apply_apply g)

theorem prod_map_sum {α ι : Type} (f : α → ℂ) (φ : ι → Multiset α) (t : Finset ι) :
    ((∑ j ∈ t, φ j).map f).prod = ∏ j ∈ t, ((φ j).map f).prod := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a t h ih => rw [Finset.sum_cons, Finset.prod_cons, Multiset.map_add, Multiset.prod_add, ih]

theorem finiteFactors_sum {D : IsobaricReciprocityDirectSums.Split (PadicAlgCl ℓ) r n} {τ : ∀ j, Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin (n j)) (PadicAlgCl ℓ)} (rep : D.Rep R τ)
    (g : IsGeometric (R.comp c.autCongr.symm.toMonoidHom)) {L ε : Fin k → HeightOneSpectrum (𝓞 F) → ℂ → ℂ}
    (h : ∀ j, IsFiniteFactors σ (τ j) (L j) (ε j)) : IsFiniteFactors σ R (∏ j, L j) (∏ j, ε j) := fun v => by
  have rep' : D.Rep (R.comp c.autCongr.symm.toMonoidHom) fun j => (τ j).comp c.autCongr.symm.toMonoidHom := fun g => rep _
  have ex := IsobaricReciprocityDirectSums.st_exists F c ℓ r _ g v
  rw [comp_symm_comp] at ex
  refine ⟨ex, fun V hV => ?_⟩
  rw [← comp_symm_comp c R] at hV
  obtain ⟨D', Vs, a, b⟩ := IsobaricReciprocityDirectSums.exists_split c IsobaricReciprocityDirectSums.st_charpoly IsobaricReciprocityDirectSums.st_away IsobaricReciprocityDirectSums.st_above rep' g
    ((IsobaricReciprocityDirectSums.st_geometric F ℓ r k n D _ _ rep').1 g) hV
  replace b (j) : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (τ j) v (Vs j) := comp_symm_comp c (τ j) ▸ b j
  have par := IsobaricReciprocityDirectSums.st_par _ _ σ.toRingHom _ _ _ D' V Vs a
  have std := (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.2.2.2.2.1.std (WeilDeligneTheory.ptV F v)).2
  refine ⟨funext fun s => ?_, funext fun s => ?_⟩
  · refine .trans ?_ (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.L (WeilDeligneTheory.ptV F v) r _ s)
    rw [Finset.prod_apply, Finset.prod_apply, par]
    refine .trans (Finset.prod_congr rfl fun j _ => ?_) (prod_map_sum _ _ _).symm
    rw [((h j v).2 _ (b j)).1]
    exact (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.L (WeilDeligneTheory.ptV F v) _ _ s).symm
  · refine .trans ?_ ((WeilDeligneTheory.localFacts_localShape_weilDeligne ClassFieldsTheory.reciprocity_main_statements).2.2.2.2.2.2.2.2.2.1 (WeilDeligneTheory.ptV F v) r _ _ s std)
    rw [Finset.prod_apply, Finset.prod_apply, par]
    refine .trans (Finset.prod_congr rfl fun j _ => ?_) (prod_map_sum _ _ _).symm
    rw [((h j v).2 _ (b j)).2]
    exact ((WeilDeligneTheory.localFacts_localShape_weilDeligne ClassFieldsTheory.reciprocity_main_statements).2.2.2.2.2.2.2.2.2.1 (WeilDeligneTheory.ptV F v) _ _ _ s std).symm

def transposeSplit {E : Type} [Field E] (D : IsobaricReciprocityDirectSums.Split E r n) : IsobaricReciprocityDirectSums.Split E r n where
  p i := (D.s i)ᵀ
  s i := (D.p i)ᵀ
  one i := by rw [← transpose_mul, D.one, transpose_one]
  zero i j h := by rw [← transpose_mul, D.zero j i h.symm, transpose_zero]
  sum := by
    rw [← transpose_one, ← D.sum, transpose_sum]
    exact Finset.sum_congr rfl fun i _ => (transpose_mul _ _).symm

theorem rep_dual {G E : Type} [Group G] [Field E] {D : IsobaricReciprocityDirectSums.Split E r n} {T : G →* GL (Fin r) E} {τ : ∀ j, G →* GL (Fin (n j)) E}
    (rep : D.Rep T τ) : (transposeSplit D).Rep (dual T) fun j => dual (τ j) := fun g i => by
  obtain ⟨a, b⟩ := rep g⁻¹ i
  beta_reduce at a b
  rw [map_inv, map_inv] at a b
  change (D.s i)ᵀ * ((T g)⁻¹).valᵀ = ((τ i g)⁻¹).valᵀ * (D.s i)ᵀ ∧ ((T g)⁻¹).valᵀ * (D.p i)ᵀ = (D.p i)ᵀ * ((τ i g)⁻¹).valᵀ
  rw [← transpose_mul, ← transpose_mul, ← transpose_mul, ← transpose_mul, a, b]
  exact ⟨rfl, rfl⟩

theorem isPure_of_exact (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {A : AutomorphicTensorProduct.Isob F} {wt : AutomorphicTensorProduct.CF F → ℤ} {w : ℤ} (g : IsGeometric (R.comp c.autCongr.symm.toMonoidHom))
    (h : IsExact σ R A wt) (all : ∀ π ∈ A, wt π = w) : IsPure σ R w := by
  have away : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, (ℓ : 𝓞 F) ∉ v.asIdeal := by
    have ne : Ideal.span {(ℓ : 𝓞 F)} ≠ 0 := mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)
    exact (Ideal.finite_factors ne).subset fun v hv => Ideal.dvd_span_singleton.2 (not_not.1 hv)
  have unr : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ g ∈ (WeilDeligneTheory.ptV F v).P.inertia Gal(CharactersWithLocalConditions.Qb/F), R g = 1 := by
    refine (((PureGeometricRepresentations.st_geo F c ℓ r R).1.1 g).2.1.preimage (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext).subset fun v hv => ?_
    refine ⟨_, (WeilDeligneTheory.ptV F v).max, ⟨(WeilDeligneTheory.ptV F v).ov.symm⟩, ?_⟩
    by_contra k
    exact hv fun g hg => not_not.1 fun ne => k ⟨g, hg, ne⟩
  have := PureGeometricRepresentations.infinite_primes F
  refine Eventually.frequently ((away.and unr).mono fun v t 𝔓 max lies s frob α root => ?_)
  obtain ⟨each, roots⟩ := PureGeometricRepresentations.at_unramified S h t.1 t.2
  have mem : σ α ∈ AutomorphicTensorProduct.satI A v := by
    rw [← roots 𝔓 max lies s frob]
    exact (Polynomial.mem_roots ((Matrix.charpoly_monic _).map _).ne_zero).2 (root.map (f := σ.toRingHom))
  obtain ⟨π, hπ, mem⟩ := Multiset.mem_bind.1 mem
  obtain ⟨β, -, a, b⟩ := PureGeometricRepresentations.hecke_of_unr S (each π hπ)
  have norm := PureGeometricRepresentations.norm_of_mem_sat (each π hπ) (PureGeometricRepresentations.exponent_eq S h hπ v) _ (Multiset.mem_of_le (a.trans b.symm).le mem)
  have q : (WeilDeligneTheory.ptV F v).q = Ideal.absNorm v.asIdeal := (WeilDeligneTheory.weil.phi (WeilDeligneTheory.ptV F v)).2.2.2
  rw [norm, q, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show -(-(wt π : ℝ) / 2) * (2 : ℕ) = wt π by push_cast; ring,
    Real.rpow_intCast, all π hπ]

theorem exists_weight (recip : IsobaricReciprocity) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (g : IsGeometric (R.comp c.autCongr.symm.toMonoidHom))
    (irr : IsIrreducible R) : ∃ w, IsPure σ R w := by
  have irr' : IsIrreducible (R.comp c.autCongr.symm.toMonoidHom) := ⟨irr.1, fun W st => irr.2 W (c.autCongr.symm.surjective.forall.2 st)⟩
  have ss : IsSemisimple (R.comp c.autCongr.symm.toMonoidHom) := fun W st => by
    obtain rfl | rfl := irr'.2 W st
    · exact ⟨⊤, fun _ _ _ => trivial, isCompl_bot_top⟩
    · exact ⟨⊥, fun _ v hv => by rw [(Submodule.mem_bot _).1 hv, mulVec_zero]; exact zero_mem _, isCompl_top_bot⟩
  obtain ⟨A, -, m⟩ := (recip.2 F c ℓ σ).automorphic r _ g ss
  obtain ⟨-, card, wt, h⟩ := (recip.2 F c ℓ σ).compatible r _ A g ss m
  obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 (card.1 irr')
  rw [comp_symm_comp] at h
  exact ⟨wt π, isPure_of_exact c S g h fun a ha => congrArg wt (Multiset.mem_singleton.1 ha)⟩

theorem hasProd_lambda {D : Fin k → LocalFactors F} {w : Fin k → ℤ} {m : Fin k → ℕ} {Λ : Fin k → ℂ → ℂ} (h : ∀ j, IsLambda (D j) (w j) (m j) (Λ j))
    (s : ℂ) (hs : ∀ j, (w j : ℝ) / 2 + 1 < s.re) : HasProd (fun v => ((∏ j, (D j).linv) v s)⁻¹)
      ((∏ j, Λ j s) / ∏ j, ((s - w j / 2) * (s - w j / 2 - 1)) ^ m j * (D j).gamma (w j) s) := by
  have := hasProd_prod (s := Finset.univ) fun j _ => (h j).product s (hs j)
  rw [Finset.prod_div_distrib] at this
  simpa only [Finset.prod_apply, Finset.prod_inv_distrib] using this

theorem mixed (geo : St_geometric) (pure : PureFunctionalEquation) (recip : IsobaricReciprocity) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) :
    SemisimpleFunctionalEquation := fun F _ c ℓ _ σ r R g ss => by
  obtain ⟨k, n, P, τ, rep, irr⟩ := IsobaricReciprocityDirectSums.st_decompose _ _ r R ss
  have gs := (IsobaricReciprocityDirectSums.st_geometric F ℓ r k n P (R.comp c.autCongr.symm.toMonoidHom) (fun j => (τ j).comp c.autCongr.symm.toMonoidHom)
    fun g => rep _).1 g
  choose w hw using fun j => exists_weight (σ := σ) c recip S (gs j) (irr j)
  choose m D D' Λ Λ' tate fe using fun j => (pure F c ℓ σ _ (τ j) (w j) (gs j) (hw j)).2.2.2.2
  refine ⟨k, n, τ, w, m, D, D', Λ, Λ', fun x => ((IsobaricReciprocityDirectSums.st_charpoly _ _ _ _ P).2 _ _ (rep x)).1, fun j => ⟨irr j, gs j, hw j, tate j, fe j⟩,
    finiteFactors_sum c rep g fun j => (fe j).factors.1.finite,
    finiteFactors_sum c (rep_dual rep) (geo F ℓ r _ g) fun j => (fe j).factors_dual.1.finite,
    hasProd_lambda fun j => (fe j).lambda, fun s hs => ?_, fun s => ?_, fun s hs => ?_⟩
  · have := hasProd_lambda (fun j => (fe j).lambda_dual) s fun j => by rw [Int.cast_neg]; exact hs j
    simpa only [Int.cast_neg, neg_div, sub_neg_eq_add] using this
  · have fin (j) : (Function.mulSupport fun v => (D j).eps v s).Finite :=
      (eventually_cofinite.1 (fe j).epsilon.1).subset fun v hv e => hv (congrFun e s)
    simp only [Finset.prod_apply]
    rw [finprod_prod_comm Finset.univ (fun v j => (D j).eps v s) fun j _ => fin j, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (fe j).equation s
  · obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hs
    exact ⟨j, (fe j).lambda.zeros s hj⟩

end MainClauses.ArithmeticGeometry.DualFunctionalEquation
