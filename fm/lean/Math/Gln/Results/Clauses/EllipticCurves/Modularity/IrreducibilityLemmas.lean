import Gln.Results.Clauses.EllipticCurves.Modularity.Steps
import Gln.Results.Clauses.LFunctions.Varieties.Assembly
import Gln.Results.Clauses.LFunctions.SerreFactors.Conductor
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.FromSemisimplification
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.GeometricRepresentations
import Gln.Reciprocity.FontaineMazur.EllipticCurves.Purity
import Gln.Reciprocity.FontaineMazur.EllipticCurves.TateModule
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusRoots

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Polynomial Matrix Filter Complex ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Elliptic

open Etale FontaineMazurTheory.Elliptic

theorem isIrreducible_of {G E : Type} [Group G] [Field E] {τ : G →* GL (Fin 2) E} (h : ∀ v : Fin 2 → E, (∀ g, ∃ c : E, (τ g).val *ᵥ v = c • v) → v = 0) :
    IsIrreducible τ := by
  refine ⟨two_pos, fun W st => by_contra fun no => ?_⟩
  rw [not_or] at no
  have lt := Submodule.finrank_lt no.2
  rw [Module.finrank_fin_fun] at lt
  obtain ⟨v, all⟩ := (finrank_le_one_iff (K := E) (V := W)).1 (by omega)
  have zero : v.1 = 0 := h _ fun g => (all ⟨_, st g _ v.2⟩).imp fun c e => (congrArg Subtype.val e).symm
  refine no.1 ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
  obtain ⟨c, e⟩ := all ⟨x, hx⟩
  have : c • v.1 = x := congrArg Subtype.val e
  rw [← this, zero, smul_zero]

theorem isArtinExponent_congr (art : TotallyRealModularity.EllipticConductor.EpsilonExponentArtinConductor) {x : WeilDeligneTheory.Pt} {r a : ℕ} {V V' : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ r} (eq : V.par = V'.par) (h : IsArtinExponent V a) :
    IsArtinExponent V' a := by
  obtain ⟨N, l⟩ := h.1
  obtain ⟨b, e, has⟩ := Factor.exponent_at V art l
  obtain rfl : a = b := Nat.cast_injective (R := ℂ) ((h.2 N l).trans e.symm)
  have p (U : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ r) (s) := (WeilDeligneTheory.localFacts_localShape_weilDeligne ClassFieldsTheory.reciprocity_main_statements).2.2.2.2.2.2.2.2.2.1 x r U _ s (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.2.2.2.2.1.std _).2
  have same : WeilDeligneTheory.WeilDeligneRep₂.eps x V (WeilDeligneTheory.psi x) = WeilDeligneTheory.WeilDeligneRep₂.eps x V' (WeilDeligneTheory.psi x) := funext fun s => (p V s).symm.trans (eq ▸ p V' s)
  exact Factor.isArtinExponent V' art (same ▸ has)

variable {k : CharactersWithLocalConditions.Fld} [NumberField k]

theorem gamma_eq {D : LocalFactors k} (hodge : ∀ τ, D.hodge τ = {0, 1}) (middle : ∀ v : AutomorphicRepresentationsGL.RP k, D.plus v + D.minus v = (D.hodge v.1.embedding).countP (2 * · = 1))
    (s : ℂ) : D.gamma 1 s = Gammaℂ s ^ Module.finrank ℚ k := by
  classical
  have zero (v) : D.plus v = 0 ∧ D.minus v = 0 := by
    have := middle v
    rw [Multiset.countP_eq_zero.2 fun a _ => by omega] at this
    omega
  have lower (v) : D.lower 1 v = {0} := by
    rw [LocalFactors.lower, hodge]
    decide
  rw [← InfinitePlace.card_add_two_mul_card_eq_rank, pow_add, pow_mul, LocalFactors.gamma]
  refine congrArg₂ _ (.trans (Finset.prod_congr rfl fun v _ => show _ = Gammaℂ s by simp [zero, lower]) ?_)
    (.trans (Finset.prod_congr rfl fun v _ => show _ = Gammaℂ s ^ 2 by simp [hodge, sq]) ?_)
  · rw [Finset.prod_const, Finset.card_univ]
    congr!
  · rw [Finset.prod_const, Finset.card_univ]
    congr!

theorem completed_eq {D : LocalFactors k} {C : ℝ} {η : ℂ} {Λ L : ℂ → ℂ} {n : ℕ} (h : IsCompleted D 1 0 C η Λ) (gamma : ∀ s, D.gamma 1 s = Gammaℂ s ^ n)
    (diff : Differentiable ℂ L) (prod : ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v => (D.linv v s)⁻¹) (L s)) :
    Differentiable ℂ Λ ∧ ∀ s : ℂ, 0 < s.re → Λ s = (C : ℂ) ^ ((s - 1 / 2) / 2) * Gammaℂ s ^ n * L s := by
  obtain ⟨μ, g, -, pos, -, d, -, p⟩ := h.completes
  simp only [Int.cast_one] at g d p
  have C0 : (C : ℂ) ≠ 0 := ofReal_ne_zero.2 pos.ne'
  have d' : Differentiable ℂ Λ := by
    simpa only [Function.comp_def, id, sub_add_cancel] using d.comp (differentiable_id.sub_const (1 / 2 : ℂ))
  have op : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  refine ⟨d', AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (U := {s : ℂ | 0 < s.re}) (z₀ := 2) (fun z _ => d'.analyticAt z)
    (DifferentiableOn.analyticOnNhd (fun z hz => DifferentiableAt.differentiableWithinAt ?_) op) (convex_halfSpace_re_gt 0).isPreconnected (by simp)
    (mem_of_superset ((isOpen_lt continuous_const continuous_re).mem_nhds (show (3 / 2 : ℝ) < (2 : ℂ).re by norm_num)) fun s hs => ?_)⟩
  · exact ((((differentiableAt_id.sub_const _).div_const _).const_cpow (.inl C0)).mul ((TotallyRealModularity.UnramifiedQuadraticLocalFactors.gammaC_diff hz).pow n)).mul (diff z)
  · replace hs : 3 / 2 < s.re := hs
    have a := p (s - 1 / 2) (by simp; linarith)
    simp only [sub_add_cancel, Multiset.prod_map_inv, g, gamma, Multiset.map_zero, Multiset.prod_zero, mul_one] at a
    have ne : Gammaℂ s ≠ 0 := by
      rw [← Gammaℝ_mul_Gammaℝ_add_one]
      exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos (by linarith)) (Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
    have c0 : (C : ℂ) ^ ((s - 1 / 2) / 2) ≠ 0 := fun e => C0 ((cpow_eq_zero_iff _ _).1 e).1
    show Λ s = _ * _ * L s
    rw [(prod s hs).unique a]
    generalize (C : ℂ) ^ ((s - 1 / 2) / 2) = y at c0
    field_simp

variable {ℓ : ℕ} [prime : Fact ℓ.Prime] {W : WeierstrassCurve k} [W.IsElliptic] {H R : PureGeometricRepresentations.Rep k ℓ 2} (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k)

variable (W H) in
def HasCurveFrobeniusPolynomials : Prop := Continuous H ∧ ∀ v, IsGood W v → (ℓ : 𝓞 k) ∉ v.asIdeal → HasPolynomial H v (factor W v).reverse

theorem sys_of {ρ} (h : IsTateRep (ℓ := ℓ) W ρ) : HasCurveFrobeniusPolynomials W ((cohomology ρ).comp c.autCongr.toMonoidHom) := by
  refine ⟨h.continuous_cohomology.comp (continuous_autCongr_symm c.symm), fun v g away => ?_⟩
  have : HasPolynomial (cohomology ρ) v (factor W v).reverse := fun 𝔓 max lies =>
    (h.polynomials (algebraMap ℚ _) ⟨g, away⟩ 𝔓 max lies).imp_right fun e s hs => (e s hs).trans (map_polynomial _)
  exact this.autCongr c.symm

omit [W.IsElliptic] in
theorem HasCurveFrobeniusPolynomials.ss (h : HasCurveFrobeniusPolynomials W H) (ss : IsSemisimplification H R) : HasCurveFrobeniusPolynomials W R := ⟨ss.1, fun v g away 𝔓 max lies =>
  ⟨fun s hs => ss.eq_one ((h.2 v g away 𝔓 max lies).1 s hs), fun s hs => (ss.2.1 _).trans ((h.2 v g away 𝔓 max lies).2 s hs)⟩⟩

theorem HasCurveFrobeniusPolynomials.matches_iff (h : HasCurveFrobeniusPolynomials W H) (σ : PadicAlgCl ℓ ≃+* ℂ) (A : AutomorphicTensorProduct.Isob k) : Matches σ (H.comp c.autCongr.symm.toMonoidHom) A ↔
    ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, (∀ π ∈ A, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α) ∧ (factor W v).reverse.aroots ℂ = AutomorphicTensorProduct.satI A v := by
  refine eventually_congr ?_
  filter_upwards [eventually_isGood W, GoodReductionPurity.eventually_away k prime.out.ne_zero] with v good away
  have has := (h.2 v good away).autCongr c
  refine and_congr_right fun _ => ⟨fun e => ?_, fun e 𝔓 max lies g frob => ?_⟩
  · obtain ⟨𝔓, g, max, lies, frob⟩ := exists_frobenius (AlgebraicClosure k) v
    rw [← e 𝔓 max lies g frob, (has 𝔓 max lies).2 g frob, roots_map]
  · rw [(has 𝔓 max lies).2 g frob, roots_map, e]

theorem HasCurveFrobeniusPolynomials.arithmetic (h : HasCurveFrobeniusPolynomials W R) (main : Variety.ArithmeticRepresentations) (ss : IsSemisimple R) (σ : PadicAlgCl ℓ ≃+* ℂ) :
    IsGeometric (R.comp c.autCongr.symm.toMonoidHom) ∧ IsAutomorphic c σ R (1 : ℕ) ∧ ∀ v V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V → V.IsFrobeniusSemisimple := by
  obtain ⟨S, hS⟩ := exists_bad ℓ W
  obtain ⟨geo, -, -, all⟩ := main k ℚ ℓ (algebraMap ℚ _) 1 2 (R.comp c.autCongr.symm.toMonoidHom) S (polynomial W) (h.1.comp (continuous_autCongr_symm c))
    (fun v out 𝔓 max lies => (((h.2 v ((hS v).1 out).1 ((hS v).1 out).2).autCongr c) 𝔓 max lies).imp_right fun e s hs => (e s hs).trans (map_polynomial _).symm)
    (fun v _ => isIntegral_polynomial W v) (fun v out => ((hS v).1 out).1.pure) (PureGeometricRepresentations.semisimple_comp c ss)
  obtain ⟨a, b, -⟩ := all c σ
  rw [PureGeometricRepresentations.comp_comp] at a b
  exact ⟨geo, a, b⟩

theorem isIrreducible_of_card (rec : ReciprocityAllWeights.GaloisAwayFromEll.Reciprocity) {r : ℕ} {σ : PadicAlgCl ℓ ≃+* ℂ} {A : AutomorphicTensorProduct.Isob k} {ρ : Gal(AlgebraicClosure k/k) →* GL (Fin r) (PadicAlgCl ℓ)}
    (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (cont : Continuous ρ) (alg : IsLAlgebraic A) (h : Matches σ ρ A) (one : A.card = 1) : IsIrreducible ρ := by
  obtain ⟨⟨⟨n, P⟩, pos⟩, rfl⟩ := Multiset.card_eq_one.1 one
  have rank : AutomorphicTensorProduct.rank ({AutomorphicTensorProduct.cf P pos} : AutomorphicTensorProduct.Isob k) = n := by simp [AutomorphicTensorProduct.rank]
  obtain rfl : r = n := (IsobaricReciprocityDirectSums.rank_eq h).symm.trans rank
  obtain ⟨ρ₀, g₀, h₀⟩ := (rec.2 k c ℓ σ _ pos).galois P (alg _ (Multiset.mem_singleton_self _))
  obtain ⟨T, hT⟩ := (ReciprocityAllWeights.GaloisAwayFromEll.representation_unique pos g₀ cont h₀).1 ((matches_singleton pos).1 h)
  refine ⟨pos, fun W hW => ?_⟩
  have onto : Function.Surjective T.val.mulVecLin := fun y => ⟨T⁻¹.val *ᵥ y, by
    rw [mulVecLin_apply, mulVec_mulVec, T.mul_inv, one_mulVec]⟩
  have back := Submodule.map_comap_eq_of_surjective onto W
  refine (g₀.irreducible (W.comap T.val.mulVecLin) fun s y hy => ?_).imp (fun e => by rw [← back, e, Submodule.map_bot])
    fun e => by rw [← back, e, Submodule.map_top, LinearMap.range_eq_top.2 onto]
  have comm : (ρ s).val * T.val = T.val * (ρ₀ s).val := congrArg Units.val (show ρ s * T = T * ρ₀ s by rw [hT, inv_mul_cancel_right])
  have := hW s (T.val *ᵥ y) hy
  rw [mulVec_mulVec, comm, ← mulVec_mulVec] at this
  exact this

omit [NumberField k] in
theorem self_of_irreducible (cont : Continuous H) (h : IsIrreducible H) : IsSemisimplification H H :=
  ⟨cont, fun _ => rfl, fun U st => by
    obtain rfl | rfl := h.2 U st
    · exact ⟨⊤, fun _ _ _ => trivial, isCompl_bot_top⟩
    · exact ⟨⊥, fun g v hv => by rw [(Submodule.mem_bot _).1 hv, mulVec_zero]; exact zero_mem _, isCompl_top_bot⟩⟩

end MainClauses.ArithmeticGeometry.Elliptic
