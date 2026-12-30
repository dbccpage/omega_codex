import Gln.Results.Clauses.GaloisRepresentations.LGroup.Statement
import Gln.Results.Clauses.AutomorphicForms.Functoriality.HolomorphicRepresentations
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Semisimple
import Gln.Results.Clauses.LFunctions.SerreFactors.UnitaryTwist
import Gln.Results.Clauses.LFunctions.Poles.NormCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)

theorem serre (FE : PureFunctionalEquation) (P : PolesOfGaloisRepresentations) (aut : SerreFactorsAreAutomorphic) (has : SerreFactorsOfExact) (RN : RootNumber) (J : GrandRiemannIsobaric)
    (one : ∀ (F : Fld) [NumberField F] (ℓ n : ℕ) [Fact ℓ.Prime] (ρ : FunctorialOperations.Rep F ℓ n) w, ∃! m, IsTateMultiplicity ρ w m) : Serre := fun F _ i ℓ n _ σ ρ A c => by
  refine ⟨fun v => c.exact.elim fun _ h => ⟨(h.finite v).1, fun V k => ?_⟩, fun w ex => ?_⟩
  · rw [show localLFactorInv A v = ParameterLFactorInv (finiteParameter (ptV F v) A) from rfl, show localEpsilonFactor A v = epsPsi _ _ (finiteParameter (ptV F v) A) from rfl, ← (h.finite v).2 V k]
    exact ⟨funext fun s => WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.L (WeilDeligneTheory.ptV F v) n _ s, funext fun s =>
      (WeilDeligneTheory.localFacts_localShape_weilDeligne _root_.ClassFieldsTheory.reciprocity_main_statements).2.2.2.2.2.2.2.2.2.1 (WeilDeligneTheory.ptV F v) n _ _ s (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.2.2.2.2.1.std _).2⟩
  have e : (ρ.comp i.autCongr.toMonoidHom).comp i.autCongr.symm.toMonoidHom = ρ := MonoidHom.ext fun g => congrArg ρ (i.autCongr.apply_symm_apply g)
  have g : IsGeometric ((ρ.comp i.autCongr.toMonoidHom).comp i.autCongr.symm.toMonoidHom) := e.symm ▸ c.geometric
  obtain ⟨-, -, -, -, m, D, D', Λ, Λ', tate, fe⟩ := FE F i ℓ σ n _ w g (DualFunctionalEquation.isPure_of_exact i compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ g ex fun _ _ => rfl)
  rw [e] at tate
  obtain ⟨p, odd⟩ := LFunctionPoles.poles_twist c.algebraic w
  obtain rfl : m = A.count (normPower F (-(w / 2))) := (one F ℓ n ρ w).unique tate ⟨odd, fun j q => by
    rw [show (w : ℂ) / 2 = j by rw [q]; push_cast; ring]
    exact (P F ℓ σ n ρ A c.geometric.continuous c.algebraic c.weak).1 j⟩
  have u : AutomorphicTensorProduct.Unit (A.map (normTwist (w / 2))) := Factor.unit ex
  have sh := Grand.shift_twist A (w / 2)
  rw [Factor.half] at sh
  replace sh (z) := sh.factors (z - w / 2)
  simp only [Factor.half, sub_add_cancel] at sh
  obtain ⟨a, b, -⟩ := aut F ℓ σ n _ A w ex D fe.factors.1
  obtain ⟨T, C, η, Λ₀, ⟨μ, gamma, comp⟩, -, -, eps⟩ := (has F ℓ σ n _ A w ex).2 D fe.factors.1
  obtain ⟨-, inf, root⟩ := RN F _ u
  obtain ⟨rfl, root⟩ := root μ T C η _ ((show (fun v z => D.linv v (z + w / 2)) = localLFactorInv (A.map (normTwist (w / 2))) by
    funext v z
    rw [a, ← (sh _).1, add_sub_cancel_right]) ▸ comp)
  have γ (z) : (D.gamma w z)⁻¹ = inverseArchimedeanLFactor A z := by rw [← (sh z).2.2.1, ← inf, Multiset.prod_map_inv, gamma, sub_add_cancel]
  refine ⟨D, D', Λ, Λ', tate, fe, a, b, γ, funext fun z => ?_, ?_⟩
  · rw [LocalFactors.epsilon, ← eps, show (w + 1 : ℂ) / 2 - z = 1 / 2 - (z - w / 2) by ring, root, (sh z).2.2.2]
    simp only [(sh z).2.1, epsilon]
  · have ri := ((J F _ u).2.2.2 (-(w / 2))).equation
    rw [p, show (A.map (normTwist (w / 2))).map (normTwist (-(w / 2) : ℝ)) = A by
      refine (Multiset.map_map ..).trans ((Multiset.map_congr rfl fun π _ => (LFunctionPoles.twist_twist _ _ π).trans ?_).trans (Multiset.map_id' A))
      rw [ofReal_neg, Factor.half, add_neg_cancel, LFunctionPoles.twist_zero]] at ri
    obtain ⟨Ξ, -, x, -⟩ := ri
    refine Two.half x.1 fe.lambda.entire (w / 2 + 1) (fun z hz => ?_) ▸ x
    obtain ⟨ne, pr⟩ := x.2.2 z (by linarith)
    have := pr.unique (a ▸ fe.lambda.product z hz)
    have h0 : z - w / 2 ≠ 0 := fun q => by
      have := congrArg re q
      rw [← Factor.half, sub_re, ofReal_re, zero_re] at this
      linarith
    have h1 : z - w / 2 - 1 ≠ 0 := fun q => by
      have := congrArg re q
      rw [← Factor.half, sub_re, sub_re, ofReal_re, zero_re, one_re] at this
      linarith
    rw [polar, Multiset.map_replicate, Multiset.prod_replicate, ofReal_neg, Factor.half, ofReal_zero, zero_mul, sub_zero, sub_zero, ← sub_eq_add_neg,
      div_mul_eq_div_div_swap, div_left_inj' (pow_ne_zero _ (mul_ne_zero h0 h1)), div_eq_mul_inv, γ] at this
    exact mul_right_cancel₀ ne this

theorem inductions (A : Algebraic) (R : Representations) (C : ComplexLifts) (G : LanglandsGroup) (AI : Transfer.Induction) : Inductions := by
  refine ⟨fun k _ s E _ h f x m r i u st Y => ?_, fun k K _ _ h ε B u hε => ?_⟩
  · obtain ⟨-, alg, cen, tr⟩ := ((R k s E h _ i).2.2 m r).1 st
    obtain ⟨-, -, ⟨l⟩, c⟩ := C k s E f fun i => ⟨h i, u i⟩
    obtain ⟨⟨Y₀, y₀, one⟩, -⟩ := (c x).2 m r ((A k s E h _ m r).1 alg)
    have ai := AI k _ (h i)
    obtain ⟨X, uX, a, -⟩ := (ofInterface G).2.induction k _ (h i) _ (u i)
    have ind := (((ai _).2 X).1.2 ((Transfer.s_fin k _ (h i) X _).2.2.2.1 ((Transfer.s_fin k _ (h i) X _).2.1 (tempered G uX).1 (tempered G (u i)).1 a))).twist (x i)
    obtain rfl : Y₀ = X.map (normTwist (x i)) := eq_of_characterAt fun v g hg c => by
      rw [← (y₀ l).1 v (⟨g, hg⟩, c), normTwistFinite, map_mul, Units.val_mul, cen, Matrix.mul_smul, Matrix.mul_one, trace_smul, tr, characterAt_twist,
        characterAt_tempered _ _ _ (tempered G uX).1, a _ c g hg]
      refine congrArg₂ (· * ·) (exp_deg (ptV k v) _ _) (finsum_congr fun t => ?_)
      have e := l.isFin v (⟨g, hg⟩, c)
      have fix := FunctorialityConsequences.fix_iff (Δ := Gal (E i)) (l.fin v (⟨g, hg⟩, c)).right t.out t.out
      rw [QuotientGroup.out_eq', inv_smul_eq_iff, e.1, eq_comm] at fix
      split_ifs with q
      · have := e.2 i t.out (fix.1 q)
        rwa [QuotientGroup.out_eq'] at this
      · exact (Tr.finiteParameterCharacter_eq_zero_of_notMem _ (fun w => q (fix.2 ((Ind.mackey (h i) (ptV k v).max (WeilDeligneTheory.max_smul _ (ptV k v).max) t.out.2 g).1.1 w).2)) _).symm
    exact ⟨fun y => one Y y ▸ ind, fun y => (ai _).1.unique ind y ▸ y₀⟩
  · let E : Fin 1 → Fld := fun _ => K
    obtain ⟨-, ex, all⟩ := R k 1 E (fun _ => h) (fun _ => AutomorphicTensorProduct.rank B) 0
    obtain ⟨r, as⟩ := ex ε hε
    obtain ⟨-, alg, cen, -⟩ := (all _ r).2 ε as
    obtain ⟨-, -, ⟨l⟩, c⟩ := C k 1 E (fun _ => B) fun _ => ⟨h, u⟩
    replace c (x : ℝ) := (c fun _ => x).2 _ r ((A k 1 E (fun _ => h) _ _ r).1 alg)
    obtain ⟨r₀, form⟩ := (c 0).2.1
    have key (x : ℝ) := (c x).1.exists.imp fun Y y => And.intro y (And.intro ((c x).2.2.2 Y y).1 (((c x).2.2.2 Y y).2 r₀ _ form (cen _)))
    obtain ⟨_, -, rk, Y₀, y₀, -, -, rfl, -⟩ := key 0
    refine ⟨Y₀, y₀.1, (rank_twist ..).symm.trans rk, fun x => ?_⟩
    obtain ⟨_, y, -, Y₁, y₁, -, -, rfl, ri⟩ := key x
    obtain rfl : Y₀ = Y₁ := eq_of_characterAt fun v g hg c => ((lift_trace l y₀).1 v (⟨g, hg⟩, c)).symm.trans ((lift_trace l y₁).1 v (⟨g, hg⟩, c))
    refine ⟨fun Y => ⟨fun ⟨m, r', ⟨e', as'⟩, y'⟩ => ?_, fun q => ⟨_, r, as, q ▸ y⟩⟩, ri⟩
    obtain ⟨e, as⟩ := as
    refine eq_of_characterAt fun v g hg c => ((y' l).1 v (⟨g, hg⟩, c)).symm.trans (.trans ?_ ((y l).1 v (⟨g, hg⟩, c)))
    refine Fintype.sum_equiv (e'.symm.trans e) _ _ fun p => ?_
    obtain ⟨p, rfl⟩ := e'.surjective p
    rw [diag_apply, diag_apply, Equiv.trans_apply, Equiv.symm_apply_apply, as, as']

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
