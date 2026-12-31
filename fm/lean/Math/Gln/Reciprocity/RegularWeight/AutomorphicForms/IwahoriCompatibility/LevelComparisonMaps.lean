import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriCompatibility.LimitSupport
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriCompatibility.TrivialDatum
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryAnnihilator.Defs
section
open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation MvPolynomial CategoryTheory
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel IxS sphericalHeckeMultiset IsSys)
open NonPolarizableAndCovers.X NonPolarizableAndCovers.X.P NonPolarizableAndCovers.EvaluationCompatibility
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace QuotientLevelMaps
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] {L : Fld} [NumberField L]
  [IsCMField L] {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {b : UltrafilterLevelFrame l E L J S} (V : ProfiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid)
theorem actionExtendZero_mkQ (k : ℕ) (y : b.W.LA.G b.LB.m) (v : V.X) :
    actionExtendZero b (V.q k).act y ((V.F k).mkQ v) = (V.F k).mkQ (actionExtendZero b V.act y v) := by
  unfold actionExtendZero
  split_ifs
  · rfl
  · exact (LinearMap.zero_apply _).trans (map_zero _).symm
theorem opF_mkQ (k : ℕ) (Z : Multiset (GLa L Rank.r)) (F : GLa L Rank.r → V.X) (g : GLa L Rank.r) :
    opF b (V.q k).act Z (fun g => (V.F k).mkQ (F g)) g = (V.F k).mkQ (opF b V.act Z F g) := by
  unfold opF
  rw [map_multiset_sum, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun x _ => actionExtendZero_mkQ V k _ _
theorem kil_q_of_le (n : ℕ) (hF : ∀ i, V.F i = maximalIdeal (PS E 0) ^ i • ⊤) (k : ℕ) (hk : k ≤ b.Λ.κ n) : IsAnnihilatedAtLevel b n (V.q k) := by
  unfold IsAnnihilatedAtLevel
  rw [eq_bot_iff, Submodule.smul_le]
  intro r hr m _
  induction m using Submodule.Quotient.induction_on with
  | H v =>
    rw [Submodule.mem_bot]
    refine (Submodule.Quotient.mk_smul (V.F k) r v).symm.trans ((Submodule.Quotient.mk_eq_zero (V.F k)).2 ?_)
    rw [hF]
    exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right hk hr) Submodule.mem_top
theorem red_val (k : ℕ) (x : (inducedModel b V.act).V) :
    inducedToFun (rationalToAdelicGL₅ L Rank.r) (levelGroupRep b (V.q k).act) ((inducedModelReduction b V k).hom x) = fun g => (V.F k).mkQ (inducedToFun _ _ x g) := rfl
variable {V} {n : ℕ} {ev : ∀ a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid, (levelInducedModule b n a).V →+ (GLa L Rank.r → a.X)} (hev : IsFunctionModel b n ev)
def bk (k : ℕ) (hK : IsAnnihilatedAtLevel b n (V.q k)) : (inducedModel b V.act).V →+ (levelInducedModule b n (V.q k)).V :=
  (eqv hev (V.q k) hK).symm.toAddMonoidHom.comp (inducedModelReduction b V k).hom.toLinearMap.toAddMonoidHom
theorem eqv_levelComparison (k : ℕ) (hK : IsAnnihilatedAtLevel b n (V.q k)) (x) : eqv hev (V.q k) hK (bk hev k hK x) = (inducedModelReduction b V k).hom x :=
  (eqv hev (V.q k) hK).apply_symm_apply _
theorem levelComparison_hecke (k : ℕ) (hK : IsAnnihilatedAtLevel b n (V.q k)) (Z : Multiset (GLa L Rank.r)) (φ : inducedModel b V.act ⟶ inducedModel b V.act)
    (hφ : IsOp b V.act Z φ) (t : MvPolynomial b.LB.IwahoriDoubleCoset₃ (b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E 0)) n))
    (ht : ∀ x, ev (V.q k) (t • x) = opF b (V.q k).act Z (ev (V.q k) x)) (x) :
    bk hev k hK (φ.hom x) = t • bk hev k hK x := by
  refine (eqv hev (V.q k) hK).injective (inducedToFun_inj (V.q k) ?_)
  refine (congrArg _ (eqv_levelComparison hev k hK _)).trans ?_
  refine Eq.trans ?_ (eqv_val hev _ hK _).symm
  refine Eq.trans ?_ (ht _).symm
  refine Eq.trans ?_ (congrArg (opF b (V.q k).act Z) ((eqv_val hev _ hK _).symm.trans (congrArg _ (eqv_levelComparison hev k hK x)))).symm
  refine (red_val V k _).trans (funext fun g => ?_)
  exact (congrArg (V.F k).mkQ (congrFun (hφ x) g)).trans (opF_mkQ V k Z _ g).symm
theorem levelComparison_transition (k : ℕ) (hK : IsAnnihilatedAtLevel b n (V.q k)) (hK1 : IsAnnihilatedAtLevel b n (V.q (k + 1))) (x) :
    bk hev k hK x = (Classicality.indMap b.W.P (b.W.Pk.𝒟.F n) (M := Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom (V.q (k + 1)))
      (M' := Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom (V.q k)) ⟨(V.tr k).1, fun δ w => (V.tr k).2 _ w⟩).hom (bk hev (k + 1) hK1 x) := by
  refine (eqv hev (V.q k) hK).injective (inducedToFun_inj (V.q k) ?_)
  refine (congrArg _ (eqv_levelComparison hev k hK x)).trans (funext fun g => ?_)
  refine Eq.trans ?_ (congrFun (eqv_val hev (V.q k) hK _) g).symm
  refine Eq.trans ?_ ((hev (V.q (k + 1)) hK1).2.2.2.2.2.2 (V.q k) (V.tr k) hK _ g).symm
  refine Eq.trans ?_ (congrArg (V.tr k).1 (congrFun ((eqv_val hev _ hK1 _).symm.trans (congrArg _ (eqv_levelComparison hev (k + 1) hK1 x))) g)).symm
  rfl
end
end QuotientLevelMaps
end NonPolarizableAndCovers
end
end
section
open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation MvPolynomial CategoryTheory
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel IxS sphericalHeckeMultiset IsSys)
open NonPolarizableAndCovers.X NonPolarizableAndCovers.X.P NonPolarizableAndCovers.EvaluationCompatibility NonPolarizableAndCovers.QuotientLevelMaps
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace CohomologyLevelMaps
theorem groupCohomologyMap_induces {Λ Γ : Type} [CommRing Λ] [Group Γ] {M M' : _root_.Rep.{0} Λ Γ} (u : M ⟶ M') (j : ℕ) :
    ArithmeticGroupCohomology.Induces (MonoidHom.id Γ) M M' u.hom.toLinearMap.toAddMonoidHom j (groupCohomologyMap u j).toAddMonoidHom :=
  AutomorphicCohomology.ModelFunctoriality.indMap_holds Λ Γ M M' u j
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] {L : Fld} [NumberField L]
  [IsCMField L] {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {b : UltrafilterLevelFrame l E L J S} {V : ProfiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid}
  {n : ℕ} {ev : ∀ a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid, (levelInducedModule b n a).V →+ (GLa L Rank.r → a.X)} (hev : IsFunctionModel b n ev)
theorem eqv_symm_equivariant (k : ℕ) (hK : IsAnnihilatedAtLevel b n (V.q k)) (γ : GLq L Rank.r) (x) :
    (eqv hev (V.q k) hK).symm.toAddMonoidHom ((inducedModel b (V.q k).act).ρ ((MonoidHom.id (GLq L Rank.r)) γ) x) =
      (levelInducedModule b n (V.q k)).ρ γ ((eqv hev (V.q k) hK).symm.toAddMonoidHom x) :=
  symm_rho hev _ hK γ x
set_option maxHeartbeats 2000000 in
theorem semi_ex (k : ℕ) (hK : IsAnnihilatedAtLevel b n (V.q k)) (j : ℕ) : ∃ β : groupCohomology (inducedModel b (V.q k).act) j →+ groupCohomology (levelInducedModule b n (V.q k)) j,
    ArithmeticGroupCohomology.Induces (MonoidHom.id _) (inducedModel b (V.q k).act) (levelInducedModule b n (V.q k)) (eqv hev (V.q k) hK).symm.toAddMonoidHom j β ∧
    ∀ (t : MvPolynomial b.LB.IwahoriDoubleCoset₃ (b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E 0)) n)) (t' : PS E 0),
      (∀ x, (eqv hev (V.q k) hK).symm (t' • x) = t • (eqv hev (V.q k) hK).symm x) → ∀ x, β (t' • x) = t • β x := by
  obtain ⟨β, h1, h2, -⟩ := ArithmeticGroupCohomology.semiMap (MvPolynomial b.LB.IwahoriDoubleCoset₃ (b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E 0)) n)) (PS E 0) (GLq L Rank.r) (GLq L Rank.r) (MonoidHom.id (GLq L Rank.r))
    (inducedModel b (V.q k).act) (levelInducedModule b n (V.q k)) (eqv hev (V.q k) hK).symm.toAddMonoidHom j (eqv_symm_equivariant hev k hK)
  exact ⟨β, h1, fun t t' h => h2 t t' h⟩
def modelToLevelCohomology (k : ℕ) (hK : IsAnnihilatedAtLevel b n (V.q k)) (j : ℕ) : groupCohomology (inducedModel b (V.q k).act) j →+ groupCohomology (levelInducedModule b n (V.q k)) j :=
  Classical.choose (semi_ex hev k hK j)
def beta (k : ℕ) (hK : IsAnnihilatedAtLevel b n (V.q k)) (j : ℕ) : groupCohomology (inducedModel b V.act) j →+ groupCohomology (levelInducedModule b n (V.q k)) j :=
  (modelToLevelCohomology hev k hK j).comp (groupCohomologyMap (inducedModelReduction b V k) j).toAddMonoidHom
theorem beta_ind (k : ℕ) (hK : IsAnnihilatedAtLevel b n (V.q k)) (j : ℕ) :
    ArithmeticGroupCohomology.Induces ((MonoidHom.id _).comp (MonoidHom.id _)) (inducedModel b V.act) (levelInducedModule b n (V.q k)) (bk hev k hK) j (beta hev k hK j) :=
  AutomorphicCohomology.InducedMapUniqueness.ind_comp (groupCohomologyMap_induces (inducedModelReduction b V k) j) (Classical.choose_spec (semi_ex hev k hK j)).1
theorem beta_smul (k : ℕ) (hK : IsAnnihilatedAtLevel b n (V.q k)) (j : ℕ) (c : PS E 0) (y) :
    beta hev k hK j (c • y) = (C (b.W.Pk.𝒟.s n c) : MvPolynomial b.LB.IwahoriDoubleCoset₃ _) • beta hev k hK j y := by
  show modelToLevelCohomology hev k hK j (groupCohomologyMap (inducedModelReduction b V k) j (c • y)) = _
  rw [map_smul]
  exact (Classical.choose_spec (semi_ex hev k hK j)).2 _ c (fun x => symm_smul hev _ hK c x) _
theorem modelToLevelCohomology_injective (k : ℕ) (hK : IsAnnihilatedAtLevel b n (V.q k)) (j : ℕ) : Function.Injective (modelToLevelCohomology hev k hK j) :=
  InducedScalarInjectivity.inj_inv ArithmeticGroupCohomology.semiMap (inducedModel b (V.q k).act) (levelInducedModule b n (V.q k)) (eqv hev (V.q k) hK).symm.toAddMonoidHom
    (eqv hev (V.q k) hK).toAddMonoidHom j (fun γ x => eqv_rho hev _ hK γ x) (fun x => (eqv hev (V.q k) hK).apply_symm_apply x)
    _ (Classical.choose_spec (semi_ex hev k hK j)).1
theorem beta_zero (k : ℕ) (hK : IsAnnihilatedAtLevel b n (V.q k)) (j : ℕ) (y) (h : beta hev k hK j y = 0) : groupCohomologyMap (inducedModelReduction b V k) j y = 0 :=
  modelToLevelCohomology_injective hev k hK j (h.trans (map_zero _).symm)
theorem beta_op (k : ℕ) (hK : IsAnnihilatedAtLevel b n (V.q k)) (j : ℕ) (Z : Multiset (GLa L Rank.r)) (φ : inducedModel b V.act ⟶ inducedModel b V.act)
    (hφ : IsOp b V.act Z φ) (t : MvPolynomial b.LB.IwahoriDoubleCoset₃ (b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E 0)) n))
    (ht : ∀ x, ev (V.q k) (t • x) = opF b (V.q k).act Z (ev (V.q k) x)) (y) :
    beta hev k hK j (groupCohomologyMap φ j y) = t • beta hev k hK j y :=
  DFunLike.congr_fun (AutomorphicCohomology.InducedMapUniqueness.ind_uniq (AutomorphicCohomology.InducedMapUniqueness.ind_comp (groupCohomologyMap_induces φ j) (beta_ind hev k hK j))
    (AutomorphicCohomology.InducedMapUniqueness.ind_comp (beta_ind hev k hK j) (InducedScalarInjectivity.smul_ind (levelInducedModule b n (V.q k)) j t)) (fun _ => rfl)
    (fun x => levelComparison_hecke hev k hK Z φ hφ t ht x)) y
theorem beta_tr (k : ℕ) (hK : IsAnnihilatedAtLevel b n (V.q k)) (hK1 : IsAnnihilatedAtLevel b n (V.q (k + 1))) (j : ℕ) (y) :
    beta hev k hK j y = groupCohomologyMap (Classicality.indMap b.W.P (b.W.Pk.𝒟.F n) (M := Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom (V.q (k + 1)))
      (M' := Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom (V.q k)) ⟨(V.tr k).1, fun δ w => (V.tr k).2 _ w⟩) j (beta hev (k + 1) hK1 j y) :=
  DFunLike.congr_fun (AutomorphicCohomology.InducedMapUniqueness.ind_uniq (beta_ind hev k hK j)
    (AutomorphicCohomology.InducedMapUniqueness.ind_comp (beta_ind hev (k + 1) hK1 j) (groupCohomologyMap_induces (Classicality.indMap b.W.P (b.W.Pk.𝒟.F n)
      (M := Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom (V.q (k + 1))) (M' := Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom (V.q k))
      ⟨(V.tr k).1, fun δ w => (V.tr k).2 _ w⟩) j)) (fun _ => rfl) (fun x => levelComparison_transition hev k hK hK1 x)) y
end
end CohomologyLevelMaps
end NonPolarizableAndCovers
end
end
