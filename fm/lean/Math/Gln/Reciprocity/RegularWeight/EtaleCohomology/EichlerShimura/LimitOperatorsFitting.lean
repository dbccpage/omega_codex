import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.IntertwiningGenerators
import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.ExtensionByZero
import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.RelativeFrobenius
import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.IntegralPoints
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.KolchinFlag
section
open scoped TensorProduct Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace NearbyCycles.LimitOperatorRingHom
open EtaleCohomologyTheory EichlerShimuraIwahori.LimitCohomologyOperator EichlerShimuraIwahori.PullbackTraceAsOperator EichlerShimuraIwahori.EvaluationIntertwining
variable {l : ℕ} [Fact l.Prime] {X : SmallScheme₂} {Gn : Type} {Cr : Gn → SmallScheme₂} (d₁ d₂ : ∀ g, Cr g ⟶ X) (τ₀ : X ⟶ X) (i : ℕ)
def opA : Option Gn → Module.End ℤ_[l] (IntegralAdicCohomology l X i)
  | some g => opT (d₁ g) (d₂ g) i
  | none => pullbackOnLimit τ₀ i
section
variable [∀ g, IsFinite (d₂ g)] [∀ g, Etale (d₂ g)] (u : MvPolynomial Gn ℤ) (f : MvPolynomial (Option Gn) ℤ)
  (hρ : ∀ n : ℕ, ∃ ρ : MvPolynomial (Option Gn) ℤ →+* Module.End (ZMod (l ^ (n + 1))) (EtaleHypercohomology (done (ZMod (l ^ (n + 1))) X) i),
    (∀ g, MiddleDegreeVanishing.IsHecke (ZMod (l ^ (n + 1))) (d₁ g) (d₂ g) i (ρ (MvPolynomial.X (some g)))) ∧
    ρ (MvPolynomial.X none) = puL (ZMod (l ^ (n + 1))) τ₀ i ∧ KillsAfterInverting ρ (MvPolynomial.rename some u) f)
include hρ
theorem levelCohomologyEquiv_opA (n : ℕ) (o : Option Gn) (x : IntegralAdicCohomology l X i) :
    levelCohomologyEquiv X (n + 1) i ((opA d₁ d₂ τ₀ i o x).1 (n + 1)) = (hρ n).choose (MvPolynomial.X o) (levelCohomologyEquiv X (n + 1) i (x.1 (n + 1))) := by
  cases o with
  | some g =>
    obtain ⟨P, φ, hφ, τ, hτ, e⟩ := (hρ n).choose_spec.1 g
    change levelCohomologyEquiv X (n + 1) i ((opT (d₁ g) (d₂ g) i x).1 (n + 1)) = _
    rw [e, opT_coe_apply, levelCohomologyEquiv_tr _ _ _ hφ hτ, levelCohomologyEquiv_pull]
    rfl
  | none =>
    change levelCohomologyEquiv X (n + 1) i (((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull τ₀ (Zn l n) i) x).1 (n + 1)) = _
    rw [(hρ n).choose_spec.2.1, IntegralAdicCohomology.pull_apply, levelCohomologyEquiv_pull]

theorem commute_opA (a b : Option Gn) : Commute (opA (l := l) d₁ d₂ τ₀ i a) (opA d₁ d₂ τ₀ i b) := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun m => ?_)
  change ((opA d₁ d₂ τ₀ i a) ((opA d₁ d₂ τ₀ i b) x)).1 m = ((opA d₁ d₂ τ₀ i b) ((opA d₁ d₂ τ₀ i a) x)).1 m
  cases m with
  | zero =>
    have := TorsionEtaleCohomology.sub_zero (l := l) (X := X) i
    exact Subsingleton.elim _ _
  | succ n =>
    apply (levelCohomologyEquiv X (n + 1) i).injective
    rw [levelCohomologyEquiv_opA d₁ d₂ τ₀ i u f hρ, levelCohomologyEquiv_opA d₁ d₂ τ₀ i u f hρ, levelCohomologyEquiv_opA d₁ d₂ τ₀ i u f hρ, levelCohomologyEquiv_opA d₁ d₂ τ₀ i u f hρ,
      ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]

def limitOperatorHom : MvPolynomial (Option Gn) ℤ →+* Module.End ℤ_[l] (IntegralAdicCohomology l X i) :=
  evH (opA d₁ d₂ τ₀ i) (commute_opA d₁ d₂ τ₀ i u f hρ)

theorem limitOperatorHom_X (o : Option Gn) : limitOperatorHom (l := l) d₁ d₂ τ₀ i u f hρ (MvPolynomial.X o) = opA d₁ d₂ τ₀ i o := evH_apply_X _ _ _

theorem levelCohomologyEquiv_rhoA (n : ℕ) (P : MvPolynomial (Option Gn) ℤ) (x : IntegralAdicCohomology l X i) :
    levelCohomologyEquiv X (n + 1) i ((limitOperatorHom d₁ d₂ τ₀ i u f hρ P x).1 (n + 1)) =
      (hρ n).choose P (levelCohomologyEquiv X (n + 1) i (x.1 (n + 1))) := by
  induction P using MvPolynomial.induction_on generalizing x with
  | C z =>
    rw [eq_intCast MvPolynomial.C z, map_intCast, map_intCast, Module.End.intCast_apply, Module.End.intCast_apply, ← map_zsmul]
    rfl
  | add P Q hP hQ =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ← hP, ← hQ, ← map_add]
    rfl
  | mul_X P a hP =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, limitOperatorHom_X, hP, levelCohomologyEquiv_opA d₁ d₂ τ₀ i u f hρ]

theorem exists_monic_killing_limit_operator [Module.Finite ℤ_[l] (IntegralAdicCohomology l X i)] : ∃ Q : ℚ_[l][X], Q.Monic ∧ (∀ j < Q.natDegree, ‖Q.coeff j‖ < 1) ∧
    ∀ y : ℚ_[l] ⊗[ℤ_[l]] IntegralAdicCohomology l X i, (limitOperatorHom d₁ d₂ τ₀ i u f hρ f).baseChange ℚ_[l]
      (aeval ((limitOperatorHom d₁ d₂ τ₀ i u f hρ (MvPolynomial.rename some u)).baseChange ℚ_[l]) Q y) = 0 := by
  refine EichlerShimuraIwahori.KilledTensorLimit.exists_monic_baseChange_aeval_eq_zero _ _ ((Commute.all _ _).map (limitOperatorHom d₁ d₂ τ₀ i u f hρ)) (fun n => adicLimitProj (l := l) X i n)
    (fun x h => Subtype.ext (funext fun n => h n)) (fun n y hy => ?_) (fun x n => ?_)
  · cases n with
    | zero =>
      have := TorsionEtaleCohomology.sub_zero (l := l) (X := X) i
      exact Subsingleton.elim _ _
    | succ n =>
      apply (levelCohomologyEquiv X (n + 1) i).injective
      change levelCohomologyEquiv X (n + 1) i ((limitOperatorHom d₁ d₂ τ₀ i u f hρ _ y).1 (n + 1)) = levelCohomologyEquiv X (n + 1) i 0
      rw [levelCohomologyEquiv_rhoA]
      have hy' : y.1 (n + 1) = 0 := hy
      rw [hy', map_zero, map_zero]
  · cases n with
    | zero =>
      have := TorsionEtaleCohomology.sub_zero (l := l) (X := X) i
      exact ⟨0, Subsingleton.elim _ _⟩
    | succ n =>
      obtain ⟨m, hm⟩ := (hρ n).choose_spec.2.2 (levelCohomologyEquiv X (n + 1) i (x.1 (n + 1)))
      refine ⟨m, (levelCohomologyEquiv X (n + 1) i).injective ?_⟩
      rw [← map_pow, ← map_mul]
      change levelCohomologyEquiv X (n + 1) i ((limitOperatorHom d₁ d₂ τ₀ i u f hρ _ x).1 (n + 1)) = levelCohomologyEquiv X (n + 1) i 0
      rw [levelCohomologyEquiv_rhoA, hm, map_zero]
end
end NearbyCycles.LimitOperatorRingHom
end
end
section
open scoped TensorProduct Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace NearbyCycles.SystemOperatorRingHom
open EtaleCohomologyTheory EichlerShimuraIwahori.V EichlerShimuraIwahori.LimitCohomologyOperator EichlerShimuraIwahori.PullbackTraceAsOperator
variable {l : ℕ} [Fact l.Prime] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n₀ Bd : ℕ}
  (S : ExtremeCellSystem (K := K) ν n₀ Bd) (θ : EichlerShimuraIwahori.V.SemilinearAutomorphism S.X) (i : ℕ) (f : MvPolynomial (Option S.Gn) ℤ)
  (hρ : ∀ n : ℕ, KillsGenericFibreCohomology (ZMod (l ^ (n + 1))) S θ f i)
include hρ
def genericLimitOperatorHom : MvPolynomial (Option S.Gn) ℤ →+* Module.End ℤ_[l] (IntegralAdicCohomology l S.X.G i) :=
  LimitOperatorRingHom.limitOperatorHom (fun g => (S.U g).d₁) (fun g => (S.U g).d₂) θ.τG i S.u f hρ
theorem genericLimitOperatorHom_X_some (g : S.Gn) : genericLimitOperatorHom S θ i f hρ (MvPolynomial.X (some g)) = opT (S.U g).d₁ (S.U g).d₂ i :=
  LimitOperatorRingHom.limitOperatorHom_X (fun g => (S.U g).d₁) (fun g => (S.U g).d₂) θ.τG i S.u f hρ (some g)
theorem genericLimitOperatorHom_X_none : genericLimitOperatorHom S θ i f hρ (MvPolynomial.X none) = pullbackOnLimit θ.τG i :=
  LimitOperatorRingHom.limitOperatorHom_X (fun g => (S.U g).d₁) (fun g => (S.U g).d₂) θ.τG i S.u f hρ none
theorem exists_monic_kills_limit [Module.Finite ℤ_[l] (IntegralAdicCohomology l S.X.G i)] : ∃ Q : ℚ_[l][X], Q.Monic ∧ (∀ j < Q.natDegree, ‖Q.coeff j‖ < 1) ∧
    ∀ y : ℚ_[l] ⊗[ℤ_[l]] IntegralAdicCohomology l S.X.G i, (genericLimitOperatorHom S θ i f hρ f).baseChange ℚ_[l]
      (aeval ((genericLimitOperatorHom S θ i f hρ (MvPolynomial.rename some S.u)).baseChange ℚ_[l]) Q y) = 0 :=
  LimitOperatorRingHom.exists_monic_killing_limit_operator (fun g => (S.U g).d₁) (fun g => (S.U g).d₂) θ.τG i S.u f hρ
end NearbyCycles.SystemOperatorRingHom
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.QuotientEtaleFibreCount
open UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology EichlerShimuraIwahori.V EichlerShimuraIwahori.GenericFibrePoints EichlerShimuraIwahori.LevelCosetCount EichlerShimuraIwahori.LimitCohomologyOperator EichlerShimuraIwahori.CohomologyOperatorTransfer EichlerShimuraIwahori.PullbackTraceAsOperator EichlerShimuraIwahori.PullbackPointCard EtaleCohomologyTheory
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure EtaleCohomologyTheory.Van.trait_OP'
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {v : Over k w} {c : UnitarySimilitudeGroupType B C} {l : ℕ} [Fact l.Prime]

theorem card_single {S X X' : UnitarySimilitudeShimura.SmallScheme₃} (t : X ⟶ X') (x : S ⟶ X) (x' : S ⟶ X') :
    Nat.card {z : S ⟶ X // z ≫ t = x' ∧ z ≫ 𝟙 X = x} = if x ≫ t = x' then 1 else 0 := by
  split_ifs with h
  · rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨x, h, Category.comp_id x⟩, fun z => Subtype.ext (by simpa using z.2.2)⟩
  · rw [Nat.card_eq_zero]
    left
    exact ⟨fun z => h (by have h2 := z.2.2; rw [Category.comp_id] at h2; rw [← h2]; exact z.2.1)⟩

theorem smoothProjective_genericFibre (M : IwahoriLevelModel T E₀ K ψ v c) : SP (N - 1) M.S.X.fG :=
  ⟨M.sm, EtaleCohomologyTheory.IsProj.bc' M.proj _ M.S.X.sq⟩

def IdentityCorrespondences (M : IwahoriLevelModel T E₀ K ψ v c) : Option (LevelQuotient₂ M) → UnitarySimilitudeShimura.SmallScheme₃
  | none => pullback M.π M.π
  | some _ => GeometricLevelVariety T M.K'
def correspondenceFirstLeg (M : IwahoriLevelModel T E₀ K ψ v c) : ∀ o, IdentityCorrespondences M o ⟶ GeometricLevelVariety T M.K'
  | none => pullback.fst M.π M.π ≫ 𝟙 _
  | some q => tK T (rep M q) M.K' M.K' (admissible_of_mem_level M (rep_mem M q))
def correspondenceSecondLeg (M : IwahoriLevelModel T E₀ K ψ v c) : ∀ o, IdentityCorrespondences M o ⟶ GeometricLevelVariety T M.K'
  | none => pullback.snd M.π M.π ≫ 𝟙 _
  | some _ => 𝟙 _
def rq (M : IwahoriLevelModel T E₀ K ψ v c) : Option (LevelQuotient₂ M) → ℤ
  | none => 1
  | some _ => -1

theorem isFinite_correspondenceSecondLeg (M : IwahoriLevelModel T E₀ K ψ v c) (o : Option (LevelQuotient₂ M)) : IsFinite (correspondenceSecondLeg M o) := by
  cases o with
  | none =>
    have : IsFinite (pullback.snd M.π M.π) :=
      MorphismProperty.of_isPullback (P := @IsFinite) (IsPullback.of_hasPullback M.π M.π) M.fin
    exact (inferInstance : IsFinite (pullback.snd M.π M.π ≫ 𝟙 (GeometricLevelVariety T M.K')))
  | some q => exact (inferInstance : IsFinite (𝟙 (GeometricLevelVariety T M.K')))
theorem etale_correspondenceSecondLeg (M : IwahoriLevelModel T E₀ K ψ v c) (o : Option (LevelQuotient₂ M)) : Etale (correspondenceSecondLeg M o) := by
  cases o with
  | none =>
    have : Etale (pullback.snd M.π M.π) :=
      MorphismProperty.of_isPullback (P := @Etale) (IsPullback.of_hasPullback M.π M.π) M.et
    exact (inferInstance : Etale (pullback.snd M.π M.π ≫ 𝟙 (GeometricLevelVariety T M.K')))
  | some q => exact (inferInstance : Etale (𝟙 (GeometricLevelVariety T M.K')))

theorem I1 (M : IwahoriLevelModel T E₀ K ψ v c) [Fintype (LevelQuotient₂ M)] (hG : Function.Injective (NearbyCycles.IntegralModel₂.Pt.gen : M.S.X.Pt → _))
    (i : ℕ) : pullbackOnLimit (l := l) M.π i ∘ₗ trT M.π i =
      ∑ q : LevelQuotient₂ M, pullbackOnLimit (tK T (rep M q) M.K' M.K' (admissible_of_mem_level M (rep_mem M q))) i := by
  have hsp := smoothProjective_levelStructureMap M.smK'
  have := qs_of_sp_structureMap hsp
  have := locallyOfFiniteType_of_sp hsp
  have hG' := smoothProjective_genericFibre M
  have := qs_of_sp_structureMap hG'
  have := locallyOfFiniteType_of_sp hG'
  have := M.fin
  have := M.et
  have := isFinite_correspondenceSecondLeg M
  have := etale_correspondenceSecondLeg M
  have : IsFinite (pullback.snd M.π M.π ≫ 𝟙 (GeometricLevelVariety T M.K')) := isFinite_correspondenceSecondLeg M none
  have : Etale (pullback.snd M.π M.π ≫ 𝟙 (GeometricLevelVariety T M.K')) := etale_correspondenceSecondLeg M none
  rw [pull_as_op (yK T M.K') M.π, tr_as_op, compT (yK T M.K') M.S.X.fG (yK T M.K') M.π (𝟙 _) (𝟙 _) M.π
    (pullback.fst M.π M.π) (pullback.snd M.π M.π) (IsPullback.of_hasPullback _ _)]
  have key := transfer (l := l) (yK T M.K') (yK T M.K') (IdentityCorrespondences M) (correspondenceFirstLeg M) (correspondenceSecondLeg M) (rq M) (fun o => by
      cases o
      · change (pullback.fst M.π M.π ≫ 𝟙 (GeometricLevelVariety T M.K')) ≫ yK T M.K' = (pullback.snd M.π M.π ≫ 𝟙 (GeometricLevelVariety T M.K')) ≫ yK T M.K'
        rw [Category.comp_id, Category.comp_id]
        change _ ≫ pullback.snd _ _ = _ ≫ pullback.snd _ _
        rw [← M.ovπ, ← Category.assoc, pullback.condition, Category.assoc]
      · rename_i q
        change tK T (rep M q) M.K' M.K' (admissible_of_mem_level M (rep_mem M q)) ≫ yK T M.K' = 𝟙 (GeometricLevelVariety T M.K') ≫ yK T M.K'
        rw [towerTransition_comp_structureMap, Category.id_comp]) (fun x' x hx => ?_) i
  · rw [Fintype.sum_option] at key
    simp only [rq, correspondenceFirstLeg, correspondenceSecondLeg, one_smul, neg_smul, Finset.sum_neg_distrib] at key
    rw [← sub_eq_add_neg, sub_eq_zero] at key
    refine key.trans (Finset.sum_congr rfl fun q _ => ?_)
    exact (pull_as_op (yK T M.K') _ i).symm
  · obtain ⟨P, rfl⟩ := exists_eq_ptX M.smK' x hx
    rw [Fintype.sum_option]
    have h0 : Nat.card {z : UnitarySimilitudeShimura.Sp Qb ⟶ IdentityCorrespondences M none // z ≫ correspondenceFirstLeg M none = x' ∧ z ≫ correspondenceSecondLeg M none = ptX T M.K' P} =
        if x' ≫ M.π = ptX T M.K' P ≫ M.π then 1 else 0 := card_pullback_self_fibre M.π (ptX T M.K' P) x'
    have hq : ∀ q, Nat.card {z : UnitarySimilitudeShimura.Sp Qb ⟶ IdentityCorrespondences M (some q) // z ≫ correspondenceFirstLeg M (some q) = x' ∧ z ≫ correspondenceSecondLeg M (some q) = ptX T M.K' P} =
        if ptX T M.K' P ≫ tK T (rep M q) M.K' M.K' (admissible_of_mem_level M (rep_mem M q)) = x' then 1 else 0 :=
      fun q => card_single _ _ _
    rw [h0]
    simp only [hq]
    simp only [rq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, one_mul, neg_one_mul, Finset.sum_neg_distrib]
    rw [cnt_I1 M hG P x', add_neg_cancel]
end EichlerShimuraIwahori.QuotientEtaleFibreCount
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.ProjectionEtaleFibreCount
open UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology EichlerShimuraIwahori.V EichlerShimuraIwahori.GenericFibrePoints EichlerShimuraIwahori.IwahoriGaloisCompatibility EichlerShimuraIwahori.LevelCosetCount EichlerShimuraIwahori.QuotientEtaleFibreCount EichlerShimuraIwahori.LimitCohomologyOperator EichlerShimuraIwahori.CohomologyOperatorTransfer EichlerShimuraIwahori.PullbackTraceAsOperator EichlerShimuraIwahori.PullbackPointCard EtaleCohomologyTheory
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure EtaleCohomologyTheory.Van.trait_OP'
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {v : Over k w} {c : UnitarySimilitudeGroupType B C} {l : ℕ} [Fact l.Prime]

def deepLevelProjection (M : IwahoriLevelModel T E₀ K ψ v c) : GeometricLevelVariety T M.K' ⟶ M.S.X.G := M.π

theorem isFinite_pip (M : IwahoriLevelModel T E₀ K ψ v c) : IsFinite (deepLevelProjection M) := M.fin
theorem etale_pip (M : IwahoriLevelModel T E₀ K ψ v c) : Etale (deepLevelProjection M) := M.et
theorem pip_comp_genericStructureMap (M : IwahoriLevelModel T E₀ K ψ v c) : deepLevelProjection M ≫ M.S.X.fG = yK T M.K' := M.ovπ
theorem ptI_gen_eq_ptX_comp_pip (M : IwahoriLevelModel T E₀ K ψ v c) (P : T.Pt) : (M.ptI P).gen = ptX T M.K' P ≫ deepLevelProjection M := M.ptI_gen P

theorem Phi_eq (M : IwahoriLevelModel T E₀ K ψ v c) (i : ℕ) (y : (EtaleCohomologyTheory.W l).H M.S.X.G i) :
    Phi M i y = ofK T (EtaleCohomologyTheory.W l) i (SmallLevel M) ((EtaleCohomologyTheory.W l).pull (deepLevelProjection M) i y) := rfl

theorem indicator_pip_eq_sum (M : IwahoriLevelModel T E₀ K ψ v c) [Fintype (LevelQuotient₂ M)] (hG : Function.Injective (NearbyCycles.IntegralModel₂.Pt.gen : M.S.X.Pt → _))
    (P : T.Pt) (x' : UnitarySimilitudeShimura.Sp Qb ⟶ GeometricLevelVariety T M.K') :
    (if x' ≫ deepLevelProjection M = ptX T M.K' P ≫ deepLevelProjection M then (1 : ℤ) else 0) =
      ∑ q : LevelQuotient₂ M, if ptX T M.K' P ≫ tK T (rep M q) M.K' M.K' (admissible_of_mem_level M (rep_mem M q)) = x' then (1 : ℤ) else 0 :=
  cnt_I1 M hG P x'

def CorrespondenceLegs (M : IwahoriLevelModel T E₀ K ψ v c) : Option (LevelQuotient₂ M) → UnitarySimilitudeShimura.SmallScheme₃
  | none => pullback (deepLevelProjection M) (deepLevelProjection M)
  | some _ => GeometricLevelVariety T M.K'
def d1p (M : IwahoriLevelModel T E₀ K ψ v c) : ∀ o, CorrespondenceLegs M o ⟶ GeometricLevelVariety T M.K'
  | none => pullback.fst (deepLevelProjection M) (deepLevelProjection M) ≫ 𝟙 _
  | some q => tK T (rep M q) M.K' M.K' (admissible_of_mem_level M (rep_mem M q))
def d2p (M : IwahoriLevelModel T E₀ K ψ v c) : ∀ o, CorrespondenceLegs M o ⟶ GeometricLevelVariety T M.K'
  | none => pullback.snd (deepLevelProjection M) (deepLevelProjection M) ≫ 𝟙 _
  | some _ => 𝟙 _

theorem isFinite_d2p (M : IwahoriLevelModel T E₀ K ψ v c) (o : Option (LevelQuotient₂ M)) : IsFinite (d2p M o) := by
  cases o with
  | none =>
    have : IsFinite (pullback.snd (deepLevelProjection M) (deepLevelProjection M)) :=
      MorphismProperty.of_isPullback (P := @IsFinite) (IsPullback.of_hasPullback (deepLevelProjection M) (deepLevelProjection M)) (isFinite_pip M)
    exact (inferInstance : IsFinite (pullback.snd (deepLevelProjection M) (deepLevelProjection M) ≫ 𝟙 (GeometricLevelVariety T M.K')))
  | some q => exact (inferInstance : IsFinite (𝟙 (GeometricLevelVariety T M.K')))
theorem etale_d2p (M : IwahoriLevelModel T E₀ K ψ v c) (o : Option (LevelQuotient₂ M)) : Etale (d2p M o) := by
  cases o with
  | none =>
    have : Etale (pullback.snd (deepLevelProjection M) (deepLevelProjection M)) :=
      MorphismProperty.of_isPullback (P := @Etale) (IsPullback.of_hasPullback (deepLevelProjection M) (deepLevelProjection M)) (etale_pip M)
    exact (inferInstance : Etale (pullback.snd (deepLevelProjection M) (deepLevelProjection M) ≫ 𝟙 (GeometricLevelVariety T M.K')))
  | some q => exact (inferInstance : Etale (𝟙 (GeometricLevelVariety T M.K')))

theorem I1p (M : IwahoriLevelModel T E₀ K ψ v c) [Fintype (LevelQuotient₂ M)] (hG : Function.Injective (NearbyCycles.IntegralModel₂.Pt.gen : M.S.X.Pt → _))
    (i : ℕ) : pullbackOnLimit (l := l) (deepLevelProjection M) i ∘ₗ trT (deepLevelProjection M) i =
      ∑ q : LevelQuotient₂ M, pullbackOnLimit (tK T (rep M q) M.K' M.K' (admissible_of_mem_level M (rep_mem M q))) i := by
  have hsp := smoothProjective_levelStructureMap M.smK'
  have := qs_of_sp_structureMap hsp
  have := locallyOfFiniteType_of_sp hsp
  have hG' := smoothProjective_genericFibre M
  have := qs_of_sp_structureMap hG'
  have := locallyOfFiniteType_of_sp hG'
  have := isFinite_pip M
  have := etale_pip M
  have := isFinite_d2p M
  have := etale_d2p M
  have : IsFinite (pullback.snd (deepLevelProjection M) (deepLevelProjection M) ≫ 𝟙 (GeometricLevelVariety T M.K')) := isFinite_d2p M none
  have : Etale (pullback.snd (deepLevelProjection M) (deepLevelProjection M) ≫ 𝟙 (GeometricLevelVariety T M.K')) := etale_d2p M none
  rw [pull_as_op (yK T M.K') (deepLevelProjection M), tr_as_op, compT (yK T M.K') M.S.X.fG (yK T M.K') (deepLevelProjection M) (𝟙 _) (𝟙 _) (deepLevelProjection M)
    (pullback.fst (deepLevelProjection M) (deepLevelProjection M)) (pullback.snd (deepLevelProjection M) (deepLevelProjection M)) (IsPullback.of_hasPullback _ _)]
  have key := transfer (l := l) (yK T M.K') (yK T M.K') (CorrespondenceLegs M) (d1p M) (d2p M) (rq M) (fun o => by
      cases o
      · change (pullback.fst (deepLevelProjection M) (deepLevelProjection M) ≫ 𝟙 (GeometricLevelVariety T M.K')) ≫ yK T M.K' =
          (pullback.snd (deepLevelProjection M) (deepLevelProjection M) ≫ 𝟙 (GeometricLevelVariety T M.K')) ≫ yK T M.K'
        rw [Category.comp_id, Category.comp_id, ← pip_comp_genericStructureMap M, ← Category.assoc, pullback.condition, Category.assoc]
      · rename_i q
        change tK T (rep M q) M.K' M.K' (admissible_of_mem_level M (rep_mem M q)) ≫ yK T M.K' = 𝟙 (GeometricLevelVariety T M.K') ≫ yK T M.K'
        rw [towerTransition_comp_structureMap, Category.id_comp]) (fun x' x hx => ?_) i
  · rw [Fintype.sum_option] at key
    simp only [rq, d1p, d2p, one_smul, neg_smul, Finset.sum_neg_distrib] at key
    rw [← sub_eq_add_neg, sub_eq_zero] at key
    refine key.trans (Finset.sum_congr rfl fun q _ => ?_)
    exact (pull_as_op (yK T M.K') _ i).symm
  · obtain ⟨P, rfl⟩ := exists_eq_ptX M.smK' x hx
    rw [Fintype.sum_option]
    have h0 : Nat.card {z : UnitarySimilitudeShimura.Sp Qb ⟶ CorrespondenceLegs M none // z ≫ d1p M none = x' ∧ z ≫ d2p M none = ptX T M.K' P} =
        if x' ≫ deepLevelProjection M = ptX T M.K' P ≫ deepLevelProjection M then 1 else 0 := card_pullback_self_fibre (deepLevelProjection M) (ptX T M.K' P) x'
    have hq : ∀ q, Nat.card {z : UnitarySimilitudeShimura.Sp Qb ⟶ CorrespondenceLegs M (some q) // z ≫ d1p M (some q) = x' ∧
        z ≫ d2p M (some q) = ptX T M.K' P} =
        if ptX T M.K' P ≫ tK T (rep M q) M.K' M.K' (admissible_of_mem_level M (rep_mem M q)) = x' then 1 else 0 :=
      fun q => card_single _ _ _
    rw [h0]
    simp only [hq]
    simp only [rq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, one_mul, neg_one_mul, Finset.sum_neg_distrib]
    rw [indicator_pip_eq_sum M hG P x', add_neg_cancel]
end EichlerShimuraIwahori.ProjectionEtaleFibreCount
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.FixedVectorSurjectivity
open UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology EichlerShimuraIwahori.V EichlerShimuraIwahori.GenericFibrePoints EichlerShimuraIwahori.IwahoriGaloisCompatibility EichlerShimuraIwahori.LevelCosetCount EichlerShimuraIwahori.QuotientEtaleFibreCount EichlerShimuraIwahori.LimitCohomologyOperator EichlerShimuraIwahori.CohomologyOperatorTransfer EichlerShimuraIwahori.PullbackTraceAsOperator EtaleCohomologyTheory EichlerShimuraIwahori.IntertwiningBaseChange EichlerShimuraIwahori.ProjectionEtaleFibreCount
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure EtaleCohomologyTheory.Van.trait_OP'
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {v : Over k w} {c : UnitarySimilitudeGroupType B C} {l : ℕ} [Fact l.Prime]

theorem mem_fixedVectors_iff₃ {Γ R V : Type} [Group Γ] [Field R] [AddCommGroup V] [Module R V] {J : Subgroup Γ}
    {ρ : Γ →* Module.End R V} {x : V} : x ∈ subgroupFixedVectors J ρ ↔ ∀ a ∈ J, ρ a x = x := by
  rw [subgroupFixedVectors, Representation.mem_invariants]
  exact ⟨fun h a ha => h ⟨a, ha⟩, fun h a => h a.1 a.2⟩

theorem limit_eq_zero_of_isEmpty_points (M : IwahoriLevelModel T E₀ K ψ v c) (hP : IsEmpty T.Pt) (i : ℕ) (z : IntegralAdicCohomology l (GeometricLevelVariety T M.K') i) : z = 0 := by
  have hsp := smoothProjective_levelStructureMap M.smK'
  have := qs_of_sp_structureMap hsp
  have := locallyOfFiniteType_of_sp hsp
  have key := transfer (l := l) (yK T M.K') (yK T M.K') (fun _ : Unit => GeometricLevelVariety T M.K') (fun _ => 𝟙 _) (fun _ => 𝟙 _)
    (fun _ => 1) (fun _ => rfl) (fun x' x hx => (hP.false (exists_eq_ptX M.smK' x hx).choose).elim) i
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at key
  rw [opT_eq_comp, traceOnLimit_id (yK T M.K'), pullbackOnLimit_id, LinearMap.id_comp] at key
  exact LinearMap.congr_fun key z

theorem gen_pre {X Y : UnitarySimilitudeShimura.SmallScheme₃} (π : X ⟶ Y) {Q : Type} [Fintype Q] [Nonempty Q] (t : Q → (X ⟶ X)) (i : ℕ)
    (h : pullbackOnLimit (l := l) π i ∘ₗ trT π i = ∑ q, pullbackOnLimit (t q) i) (z : (EtaleCohomologyTheory.W l).H X i)
    (hinv : ∀ q, (EtaleCohomologyTheory.W l).pull (t q) i z = z) : ∃ y, (EtaleCohomologyTheory.W l).pull π i y = z := by
  have h1 := congrArg (bcR ℤ_[l] ℚ_[l] (IntegralAdicCohomology l X i)) h
  rw [map_sum, bcR_eq_baseChange, LinearMap.baseChange_comp] at h1
  have h2 : ∀ z' : ℚ_[l] ⊗[ℤ_[l]] IntegralAdicCohomology l X i, (pullbackOnLimit π i).baseChange ℚ_[l] ((trT π i).baseChange ℚ_[l] z') =
      ∑ q, (pullbackOnLimit (t q) i).baseChange ℚ_[l] z' := fun z' => by
    have := LinearMap.congr_fun h1 z'
    rw [LinearMap.sum_apply] at this
    exact this
  have h3 : (EtaleCohomologyTheory.W l).pull π i ((EtaleCohomologyTheory.W l).tr π i z) = ∑ q, (EtaleCohomologyTheory.W l).pull (t q) i z := h2 z
  have hc : (Fintype.card Q : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨(Fintype.card Q : ℚ_[l])⁻¹ • (EtaleCohomologyTheory.W l).tr π i z, ?_⟩
  rw [map_smul, h3, Finset.sum_congr rfl fun q _ => hinv q, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, inv_mul_cancel₀ hc, one_smul]
theorem gen_zero {X : UnitarySimilitudeShimura.SmallScheme₃} (i : ℕ) (h : ∀ t : IntegralAdicCohomology l X i, t = 0) (z : (EtaleCohomologyTheory.W l).H X i) : z = 0 := by
  have : ∀ z' : ℚ_[l] ⊗[ℤ_[l]] IntegralAdicCohomology l X i, z' = 0 := fun z' => by
    induction z' using TensorProduct.induction_on with
    | zero => rfl
    | tmul a t => rw [h t, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact this z

theorem pre_ex (M : IwahoriLevelModel T E₀ K ψ v c) (hGX : Function.Injective (NearbyCycles.IntegralModel₂.Pt.gen : M.S.X.Pt → _)) (i : ℕ)
    (z : (EtaleCohomologyTheory.W l).H (GeometricLevelVariety T M.K') i)
    (hinv : ∀ q : LevelQuotient₂ M, (EtaleCohomologyTheory.W l).pull (tK T (rep M q) M.K' M.K' (admissible_of_mem_level M (rep_mem M q))) i z = z) :
    ∃ y, (EtaleCohomologyTheory.W l).pull (deepLevelProjection M) i y = z := by
  by_cases hP : Nonempty T.Pt
  · obtain ⟨P₀⟩ := hP
    have := finite_levelQuotient M P₀
    have := Fintype.ofFinite (LevelQuotient₂ M)
    exact gen_pre (deepLevelProjection M) (fun q : LevelQuotient₂ M => tK T (rep M q) M.K' M.K' (admissible_of_mem_level M (rep_mem M q))) i (I1p (l := l) M hGX i) z hinv
  · rw [not_nonempty_iff] at hP
    exact ⟨0, (map_zero _).trans (gen_zero i (limit_eq_zero_of_isEmpty_points M hP i) z).symm⟩

theorem Phi_surj (M : IwahoriLevelModel T E₀ K ψ v c) (hGX : Function.Injective (NearbyCycles.IntegralModel₂.Pt.gen : M.S.X.Pt → _)) (L₀ : SmallLevel₂ T)
    (i : ℕ) (x : TowerCohomology₂ T (EtaleCohomologyTheory.W l) i) (hx : x ∈ subgroupFixedVectors K (RR (EtaleCohomologyTheory.weilCoh l) L₀)) : ∃ y, Phi M i y = x := by
  have h1 := mem_fixedVectors_iff₃.1 hx
  have hx' : x ∈ subgroupFixedVectors (SmallLevel M).K (RR (EtaleCohomologyTheory.weilCoh l) L₀) := mem_fixedVectors_iff₃.2 fun a ha => h1 a (M.le ha)
  refine (fix_range (EtaleCohomologyTheory.weilCoh l) L₀ (SmallLevel M) x hx').elim fun z hz => ?_
  refine (pre_ex M hGX i z fun q => ofLevel_injective₂ (EtaleCohomologyTheory.weilCoh l) (SmallLevel M) ?_).elim fun y hy =>
    ⟨y, (Phi_eq M i y).trans ((congrArg (ofK T (EtaleCohomologyTheory.W l) i (SmallLevel M)) hy).trans hz.symm)⟩
  exact (towerRep_ofLevel₂ (EtaleCohomologyTheory.weilCoh l) L₀ (rep M q) (SmallLevel M) (SmallLevel M) (admissible_of_mem_level M (rep_mem M q)) z).symm.trans
    ((congrArg (RR (EtaleCohomologyTheory.weilCoh l) L₀ (rep M q)) hz.symm).trans ((h1 _ (rep_mem M q)).trans hz))
end EichlerShimuraIwahori.FixedVectorSurjectivity
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.HeckeCoefficientCount
open UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology EichlerShimuraIwahori.V EichlerShimuraIwahori.GenericFibrePoints EichlerShimuraIwahori.LevelCosetCount EichlerShimuraIwahori.GenericPointsProperModel EichlerShimuraIwahori.HeckeFibreCount NearbyCycles.IntegralModel₂
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure EtaleCohomologyTheory.Van.trait_OP'
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {v : Over k w} {c : UnitarySimilitudeGroupType B C}

abbrev generatorHeckeFunction (M : IwahoriLevelModel T E₀ K ψ v c) (g : M.S.Gn) : UnitarySimilitudeGroupType B C → ℤ := IwahoriHeckeFunction K ψ c (M.eG g).1 (M.eG g).2

theorem hecke_single_ptI_eq_sum (M : IwahoriLevelModel T E₀ K ψ v c) (g : M.S.Gn) (F : Finset (UnitarySimilitudeGroupType B C ⧸ K))
    (hF : ∀ δ : UnitarySimilitudeGroupType B C ⧸ K, generatorHeckeFunction M g δ.out ≠ 0 → δ ∈ F) (P : T.Pt) (y' : M.S.X.Pt) :
    (M.S.U g).hk (Finsupp.single (M.ptI P) 1) y' =
      ∑ δ ∈ F, generatorHeckeFunction M g δ.out * if M.ptI (T.act P δ.out) = y' then 1 else 0 := by
  rw [M.hk g P, finsum_eq_sum_of_support_subset _ (s := F) ?_, Finsupp.finsetSum_apply]
  · refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  · intro δ hδ
    rw [Function.mem_support] at hδ
    exact hF δ fun h0 => hδ (by simp only [generatorHeckeFunction] at h0; rw [h0, zero_smul])

theorem hk_single_eq_zero_of_infinite (M : IwahoriLevelModel T E₀ K ψ v c) (g : M.S.Gn)
    (hinf : {δ : UnitarySimilitudeGroupType B C ⧸ K | generatorHeckeFunction M g δ.out ≠ 0}.Infinite) (P : T.Pt) :
    (M.S.U g).hk (Finsupp.single (M.ptI P) 1) = 0 := by
  rw [M.hk g P]
  refine finsum_of_infinite_support (hinf.mono fun δ hδ => ?_)
  rw [Function.mem_support]
  intro h0
  have := congrArg (fun f => f (M.ptI (T.act P δ.out))) h0
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, Finsupp.coe_zero, Pi.zero_apply] at this
  exact hδ this

theorem cnt_U (M : IwahoriLevelModel T E₀ K ψ v c) (g : M.S.Gn) (hGX : Function.Injective (Pt.gen : M.S.X.Pt → _))
    (hGC : Function.Injective (Pt.gen : (M.S.U g).C.Pt → _)) [UniversallyClosed (M.S.U g).C.f]
    (F : Finset (UnitarySimilitudeGroupType B C ⧸ K)) (hF : ∀ δ : UnitarySimilitudeGroupType B C ⧸ K, generatorHeckeFunction M g δ.out ≠ 0 → δ ∈ F) (P : T.Pt) (x' : Sp Qb ⟶ M.S.X.G) :
    (Nat.card {z : Sp Qb ⟶ (M.S.U g).C.G // z ≫ (M.S.U g).d₁ = x' ∧ z ≫ (M.S.U g).d₂ = (M.ptI P).gen} : ℤ) =
      ∑ δ ∈ F, generatorHeckeFunction M g δ.out * if (M.ptI (T.act P δ.out)).gen = x' then 1 else 0 := by
  rw [cnt_eq (M.S.U g) hGC hGX (M.ptI P) x']
  by_cases hx : ∃ y' : M.S.X.Pt, y'.gen = x'
  · obtain ⟨y', rfl⟩ := hx
    have e : Nat.card {z : {z : (M.S.U g).C.Pt // z.map (M.S.U g).c₂ (M.S.U g).o₂ = M.ptI P} //
        (z.1.map (M.S.U g).c₁ (M.S.U g).o₁).gen = y'.gen} =
        Nat.card {z : {z : (M.S.U g).C.Pt // z.map (M.S.U g).c₂ (M.S.U g).o₂ = M.ptI P} //
        z.1.map (M.S.U g).c₁ (M.S.U g).o₁ = y'} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun z => hGX.eq_iff)
    rw [e, ← hecke_single_apply_eq_card (M.S.U g) hGC, hecke_single_ptI_eq_sum M g F hF P y']
    refine Finset.sum_congr rfl fun δ _ => ?_
    simp only [hGX.eq_iff]
  · push Not at hx
    have e : Nat.card {z : {z : (M.S.U g).C.Pt // z.map (M.S.U g).c₂ (M.S.U g).o₂ = M.ptI P} //
        (z.1.map (M.S.U g).c₁ (M.S.U g).o₁).gen = x'} = 0 := by
      rw [Nat.card_eq_zero]; left; exact ⟨fun z => hx _ z.2⟩
    rw [e, Nat.cast_zero]
    exact (Finset.sum_eq_zero fun δ _ => by rw [if_neg (hx _), mul_zero]).symm
end EichlerShimuraIwahori.HeckeCoefficientCount
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.HeckeCorrespondenceEtale
open UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology EichlerShimuraIwahori.V EichlerShimuraIwahori.GenericFibrePoints EichlerShimuraIwahori.LevelCosetCount EichlerShimuraIwahori.QuotientEtaleFibreCount EichlerShimuraIwahori.HeckeCoefficientCount EichlerShimuraIwahori.LimitCohomologyOperator EichlerShimuraIwahori.CohomologyOperatorTransfer EichlerShimuraIwahori.PullbackTraceAsOperator EichlerShimuraIwahori.PullbackPointCard
  EichlerShimuraIwahori.GenericPointsProperModel EtaleCohomologyTheory NearbyCycles.IntegralModel₂
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure EtaleCohomologyTheory.Van.trait_OP'
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {v : Over k w} {c : UnitarySimilitudeGroupType B C} {l : ℕ} [Fact l.Prime]

section
variable (M : IwahoriLevelModel T E₀ K ψ v c) (g : M.S.Gn) (F : Finset (UnitarySimilitudeGroupType B C ⧸ K)) (K₀ : SmallLevel₂ T) (h1 : Adm T 1 K₀.K M.K')
  (hδ : ∀ δ ∈ F, Adm T δ.out K₀.K M.K')

abbrev pK : GeometricLevelVariety T K₀.K ⟶ M.S.X.G := tK T 1 K₀.K M.K' h1 ≫ M.π

def PulledBackCorrespondences : Option F → UnitarySimilitudeShimura.SmallScheme₃
  | none => pullback (M.S.U g).d₂ (pK M K₀ h1)
  | some _ => GeometricLevelVariety T K₀.K
def d1h : ∀ o, PulledBackCorrespondences M g F K₀ h1 o ⟶ M.S.X.G
  | none => pullback.fst (M.S.U g).d₂ (pK M K₀ h1) ≫ (M.S.U g).d₁
  | some δ => tK T δ.1.out K₀.K M.K' (hδ δ.1 δ.2) ≫ M.π
def d2h : ∀ o, PulledBackCorrespondences M g F K₀ h1 o ⟶ GeometricLevelVariety T K₀.K
  | none => pullback.snd (M.S.U g).d₂ (pK M K₀ h1) ≫ 𝟙 _
  | some _ => 𝟙 _
def rh : Option F → ℤ
  | none => 1
  | some δ => -generatorHeckeFunction M g δ.1.out

theorem isFinite_d2h (o : Option F) : IsFinite (d2h M g F K₀ h1 o) := by
  cases o with
  | none =>
    have : IsFinite (pullback.snd (M.S.U g).d₂ (pK M K₀ h1)) :=
      MorphismProperty.of_isPullback (P := @IsFinite) (IsPullback.of_hasPullback _ _) (M.S.U g).fin₂
    exact (inferInstance : IsFinite (pullback.snd (M.S.U g).d₂ (pK M K₀ h1) ≫ 𝟙 (GeometricLevelVariety T K₀.K)))
  | some q => exact (inferInstance : IsFinite (𝟙 (GeometricLevelVariety T K₀.K)))
theorem etale_d2h (o : Option F) : Etale (d2h M g F K₀ h1 o) := by
  cases o with
  | none =>
    have : Etale (pullback.snd (M.S.U g).d₂ (pK M K₀ h1)) :=
      MorphismProperty.of_isPullback (P := @Etale) (IsPullback.of_hasPullback _ _) (M.S.U g).et₂
    exact (inferInstance : Etale (pullback.snd (M.S.U g).d₂ (pK M K₀ h1) ≫ 𝟙 (GeometricLevelVariety T K₀.K)))
  | some q => exact (inferInstance : Etale (𝟙 (GeometricLevelVariety T K₀.K)))
end

theorem heckeT (M : IwahoriLevelModel T E₀ K ψ v c) (g : M.S.Gn) (hGX : Function.Injective (Pt.gen : M.S.X.Pt → _))
    (hGC : Function.Injective (Pt.gen : (M.S.U g).C.Pt → _)) [UniversallyClosed (M.S.U g).C.f]
    (F : Finset (UnitarySimilitudeGroupType B C ⧸ K)) (hF : ∀ δ : UnitarySimilitudeGroupType B C ⧸ K, generatorHeckeFunction M g δ.out ≠ 0 → δ ∈ F) (K₀ : SmallLevel₂ T)
    (h1 : Adm T 1 K₀.K M.K') (hδ : ∀ δ ∈ F, Adm T δ.out K₀.K M.K') (i : ℕ) :
    pullbackOnLimit (l := l) (pK M K₀ h1) i ∘ₗ opT (M.S.U g).d₁ (M.S.U g).d₂ i =
      ∑ δ : F, generatorHeckeFunction M g δ.1.out • pullbackOnLimit (tK T δ.1.out K₀.K M.K' (hδ δ.1 δ.2) ≫ M.π) i := by
  have hsp := smoothProjective_levelStructureMap K₀.sm
  have := qs_of_sp_structureMap hsp
  have := locallyOfFiniteType_of_sp hsp
  have hG' := smoothProjective_genericFibre M
  have := qs_of_sp_structureMap hG'
  have := locallyOfFiniteType_of_sp hG'
  have := M.fin
  have := M.et
  have := isFinite_d2h M g F K₀ h1
  have := etale_d2h M g F K₀ h1
  have : IsFinite (pullback.snd (M.S.U g).d₂ (pK M K₀ h1) ≫ 𝟙 (GeometricLevelVariety T K₀.K)) := isFinite_d2h M g F K₀ h1 none
  have : Etale (pullback.snd (M.S.U g).d₂ (pK M K₀ h1) ≫ 𝟙 (GeometricLevelVariety T K₀.K)) := etale_d2h M g F K₀ h1 none
  have hp : pK M K₀ h1 ≫ M.S.X.fG = yK T K₀.K := by
    rw [Category.assoc, M.ovπ]; exact towerTransition_comp_structureMap h1
  rw [pull_as_op (yK T K₀.K) (pK M K₀ h1), compT M.S.X.fG M.S.X.fG (yK T K₀.K) (pK M K₀ h1) (𝟙 _)
    (M.S.U g).d₁ (M.S.U g).d₂ (pullback.fst _ _) (pullback.snd _ _) (IsPullback.of_hasPullback _ _)]
  have key := transfer (l := l) M.S.X.fG (yK T K₀.K) (PulledBackCorrespondences M g F K₀ h1) (d1h M g F K₀ h1 hδ) (d2h M g F K₀ h1)
    (rh M g F) (fun o => by
      cases o
      · change (pullback.fst (M.S.U g).d₂ (pK M K₀ h1) ≫ (M.S.U g).d₁) ≫ M.S.X.fG =
          (pullback.snd (M.S.U g).d₂ (pK M K₀ h1) ≫ 𝟙 (GeometricLevelVariety T K₀.K)) ≫ yK T K₀.K
        rw [Category.comp_id, Category.assoc, (EichlerShimuraIwahori.GenericPointsProperModel.legs_comp_genericStructureMap (M.S.U g)).1, ← (EichlerShimuraIwahori.GenericPointsProperModel.legs_comp_genericStructureMap (M.S.U g)).2,
          ← Category.assoc, pullback.condition, Category.assoc, hp]
      · rename_i δ
        change (tK T δ.1.out K₀.K M.K' (hδ δ.1 δ.2) ≫ M.π) ≫ M.S.X.fG = 𝟙 (GeometricLevelVariety T K₀.K) ≫ yK T K₀.K
        rw [Category.assoc, M.ovπ, Category.id_comp]; exact towerTransition_comp_structureMap _) (fun x' x hx => ?_) i
  · rw [Fintype.sum_option] at key
    simp only [rh, d1h, d2h, one_smul, neg_smul, Finset.sum_neg_distrib] at key
    rw [← sub_eq_add_neg, sub_eq_zero] at key
    refine key.trans (Finset.sum_congr rfl fun δ _ => congrArg (generatorHeckeFunction M g δ.1.out • ·) ?_)
    exact (pull_as_op (yK T K₀.K) _ i).symm
  · obtain ⟨P, rfl⟩ := exists_eq_ptX K₀.sm x hx
    rw [Fintype.sum_option]
    have e0 : ptX T K₀.K P ≫ pK M K₀ h1 = (M.ptI P).gen := by
      rw [← Category.assoc, ptX_comp_tK, T.act_one, gen_pt]
    have h0 : (Nat.card {z : UnitarySimilitudeShimura.Sp Qb ⟶ PulledBackCorrespondences M g F K₀ h1 none // z ≫ d1h M g F K₀ h1 hδ none = x' ∧
        z ≫ d2h M g F K₀ h1 none = ptX T K₀.K P} : ℤ) =
        ∑ δ ∈ F, generatorHeckeFunction M g δ.out * if (M.ptI (T.act P δ.out)).gen = x' then 1 else 0 := by
      rw [← cnt_U M g hGX hGC F hF P x', ← e0]
      have := card_pullback_points (M.S.U g).d₂ (pK M K₀ h1) (M.S.U g).d₁ (ptX T K₀.K P) x'
      exact_mod_cast this
    have hq : ∀ δ : F, (Nat.card {z : UnitarySimilitudeShimura.Sp Qb ⟶ PulledBackCorrespondences M g F K₀ h1 (some δ) // z ≫ d1h M g F K₀ h1 hδ (some δ) = x' ∧
        z ≫ d2h M g F K₀ h1 (some δ) = ptX T K₀.K P} : ℤ) =
        if (M.ptI (T.act P δ.1.out)).gen = x' then 1 else 0 := fun δ => by
      have := card_single (tK T δ.1.out K₀.K M.K' (hδ δ.1 δ.2) ≫ M.π) (ptX T K₀.K P) x'
      rw [← Category.assoc, ptX_comp_tK, ← gen_pt] at this
      exact_mod_cast this
    rw [h0]
    simp only [hq]
    simp only [rh, neg_mul, Finset.sum_neg_distrib, one_mul]
    rw [Finset.sum_coe_sort F (fun δ => generatorHeckeFunction M g δ.out * if (M.ptI (T.act P δ.out)).gen = x' then 1 else 0),
      add_neg_cancel]
end EichlerShimuraIwahori.HeckeCorrespondenceEtale
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.HeckeEquivariantComparison
open UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology EichlerShimuraIwahori.V EichlerShimuraIwahori.GenericFibrePoints EichlerShimuraIwahori.GenericPointsProperModel EichlerShimuraIwahori.HeckeFibreCount EichlerShimuraIwahori.IwahoriGaloisCompatibility EichlerShimuraIwahori.LevelCosetCount EichlerShimuraIwahori.QuotientEtaleFibreCount EichlerShimuraIwahori.HeckeFiniteInfinite EichlerShimuraIwahori.HeckeCoefficientCount
  EichlerShimuraIwahori.HeckeCorrespondenceEtale EichlerShimuraIwahori.LimitCohomologyOperator EichlerShimuraIwahori.CohomologyOperatorTransfer EichlerShimuraIwahori.PullbackTraceAsOperator EtaleCohomologyTheory NearbyCycles.IntegralModel₂ EichlerShimuraIwahori.ProjectionEtaleFibreCount
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure EtaleCohomologyTheory.Van.trait_OP'
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {v : Over k w} {c : UnitarySimilitudeGroupType B C} {l : ℕ} [Fact l.Prime]

theorem opT_eq_zero_of_infinite_support (M : IwahoriLevelModel T E₀ K ψ v c) (g : M.S.Gn) (hGX : Function.Injective (Pt.gen : M.S.X.Pt → _))
    (hGC : Function.Injective (Pt.gen : (M.S.U g).C.Pt → _)) [UniversallyClosed (M.S.U g).C.f]
    [UniversallyClosed M.S.X.f] (hinf : {δ : UnitarySimilitudeGroupType B C ⧸ K | generatorHeckeFunction M g δ.out ≠ 0}.Infinite) (i : ℕ) :
    opT (l := l) (M.S.U g).d₁ (M.S.U g).d₂ i = 0 := by
  have hG' := smoothProjective_genericFibre M
  have := qs_of_sp_structureMap hG'
  have := locallyOfFiniteType_of_sp hG'
  have key := transfer (l := l) M.S.X.fG M.S.X.fG (fun _ : Unit => (M.S.U g).C.G) (fun _ => (M.S.U g).d₁)
    (fun _ => (M.S.U g).d₂) (fun _ => 1) (fun _ => by rw [(legs_comp_genericStructureMap (M.S.U g)).1, (legs_comp_genericStructureMap (M.S.U g)).2])
    (fun x' x hx => ?_) i
  · simpa using key
  · obtain ⟨y, rfl⟩ := gen_surj M.S.X x hx
    obtain ⟨P, rfl⟩ := M.ptI_surj y
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, Nat.cast_eq_zero]
    rw [cnt_eq (M.S.U g) hGC hGX (M.ptI P) x', Nat.card_eq_zero]
    left
    refine ⟨fun z => ?_⟩
    have h1 := hecke_single_apply_eq_card (M.S.U g) hGC (M.ptI P) (z.1.1.map (M.S.U g).c₁ (M.S.U g).o₁)
    rw [hk_single_eq_zero_of_infinite M g hinf P, Finsupp.coe_zero, Pi.zero_apply] at h1
    have h2 : 0 < Nat.card {z' : {z : (M.S.U g).C.Pt // z.map (M.S.U g).c₂ (M.S.U g).o₂ = M.ptI P} //
        z'.1.map (M.S.U g).c₁ (M.S.U g).o₁ = z.1.1.map (M.S.U g).c₁ (M.S.U g).o₁} := by
      have := fib_finite (M.S.U g) hGC (M.ptI P)
      rw [Nat.card_pos_iff]
      exact ⟨⟨z.1, rfl⟩, Subtype.finite⟩
    omega

theorem gen_hecke {X Y C' Z : UnitarySimilitudeShimura.SmallScheme₃} (π : X ⟶ Y) (d₁ d₂ : C' ⟶ Y) (t₁ : Z ⟶ X) {F : Type} [Fintype F] (t : F → (Z ⟶ X))
    (a : F → ℤ) (i : ℕ) (h : pullbackOnLimit (l := l) (t₁ ≫ π) i ∘ₗ opT d₁ d₂ i = ∑ δ, a δ • pullbackOnLimit (t δ ≫ π) i)
    (y : (EtaleCohomologyTheory.W l).H Y i) : (EtaleCohomologyTheory.W l).pull t₁ i ((EtaleCohomologyTheory.W l).pull π i ((EtaleCohomologyTheory.W l).tr d₂ i ((EtaleCohomologyTheory.W l).pull d₁ i y))) =
      ∑ δ, a δ • (EtaleCohomologyTheory.W l).pull (t δ) i ((EtaleCohomologyTheory.W l).pull π i y) := by
  have hT := congrArg (LinearMap.baseChangeHom ℤ_[l] ℚ_[l] _ _) h
  simp only [map_sum, map_zsmul, LinearMap.baseChangeHom_apply, LinearMap.baseChange_comp] at hT
  rw [opT_eq_comp, LinearMap.baseChange_comp] at hT
  have h2 : ∀ y' : ℚ_[l] ⊗[ℤ_[l]] IntegralAdicCohomology l Y i, (pullbackOnLimit (t₁ ≫ π) i).baseChange ℚ_[l] ((trT d₂ i).baseChange ℚ_[l]
      ((pullbackOnLimit d₁ i).baseChange ℚ_[l] y')) = ∑ δ, a δ • (pullbackOnLimit (t δ ≫ π) i).baseChange ℚ_[l] y' := fun y' => by
    have := LinearMap.congr_fun hT y'
    rw [LinearMap.sum_apply] at this
    exact this
  have h3 : (EtaleCohomologyTheory.W l).pull (t₁ ≫ π) i ((EtaleCohomologyTheory.W l).tr d₂ i ((EtaleCohomologyTheory.W l).pull d₁ i y)) =
      ∑ δ, a δ • (EtaleCohomologyTheory.W l).pull (t δ ≫ π) i y := h2 y
  simp only [(EtaleCohomologyTheory.weilCoh l).pull_comp, LinearMap.comp_apply] at h3
  exact h3
theorem gen_op0 {Y C' : UnitarySimilitudeShimura.SmallScheme₃} (d₁ d₂ : C' ⟶ Y) (i : ℕ) (h : opT (l := l) d₁ d₂ i = 0) (y : (EtaleCohomologyTheory.W l).H Y i) :
    (EtaleCohomologyTheory.W l).tr d₂ i ((EtaleCohomologyTheory.W l).pull d₁ i y) = 0 := by
  have := congrArg (LinearMap.baseChangeHom ℤ_[l] ℚ_[l] _ _) h
  rw [map_zero, LinearMap.baseChangeHom_apply, opT_eq_comp, LinearMap.baseChange_comp] at this
  exact LinearMap.congr_fun this y
theorem hecke_ofK_eq {W : Coh l} (hW : WeilCoh W) (i : ℕ) (L₀ K₁ K₀ : SmallLevel₂ T) (φ : UnitarySimilitudeGroupType B C → ℤ) (F : Finset (UnitarySimilitudeGroupType B C ⧸ K))
    (hF : ∀ δ : UnitarySimilitudeGroupType B C ⧸ K, φ δ.out ≠ 0 → δ ∈ F) (hle : K₁ ≤ K₀) (h1 : Adm T 1 K₀.K K₁.K)
    (hδ : ∀ δ ∈ F, Adm T δ.out K₀.K K₁.K) (x x' : LevelCohomology₃ T W i K₁)
    (e : W.pull (tK T 1 K₀.K K₁.K h1) i x' = ∑ δ : F, φ δ.1.out • W.pull (tK T δ.1.out K₀.K K₁.K (hδ δ.1 δ.2)) i x) :
    hk K (RR hW L₀) φ (ofK T W i K₁ x) = ofK T W i K₁ x' := by
  rw [hecke_apply_eq_sum _ _ F hF, ← ofLevel_transitionMap₂ K₁ K₀ hle x', ← Finset.sum_coe_sort F]
  change _ = ofK T W i K₀ (W.pull (tK T 1 K₀.K K₁.K h1) i x')
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [map_zsmul, towerRep_ofLevel₂ hW L₀ δ.1.out K₁ K₀ (hδ δ.1 δ.2)]
theorem gen_inf {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (ρ : UnitarySimilitudeGroupType B C →* Module.End ℚ_[l] V) (φ : UnitarySimilitudeGroupType B C → ℤ)
    (hinf : {δ : UnitarySimilitudeGroupType B C ⧸ K | φ δ.out ≠ 0}.Infinite) (x : V) : hk K ρ φ x = 0 := by
  by_cases hV : Subsingleton V
  · exact Subsingleton.elim _ _
  · rw [not_subsingleton_iff_nontrivial] at hV
    rw [hecke_eq_zero_of_infinite_support _ _ hinf, LinearMap.zero_apply]
theorem heckeP (M : IwahoriLevelModel T E₀ K ψ v c) (g : M.S.Gn) (hGX : Function.Injective (Pt.gen : M.S.X.Pt → _))
    (hGC : Function.Injective (Pt.gen : (M.S.U g).C.Pt → _)) [UniversallyClosed (M.S.U g).C.f]
    (F : Finset (UnitarySimilitudeGroupType B C ⧸ K)) (hF : ∀ δ : UnitarySimilitudeGroupType B C ⧸ K, generatorHeckeFunction M g δ.out ≠ 0 → δ ∈ F) (K₀ : SmallLevel₂ T)
    (h1 : Adm T 1 K₀.K M.K') (hδ : ∀ δ ∈ F, Adm T δ.out K₀.K M.K') (i : ℕ) :
    pullbackOnLimit (l := l) (tK T 1 K₀.K M.K' h1 ≫ deepLevelProjection M) i ∘ₗ opT (M.S.U g).d₁ (M.S.U g).d₂ i =
      ∑ δ : F, generatorHeckeFunction M g δ.1.out • pullbackOnLimit (tK T δ.1.out K₀.K M.K' (hδ δ.1 δ.2) ≫ deepLevelProjection M) i :=
  heckeT M g hGX hGC F hF K₀ h1 hδ i

theorem Phi_hecke (M : IwahoriLevelModel T E₀ K ψ v c) (g : M.S.Gn) (hGX : Function.Injective (Pt.gen : M.S.X.Pt → _))
    (hGC : Function.Injective (Pt.gen : (M.S.U g).C.Pt → _)) [UniversallyClosed (M.S.U g).C.f]
    [UniversallyClosed M.S.X.f] (L₀ : SmallLevel₂ T) (i : ℕ) (y : (EtaleCohomologyTheory.W l).H M.S.X.G i) :
    hk K (RR (EtaleCohomologyTheory.weilCoh l) L₀) (generatorHeckeFunction M g) (Phi M i y) =
      Phi M i ((EtaleCohomologyTheory.W l).tr (M.S.U g).d₂ i ((EtaleCohomologyTheory.W l).pull (M.S.U g).d₁ i y)) := by
  by_cases hfin : {δ : UnitarySimilitudeGroupType B C ⧸ K | generatorHeckeFunction M g δ.out ≠ 0}.Finite
  · have hF : ∀ δ : UnitarySimilitudeGroupType B C ⧸ K, generatorHeckeFunction M g δ.out ≠ 0 → δ ∈ hfin.toFinset := fun δ h => hfin.mem_toFinset.2 h
    refine (exists_level_le_forall_conj_mem (SmallLevel M) (hfin.toFinset.image Quotient.out)).elim fun K₀ h => ?_
    have h1 : Adm T 1 K₀.K M.K' := adm_one K₀.sm M.smK' h.1
    have hδ : ∀ δ ∈ hfin.toFinset, Adm T δ.out K₀.K M.K' := fun δ hδ =>
      ⟨K₀.sm, M.smK', h.2 _ (Finset.mem_image_of_mem _ hδ)⟩
    exact (congrArg (hk K (RR (EtaleCohomologyTheory.weilCoh l) L₀) (generatorHeckeFunction M g)) (Phi_eq M i y)).trans
      ((hecke_ofK_eq (EtaleCohomologyTheory.weilCoh l) i L₀ (SmallLevel M) K₀ (generatorHeckeFunction M g) _ hF h.1 h1 hδ _ _
        (gen_hecke (deepLevelProjection M) _ _ _ _ _ i (heckeP M g hGX hGC _ hF K₀ h1 hδ i) y)).trans (Phi_eq M i _).symm)
  · exact (gen_inf _ _ hfin _).trans ((congrArg (Phi M i)
      (gen_op0 _ _ i (opT_eq_zero_of_infinite_support (l := l) M g hGX hGC hfin i) y)).trans (map_zero _)).symm
end EichlerShimuraIwahori.HeckeEquivariantComparison
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.GenericFrobeniusInertia
open UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology EichlerShimuraIwahori.V EtaleCohomologyTheory
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure EtaleCohomologyTheory.Van.trait_OP'
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {v : Over k w} {c : UnitarySimilitudeGroupType B C} {l : ℕ} [Fact l.Prime]

theorem isUnit_l (hl : (l : Zb) ∉ v.P) : IsUnit ((l : ℕ) : ClosureValuationRing v.P) := by
  have := IsLocalization.map_units (ClosureValuationRing v.P) (⟨(l : Zb), hl⟩ : v.P.primeCompl)
  simpa using this

def g1 (M : IwahoriLevelModel T E₀ K ψ v c) (i : Fin N) : M.S.Gn := M.eG.symm (i.succ, false)
def g2 (M : IwahoriLevelModel T E₀ K ψ v c) (i : Fin N) : M.S.Gn := M.eG.symm (i.castSucc, true)
def cq (i : Fin N) : ℤ := (qw w : ℤ) ^ (N - 1 - (i : ℕ))

theorem genK_of_isFrob (hC : ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k], CoreT Λ l) (hL : NearbyCycles.LiftP (ClosureValuationRing v.P) Qb)
    (M : IwahoriLevelModel T E₀ K ψ v c) (hl : (l : Zb) ∉ v.P) (g : G) (hg : g ∈ loc k v.P) (hfr : IsFrob k v.P g⁻¹)
    (n : ℕ) (b : ℤ) : KillsGenericFibreCohomology (ZMod (l ^ (n + 1))) M.S (M.tw g hg)
      ((∏ i : Fin N, M.S.pol (g1 M i) (g2 M i) (cq (w := w) i)) ^ M.Bd) b := by
  obtain ⟨⟨p, r, hFr, -⟩, hcr⟩ := M.fr g hg hfr
  exact ((hC (ZMod (l ^ (n + 1))) l (n + 1)) (ClosureValuationRing v.P) Qb (isUnit_l hl) hL M.ν (N - 1) M.Bd M.S M.sm M.proj
    (M.tw g hg) p r (M.twistCondition g hg) hFr b).1 (Fin N) (g1 M) (g2 M) cq hcr

theorem genK_sub_one_pow_of_inertia (hC : ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k], CoreT Λ l) (hL : NearbyCycles.LiftP (ClosureValuationRing v.P) Qb)
    (M : IwahoriLevelModel T E₀ K ψ v c) (hl : (l : Zb) ∉ v.P) (g : G) (hg : g ∈ loc k v.P) (hi : g ∈ Ine v.P)
    (n : ℕ) (b : ℤ) : KillsGenericFibreCohomology (ZMod (l ^ (n + 1))) M.S (M.tw g hg) ((MvPolynomial.X none - 1) ^ M.Bd) b := by
  obtain ⟨hFr, hx⟩ := M.ine g hg hi
  exact ((hC (ZMod (l ^ (n + 1))) l (n + 1)) (ClosureValuationRing v.P) Qb (isUnit_l hl) hL M.ν (N - 1) M.Bd M.S M.sm M.proj
    (M.tw g hg) _ 0 (M.twistCondition g hg) hFr b).2 hx
end EichlerShimuraIwahori.GenericFrobeniusInertia
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.EllAdicOperatorRingHom
open UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology EichlerShimuraIwahori.V EtaleCohomologyTheory EichlerShimuraIwahori.LimitCohomologyOperator EichlerShimuraIwahori.PullbackTraceAsOperator EichlerShimuraIwahori.EvaluationIntertwining EichlerShimuraIwahori.IntertwiningBaseChange
section gen
variable {l : ℕ} [Fact l.Prime] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : NearbyCycles.TraitValuation O} {n₀ Bd : ℕ}
  (S : ExtremeCellSystem (K := K) ν n₀ Bd) (θ : EichlerShimuraIwahori.V.SemilinearAutomorphism S.X) (i : ℕ) (f : MvPolynomial (Option S.Gn) ℤ)
  (hρ : ∀ n : ℕ, KillsGenericFibreCohomology (ZMod (l ^ (n + 1))) S θ f i)
include hρ
def rationalCohomologyOperatorHom : MvPolynomial (Option S.Gn) ℤ →+* Module.End ℚ_[l] ((EtaleCohomologyTheory.W l).H S.X.G i) :=
  (bcR ℤ_[l] ℚ_[l] (IntegralAdicCohomology l S.X.G i)).comp (NearbyCycles.SystemOperatorRingHom.genericLimitOperatorHom S θ i f hρ)
theorem rationalCohomologyOperatorHom_X_some (g : S.Gn) (y : (EtaleCohomologyTheory.W l).H S.X.G i) : rationalCohomologyOperatorHom S θ i f hρ (MvPolynomial.X (some g)) y =
    (EtaleCohomologyTheory.W l).tr (S.U g).d₂ i ((EtaleCohomologyTheory.W l).pull (S.U g).d₁ i y) := by
  have e : (NearbyCycles.SystemOperatorRingHom.genericLimitOperatorHom S θ i f hρ (MvPolynomial.X (some g))).baseChange ℚ_[l] =
      (trT (S.U g).d₂ i).baseChange ℚ_[l] ∘ₗ (pullbackOnLimit (S.U g).d₁ i).baseChange ℚ_[l] := by
    rw [NearbyCycles.SystemOperatorRingHom.genericLimitOperatorHom_X_some, opT_eq_comp, LinearMap.baseChange_comp]
  exact LinearMap.congr_fun e y
theorem rationalCohomologyOperatorHom_X_none (y : (EtaleCohomologyTheory.W l).H S.X.G i) : rationalCohomologyOperatorHom S θ i f hρ (MvPolynomial.X none) y = (EtaleCohomologyTheory.W l).pull θ.τG i y := by
  have e : (NearbyCycles.SystemOperatorRingHom.genericLimitOperatorHom S θ i f hρ (MvPolynomial.X none)).baseChange ℚ_[l] = (pullbackOnLimit θ.τG i).baseChange ℚ_[l] := by
    rw [NearbyCycles.SystemOperatorRingHom.genericLimitOperatorHom_X_none]
  exact LinearMap.congr_fun e y
theorem exists_monic_rhoW_aeval_eq_zero (h : Module.Finite ℤ_[l] (IntegralAdicCohomology l S.X.G i)) : ∃ Q : ℚ_[l][X], Q.Monic ∧ (∀ j < Q.natDegree, ‖Q.coeff j‖ < 1) ∧
    ∀ y, rationalCohomologyOperatorHom S θ i f hρ f (aeval (rationalCohomologyOperatorHom S θ i f hρ (MvPolynomial.rename some S.u)) Q y) = 0 :=
  NearbyCycles.SystemOperatorRingHom.exists_monic_kills_limit S θ i f hρ
end gen
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure EtaleCohomologyTheory.Van.trait_OP'
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {v : Over k w} {c : UnitarySimilitudeGroupType B C} {l : ℕ} [Fact l.Prime]

theorem finite_limit_genericFibre (M : IwahoriLevelModel T E₀ K ψ v c) (i : ℕ) : Module.Finite ℤ_[l] (IntegralAdicCohomology l M.S.X.G i) :=
  (allFin_of_smoothProper (l := l) (EichlerShimuraIwahori.QuotientEtaleFibreCount.smoothProjective_genericFibre M)).fg i
end EichlerShimuraIwahori.EllAdicOperatorRingHom
end
end
