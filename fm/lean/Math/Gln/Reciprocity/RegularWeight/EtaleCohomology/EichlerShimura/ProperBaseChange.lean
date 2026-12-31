import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.GenericPointSpecialisation
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.FieldExtensionLimit
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ProjectiveSpace
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.FiniteMorphismPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.FiniteEtaleTraces
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.TraitValuationRing
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.GraphOfCover
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.IntegralPoints
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.ProjectiveProperBaseChange
open NearbyCycles
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
omit [Trait O K] in
theorem qp_of_isProj (A : IntegralModel₂ O K) (hp : IsProj A.f) : A.QP := ⟨A.M, A.f, 𝟙 _, hp, Category.id_comp _, inferInstance⟩
omit [Trait O K] in
theorem properBaseChange_of_isProj_of_pb (A : IntegralModel₂ O K) (hp : IsProj A.f) (h : A.HasProperBaseChange Λ) : UniversalPushforwardBaseChange Λ A.f := by
  have : IsQuasiCompactSeparated (Sp O) := ⟨inferInstance, inferInstance⟩
  have : IsProper A.f := hp.isProper
  have w : 𝟙 A.M ≫ A.f = A.f ≫ 𝟙 (Sp O) := by simp
  have : IsIso (pullback.lift (𝟙 A.M) A.f w) := by
    have e : pullback.lift (𝟙 A.M) A.f w ≫ pullback.fst A.f (𝟙 (Sp O)) = 𝟙 _ := pullback.lift_fst _ _ _
    have : IsIso (pullback.fst A.f (𝟙 (Sp O))) := inferInstance
    have : IsIso (pullback.lift (𝟙 A.M) A.f w ≫ pullback.fst A.f (𝟙 (Sp O))) := by rw [e]; infer_instance
    exact IsIso.of_isIso_comp_right _ (pullback.fst A.f (𝟙 (Sp O)))
  exact h (𝟙 (Sp O)) (𝟙 A.M) A.f w inferInstance inferInstance
theorem acycMap_specialFibre_incl (A : IntegralModel₂ O K) (hp : IsProj A.f) (h : A.HasProperBaseChange Λ) ⦃As : SmallScheme₂⦄ (i : As ⟶ A.M) (fs : As ⟶ Sp (ResidueField O))
    (sq : IsPullback i fs A.f (specMapOfRingHom₂ (residue O))) : AcycMap Λ i :=
  (properBaseChange_of_isProj_of_pb A hp h).pstalk O (𝟙 _) A.f (𝟙 _) i fs (IsPullback.id_horiz A.f) sq
theorem subsingleton_cohomology_of_isZero₃ {X : SmallScheme₂} {L : D Λ X} (h : IsZero L) (b : ℤ) : Subsingleton (EtaleHypercohomology L b) := by
  have hz : IsZero ((shiftFunctor (D Λ X) b).obj L) := (shiftFunctor (D Λ X) b).map_isZero h
  exact ⟨fun x y => hz.eq_of_tgt (Y := (derivedEtalePullback Λ (𝟙 X)).obj (done Λ X)) x y⟩
end EichlerShimuraIwahori.ProjectiveProperBaseChange
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.GenericFibreEquivariance
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K]
def genericCohomologyEquivPiece (p : PieceCalculus Λ) (A : IntegralModel₂ O K) (hB : Bdd (A.Ψ Λ)) (hP : (A.φΨ Λ).IsPush) (b : ℤ) :
    EtaleHypercohomology (done Λ A.G) b ≃ₗ[Λ] HS Λ A (TruncationPiece.all _) b :=
  (LinearEquiv.ofBijective ((A.φΨ Λ).actLinearMap b b) (hP.acyc b b (zero_add b))).symm.trans (UniversalPieceEquiv.eqv p hB b)
theorem genericCohomologyEquivPiece_act (p : PieceCalculus Λ) (A : IntegralModel₂ O K) (hB : Bdd (A.Ψ Λ)) (hP : (A.φΨ Λ).IsPush) (b : ℤ) (y : EtaleHypercohomology (A.Ψ Λ) b) :
    genericCohomologyEquivPiece p A hB hP b ((A.φΨ Λ).act y b) = (UniversalPieceEquiv.eps p hB).act y b := by
  unfold genericCohomologyEquivPiece
  rw [LinearEquiv.trans_apply, UniversalPieceEquiv.eqv_apply]
  congr 1
  exact (LinearEquiv.ofBijective ((A.φΨ Λ).actLinearMap b b) (hP.acyc b b (zero_add b))).symm_apply_apply y
theorem exists_y (A : IntegralModel₂ O K) (hP : (A.φΨ Λ).IsPush) (b : ℤ) (z : EtaleHypercohomology (done Λ A.G) b) :
    ∃ y : EtaleHypercohomology (A.Ψ Λ) b, (A.φΨ Λ).act y b = z :=
  ⟨_, (LinearEquiv.ofBijective ((A.φΨ Λ).actLinearMap b b) (hP.acyc b b (zero_add b))).apply_symm_apply z⟩
theorem genericCohomologyEquivPiece_naturality (p : PieceCalculus Λ) {A' A : IntegralModel₂ O K} (hB' : Bdd (A'.Ψ Λ)) (hP' : (A'.φΨ Λ).IsPush) (hB : Bdd (A.Ψ Λ))
    (hP : (A.φΨ Λ).IsPush) (a : A'.M ⟶ A.M) (d : A'.G ⟶ A.G) (w : d ≫ A.g = A'.g ≫ a)
    (hψ : (A'.φΨ Λ).comp (psi Λ a d w) (A'.g ≫ a) 0 = (DerivedArrowOver.u d).comp (A.φΨ Λ) (A'.g ≫ a) 0 w)
    (b : ℤ) (z : EtaleHypercohomology (done Λ A.G) b) :
    (TruncationPiece.lo (TruncationPiece.all A'.M) (TruncationPiece.all A.M) (psi Λ a d w)).act (genericCohomologyEquivPiece p A hB hP b z) b =
      genericCohomologyEquivPiece p A' hB' hP' b (puL Λ d b z) := by
  obtain ⟨y, rfl⟩ := exists_y A hP b z
  rw [genericCohomologyEquivPiece_act, UniversalPieceEquiv.act_nat p _ hB' hB (zero_add b)]
  have e1 : puL Λ d b ((A.φΨ Λ).act y b) = (A'.φΨ Λ).act ((psi Λ a d w).act y b) b := by
    show (DerivedArrowOver.u d).act ((A.φΨ Λ).act y b) b = _
    rw [DerivedArrowOver.act_act _ _ _ w (zero_add b) (zero_add b) (add_zero 0), ← hψ,
      ← DerivedArrowOver.act_act _ _ _ rfl (zero_add b) (zero_add b) (add_zero 0)]
  rw [e1, genericCohomologyEquivPiece_act]
theorem adm_all {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) : γ.Adm (TruncationPiece.all _) (TruncationPiece.all _) := by
  unfold WeightedCorrespondence.Adm
  rw [UniversalPieceEquiv.pre_all]
  intro y
  simp [TruncationPiece.all, ClosedPair.univ]
section
variable [Trait O K]
theorem genericCohomologyEquivPiece_op {l : ℕ} [CharZero K] (p : PieceCalculus Λ) (md : ModelProperties Λ l) (od : OpDef Λ l) (hl : IsUnit (l : O))
    (hL : LiftP O K) {A' A : IntegralModel₂ O K} (hB' : Bdd (A'.Ψ Λ)) (hP' : (A'.φΨ Λ).IsPush) (hB : Bdd (A.Ψ Λ))
    (hP : (A.φΨ Λ).IsPush) (γ : WeightedCorrespondence A' A) (hPB : A'.HasProperBaseChange Λ) (hw : ∀ x, γ.w x = 1) (b : ℤ)
    (T : EtaleHypercohomology (done Λ A'.G) b →ₗ[Λ] EtaleHypercohomology (done Λ A.G) b) (hT : IsPullPushOperator Λ (γ.e ≫ γ.d₁) (γ.e ≫ γ.d₂) b T)
    (z : EtaleHypercohomology (done Λ A'.G) b) :
    γ.op Λ (TruncationPiece.all _) (TruncationPiece.all _) b (genericCohomologyEquivPiece p A' hB' hP' b z) = genericCohomologyEquivPiece p A hB hP b (T z) := by
  obtain ⟨-, -, ⟨χ, -, h1, h2⟩, -, hop⟩ := od O K hl hL A' A γ hPB
  have hψ := ((md O K hl hL).2.2.2.1 γ.C A' γ.c₁ γ.d₁ γ.w₁).1
  have hBC : Bdd (γ.C.Ψ Λ) := ⟨0, ((md O K hl hL).1 γ.C).2.2.1⟩
  refine ((hop _ _ (adm_all γ) b _ _).1 ?_).symm
  obtain ⟨y0, rfl⟩ := exists_y A' hP' b z
  rw [genericCohomologyEquivPiece_act]
  have hc₂ := derivedPushArrow_push γ.c₂ hBC
  have hPP : Bdd (γ.PP Λ) := hc₂.bdd hBC
  obtain ⟨w0, hw0⟩ : ∃ w0 : EtaleHypercohomology (γ.PP Λ) b, (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)).act w0 b = (psi Λ γ.c₁ γ.d₁ γ.w₁).act y0 b :=
    ⟨_, (LinearEquiv.ofBijective ((derivedPushArrow γ.c₂ (γ.C.Ψ Λ)).actLinearMap b b) (hc₂.acyc b b (zero_add b))).apply_symm_apply _⟩
  unfold WeightedCorrespondence.IsOp
  rw [UniversalPieceEquiv.pre_all]
  refine ⟨UniversalPieceEquiv.eqv p hPP b w0, ?_, ?_⟩
  · rw [UniversalPieceEquiv.eqv_apply, UniversalPieceEquiv.act_nat p _ hBC hPP (zero_add b), UniversalPieceEquiv.act_nat p _ hBC hB' (zero_add b), hw0]
  · rw [UniversalPieceEquiv.eqv_apply, UniversalPieceEquiv.act_nat p _ hB hPP (zero_add b),
      ← UnitWeightTrace.gen trApi γ hw χ h1 h2 hψ b T hT y0 w0 hw0, genericCohomologyEquivPiece_act]
end
end EichlerShimuraIwahori.GenericFibreEquivariance
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.PieceOrderComparison
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem le_pre {X Y : SmallScheme₂} (g : Y ⟶ X) (s : TruncationPiece X) : (s.pre g).TruncationPieceLeOver g s :=
  fun _ => ⟨id, fun h _ => ⟨h, id, id⟩⟩
theorem cut_le_all (A : IntegralModel₂ O K) : (TruncationPiece.cut (spP A)).TruncationPieceLeOver (𝟙 _) (TruncationPiece.all A.M) := by
  intro y
  simp [TruncationPiece.cut, TruncationPiece.all, spP, ClosedPair.cl, ClosedPair.univ]
theorem all_le_all {X : SmallScheme₂} (g : X ⟶ X) : (TruncationPiece.all X).TruncationPieceLeOver g (TruncationPiece.all X) := by
  intro y
  simp [TruncationPiece.all, ClosedPair.univ]
theorem lo_dgo (p : PieceCalculus Λ) (A : IntegralModel₂ O K) (hB : Bdd (A.Ψ Λ)) (g : A.M ⟶ A.M) (φ : DerivedArrowOver g 0 (A.Ψ Λ) (A.Ψ Λ))
    (hg : (TruncationPiece.cut (spP A)).pre g = TruncationPiece.cut (spP A)) (b : ℤ) (x : HS Λ A (TruncationPiece.all _) b) :
    (TruncationPiece.lo (TruncationPiece.cut (spP A)) (TruncationPiece.cut (spP A)) φ).act (dgo Λ A (TruncationPiece.all _) (TruncationPiece.cut (spP A)) b x) b =
      dgo Λ A (TruncationPiece.all _) (TruncationPiece.cut (spP A)) b ((TruncationPiece.lo (TruncationPiece.all A.M) (TruncationPiece.all A.M) φ).act x b) := by
  have hl : (TruncationPiece.cut (spP A)).TruncationPieceLeOver g (TruncationPiece.cut (spP A)) := by
    have := le_pre g (TruncationPiece.cut (spP A))
    rwa [hg] at this
  show _ = (TruncationPiece.lo (TruncationPiece.cut (spP A)) (TruncationPiece.all A.M) (DerivedArrowOver.id (A.Ψ Λ))).act _ b
  show (TruncationPiece.lo (TruncationPiece.cut (spP A)) (TruncationPiece.cut (spP A)) φ).act
    ((TruncationPiece.lo (TruncationPiece.cut (spP A)) (TruncationPiece.all A.M) (DerivedArrowOver.id (A.Ψ Λ))).act x b) b = _
  rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id g) (zero_add b) (zero_add b) (add_zero 0),
    DerivedArrowOver.act_act _ _ _ (Category.id_comp g) (zero_add b) (zero_add b) (add_zero 0),
    p.comp g (Category.comp_id g) (add_zero 0) φ (DerivedArrowOver.id _) hl (cut_le_all A) hB hB hB,
    p.comp g (Category.id_comp g) (add_zero 0) (DerivedArrowOver.id _) φ (cut_le_all A) (all_le_all g) hB hB hB,
    DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
end EichlerShimuraIwahori.PieceOrderComparison
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.HeckeOperatorCongr
open NearbyCycles MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
theorem isHk_congr {C X' X : SmallScheme₂} {d₁ d₁' : C ⟶ X'} {d₂ d₂' : C ⟶ X} {b : ℤ}
    {T : EtaleHypercohomology (done Λ X') b →ₗ[Λ] EtaleHypercohomology (done Λ X) b} (h1 : d₁ = d₁') (h2 : d₂ = d₂') (h : IsPullPushOperator Λ d₁ d₂ b T) :
    IsPullPushOperator Λ d₁' d₂' b T := by
  subst h1; subst h2; exact h
end EichlerShimuraIwahori.HeckeOperatorCongr
namespace EichlerShimuraIwahori.V
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
theorem tGen_of (psp : PSp Λ l) (t1 : T1 Λ l) (pc : PieceCalculus Λ) (md : ModelProperties Λ l) (od : OpDef Λ l) (og : OperatorDiagonal Λ l)
    (gc : GcEx Λ l) (h1 : StA1 Λ l) : SpecialToGenericFibre Λ l := by
  intro O K _ _ _ _ _ hl hL ν n B S hs hp θ ok f b hk
  have hPBX : S.X.HasProperBaseChange Λ := (md O K hl hL).2.1 S.X S.qp
  have fam : Fam Λ S.U := ⟨hPBX, S.comm⟩
  have hB : Bdd (S.X.Ψ Λ) := ⟨0, ((md O K hl hL).1 S.X).2.2.1⟩
  have hP : (S.X.φΨ Λ).IsPush := ((md O K hl hL).1 S.X).2.2.2.1
  let Φ : EtaleHypercohomology (done Λ S.X.G) b ≃ₗ[Λ] HS Λ S.X (TruncationPiece.cut (spP S.X)) b :=
    (GenericFibreEquivariance.genericCohomologyEquivPiece pc S.X hB hP b).trans
      (LinearEquiv.ofBijective (dgo Λ S.X (TruncationPiece.all _) (TruncationPiece.cut (spP S.X)) b) (psp O K hl hL S.X hp b))
  have hΦ : ∀ z, Φ z = dgo Λ S.X (TruncationPiece.all _) (TruncationPiece.cut (spP S.X)) b (GenericFibreEquivariance.genericCohomologyEquivPiece pc S.X hB hP b z) := fun z => rfl
  obtain ⟨-, -, -, c4, -⟩ := h1 O K hl hL S.X
  have hrep : (ModelModification.refl Λ S.X).Reps (TruncationPiece.cut (spP S.X)) (AbstractPiece.cut Set.univ ∅) := by
    have hc : ((⊤ : (ModelModification.refl Λ S.X).B.M.Opens) : Set (ModelModification.refl Λ S.X).B.M)ᶜ = ∅ := by simp
    refine ⟨(c4 _).1, ?_, (c4 _).2, (c4 _).1⟩
    show (ModelModification.refl Λ S.X).Rep ((⊤ : (ModelModification.refl Λ S.X).B.M.Opens) : Set (ModelModification.refl Λ S.X).B.M)ᶜ ∅
    rw [hc]
    exact (c4 _).1
  have hstb : (AbstractPiece.cut (Set.univ : Set S.X.Pt) ∅).IsStablePiece S.U := fun g y' y _ => by simp [AbstractPiece.cut]
  have hinv : θ.Inv (AbstractPiece.cut Set.univ ∅) := fun y => by simp [AbstractPiece.cut]
  obtain ⟨ρc, hρc, -⟩ := (t1 O K hl hL S.X θ S.Gn S.U fam ok.2).1 (ModelModification.refl Λ S.X) _ _ b hrep hstb hinv
  have hkil := hk (ModelModification.refl Λ S.X) _ ρc hrep hρc
  obtain ⟨hpre, hth⟩ := (t1 O K hl hL S.X θ S.Gn S.U fam ok.2).2.2.2 _ _ b _ hrep hinv hρc.2
  let ρ : MvPolynomial (Option S.Gn) ℤ →+* Module.End Λ (EtaleHypercohomology (done Λ S.X.G) b) :=
    { toFun := fun x => Φ.symm.toLinearMap ∘ₗ ρc x ∘ₗ Φ.toLinearMap
      map_one' := LinearMap.ext fun z => by
        show Φ.symm (ρc 1 (Φ z)) = z
        rw [map_one]
        exact Φ.symm_apply_apply z
      map_mul' := fun x y => LinearMap.ext fun z => by
        show Φ.symm (ρc (x * y) (Φ z)) = Φ.symm (ρc x (Φ (Φ.symm (ρc y (Φ z)))))
        rw [map_mul]
        exact congrArg Φ.symm (congrArg (ρc x) (Φ.apply_symm_apply (ρc y (Φ z))).symm)
      map_zero' := LinearMap.ext fun z => by
        show Φ.symm (ρc 0 (Φ z)) = 0
        rw [map_zero]
        exact Φ.symm.map_zero
      map_add' := fun x y => LinearMap.ext fun z => by
        show Φ.symm (ρc (x + y) (Φ z)) = Φ.symm (ρc x (Φ z)) + Φ.symm (ρc y (Φ z))
        rw [map_add]
        exact Φ.symm.map_add _ _ }
  have hρ : ∀ x z, ρ x z = Φ.symm (ρc x (Φ z)) := fun x z => rfl
  have key : ∀ x (T : Module.End Λ (EtaleHypercohomology (done Λ S.X.G) b)), (∀ z, ρc x (Φ z) = Φ (T z)) → ρ x = T :=
    fun x T h => LinearMap.ext fun z => by rw [hρ, h, LinearEquiv.symm_apply_apply]
  refine ⟨ρ, fun g => ?_, key _ _ fun z => ?_, ?_⟩
  · obtain ⟨Gg, hr, hh, hkh, hw, eg, hg1, hg2⟩ :=
      (gc O K hl hL).1 S.X S.X (S.U g) (ModelModification.refl Λ S.X) (ModelModification.refl Λ S.X)
    obtain ⟨-, ⟨P, φ, τE, η, hφ, hτ, -, -⟩, -⟩ := od O K hl hL _ _ Gg hPBX
    have hT : IsPullPushOperator Λ (Gg.e ≫ Gg.d₁) (Gg.e ≫ Gg.d₂) b (trL hφ τE b ∘ₗ puL Λ (Gg.e ≫ Gg.d₁) b) :=
      ⟨P, φ, hφ, τE, hτ, rfl⟩
    have hX : ρ (MvPolynomial.X (some g)) = trL hφ τE b ∘ₗ puL Λ (Gg.e ≫ Gg.d₁) b := by
      refine key _ _ fun z => ?_
      have e0 : ρc (MvPolynomial.X (some g)) = Gg.op Λ (TruncationPiece.cut (spP S.X)) (TruncationPiece.cut (spP S.X)) b := by
        have := hρc.1 g Gg ⟨hr, hh, hkh⟩
        simpa using this
      have e3 := GenericFibreEquivariance.genericCohomologyEquivPiece_op pc md od hl hL hB hP hB hP Gg hPBX hw b _ hT z
      have e4 := LimitCellLowDegrees.op_dgo pc Gg hB hB ((og O K hl hL).2.1 _ _ Gg hPBX) (GenericFibreEquivariance.adm_all Gg)
        (LimitCellLowDegrees.adm_cut gc h1 hl hL Gg) b (GenericFibreEquivariance.genericCohomologyEquivPiece pc S.X hB hP b z)
      rw [e0]
      exact e4.symm.trans (congrArg (dgo Λ S.X (TruncationPiece.all _) (TruncationPiece.cut (spP S.X)) b) e3)
    rw [hX]
    have e1 : Gg.e ≫ Gg.d₁ = eg.hom ≫ (S.U g).d₁ := (Category.comp_id (Gg.e ≫ Gg.d₁)).symm.trans
      ((Category.assoc _ _ _).trans hg1)
    have e2 : Gg.e ≫ Gg.d₂ = eg.hom ≫ (S.U g).d₂ := (Category.comp_id (Gg.e ≫ Gg.d₂)).symm.trans
      ((Category.assoc _ _ _).trans hg2)
    have k := HeckeActionFunctoriality.isHk_comp_isIso eg.inv hT
    refine HeckeOperatorCongr.isHk_congr ?_ ?_ k
    · exact (congrArg (fun h => eg.inv ≫ h) e1).trans (Iso.inv_hom_id_assoc eg _)
    · exact (congrArg (fun h => eg.inv ≫ h) e2).trans (Iso.inv_hom_id_assoc eg _)
  · exact (hth (Φ z)).trans ((PieceOrderComparison.lo_dgo pc S.X hB θ.τ _ hpre b _).trans (congrArg
      (dgo Λ S.X (TruncationPiece.all _) (TruncationPiece.cut (spP S.X)) b)
      (GenericFibreEquivariance.genericCohomologyEquivPiece_naturality pc hB hP hB hP θ.τ θ.τG θ.w ((md O K hl hL).2.2.2.1 S.X S.X θ.τ θ.τG θ.w).1 b z)))
  · intro z
    obtain ⟨m, hm⟩ := hkil (Φ z)
    exact ⟨m, by rw [hρ, hm]; exact Φ.symm.map_zero⟩
end EichlerShimuraIwahori.V
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori
namespace ResidueFrobeniusLeg
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing
section loc
variable {R : Type} [CommRing R] [IsLocalRing R]
theorem natCast_residueField_eq_zero {p : ℕ} (hm : (p : R) ∈ maximalIdeal R) : ((p : ℕ) : Γ(Sp (ResidueField R), ⊤)) = 0 := by
  have h1 : ((p : ℕ) : ResidueField R) = 0 := by
    rw [← map_natCast (residue R)]; exact (residue_eq_zero_iff _).2 hm
  apply (Scheme.ΓSpecIso (CommRingCat.of (ResidueField R))).commRingCatIsoToRingEquiv.injective
  rw [map_natCast, map_zero]; exact h1
theorem frob_k {p r : ℕ} (hp : p.Prime) (hm : (p : R) ∈ maximalIdeal R) (x : ResidueField R) :
    (Spec.preimage (frob (Sp (ResidueField R)) p r hp (natCast_residueField_eq_zero hm))).hom x = x ^ p ^ r := by
  set G := frob (Sp (ResidueField R)) p r hp (natCast_residueField_eq_zero hm)
  set e := Scheme.ΓSpecIso (CommRingCat.of (ResidueField R))
  have h1 := Scheme.ΓSpecIso_naturality (Spec.preimage G)
  rw [Spec.map_preimage] at h1
  have h2 : e.hom (G.appTop (e.inv x)) = (Spec.preimage G).hom (e.hom (e.inv x)) :=
    congrArg (fun t => t.hom (e.inv x)) h1
  have h3 : G.appTop (e.inv x) = (e.inv x) ^ p ^ r := frob_appLE _ p r hp (natCast_residueField_eq_zero hm) ⊤ le_top _
  have h4 : e.hom (e.inv x) = x := by simp
  rw [h3, map_pow, h4] at h2
  exact h2.symm
end loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable (A : IntegralModel₂ O K) (s : TruncationPiece A.M)
abbrev spFib : SmallScheme₂ := pullback A.f (specMapOfRingHom₂ (residue O))
abbrev specialFibreIncl : spFib A ⟶ A.M := pullback.fst _ _
abbrev specialFibreProj : spFib A ⟶ Sp (ResidueField O) := pullback.snd _ _
def zCut : TopologicalSpace.Closeds (spFib A) :=
  ⟨(specialFibreIncl A).base ⁻¹' (s.t.T ∪ (s.Y : Set A.M)ᶜ),
    (s.t.cT.union s.Y.isOpen.isClosed_compl).preimage (specialFibreIncl A).base.hom.continuous⟩
abbrev cutSubscheme : SmallScheme₂ := (Scheme.IdealSheafData.vanishingIdeal (zCut A s)).subscheme
abbrev cutSubschemeIncl : cutSubscheme A s ⟶ spFib A := (Scheme.IdealSheafData.vanishingIdeal (zCut A s)).subschemeι
abbrev iota : cutSubscheme A s ⟶ A.M := cutSubschemeIncl A s ≫ specialFibreIncl A
abbrev cutPi : cutSubscheme A s ⟶ Sp (ResidueField O) := cutSubschemeIncl A s ≫ specialFibreProj A
instance instIsClosedImmersionSpmResidueFieldResidue : IsClosedImmersion (specMapOfRingHom₂ (residue O)) :=
  IsClosedImmersion.spec_of_surjective _ (residue_surjective (R := O))
instance : IsClosedImmersion (specialFibreIncl A) := inferInstance
instance : IsClosedImmersion (iota A s) := inferInstance
instance : IsProper (iota A s) := inferInstance
instance : IsQuasiCompactSeparated (cutSubscheme A s) := IsQuasiCompactSeparated.of_hom (iota A s)
theorem iota_f : iota A s ≫ A.f = cutPi A s ≫ specMapOfRingHom₂ (residue O) := by
  simp only [Category.assoc, pullback.condition]
theorem range_cutSubschemeIncl : Set.range (cutSubschemeIncl A s).base = (specialFibreIncl A).base ⁻¹' (s.t.T ∪ (s.Y : Set A.M)ᶜ) := by
  have := Scheme.IdealSheafData.range_subschemeι (Scheme.IdealSheafData.vanishingIdeal (zCut A s))
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
  exact this
theorem natCast_cut_eq_zero {p : ℕ} (hm : (p : O) ∈ maximalIdeal O) : ((p : ℕ) : Γ(cutSubscheme A s, ⊤)) = 0 := by
  rw [← map_natCast (cutPi A s).appTop.hom, natCast_residueField_eq_zero hm, map_zero]
variable {A s} {p : ℕ} (r : ℕ) (hp : p.Prime) (hm : (p : O) ∈ maximalIdeal O)
def cutFrobenius : cutSubscheme A s ⟶ cutSubscheme A s := frob (cutSubscheme A s) p r hp (natCast_cut_eq_zero A s hm)
theorem cutFrobenius_apply (z : cutSubscheme A s) : cutFrobenius r hp hm z = z := rfl
theorem cutFrobenius_comp_cutPi : cutFrobenius r hp hm ≫ cutPi A s = cutPi A s ≫ frob (Sp (ResidueField O)) p r hp (natCast_residueField_eq_zero hm) :=
  frob_sq _ _ _ (p ^ r) (frob_pt _ p r hp _) (frob_pt _ p r hp _) (frob_appLE _ p r hp _) (frob_appLE _ p r hp _)
theorem frob_comp_residue_comp_eq (σ : O ≃+* O) (hF : ∀ a : O, σ a ^ p ^ r - a ∈ maximalIdeal O) :
    frob (Sp (ResidueField O)) p r hp (natCast_residueField_eq_zero hm) ≫ specMapOfRingHom₂ (residue O) ≫ specMapOfRingHom₂ σ.toRingHom = specMapOfRingHom₂ (residue O) := by
  rw [← Spec.map_preimage (frob (Sp (ResidueField O)) p r hp (natCast_residueField_eq_zero hm)), ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a
  change (Spec.preimage (frob (Sp (ResidueField O)) p r hp (natCast_residueField_eq_zero hm))).hom (residue O (σ a)) = residue O a
  rw [frob_k hp hm, ← map_pow, ← sub_eq_zero, ← map_sub]
  exact (residue_eq_zero_iff _).2 (hF a)
variable (θ : V.SemilinearAutomorphism A)
def frobeniusTwistLeg : cutSubscheme A s ⟶ A.M := cutFrobenius r hp hm ≫ iota A s ≫ θ.τ
theorem frobeniusTwistLeg_apply (z : cutSubscheme A s) : frobeniusTwistLeg r hp hm θ z = θ.τ (iota A s z) := rfl
theorem frobeniusTwistLeg_comp_structureMap (hF : θ.Fr p r) : frobeniusTwistLeg r hp hm θ ≫ A.f = iota A s ≫ A.f := by
  have e1 : θ.τ ≫ A.f = A.f ≫ specMapOfRingHom₂ θ.σ.toRingHom := θ.ov
  have e2 : iota A s ≫ A.f = cutPi A s ≫ specMapOfRingHom₂ (residue O) := iota_f A s
  have e3 := cutFrobenius_comp_cutPi r hp hm (A := A) (s := s)
  have e4 := frob_comp_residue_comp_eq (K := K) r hp hm θ.σ hF.2.2
  calc frobeniusTwistLeg r hp hm θ ≫ A.f = cutFrobenius r hp hm ≫ (iota A s ≫ A.f) ≫ specMapOfRingHom₂ θ.σ.toRingHom := by
        simp only [frobeniusTwistLeg, Category.assoc, e1]
    _ = (cutFrobenius r hp hm ≫ cutPi A s) ≫ specMapOfRingHom₂ (residue O) ≫ specMapOfRingHom₂ θ.σ.toRingHom := by
        rw [e2]; simp only [Category.assoc]
    _ = cutPi A s ≫ (frob (Sp (ResidueField O)) p r hp (natCast_residueField_eq_zero hm) ≫ specMapOfRingHom₂ (residue O) ≫ specMapOfRingHom₂ θ.σ.toRingHom) := by
        rw [e3, Category.assoc]
    _ = iota A s ≫ A.f := by rw [e4, e2]
end ResidueFrobeniusLeg
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
namespace FramePrecomposition
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K]
variable {A : IntegralModel₂ O K}
theorem pt_comp {Ω Ω' : Type} [Field Ω] [Field Ω'] (h : Sp Ω' ⟶ Sp Ω) (y : Sp Ω ⟶ A.M) :
    (h ≫ y) (closedPoint Ω') = y (closedPoint Ω) := by
  show y (h (closedPoint Ω')) = _
  exact congrArg _ (Subsingleton.elim _ _)
theorem frm_pre (Y₀ : A.M.Opens) (hη : ((DerivedArrowOver.cartesianArrow Y₀.ι (A.Ψ Λ)).comp (A.eta Λ) Y₀.ι 0).IsCartesianOfDegree)
    {Ω Ω' : Type} [Field Ω] [Field Ω'] (h : Sp Ω' ⟶ Sp Ω) (y : Sp Ω ⟶ A.M)
    (hy : y (closedPoint Ω) ∈ Y₀) : A.frm Λ (h ≫ y) = (DerivedArrowOver.u h).comp (A.frm Λ y) (h ≫ y) 0 := by
  have hy' : (h ≫ y) (closedPoint Ω') ∈ Y₀ := by rw [pt_comp]; exact hy
  obtain ⟨v, hv⟩ := PointLiftFrameNaturality.lift_pt Y₀ (h ≫ y) hy'
  apply PointLiftFrameNaturality.comp_inj Y₀.ι (A.eta Λ) hη (h ≫ y) v hv
  rw [PointLiftFrameNaturality.frm_spec Y₀ hη (h ≫ y) hy',
    DerivedArrowOver.comp_assoc (DerivedArrowOver.u h) (A.frm Λ y) (A.eta Λ) (ef := h ≫ y) (fg := y) (efg := h ≫ y) (a := 0) (b := 0) (c := 0)
      rfl (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega),
    PointLiftFrameNaturality.frm_spec Y₀ hη y hy, DerivedArrowOver.cst_comp]
theorem isFr_pre (Y₀ : A.M.Opens) (hη : ((DerivedArrowOver.cartesianArrow Y₀.ι (A.Ψ Λ)).comp (A.eta Λ) Y₀.ι 0).IsCartesianOfDegree) (s : TruncationPiece A.M)
    {Ω Ω' : Type} [Field Ω] [Field Ω'] (h : Sp Ω' ⟶ Sp Ω) (y : Sp Ω ⟶ A.M) (hy : y (closedPoint Ω) ∈ Y₀)
    (e : DerivedArrowOver y 0 (done Λ (Sp Ω)) (s.ob (A.Ψ Λ))) (he : s.IsFr Λ y e) :
    s.IsFr Λ (h ≫ y) ((DerivedArrowOver.u h).comp e (h ≫ y) 0) := by
  obtain ⟨v, hv, a, c, ha, hc, hac⟩ := he
  have hv' : (h ≫ v) ≫ s.Y.ι = h ≫ y := by rw [Category.assoc, hv]
  refine ⟨h ≫ v, hv', (DerivedArrowOver.u h).comp a (h ≫ v) 0, (DerivedArrowOver.u h).comp c (h ≫ y) 0, ?_, ?_, ?_⟩
  · rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u h) a (s.res (A.Ψ Λ)) (ef := h ≫ v) (fg := y) (efg := h ≫ y) (a := 0) (b := 0) (c := 0)
      rfl hv hv' (by omega) (by omega) (by omega), ha]
  · rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u h) c (lc s.t (A.Ψ Λ)).ρ (ef := h ≫ y) (fg := y) (efg := h ≫ y) (a := 0) (b := 0) (c := 0)
      rfl (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega), hc, frm_pre Y₀ hη h y hy]
  · rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u h) a (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t (A.Ψ Λ))) (ef := h ≫ v) (fg := y) (efg := h ≫ y) (a := 0)
      (b := 0) (c := 0) rfl hv hv' (by omega) (by omega) (by omega), hac,
      DerivedArrowOver.comp_assoc (DerivedArrowOver.u h) c (lc s.t (A.Ψ Λ)).ι (ef := h ≫ y) (fg := y) (efg := h ≫ y) (a := 0) (b := 0) (c := 0)
      rfl (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega)]
    rfl
end FramePrecomposition
end EichlerShimuraIwahori
end
end
