import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.OpenPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.StalkCriterion
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.CuttingOverValuationRing
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.OperatorCalculus
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.UniqueFactorisations
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.StalkStatements
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.IntegralPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.InverseRelation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.PushPullCalculus
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.TangentVectors
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.StrictlyHenselianDomains
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing PushforwardActionBijective PushforwardPieceComparison
variable (Λ : Type) [CommRing Λ] (l : ℕ)

namespace OpenOperatorIdentity
variable {Λ}
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem omega_comp_unit_eq (A : IntegralModel₂ O K) (s : TruncationPiece A.M) :
    (constantSheafToPiece Λ A s).comp (DerivedArrowOver.u s.Y.ι) s.Y.ι 0 = (pw Λ s (A.Ψ Λ)).comp (A.eta Λ) s.Y.ι 0 := by
  obtain ⟨r, hr⟩ := ((DerivedArrowOver.cst_isCartesianOfDegree _ : (DerivedArrowOver.u s.Y.ι : DerivedArrowOver s.Y.ι 0 (done Λ s.Y.toScheme) _).IsCartesianOfDegree).bij (𝟙 _) s.Y.ι (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((pw Λ s (A.Ψ Λ)).comp (A.eta Λ) s.Y.ι 0)
  exact Classical.epsilon_spec (p := fun ω => ω.comp (DerivedArrowOver.u s.Y.ι) s.Y.ι 0 = (pw Λ s (A.Ψ Λ)).comp (A.eta Λ) s.Y.ι 0)
    ⟨r, hr⟩

end OpenOperatorIdentity

theorem opU_of_pieceRestriction {k : ℕ} [Coef Λ l k] (hLo : PieceRestrictionNaturality Λ) (hR : PieceRestrictionSpecialFibre Λ l) (hPl : PieceRestrictionPull Λ l) (hPs : PieceRestrictionPush Λ l) :
    OpU Λ l := by
  intro O K _ _ _ _ _ hl hL A γ n s _ hPB hst hAdm
  have hP := pcApi Λ
  have hM := mdApi Λ l
  have hT : s.t.T' = ∅ := by rw [hst]; rfl
  have hΨ : Bdd (A.Ψ Λ) := ⟨0, ((hM O K hl hL).1 A).2.2.1⟩
  have hΨC : Bdd (γ.C.Ψ Λ) := ⟨0, ((hM O K hl hL).1 γ.C).2.2.1⟩
  have hW : Bdd (s.ob (A.Ψ Λ)) := by obtain ⟨a, ha⟩ := hΨ; exact ⟨a, (hP.bdd s a ha).1⟩
  have hX : Bdd ((s.pre γ.c₂).ob (γ.C.Ψ Λ)) := by obtain ⟨a, ha⟩ := hΨC; exact ⟨a, (hP.bdd _ a ha).1⟩
  have hW1 : Bdd ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ))) := (DerivedArrowOver.cart_isCartesianOfDegree γ.c₁ _).bdd hW
  have hPP : Bdd (γ.PP Λ) := (derivedPushArrow_push γ.c₂ hΨC).bdd hΨC
  refine ⟨pw Λ s (A.Ψ Λ), constantSheafToPiece Λ A s, OpenOperatorIdentity.omega_comp_unit_eq A s, hR hM hP O K hl hL A n s hst, ?_⟩
  intro Γ q hq hΓ JC eC heC κC hκC ρ β τ hτ hτω hρ
  have hpull := hPl hM hP O K hl hL A γ n s hPB hst hAdm Γ q hq hΓ eC heC κC hκC ρ β τ hτ hτω hρ
  have hJC : Bdd JC := heC.bdd_c3 (bounded_single₂ _)
  have hpush := hPs hM hP O K hl hL A γ n s hPB hst hAdm hJC _ _ hpull
  have hlo := hLo hP hT hT (OperatorPieceNaturality.le_refl s) (γ.tr Λ) hΨ hPP (𝟙 _) s.Y.ι (Category.id_comp _)
    (Category.comp_id _) (pullbackArrow₃ s.Y.ι (TruncationPiece.lo s s (γ.tr Λ))) (pullbackMap_comp_cart s.Y.ι _)
  rw [operatorArrow_def,
    comp_assoc_degree_zero _ (chosenDerivedPushMap γ.c₂ (correspondencePullbackArrow Λ γ s)) (chosenDerivedPushMap γ.c₂ ρ) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _),
    ← chosenDerivedPushMap_comp₂ γ.c₂ hX hW1 (correspondencePullbackArrow Λ γ s) ρ,
    comp_assoc_degree_zero (TruncationPiece.lo s s (γ.tr Λ)) (pushforwardPieceComparisonReverse Λ γ s) _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _),
    ← comp_assoc_degree_zero (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (A.Ψ Λ))) (TruncationPiece.lo s s (γ.tr Λ)) _ (Category.comp_id _) (Category.id_comp _)
      (Category.comp_id _) (Category.comp_id _),
    ← pullbackMap_comp_cart s.Y.ι (TruncationPiece.lo s s (γ.tr Λ)),
    comp_assoc_degree_zero (pullbackArrow₃ s.Y.ι (TruncationPiece.lo s s (γ.tr Λ))) (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (γ.PP Λ))) _ (Category.id_comp _) (Category.comp_id _)
      (Category.comp_id _) (Category.id_comp _),
    hpush,
    ← comp_assoc_degree_zero (pullbackArrow₃ s.Y.ι (TruncationPiece.lo s s (γ.tr Λ))) (pw Λ s (γ.PP Λ)) _ (Category.id_comp _) (Category.comp_id _)
      (Category.comp_id _) (Category.id_comp _),
    hlo,
    comp_assoc_degree_zero (pw Λ s (A.Ψ Λ)) (γ.tr Λ) _ (Category.comp_id _) (Category.id_comp _) (Category.comp_id _)
      (Category.comp_id _),
    chosenDerivedPushMap_comp₂ γ.c₂ hΨC (bounded_single₂ _) (γ.C.eta Λ) κC,
    ← comp_assoc_degree_zero (γ.tr Λ) (chosenDerivedPushMap γ.c₂ (γ.C.eta Λ)) (chosenDerivedPushMap γ.c₂ κC) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _)]
  rfl

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace OpenComparisonSteps
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
theorem restrict_comp_eq_pbm_opA_comp {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A : IntegralModel₂ O K} (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M)
    {N : D Λ A.M} (ι : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) N)
    (a : DerivedArrowOver (𝟙 s.Y.toScheme) 0 ((derivedEtalePullback Λ s.Y.ι).obj N) ((derivedEtalePullback Λ s.Y.ι).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N))))
    (ha : (pullbackArrow₃ s.Y.ι ι).comp a (𝟙 _) 0 = pullbackArrow₃ s.Y.ι ((γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ (pullbackArrow₃ γ.c₁ ι)) (𝟙 A.M) 0))
    {JF : D Λ γ.C.M} (κ : DerivedArrowOver (𝟙 γ.C.M) 0 ((derivedEtalePullback Λ γ.c₁).obj N) JF) (h1 : Bdd ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ))))
    (h2 : Bdd ((derivedEtalePullback Λ γ.c₁).obj N)) :
    (pullbackArrow₃ s.Y.ι ι).comp (a.comp (pullbackArrow₃ s.Y.ι (chosenDerivedPushMap γ.c₂ κ)) (𝟙 _) 0) (𝟙 _) 0 =
      pullbackArrow₃ s.Y.ι ((γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ ((pullbackArrow₃ γ.c₁ ι).comp κ (𝟙 _) 0)) (𝟙 _) 0) := by
  rw [← TransportAtComposition.asc (pullbackArrow₃ s.Y.ι ι) a _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _), ha,
    ← PushPullArrowCalculus.pullbackMap_comp₂, TransportAtComposition.asc _ _ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    ← PushPullArrowCalculus.chosenDerivedPushMap_comp γ.c₂ _ _ h1 h2]
theorem pbm_pbm_eq_zero {X Y V Vs : SmallScheme₂} (yι : Y ⟶ X) (v : V ⟶ Y) (vι : V ⟶ X) (hv : v ≫ yι = vι) (jse : Vs ⟶ V)
    [IsClosedImmersion jse] {W R : D Λ X} (B : DerivedArrowOver (𝟙 X) 0 W R)
    (hW : VanOn ((derivedEtalePullback Λ v).obj ((derivedEtalePullback Λ yι).obj W)) (Set.range jse)ᶜ)
    (hB : (DerivedArrowOver.cartesianArrow (jse ≫ vι) W).comp B (jse ≫ vι) 0 = 0) : pullbackArrow₃ v (pullbackArrow₃ yι B) = 0 := by
  apply PullbackArrowVanishing.zero_of_closed jse hW
  have hC := (DerivedArrowOver.cart_isCartesianOfDegree v ((derivedEtalePullback Λ yι).obj R)).comp (DerivedArrowOver.cart_isCartesianOfDegree yι R) (fg := vι) hv (add_zero 0)
  apply (hC.bij jse (jse ≫ vι) rfl 0 0 (add_zero 0) _).1
  show ((DerivedArrowOver.cartesianArrow jse _).comp (pullbackArrow₃ v (pullbackArrow₃ yι B)) jse 0).comp ((DerivedArrowOver.cartesianArrow v _).comp (DerivedArrowOver.cartesianArrow yι R) vι 0 hv) (jse ≫ vι) 0 =
    (0 : DerivedArrowOver jse 0 _ _).comp ((DerivedArrowOver.cartesianArrow v _).comp (DerivedArrowOver.cartesianArrow yι R) vι 0 hv) (jse ≫ vι) 0
  rw [DerivedArrowOver.zero_comp, TransportAtComposition.asc _ _ _ (Category.comp_id jse) (Category.id_comp vι) rfl,
    ← TransportAtComposition.asc (pullbackArrow₃ v (pullbackArrow₃ yι B)) (DerivedArrowOver.cartesianArrow v _) (DerivedArrowOver.cartesianArrow yι R) (Category.id_comp v) hv hv, PushPullArrowCalculus.pullbackMap_comp_cart,
    TransportAtComposition.asc (DerivedArrowOver.cartesianArrow v _) (pullbackArrow₃ yι B) (DerivedArrowOver.cartesianArrow yι R) (Category.comp_id v) (Category.id_comp yι) hv,
    PushPullArrowCalculus.pullbackMap_comp_cart, ← TransportAtComposition.asc (DerivedArrowOver.cartesianArrow v _) (DerivedArrowOver.cartesianArrow yι W) B hv (Category.comp_id yι) (Category.comp_id vι),
    ← TransportAtComposition.asc (DerivedArrowOver.cartesianArrow jse _) _ B rfl (Category.comp_id vι) (Category.comp_id _)]
  obtain ⟨τ, hτ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (jse ≫ vι) W).bij (𝟙 Vs) (jse ≫ vι) (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow jse _).comp ((DerivedArrowOver.cartesianArrow v _).comp (DerivedArrowOver.cartesianArrow yι W) vι 0 hv) (jse ≫ vι) 0)
  have hτ' : τ.comp (DerivedArrowOver.cartesianArrow (jse ≫ vι) W) (jse ≫ vι) 0 =
      (DerivedArrowOver.cartesianArrow jse _).comp ((DerivedArrowOver.cartesianArrow v _).comp (DerivedArrowOver.cartesianArrow yι W) vι 0 hv) (jse ≫ vι) 0 := hτ
  rw [← hτ', TransportAtComposition.asc τ _ B (Category.id_comp _) (Category.comp_id _) (Category.comp_id _), hB, DerivedArrowOver.comp_zero]
end OpenComparisonSteps
open IntegralModel₂ MiddleDegreeVanishing OpenComparisonSteps in
theorem partRed (Λ : Type) [CommRing Λ] (l : ℕ) : PartRed Λ l := by
  intro k _ O K _ _ _ _ _ hl hL A γ n s Z _ hY N ι hι a ha x hxZ V V' hV hV' hxV L S JF e he κ hκ hB
  have hP : PieceCalculus Λ := pcApi Λ
  have hM : ModelProperties Λ l := mdApi Λ l
  have hNb : Bdd N := hι.1
  have hΨ : Bdd (A.Ψ Λ) := ⟨0, ((hM O K hl hL).1 A).2.2.1⟩
  have hWb : Bdd (s.ob (A.Ψ Λ)) := CorrespondenceActionVanishing.bdd_ob_nearbyCycles hP s ((hM O K hl hL).1 A).2.2.1
  have h1 : Bdd ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ))) := BaseChangeArrow.bdd_pull _ hWb
  have h2 : Bdd ((derivedEtalePullback Λ γ.c₁).obj N) := BaseChangeArrow.bdd_pull _ hNb
  have hJF : Bdd JF := bdd_of_isExt0_of_bdd he (BaseChangeArrow.bdd_pull _ h2)
  have hVY : Set.range V.ι.base ⊆ Set.range s.Y.ι.base := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]; exact hV
  let v : V.toScheme ⟶ s.Y.toScheme := IsOpenImmersion.lift s.Y.ι V.ι hVY
  have hv : v ≫ s.Y.ι = V.ι := IsOpenImmersion.lift_fac _ _ _
  have hVmem : ∀ u : V.toScheme, V.ι.base u ∈ (V : Set A.M) := fun u ↦ by
    rw [← Scheme.Opens.range_ι]; exact ⟨u, rfl⟩
  have hev : ∀ u : V.toScheme, s.Y.ι.base (v.base u) = V.ι.base u := fun u ↦
    congrArg (fun f : V.toScheme ⟶ A.M ↦ f.base u) hv
  obtain ⟨x', hx'⟩ := LiftedPointFrames.lift_pt V (x ≫ s.Y.ι) hxV
  have hxv : x' ≫ v = x := by rw [← cancel_mono s.Y.ι, Category.assoc, hv, hx']
  apply PullbackArrowVanishing.cart_comp_eq_zero_of_factor x' v x hxv
  rw [← PullbackArrowVanishing.pbm_eq_zero_iff]
  have hU : SupportedUniversalFactorization.UnivAll (Z ∩ (s.Y : Set A.M))ᶜ ι := fun M hM' k ↦ CartesianArrowShift.univ_all hι.2.2 hM' k
  have hUY := SupportedUniversalFactorization.univAll_res s.Y.ι (T := (Z ∩ (s.Y : Set A.M))ᶜ) (TU := (s.Y.ι.base ⁻¹' Z)ᶜ)
    (fun u hu hz ↦ hu ⟨hz, by rw [← Scheme.Opens.range_ι]; exact ⟨u, rfl⟩⟩) hU
  have hUV := SupportedUniversalFactorization.univAll_res v (TU := (v.base ⁻¹' (s.Y.ι.base ⁻¹' Z))ᶜ) (fun u hu ↦ hu) hUY
  have hRc : VanOn (chosenDerivedPush γ.c₂ JF) ((V : Set A.M) ∩ Zᶜ) := by
    refine PushforwardFromOpen.van_push (WeightedCorrespondence.properBaseChange_leg₂ γ hY.pb) (derivedPushArrow_push γ.c₂ hJF) hJF ?_
    refine SupportedUniversalFactorization.vanOn_extensionByZero (γ.Γo V' V).ι he
      (TU := (γ.Γo V' V).ι.base ⁻¹' (γ.c₁.base ⁻¹' (Z ∩ (s.Y : Set A.M))ᶜ)) ?_
      (VanishingPullback.vanOn_pull _ (VanishingPullback.vanOn_pull _ hι.2.1))
    intro u hu hZ
    have hw : (γ.Γo V' V).ι.base u ∈ (γ.Γo V' V : Set γ.C.M) := by
      rw [← Scheme.Opens.range_ι]; exact ⟨u, rfl⟩
    have e2 := (LocalRelationsAssembly.relAll_of Λ l hM O K hl hL A γ n s Z hY ((γ.Γo V' V).ι.base u) (hV' hw.2) (hV hw.1)).1 hZ.1
    exact hu.2 e2
  have hMv : VanOn ((derivedEtalePullback Λ v).obj ((derivedEtalePullback Λ s.Y.ι).obj (chosenDerivedPush γ.c₂ JF))) (v.base ⁻¹' (s.Y.ι.base ⁻¹' Z))ᶜ := by
    refine PieceBoundedVanishing.van_mono (VanishingPullback.vanOn_pull v (VanishingPullback.vanOn_pull s.Y.ι hRc)) ?_
    intro u hu
    refine ⟨?_, hu⟩
    show s.Y.ι.base (v.base u) ∈ (V : Set A.M)
    rw [hev]; exact hVmem u
  apply (hUV hMv 0).1
  show (pullbackArrow₃ v (pullbackArrow₃ s.Y.ι ι)).comp (pullbackArrow₃ v (a.comp (pullbackArrow₃ s.Y.ι (chosenDerivedPushMap γ.c₂ κ)) (𝟙 _) 0)) (𝟙 _) 0 =
    (pullbackArrow₃ v (pullbackArrow₃ s.Y.ι ι)).comp 0 (𝟙 _) 0
  rw [DerivedArrowOver.comp_zero, ← PushPullArrowCalculus.pullbackMap_comp₂, restrict_comp_eq_pbm_opA_comp γ s ι a ha κ h1 h2]
  have hcl := SpecialFibreClosedImmersion.isClosedImmersion_jse S
  have hWY : VanOn (s.ob (A.Ψ Λ)) ((s.Y : Set A.M) ∩ s.t.Tᶜ) := CutVanishingPush.vanOn_ob_inter_compl hP s hΨ
  have hW : VanOn ((derivedEtalePullback Λ v).obj ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ)))) (Set.range S.jse.base)ᶜ := by
    refine PieceBoundedVanishing.van_mono (VanishingPullback.vanOn_pull v (VanishingPullback.vanOn_pull s.Y.ι hWY)) ?_
    intro u hu
    refine ⟨?_, ?_⟩
    · show s.Y.ι.base (v.base u) ∈ (s.Y : Set A.M)
      rw [hev]; exact hV (hVmem u)
    · show s.Y.ι.base (v.base u) ∉ s.t.T
      rw [hev, hY.ts]
      exact fun hT ↦ hu (SpecialFibreClosedImmersion.mem_range_jse S u hT)
  exact pbm_pbm_eq_zero s.Y.ι v V.ι hv S.jse _ hW hB
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

namespace ThomFactorVanishing
variable {Λ}
theorem calc_van {Cs Vs C M Y : SmallScheme₂} {g : Cs ⟶ C} {p : Cs ⟶ Vs} {c₂ : C ⟶ M} {v : Vs ⟶ M}
    (hsq : IsPullback g p c₂ v) (hbc : BCAlong Λ c₂ v) {yι : Y ⟶ M} (r : Vs ⟶ Y) (hr : r ≫ yι = v)
    {W Ψ : D Λ M} {W1 JC JF : D Λ C} (hW1 : Bdd W1) (hJC : Bdd JC)
    (opA : DerivedArrowOver (𝟙 M) 0 W (chosenDerivedPush c₂ W1)) (ρ : DerivedArrowOver (𝟙 C) 0 W1 JC) (a : DerivedArrowOver (𝟙 C) 0 W1 JF)
    (ϖ : DerivedArrowOver yι 0 ((derivedEtalePullback Λ yι).obj W) Ψ) (uk : DerivedArrowOver (𝟙 M) 0 Ψ (chosenDerivedPush c₂ JC))
    (hOp : (DerivedArrowOver.cartesianArrow yι W).comp (opA.comp (chosenDerivedPushMap c₂ ρ) (𝟙 M) 0) yι 0 = ϖ.comp uk yι 0)
    (ε : DerivedArrowOver v 0 (done Λ Vs) Ψ) (hεc : ε.IsCartesianOfDegree)
    (u₁ : DerivedArrowOver (𝟙 Vs) 0 (done Λ Vs) (chosenDerivedPush p ((derivedEtalePullback Λ g).obj JC)))
    (hu₁ : u₁.comp (BaseChangeArrow.derivedBaseChangeArrow hsq JC) v 0 = ε.comp uk v 0)
    {Q₁ : D Λ Cs} (hQ₁ : Bdd Q₁) (θG₁ : DerivedArrowOver (𝟙 Cs) 2 ((derivedEtalePullback Λ g).obj JC) Q₁)
    (θ₁ : DerivedArrowOver (𝟙 Vs) 2 (chosenDerivedPush p ((derivedEtalePullback Λ g).obj JC)) (chosenDerivedPush p Q₁))
    (hθ₁ : (derivedPushArrow p ((derivedEtalePullback Λ g).obj JC)).comp θ₁ p 2 = θG₁.comp (derivedPushArrow p Q₁) p 2)
    (c : DerivedArrowOver (𝟙 Cs) (-2) Q₁ ((derivedEtalePullback Λ g).obj JF))
    (hcf : pullbackArrow₃ g a = (pullbackArrow₃ g ρ).comp (θG₁.comp c (𝟙 Cs) 0) (𝟙 Cs) 0)
    (hvan : u₁.comp θ₁ (𝟙 _) 2 = 0) :
    (DerivedArrowOver.cartesianArrow v W).comp (opA.comp (chosenDerivedPushMap c₂ a) (𝟙 M) 0) v 0 = 0 := by
  have hχW := BaseChangeArrow.baseChangeMap_isCartesianOfDegree hsq hbc hW1
  have hχ₁ := BaseChangeArrow.baseChangeMap_isCartesianOfDegree hsq hbc hJC
  have hφW := derivedPushArrow_push p (BaseChangeArrow.bdd_pull g hW1)
  have hφZ₁ := derivedPushArrow_push p hQ₁
  obtain ⟨o', ho'⟩ := (hχW.bij (𝟙 Vs) v (Category.id_comp _) 0 0 (add_zero 0) ((derivedEtalePullback Λ v).obj W)).2
    ((DerivedArrowOver.cartesianArrow v W).comp opA v 0)
  simp only at ho'
  obtain ⟨φF, hφF⟩ := exists_isBC hsq (derivedPushArrow c₂ JF) (DerivedArrowOver.cartesianArrow g JF) (DerivedArrowOver.cartesianArrow v (chosenDerivedPush c₂ JF)) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨bA, hbA⟩ := (hφW 0 0 (add_zero 0) ((derivedEtalePullback Λ v).obj (chosenDerivedPush c₂ JF))).2 ((pullbackArrow₃ g a).comp φF p 0)
  simp only at hbA
  obtain ⟨cR, hcR⟩ := (hφZ₁ (-2) (-2) (zero_add _) ((derivedEtalePullback Λ v).obj (chosenDerivedPush c₂ JF))).2 (c.comp φF p (-2))
  simp only at hcR
  obtain ⟨w₁, hw₁⟩ := (hεc.bij (𝟙 Vs) v (Category.id_comp _) 0 0 (add_zero 0) ((derivedEtalePullback Λ v).obj W)).2
    ((DerivedArrowOver.tr W r yι v hr).comp ϖ v 0)
  simp only at hw₁
  have h1 : (BaseChangeArrow.derivedBaseChangeArrow hsq W1).comp (chosenDerivedPushMap c₂ a) v 0 = bA.comp (DerivedArrowOver.cartesianArrow v (chosenDerivedPush c₂ JF)) v 0 := by
    apply (hφW.bij v (g ≫ c₂) hsq.w.symm 0 0 (add_zero 0) (chosenDerivedPush c₂ JF)).1
    simp only
    rw [← DerivedArrowOver.comp_assoc (derivedPushArrow p _) (BaseChangeArrow.derivedBaseChangeArrow hsq _) (chosenDerivedPushMap c₂ a) (ef := g ≫ c₂) (fg := v) (efg := g ≫ c₂)
        (a := 0) (b := 0) (c := 0) hsq.w.symm (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega),
      BaseChangeArrow.baseChangeMap_spec hsq hW1,
      DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow g _) (derivedPushArrow c₂ _) (chosenDerivedPushMap c₂ a) (ef := g ≫ c₂) (fg := c₂) (efg := g ≫ c₂)
        (a := 0) (b := 0) (c := 0) rfl (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega),
      PushPullArrowCalculus.pushforwardMap_spec c₂ a hW1,
      ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow g _) a (derivedPushArrow c₂ JF) (ef := g) (fg := c₂) (efg := g ≫ c₂)
        (a := 0) (b := 0) (c := 0) (Category.comp_id _) (Category.id_comp _) rfl (by omega) (by omega) (by omega),
      ← PushPullArrowCalculus.pullbackMap_comp_cart g a,
      DerivedArrowOver.comp_assoc (pullbackArrow₃ g a) (DerivedArrowOver.cartesianArrow g JF) (derivedPushArrow c₂ JF) (ef := g) (fg := g ≫ c₂) (efg := g ≫ c₂)
        (a := 0) (b := 0) (c := 0) (Category.id_comp _) rfl rfl (by omega) (by omega) (by omega),
      ← hφF.w,
      ← DerivedArrowOver.comp_assoc (pullbackArrow₃ g a) φF (DerivedArrowOver.cartesianArrow v (chosenDerivedPush c₂ JF)) (ef := p) (fg := g ≫ c₂) (efg := g ≫ c₂)
        (a := 0) (b := 0) (c := 0) (Category.id_comp _) hsq.w.symm hsq.w.symm (by omega) (by omega) (by omega),
      ← hbA,
      DerivedArrowOver.comp_assoc (derivedPushArrow p _) bA (DerivedArrowOver.cartesianArrow v (chosenDerivedPush c₂ JF)) (ef := p) (fg := v) (efg := g ≫ c₂)
        (a := 0) (b := 0) (c := 0) (Category.comp_id _) (Category.id_comp _) hsq.w.symm (by omega) (by omega) (by omega)]
  have h2 : bA = (chosenDerivedPushMap p (pullbackArrow₃ g ρ)).comp (θ₁.comp cR (𝟙 Vs) 0) (𝟙 Vs) 0 := by
    apply (hφW 0 0 (add_zero 0) _).1
    simp only
    rw [hbA, hcf,
      DerivedArrowOver.comp_assoc (pullbackArrow₃ g ρ) (θG₁.comp c (𝟙 Cs) 0) φF (ef := 𝟙 Cs) (fg := p) (efg := p) (a := 0) (b := 0) (c := 0)
        (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (by omega) (by omega) (by omega),
      DerivedArrowOver.comp_assoc θG₁ c φF (ef := 𝟙 Cs) (fg := p) (efg := p) (a := 0) (b := -2) (c := 0)
        (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (by omega) (by omega) (by omega),
      ← hcR,
      ← DerivedArrowOver.comp_assoc θG₁ (derivedPushArrow p Q₁) cR (ef := p) (fg := p) (efg := p) (a := 2) (b := -2) (c := 0)
        (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega),
      ← hθ₁,
      DerivedArrowOver.comp_assoc (derivedPushArrow p _) θ₁ cR (ef := p) (fg := 𝟙 Vs) (efg := p) (a := 2) (b := 0) (c := 0)
        (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (by omega) (by omega) (by omega),
      ← DerivedArrowOver.comp_assoc (pullbackArrow₃ g ρ) (derivedPushArrow p _) (θ₁.comp cR (𝟙 Vs) 0) (ef := p) (fg := p) (efg := p) (a := 0) (b := 0)
        (c := 0) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega),
      ← PushPullArrowCalculus.pushforwardMap_spec p (pullbackArrow₃ g ρ) (BaseChangeArrow.bdd_pull g hW1),
      DerivedArrowOver.comp_assoc (derivedPushArrow p _) (chosenDerivedPushMap p (pullbackArrow₃ g ρ)) (θ₁.comp cR (𝟙 Vs) 0) (ef := p) (fg := 𝟙 Vs) (efg := p) (a := 0)
        (b := 0) (c := 0) (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (by omega) (by omega) (by omega)]
  have hB : o'.comp (chosenDerivedPushMap p (pullbackArrow₃ g ρ)) (𝟙 Vs) 0 = w₁.comp u₁ (𝟙 Vs) 0 := by
    apply (hχ₁.bij (𝟙 Vs) v (Category.id_comp _) 0 0 (add_zero 0) ((derivedEtalePullback Λ v).obj W)).1
    simp only
    rw [DerivedArrowOver.comp_assoc o' (chosenDerivedPushMap p (pullbackArrow₃ g ρ)) (BaseChangeArrow.derivedBaseChangeArrow hsq JC) (ef := 𝟙 Vs) (fg := v) (efg := v) (a := 0) (b := 0)
        (c := 0) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (by omega) (by omega) (by omega),
      ← BaseChangeArrow.rpm_comp_baseChange hsq ρ hW1 hJC,
      ← DerivedArrowOver.comp_assoc o' (BaseChangeArrow.derivedBaseChangeArrow hsq W1) (chosenDerivedPushMap c₂ ρ) (ef := v) (fg := v) (efg := v) (a := 0) (b := 0) (c := 0)
        (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega),
      ho',
      DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow v W) opA (chosenDerivedPushMap c₂ ρ) (ef := v) (fg := 𝟙 M) (efg := v) (a := 0) (b := 0) (c := 0)
        (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (by omega) (by omega) (by omega),
      ← DerivedArrowOver.tr_comp_cart_eq_cart W r yι v hr,
      DerivedArrowOver.comp_assoc (DerivedArrowOver.tr W r yι v hr) (DerivedArrowOver.cartesianArrow yι W) (opA.comp (chosenDerivedPushMap c₂ ρ) (𝟙 M) 0) (ef := v) (fg := yι) (efg := v)
        (a := 0) (b := 0) (c := 0) hr (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega),
      hOp,
      ← DerivedArrowOver.comp_assoc (DerivedArrowOver.tr W r yι v hr) ϖ uk (ef := v) (fg := yι) (efg := v) (a := 0) (b := 0) (c := 0)
        hr (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega),
      ← hw₁,
      DerivedArrowOver.comp_assoc w₁ ε uk (ef := v) (fg := v) (efg := v) (a := 0) (b := 0) (c := 0)
        (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega),
      ← hu₁,
      ← DerivedArrowOver.comp_assoc w₁ u₁ (BaseChangeArrow.derivedBaseChangeArrow hsq JC) (ef := 𝟙 Vs) (fg := v) (efg := v) (a := 0) (b := 0) (c := 0)
        (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (by omega) (by omega) (by omega)]
  rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow v W) opA (chosenDerivedPushMap c₂ a) (ef := v) (fg := 𝟙 M) (efg := v) (a := 0) (b := 0) (c := 0)
      (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (by omega) (by omega) (by omega),
    ← ho',
    DerivedArrowOver.comp_assoc o' (BaseChangeArrow.derivedBaseChangeArrow hsq W1) (chosenDerivedPushMap c₂ a) (ef := v) (fg := v) (efg := v) (a := 0) (b := 0) (c := 0)
      (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega),
    h1, h2,
    ← DerivedArrowOver.comp_assoc o' ((chosenDerivedPushMap p (pullbackArrow₃ g ρ)).comp (θ₁.comp cR (𝟙 Vs) 0) (𝟙 Vs) 0) (DerivedArrowOver.cartesianArrow v (chosenDerivedPush c₂ JF)) (ef := 𝟙 Vs)
      (fg := v) (efg := v) (a := 0) (b := 0) (c := 0) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (by omega) (by omega) (by omega),
    ← DerivedArrowOver.comp_assoc o' (chosenDerivedPushMap p (pullbackArrow₃ g ρ)) (θ₁.comp cR (𝟙 Vs) 0) (ef := 𝟙 Vs) (fg := 𝟙 Vs) (efg := 𝟙 Vs) (a := 0)
      (b := 0) (c := 0) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (by omega) (by omega) (by omega),
    hB,
    DerivedArrowOver.comp_assoc w₁ u₁ (θ₁.comp cR (𝟙 Vs) 0) (ef := 𝟙 Vs) (fg := 𝟙 Vs) (efg := 𝟙 Vs) (a := 0) (b := 0) (c := 0)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (by omega) (by omega) (by omega),
    ← DerivedArrowOver.comp_assoc u₁ θ₁ cR (ef := 𝟙 Vs) (fg := 𝟙 Vs) (efg := 𝟙 Vs) (a := 2) (b := 0) (c := 0)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (by omega) (by omega) (by omega),
    hvan]
  simp only [DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero]
end ThomFactorVanishing


theorem partB_of_thomClassFactorization (hO : OpU Λ l) (hCV : CsVan Λ l) (hP : ThomClassFactorization Λ l) : PartB Λ l := by
  intro k _ O K _ _ _ _ _ hl hL A γ n s Z _ hY N ι hι V V' hV hV' aV aV' L S hθ JF e he κ hκ
  obtain ⟨ϖ, ω, -, hωr, hOp⟩ := hO O K hl hL A γ n s hY.pb hY.ts hY.adm
  have hMd := mdApi Λ l O K hl hL
  have hW : Bdd (s.ob (A.Ψ Λ)) := CorrespondenceActionVanishing.bdd_ob_nearbyCycles (pcApi Λ) s (hMd.1 A).2.2.1
  have hW1 : Bdd ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ))) := BaseChangeArrow.bdd_pull _ hW
  have hJC : Bdd L.JC := ⟨0, (isGE_and_isLE_of_isExt0 L.hC).1⟩
  have _ : IsQuasiCompactSeparated S.Vs := SpecialFibreLiftSquares.qs_specialFibreData_Vs S aV
  have hpbc : UniversalPushforwardBaseChange Λ γ.c₂ := hY.pb A.f γ.c₁ γ.c₂ (γ.o₁.trans γ.o₂.symm) γ.cl γ.pr₂
  have hbc : BCAlong Λ γ.c₂ (S.jse ≫ V.ι) := hpbc γ.c₂ (𝟙 _) (𝟙 _) IsPullback.of_id_fst _
  have hsq : IsPullback (pullback.fst γ.c₂ (S.jse ≫ V.ι)) (pullback.snd γ.c₂ (S.jse ≫ V.ι)) γ.c₂ (S.jse ≫ V.ι) :=
    IsPullback.of_hasPullback _ _
  have _ := SpecialFibreLiftSquares.isOpenImmersion_specialGraphToPullback S
  let q : (γ.Γo V' V).toScheme ⟶ s.Y.toScheme := L.q₁ ≫ A.M.homOfLE hV'
  have hq : q ≫ s.Y.ι = (γ.Γo V' V).ι ≫ γ.c₁ := by simp [q, L.hq₁]
  obtain ⟨τ, hτ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (s.ob (A.Ψ Λ))).bij q ((γ.Γo V' V).ι ≫ γ.c₁) hq 0 0 (add_zero 0)
    ((derivedEtalePullback Λ (γ.Γo V' V).ι).obj ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ))))).2
    ((DerivedArrowOver.cartesianArrow (γ.Γo V' V).ι _).comp (DerivedArrowOver.cartesianArrow γ.c₁ (s.ob (A.Ψ Λ))) ((γ.Γo V' V).ι ≫ γ.c₁) 0)
  have hu : (DerivedArrowOver.u (Λ := Λ) q).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
  obtain ⟨β, hβ⟩ := (hu.bij (𝟙 _) q (Category.id_comp _) 0 0 (add_zero 0) _).2 (τ.comp ω q 0)
  obtain ⟨ρ, hρ⟩ := SpecialFibreLiftSquares.exists_extensionByZero_lift L.hC (DerivedArrowOver.cartesianArrow (γ.Γo V' V).ι ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ))))
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) 0 β
  have hΓY : γ.Γo V' V ≤ γ.c₂ ⁻¹ᵁ s.Y := fun x hx => hV hx.1
  have hOpΓ := hOp (γ.Γo V' V) q hq hΓY L.eC L.hC L.κC L.hκC ρ β τ hτ hβ.symm hρ
  have hg : SpecialFibreLiftSquares.specialGraphToPullback S ≫ pullback.fst γ.c₂ (S.jse ≫ V.ι) = S.iΓ ≫ (γ.Γo V' V).ι := SpecialFibreLiftSquares.specialGraphToPullback_fst S
  have hp : SpecialFibreLiftSquares.specialGraphToPullback S ≫ pullback.snd γ.c₂ (S.jse ≫ V.ι) = S.q₂s := SpecialFibreLiftSquares.specialGraphToPullback_snd S
  obtain ⟨e₁, he₁⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst γ.c₂ (S.jse ≫ V.ι)) L.JC).bij (SpecialFibreLiftSquares.specialGraphToPullback S) _ rfl 0 0
    (add_zero 0) (done Λ S.Γs)).2 ((DerivedArrowOver.u S.iΓ).comp L.eC (SpecialFibreLiftSquares.specialGraphToPullback S ≫ pullback.fst γ.c₂ (S.jse ≫ V.ι)) 0 hg.symm)
  simp only at he₁
  have he₁x : e₁.IsExt0 := by
    refine ⟨DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := SpecialFibreLiftSquares.specialGraphToPullback S ≫ pullback.fst γ.c₂ (S.jse ≫ V.ι)) (k := 0) rfl (add_zero 0) ?_
      (DerivedArrowOver.cart_isCartesianOfDegree _ _), ?_⟩
    · rw [he₁]; exact (DerivedArrowOver.cst_isCartesianOfDegree _).comp L.hC.1 _ _
    · intro x hx
      refine (SupportedArrowBijection.isZero_at (DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst γ.c₂ (S.jse ≫ V.ι)) L.JC) x).1 (L.hC.2 (x.map _) ?_)
      intro hm
      exact hx (SpecialFibreLiftSquares.mem_range_specialGraphToPullback S x.pt hm)
  have hχ₁ := BaseChangeArrow.baseChangeMap_isCartesianOfDegree hsq hbc hJC
  have hBC : IsBC (derivedPushArrow (pullback.snd γ.c₂ (S.jse ≫ V.ι)) ((derivedEtalePullback Λ (pullback.fst γ.c₂ (S.jse ≫ V.ι))).obj L.JC))
      (derivedPushArrow γ.c₂ L.JC) (DerivedArrowOver.cartesianArrow _ L.JC) (BaseChangeArrow.derivedBaseChangeArrow hsq L.JC) :=
    ⟨hsq, DerivedArrowOver.cart_isCartesianOfDegree _ _, hχ₁, BaseChangeArrow.baseChangeMap_spec hsq hJC⟩
  have hpush : (A.φΨ Λ).IsPush := (hMd.1 A).2.2.2.1
  have heta : (A.φΨ Λ).comp (A.eta Λ) A.g 0 = DerivedArrowOver.u A.g := by
    obtain ⟨η, hη⟩ := (hpush 0 0 (add_zero 0) (done Λ A.M)).2 (DerivedArrowOver.u A.g)
    exact Classical.epsilon_spec (p := fun η => (A.φΨ Λ).comp η A.g 0 = DerivedArrowOver.u A.g) ⟨η, hη⟩
  have _ : SmoothOfRelativeDimension S.n (V.ι ≫ A.f) := S.sm
  have _ : Smooth (V.ι ≫ A.f) := SmoothOfRelativeDimension.smooth S.n (V.ι ≫ A.f)
  have hc := hMd.2.2.2.2 A V.ι (A.eta Λ) heta
  obtain ⟨α, hα⟩ := (hc.bij (𝟙 V.toScheme) V.ι (Category.id_comp _) 0 0 (add_zero 0) (done Λ V.toScheme)).2
    (DerivedArrowOver.u V.ι)
  simp only at hα
  have hαc : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := V.ι) (k := 0) (Category.id_comp _) (add_zero 0)
    (by rw [hα]; exact DerivedArrowOver.cst_isCartesianOfDegree _) hc
  let ε : DerivedArrowOver (S.jse ≫ V.ι) 0 (done Λ S.Vs) (A.Ψ Λ) :=
    ((DerivedArrowOver.u S.jse).comp α S.jse 0).comp (DerivedArrowOver.cartesianArrow V.ι (A.Ψ Λ)) (S.jse ≫ V.ι) 0
  have hεc : ε.IsCartesianOfDegree := ((DerivedArrowOver.cst_isCartesianOfDegree _).comp hαc _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  have hε : ε.comp (A.eta Λ) (S.jse ≫ V.ι) 0 = DerivedArrowOver.u (S.jse ≫ V.ι) := by
    show (((DerivedArrowOver.u S.jse).comp α S.jse 0).comp (DerivedArrowOver.cartesianArrow V.ι (A.Ψ Λ)) (S.jse ≫ V.ι) 0).comp (A.eta Λ) (S.jse ≫ V.ι) 0 = _
    rw [DerivedArrowOver.comp_assoc _ (DerivedArrowOver.cartesianArrow V.ι (A.Ψ Λ)) (A.eta Λ) (ef := S.jse ≫ V.ι) (fg := V.ι) (efg := S.jse ≫ V.ι)
        (a := 0) (b := 0) (c := 0) rfl (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega),
      DerivedArrowOver.comp_assoc (DerivedArrowOver.u S.jse) α _ (ef := S.jse) (fg := V.ι) (efg := S.jse ≫ V.ι) (a := 0) (b := 0) (c := 0)
        (Category.comp_id _) (Category.id_comp _) rfl (by omega) (by omega) (by omega), hα]
    exact DerivedArrowOver.cst_comp _ rfl
  obtain ⟨u₁, hu₁⟩ := (hχ₁.bij (𝟙 S.Vs) (S.jse ≫ V.ι) (Category.id_comp _) 0 0 (add_zero 0) (done Λ S.Vs)).2
    (ε.comp ((γ.uC Λ).comp (chosenDerivedPushMap γ.c₂ L.κC) (𝟙 _) 0) (S.jse ≫ V.ι) 0)
  simp only at hu₁
  have hQΓ : S.QΓ.IsGE 0 := isGE_of_small _ 0 fun x _ => by
    by_cases hx : x.pt ∈ SectionZeroSet (fn S.q₁s S.t')
    · exact EtaleCohomologyTheory.IsCartesianOfDegree.isGE (S.hρΓ.2 x hx) 0 0 (add_zero 0)
    · exact (DerivedCategory.TStructure.t).isGE_of_isZero (S.hρΓ.1 x hx) 0
  obtain ⟨Q₁, eQ₁, heQ₁, hQge, -⟩ := exists_isExt0 (SpecialFibreLiftSquares.specialGraphToPullback S) S.QΓ
  have hQ₁ : Bdd Q₁ := ⟨0, hQge 0 hQΓ⟩
  obtain ⟨θG₁, hθG₁⟩ := SpecialFibreLiftSquares.exists_extensionByZero_lift heQ₁ e₁ he₁x.1 2 (kummerGysinArrow (l ^ k) S.hζΓ (fn S.q₁s S.t') S.hρΓ)
  have hJ₁ : Bdd ((derivedEtalePullback Λ (pullback.fst γ.c₂ (S.jse ≫ V.ι))).obj L.JC) := BaseChangeArrow.bdd_pull _ hJC
  have hφ₁ := derivedPushArrow_push (pullback.snd γ.c₂ (S.jse ≫ V.ι)) hJ₁
  have hφZ₁ := derivedPushArrow_push (pullback.snd γ.c₂ (S.jse ≫ V.ι)) hQ₁
  obtain ⟨θ₁, hθ₁⟩ := (hφ₁ 2 2 (zero_add 2) (chosenDerivedPush (pullback.snd γ.c₂ (S.jse ≫ V.ι)) Q₁)).2
    (θG₁.comp (derivedPushArrow (pullback.snd γ.c₂ (S.jse ≫ V.ι)) Q₁) (pullback.snd γ.c₂ (S.jse ≫ V.ι)) 2)
  simp only at hθ₁
  have hvan := hCV k O K hl hL A γ n s Z hY V V' hV hV' aV aV' L S hθ _ _ hsq (SpecialFibreLiftSquares.specialGraphToPullback S) hg hp e₁ he₁x
    (DerivedArrowOver.cartesianArrow _ L.JC) he₁ _ _ hBC ε hε u₁ hu₁ eQ₁ heQ₁ θG₁ hθG₁.symm _ hφZ₁ θ₁ hθ₁
  obtain ⟨c, hcf⟩ := hP k O K hl hL A γ n s Z hY ι hι V V' hV hV' aV aV' L S e he κ hκ ω hωr q hq β τ hτ hβ.symm
    ρ hρ _ _ hsq (SpecialFibreLiftSquares.specialGraphToPullback S) hg hp (SpecialFibreLiftSquares.sq_C S) e₁ he₁x he₁ eQ₁ heQ₁ θG₁ hθG₁.symm
  exact ThomFactorVanishing.calc_van hsq hbc (S.jse ≫ A.M.homOfLE hV) (by simp) hW1 hJC (γ.opA Λ s) ρ _ ϖ
    ((γ.uC Λ).comp (chosenDerivedPushMap γ.c₂ L.κC) (𝟙 _) 0) hOpΓ ε hεc u₁ hu₁ hQ₁ θG₁ θ₁ hθ₁ c hcf hvan

end NearbyCycles
end
end
