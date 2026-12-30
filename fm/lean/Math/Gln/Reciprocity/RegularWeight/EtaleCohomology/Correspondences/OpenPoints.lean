import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.StalkCriterion
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.CartesianArrows
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.InverseRelation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.FiniteMorphismPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.WeightsUnderBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.ThomClassTransfer
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.ProjectiveCompactification
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.LocalPurity
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.IntegralSections
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.StalkStatements
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.PushPullCalculus
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace OpenRationalPointLift
variable {Λ : Type} [CommRing Λ]
variable {k : Type} [Field k] {G : SmallScheme₂} (s : G ⟶ Sp k) (a : Sp k ⟶ G) (ha : a ≫ s = 𝟙 _) (U : G.Opens)
  (hU : (U : Set G) ⊆ {a.base (closedPoint k)}) (a' : Sp k ⟶ U.toScheme) (ha' : a' ≫ U.ι = a)
include ha ha' in
theorem cl_lift : IsClosedImmersion a' :=
  isClosedImmersion_of_comp_eq_id (U.ι ≫ s) a' (by rw [← Category.assoc, ha', ha])
include hU ha' in
theorem surj_lift : Surjective a' := by
  refine ⟨fun u => ⟨closedPoint k, ?_⟩⟩
  apply U.ι.isOpenEmbedding.injective
  have h1 : U.ι.base u ∈ (U : Set G) := by
    rw [← Scheme.Opens.range_ι]; exact ⟨u, rfl⟩
  rw [hU h1, ← ha']
  rfl
include ha hU ha' in
theorem push_lift {M : D Λ (Sp k)} {L : D Λ U.toScheme} {φ : DerivedArrowOver a' 0 M L} (hφ : φ.IsCartesianOfDegree) : φ.IsPush := by
  have := cl_lift s a ha U a' ha'
  have := surj_lift a U hU a' ha'
  exact hφ.isPush_of_homeo
include ha hU ha' in
theorem pt_bij (K : D Λ U.toScheme) : Function.Bijective fun c : EtaleHypercohomology K 0 => (DerivedArrowOver.cartesianArrow a' K).act c 0 :=
  PushforwardActionBijective.push_act_bij (push_lift s a ha U hU a' ha' (DerivedArrowOver.cart_isCartesianOfDegree a' K)) 0
include ha hU ha' in
theorem pt_inj (K : D Λ G) (c : EtaleHypercohomology K 0) (hc : (DerivedArrowOver.cartesianArrow a K).act c 0 = 0) : (DerivedArrowOver.cartesianArrow U.ι K).act c 0 = 0 := by
  have ht := DerivedArrowOver.tr_comp_cart_eq_cart K a' U.ι a ha'
  have hp := push_lift s a ha U hU a' ha' (DerivedArrowOver.tr_isCartesianOfDegree K a' U.ι a ha')
  apply (PushforwardActionBijective.push_act_bij hp 0).1
  show (DerivedArrowOver.tr K a' U.ι a ha').act ((DerivedArrowOver.cartesianArrow U.ι K).act c 0) 0 = (DerivedArrowOver.tr K a' U.ι a ha').act 0 0
  rw [DerivedArrowOver.act_act (DerivedArrowOver.tr K a' U.ι a ha') (DerivedArrowOver.cartesianArrow U.ι K) c ha' (add_zero 0) (add_zero 0) (add_zero 0), ht, hc,
    DerivedArrowOver.act_zero]
end OpenRationalPointLift
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ExtensionUnitAtPoint
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
theorem act_one {X : SmallScheme₂} {K : D Λ X} (φ : DerivedArrowOver (𝟙 X) 0 K (done Λ X)) : φ.act (DerivedArrowOver.id (done Λ X)) 0 = φ := by
  apply DerivedArrowOver.act_inj (𝟙 X)
  rw [DerivedArrowOver.act_comp_u, DerivedArrowOver.comp_id, TraceComparison.u_id_eq, DerivedArrowOver.comp_id]
theorem unit_u {W G C : SmallScheme₂} {a' : W ⟶ G} {g : G ⟶ C} {JΨ : D Λ G} {Ψ : D Λ C} (ψΨ : DerivedArrowOver g 0 JΨ Ψ)
    (η : DerivedArrowOver (𝟙 C) 0 Ψ (done Λ C)) (z : W ⟶ C) (hz : a' ≫ g = z) :
    ((DerivedArrowOver.cartesianArrow a' JΨ).act (ψΨ.act (η.act (DerivedArrowOver.id (done Λ C)) 0) 0) 0).comp (DerivedArrowOver.u z) z 0 (Category.id_comp _) =
      ((DerivedArrowOver.cartesianArrow a' JΨ).comp ψΨ z 0 hz).comp η z 0 (Category.comp_id _) := by
  rw [act_one, ← CompositePresentationTrace.u_comp a' g hz,
    ← TransportAtComposition.asc _ (DerivedArrowOver.u a') (DerivedArrowOver.u g) (Category.id_comp _) hz hz, DerivedArrowOver.act_comp_u,
    TransportAtComposition.asc (DerivedArrowOver.cartesianArrow a' JΨ) (ψΨ.act η 0) (DerivedArrowOver.u g) (Category.comp_id _) (Category.id_comp _) hz,
    DerivedArrowOver.act_comp_u, TransportAtComposition.asc (DerivedArrowOver.cartesianArrow a' JΨ) ψΨ η hz (Category.comp_id _) (Category.comp_id _)]
end ExtensionUnitAtPoint
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme CutCorrespondenceConstruction CutOperatorArrow OpenCorrespondenceFiniteness in
theorem ExtensionUnitAtPoint.pullbackEqFrobeniusAtPoint_holds (Λ : Type) [CommRing Λ] (l : ℕ) : PointwisePullbackFormula.PullbackFormulaAtPoint Λ l := by
  intro hP hM O K _ _ _ _ _ hl hLift hL A' A γ s' s hPB hB hA hQ hT' hT V _ JC eC heC κC hκC x hx hxV
    G' g' p' J' P' φ' ψ χ hbc G'' g'' p'' J'' P'' φ'' ψ'' χ'' hbc'' JΨ PΨ φΨ ψΨ χΨ hbcΨ i hi hi2 θC hθC θS hθS
    ρ' hρ' α' hα' b a1 h η hη
  have hk : ((DerivedArrowOver.u (gO γ s' V).ι).comp (DerivedArrowOver.id (done Λ γ.C.M)) (gO γ s' V).ι 0 (Category.comp_id _)).comp κC
      (gO γ s' V).ι 0 = eC := hκC
  rw [DerivedArrowOver.comp_id] at hk
  have key : ∀ (z : Sp (ResidueField O) ⟶ γ.C.M) (hz1 : (a1 ≫ i) ≫ g'' = z) (hz2 : b ≫ (gO γ s' V).ι = z),
      (frS eC ψ'' b (a1 ≫ i) h).comp ψ'' z 0 hz1 = (DerivedArrowOver.u b).comp eC z 0 hz2 := by
    intro z hz1 hz2
    subst hz2
    exact ExtensionByZeroFrames.extensionFrame_comp eC hbc''.c₁ b (a1 ≫ i) h
  have h₀ : (a1 ≫ i) ≫ g'' = a1 ≫ i ≫ g'' := Category.assoc _ _ _
  have hbz : b ≫ (gO γ s' V).ι = a1 ≫ i ≫ g'' := h.symm.trans h₀
  apply (hbc''.c₁.bij (a1 ≫ i) (a1 ≫ i ≫ g'') h₀ 0 0 (add_zero 0) _).1
  beta_reduce
  rw [TransportAtComposition.asc (DerivedArrowOver.cartesianArrow a1 _) ((DerivedArrowOver.cartesianArrow i JΨ).comp α' i 0) ψ'' rfl rfl h₀,
    TransportAtComposition.asc (DerivedArrowOver.cartesianArrow i JΨ) α' ψ'' (Category.comp_id _) (Category.id_comp _) rfl, hα',
    ← TransportAtComposition.asc (DerivedArrowOver.cartesianArrow i JΨ) ψΨ ((γ.C.eta Λ).comp κC (𝟙 _) 0) rfl (Category.comp_id _) (Category.comp_id _),
    ← TransportAtComposition.asc (DerivedArrowOver.cartesianArrow a1 _) ((DerivedArrowOver.cartesianArrow i JΨ).comp ψΨ (i ≫ g'') 0) ((γ.C.eta Λ).comp κC (𝟙 _) 0) rfl
      (Category.comp_id _) (Category.comp_id _),
    ← TransportAtComposition.asc _ (γ.C.eta Λ) κC (Category.comp_id _) (Category.id_comp _) (Category.comp_id _), ← hη,
    TransportAtComposition.asc η (frS eC ψ'' b (a1 ≫ i) h) ψ'' (Category.id_comp _) h₀ h₀, key _ h₀ hbz, ← hk,
    ← TransportAtComposition.asc (DerivedArrowOver.u b) (DerivedArrowOver.u (gO γ s' V).ι) κC hbz (Category.comp_id _) (Category.comp_id _),
    CompositePresentationTrace.u_comp b (gO γ s' V).ι hbz,
    ← TransportAtComposition.asc η (DerivedArrowOver.u (a1 ≫ i ≫ g'')) κC (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)]
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

variable (Λ) in
def IsClosedRestriction (s : TruncationPiece X) (K : D Λ X) (ϖ : DerivedArrowOver s.Y.ι 0 ((derivedEtalePullback Λ s.Y.ι).obj (s.ob K)) K) : Prop :=
  ∃ (r : DerivedArrowOver (𝟙 s.Y.toScheme) 0 ((derivedEtalePullback Λ s.Y.ι).obj (s.ob K)) (s.inn K))
    (c : DerivedArrowOver s.Y.ι 0 ((derivedEtalePullback Λ s.Y.ι).obj (s.ob K)) (lc (Λ := Λ) s.t K).P),
    r.comp (s.res K) s.Y.ι 0 = DerivedArrowOver.cartesianArrow s.Y.ι (s.ob K) ∧
    c.comp (lc (Λ := Λ) s.t K).ι s.Y.ι 0 = r.comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) s.Y.ι 0 ∧
    c.comp (lc (Λ := Λ) s.t K).ρ s.Y.ι 0 = ϖ

variable (Λ) in
def pw (s : TruncationPiece X) (K : D Λ X) : DerivedArrowOver s.Y.ι 0 ((derivedEtalePullback Λ s.Y.ι).obj (s.ob K)) K := Classical.epsilon (IsClosedRestriction Λ s K)

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

variable (Λ) in
def constantSheafToPiece (A : IntegralModel₂ O K) (s : TruncationPiece A.M) : DerivedArrowOver (𝟙 s.Y.toScheme) 0 ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ))) (done Λ s.Y.toScheme) :=
  Classical.epsilon fun ω => ω.comp (DerivedArrowOver.u s.Y.ι) s.Y.ι 0 = (pw Λ s (A.Ψ Λ)).comp (A.eta Λ) s.Y.ι 0

variable (Λ) (l : ℕ)

def PieceRestrictionNaturality : Prop := PieceCalculus Λ → ∀ ⦃X Y : SmallScheme₂⦄ ⦃g : Y ⟶ X⦄ ⦃s' : TruncationPiece Y⦄ ⦃s : TruncationPiece X⦄, s'.t.T' = ∅ → s.t.T' = ∅ →
  s'.TruncationPieceLeOver g s → ∀ ⦃K' : D Λ Y⦄ ⦃K : D Λ X⦄ (φ : DerivedArrowOver g 0 K' K), Bdd K' → Bdd K →
  ∀ (gY : s'.Y.toScheme ⟶ s.Y.toScheme) (yg : s'.Y.toScheme ⟶ X) (hgY : gY ≫ s.Y.ι = yg) (hyg : s'.Y.ι ≫ g = yg)
    (a : DerivedArrowOver gY 0 ((derivedEtalePullback Λ s'.Y.ι).obj (s'.ob K')) ((derivedEtalePullback Λ s.Y.ι).obj (s.ob K))),
    a.comp (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob K)) yg 0 hgY = (DerivedArrowOver.cartesianArrow s'.Y.ι (s'.ob K')).comp (TruncationPiece.lo s' s φ) yg 0 hyg →
    a.comp (pw Λ s K) yg 0 hgY = (pw Λ s' K').comp φ yg 0 hyg

def PieceRestrictionSpecialFibre : Prop := ModelProperties Λ l → PieceCalculus Λ → ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (n : ℕ) (s : TruncationPiece A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], s.t = spP A → IsRes (s.Y.ι.base ⁻¹' A.sp) (constantSheafToPiece Λ A s)

def PieceRestrictionPull : Prop := ModelProperties Λ l → PieceCalculus Λ → ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s : TruncationPiece A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], A.HasProperBaseChange Λ → s.t = spP A → γ.Adm s s →
  ∀ (Γ : γ.C.M.Opens) (q : Γ.toScheme ⟶ s.Y.toScheme) (hq : q ≫ s.Y.ι = Γ.ι ≫ γ.c₁), Γ ≤ γ.c₂ ⁻¹ᵁ s.Y →
  ∀ ⦃JC : D Λ γ.C.M⦄ (eC : DerivedArrowOver Γ.ι 0 (done Λ Γ.toScheme) JC), eC.IsExt0 → ∀ (κC : DerivedArrowOver (𝟙 γ.C.M) 0 (done Λ γ.C.M) JC),
    IsKap Γ.ι (Category.comp_id _) (DerivedArrowOver.id (done Λ γ.C.M)) eC κC →
  ∀ (ρ : DerivedArrowOver (𝟙 γ.C.M) 0 ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ))) JC)
    (β : DerivedArrowOver (𝟙 Γ.toScheme) 0 ((derivedEtalePullback Λ Γ.ι).obj ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ)))) (done Λ Γ.toScheme))
    (τ : DerivedArrowOver q 0 ((derivedEtalePullback Λ Γ.ι).obj ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ)))) ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ)))),
    τ.comp (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (A.Ψ Λ))) (Γ.ι ≫ γ.c₁) 0 hq =
      (DerivedArrowOver.cartesianArrow Γ.ι _).comp (DerivedArrowOver.cartesianArrow γ.c₁ (s.ob (A.Ψ Λ))) (Γ.ι ≫ γ.c₁) 0 →
    τ.comp (constantSheafToPiece Λ A s) q 0 = β.comp (DerivedArrowOver.u q) q 0 → (DerivedArrowOver.cartesianArrow Γ.ι _).comp ρ Γ.ι 0 = β.comp eC Γ.ι 0 →
    (DerivedArrowOver.cartesianArrow (s.pre γ.c₂).Y.ι ((s.pre γ.c₂).ob (γ.C.Ψ Λ))).comp ((PushforwardPieceComparison.correspondencePullbackArrow Λ γ s).comp ρ (𝟙 _) 0)
        (s.pre γ.c₂).Y.ι 0 =
      (pw Λ (s.pre γ.c₂) (γ.C.Ψ Λ)).comp ((γ.C.eta Λ).comp κC (𝟙 _) 0) (s.pre γ.c₂).Y.ι 0

def PieceRestrictionPush : Prop := ModelProperties Λ l → PieceCalculus Λ → ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s : TruncationPiece A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], A.HasProperBaseChange Λ → s.t = spP A → γ.Adm s s →
  ∀ ⦃J : D Λ γ.C.M⦄, Bdd J → ∀ (σ : DerivedArrowOver (𝟙 γ.C.M) 0 ((s.pre γ.c₂).ob (γ.C.Ψ Λ)) J) (σ' : DerivedArrowOver (𝟙 γ.C.M) 0 (γ.C.Ψ Λ) J),
    (DerivedArrowOver.cartesianArrow (s.pre γ.c₂).Y.ι ((s.pre γ.c₂).ob (γ.C.Ψ Λ))).comp σ (s.pre γ.c₂).Y.ι 0 =
      (pw Λ (s.pre γ.c₂) (γ.C.Ψ Λ)).comp σ' (s.pre γ.c₂).Y.ι 0 →
    (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (γ.PP Λ))).comp ((PushforwardPieceComparison.pushforwardPieceComparisonReverse Λ γ s).comp (chosenDerivedPushMap γ.c₂ σ) (𝟙 _) 0) s.Y.ι 0 =
      (pw Λ s (γ.PP Λ)).comp (chosenDerivedPushMap γ.c₂ σ') s.Y.ι 0

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PieceRestrictionArrow
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem isCartesianOfDegree_of_geometricPoints {K P : D Λ X} (φ : DerivedArrowOver (𝟙 X) 0 P K)
    (H : ∀ x : GPt X, ((DerivedArrowOver.cartesianArrow x.x P).comp φ x.x 0).IsCartesianOfDegree) : φ.IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_small φ fun x _ => ?_
  have key : ∀ (fg : Sp x.Ω ⟶ X) (hfg : x.x ≫ 𝟙 X = fg),
      ((DerivedArrowOver.cartesianArrow x.x P).comp φ fg 0 hfg (by norm_num)).IsCartesianOfDegree := by
    intro fg hfg
    obtain rfl : x.x = fg := by simpa using hfg
    exact H x
  exact key _ rfl

theorem loc_iota (s : TruncationPiece X) (hT : s.t.T' = ∅) (K : D Λ X) : (lc (Λ := Λ) s.t K).ι.IsCartesianOfDegree :=
  isCartesianOfDegree_of_geometricPoints _ fun x => (lc (Λ := Λ) s.t K).hι.2 x (by rw [hT]; exact Set.notMem_empty _)

theorem pw_spec_isPw (hP : PieceCalculus Λ) (s : TruncationPiece X) (hT : s.t.T' = ∅) {K : D Λ X} (hK : Bdd K) :
    IsClosedRestriction Λ s K (pw Λ s K) := by
  obtain ⟨r, hr⟩ := ((hP.res s hK).bij (𝟙 _) s.Y.ι (Category.id_comp _) 0 0 (add_zero 0) _).2
    (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob K))
  obtain ⟨c, hc⟩ := ((loc_iota s hT K).bij s.Y.ι s.Y.ι (Category.comp_id _) 0 0 (add_zero 0) _).2
    (r.comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) s.Y.ι 0)
  exact Classical.epsilon_spec (p := IsClosedRestriction Λ s K) ⟨_, r, c, hr, hc, rfl⟩

end PieceRestrictionArrow
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace CartesianComposition
variable {Λ : Type} [CommRing Λ]

theorem cartesian_comp_of_cartesian_comp {T X : SmallScheme₂} {f : T ⟶ X} {A A' : D Λ T} {K M : D Λ X} (α : DerivedArrowOver f 0 A K) (α' : DerivedArrowOver f 0 A' K)
    (hα : α.IsCartesianOfDegree) (hα' : α'.IsCartesianOfDegree) (β : DerivedArrowOver (𝟙 X) 0 K M) (h : (α'.comp β f 0).IsCartesianOfDegree) :
    (α.comp β f 0).IsCartesianOfDegree := by
  obtain ⟨θ, hθ⟩ := (hα'.bij (𝟙 T) f (Category.id_comp f) 0 0 rfl A).2 α
  simp only at hθ
  have hθc : θ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hθ ▸ hα) hα'
  rw [← hθ, DerivedArrowOver.comp_assoc θ α' β (Category.id_comp f) (Category.comp_id f) (Category.id_comp f)
    (add_zero 0) (add_zero 0) (add_zero 0)]
  exact DerivedArrowOver.IsCartesianOfDegree.comp hθc h _ _

theorem cartesian_comp_precomp {T U X : SmallScheme₂} (h : T ⟶ U) (g : U ⟶ X) {K M : D Λ X} (β : DerivedArrowOver (𝟙 X) 0 K M)
    (hg : ((DerivedArrowOver.cartesianArrow g K).comp β g 0).IsCartesianOfDegree) : ((DerivedArrowOver.cartesianArrow (h ≫ g) K).comp β (h ≫ g) 0).IsCartesianOfDegree := by
  have hc : ((DerivedArrowOver.cartesianArrow h ((derivedEtalePullback Λ g).obj K)).comp (DerivedArrowOver.cartesianArrow g K) (h ≫ g) 0).IsCartesianOfDegree :=
    DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  apply cartesian_comp_of_cartesian_comp _ _ (DerivedArrowOver.cart_isCartesianOfDegree _ _) hc
  rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow h _) (DerivedArrowOver.cartesianArrow g K) β rfl (Category.comp_id g) (Category.comp_id _)
    (add_zero 0) (add_zero 0) (add_zero 0)]
  exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hg _ _

end CartesianComposition
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
namespace SpecialFibreRestrictionProof

theorem pwRes : PieceRestrictionSpecialFibre Λ l := by
  intro hM hP O K _ _ _ _ _ hl hL A n s _ ht
  obtain ⟨hA, -, -, -, hsm⟩ := hM O K hl hL
  obtain ⟨-, -, hΨge, hφΨ, -⟩ := hA A
  have hT : s.t.T' = ∅ := by rw [ht]; rfl
  have hTs : s.t.T = A.sp := by rw [ht]; rfl
  have hB : Bdd (A.Ψ Λ) := ⟨0, hΨge⟩
  obtain ⟨r, c, hr, hc, hϖ⟩ := PieceRestrictionArrow.pw_spec_isPw hP s hT hB
  have heta : (A.φΨ Λ).comp (A.eta Λ) A.g 0 = DerivedArrowOver.u A.g := by
    obtain ⟨η, hη⟩ := (hφΨ.bij (𝟙 A.M) A.g (Category.comp_id _) 0 0 (add_zero 0) (done Λ A.M)).2 (DerivedArrowOver.u A.g)
    exact Classical.epsilon_spec (p := fun η => (A.φΨ Λ).comp η A.g 0 = DerivedArrowOver.u A.g) ⟨η, hη⟩
  have : Smooth (s.Y.ι ≫ A.f) := SmoothOfRelativeDimension.smooth (n := n) (f := s.Y.ι ≫ A.f)
  have hη : ((DerivedArrowOver.cartesianArrow s.Y.ι (A.Ψ Λ)).comp (A.eta Λ) s.Y.ι 0).IsCartesianOfDegree := hsm A s.Y.ι (A.eta Λ) heta
  have hω : (constantSheafToPiece Λ A s).comp (DerivedArrowOver.u s.Y.ι) s.Y.ι 0 = (pw Λ s (A.Ψ Λ)).comp (A.eta Λ) s.Y.ι 0 := by
    obtain ⟨ω, hω⟩ := ((DerivedArrowOver.cst_isCartesianOfDegree _ : (DerivedArrowOver.u (Λ := Λ) s.Y.ι).IsCartesianOfDegree).bij (𝟙 _) s.Y.ι (Category.id_comp _) 0 0
      (add_zero 0) _).2 ((pw Λ s (A.Ψ Λ)).comp (A.eta Λ) s.Y.ι 0)
    exact Classical.epsilon_spec (p := fun ω => ω.comp (DerivedArrowOver.u s.Y.ι) s.Y.ι 0 =
      (pw Λ s (A.Ψ Λ)).comp (A.eta Λ) s.Y.ι 0) ⟨ω, hω⟩
  have hr1 : (r.comp (s.res (A.Ψ Λ)) s.Y.ι 0).IsCartesianOfDegree := by rw [hr]; exact DerivedArrowOver.cart_isCartesianOfDegree _ _
  have hrc : r.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hr1 (hP.res s hB)
  have hc1 : (c.comp (lc (Λ := Λ) s.t (A.Ψ Λ)).ι s.Y.ι 0).IsCartesianOfDegree := by
    rw [hc]; exact DerivedArrowOver.IsCartesianOfDegree.comp hrc (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  have hcc : c.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hc1 (PieceRestrictionArrow.loc_iota s hT _)
  refine ⟨?_, fun x hx => ?_⟩
  · have h1 := VanOn.pull hcc (lc (Λ := Λ) s.t (A.Ψ Λ)).hρ.1
    rw [hTs, Set.preimage_compl] at h1
    exact h1
  · have a1c : ((DerivedArrowOver.cartesianArrow x.x ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ)))).comp c (x.x ≫ s.Y.ι) 0).IsCartesianOfDegree :=
      DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hcc _ _
    have hxT : (x.map s.Y.ι).pt ∈ s.t.T := by rw [hTs]; exact hx
    have a2c := CartesianComposition.cartesian_comp_of_cartesian_comp _ (DerivedArrowOver.cartesianArrow (x.x ≫ s.Y.ι) _) a1c (DerivedArrowOver.cart_isCartesianOfDegree _ _) _
      ((lc (Λ := Λ) s.t (A.Ψ Λ)).hρ.2 (x.map s.Y.ι) hxT)
    have a3c := CartesianComposition.cartesian_comp_of_cartesian_comp _ (DerivedArrowOver.cartesianArrow (x.x ≫ s.Y.ι) (A.Ψ Λ)) a2c (DerivedArrowOver.cart_isCartesianOfDegree _ _) (A.eta Λ)
      (CartesianComposition.cartesian_comp_precomp x.x s.Y.ι _ hη)
    have A1 := DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ)))) (constantSheafToPiece Λ A s) (DerivedArrowOver.u s.Y.ι)
      (Category.comp_id x.x) (Category.id_comp s.Y.ι) rfl (add_zero 0) (add_zero 0) (add_zero 0)
    have A2 := DerivedArrowOver.comp_assoc c (lc (Λ := Λ) s.t (A.Ψ Λ)).ρ (A.eta Λ) (Category.comp_id s.Y.ι)
      (Category.id_comp (𝟙 A.M)) (Category.comp_id s.Y.ι) (add_zero 0) (add_zero 0) (add_zero 0)
    have A3 := DerivedArrowOver.comp_assoc ((DerivedArrowOver.cartesianArrow x.x ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ)))).comp c (x.x ≫ s.Y.ι) 0)
      (lc (Λ := Λ) s.t (A.Ψ Λ)).ρ (A.eta Λ) (Category.comp_id _) (Category.id_comp (𝟙 A.M)) (Category.comp_id _)
      (add_zero 0) (add_zero 0) (add_zero 0)
    have A4 := DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ)))) c
      ((lc (Λ := Λ) s.t (A.Ψ Λ)).ρ.comp (A.eta Λ) (𝟙 A.M) 0) rfl (Category.comp_id s.Y.ι) (Category.comp_id _)
      (add_zero 0) (add_zero 0) (add_zero 0)
    rw [A3, A4] at a3c
    have g1 : (((DerivedArrowOver.cartesianArrow x.x ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ)))).comp (constantSheafToPiece Λ A s) x.x 0).comp (DerivedArrowOver.u s.Y.ι)
        (x.x ≫ s.Y.ι) 0).IsCartesianOfDegree := by
      rw [A1, hω, ← hϖ, A2]
      exact a3c
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ g1 (DerivedArrowOver.cst_isCartesianOfDegree _ : (DerivedArrowOver.u (Λ := Λ) s.Y.ι).IsCartesianOfDegree)

end SpecialFibreRestrictionProof
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles

theorem thTr (Λ : Type) [CommRing Λ] : ThTr Λ := by
  intro κ _ _ V Γ G₁ G₂ _ _ _ f _ p₁ p₂ _ _ hp₁ hp₂ j₁ j₂ _ _ _ w hfin J₁ J₂ e₁ e₂ he₁ he₂ P₁ P₂ φ₁ φ₂ hφ₁ hφ₂
    u₁ u₂ hw Q b hQ Q₁ Q₂ eQ₁ eQ₂ heQ₁ heQ₂ θG₁ θG₂ hb₁ hb₂ Z₁ Z₂ φZ₁ φZ₂ hφZ₁ hφZ₂ θ₁ θ₂ hθ₁ hθ₂ h0
  have : IsQuasiCompactSeparated Γ := IsQuasiCompactSeparated.of_hom j₁
  obtain ⟨H, jH, _, h₁, h₂, hq₁, hq₂, hj₁, hj₂, hh, sq₁, sq₂⟩ := PreimageRangeCompactification.exists_H p₁ p₂ hp₁ hp₂ j₁ j₂ w
  have hh' : h₂ ≫ p₂ = h₁ ≫ p₁ := hh.symm
  obtain ⟨JH, eH, heH, -, -⟩ := exists_isExt0 jH (done Λ Γ)
  obtain ⟨ψ₁, hψ₁, hψe₁⟩ := PushExtensionByZero.exists_isPush_extensionByZero_of_eq hq₁ hj₁ sq₁ heH he₁
  obtain ⟨ψ₂, hψ₂, hψe₂⟩ := PushExtensionByZero.exists_isPush_extensionByZero_of_eq hq₂ hj₂ sq₂ heH he₂
  have hπ₁ : (ψ₁.comp φ₁ (h₁ ≫ p₁) 0).IsPush := hψ₁.comp hφ₁ rfl (by simp)
  have hπ₂ : (ψ₂.comp φ₂ (h₁ ≫ p₁) 0 hh').IsPush := hψ₂.comp hφ₂ hh' (by simp)
  obtain ⟨ι, hι⟩ := (hπ₂.bij (𝟙 V) (h₁ ≫ p₁) (by simp) 0 0 (by simp) P₁).2 (ψ₁.comp φ₁ (h₁ ≫ p₁) 0)
  beta_reduce at hι
  have hιp : ι.IsPush := DerivedArrowOver.IsPush.of_comp _ _ (by rw [hι]; exact hπ₁) hπ₂
  have hιc : ι.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree ι).1 hιp
  obtain ⟨κ', hκ', hικ, hκι⟩ := hιc.exists_inv 0 (by simp)
  have hc : e₁.comp φ₁ (j₁ ≫ p₁) 0 = (e₂.comp φ₂ (j₂ ≫ p₂) 0).comp ι (j₁ ≫ p₁) 0 (by rw [Category.comp_id, w]) := by
    rw [← hψe₁, ← hψe₂,
      DerivedArrowOver.comp_assoc eH ψ₁ φ₁ (ef := j₁) (fg := h₁ ≫ p₁) (efg := j₁ ≫ p₁) (a := 0) (b := 0) (c := 0) hj₁ rfl
        (by rw [← hj₁, Category.assoc]) (by simp) (by simp) (by simp), ← hι,
      DerivedArrowOver.comp_assoc eH ψ₂ φ₂ (ef := j₂) (fg := h₁ ≫ p₁) (efg := j₂ ≫ p₂) (a := 0) (b := 0) (c := 0) hj₂ hh.symm
        rfl (by simp) (by simp) (by simp),
      DerivedArrowOver.comp_assoc eH (ψ₂.comp φ₂ (h₁ ≫ p₁) 0 hh.symm) ι (ef := j₂ ≫ p₂) (fg := h₁ ≫ p₁) (efg := j₁ ≫ p₁) (a := 0)
        (b := 0) (c := 0) (by rw [← hj₂, Category.assoc, hh]) (by simp) (by rw [Category.comp_id, w]) (by simp)
        (by simp) (by simp)]
  have hu : u₁ = u₂.comp ι (𝟙 V) 0 := by
    have : J₁.IsGE 0 := isGE_of_isExt0 he₁ 0
    refine WeightDeterminedByFibre.wtDet_of_fib f e₁ φ₁ hφ₁ (fun x hx => FibreSectionsFinite.fib_le p₁ hp₁ j₁ e₁ he₁ φ₁ hφ₁ x (hfin x hx)) u₁ _ ?_
    intro x hx
    obtain ⟨m, hm₁, hm₂⟩ := hw x hx
    exact ⟨m, hm₁, FrameWeightTransfer.wt_transfer w.symm e₂ e₁ φ₂ φ₁ ι κ' hκ' hκι hικ hc u₂ x (DerivedArrowOver.u x) m hm₂⟩
  obtain ⟨a, ha⟩ := hQ
  have : Q.IsGE a := ha
  obtain ⟨QH, eQH, heQH, -, -⟩ := exists_isExt0 jH Q
  obtain ⟨ψQ₁, hψQ₁, hψQe₁⟩ := PushExtensionByZeroGeneral.exists_isPush_extensionByZero_general hq₁ hj₁ sq₁ a heQH heQ₁
  obtain ⟨ψQ₂, hψQ₂, hψQe₂⟩ := PushExtensionByZeroGeneral.exists_isPush_extensionByZero_general hq₂ hj₂ sq₂ a heQH heQ₂
  obtain ⟨θGH, hθGH, -⟩ := existsUnique_cartesian_comp_eq_of_ext0 heQH eH heH.1 2 b
  have key₁ : ψ₁.comp θG₁ h₁ 2 = θGH.comp ψQ₁ h₁ 2 := by
    refine (heQ₁.bij_c3 sq₁ eH heH.1 2 b hj₁).unique ?_ ?_
    · rw [← DerivedArrowOver.comp_assoc eH ψ₁ θG₁ (ef := j₁) (fg := h₁) (efg := j₁) (a := 0) (b := 2) (c := 2) hj₁ (by simp)
        (by simp) (by simp) (by simp) (by simp), hψe₁, hb₁]
    · rw [← DerivedArrowOver.comp_assoc eH θGH ψQ₁ (ef := jH) (fg := h₁) (efg := j₁) (a := 2) (b := 2) (c := 2) (by simp) (by simp)
        hj₁ (by simp) (by simp) (by simp), hθGH, DerivedArrowOver.comp_assoc b eQH ψQ₁ (ef := jH) (fg := j₁) (efg := j₁) (a := 2)
        (b := 0) (c := 2) (by simp) hj₁ hj₁ (by simp) (by simp) (by simp), hψQe₁]
  have key₂ : ψ₂.comp θG₂ h₂ 2 = θGH.comp ψQ₂ h₂ 2 := by
    refine (heQ₂.bij_c3 sq₂ eH heH.1 2 b hj₂).unique ?_ ?_
    · rw [← DerivedArrowOver.comp_assoc eH ψ₂ θG₂ (ef := j₂) (fg := h₂) (efg := j₂) (a := 0) (b := 2) (c := 2) hj₂ (by simp)
        (by simp) (by simp) (by simp) (by simp), hψe₂, hb₂]
    · rw [← DerivedArrowOver.comp_assoc eH θGH ψQ₂ (ef := jH) (fg := h₂) (efg := j₂) (a := 2) (b := 2) (c := 2) (by simp) (by simp)
        hj₂ (by simp) (by simp) (by simp), hθGH, DerivedArrowOver.comp_assoc b eQH ψQ₂ (ef := jH) (fg := j₂) (efg := j₂) (a := 2)
        (b := 0) (c := 2) (by simp) hj₂ hj₂ (by simp) (by simp) (by simp), hψQe₂]
  have hπZ₂ : (ψQ₂.comp φZ₂ (h₁ ≫ p₁) 0 hh').IsPush := hψQ₂.comp hφZ₂ hh' (by simp)
  obtain ⟨ιZ, hιZ⟩ := (hπZ₂.bij (𝟙 V) (h₁ ≫ p₁) (by simp) 0 0 (by simp) Z₁).2 (ψQ₁.comp φZ₁ (h₁ ≫ p₁) 0)
  beta_reduce at hιZ
  have hE : ι.comp θ₁ (𝟙 V) 2 = θ₂.comp ιZ (𝟙 V) 2 := by
    apply (hπ₂.bij (𝟙 V) (h₁ ≫ p₁) (by simp) 2 2 (by simp) Z₁).1
    beta_reduce
    rw [← DerivedArrowOver.comp_assoc (ψ₂.comp φ₂ (h₁ ≫ p₁) 0 hh') ι θ₁ (ef := h₁ ≫ p₁) (fg := 𝟙 V) (efg := h₁ ≫ p₁) (a := 0)
        (b := 2) (c := 2) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hι,
      DerivedArrowOver.comp_assoc ψ₁ φ₁ θ₁ (ef := h₁ ≫ p₁) (fg := p₁) (efg := h₁ ≫ p₁) (a := 0) (b := 2) (c := 2) rfl (by simp)
        (by simp) (by simp) (by simp) (by simp), hθ₁,
      ← DerivedArrowOver.comp_assoc ψ₁ θG₁ φZ₁ (ef := h₁) (fg := p₁) (efg := h₁ ≫ p₁) (a := 2) (b := 2) (c := 2) (by simp) (by simp)
        rfl (by simp) (by simp) (by simp), key₁,
      DerivedArrowOver.comp_assoc θGH ψQ₁ φZ₁ (ef := h₁) (fg := h₁ ≫ p₁) (efg := h₁ ≫ p₁) (a := 2) (b := 0) (c := 2) (by simp) rfl rfl
        (by simp) (by simp) (by simp),
      ← DerivedArrowOver.comp_assoc (ψ₂.comp φ₂ (h₁ ≫ p₁) 0 hh') θ₂ ιZ (ef := h₁ ≫ p₁) (fg := 𝟙 V) (efg := h₁ ≫ p₁) (a := 2)
        (b := 2) (c := 2) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      DerivedArrowOver.comp_assoc ψ₂ φ₂ θ₂ (ef := h₁ ≫ p₁) (fg := p₂) (efg := h₁ ≫ p₁) (a := 0) (b := 2) (c := 2) hh' (by simp)
        (by simp) (by simp) (by simp) (by simp), hθ₂,
      ← DerivedArrowOver.comp_assoc ψ₂ θG₂ φZ₂ (ef := h₂) (fg := p₂) (efg := h₁ ≫ p₁) (a := 2) (b := 2) (c := 2) (by simp) (by simp)
        hh' (by simp) (by simp) (by simp), key₂,
      DerivedArrowOver.comp_assoc θGH ψQ₂ φZ₂ (ef := h₂) (fg := h₁ ≫ p₁) (efg := h₁ ≫ p₁) (a := 2) (b := 0) (c := 2) (by simp) hh' hh'
        (by simp) (by simp) (by simp),
      DerivedArrowOver.comp_assoc θGH (ψQ₂.comp φZ₂ (h₁ ≫ p₁) 0 hh') ιZ (ef := h₁ ≫ p₁) (fg := h₁ ≫ p₁) (efg := h₁ ≫ p₁) (a := 2)
        (b := 0) (c := 2) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hιZ]
  rw [hu, DerivedArrowOver.comp_assoc u₂ ι θ₁ (ef := 𝟙 V) (fg := 𝟙 V) (efg := 𝟙 V) (a := 0) (b := 2) (c := 2) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp), hE,
    ← DerivedArrowOver.comp_assoc u₂ θ₂ ιZ (ef := 𝟙 V) (fg := 𝟙 V) (efg := 𝟙 V) (a := 2) (b := 2) (c := 2) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp), h0, DerivedArrowOver.zero_comp]

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def ThomClassFactorization : Prop := ∀ (k : ℕ) [Coef Λ l k], ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ)
  (s : TruncationPiece A.M) (Z : Set A.M) [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z →
  ∀ ⦃N : D Λ A.M⦄ (ι : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) N), IsUnivY Λ s.Y Z ι →
  ∀ (V V' : A.M.Opens), V ≤ s.Y → V' ≤ s.Y → IsAffineOpen V → IsAffineOpen V' →
  ∀ (L : LocalCompactificationData (Λ := Λ) A γ V V') (S : SpecialFibreData Λ l A γ Z L k),
  ∀ ⦃JF : D Λ γ.C.M⦄ (e : DerivedArrowOver (γ.Γo V' V).ι 0 ((derivedEtalePullback Λ (γ.Γo V' V).ι).obj ((derivedEtalePullback Λ γ.c₁).obj N)) JF), e.IsExt0 →
  ∀ κ : DerivedArrowOver (𝟙 γ.C.M) 0 ((derivedEtalePullback Λ γ.c₁).obj N) JF,
    (DerivedArrowOver.cartesianArrow (γ.Γo V' V).ι ((derivedEtalePullback Λ γ.c₁).obj N)).comp κ (γ.Γo V' V).ι 0 = e →
  ∀ (ω : DerivedArrowOver (𝟙 s.Y.toScheme) 0 ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ))) (done Λ s.Y.toScheme)),
    IsRes (s.Y.ι.base ⁻¹' A.sp) ω →
  ∀ (q : (γ.Γo V' V).toScheme ⟶ s.Y.toScheme) (hq : q ≫ s.Y.ι = (γ.Γo V' V).ι ≫ γ.c₁)
    (β : DerivedArrowOver (𝟙 (γ.Γo V' V).toScheme) 0 ((derivedEtalePullback Λ (γ.Γo V' V).ι).obj ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ))))
      (done Λ (γ.Γo V' V).toScheme))
    (τ : DerivedArrowOver q 0 ((derivedEtalePullback Λ (γ.Γo V' V).ι).obj ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ)))) ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ)))),
    τ.comp (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (A.Ψ Λ))) ((γ.Γo V' V).ι ≫ γ.c₁) 0 hq =
      (DerivedArrowOver.cartesianArrow (γ.Γo V' V).ι _).comp (DerivedArrowOver.cartesianArrow γ.c₁ (s.ob (A.Ψ Λ))) ((γ.Γo V' V).ι ≫ γ.c₁) 0 →
    τ.comp ω q 0 = β.comp (DerivedArrowOver.u q) q 0 →
  ∀ (ρ : DerivedArrowOver (𝟙 γ.C.M) 0 ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ))) L.JC),
    (DerivedArrowOver.cartesianArrow (γ.Γo V' V).ι _).comp ρ (γ.Γo V' V).ι 0 = β.comp L.eC (γ.Γo V' V).ι 0 →
  ∀ ⦃Cs : SmallScheme₂⦄ (g : Cs ⟶ γ.C.M) (p : Cs ⟶ S.Vs), IsPullback g p γ.c₂ (S.jse ≫ V.ι) →
  ∀ (jC : S.Γs ⟶ Cs) [IsOpenImmersion jC] (hg : jC ≫ g = S.iΓ ≫ (γ.Γo V' V).ι), jC ≫ p = S.q₂s →
    IsPullback jC S.iΓ g (γ.Γo V' V).ι →
  ∀ (e₁ : DerivedArrowOver jC 0 (done Λ S.Γs) ((derivedEtalePullback Λ g).obj L.JC)), e₁.IsExt0 →
    e₁.comp (DerivedArrowOver.cartesianArrow g L.JC) (jC ≫ g) 0 = (DerivedArrowOver.u S.iΓ).comp L.eC (jC ≫ g) 0 hg.symm →
  ∀ ⦃Q₁ : D Λ Cs⦄ (eQ₁ : DerivedArrowOver jC 0 S.QΓ Q₁), eQ₁.IsExt0 → ∀ (θG₁ : DerivedArrowOver (𝟙 Cs) 2 ((derivedEtalePullback Λ g).obj L.JC) Q₁),
    (kummerGysinArrow (l ^ k) S.hζΓ (fn S.q₁s S.t') S.hρΓ).comp eQ₁ jC 2 = e₁.comp θG₁ jC 2 →
  ∃ c : DerivedArrowOver (𝟙 Cs) (-2) Q₁ ((derivedEtalePullback Λ g).obj JF),
    pullbackArrow₃ g ((pullbackArrow₃ γ.c₁ ι).comp κ (𝟙 _) 0) = (pullbackArrow₃ g ρ).comp (θG₁.comp c (𝟙 Cs) 0) (𝟙 Cs) 0
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace SpecialFibreLiftSquares
variable {Λ : Type} [CommRing Λ] {l : ℕ}
section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A : IntegralModel₂ O K} {γ : WeightedCorrespondence A A} {Z : Set A.M} {V V' : A.M.Opens} {L : LocalCompactificationData (Λ := Λ) A γ V V'} {k : ℕ}
  [Coef Λ l k]

theorem specialFibre_isPullback (S : SpecialFibreData Λ l A γ Z L k) : IsPullback S.iΓ S.q₂s L.q₂ S.jse := by
  have h1 := S.sqΓ.paste_vert S.sq₂
  rw [S.hq₂, L.h₂] at h1
  exact IsPullback.of_bot h1 S.secondProjection_comm.symm S.specialOpenSquare

theorem sq_A (S : SpecialFibreData Λ l A γ Z L k) : IsPullback S.iΓ S.q₂s (L.q₂ ≫ V.ι) (S.jse ≫ V.ι) := by
  have h := (specialFibre_isPullback S).paste_vert
    (IsPullback.of_vert_isIso_mono (fst := S.jse) (snd := 𝟙 _) (f := V.ι) (g := S.jse ≫ V.ι) ⟨by simp⟩)
  rwa [Category.comp_id] at h

def specialGraphToPullback (S : SpecialFibreData Λ l A γ Z L k) : S.Γs ⟶ pullback γ.c₂ (S.jse ≫ V.ι) :=
  pullback.lift (S.iΓ ≫ (γ.Γo V' V).ι) S.q₂s
    (by rw [Category.assoc, ← L.hq₂, ← Category.assoc, ← S.secondProjection_comm, Category.assoc])

theorem specialGraphToPullback_fst (S : SpecialFibreData Λ l A γ Z L k) : specialGraphToPullback S ≫ pullback.fst _ _ = S.iΓ ≫ (γ.Γo V' V).ι :=
  pullback.lift_fst _ _ _

theorem specialGraphToPullback_snd (S : SpecialFibreData Λ l A γ Z L k) : specialGraphToPullback S ≫ pullback.snd _ _ = S.q₂s :=
  pullback.lift_snd _ _ _

theorem sq_C (S : SpecialFibreData Λ l A γ Z L k) :
    IsPullback (specialGraphToPullback S) S.iΓ (pullback.fst γ.c₂ (S.jse ≫ V.ι)) (γ.Γo V' V).ι := by
  have s : IsPullback S.iΓ (specialGraphToPullback S ≫ pullback.snd γ.c₂ (S.jse ≫ V.ι)) ((γ.Γo V' V).ι ≫ γ.c₂) (S.jse ≫ V.ι) := by
    rw [specialGraphToPullback_snd, ← L.hq₂]; exact sq_A S
  exact (IsPullback.of_bot s (specialGraphToPullback_fst S).symm (IsPullback.of_hasPullback γ.c₂ (S.jse ≫ V.ι))).flip

theorem isOpenImmersion_specialGraphToPullback (S : SpecialFibreData Λ l A γ Z L k) : IsOpenImmersion (specialGraphToPullback S) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (sq_C S).flip inferInstance

theorem mem_range_specialGraphToPullback (S : SpecialFibreData Λ l A γ Z L k) (x : ↥(pullback (C := Scheme) γ.c₂ (S.jse ≫ V.ι)))
    (h : pullback.fst γ.c₂ (S.jse ≫ V.ι) x ∈ Set.range (γ.Γo V' V).ι) : x ∈ Set.range (specialGraphToPullback S) := by
  have hr := IsOpenImmersion.range_pullbackFst (γ.Γo V' V).ι (pullback.fst γ.c₂ (S.jse ≫ V.ι))
  have hx : x ∈ Set.range (pullback.fst (pullback.fst γ.c₂ (S.jse ≫ V.ι)) (γ.Γo V' V).ι) := by
    rw [hr]; exact h
  obtain ⟨y, rfl⟩ := hx
  refine ⟨(sq_C S).isoPullback.inv y, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]

theorem qs_specialFibreData_Vs (S : SpecialFibreData Λ l A γ Z L k) (aV : IsAffineOpen V) : IsQuasiCompactSeparated S.Vs := by
  have h0 : IsClosedImmersion (specMapOfRingHom₂ (residue O)) :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  have h1 : IsClosedImmersion S.is := MorphismProperty.of_isPullback (P := @IsClosedImmersion) S.sqs.flip h0
  have _ : IsClosedImmersion S.jse := MorphismProperty.of_isPullback (P := @IsClosedImmersion) S.specialOpenSquare.flip h1
  have _ : IsAffine V.toScheme := aV
  have _ : IsQuasiCompactSeparated V.toScheme := IsQuasiCompactSeparated.of_isAffine
  exact IsQuasiCompactSeparated.of_hom S.jse

end

theorem exists_extensionByZero_lift {X Y : SmallScheme₂} {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L}
    (h : φ.IsExt0) {M : D Λ Y} {M' : D Λ X} (χ : DerivedArrowOver j 0 M' M) (hχ : χ.IsCartesianOfDegree) (n : ℤ) (b : DerivedArrowOver (𝟙 X) n M' K) :
    ∃ a : DerivedArrowOver (𝟙 Y) n M L, χ.comp a j n = b.comp φ j n := by
  obtain ⟨a, ha, -⟩ := h.bij (isPullback_id_id j) χ hχ n b
  have key : ∀ (g₀ : X ⟶ Y) (_ : g₀ = j) (h1 : j ≫ 𝟙 Y = g₀) (h2 : 𝟙 X ≫ j = g₀),
      χ.comp a g₀ n h1 (zero_add n) = b.comp φ g₀ n h2 (add_zero n) → χ.comp a j n = b.comp φ j n := by
    intro g₀ h₀; subst h₀; intro _ _ h; exact h
  exact ⟨a, key _ (Category.comp_id _) _ _ ha⟩

end SpecialFibreLiftSquares
end NearbyCycles
end
end
