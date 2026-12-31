import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.GraphOfCover
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ExtensionByZeroMaps
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.IntegralPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ProperBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.StalkCriterion
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.PushPullCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem rlInv_of_leaves (hP : PieceCalculus Λ) (hLin : OpLin Λ l) (hZ : OpZero Λ l) (hMd : ModelProperties Λ l) (hOD : OpDef Λ l)
    (hFr : LimitPieceFrameCartesian Λ l) (hYQ : PiecePullbackPushforward.RestrictedPullbackIsPush Λ l) (hE : PiecePullbackPushforward.PullbackPushExtension Λ l) : RealizesCoverInverse Λ l :=
  rlInv Λ l hP hLin hZ hMd hOD (limitPieceSupportInClosure_holds Λ l)
    (PiecePullbackPushforward.invPush_of Λ l (FibreSupportOfCartesian.fibrePullbackIsPush_of_cartPt Λ l (PiecePullbackStalkIso.cartPt hFr)) hYQ hE) (InverseWeightOfNaturality.wtInv hP hMd hFr)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace RestrictedBaseChangePush
variable {Λ : Type} [CommRing Λ] {X S T P : SmallScheme₂}

theorem exists_res (e : T ⟶ S) {N W : D Λ S} (a : DerivedArrowOver (𝟙 S) 0 N W) :
    ∃ ae : DerivedArrowOver (𝟙 T) 0 ((derivedEtalePullback Λ e).obj N) ((derivedEtalePullback Λ e).obj W),
      ae.comp (DerivedArrowOver.cartesianArrow e W) e 0 (Category.id_comp e) = (DerivedArrowOver.cartesianArrow e N).comp a e 0 (Category.comp_id e) :=
  (DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cart_isCartesianOfDegree e W) (𝟙 T) e (Category.id_comp e) 0 0 (by omega) _).2 _

theorem baseChange_comp_restrict {p : X ⟶ S} {e : T ⟶ S} {fst : P ⟶ X} {snd : P ⟶ T} {W' : D Λ X} {N W : D Λ S}
    (π : DerivedArrowOver p 0 W' N) (a : DerivedArrowOver (𝟙 S) 0 N W)
    (πe : DerivedArrowOver snd 0 ((derivedEtalePullback Λ fst).obj W') ((derivedEtalePullback Λ e).obj N))
    (ψe : DerivedArrowOver snd 0 ((derivedEtalePullback Λ fst).obj W') ((derivedEtalePullback Λ e).obj W))
    (hπ : IsBC πe π (DerivedArrowOver.cartesianArrow fst W') (DerivedArrowOver.cartesianArrow e N))
    (hψ : IsBC ψe (π.comp a p 0 (Category.comp_id p)) (DerivedArrowOver.cartesianArrow fst W') (DerivedArrowOver.cartesianArrow e W))
    (ae : DerivedArrowOver (𝟙 T) 0 ((derivedEtalePullback Λ e).obj N) ((derivedEtalePullback Λ e).obj W))
    (hae : ae.comp (DerivedArrowOver.cartesianArrow e W) e 0 (Category.id_comp e) = (DerivedArrowOver.cartesianArrow e N).comp a e 0 (Category.comp_id e)) :
    πe.comp ae snd 0 (Category.comp_id snd) = ψe := by
  have w : snd ≫ e = fst ≫ p := hψ.sq.w.symm
  apply (DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cart_isCartesianOfDegree e W) snd (fst ≫ p) w 0 0 (by omega) _).1
  have e1 := DerivedArrowOver.comp_assoc πe ae (DerivedArrowOver.cartesianArrow e W) (Category.comp_id snd) (Category.id_comp e) w
    (a := 0) (b := 0) (c := 0) (by omega) (by omega) (by omega)
  have e2 := DerivedArrowOver.comp_assoc πe (DerivedArrowOver.cartesianArrow e N) a w (Category.comp_id e) (Category.comp_id (fst ≫ p))
    (a := 0) (b := 0) (c := 0) (by omega) (by omega) (by omega)
  have e3 := DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow fst W') π a rfl (Category.comp_id p) (Category.comp_id (fst ≫ p))
    (a := 0) (b := 0) (c := 0) (by omega) (by omega) (by omega)
  have w1 := hπ.w
  have w2 := hψ.w
  simp only at e1 e2 e3 w1 w2 ⊢
  rw [e1, hae, ← e2, w1, e3, w2]

theorem push_iff {p : X ⟶ S} {e : T ⟶ S} {fst : P ⟶ X} {snd : P ⟶ T} (hbc : BCAlong Λ p e) {W' : D Λ X}
    {N W : D Λ S} (π : DerivedArrowOver p 0 W' N) (hπ : π.IsPush) (hW' : Bdd W') (a : DerivedArrowOver (𝟙 S) 0 N W)
    (ψe : DerivedArrowOver snd 0 ((derivedEtalePullback Λ fst).obj W') ((derivedEtalePullback Λ e).obj W))
    (hψ : IsBC ψe (π.comp a p 0 (Category.comp_id p)) (DerivedArrowOver.cartesianArrow fst W') (DerivedArrowOver.cartesianArrow e W)) :
    ψe.IsPush ↔ ((DerivedArrowOver.cartesianArrow e N).comp a e 0 (Category.comp_id e)).IsCartesianOfDegree := by
  obtain ⟨πe, hπe⟩ := exists_isBC hψ.sq π (DerivedArrowOver.cartesianArrow fst W') (DerivedArrowOver.cartesianArrow e N) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hπe' : πe.IsPush := hbc πe π _ _ hπe hW' hπ
  obtain ⟨ae, hae⟩ := exists_res e a
  have heq := baseChange_comp_restrict π a πe ψe hπe hψ ae hae
  rw [← hae, ← heq]
  constructor
  · intro h
    have h1 : ae.IsPush := DerivedArrowOver.IsPush.of_comp _ _ h hπe'
    exact DerivedArrowOver.IsCartesianOfDegree.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree ae).1 h1) (DerivedArrowOver.cart_isCartesianOfDegree e W) _ _
  · intro h
    have h1 : ae.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h (DerivedArrowOver.cart_isCartesianOfDegree e W)
    exact DerivedArrowOver.IsPush.comp hπe' ((DerivedArrowOver.isPush_iff_isCartesianOfDegree ae).2 h1) _ _

theorem exists_cartesian_comparison_over_id {f : X ⟶ S} {K K' : D Λ X} {L : D Λ S} {φ : DerivedArrowOver f 0 K L} {φ' : DerivedArrowOver f 0 K' L}
    (h : φ.IsCartesianOfDegree) (h' : φ'.IsCartesianOfDegree) : ∃ γ : DerivedArrowOver (𝟙 X) 0 K K', γ.IsCartesianOfDegree ∧ γ.comp φ' f 0 = φ := by
  obtain ⟨γ, hγ⟩ := (h'.bij (𝟙 X) f (Category.id_comp f) 0 0 rfl K).2 φ
  simp only at hγ
  have hc : (γ.comp φ' f 0).IsCartesianOfDegree := by rw [hγ]; exact h
  exact ⟨γ, DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hc h', hγ⟩

end RestrictedBaseChangePush
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PushforwardFromOpen
variable {Λ : Type} [CommRing Λ]

theorem van_push {X S : SmallScheme₂} [IsQuasiCompactSeparated S] {p : X ⟶ S} (hp : UniversalPushforwardBaseChange Λ p) {W' : D Λ X} {N : D Λ S} {π : DerivedArrowOver p 0 W' N}
    (hπ : π.IsPush) (hW' : Bdd W') {F : Set S} (hv : VanOn W' (p.base ⁻¹' F)) : VanOn N F := by
  intro x hx
  obtain ⟨πx, hπx⟩ := exists_isBC (IsPullback.of_hasPullback p x.x) π (DerivedArrowOver.cartesianArrow (pullback.fst p x.x) W')
    (DerivedArrowOver.cartesianArrow x.x N) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hid : IsPullback (𝟙 X) p p (𝟙 S) := IsPullback.of_id_fst
  have hpx : πx.IsPush := hp p (𝟙 X) (𝟙 S) hid x.x πx π _ _ hπx hW' hπ
  apply cpt_isZero_of_push hpx
  apply VanOn.res_isZero hv
  intro w
  have h1 : (pullback.fst p x.x ≫ p).base w = (pullback.snd p x.x ≫ x.x).base w := by rw [pullback.condition]
  show p.base ((pullback.fst p x.x).base w) ∈ F
  rw [← Scheme.Hom.comp_apply, h1, Scheme.Hom.comp_apply, PieceSupportVanishing.pt_uniq ((pullback.snd p x.x).base w)]
  exact hx

theorem push_of_Y (hP : PieceCalculus Λ) {X S : SmallScheme₂} [IsQuasiCompactSeparated S] {p : X ⟶ S} (hp : UniversalPushforwardBaseChange Λ p) (s : TruncationPiece S) (s' : TruncationPiece X)
    {KX : D Λ X} {KS : D Λ S} (hKX : Bdd KX) (hKS : Bdd KS) (hF : s'.F = p.base ⁻¹' s.F)
    (hle : s'.Y ≤ p ⁻¹ᵁ s.Y) (ψ : DerivedArrowOver p 0 (s'.ob KX) (s.ob KS))
    (hψY : ∀ ψY : DerivedArrowOver (pullback.snd p s.Y.ι) 0 ((derivedEtalePullback Λ (pullback.fst p s.Y.ι)).obj (s'.ob KX))
      ((derivedEtalePullback Λ s.Y.ι).obj (s.ob KS)), IsBC ψY ψ (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow s.Y.ι _) → ψY.IsPush) : ψ.IsPush := by
  obtain ⟨n, hn⟩ := id hKX
  have : (s'.ob KX).IsGE n := (hP.bdd s' n hn).1
  have hW' : Bdd (s'.ob KX) := ⟨n, inferInstance⟩
  obtain ⟨N, π, -, hπ⟩ := DerivedArrowOver.exists_push p (s'.ob KX) n
  obtain ⟨a, ha⟩ := (hπ.bij (𝟙 S) p (Category.comp_id _) 0 0 (by omega) (s.ob KS)).2 ψ
  simp only at ha
  have hbc : BCAlong Λ p s.Y.ι := baseChangeAlong_etale p s.Y.ι
  obtain ⟨ψY, hψYbc⟩ := exists_isBC (IsPullback.of_hasPullback p s.Y.ι) ψ
    (DerivedArrowOver.cartesianArrow (pullback.fst p s.Y.ι) (s'.ob KX)) (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob KS)) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hψYp := hψY ψY hψYbc
  rw [← ha] at hψYbc
  have haY := (RestrictedBaseChangePush.push_iff hbc π hπ hW' a ψY hψYbc).1 hψYp
  obtain ⟨πY, hπY⟩ := exists_isBC (IsPullback.of_hasPullback p s.Y.ι) π
    (DerivedArrowOver.cartesianArrow (pullback.fst p s.Y.ι) (s'.ob KX)) (DerivedArrowOver.cartesianArrow s.Y.ι N) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hvW' : VanOn (s'.ob KX) s'.F := fun x hx => PieceSupportVanishing.piece_vanishesOn_compl (pairUnivClosed s'.F s'.cF) (s'.mid KX) x
    (by simp [pairUnivClosed, hx])
  have hvN : VanOn N s.F := van_push hp hπ hW' (by rw [← hF]; exact hvW')
  have hvN1 : VanOn ((derivedEtalePullback Λ (𝟙 S)).obj N) s.F := by
    have h := res_vanOn_pull (DerivedArrowOver.cart_isCartesianOfDegree (𝟙 S) N) hvN
    simpa using h
  have hvW : VanOn (s.ob KS) s.F := fun x hx => PieceSupportVanishing.piece_vanishesOn_compl (pairUnivClosed s.F s.cF) (s.mid KS) x
    (by simp [pairUnivClosed, hx])
  have hvW1 : VanOn ((derivedEtalePullback Λ (𝟙 S)).obj (s.ob KS)) s.F := by
    have h := res_vanOn_pull (DerivedArrowOver.cart_isCartesianOfDegree (𝟙 S) (s.ob KS)) hvW
    simpa using h
  have hvN' : VanOn ((derivedEtalePullback Λ p).obj N) s'.F := by
    rw [hF]; exact res_vanOn_pull (DerivedArrowOver.cart_isCartesianOfDegree p N) hvN
  obtain ⟨γ, hγ, hγe⟩ := RestrictedBaseChangePush.exists_cartesian_comparison_over_id (hP.res s hKS) haY
  have hkk : 𝟙 s.Y.toScheme ≫ s.Y.ι = s.Y.ι ≫ 𝟙 S := (Category.id_comp _).trans (Category.comp_id _).symm
  obtain ⟨b, hb⟩ := (hP.adj s (𝟙 S) 0 N hKS hvN1).2 ((γ.comp (DerivedArrowOver.cartesianArrow s.Y.ι N) (s.Y.ι ≫ 𝟙 S) 0 hkk))
  simp only at hb
  have hkey : ((DerivedArrowOver.cartesianArrow s.Y.ι N).comp a s.Y.ι 0 (Category.comp_id _)).comp b s.Y.ι 0 (Category.comp_id _) =
      DerivedArrowOver.cartesianArrow s.Y.ι N := by
    have hγp : γ.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree γ).2 hγ
    apply (hγp.bij s.Y.ι (s.Y.ι ≫ 𝟙 S) hkk 0 0 (by omega) N).1
    have e1 := DerivedArrowOver.comp_assoc γ ((DerivedArrowOver.cartesianArrow s.Y.ι N).comp a s.Y.ι 0 (Category.comp_id _)) b (Category.id_comp _)
      (Category.comp_id _) rfl (a := 0) (b := 0) (c := 0) (by omega) (by omega) (by omega)
    beta_reduce
    rw [← e1, hγe, hb]
  have h2 : b.comp a (𝟙 S) 0 = DerivedArrowOver.id (s.ob KS) := by
    apply (hP.adj s (𝟙 S) 0 (s.ob KS) hKS hvW1).1
    beta_reduce
    have e1 := DerivedArrowOver.comp_assoc (s.res KS) b a (ef := s.Y.ι ≫ 𝟙 S) (fg := 𝟙 S) (efg := s.Y.ι ≫ 𝟙 S) rfl
      (Category.id_comp _) (Category.comp_id _) (a := 0) (b := 0) (c := 0) (by omega) (by omega) (by omega)
    have e2 := DerivedArrowOver.comp_assoc γ (DerivedArrowOver.cartesianArrow s.Y.ι N) a (ef := s.Y.ι ≫ 𝟙 S) (fg := s.Y.ι) (efg := s.Y.ι ≫ 𝟙 S) hkk
      (Category.comp_id _) (Category.comp_id _) (a := 0) (b := 0) (c := 0) (by omega) (by omega) (by omega)
    have e3 := DerivedArrowOver.comp_assoc γ ((DerivedArrowOver.cartesianArrow s.Y.ι N).comp a s.Y.ι 0 (Category.comp_id _)) (DerivedArrowOver.id (s.ob KS))
      (ef := s.Y.ι) (fg := s.Y.ι) (efg := s.Y.ι ≫ 𝟙 S) (Category.id_comp _) (Category.comp_id _) rfl
      (a := 0) (b := 0) (c := 0) (by omega) (by omega) (by omega)
    rw [← e1, hb, e2, ← hγe, e3, DerivedArrowOver.comp_id]
  obtain ⟨ι', hι'⟩ : ∃ ι' : s'.Y.toScheme ⟶ pullback p s.Y.ι, ι' ≫ pullback.fst p s.Y.ι = s'.Y.ι :=
    ⟨pullback.lift s'.Y.ι (p.resLE s.Y s'.Y hle) (by rw [Scheme.Hom.resLE_comp_ι]), pullback.lift_fst _ _ _⟩
  obtain ⟨ν, hν⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst p s.Y.ι) (s'.ob KX)) ι' s'.Y.ι hι' 0 0
    (by omega) (s'.inn KX)).2 (s'.res KX)
  simp only at hν
  have w : pullback.snd p s.Y.ι ≫ s.Y.ι = pullback.fst p s.Y.ι ≫ p := pullback.condition.symm
  have hin : (DerivedArrowOver.cartesianArrow (pullback.fst p s.Y.ι) (s'.ob KX)).comp (π.comp (a.comp b (𝟙 S) 0) p 0)
      (pullback.fst p s.Y.ι ≫ p) 0 = (DerivedArrowOver.cartesianArrow (pullback.fst p s.Y.ι) (s'.ob KX)).comp π (pullback.fst p s.Y.ι ≫ p) 0 := by
    have g1 := DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow (pullback.fst p s.Y.ι) (s'.ob KX)) π (a.comp b (𝟙 S) 0)
      (ef := pullback.fst p s.Y.ι ≫ p) (fg := p) (efg := pullback.fst p s.Y.ι ≫ p) rfl (Category.comp_id _)
      (Category.comp_id _) (a := 0) (b := 0) (c := 0) (by omega) (by omega) (by omega)
    have g2 := DerivedArrowOver.comp_assoc πY (DerivedArrowOver.cartesianArrow s.Y.ι N) (a.comp b (𝟙 S) 0) (ef := pullback.fst p s.Y.ι ≫ p)
      (fg := s.Y.ι) (efg := pullback.fst p s.Y.ι ≫ p) w (Category.comp_id _) (Category.comp_id _)
      (a := 0) (b := 0) (c := 0) (by omega) (by omega) (by omega)
    have g3 := DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow s.Y.ι N) a b (ef := s.Y.ι) (fg := 𝟙 S) (efg := s.Y.ι) (Category.comp_id _)
      (Category.id_comp _) (Category.comp_id _) (a := 0) (b := 0) (c := 0) (by omega) (by omega) (by omega)
    have hw := hπY.w
    rw [← g1, ← hw, g2, ← g3, hkey, hw]
  have h1 : a.comp b (𝟙 S) 0 = DerivedArrowOver.id N := by
    apply (hπ.bij (𝟙 S) p (Category.comp_id _) 0 0 (by omega) N).1
    beta_reduce
    rw [DerivedArrowOver.comp_id]
    apply (hP.adj s' p 0 N hKX hvN').1
    beta_reduce
    have f1 := DerivedArrowOver.comp_assoc ν (DerivedArrowOver.cartesianArrow (pullback.fst p s.Y.ι) (s'.ob KX)) (π.comp (a.comp b (𝟙 S) 0) p 0)
      (ef := s'.Y.ι) (fg := pullback.fst p s.Y.ι ≫ p) (efg := s'.Y.ι ≫ p) hι' rfl (by rw [← hι', Category.assoc])
      (a := 0) (b := 0) (c := 0) (by omega) (by omega) (by omega)
    have f2 := DerivedArrowOver.comp_assoc ν (DerivedArrowOver.cartesianArrow (pullback.fst p s.Y.ι) (s'.ob KX)) π
      (ef := s'.Y.ι) (fg := pullback.fst p s.Y.ι ≫ p) (efg := s'.Y.ι ≫ p) hι' rfl (by rw [← hι', Category.assoc])
      (a := 0) (b := 0) (c := 0) (by omega) (by omega) (by omega)
    rw [← hν, f1, f2, hin]
  have hac : a.IsCartesianOfDegree := hasPerfectNormalisedTrace_isCartesianOfDegree_of_inv a b h1 h2
  rw [← ha]
  exact DerivedArrowOver.IsPush.comp hπ ((DerivedArrowOver.isPush_iff_isCartesianOfDegree a).2 hac) _ _

end PushforwardFromOpen

theorem extY_holds (Λ : Type) [CommRing Λ] (l : ℕ) : PiecePullbackPushforward.PullbackPushExtension Λ l := by
  intro hP hM O K _ _ _ _ _ hl hL B A p s s' _ hB _ _ _ hF hY hψY
  have hMd := hM O K hl hL
  have hΨB : (B.Ψ Λ).IsGE 0 := (hMd.1 B).2.2.1
  have hΨA : (A.Ψ Λ).IsGE 0 := (hMd.1 A).2.2.1
  exact PushforwardFromOpen.push_of_Y hP (PieceVanishingLocus.properBaseChange_cover p hB) s s' ⟨0, hΨB⟩ ⟨0, hΨA⟩ hF hY.le (InverseCoverWeights.ψp Λ p s s') hψY

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CutPointsEquivalence
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme OpenCorrespondenceFiniteness CutPointWeightSupport
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem range_pt {k : Type} [Field k] {X : SmallScheme₂} (g : Sp k ⟶ X) : Set.range g.base = {g (closedPoint k)} := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    rw [pt_eq q]; rfl
  · rintro rfl
    exact ⟨_, rfl⟩

theorem pt_x {A : IntegralModel₂ O K} (x : A.SpecialFibrePoints₂) {Y : SmallScheme₂} (g : Sp (ResidueField O) ⟶ Y) (h : Y ⟶ A.M) (e : g ≫ h = x.1) :
    h (g (closedPoint (ResidueField O))) = x.pt := by
  have := congrArg (fun f : Sp (ResidueField O) ⟶ A.M => f (closedPoint (ResidueField O))) e
  exact this

variable {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M)

theorem fwd_mem (V : A.M.Opens) (x : A.SpecialFibrePoints₂) (hV : x.pt ∈ V) (a : Sp (ResidueField O) ⟶ cS γ s)
    (h1 : a ≫ (cι γ s ≫ γ.c₂) = x.1) (h2 : (cι γ s ≫ γ.c₁) (a (closedPoint (ResidueField O))) ∈ s'.L) :
    Set.range (a ≫ cι γ s).base ⊆ Set.range (gO γ s' V).ι.base := by
  rw [range_pt, Set.singleton_subset_iff, Scheme.Opens.range_ι]
  have e2 := pt_x x (a ≫ cι γ s) γ.c₂ (by rw [Category.assoc]; exact h1)
  have h2' : γ.c₁ ((a ≫ cι γ s) (closedPoint (ResidueField O))) ∈ s'.L := h2
  refine ⟨?_, h2'.1, h2'.2.2⟩
  show γ.c₂ ((a ≫ cι γ s) (closedPoint (ResidueField O))) ∈ (V : Set A.M)
  rw [e2]; exact hV

theorem closedPoint_mem_cutClosedSet (V : A.M.Opens) (x : A.SpecialFibrePoints₂) (hx : x.pt ∈ s.L) (b : Sp (ResidueField O) ⟶ (gO γ s' V).toScheme)
    (h1 : b ≫ (gO γ s' V).ι ≫ γ.c₂ = x.1) :
    (b ≫ (gO γ s' V).ι) (closedPoint (ResidueField O)) ∈ (cutClosedSet γ s : Set γ.C.M) := by
  have e2 := pt_x x (b ≫ (gO γ s' V).ι) γ.c₂ (by rw [Category.assoc]; exact h1)
  show γ.c₂ _ ∈ s.t.T ∪ (s.Y : Set A.M)ᶜ
  rw [e2]; exact Or.inl hx.2.1

theorem fst_closedPoint_mem_L (hA : γ.Adm s' s) (V : A.M.Opens) (x : A.SpecialFibrePoints₂) (hx : x.pt ∈ s.L)
    (b : Sp (ResidueField O) ⟶ (gO γ s' V).toScheme) (h1 : b ≫ (gO γ s' V).ι ≫ γ.c₂ = x.1) :
    γ.c₁ ((b ≫ (gO γ s' V).ι) (closedPoint (ResidueField O))) ∈ s'.L := by
  have e2 := pt_x x (b ≫ (gO γ s' V).ι) γ.c₂ (by rw [Category.assoc]; exact h1)
  have hm : (b ≫ (gO γ s' V).ι) (closedPoint (ResidueField O)) ∈ Set.range (gO γ s' V).ι.base :=
    ⟨b (closedPoint (ResidueField O)), rfl⟩
  rw [Scheme.Opens.range_ι] at hm
  exact tgt_L (V := V) hA _ hm (by rw [e2]; exact hx)

theorem pts_equiv (hA : γ.Adm s' s) (V : A.M.Opens) (x : A.SpecialFibrePoints₂) (hx : x.pt ∈ s.L) (hV : x.pt ∈ V) :
    ∃ e : {a : Sp (ResidueField O) ⟶ cS γ s // a ≫ (cι γ s ≫ γ.c₂) = x.1 ∧
        (cι γ s ≫ γ.c₁) (a (closedPoint (ResidueField O))) ∈ s'.L} ≃
      {b : Sp (ResidueField O) ⟶ (gO γ s' V).toScheme // b ≫ (gO γ s' V).ι ≫ γ.c₂ = x.1},
      ∀ a, (e a).1 ≫ (gO γ s' V).ι = a.1 ≫ cι γ s := by
  let F : {a : Sp (ResidueField O) ⟶ cS γ s // a ≫ (cι γ s ≫ γ.c₂) = x.1 ∧
        (cι γ s ≫ γ.c₁) (a (closedPoint (ResidueField O))) ∈ s'.L} →
      {b : Sp (ResidueField O) ⟶ (gO γ s' V).toScheme // b ≫ (gO γ s' V).ι ≫ γ.c₂ = x.1} := fun a =>
    ⟨IsOpenImmersion.lift (gO γ s' V).ι (a.1 ≫ cι γ s) (fwd_mem γ s' s V x hV a.1 a.2.1 a.2.2), by
      rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc]; exact a.2.1⟩
  have hF : ∀ a, (F a).1 ≫ (gO γ s' V).ι = a.1 ≫ cι γ s := fun a => IsOpenImmersion.lift_fac _ _ _
  have hk : ∀ b : {b : Sp (ResidueField O) ⟶ (gO γ s' V).toScheme // b ≫ (gO γ s' V).ι ≫ γ.c₂ = x.1},
      ∃ a : Sp (ResidueField O) ⟶ cS γ s, a ≫ cι γ s = b.1 ≫ (gO γ s' V).ι := fun b =>
    klift γ.C.M (cutClosedSet γ s) _ (b.1 ≫ (gO γ s' V).ι) (closedPoint_mem_cutClosedSet γ s' s V x hx b.1 b.2)
  let Gb : {b : Sp (ResidueField O) ⟶ (gO γ s' V).toScheme // b ≫ (gO γ s' V).ι ≫ γ.c₂ = x.1} →
      {a : Sp (ResidueField O) ⟶ cS γ s // a ≫ (cι γ s ≫ γ.c₂) = x.1 ∧
        (cι γ s ≫ γ.c₁) (a (closedPoint (ResidueField O))) ∈ s'.L} := fun b =>
    ⟨Classical.choose (hk b), by
      have hc := Classical.choose_spec (hk b)
      refine ⟨?_, ?_⟩
      · rw [← Category.assoc, hc, Category.assoc]; exact b.2
      · have h3 := fst_closedPoint_mem_L γ s' s hA V x hx b.1 b.2
        have e3 : (Classical.choose (hk b) ≫ cι γ s ≫ γ.c₁) (closedPoint (ResidueField O)) =
            γ.c₁ ((b.1 ≫ (gO γ s' V).ι) (closedPoint (ResidueField O))) := by
          rw [← Category.assoc, hc]; rfl
        exact e3 ▸ h3⟩
  have hGb : ∀ b, (Gb b).1 ≫ cι γ s = b.1 ≫ (gO γ s' V).ι := fun b => Classical.choose_spec (hk b)
  refine ⟨⟨F, Gb, fun a => ?_, fun b => ?_⟩, hF⟩
  · apply Subtype.ext
    apply (cancel_mono (cι γ s)).1
    rw [hGb, hF]
  · apply Subtype.ext
    apply (cancel_mono (gO γ s' V).ι).1
    rw [hF, hGb]

end CutPointsEquivalence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FibreTransportAtPoint
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ]
def FibreBaseChangeOfPush : Prop := ∀ {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A)
  (V : A.M.Opens) (Γ : γ.C.M.Opens), A'.HasProperBaseChange Λ → Γ ≤ γ.c₂ ⁻¹ᵁ V → ∀ ⦃JC : D Λ γ.C.M⦄
  (eC : DerivedArrowOver Γ.ι 0 (done Λ Γ.toScheme) JC), eC.IsExt0 → ∀ x : A.SpecialFibrePoints₂, x.pt ∈ V →
  {z : γ.C.SpecialFibrePoints₂ | z.pt ∈ Γ ∧ z.map γ.c₂ γ.o₂ = x}.Finite →
  ∀ ⦃G'' : SmallScheme₂⦄ ⦃g'' : G'' ⟶ γ.C.M⦄ ⦃p'' : G'' ⟶ Sp (ResidueField O)⦄ ⦃J'' : D Λ G''⦄
    ⦃P'' : D Λ (Sp (ResidueField O))⦄ (φ'' : DerivedArrowOver p'' 0 J'' P'') (ψ'' : DerivedArrowOver g'' 0 J'' JC)
    (χ'' : DerivedArrowOver x.1 0 P'' (chosenDerivedPush γ.c₂ JC)), IsBC φ'' (derivedPushArrow γ.c₂ JC) ψ'' χ'' →
  P''.IsGE 0 ∧ P''.IsLE 0 ∧
    Finite {a : Sp (ResidueField O) ⟶ Γ.toScheme // ∃ a' : Sp (ResidueField O) ⟶ G'', a' ≫ p'' = 𝟙 _ ∧ a' ≫ g'' = a ≫ Γ.ι} ∧
    Function.Bijective fun (v : EtaleHypercohomology P'' 0)
      (b : {a : Sp (ResidueField O) ⟶ Γ.toScheme // ∃ a' : Sp (ResidueField O) ⟶ G'', a' ≫ p'' = 𝟙 _ ∧ a' ≫ g'' = a ≫ Γ.ι}) =>
      (frS eC ψ'' b.1 (Classical.choose b.2) (Classical.choose_spec b.2).2).act (φ''.act v 0) 0
def TrAt {X Z : SmallScheme₂} (s : TruncationPiece X) (x : Z ⟶ X) {K : D Λ X} {N : D Λ Z} (β : DerivedArrowOver x 0 N K) (e : DerivedArrowOver x 0 N (s.ob K)) :
    Prop :=
  ∃ (v : Z ⟶ s.Y) (hv : v ≫ s.Y.ι = x) (a : DerivedArrowOver v 0 N (s.inn K)) (c : DerivedArrowOver x 0 N (lc s.t K).P),
    a.comp (s.res K) x 0 hv = e ∧ c.comp (lc s.t K).ρ x 0 = β ∧
      a.comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) x 0 hv = c.comp (lc s.t K).ι x 0
theorem isFr_iff {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A : IntegralModel₂ O K} (s : TruncationPiece A.M)
    {Ω : Type} [Field Ω] (x : Sp Ω ⟶ A.M) (e : DerivedArrowOver x 0 (done Λ (Sp Ω)) (s.ob (A.Ψ Λ))) :
    s.IsFr Λ x e ↔ TrAt Λ s x (A.frm Λ x) e := Iff.rfl
def TrEx : Prop := PieceCalculus Λ → ∀ ⦃X Z : SmallScheme₂⦄ (s : TruncationPiece X) (x : Z ⟶ X), Set.range x.base ⊆ s.L → ∀ ⦃K : D Λ X⦄, Bdd K →
  ∀ ⦃N : D Λ Z⦄ (β : DerivedArrowOver x 0 N K), ∃! e, TrAt Λ s x β e
def TrNat : Prop := PieceCalculus Λ → ∀ ⦃X Y Z : SmallScheme₂⦄ ⦃s' : TruncationPiece Y⦄ ⦃g : Y ⟶ X⦄ ⦃s : TruncationPiece X⦄, s'.TruncationPieceLeOver g s →
  ∀ ⦃K' : D Λ Y⦄ ⦃K : D Λ X⦄ (φ : DerivedArrowOver g 0 K' K), Bdd K' → Bdd K → ∀ (y : Z ⟶ Y) (yg : Z ⟶ X) (hyg : y ≫ g = yg),
  Set.range y.base ⊆ s'.L → Set.range yg.base ⊆ s.L → ∀ ⦃N : D Λ Z⦄ (β : DerivedArrowOver y 0 N K') (e : DerivedArrowOver y 0 N (s'.ob K')),
    TrAt Λ s' y β e → TrAt Λ s yg (β.comp φ yg 0 hyg) (e.comp (TruncationPiece.lo s' s φ) yg 0 hyg)
variable (l : ℕ)
open CutClosedSubscheme CutCorrespondenceConstruction CutOperatorArrow OpenCorrespondenceFiniteness in
def FrameCutArrowComparison : Prop := PieceCalculus Λ → ModelProperties Λ l → ForallTraits l fun O K _ _ _ _ => ∀ (hL : LiftP O K) (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A)
  (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (hPB : A'.HasProperBaseChange Λ) (hB : Bdd (s'.ob (A'.Ψ Λ))) (hA : γ.Adm s' s) (hQ : γ.HasFiniteTargets s'.L s.Y),
  IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s → ∀ (V : A.M.Opens) [Smooth (V.ι ≫ A.f)] ⦃JC : D Λ γ.C.M⦄
  (eC : DerivedArrowOver (gO γ s' V).ι 0 (done Λ (gO γ s' V).toScheme) JC), eC.IsExt0 →
  ∀ (κC : DerivedArrowOver (𝟙 γ.C.M) 0 (done Λ γ.C.M) JC),
  IsKap (gO γ s' V).ι (Category.comp_id _) (DerivedArrowOver.id (done Λ γ.C.M)) eC κC →
  ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → x.pt ∈ V →
  ∀ ⦃G' : SmallScheme₂⦄ ⦃g' : G' ⟶ cS γ s⦄ ⦃p' : G' ⟶ Sp (ResidueField O)⦄ ⦃J' : D Λ G'⦄ ⦃P' : D Λ (Sp (ResidueField O))⦄
    (φ' : DerivedArrowOver p' 0 J' P') (ψ : DerivedArrowOver g' 0 J' (cW γ s' s Λ)) (χ : DerivedArrowOver x.1 0 P' (correspondencePushforward γ s' s Λ)),
    IsBC φ' (derivedPushArrow (cι γ s ≫ γ.c₂) (cW γ s' s Λ)) ψ χ →
  ∀ ⦃G'' : SmallScheme₂⦄ ⦃g'' : G'' ⟶ γ.C.M⦄ ⦃p'' : G'' ⟶ Sp (ResidueField O)⦄ ⦃J'' : D Λ G''⦄
    ⦃P'' : D Λ (Sp (ResidueField O))⦄ (φ'' : DerivedArrowOver p'' 0 J'' P'') (ψ'' : DerivedArrowOver g'' 0 J'' JC)
    (χ'' : DerivedArrowOver x.1 0 P'' (chosenDerivedPush γ.c₂ JC)), IsBC φ'' (derivedPushArrow γ.c₂ JC) ψ'' χ'' →
  ∀ (τ' : DerivedArrowOver (𝟙 _) 0 (done Λ _) P') (τ'' : DerivedArrowOver (𝟙 _) 0 (done Λ _) P''),
    τ'.comp χ x.1 0 = (s.fr Λ x.1).comp (uCut γ s' s Λ) x.1 0 →
    τ''.comp χ'' x.1 0 = (A.frm Λ x.1).comp ((γ.uC Λ).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) x.1 0 →
  ∀ (w : EtaleHypercohomology P' 0) (v : EtaleHypercohomology P'' 0),
    (∀ (a : (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).LiftableFibrePoints x g' p')
      (b : {a : Sp (ResidueField O) ⟶ (gO γ s' V).toScheme //
        ∃ a' : Sp (ResidueField O) ⟶ G'', a' ≫ p'' = 𝟙 _ ∧ a' ≫ g'' = a ≫ (gO γ s' V).ι}),
      b.1 ≫ (gO γ s' V).ι = a.1 ≫ cι γ s →
      (frS eC ψ'' b.1 (Classical.choose b.2) (Classical.choose_spec b.2).2).act (φ''.act v 0) 0 =
        ((cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).frB ψ a).act (φ'.act w 0) 0) →
    τ'.act w 0 = τ''.act v 0
open CutClosedSubscheme CutCorrespondenceConstruction CutOperatorArrow OpenCorrespondenceFiniteness in
def SheafCutArrowComparison : Prop := PieceCalculus Λ → ModelProperties Λ l → ForallTraits l fun O K _ _ _ _ => ∀ (hL : LiftP O K) (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A)
  (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (hPB : A'.HasProperBaseChange Λ) (hB : Bdd (s'.ob (A'.Ψ Λ))) (hA : γ.Adm s' s) (hQ : γ.HasFiniteTargets s'.L s.Y),
  IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s → ∀ (V : A.M.Opens) [Smooth (V.ι ≫ A.f)] ⦃JC : D Λ γ.C.M⦄
  (eC : DerivedArrowOver (gO γ s' V).ι 0 (done Λ (gO γ s' V).toScheme) JC), eC.IsExt0 →
  ∀ (κC : DerivedArrowOver (𝟙 γ.C.M) 0 (done Λ γ.C.M) JC),
  IsKap (gO γ s' V).ι (Category.comp_id _) (DerivedArrowOver.id (done Λ γ.C.M)) eC κC →
  ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → x.pt ∈ V →
  ∀ ⦃G' : SmallScheme₂⦄ ⦃g' : G' ⟶ cS γ s⦄ ⦃p' : G' ⟶ Sp (ResidueField O)⦄ ⦃J' : D Λ G'⦄ ⦃P' : D Λ (Sp (ResidueField O))⦄
    (φ' : DerivedArrowOver p' 0 J' P') (ψ : DerivedArrowOver g' 0 J' (cW γ s' s Λ)) (χ : DerivedArrowOver x.1 0 P' (correspondencePushforward γ s' s Λ)),
    IsBC φ' (derivedPushArrow (cι γ s ≫ γ.c₂) (cW γ s' s Λ)) ψ χ →
  ∀ ⦃G'' : SmallScheme₂⦄ ⦃g'' : G'' ⟶ γ.C.M⦄ ⦃p'' : G'' ⟶ Sp (ResidueField O)⦄ ⦃J'' : D Λ G''⦄
    ⦃P'' : D Λ (Sp (ResidueField O))⦄ (φ'' : DerivedArrowOver p'' 0 J'' P'') (ψ'' : DerivedArrowOver g'' 0 J'' JC)
    (χ'' : DerivedArrowOver x.1 0 P'' (chosenDerivedPush γ.c₂ JC)), IsBC φ'' (derivedPushArrow γ.c₂ JC) ψ'' χ'' →
  ∀ ⦃JΨ : D Λ G''⦄ ⦃PΨ : D Λ (Sp (ResidueField O))⦄ (φΨ : DerivedArrowOver p'' 0 JΨ PΨ) (ψΨ : DerivedArrowOver g'' 0 JΨ (γ.C.Ψ Λ))
    (χΨ : DerivedArrowOver x.1 0 PΨ (γ.PP Λ)), IsBC φΨ (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)) ψΨ χΨ →
  ∀ (θ : DerivedArrowOver x.1 0 PΨ (s.ob (γ.PP Λ))), TrAt Λ s x.1 χΨ θ →
  ∀ (ν : DerivedArrowOver (𝟙 _) 0 PΨ P'), ν.comp χ x.1 0 = θ.comp (nuCut γ s' s Λ) x.1 0 →
  ∀ (μ : DerivedArrowOver (𝟙 _) 0 PΨ P''),
    μ.comp χ'' x.1 0 = χΨ.comp ((chosenDerivedPushMap γ.c₂ (γ.C.eta Λ)).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) x.1 0 →
  ∀ (w : EtaleHypercohomology P' 0) (v : EtaleHypercohomology P'' 0),
    (∀ (a : (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).LiftableFibrePoints x g' p')
      (b : {a : Sp (ResidueField O) ⟶ (gO γ s' V).toScheme //
        ∃ a' : Sp (ResidueField O) ⟶ G'', a' ≫ p'' = 𝟙 _ ∧ a' ≫ g'' = a ≫ (gO γ s' V).ι}),
      b.1 ≫ (gO γ s' V).ι = a.1 ≫ cι γ s →
      (frS eC ψ'' b.1 (Classical.choose b.2) (Classical.choose_spec b.2).2).act (φ''.act v 0) 0 =
        ((cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).frB ψ a).act (φ'.act w 0) 0) →
    ν.act w 0 = μ.act v 0
end FibreTransportAtPoint
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing

theorem fibreBaseChangeOfPush_holds (Λ : Type) [CommRing Λ] : FibreTransportAtPoint.FibreBaseChangeOfPush Λ := by
  intro O K _ _ _ _ A' A γ V Γ hPB hle JC eC hC x hxV hfin G'' g'' p'' J'' P'' φ'' ψ'' χ'' hbc
  have : IsAlgClosed (ResidueField O) := Trait.cl' (K := K)
  have sq := hbc.sq
  have hB : Bdd JC := ProperBaseChangeSpecialization.bounded_of_isExtensionByZero hC
  have : IsQuasiCompactSeparated (Sp (ResidueField O)) := ⟨inferInstance, inferInstance⟩
  have hpush : φ''.IsPush := (WeightedCorrespondence.properBaseChange_leg₂ γ hPB) γ.c₂ (𝟙 _) (𝟙 _) IsPullback.of_id_fst x.1 φ'' (derivedPushArrow γ.c₂ JC) ψ''
    χ'' hbc hB (derivedPushArrow_push γ.c₂ hB)
  have : IsProper p'' := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) sq inferInstance
  let up : {a : Sp (ResidueField O) ⟶ Γ.toScheme // ∃ a' : Sp (ResidueField O) ⟶ G'', a' ≫ p'' = 𝟙 _ ∧
      a' ≫ g'' = a ≫ Γ.ι} → (Sp (ResidueField O) ⟶ G'') := fun b => Classical.choose b.2
  have hs : ∀ b, up b ≫ p'' = 𝟙 _ := fun b => (Classical.choose_spec b.2).1
  have hg : ∀ b : {a : Sp (ResidueField O) ⟶ Γ.toScheme // ∃ a' : Sp (ResidueField O) ⟶ G'', a' ≫ p'' = 𝟙 _ ∧
      a' ≫ g'' = a ≫ Γ.ι}, up b ≫ g'' = b.1 ≫ Γ.ι := fun b => (Classical.choose_spec b.2).2
  have hover : ∀ b : {a : Sp (ResidueField O) ⟶ Γ.toScheme // ∃ a' : Sp (ResidueField O) ⟶ G'', a' ≫ p'' = 𝟙 _ ∧
      a' ≫ g'' = a ≫ Γ.ι}, (b.1 ≫ Γ.ι) ≫ γ.c₂ = x.1 := fun b => by
    rw [← hg b, Category.assoc, sq.w, ← Category.assoc, hs b, Category.id_comp]
  have hinj : Function.Injective up := fun b b' h => by
    apply Subtype.ext
    apply (cancel_mono Γ.ι).1
    rw [← hg b, ← hg b', h]
  have hfinB : Finite {a : Sp (ResidueField O) ⟶ Γ.toScheme // ∃ a' : Sp (ResidueField O) ⟶ G'', a' ≫ p'' = 𝟙 _ ∧
      a' ≫ g'' = a ≫ Γ.ι} := by
    have := hfin.to_subtype
    refine Finite.of_injective (fun b => (⟨⟨b.1 ≫ Γ.ι, by rw [← γ.o₂, ← Category.assoc, hover b, x.2]⟩,
      ⟨?_, Subtype.ext (hover b)⟩⟩ : {z : γ.C.SpecialFibrePoints₂ | z.pt ∈ Γ ∧ z.map γ.c₂ γ.o₂ = x})) ?_
    · have hm : (b.1 ≫ Γ.ι) (closedPoint (ResidueField O)) ∈ Set.range Γ.ι.base := ⟨_, rfl⟩
      rw [Scheme.Opens.range_ι] at hm
      exact hm
    · intro b b' h
      apply Subtype.ext
      apply (cancel_mono Γ.ι).1
      exact congrArg (fun z : {z : γ.C.SpecialFibrePoints₂ | z.pt ∈ Γ ∧ z.map γ.c₂ γ.o₂ = x} => z.1.1) h
  have hS : VanOn J'' (g'' ⁻¹' (Set.range Γ.ι.base)ᶜ) := res_vanOn_pull hbc.c₁ hC.2
  have hzero : ∀ y : Sp (ResidueField O) ⟶ G'', y ≫ p'' = 𝟙 _ → (∀ b, y ≠ up b) →
      IsZero ((derivedEtalePullback Λ y).obj J'') := by
    intro y hy hne
    by_cases hΓ : (y ≫ g'') (closedPoint (ResidueField O)) ∈ Set.range Γ.ι.base
    · exfalso
      have hr : Set.range (y ≫ g'').base ⊆ Set.range Γ.ι.base := by
        rw [CutPointsEquivalence.range_pt, Set.singleton_subset_iff]; exact hΓ
      let b : {a : Sp (ResidueField O) ⟶ Γ.toScheme // ∃ a' : Sp (ResidueField O) ⟶ G'', a' ≫ p'' = 𝟙 _ ∧
          a' ≫ g'' = a ≫ Γ.ι} := ⟨IsOpenImmersion.lift Γ.ι (y ≫ g'') hr, y, hy, (IsOpenImmersion.lift_fac _ _ _).symm⟩
      apply hne b
      apply sq.hom_ext
      · rw [hg b]; exact (IsOpenImmersion.lift_fac _ _ _).symm
      · rw [hs b, hy]
    · exact hS ⟨ResidueField O, y⟩ hΓ
  have hv := PointBijectionVanishing.van_off (Λ := Λ) p'' up hs J'' hzero
  have he : ∀ b : {a : Sp (ResidueField O) ⟶ Γ.toScheme // ∃ a' : Sp (ResidueField O) ⟶ G'', a' ≫ p'' = 𝟙 _ ∧
      a' ≫ g'' = a ≫ Γ.ι}, (frS eC ψ'' b.1 (Classical.choose b.2) (Classical.choose_spec b.2).2).IsCartesianOfDegree := by
    intro b
    have hex : ∃ r : DerivedArrowOver (Classical.choose b.2) 0 (done Λ _) J'',
        r.comp ψ'' (b.1 ≫ Γ.ι) 0 (Classical.choose_spec b.2).2 = (DerivedArrowOver.u b.1).comp eC (b.1 ≫ Γ.ι) 0 :=
      (hbc.c₁.bij _ _ (Classical.choose_spec b.2).2 0 0 (add_zero 0) _).2 _
    have hspec : (frS eC ψ'' b.1 (Classical.choose b.2) (Classical.choose_spec b.2).2).comp ψ'' (b.1 ≫ Γ.ι) 0
        (Classical.choose_spec b.2).2 = (DerivedArrowOver.u b.1).comp eC (b.1 ≫ Γ.ι) 0 := Classical.epsilon_spec hex
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hspec]; exact (DerivedArrowOver.cst_isCartesianOfDegree _).comp hC.1 rfl rfl) hbc.c₁
  have hbij : ∀ n : ℤ, Function.Bijective fun (v : EtaleHypercohomology P'' n) (b : {a : Sp (ResidueField O) ⟶ Γ.toScheme //
      ∃ a' : Sp (ResidueField O) ⟶ G'', a' ≫ p'' = 𝟙 _ ∧ a' ≫ g'' = a ≫ Γ.ι}) =>
      (frS eC ψ'' b.1 (Classical.choose b.2) (Classical.choose_spec b.2).2).act (φ''.act v n) n := by
    intro n
    have h1 := PointBijectionVanishing.bij_pts (Λ := Λ) p'' up hs hinj J'' hv
      (fun b => frS eC ψ'' b.1 (Classical.choose b.2) (Classical.choose_spec b.2).2) he n
    have h2 : Function.Bijective fun v : EtaleHypercohomology P'' n => φ''.act v n := hpush.acyc n n (zero_add n)
    exact h1.comp h2
  have hsub : ∀ n : ℤ, n ≠ 0 → Subsingleton (EtaleHypercohomology P'' n) := fun n hn => by
    have := FibreStalkFrames.subsingleton_cohomology_point (Λ := Λ) (Ω := ResidueField O) n hn
    exact (hbij n).1.subsingleton
  exact ⟨(isGE_iff_hypercohomology P'' 0).2 fun n hn => hsub n hn.ne, (isLE_iff_hypercohomology P'' 0).2 fun n hn => hsub n hn.ne', hfinB,
    hbij 0⟩

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FibreEquivalence
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme CutCorrespondenceConstruction OpenCorrespondenceFiniteness
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem exists_fibre_points_equiv {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (hA : γ.Adm s' s) (V : A.M.Opens) (x : A.SpecialFibrePoints₂) (hx : x.pt ∈ s.L) (hV : x.pt ∈ V)
    {G' : SmallScheme₂} {g' : G' ⟶ cS γ s} {p' : G' ⟶ Sp (ResidueField O)} (sq' : IsPullback g' p' (cι γ s ≫ γ.c₂) x.1)
    {G'' : SmallScheme₂} {g'' : G'' ⟶ γ.C.M} {p'' : G'' ⟶ Sp (ResidueField O)} (sq'' : IsPullback g'' p'' γ.c₂ x.1) :
    ∃ e : {a : Sp (ResidueField O) ⟶ cS γ s // ∃ _ : a ≫ (cι γ s ≫ γ.c₂) = x.1,
        (cι γ s ≫ γ.c₁) (a (closedPoint _)) ∈ s'.L ∧ ∃ a' : Sp (ResidueField O) ⟶ G', a' ≫ p' = 𝟙 _ ∧ a' ≫ g' = a} ≃
      {b : Sp (ResidueField O) ⟶ (gO γ s' V).toScheme //
        ∃ a' : Sp (ResidueField O) ⟶ G'', a' ≫ p'' = 𝟙 _ ∧ a' ≫ g'' = b ≫ (gO γ s' V).ι},
      ∀ a, (e a).1 ≫ (gO γ s' V).ι = a.1 ≫ cι γ s := by
  obtain ⟨E, hE⟩ := CutPointsEquivalence.pts_equiv γ s' s hA V x hx hV
  have hE' : ∀ b, (E.symm b).1 ≫ cι γ s = b.1 ≫ (gO γ s' V).ι := fun b => by
    rw [← hE, Equiv.apply_symm_apply]
  let F : {a : Sp (ResidueField O) ⟶ cS γ s // ∃ _ : a ≫ (cι γ s ≫ γ.c₂) = x.1,
        (cι γ s ≫ γ.c₁) (a (closedPoint _)) ∈ s'.L ∧ ∃ a' : Sp (ResidueField O) ⟶ G', a' ≫ p' = 𝟙 _ ∧ a' ≫ g' = a} →
      {b : Sp (ResidueField O) ⟶ (gO γ s' V).toScheme //
        ∃ a' : Sp (ResidueField O) ⟶ G'', a' ≫ p'' = 𝟙 _ ∧ a' ≫ g'' = b ≫ (gO γ s' V).ι} := fun a =>
    let b := E ⟨a.1, a.2.choose, a.2.choose_spec.1⟩
    ⟨b.1, sq''.lift (b.1 ≫ (gO γ s' V).ι) (𝟙 _) (by rw [Category.id_comp, Category.assoc]; exact b.2),
      sq''.lift_snd _ _ _, sq''.lift_fst _ _ _⟩
  let Gb : {b : Sp (ResidueField O) ⟶ (gO γ s' V).toScheme //
        ∃ a' : Sp (ResidueField O) ⟶ G'', a' ≫ p'' = 𝟙 _ ∧ a' ≫ g'' = b ≫ (gO γ s' V).ι} →
      {a : Sp (ResidueField O) ⟶ cS γ s // ∃ _ : a ≫ (cι γ s ≫ γ.c₂) = x.1,
        (cι γ s ≫ γ.c₁) (a (closedPoint _)) ∈ s'.L ∧ ∃ a' : Sp (ResidueField O) ⟶ G', a' ≫ p' = 𝟙 _ ∧ a' ≫ g' = a} :=
    fun b =>
    let hb : b.1 ≫ (gO γ s' V).ι ≫ γ.c₂ = x.1 := by
      obtain ⟨a', h1, h2⟩ := b.2
      rw [← Category.assoc, ← h2, Category.assoc, sq''.w, ← Category.assoc, h1, Category.id_comp]
    let a := E.symm ⟨b.1, hb⟩
    ⟨a.1, a.2.1, a.2.2, sq'.lift a.1 (𝟙 _) (by rw [Category.id_comp]; exact a.2.1), sq'.lift_snd _ _ _,
      sq'.lift_fst _ _ _⟩
  refine ⟨⟨F, Gb, fun a => ?_, fun b => ?_⟩, fun a => hE _⟩
  · apply Subtype.ext
    show (E.symm ⟨(E ⟨a.1, a.2.choose, a.2.choose_spec.1⟩).1, _⟩).1 = a.1
    rw [Subtype.coe_eta, Equiv.symm_apply_apply]
  · apply Subtype.ext
    show (E ⟨(E.symm _).1, _⟩).1 = b.1
    rw [Subtype.coe_eta, Equiv.apply_symm_apply]

end FibreEquivalence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CartesianToConstantSheaf
variable {Λ : Type} [CommRing Λ]
theorem id_act' {X : SmallScheme₂} {K : D Λ X} (η : EtaleHypercohomology K 0) : (DerivedArrowOver.id K).act η 0 = η := by
  rw [DerivedArrowOver.act_id_map _ _ (zero_add 0), DerivedArrowOver.id_comp]
theorem exists_act_inverse_of_cartesian {X : SmallScheme₂} {K L : D Λ X} {b : DerivedArrowOver (𝟙 X) 0 K L} (hb : b.IsCartesianOfDegree) :
    ∃ c : DerivedArrowOver (𝟙 X) 0 L K, (∀ w : EtaleHypercohomology K 0, b.act (c.act w 0) 0 = w) ∧ ∀ w : EtaleHypercohomology L 0, c.act (b.act w 0) 0 = w := by
  obtain ⟨c, hc⟩ := (hb.bij (𝟙 X) (𝟙 X) (by simp) 0 0 (by simp) L).2 (DerivedArrowOver.id L)
  have hc' : c.comp b (𝟙 X) 0 = DerivedArrowOver.id L := hc
  have hbc : b.comp c (𝟙 X) 0 = DerivedArrowOver.id K := by
    apply (hb.bij (𝟙 X) (𝟙 X) (by simp) 0 0 (by simp) K).1
    show (b.comp c (𝟙 X) 0).comp b (𝟙 X) 0 = (DerivedArrowOver.id K).comp b (𝟙 X) 0
    rw [DerivedArrowOver.comp_assoc b c b (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := 0) (c := 0)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0), hc', DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
  refine ⟨c, fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [DerivedArrowOver.act_act b c w (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0), hbc, id_act']
  · rw [DerivedArrowOver.act_act c b w (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0), hc', id_act']
theorem lc_const {Ω : Type} [Field Ω] {M : Type} (F : LocallyConstant (Sp Ω) M) :
    F = LocallyConstant.const _ (F (closedPoint Ω)) := by
  ext q
  rw [CutPointWeightSupport.pt_eq q]
  rfl
def ev {Ω : Type} [Field Ω] (M : ModuleCat.{0} Λ) : EtaleHypercohomology ((singleTerm₂ Λ (Sp Ω)).obj ((cst Λ (Sp Ω)).obj M)) 0 →ₗ[Λ] M :=
  { toFun := fun c ↦ lcEquiv (Sp Ω) M c (closedPoint Ω)
    map_add' := fun c d ↦ by rw [map_add]; rfl
    map_smul' := fun r c ↦ by rw [map_smul]; rfl }
theorem ev_inj {Ω : Type} [Field Ω] (M : ModuleCat.{0} Λ) : Function.Injective (ev (Ω := Ω) (Λ := Λ) M) := by
  intro c d h
  apply (lcEquiv (Sp Ω) M).injective
  rw [lc_const (lcEquiv (Sp Ω) M c), lc_const (lcEquiv (Sp Ω) M d)]
  exact congrArg _ h
theorem ev_surj {Ω : Type} [Field Ω] (M : ModuleCat.{0} Λ) : Function.Surjective (ev (Ω := Ω) (Λ := Λ) M) := by
  intro m
  refine ⟨(lcEquiv (Sp Ω) M).symm (LocallyConstant.const _ m), ?_⟩
  show lcEquiv (Sp Ω) M ((lcEquiv (Sp Ω) M).symm (LocallyConstant.const _ m)) (closedPoint Ω) = m
  rw [LinearEquiv.apply_symm_apply]
  rfl
theorem to_cst {Ω : Type} [Field Ω] [IsAlgClosed Ω] (P : D Λ (Sp Ω)) (h1 : P.IsGE 0) (h2 : P.IsLE 0) :
    ∃ (M : ModuleCat.{0} Λ) (b : DerivedArrowOver (𝟙 (Sp Ω)) 0 P ((singleTerm₂ Λ (Sp Ω)).obj ((cst Λ (Sp Ω)).obj M))), b.IsCartesianOfDegree := by
  have := cst_isEquivalence (Λ := Λ) (Ω := Ω)
  obtain ⟨F, a, ha⟩ := exists_single_isCartesianOfDegree P 0
  exact ⟨_, a.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (Sp Ω)).map ((cst Λ (Sp Ω)).objObjPreimageIso F).hom)) (𝟙 _) 0,
    ha.comp ((DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance) _ _⟩
theorem heart {Ω : Type} [Field Ω] [IsAlgClosed Ω] {P' P'' : D Λ (Sp Ω)} (h1 : P'.IsGE 0) (h2 : P'.IsLE 0)
    (h3 : P''.IsGE 0) (h4 : P''.IsLE 0) (f : EtaleHypercohomology P' 0 →ₗ[Λ] EtaleHypercohomology P'' 0) :
    ∃ ζ : DerivedArrowOver (𝟙 (Sp Ω)) 0 P'' P', ∀ w, ζ.act w 0 = f w := by
  obtain ⟨M', b', hb'⟩ := to_cst P' h1 h2
  obtain ⟨M'', b'', hb''⟩ := to_cst P'' h3 h4
  obtain ⟨c', hc'1, -⟩ := exists_act_inverse_of_cartesian hb'
  obtain ⟨c'', hc''1, -⟩ := exists_act_inverse_of_cartesian hb''
  let E := LinearEquiv.ofBijective (ev (Ω := Ω) M') ⟨ev_inj M', ev_surj M'⟩
  let g : M' →ₗ[Λ] M'' :=
    { toFun := fun μ ↦ ev M'' (c''.act (f (b'.act (E.symm μ) 0)) 0)
      map_add' := fun μ ν ↦ by
        show ev M'' (c''.act (f (b'.act (E.symm (μ + ν)) 0)) 0) = ev M'' (c''.act (f (b'.act (E.symm μ) 0)) 0) +
          ev M'' (c''.act (f (b'.act (E.symm ν) 0)) 0)
        rw [map_add, DerivedArrowOver.act_add, map_add, DerivedArrowOver.act_add, map_add]
      map_smul' := fun r μ ↦ by
        show ev M'' (c''.act (f (b'.act (E.symm (r • μ)) 0)) 0) = r • ev M'' (c''.act (f (b'.act (E.symm μ) 0)) 0)
        rw [map_smul, DerivedArrowOver.act_smul, map_smul, DerivedArrowOver.act_smul, map_smul] }
  let m : DerivedArrowOver (𝟙 (Sp Ω)) 0 ((singleTerm₂ Λ (Sp Ω)).obj ((cst Λ (Sp Ω)).obj M''))
      ((singleTerm₂ Λ (Sp Ω)).obj ((cst Λ (Sp Ω)).obj M')) :=
    DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (Sp Ω)).map ((cst Λ (Sp Ω)).map (ModuleCat.ofHom g)))
  refine ⟨b''.comp (m.comp c' (𝟙 _) 0) (𝟙 _) 0, fun w ↦ ?_⟩
  rw [← DerivedArrowOver.act_act b'' (m.comp c' (𝟙 _) 0) w (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0),
    ← DerivedArrowOver.act_act m c' w (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0)]
  have key : m.act (c'.act w 0) 0 = c''.act (f w) 0 := by
    apply ev_inj M''
    have h := lcEquiv_map (X := Sp Ω) (ModuleCat.ofHom g) (c'.act w 0) (closedPoint Ω)
    refine h.trans ?_
    show g (ev M' (c'.act w 0)) = ev M'' (c''.act (f w) 0)
    show ev M'' (c''.act (f (b'.act (E.symm (E (c'.act w 0))) 0)) 0) = _
    rw [LinearEquiv.symm_apply_apply, hc'1]
  rw [key, hc''1]
end CartesianToConstantSheaf
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme CutCorrespondenceConstruction CutOperatorArrow OpenCorrespondenceFiniteness

theorem fibreFrameComparison_of (Λ : Type) [CommRing Λ] (l : ℕ) (hV : FibreTransportAtPoint.FrameCutArrowComparison Λ l) : FibreFrameComparison Λ l := by
  intro hP hM O K _ _ _ _ _ hl hLift hL A' A γ s' s hPB hB hA hQ hT' hT V _ JC eC hC κC hκC x hx hxV G' g' p' J' P'
    φ' ψ χ hbc
  have : IsAlgClosed (ResidueField O) := Trait.cl' (K := K)
  obtain ⟨-, h'GE, h'LE, -, hV'⟩ := rlStk Λ l hP hM (rlShf hP hM) O K hl hLift A' A s' s
    (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)) hT' hT x hx.1 φ' ψ χ hbc
  have sq := IsPullback.of_hasPullback γ.c₂ x.1
  obtain ⟨φ'', hbc''⟩ := exists_isBC sq (derivedPushArrow γ.c₂ JC) (DerivedArrowOver.cartesianArrow (pullback.fst γ.c₂ x.1) JC)
    (DerivedArrowOver.cartesianArrow x.1 (chosenDerivedPush γ.c₂ JC)) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨h''GE, h''LE, -, hV''⟩ := fibreBaseChangeOfPush_holds Λ γ V (gO γ s' V) hPB inf_le_left eC hC x hxV
    (OpenCorrespondenceFiniteness.finite_closedPoints_gO hL hA hQ V x hx) φ'' _ _ hbc''
  obtain ⟨e, he⟩ := FibreEquivalence.exists_fibre_points_equiv γ s' s hA V x hx hxV hbc.sq sq
  let κ := cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)
  let M := EtaleHypercohomology (done Λ (Sp (ResidueField O))) 0
  let L1 : EtaleHypercohomology P' 0 →ₗ[Λ] (κ.LiftableFibrePoints x g' p' → M) :=
    { toFun := fun w a => (κ.frB ψ a).act (φ'.act w 0) 0
      map_add' := fun w w' => by funext a; simp only [DerivedArrowOver.act_add, Pi.add_apply]
      map_smul' := fun r w => by funext a; simp only [DerivedArrowOver.act_smul, Pi.smul_apply, RingHom.id_apply] }
  let L2 : EtaleHypercohomology ((derivedEtalePullback Λ x.1).obj (chosenDerivedPush γ.c₂ JC)) 0 →ₗ[Λ]
      ({b : Sp (ResidueField O) ⟶ (gO γ s' V).toScheme // ∃ a' : Sp (ResidueField O) ⟶ pullback γ.c₂ x.1,
        a' ≫ pullback.snd γ.c₂ x.1 = 𝟙 _ ∧ a' ≫ pullback.fst γ.c₂ x.1 = b ≫ (gO γ s' V).ι} → M) :=
    { toFun := fun v b => (frS eC (DerivedArrowOver.cartesianArrow (pullback.fst γ.c₂ x.1) JC) b.1 (Classical.choose b.2)
        (Classical.choose_spec b.2).2).act (φ''.act v 0) 0
      map_add' := fun w w' => by funext a; simp only [DerivedArrowOver.act_add, Pi.add_apply]
      map_smul' := fun r w => by funext a; simp only [DerivedArrowOver.act_smul, Pi.smul_apply, RingHom.id_apply] }
  let E2 := LinearEquiv.ofBijective L2 hV''
  let f : EtaleHypercohomology P' 0 →ₗ[Λ] EtaleHypercohomology ((derivedEtalePullback Λ x.1).obj (chosenDerivedPush γ.c₂ JC)) 0 :=
    E2.symm.toLinearMap ∘ₗ (LinearEquiv.funCongrLeft Λ M e.symm).toLinearMap ∘ₗ L1
  obtain ⟨ζ, hζ⟩ := CartesianToConstantSheaf.heart h'GE h'LE h''GE h''LE f
  have hval : ∀ a w, L2 (ζ.act w 0) (e a) = L1 w a := by
    intro a w
    have h1 : L2 (ζ.act w 0) = LinearEquiv.funCongrLeft Λ M e.symm (L1 w) := by
      rw [hζ]
      exact E2.apply_symm_apply _
    rw [h1]
    show L1 w (e.symm (e a)) = L1 w a
    rw [Equiv.symm_apply_apply]
  refine ⟨pullback γ.c₂ x.1, pullback.fst _ _, pullback.snd _ _, _, _, φ'', _, _, ζ, hbc'', ?_, e, he,
    fun a w => hval a w⟩
  intro τ'' hτ''
  obtain ⟨τ', hτ'⟩ := (hbc.c₂.bij (𝟙 _) x.1 (by simp) 0 0 (by omega) (done Λ _)).2
    ((s.fr Λ x.1).comp (uCut γ s' s Λ) x.1 0)
  have hτ'2 : τ'.comp χ x.1 0 = (s.fr Λ x.1).comp (uCut γ s' s Λ) x.1 0 := hτ'
  have key : ∀ w : EtaleHypercohomology P' 0, τ'.act w 0 = τ''.act (ζ.act w 0) 0 := fun w =>
    hV hP hM O K hl hLift hL A' A γ s' s hPB hB hA hQ hT' hT V eC hC κC hκC x hx hxV φ' ψ χ hbc φ'' _ _ hbc''
      τ' τ'' hτ'2 hτ'' w (ζ.act w 0) (fun a b hab => by
        have hb : b = e a := Subtype.ext ((cancel_mono (gO γ s' V).ι).1 (hab.trans (he a).symm))
        subst hb
        exact hval a w)
  have hz : τ' - τ''.comp ζ (𝟙 _) 0 = 0 := ptMod Λ (ResidueField O) P' h'GE h'LE _ fun w : EtaleHypercohomology P' 0 => by
    rw [sub_eq_add_neg, ← neg_one_smul Λ (τ''.comp ζ (𝟙 _) 0), DerivedArrowOver.add_act, DerivedArrowOver.smul_act, neg_one_smul,
      ← sub_eq_add_neg, key w, ← DerivedArrowOver.act_act τ'' ζ w (ef := 𝟙 _) (a := 0) (b := 0) (d := 0) (by simp) (by simp) (by simp) (by simp), sub_self]
  rw [← sub_eq_zero.1 hz]
  exact hτ'2

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace TransportAtComposition
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
theorem asc {W X Y Z : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {J : D Λ W} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M) {ef : W ⟶ Y} {fg : X ⟶ Z} {efg : W ⟶ Z}
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 (by rw [← h₂, ← h₃, ← h₁, Category.assoc]) :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (add_zero 0) (add_zero 0) (add_zero 0)
theorem trAt_comp {X Z : SmallScheme₂} {s : TruncationPiece X} {x : Z ⟶ X} {K : D Λ X} {N N' : D Λ Z} {β : DerivedArrowOver x 0 N K}
    {e : DerivedArrowOver x 0 N (s.ob K)} (h : FibreTransportAtPoint.TrAt Λ s x β e) (α : DerivedArrowOver (𝟙 Z) 0 N' N) :
    FibreTransportAtPoint.TrAt Λ s x (α.comp β x 0) (α.comp e x 0) := by
  obtain ⟨v, hv, a, c, h1, h2, h3⟩ := h
  refine ⟨v, hv, α.comp a v 0, α.comp c x 0, ?_, ?_, ?_⟩
  · rw [asc α a (s.res K) (Category.id_comp v) hv hv, h1]
  · rw [asc α c (lc s.t K).ρ (Category.id_comp x) (Category.comp_id x) (Category.comp_id x), h2]
  · rw [asc α a (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) (Category.id_comp v) hv hv, h3,
      asc α c (lc s.t K).ι (Category.id_comp x) (Category.comp_id x) (Category.comp_id x)]
    rfl
theorem trAt_comp' {X Z Z' : SmallScheme₂} {s : TruncationPiece X} {x : Z ⟶ X} {K : D Λ X} {N : D Λ Z} {N' : D Λ Z'}
    {β : DerivedArrowOver x 0 N K} {e : DerivedArrowOver x 0 N (s.ob K)} (h : FibreTransportAtPoint.TrAt Λ s x β e) {p : Z' ⟶ Z} (α : DerivedArrowOver p 0 N' N)
    (px : Z' ⟶ X) (hpx : p ≫ x = px) : FibreTransportAtPoint.TrAt Λ s px (α.comp β px 0 hpx) (α.comp e px 0 hpx) := by
  obtain ⟨v, hv, a, c, h1, h2, h3⟩ := h
  have hv' : (p ≫ v) ≫ s.Y.ι = px := by rw [Category.assoc, hv, hpx]
  refine ⟨p ≫ v, hv', α.comp a (p ≫ v) 0, α.comp c px 0 hpx, ?_, ?_, ?_⟩
  · rw [asc α a (s.res K) rfl hv hv', h1]
  · rw [asc α c (lc s.t K).ρ hpx (Category.comp_id x) (Category.comp_id px), h2]
  · rw [asc α a (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) rfl hv hv', h3,
      asc α c (lc s.t K).ι hpx (Category.comp_id x) (Category.comp_id px)]
    rfl
theorem le_id {X : SmallScheme₂} (s : TruncationPiece X) : s.TruncationPieceLeOver (𝟙 X) s := fun _ ↦ ⟨fun h ↦ h, fun h _ ↦ ⟨h, fun h ↦ h, fun h ↦ h⟩⟩
end TransportAtComposition
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme CutCorrespondenceConstruction CutOperatorArrow OpenCorrespondenceFiniteness TransportAtComposition in
theorem FibreTransportAtPoint.frameCutArrowComparison_of (Λ : Type) [CommRing Λ] (l : ℕ) (hW : FibreTransportAtPoint.SheafCutArrowComparison Λ l) (hN : FibreTransportAtPoint.TrNat Λ)
    (hE : FibreTransportAtPoint.TrEx Λ) : FibreTransportAtPoint.FrameCutArrowComparison Λ l := by
  intro hP hM O K _ _ _ _ _ hl hLift hL A' A γ s' s hPB hB hA hQ hT' hT V _ JC eC heC κC hκC x hx hxV
    G' g' p' J' P' φ' ψ χ hbc G'' g'' p'' J'' P'' φ'' ψ'' χ'' hbc'' τ' τ'' hτ' hτ'' w v hval
  have hΨC : Bdd (γ.C.Ψ Λ) := ⟨0, ((hM O K hl hLift).1 γ.C).2.2.1⟩
  have hΨA : Bdd (A.Ψ Λ) := ⟨0, ((hM O K hl hLift).1 A).2.2.1⟩
  have hPP : Bdd (γ.PP Λ) := (derivedPushArrow_push γ.c₂ hΨC).bdd hΨC
  have hxL : Set.range x.1.base ⊆ s.L := by
    rw [CutPointsEquivalence.range_pt]; exact Set.singleton_subset_iff.2 hx
  obtain ⟨φΨ, hbcΨ⟩ := exists_isBC hbc''.sq (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)) (DerivedArrowOver.cartesianArrow g'' (γ.C.Ψ Λ))
    (DerivedArrowOver.cartesianArrow x.1 (γ.PP Λ)) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨θ, hθ, -⟩ := hE hP s x.1 hxL hPP (DerivedArrowOver.cartesianArrow x.1 (γ.PP Λ))
  obtain ⟨τΨ, hτΨ⟩ := (hbcΨ.c₂.bij (𝟙 _) x.1 (Category.id_comp _) 0 0 (add_zero 0) (done Λ _)).2
    ((A.frm Λ x.1).comp (γ.tr Λ) x.1 0)
  have hτΨ' : τΨ.comp (DerivedArrowOver.cartesianArrow x.1 (γ.PP Λ)) x.1 0 = (A.frm Λ x.1).comp (γ.tr Λ) x.1 0 := hτΨ
  have : IsAlgClosed (ResidueField O) := Trait.cl' (K := K)
  have hfr : s.IsFr Λ x.1 (s.fr Λ x.1) := ((limitPieceFrameCartesian_of_modelProperties hP hM O K hl hLift A s hT).2 ⟨ResidueField O, x.1⟩ hx).1
  have h1 := hN hP (le_id s) (γ.tr Λ) hΨA hPP x.1 x.1 (Category.comp_id _) hxL hxL (A.frm Λ x.1) (s.fr Λ x.1) hfr
  have h2 := trAt_comp hθ τΨ
  rw [hτΨ'] at h2
  have key : (s.fr Λ x.1).comp (TruncationPiece.lo s s (γ.tr Λ)) x.1 0 = τΨ.comp θ x.1 0 :=
    (hE hP s x.1 hxL hPP ((A.frm Λ x.1).comp (γ.tr Λ) x.1 0)).unique h1 h2
  obtain ⟨ν, hν⟩ := (hbc.c₂.bij (𝟙 _) x.1 (Category.id_comp _) 0 0 (add_zero 0) _).2
    (θ.comp (nuCut γ s' s Λ) x.1 0)
  have hν' : ν.comp χ x.1 0 = θ.comp (nuCut γ s' s Λ) x.1 0 := hν
  obtain ⟨μ, hμ⟩ := (hbc''.c₂.bij (𝟙 _) x.1 (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow x.1 (γ.PP Λ)).comp ((chosenDerivedPushMap γ.c₂ (γ.C.eta Λ)).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) x.1 0)
  have hμ' : μ.comp χ'' x.1 0 =
      (DerivedArrowOver.cartesianArrow x.1 (γ.PP Λ)).comp ((chosenDerivedPushMap γ.c₂ (γ.C.eta Λ)).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) x.1 0 := hμ
  have hνμ := hW hP hM O K hl hLift hL A' A γ s' s hPB hB hA hQ hT' hT V eC heC κC hκC x hx hxV φ' ψ χ hbc
    φ'' ψ'' χ'' hbc'' φΨ _ _ hbcΨ θ hθ ν hν' μ hμ' w v hval
  have e1 : τ' = τΨ.comp ν (𝟙 _) 0 := by
    apply (hbc.c₂.bij (𝟙 _) x.1 (Category.id_comp _) 0 0 (add_zero 0) (done Λ _)).1
    show τ'.comp χ x.1 0 = (τΨ.comp ν (𝟙 _) 0).comp χ x.1 0
    rw [hτ', asc τΨ ν χ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _), hν',
      ← asc τΨ θ (nuCut γ s' s Λ) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _), ← key,
      asc (s.fr Λ x.1) (TruncationPiece.lo s s (γ.tr Λ)) (nuCut γ s' s Λ) (Category.comp_id _) (Category.id_comp _)
        (Category.comp_id _)]
    rfl
  have e2 : τ'' = τΨ.comp μ (𝟙 _) 0 := by
    apply (hbc''.c₂.bij (𝟙 _) x.1 (Category.id_comp _) 0 0 (add_zero 0) (done Λ _)).1
    show τ''.comp χ'' x.1 0 = (τΨ.comp μ (𝟙 _) 0).comp χ'' x.1 0
    rw [hτ'', asc τΨ μ χ'' (Category.id_comp _) (Category.id_comp _) (Category.id_comp _), hμ',
      ← asc τΨ (DerivedArrowOver.cartesianArrow x.1 (γ.PP Λ)) ((chosenDerivedPushMap γ.c₂ (γ.C.eta Λ)).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) (Category.id_comp _)
        (Category.comp_id _) (Category.comp_id _), hτΨ',
      asc (A.frm Λ x.1) (γ.tr Λ) ((chosenDerivedPushMap γ.c₂ (γ.C.eta Λ)).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) (Category.comp_id _)
        (Category.id_comp _) (Category.comp_id _),
      ← asc (γ.tr Λ) (chosenDerivedPushMap γ.c₂ (γ.C.eta Λ)) (chosenDerivedPushMap γ.c₂ κC) (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp _)]
    rfl
  rw [e1, e2, ← DerivedArrowOver.act_act τΨ ν w (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0),
    ← DerivedArrowOver.act_act τΨ μ v (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0), hνμ]
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace WeightComparisonStatements
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
open CutClosedSubscheme CutCorrespondenceConstruction CutOperatorArrow OpenCorrespondenceFiniteness in
def CmpWd : Prop := PieceCalculus Λ → ModelProperties Λ l → ForallTraits l fun O K _ _ _ _ => ∀ (hL : LiftP O K) (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A)
  (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (hPB : A'.HasProperBaseChange Λ) (hB : Bdd (s'.ob (A'.Ψ Λ))) (hA : γ.Adm s' s) (hQ : γ.HasFiniteTargets s'.L s.Y),
  IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s → ∀ (V : A.M.Opens) [Smooth (V.ι ≫ A.f)] ⦃JC : D Λ γ.C.M⦄
  (eC : DerivedArrowOver (gO γ s' V).ι 0 (done Λ (gO γ s' V).toScheme) JC), eC.IsExt0 →
  ∀ (κC : DerivedArrowOver (𝟙 γ.C.M) 0 (done Λ γ.C.M) JC),
  IsKap (gO γ s' V).ι (Category.comp_id _) (DerivedArrowOver.id (done Λ γ.C.M)) eC κC →
  ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → x.pt ∈ V →
  ∀ ⦃G' : SmallScheme₂⦄ ⦃g' : G' ⟶ cS γ s⦄ ⦃p' : G' ⟶ Sp (ResidueField O)⦄ ⦃J' : D Λ G'⦄ ⦃P' : D Λ (Sp (ResidueField O))⦄
    (φ' : DerivedArrowOver p' 0 J' P') (ψ : DerivedArrowOver g' 0 J' (cW γ s' s Λ)) (χ : DerivedArrowOver x.1 0 P' (correspondencePushforward γ s' s Λ)),
    IsBC φ' (derivedPushArrow (cι γ s ≫ γ.c₂) (cW γ s' s Λ)) ψ χ →
  ∀ ⦃G'' : SmallScheme₂⦄ ⦃g'' : G'' ⟶ γ.C.M⦄ ⦃p'' : G'' ⟶ Sp (ResidueField O)⦄ ⦃J'' : D Λ G''⦄
    ⦃P'' : D Λ (Sp (ResidueField O))⦄ (φ'' : DerivedArrowOver p'' 0 J'' P'') (ψ'' : DerivedArrowOver g'' 0 J'' JC)
    (χ'' : DerivedArrowOver x.1 0 P'' (chosenDerivedPush γ.c₂ JC)), IsBC φ'' (derivedPushArrow γ.c₂ JC) ψ'' χ'' →
  ∀ ⦃JΨ : D Λ G''⦄ ⦃PΨ : D Λ (Sp (ResidueField O))⦄ (φΨ : DerivedArrowOver p'' 0 JΨ PΨ) (ψΨ : DerivedArrowOver g'' 0 JΨ (γ.C.Ψ Λ))
    (χΨ : DerivedArrowOver x.1 0 PΨ (γ.PP Λ)), IsBC φΨ (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)) ψΨ χΨ →
  ∀ (i : G' ⟶ G'') (hi : i ≫ g'' = g' ≫ cι γ s), i ≫ p'' = p' →
  Function.Injective fun c : EtaleHypercohomology PΨ 0 => (DerivedArrowOver.cartesianArrow i JΨ).act (φΨ.act c 0) 0
open CutClosedSubscheme CutCorrespondenceConstruction CutOperatorArrow OpenCorrespondenceFiniteness in
def ClassesAgreeOnCutFibre : Prop := PieceCalculus Λ → ModelProperties Λ l → ForallTraits l fun O K _ _ _ _ => ∀ (hL : LiftP O K) (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A)
  (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (hPB : A'.HasProperBaseChange Λ) (hB : Bdd (s'.ob (A'.Ψ Λ))) (hA : γ.Adm s' s) (hQ : γ.HasFiniteTargets s'.L s.Y),
  IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s → ∀ (V : A.M.Opens) [Smooth (V.ι ≫ A.f)] ⦃JC : D Λ γ.C.M⦄
  (eC : DerivedArrowOver (gO γ s' V).ι 0 (done Λ (gO γ s' V).toScheme) JC), eC.IsExt0 →
  ∀ (κC : DerivedArrowOver (𝟙 γ.C.M) 0 (done Λ γ.C.M) JC),
  IsKap (gO γ s' V).ι (Category.comp_id _) (DerivedArrowOver.id (done Λ γ.C.M)) eC κC →
  ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → x.pt ∈ V →
  ∀ ⦃G' : SmallScheme₂⦄ ⦃g' : G' ⟶ cS γ s⦄ ⦃p' : G' ⟶ Sp (ResidueField O)⦄ ⦃J' : D Λ G'⦄ ⦃P' : D Λ (Sp (ResidueField O))⦄
    (φ' : DerivedArrowOver p' 0 J' P') (ψ : DerivedArrowOver g' 0 J' (cW γ s' s Λ)) (χ : DerivedArrowOver x.1 0 P' (correspondencePushforward γ s' s Λ)),
    IsBC φ' (derivedPushArrow (cι γ s ≫ γ.c₂) (cW γ s' s Λ)) ψ χ →
  ∀ ⦃G'' : SmallScheme₂⦄ ⦃g'' : G'' ⟶ γ.C.M⦄ ⦃p'' : G'' ⟶ Sp (ResidueField O)⦄ ⦃J'' : D Λ G''⦄
    ⦃P'' : D Λ (Sp (ResidueField O))⦄ (φ'' : DerivedArrowOver p'' 0 J'' P'') (ψ'' : DerivedArrowOver g'' 0 J'' JC)
    (χ'' : DerivedArrowOver x.1 0 P'' (chosenDerivedPush γ.c₂ JC)), IsBC φ'' (derivedPushArrow γ.c₂ JC) ψ'' χ'' →
  ∀ ⦃JΨ : D Λ G''⦄ ⦃PΨ : D Λ (Sp (ResidueField O))⦄ (φΨ : DerivedArrowOver p'' 0 JΨ PΨ) (ψΨ : DerivedArrowOver g'' 0 JΨ (γ.C.Ψ Λ))
    (χΨ : DerivedArrowOver x.1 0 PΨ (γ.PP Λ)), IsBC φΨ (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)) ψΨ χΨ →
  ∀ (i : G' ⟶ G'') (hi : i ≫ g'' = g' ≫ cι γ s), i ≫ p'' = p' →
  ∀ (θC : DerivedArrowOver g'' 0 JΨ (XcP γ s Λ)), FibreTransportAtPoint.TrAt Λ (s.pre γ.c₂) g'' ψΨ θC →
  ∀ (θS : DerivedArrowOver g' 0 ((derivedEtalePullback Λ i).obj JΨ) ((derivedEtalePullback Λ (cι γ s)).obj (XcP γ s Λ))),
    θS.comp (DerivedArrowOver.cartesianArrow (cι γ s) (XcP γ s Λ)) (g' ≫ cι γ s) 0 = (DerivedArrowOver.cartesianArrow i JΨ).comp θC (g' ≫ cι γ s) 0 hi →
  ∀ (ρ' : DerivedArrowOver (𝟙 G') 0 ((derivedEtalePullback Λ i).obj JΨ) J'), ρ'.comp ψ g' 0 = θS.comp (rCut γ s' s Λ) g' 0 →
  ∀ (α' : DerivedArrowOver (𝟙 G'') 0 JΨ J''), α'.comp ψ'' g'' 0 = ψΨ.comp ((γ.C.eta Λ).comp κC (𝟙 _) 0) g'' 0 →
  ∀ (w : EtaleHypercohomology P' 0) (v : EtaleHypercohomology P'' 0),
    (∀ (a : (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).LiftableFibrePoints x g' p')
      (b : {a : Sp (ResidueField O) ⟶ (gO γ s' V).toScheme //
        ∃ a' : Sp (ResidueField O) ⟶ G'', a' ≫ p'' = 𝟙 _ ∧ a' ≫ g'' = a ≫ (gO γ s' V).ι}),
      b.1 ≫ (gO γ s' V).ι = a.1 ≫ cι γ s →
      (frS eC ψ'' b.1 (Classical.choose b.2) (Classical.choose_spec b.2).2).act (φ''.act v 0) 0 =
        ((cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).frB ψ a).act (φ'.act w 0) 0) →
    (DerivedArrowOver.cartesianArrow i JΨ).act (α'.act (φ''.act v 0) 0) 0 = ρ'.act (φ'.act w 0) 0
end WeightComparisonStatements
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CutFibreSurjection
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem sq_cut {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (s : TruncationPiece A.M) (x : A.SpecialFibrePoints₂) {G' G'' : SmallScheme₂} {g' : G' ⟶ cS γ s}
    {p' : G' ⟶ Sp (ResidueField O)} {g'' : G'' ⟶ γ.C.M} {p'' : G'' ⟶ Sp (ResidueField O)}
    (hsq : IsPullback g' p' (cι γ s ≫ γ.c₂) x.1) (hsq'' : IsPullback g'' p'' γ.c₂ x.1) (i : G' ⟶ G'')
    (hi1 : i ≫ g'' = g' ≫ cι γ s) (hi2 : i ≫ p'' = p') : IsPullback i g' g'' (cι γ s) := by
  subst hi2
  exact IsPullback.of_right hsq.flip hi1 hsq''.flip
theorem surj_cut {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (s : TruncationPiece A.M) (x : A.SpecialFibrePoints₂) (hx : x.pt ∈ s.t.T) {G' G'' : SmallScheme₂}
    {g' : G' ⟶ cS γ s} {g'' : G'' ⟶ γ.C.M} {p'' : G'' ⟶ Sp (ResidueField O)}
    (hsq'' : IsPullback g'' p'' γ.c₂ x.1) {i : G' ⟶ G''} (h : IsPullback i g' g'' (cι γ s)) :
    Function.Surjective i.base := by
  intro z
  have hz : γ.c₂.base (g''.base z) = x.pt := by
    have e : γ.c₂ (g'' z) = x.1 (p'' z) := congrArg (fun f : G'' ⟶ A.M ↦ f z) hsq''.w
    rw [e, CutPointWeightSupport.pt_eq (p'' z)]
    rfl
  have hr : g''.base z ∈ Set.range (cι γ s).base := by
    rw [range_cι]; exact Or.inl (hz ▸ hx)
  obtain ⟨c, hc⟩ := hr
  obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := g'') (g := cι γ s) z c hc.symm
  refine ⟨h.isoPullback.inv.base w, ?_⟩
  have e : (h.isoPullback.inv ≫ i) w = pullback.fst g'' (cι γ s) w :=
    congrArg (fun f : pullback g'' (cι γ s) ⟶ G'' ↦ f w) h.isoPullback_inv_fst
  exact e.trans hw1
end CutFibreSurjection
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme in
theorem CutFibreSurjection.cmpWd (Λ : Type) [CommRing Λ] (l : ℕ) : WeightComparisonStatements.CmpWd Λ l := by
  intro hP hM O K _ _ _ _ _ hl hLift hL A' A γ s' s hPB hB hA hQ hT' hT V _ JC eC heC κC hκC x hx hxV
    G' g' p' J' P' φ' ψ χ hbc G'' g'' p'' J'' P'' φ'' ψ'' χ'' hbc'' JΨ PΨ φΨ ψΨ χΨ hbcΨ i hi hi2
  have hΨC : Bdd (γ.C.Ψ Λ) := ⟨0, ((hM O K hl hLift).1 γ.C).2.2.1⟩
  have : IsQuasiCompactSeparated (Sp (ResidueField O)) := ⟨inferInstance, inferInstance⟩
  have hpush : φΨ.IsPush := (WeightedCorrespondence.properBaseChange_leg₂ γ hPB) γ.c₂ (𝟙 _) (𝟙 _) IsPullback.of_id_fst x.1 φΨ (derivedPushArrow γ.c₂ _) ψΨ χΨ
    hbcΨ hΨC (derivedPushArrow_push γ.c₂ hΨC)
  have hsq := CutFibreSurjection.sq_cut γ s x hbc.sq hbc''.sq i hi hi2
  have : IsClosedImmersion i := MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq.flip inferInstance
  have hsurj := CutFibreSurjection.surj_cut γ s x hx.2.1 hbc''.sq hsq
  have hcp : (DerivedArrowOver.cartesianArrow i JΨ).IsPush :=
    DerivedArrowOver.IsCartesianOfDegree.isPush_closed (DerivedArrowOver.cart_isCartesianOfDegree _ _) (fun y hy ↦ (hy (hsurj y.pt)).elim)
  intro c d hcd
  exact (PushforwardActionBijective.push_act_bij hpush 0).1 ((PushforwardActionBijective.push_act_bij hcp 0).1 hcd)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ComparisonArrowAction
variable {Λ : Type} [CommRing Λ]
theorem asc {W X Y Z : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {J : D Λ W} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M) {ef : W ⟶ Y} {fg : X ⟶ Z} {efg : W ⟶ Z}
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 (by rw [← h₂, ← h₃, ← h₁, Category.assoc]) :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (add_zero 0) (add_zero 0) (add_zero 0)
theorem mu_side {C A G Z : SmallScheme₂} {c₂ : C ⟶ A} {x : Z ⟶ A} {g'' : G ⟶ C} {p'' : G ⟶ Z} {Ψ JC : D Λ C}
    (e : DerivedArrowOver (𝟙 C) 0 Ψ (done Λ C)) (κ : DerivedArrowOver (𝟙 C) 0 (done Λ C) JC) (hΨ : Bdd Ψ)
    {JΨ : D Λ G} {PΨ : D Λ Z} {J'' : D Λ G} {P'' : D Λ Z} {φΨ : DerivedArrowOver p'' 0 JΨ PΨ} {ψΨ : DerivedArrowOver g'' 0 JΨ Ψ}
    {χΨ : DerivedArrowOver x 0 PΨ (chosenDerivedPush c₂ Ψ)} {φ'' : DerivedArrowOver p'' 0 J'' P''} {ψ'' : DerivedArrowOver g'' 0 J'' JC} {χ'' : DerivedArrowOver x 0 P'' (chosenDerivedPush c₂ JC)}
    (hA : IsBC φΨ (derivedPushArrow c₂ Ψ) ψΨ χΨ) (hB : IsBC φ'' (derivedPushArrow c₂ JC) ψ'' χ'')
    (μ : DerivedArrowOver (𝟙 Z) 0 PΨ P'') (hμ : μ.comp χ'' x 0 = χΨ.comp ((chosenDerivedPushMap c₂ e).comp (chosenDerivedPushMap c₂ κ) (𝟙 A) 0) x 0)
    (α' : DerivedArrowOver (𝟙 G) 0 JΨ J'') (hα : α'.comp ψ'' g'' 0 = ψΨ.comp (e.comp κ (𝟙 C) 0) g'' 0) :
    α'.comp φ'' p'' 0 = φΨ.comp μ p'' 0 := by
  refine isBC_square_comm hA hB (e.comp κ (𝟙 C) 0) α' ((chosenDerivedPushMap c₂ e).comp (chosenDerivedPushMap c₂ κ) (𝟙 A) 0) μ hα hμ ?_
  have t1 := asc (derivedPushArrow c₂ Ψ) (chosenDerivedPushMap c₂ e) (chosenDerivedPushMap c₂ κ) (Category.comp_id c₂) (Category.id_comp (𝟙 A))
    (Category.comp_id c₂)
  have t2 := asc e (derivedPushArrow c₂ (done Λ C)) (chosenDerivedPushMap c₂ κ) (Category.id_comp c₂) (Category.comp_id c₂) (Category.comp_id c₂)
  have t3 := asc e κ (derivedPushArrow c₂ JC) (Category.id_comp (𝟙 C)) (Category.id_comp c₂) (Category.id_comp c₂)
  rw [t3, ← t1, PushPullArrowCalculus.pushforwardMap_spec c₂ e hΨ, t2, PushPullArrowCalculus.pushforwardMap_spec c₂ κ (show Bdd (done Λ C) from bounded_single₂ _)]
theorem mu_act {C A G Z : SmallScheme₂} {c₂ : C ⟶ A} {x : Z ⟶ A} {g'' : G ⟶ C} {p'' : G ⟶ Z} {Ψ JC : D Λ C}
    (e : DerivedArrowOver (𝟙 C) 0 Ψ (done Λ C)) (κ : DerivedArrowOver (𝟙 C) 0 (done Λ C) JC) (hΨ : Bdd Ψ)
    {JΨ : D Λ G} {PΨ : D Λ Z} {J'' : D Λ G} {P'' : D Λ Z} {φΨ : DerivedArrowOver p'' 0 JΨ PΨ} {ψΨ : DerivedArrowOver g'' 0 JΨ Ψ}
    {χΨ : DerivedArrowOver x 0 PΨ (chosenDerivedPush c₂ Ψ)} {φ'' : DerivedArrowOver p'' 0 J'' P''} {ψ'' : DerivedArrowOver g'' 0 J'' JC} {χ'' : DerivedArrowOver x 0 P'' (chosenDerivedPush c₂ JC)}
    (hA : IsBC φΨ (derivedPushArrow c₂ Ψ) ψΨ χΨ) (hB : IsBC φ'' (derivedPushArrow c₂ JC) ψ'' χ'')
    (μ : DerivedArrowOver (𝟙 Z) 0 PΨ P'') (hμ : μ.comp χ'' x 0 = χΨ.comp ((chosenDerivedPushMap c₂ e).comp (chosenDerivedPushMap c₂ κ) (𝟙 A) 0) x 0)
    (α' : DerivedArrowOver (𝟙 G) 0 JΨ J'') (hα : α'.comp ψ'' g'' 0 = ψΨ.comp (e.comp κ (𝟙 C) 0) g'' 0) (v : EtaleHypercohomology P'' 0) :
    φΨ.act (μ.act v 0) 0 = α'.act (φ''.act v 0) 0 := by
  rw [DerivedArrowOver.act_act φΨ μ v (Category.comp_id p'') (add_zero 0) (add_zero 0) (add_zero 0),
    DerivedArrowOver.act_act α' φ'' v (Category.id_comp p'') (add_zero 0) (add_zero 0) (add_zero 0),
    mu_side e κ hΨ hA hB μ hμ α' hα]
end ComparisonArrowAction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace TransportAtPullback
open IntegralModel₂ MiddleDegreeVanishing ComparisonArrowAction
variable {Λ : Type} [CommRing Λ]
theorem trAt_pull {X Z Z' : SmallScheme₂} {s : TruncationPiece X} {x : Z ⟶ X} {K : D Λ X} {N : D Λ Z} {β : DerivedArrowOver x 0 N K}
    {e : DerivedArrowOver x 0 N (s.ob K)} (h : FibreTransportAtPoint.TrAt Λ s x β e) {p : Z' ⟶ Z} {N' : D Λ Z'} (α : DerivedArrowOver p 0 N' N) (px : Z' ⟶ X)
    (hp : p ≫ x = px) : FibreTransportAtPoint.TrAt Λ s px (α.comp β px 0 hp) (α.comp e px 0 hp) := by
  obtain ⟨v, hv, a, c, h1, h2, h3⟩ := h
  have hpv : (p ≫ v) ≫ s.Y.ι = px := by rw [Category.assoc, hv, hp]
  refine ⟨p ≫ v, hpv, α.comp a (p ≫ v) 0 rfl, α.comp c px 0 hp, ?_, ?_, ?_⟩
  · rw [asc α a (s.res K) rfl hv hpv, h1]
  · rw [asc α c (lc s.t K).ρ hp (Category.comp_id x) (Category.comp_id px), h2]
  · rw [asc α a (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) rfl hv hpv, h3,
      asc α c (lc s.t K).ι hp (Category.comp_id x) (Category.comp_id px)]
    rfl
end TransportAtPullback
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme CutCorrespondenceConstruction CutOperatorArrow OpenCorrespondenceFiniteness ComparisonArrowAction TransportAtPullback in
theorem FibreTransportAtPoint.sheafCutArrowComparison_of (Λ : Type) [CommRing Λ] (l : ℕ) (hWc : WeightComparisonStatements.ClassesAgreeOnCutFibre Λ l) (hWd : WeightComparisonStatements.CmpWd Λ l)
    (hN : FibreTransportAtPoint.TrNat Λ) (hE : FibreTransportAtPoint.TrEx Λ) : FibreTransportAtPoint.SheafCutArrowComparison Λ l := by
  intro hP hM O K _ _ _ _ _ hl hLift hL A' A γ s' s hPB hB hA hQ hT' hT V _ JC eC heC κC hκC x hx hxV
    G' g' p' J' P' φ' ψ χ hbc G'' g'' p'' J'' P'' φ'' ψ'' χ'' hbc'' JΨ PΨ φΨ ψΨ χΨ hbcΨ θ hθ ν hν μ hμ w v hval
  have hΨC : Bdd (γ.C.Ψ Λ) := ⟨0, ((hM O K hl hLift).1 γ.C).2.2.1⟩
  have hPP : Bdd (γ.PP Λ) := (derivedPushArrow_push γ.c₂ hΨC).bdd hΨC
  have hc₂ : UniversalPushforwardBaseChange Λ γ.c₂ := hPB A.f γ.c₁ γ.c₂ (γ.o₁.trans γ.o₂.symm) γ.cl inferInstance
  have hxL : Set.range x.1.base ⊆ s.L := by
    rw [CutPointsEquivalence.range_pt]; exact Set.singleton_subset_iff.2 hx
  have hw'' : g'' ≫ γ.c₂ = p'' ≫ x.1 := hbc''.sq.w
  have hw' : g' ≫ (cι γ s ≫ γ.c₂) = p' ≫ x.1 := hbc.sq.w
  have hL'' : Set.range (g'' ≫ γ.c₂).base ⊆ s.L := by
    rintro _ ⟨z, rfl⟩
    rw [hw'']
    exact hxL ⟨p''.base z, by simp⟩
  have hpre : Set.range g''.base ⊆ (s.pre γ.c₂).L := by
    rintro _ ⟨z, rfl⟩
    have : (g'' ≫ γ.c₂).base z ∈ s.L := hL'' ⟨z, rfl⟩
    exact this
  obtain ⟨θC, hθC, -⟩ := hE hP (s.pre γ.c₂) g'' hpre hΨC ψΨ
  have hle : (s.pre γ.c₂).TruncationPieceLeOver γ.c₂ s := fun _ => ⟨id, fun h _ => ⟨h, id, id⟩⟩
  have h1 := hN hP hle (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)) hΨC hPP g'' (g'' ≫ γ.c₂) rfl hpre hL'' ψΨ θC hθC
  have h2 := trAt_pull hθ φΨ (g'' ≫ γ.c₂) hw''.symm
  rw [hbcΨ.w] at h2
  have key : φΨ.comp θ (g'' ≫ γ.c₂) 0 hw''.symm = θC.comp (pushforwardArrow γ s Λ) (g'' ≫ γ.c₂) 0 rfl :=
    (hE hP s (g'' ≫ γ.c₂) hL'' hPP (ψΨ.comp (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)) (g'' ≫ γ.c₂) 0)).unique h2 h1
  let i : G' ⟶ G'' := hbc''.sq.lift (g' ≫ cι γ s) p' (by rw [Category.assoc, hw'])
  have hi : i ≫ g'' = g' ≫ cι γ s := hbc''.sq.lift_fst _ _ _
  have hi2 : i ≫ p'' = p' := hbc''.sq.lift_snd _ _ _
  obtain ⟨θS, hθS⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (cι γ s) (XcP γ s Λ)).bij g' (g' ≫ cι γ s) rfl 0 0 (add_zero 0)
    ((derivedEtalePullback Λ i).obj JΨ)).2 ((DerivedArrowOver.cartesianArrow i JΨ).comp θC (g' ≫ cι γ s) 0 hi)
  have hθS' : θS.comp (DerivedArrowOver.cartesianArrow (cι γ s) (XcP γ s Λ)) (g' ≫ cι γ s) 0 = (DerivedArrowOver.cartesianArrow i JΨ).comp θC (g' ≫ cι γ s) 0 hi :=
    hθS
  obtain ⟨ρ', hρ⟩ := (hbc.c₁.bij (𝟙 G') g' (Category.id_comp g') 0 0 (add_zero 0) ((derivedEtalePullback Λ i).obj JΨ)).2
    (θS.comp (rCut γ s' s Λ) g' 0 (Category.comp_id g'))
  have hρ' : ρ'.comp ψ g' 0 = θS.comp (rCut γ s' s Λ) g' 0 := hρ
  obtain ⟨α', hα⟩ := (hbc''.c₁.bij (𝟙 G'') g'' (Category.id_comp g'') 0 0 (add_zero 0) JΨ).2
    (ψΨ.comp ((γ.C.eta Λ).comp κC (𝟙 _) 0) g'' 0)
  have hα' : α'.comp ψ'' g'' 0 = ψΨ.comp ((γ.C.eta Λ).comp κC (𝟙 _) 0) g'' 0 := hα
  have hac : (g' ≫ cι γ s) ≫ γ.c₂ = p' ≫ x.1 := by rw [Category.assoc, hw']
  have E : ((DerivedArrowOver.cartesianArrow i JΨ).comp φΨ p' 0 hi2).comp ν p' 0 (Category.comp_id p') =
      ρ'.comp φ' p' 0 (Category.id_comp p') := by
    apply (hbc.c₂.bij p' (p' ≫ x.1) rfl 0 0 (add_zero 0) ((derivedEtalePullback Λ i).obj JΨ)).1
    show (((DerivedArrowOver.cartesianArrow i JΨ).comp φΨ p' 0 hi2).comp ν p' 0 (Category.comp_id p')).comp χ (p' ≫ x.1) 0 rfl =
      (ρ'.comp φ' p' 0 (Category.id_comp p')).comp χ (p' ≫ x.1) 0 rfl
    rw [asc ((DerivedArrowOver.cartesianArrow i JΨ).comp φΨ p' 0 hi2) ν χ (Category.comp_id p') (Category.id_comp x.1)
        (rfl : p' ≫ x.1 = p' ≫ x.1), hν,
      asc (DerivedArrowOver.cartesianArrow i JΨ) φΨ (θ.comp (nuCut γ s' s Λ) x.1 0) hi2 hw''.symm (rfl : p' ≫ x.1 = p' ≫ x.1),
      ← asc φΨ θ (nuCut γ s' s Λ) hw''.symm (Category.comp_id x.1) (Category.comp_id (g'' ≫ γ.c₂)),
      key, asc θC (pushforwardArrow γ s Λ) (nuCut γ s' s Λ) rfl (Category.comp_id γ.c₂) (Category.comp_id (g'' ≫ γ.c₂)),
      nuCut_spec γ s' s Λ hP hΨC hc₂,
      ← asc (DerivedArrowOver.cartesianArrow i JΨ) θC (aCut γ s' s Λ) hi rfl hac, ← hθS',
      asc θS (DerivedArrowOver.cartesianArrow (cι γ s) (XcP γ s Λ)) (aCut γ s' s Λ) rfl rfl hac,
      aCut_spec γ s' s Λ hP hΨC,
      show bCut γ s' s Λ = (rCut γ s' s Λ).comp (derivedPushArrow (cι γ s ≫ γ.c₂) (cW γ s' s Λ)) (cι γ s ≫ γ.c₂) 0 from rfl,
      ← asc θS (rCut γ s' s Λ) (derivedPushArrow (cι γ s ≫ γ.c₂) (cW γ s' s Λ)) (Category.comp_id g')
        (Category.id_comp (cι γ s ≫ γ.c₂)) hw', ← hρ',
      asc ρ' ψ (derivedPushArrow (cι γ s ≫ γ.c₂) (cW γ s' s Λ)) (Category.id_comp g') rfl hw', ← hbc.w,
      ← asc ρ' φ' χ (Category.id_comp p') hw'.symm (rfl : p' ≫ x.1 = p' ≫ x.1)]
  have hνa : (DerivedArrowOver.cartesianArrow i JΨ).act (φΨ.act (ν.act w 0) 0) 0 = ρ'.act (φ'.act w 0) 0 := by
    rw [DerivedArrowOver.act_act φΨ ν w (Category.comp_id p'') (add_zero 0) (add_zero 0) (add_zero 0),
      DerivedArrowOver.act_act (DerivedArrowOver.cartesianArrow i JΨ) (φΨ.comp ν p'' 0) w hi2 (add_zero 0) (add_zero 0) (add_zero 0),
      ← asc (DerivedArrowOver.cartesianArrow i JΨ) φΨ ν hi2 (Category.comp_id p'') (Category.comp_id p'), E,
      DerivedArrowOver.act_act ρ' φ' w (Category.id_comp p') (add_zero 0) (add_zero 0) (add_zero 0)]
  have hμa := mu_act (γ.C.eta Λ) κC hΨC hbcΨ hbc'' μ hμ α' hα' v
  have hc := hWc hP hM O K hl hLift hL A' A γ s' s hPB hB hA hQ hT' hT V eC heC κC hκC x hx hxV φ' ψ χ hbc
    φ'' ψ'' χ'' hbc'' φΨ ψΨ χΨ hbcΨ i hi hi2 θC hθC θS hθS' ρ' hρ' α' hα' w v hval
  apply hWd hP hM O K hl hLift hL A' A γ s' s hPB hB hA hQ hT' hT V eC heC κC hκC x hx hxV φ' ψ χ hbc
    φ'' ψ'' χ'' hbc'' φΨ ψΨ χΨ hbcΨ i hi hi2
  show (DerivedArrowOver.cartesianArrow i JΨ).act (φΨ.act (ν.act w 0) 0) 0 = (DerivedArrowOver.cartesianArrow i JΨ).act (φΨ.act (μ.act v 0) 0) 0
  rw [hνa, hμa, hc]
end NearbyCycles
end
end
