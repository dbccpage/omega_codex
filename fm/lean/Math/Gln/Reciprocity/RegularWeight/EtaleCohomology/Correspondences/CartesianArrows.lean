import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.PushPullCalculus
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.GraphOfCover
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.NullstellensatzPoint
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.InverseRelation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.LocalPurity
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.WeightsUnderBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.SectionsOverField
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.StalkStatements
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.AbelianGroupSystems
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.IntegralSections
import Gln.Functoriality.SmallRank.EtaleCohomology.BettiComparison.FinitePushforwardStalks
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ClopenPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Sheaves
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace CartesianAtMorphism
variable {Λ : Type} [CommRing Λ]

def IsCartesianAt {S W : SmallScheme₂} {L₀ K : D Λ S} (c : DerivedArrowOver (𝟙 S) 0 L₀ K) (v : W ⟶ S) : Prop :=
  ∀ (fg : W ⟶ S) (h : v ≫ 𝟙 S = fg) (M : D Λ W) (α : DerivedArrowOver v 0 M L₀), α.IsCartesianOfDegree → (α.comp c fg 0 h (add_zero 0)).IsCartesianOfDegree

theorem isCartesianAt_of {S W : SmallScheme₂} {L₀ K : D Λ S} (c : DerivedArrowOver (𝟙 S) 0 L₀ K) {v : W ⟶ S} {M : D Λ W} {α : DerivedArrowOver v 0 M L₀}
    (hα : α.IsCartesianOfDegree) {fg : W ⟶ S} (h : v ≫ 𝟙 S = fg) (hc : (α.comp c fg 0 h (add_zero 0)).IsCartesianOfDegree) : IsCartesianAt c v := by
  intro fg' h' M' β hβ
  obtain ⟨γ, hγ, hγe⟩ := DegreeBoundOfVanishing.exists_cartesian_factorisation hβ hα
  subst h h'
  rw [← hγe, DerivedArrowOver.comp_assoc γ α c (Category.id_comp v) rfl rfl (add_zero 0) (add_zero 0) (add_zero 0)]
  exact DerivedArrowOver.IsCartesianOfDegree.comp hγ hc (Category.id_comp _) (add_zero 0)

theorem isCartesianAt_zero {S W : SmallScheme₂} {L₀ K : D Λ S} (c : DerivedArrowOver (𝟙 S) 0 L₀ K) {v : W ⟶ S}
    (hL : IsZero ((derivedEtalePullback Λ v).obj L₀)) (hK : ∀ fg : W ⟶ S, v ≫ 𝟙 S = fg → IsZero ((derivedEtalePullback Λ fg).obj K)) : IsCartesianAt c v := by
  intro fg h M α hα
  have hM : IsZero M := DegreeBoundOfVanishing.isZero_of_isCartesianOfDegree hα hL
  have hM' : IsZero (M⟦(0 : ℤ)⟧) := (shiftFunctor (D Λ W) (0 : ℤ)).map_isZero hM
  have hK' := hK fg h
  show IsIso ((α.comp c fg 0 h (add_zero 0)).hom : (derivedEtalePullback Λ fg).obj K ⟶ M⟦(0 : ℤ)⟧)
  exact ⟨⟨0, hK'.eq_of_src _ _, hM'.eq_of_src _ _⟩⟩

theorem isCartesianAt_of_baseChange_isPush {X S X₁ S₁ : SmallScheme₂} {p : X ⟶ S} {K' : D Λ X} {K L₀ : D Λ S} {φ₀ : DerivedArrowOver p 0 K' L₀}
    (c : DerivedArrowOver (𝟙 S) 0 L₀ K) {p₁ : X₁ ⟶ S₁} {g' : X₁ ⟶ X} {g : S₁ ⟶ S} {K₁ : D Λ X₁} {L₁ : D Λ S₁}
    {ψ₁ : DerivedArrowOver p₁ 0 K₁ L₁} {a : DerivedArrowOver g' 0 K₁ K'} {b : DerivedArrowOver g 0 L₁ K}
    (hb : IsBC ψ₁ (φ₀.comp c p 0 (Category.comp_id p) (add_zero 0)) a b) (h₁ : ψ₁.IsPush)
    (hφ : ∀ φ₁ : DerivedArrowOver p₁ 0 K₁ ((derivedEtalePullback Λ g).obj L₀), IsBC φ₁ φ₀ a (DerivedArrowOver.cartesianArrow g L₀) → φ₁.IsPush) :
    IsCartesianAt c g := by
  obtain ⟨φ₁, hb₁⟩ := exists_isBC hb.sq φ₀ a (DerivedArrowOver.cartesianArrow g L₀) hb.c₁ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp₁ := hφ φ₁ hb₁
  obtain ⟨d, hd⟩ := (hb.c₂.bij (𝟙 S₁) (g ≫ 𝟙 S) (by simp) 0 0 (zero_add 0) ((derivedEtalePullback Λ g).obj L₀)).2
    ((DerivedArrowOver.cartesianArrow g L₀).comp c (g ≫ 𝟙 S) 0 rfl (add_zero 0))
  simp only at hd
  have heq : φ₁.comp d p₁ 0 (Category.comp_id p₁) (add_zero 0) = ψ₁ := by
    apply (hb.c₂.bij p₁ (g' ≫ p) hb.sq.w.symm 0 0 (zero_add 0) K₁).1
    simp only
    rw [DerivedArrowOver.comp_assoc φ₁ d b (Category.comp_id p₁) (show 𝟙 S₁ ≫ g = g ≫ 𝟙 S by simp) hb.sq.w.symm (add_zero 0) (add_zero 0) (add_zero 0), hd,
      ← DerivedArrowOver.comp_assoc φ₁ (DerivedArrowOver.cartesianArrow g L₀) c hb.sq.w.symm rfl (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0),
      hb₁.w, DerivedArrowOver.comp_assoc a φ₀ c rfl (Category.comp_id p) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0),
      ← hb.w]
  have hdp : d.IsPush := DerivedArrowOver.IsPush.of_comp (Category.comp_id _) (add_zero 0) (heq ▸ h₁) hp₁
  have hdc : d.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree d).1 hdp
  refine isCartesianAt_of c (DerivedArrowOver.cart_isCartesianOfDegree g L₀) rfl ?_
  rw [← hd]
  exact DerivedArrowOver.IsCartesianOfDegree.comp (fg := g ≫ 𝟙 S) hdc hb.c₂ (by simp) (add_zero 0)

end CartesianAtMorphism
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing CartesianAtMorphism

theorem PiecePullbackPushforward.restrictedPullbackIsPush_proof (Λ : Type) [CommRing Λ] (l : ℕ) : PiecePullbackPushforward.RestrictedPullbackIsPush Λ l := by
  intro hP hM O K _ _ _ _ _ hl hL B A p s s' hA hB hLA hLB hLe hF hY hβ hQ ψY hbY
  have : TopologicalSpace.NoetherianSpace A.M := ((hM O K hl hL).1 A).1
  have : IsQuasiCompactSeparated s.Y := StalkColimitPushforward.quasiSeparated_open s.Y
  have : IsQuasiCompactSeparated (Sp (ResidueField O)) := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosed (ResidueField O) := Trait.cl' (K := K)
  have hbA : Bdd (A.Ψ Λ) := (derivedPushArrow_push A.g (bounded_single₂ _)).bdd (bounded_single₂ _)
  have hbB : Bdd (B.Ψ Λ) := (derivedPushArrow_push B.g (bounded_single₂ _)).bdd (bounded_single₂ _)
  have hbB' : Bdd (s'.ob (B.Ψ Λ)) := by
    obtain ⟨a, ha⟩ := hbB
    exact ⟨a, (hP.bdd s' a ha).1⟩
  have hbK : Bdd ((derivedEtalePullback Λ (pullback.fst p.π s.Y.ι)).obj (s'.ob (B.Ψ Λ))) := (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hbB'
  have hPp : UniversalPushforwardBaseChange Λ p.π := PieceVanishingLocus.properBaseChange_cover p hB
  have hPY : UniversalPushforwardBaseChange Λ (pullback.snd p.π s.Y.ι) := by
    intro X₁ S₁ S' _ _ p₁ a b sq g
    exact hPp p₁ (a ≫ (pullback.fst p.π s.Y.ι)) (b ≫ s.Y.ι) (sq.paste_horiz (IsPullback.of_hasPullback p.π s.Y.ι)) g
  obtain ⟨a, ha⟩ := hbK
  obtain ⟨L₀, φ₀, -, hφ₀⟩ := DerivedArrowOver.exists_push (pullback.snd p.π s.Y.ι) ((derivedEtalePullback Λ (pullback.fst p.π s.Y.ι)).obj (s'.ob (B.Ψ Λ))) a
  obtain ⟨c, hc⟩ := (hφ₀.bij (𝟙 _) (pullback.snd p.π s.Y.ι) (Category.comp_id (pullback.snd p.π s.Y.ι)) 0 0 (add_zero 0) _).2 ψY
  simp only at hc
  have hmL : ∀ z ∈ s'.L, p.π.base z ∈ s.L := fun z hz =>
    PieceVanishingLocus.map_L p s s' (((hM O K hl hL).1 B).2.2.2.2.2.2.2.2) hLB.2.2.1 hLe hF hβ hz
  have hKv : VanOn ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ))) {y | s.Y.ι y ∉ s.L} := by
    refine cpt_vanOn_mono (VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι _) (PieceVanishingLocus.piece_vanOn_diff hP s hbA)) ?_
    intro y hy
    exact ⟨PieceVanishingLocus.mem_range_ι s.Y y, hy⟩
  have hLv : VanOn L₀ {y | s.Y.ι y ∉ s.L} := by
    refine vanOn_of_isPush_of_vanOn_preimage hPY hφ₀ ⟨a, ha⟩ ?_
    refine cpt_vanOn_mono (VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst p.π s.Y.ι) _) (PieceVanishingLocus.piece_vanOn_diff hP s' hbB)) ?_
    intro w hw
    have hpw : p.π.base ((pullback.fst p.π s.Y.ι).base w) = s.Y.ι.base ((pullback.snd p.π s.Y.ι).base w) := by
      show ((pullback.fst p.π s.Y.ι) ≫ p.π).base w = ((pullback.snd p.π s.Y.ι) ≫ s.Y.ι).base w
      rw [pullback.condition]
    refine ⟨?_, fun hL' => hw (hpw ▸ hmL _ hL')⟩
    show (pullback.fst p.π s.Y.ι).base w ∈ (s'.Y : Set B.M)
    rw [hY]
    show p.π.base ((pullback.fst p.π s.Y.ι).base w) ∈ (s.Y : Set A.M)
    rw [hpw]
    exact PieceVanishingLocus.mem_range_ι s.Y _
  have hcc : c.IsCartesianOfDegree := by
    refine CartesianOfResidueFieldPoints.cartesian_of_residue_field_points (s.Y.ι ≫ A.f) c ?_ ?_ fun z hz => ?_
    · refine cpt_vanOn_mono hLv ?_
      intro y hy hyL
      exact hy (PieceInnerVanishing.mem_range s hLA.2.2.1 y hyL)
    · refine cpt_vanOn_mono hKv ?_
      intro y hy hyL
      exact hy (PieceInnerVanishing.mem_range s hLA.2.2.1 y hyL)
    set w := z ≫ pullback.fst (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O)) with hw
    suffices h : IsCartesianAt c w from h _ (Category.comp_id w) _ (DerivedArrowOver.cartesianArrow w L₀) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    by_cases hxL : s.Y.ι (w (closedPoint (ResidueField O))) ∈ s.L
    · have hxq : (w ≫ s.Y.ι) ≫ A.f = specMapOfRingHom₂ (residue O) := by
        rw [hw]
        simp only [Category.assoc]
        rw [pullback.condition, ← Category.assoc, hz, Category.id_comp]
      let xq : A.SpecialFibrePoints₂ := ⟨w ≫ s.Y.ι, hxq⟩
      have hxqL : xq.pt ∈ s.L := by
        show (w ≫ s.Y.ι).base (closedPoint _) ∈ s.L
        exact hxL
      obtain ⟨ψx, hbx⟩ := exists_isBC (IsPullback.of_hasPullback p.π (w ≫ s.Y.ι)) (InverseCoverWeights.ψp Λ p s s')
        (DerivedArrowOver.cartesianArrow (pullback.fst p.π (w ≫ s.Y.ι)) _) (DerivedArrowOver.cartesianArrow (w ≫ s.Y.ι) _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
      have hpx : ψx.IsPush := hQ xq hxqL ψx hbx
      let k' := pullback.lift (pullback.fst p.π (w ≫ s.Y.ι)) (pullback.snd p.π (w ≫ s.Y.ι) ≫ w)
        (pullback.condition.trans (Category.assoc _ _ _).symm)
      have e1 : k' ≫ (pullback.fst p.π s.Y.ι) = pullback.fst p.π (w ≫ s.Y.ι) := pullback.lift_fst _ _ _
      have e2 : k' ≫ (pullback.snd p.π s.Y.ι) = pullback.snd p.π (w ≫ s.Y.ι) ≫ w := pullback.lift_snd _ _ _
      have sq : IsPullback k' (pullback.snd p.π (w ≫ s.Y.ι)) (pullback.snd p.π s.Y.ι) w := by
        refine IsPullback.of_right ?_ e2 (IsPullback.of_hasPullback p.π s.Y.ι)
        rw [e1]
        exact IsPullback.of_hasPullback p.π (w ≫ s.Y.ι)
      obtain ⟨Ψ, hbx'⟩ := IsBC.exists_isBC_congr e1.symm hbx
      obtain ⟨ψ2, χ2, hb2⟩ := IsBC.descend4i hbY sq hbx'
      rw [← hc] at hb2
      exact isCartesianAt_of_baseChange_isPush c hb2 hpx fun φ₁ hb₁ =>
        hPY (pullback.snd p.π s.Y.ι) (𝟙 _) (𝟙 _) IsPullback.of_id_fst w φ₁ φ₀ _ _ hb₁ ⟨a, ha⟩ hφ₀
    · apply isCartesianAt_zero c
      · refine VanOn.res_isZero hLv w fun t => ?_
        show s.Y.ι (w t) ∉ s.L
        rw [PieceSupportVanishing.pt_uniq t]
        exact hxL
      · intro fg h
        subst h
        refine VanOn.res_isZero hKv _ fun t => ?_
        show s.Y.ι ((w ≫ 𝟙 _) t) ∉ s.L
        rw [Category.comp_id, PieceSupportVanishing.pt_uniq t]
        exact hxL
  rw [← hc]
  exact DerivedArrowOver.IsPush.comp hφ₀ ((DerivedArrowOver.isPush_iff_isCartesianOfDegree c).2 hcc) (Category.comp_id _) (add_zero 0)

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace DegreeZeroAssociativity
variable {Λ : Type} [CommRing Λ]
theorem assoc0 {W X Y Z : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {J : D Λ W} {K₁ : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (α : DerivedArrowOver e 0 J K₁) (φ : DerivedArrowOver f 0 K₁ L) (ψ : DerivedArrowOver g 0 L M) {ef : W ⟶ Y} {fg : X ⟶ Z} {efg : W ⟶ Z}
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) (h₄ : e ≫ fg = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 h₄ :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (by omega) (by omega) (by omega)
end DegreeZeroAssociativity
open DegreeZeroAssociativity in
theorem FibreTransportAtPoint.trNat (Λ : Type) [CommRing Λ] : FibreTransportAtPoint.TrNat Λ := by
  intro hP X Y Z s' g s hLe K' K φ hbK' hbK y yg hyg hy hyg' N β e he
  obtain ⟨v'', hv'', a', c', ha', hc', hac'⟩ := he
  subst ha' hc'
  let Fc : X.Opens := ⟨s.Fᶜ, s.cF.isOpen_compl⟩
  let U : Y.Opens := s'.Y ⊓ g ⁻¹ᵁ Fc
  have hUle : U ≤ s'.Y := inf_le_left
  have hUY : U ≤ g ⁻¹ᵁ s.Y := fun p hp => ((hLe p).2 hp.1 hp.2).1
  set vU : U.toScheme ⟶ s'.Y.toScheme := Y.homOfLE hUle with hvUd
  set j : U.toScheme ⟶ Y := vU ≫ s'.Y.ι with hj
  have hvU : j = U.ι := Scheme.homOfLE_ι _ _
  set πY : U.toScheme ⟶ s.Y.toScheme := g.resLE s.Y U hUY with hπYd
  have hπY : πY ≫ s.Y.ι = j ≫ g := by rw [hπYd, hvU, Scheme.Hom.resLE_comp_ι]
  have hT : (s'.t.pre j).ClosedPairMapsTo (πY ≫ s.Y.ι) s.t := by
    have key : ∀ u : U.toScheme, g (j u) ∈ s.Y ∧ (j u ∈ s'.t.T → g (j u) ∈ s.t.T) ∧
        (j u ∈ s'.t.T' → g (j u) ∈ s.t.T') := by
      intro u
      have hu : j u ∈ (U : Set Y) := by
        have hm : U.ι u ∈ Set.range U.ι.base := ⟨u, rfl⟩
        rw [Scheme.Opens.range_ι] at hm
        rw [hvU]; exact hm
      exact (hLe (j u)).2 hu.1 hu.2
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · show (πY ≫ s.Y.ι) u ∈ s.t.T
      rw [hπY]; exact (key u).2.1 hu
    · show (πY ≫ s.Y.ι) u ∈ s.t.T'
      rw [hπY]; exact (key u).2.2 hu
  have hyU : Set.range y.base ⊆ Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have h1 : g (y z) ∈ (s.Y : Set X) := by
      have h2 := (hyg' ⟨z, rfl⟩).1
      rw [← hyg] at h2; exact h2
    exact ⟨(hy ⟨z, rfl⟩).1, fun hF => Set.disjoint_left.1 s.dj hF h1⟩
  obtain ⟨yU, hyUd⟩ : ∃ yU : Z ⟶ U.toScheme, yU ≫ U.ι = y := ⟨_, IsOpenImmersion.lift_fac _ _ hyU⟩
  have hyj : yU ≫ j = y := by rw [hvU, hyUd]
  have hv''U : yU ≫ vU = v'' := by rw [← cancel_mono s'.Y.ι, Category.assoc, hv'']; exact hyj
  subst hv''U
  have hLo : TruncationPiece.IsLo φ (TruncationPiece.lo s' s φ) := (hP.isLo φ hLe hbK' hbK _).2 rfl
  obtain ⟨a'', ha''⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree s'.Y.ι (LocalisedObject s'.t K')).bij vU j rfl 0 0 (by omega)
    (LocalisedObject (s'.t.pre j) ((derivedEtalePullback Λ j).obj K'))).2
      (lo (s' := s'.t.pre j) (s := s'.t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow j K'))
  obtain ⟨a₀, ha₀⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (LocalisedObject s.t K)).bij πY (πY ≫ s.Y.ι) rfl 0 0 (by omega)
    (LocalisedObject (s'.t.pre j) ((derivedEtalePullback Λ j).obj K'))).2
      (lo hT ((DerivedArrowOver.cartesianArrow j K').comp φ (πY ≫ s.Y.ι) 0 hπY.symm))
  simp only at ha'' ha₀
  have key := hLo vU πY hπY hT a'' a₀ ha'' ha₀
  obtain ⟨ψ₂, h21, h22⟩ := lo_spec (s' := s'.t.pre j) (s := s'.t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow j K')
  have hψ₂ : ψ₂.IsCartesianOfDegree := IsRes.lift_isCartesianOfDegree (DerivedArrowOver.cartesianArrow j K') (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).hρ
    (lc s'.t K').hρ (DerivedArrowOver.cart_isCartesianOfDegree _ _) h21
  obtain ⟨ψ₁, h11, h12⟩ := lo_spec hT ((DerivedArrowOver.cartesianArrow j K').comp φ (πY ≫ s.Y.ι) 0 hπY.symm)
  obtain ⟨c'', hc''⟩ := (hψ₂.bij yU y hyj 0 0 (by omega) N).2 c'
  simp only at hc''
  subst hc''
  have hv : (yU ≫ πY) ≫ s.Y.ι = yg := by rw [Category.assoc, hπY, ← Category.assoc, hyj, hyg]
  have hx2 : yU ≫ (πY ≫ s.Y.ι) = yg := by rw [← Category.assoc]; exact hv
  have hF' : (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι yU 0 (Category.comp_id _)).comp a'' (yU ≫ vU) 0
      rfl = a' := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree s'.Y.ι (LocalisedObject s'.t K')).bij (yU ≫ vU) y hv'' 0 0 (by omega) N).1
    simp only
    erw [assoc0 (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι yU 0 (Category.comp_id _)) a''
        (DerivedArrowOver.cartesianArrow s'.Y.ι (LocalisedObject s'.t K')) rfl rfl hv'' hyj, ha'',
      assoc0 c'' (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι
        (lo (s' := s'.t.pre j) (s := s'.t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow j K')) (Category.comp_id yU)
        (Category.id_comp j) hyj hyj, h22,
      ← assoc0 c'' ψ₂ (lc s'.t K').ι hyj (Category.comp_id j) (Category.comp_id y) hyj, hac']
  refine ⟨yU ≫ πY, hv, (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι yU 0 (Category.comp_id _)).comp a₀
    (yU ≫ πY) 0 rfl, c''.comp ψ₁ yg 0 hx2, ?_, ?_, ?_⟩
  · refine (assoc0 (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι yU 0 (Category.comp_id _)) a₀
        (s.res K) rfl rfl hv hx2).trans ?_
    refine Eq.trans ?_ (congrArg (fun q => (q.comp (s'.res K') y 0 hv'').comp (TruncationPiece.lo s' s φ) yg 0 hyg) hF')
    exact (congrArg (fun q => DerivedArrowOver.comp (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι yU 0 (Category.comp_id _))
      q yg 0 hx2) key.symm).trans
      ((assoc0 (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι yU 0 (Category.comp_id _))
        (a''.comp (s'.res K') j 0 rfl) (TruncationPiece.lo s' s φ) hyj hπY.symm hyg hx2).symm.trans
      (congrArg (fun q => DerivedArrowOver.comp q (TruncationPiece.lo s' s φ) yg 0 hyg)
        (assoc0 (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι yU 0 (Category.comp_id _)) a'' (s'.res K') rfl rfl
          hv'' hyj).symm))
  · have hB' : (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ρ yU 0 (Category.comp_id _)).comp
        (DerivedArrowOver.cartesianArrow j K') y 0 hyj = (c''.comp ψ₂ y 0 hyj).comp (lc s'.t K').ρ y 0 := by
      rw [assoc0 c'' _ _ (Category.comp_id yU) (Category.id_comp j) hyj hyj, ← h21,
        ← assoc0 c'' ψ₂ _ hyj (Category.comp_id j) (Category.comp_id y) hyj]
    rw [assoc0 c'' ψ₁ _ hx2 (Category.comp_id _) (Category.comp_id _) hx2, h11,
      ← assoc0 c'' _ _ (Category.comp_id yU) (Category.id_comp _) hx2 hx2,
      ← assoc0 _ (DerivedArrowOver.cartesianArrow j K') φ hyj hπY.symm hyg hx2, hB']
  · refine (assoc0 (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι yU 0 (Category.comp_id _)) a₀
      (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) rfl rfl hv hx2).trans ?_
    erw [ha₀]
    refine (assoc0 c'' (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι
      (lo hT ((DerivedArrowOver.cartesianArrow j K').comp φ (πY ≫ s.Y.ι) 0 hπY.symm)) (Category.comp_id yU) (Category.id_comp _) hx2
      hx2).trans ?_
    rw [h12]
    exact (assoc0 c'' ψ₁ (lc s.t K).ι hx2 (Category.comp_id _) (Category.comp_id _) hx2).symm

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PointwisePullbackFormula
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
open CutClosedSubscheme CutCorrespondenceConstruction CutOperatorArrow OpenCorrespondenceFiniteness in
def PullbackFormulaAtPoint : Prop := PieceCalculus Λ → ModelProperties Λ l → ForallTraits l fun O K _ _ _ _ => ∀ (hL : LiftP O K) (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A)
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
  ∀ (b : Sp (ResidueField O) ⟶ (gO γ s' V).toScheme) (a1 : Sp (ResidueField O) ⟶ G')
    (h : (a1 ≫ i) ≫ g'' = b ≫ (gO γ s' V).ι)
    (η : DerivedArrowOver (𝟙 (Sp (ResidueField O))) 0 ((derivedEtalePullback Λ a1).obj ((derivedEtalePullback Λ i).obj JΨ)) (done Λ _)),
    η.comp (DerivedArrowOver.u (a1 ≫ i ≫ g'')) (a1 ≫ i ≫ g'') 0 =
      ((DerivedArrowOver.cartesianArrow a1 ((derivedEtalePullback Λ i).obj JΨ)).comp ((DerivedArrowOver.cartesianArrow i JΨ).comp ψΨ (i ≫ g'') 0) (a1 ≫ i ≫ g'') 0).comp
        (γ.C.eta Λ) (a1 ≫ i ≫ g'') 0 →
    (DerivedArrowOver.cartesianArrow a1 ((derivedEtalePullback Λ i).obj JΨ)).comp ((DerivedArrowOver.cartesianArrow i JΨ).comp α' i 0) (a1 ≫ i) 0 =
      η.comp (frS eC ψ'' b (a1 ≫ i) h) (a1 ≫ i) 0
open CutClosedSubscheme CutCorrespondenceConstruction CutOperatorArrow OpenCorrespondenceFiniteness in
def CutEtaC : Prop := PieceCalculus Λ → ModelProperties Λ l → ForallTraits l fun O K _ _ _ _ => ∀ (hL : LiftP O K) (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A)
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
  ∀ (a : (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).LiftableFibrePoints x g' p')
    (η : DerivedArrowOver (𝟙 (Sp (ResidueField O))) 0 ((derivedEtalePullback Λ a.up).obj ((derivedEtalePullback Λ i).obj JΨ)) (done Λ _)),
    η.comp (DerivedArrowOver.u (a.up ≫ i ≫ g'')) (a.up ≫ i ≫ g'') 0 =
      ((DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)).comp ((DerivedArrowOver.cartesianArrow i JΨ).comp ψΨ (i ≫ g'') 0) (a.up ≫ i ≫ g'') 0).comp
        (γ.C.eta Λ) (a.up ≫ i ≫ g'') 0 →
    (DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)).comp ρ' a.up 0 =
      η.comp ((cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).frB ψ a) a.up 0

end PointwisePullbackFormula
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace WeightOfPoints

variable {Λ : Type} [CommRing Λ]

theorem hasWeights_of_pointwise {X G Γ : SmallScheme₂} {p : G ⟶ X} {jΓ : Γ ⟶ G} {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG)
    {P Kx : D Λ X} (φ : DerivedArrowOver p 0 JG P) (u : DerivedArrowOver (𝟙 X) 0 Kx P) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ X)
    (ε : DerivedArrowOver x 0 (done Λ (Sp Ω)) Kx) (m : (Sp Ω ⟶ Γ) → Λ) [Fintype {a : Sp Ω ⟶ Γ // a ≫ jΓ ≫ p = x}]
    (H : ε.comp u x 0 = ∑ a : {a : Sp Ω ⟶ Γ // a ≫ jΓ ≫ p = x},
      m a.1 • (DerivedArrowOver.u a.1).comp (eG.comp φ (jΓ ≫ p) 0) x 0 a.2) :
    IsStalkWeight jΓ eG φ u x ε m := by
  have sq := IsPullback.of_hasPullback p x
  obtain ⟨φ1, hb1⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow (pullback.fst p x) JG) (DerivedArrowOver.cartesianArrow x P) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have B := fun (ef : Sp Ω ⟶ X) (h : 𝟙 _ ≫ x = ef) =>
    hb1.c₂.bij (𝟙 _) ef h 0 0 (add_zero 0) (done Λ (Sp Ω))
  obtain ⟨τ1, hτ1⟩ := (B x (Category.id_comp x)).2 (ε.comp u x 0)
  dsimp only at hτ1
  classical
  let F : (Sp Ω ⟶ Γ) → DerivedArrowOver (𝟙 (Sp Ω)) 0 (done Λ (Sp Ω)) ((derivedEtalePullback Λ x).obj P) := fun a =>
    if h : a ≫ jΓ ≫ p = x then Classical.choose ((B x (Category.id_comp x)).2
      ((DerivedArrowOver.u a).comp (eG.comp φ (jΓ ≫ p) 0) x 0 h)) else 0
  have hF : ∀ a (h : a ≫ jΓ ≫ p = x), (F a).comp (DerivedArrowOver.cartesianArrow x P) x 0 =
      (DerivedArrowOver.u a).comp (eG.comp φ (jΓ ≫ p) 0) x 0 h := by
    intro a h
    simp only [F, dif_pos h]
    exact Classical.choose_spec ((B x (Category.id_comp x)).2
      ((DerivedArrowOver.u a).comp (eG.comp φ (jΓ ≫ p) 0) x 0 h))
  have hτ : τ1 = ∑ a : {a : Sp Ω ⟶ Γ // a ≫ jΓ ≫ p = x}, m a.1 • F a.1 := by
    apply (B x (Category.id_comp x)).1
    dsimp only
    rw [hτ1, H, DerivedArrowOver.sum_comp_c3]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [DerivedArrowOver.smul_comp, hF a.1 a.2]
  refine ExtensionByZeroFrames.isWeight_of_one_baseChange hb1 hτ1 fun w => ?_
  rw [FrameWeightTransfer.sum_eq eG φ hb1 m w F ?_]
  · rw [hτ, DerivedArrowOver.sum_act_c3, ← finsum_set_coe_eq_finsum_mem, ← finsum_eq_sum_of_fintype]
    refine finsum_congr fun a => ?_
    rw [DerivedArrowOver.smul_act]
  · intro a ha
    clear_value F
    subst ha
    exact hF a rfl

end WeightOfPoints
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ZeroArrowWeights
variable {Λ : Type} [CommRing Λ]

theorem hasWeights_zero {X G Γ : SmallScheme₂} {p : G ⟶ X} (jΓ : Γ ⟶ G) {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) {P K : D Λ X}
    (φ : DerivedArrowOver p 0 JG P) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ X) (ε : DerivedArrowOver x 0 (done Λ (Sp Ω)) K) :
    IsStalkWeight jΓ eG φ (0 : DerivedArrowOver (𝟙 X) 0 K P) x ε fun _ => 0 := by
  intro G' g' p' J' P' φ' ψ χ hbc τ' hτ w
  have h0 : τ' = 0 := by
    apply ((hbc.c₂).bij (𝟙 _) x (Category.id_comp x) 0 0 (add_zero 0) (done Λ (Sp Ω))).1
    dsimp only
    rw [hτ, DerivedArrowOver.comp_zero, DerivedArrowOver.zero_comp]
  subst h0
  rw [zero_act₂]
  simp only [zero_smul, _root_.finsum_zero]

theorem exists_closedImmersion_range_eq_sectionZeroSet {V : SmallScheme₂} [IsAffine V] (t : Γ(V, ⊤)) :
    ∃ (Z : SmallScheme₂) (i : Z ⟶ V), IsClosedImmersion i ∧ Set.range i = SectionZeroSet t := by
  let I := Scheme.IdealSheafData.ofIdealTop (_root_.Ideal.span {t})
  refine ⟨I.subscheme, I.subschemeι, inferInstance, ?_⟩
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_ofIdealTop,
    Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]

end ZeroArrowWeights
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FinitePullbackVanishing
variable {Λ : Type} [CommRing Λ]

theorem fin_pull {X Z G Γ : SmallScheme₂} {p : G ⟶ X} {g : Z ⟶ X} {jΓ : Γ ⟶ G} {Ω : Type} [Field Ω] (x : Sp Ω ⟶ Z)
    (hfin : {a : Sp Ω ⟶ Γ | a ≫ jΓ ≫ p = x ≫ g}.Finite) :
    {a : Sp Ω ⟶ pullback jΓ (pullback.fst p g) |
      a ≫ pullback.snd jΓ (pullback.fst p g) ≫ pullback.snd p g = x}.Finite := by
  have sq := IsPullback.of_hasPullback p g
  have sqΓ := IsPullback.of_hasPullback jΓ (pullback.fst p g)
  refine Set.Finite.of_finite_image (f := fun a => a ≫ pullback.fst jΓ (pullback.fst p g)) (hfin.subset ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Category.assoc, ← Category.assoc _ jΓ, sqΓ.w, Category.assoc, sq.w, ← ha]
    simp only [Category.assoc]
  · intro a ha a' ha' e
    simp only [Set.mem_ofPred_eq] at ha ha' e
    have e2 : a ≫ pullback.snd jΓ (pullback.fst p g) = a' ≫ pullback.snd jΓ (pullback.fst p g) := by
      apply sq.hom_ext
      · rw [Category.assoc, ← sqΓ.w, ← Category.assoc, e, Category.assoc, Category.assoc, sqΓ.w]
      · rw [Category.assoc, ha, Category.assoc, ha']
    exact sqΓ.hom_ext e e2

theorem pull_zero (hD : WtDet Λ) (hB : WeightUniquenessBaseChange.WeightBaseChange Λ) (κf : Type) [Field κf] [IsAlgClosed κf] {X Z G Γ : SmallScheme₂}
    [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated Z] (fZ : Z ⟶ Sp κf) [LocallyOfFiniteType fZ] (p : G ⟶ X) [IsProper p] (hp : UniversalPushforwardBaseChange Λ p)
    (jΓ : Γ ⟶ G) [IsOpenImmersion jΓ] (g : Z ⟶ X)
    (hfin : ∀ x : Sp κf ⟶ Z, x ≫ fZ = 𝟙 _ → {a : Sp κf ⟶ Γ | a ≫ jΓ ≫ p = x ≫ g}.Finite)
    {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) (heG : eG.IsExt0) {P K : D Λ X} (φ : DerivedArrowOver p 0 JG P)
    (hφ : φ.IsPush) (u : DerivedArrowOver (𝟙 X) 0 K P) (κ : DerivedArrowOver g 0 (done Λ Z) K)
    (hw : ∀ x : Sp κf ⟶ Z, x ≫ fZ = 𝟙 _ →
      IsStalkWeight jΓ eG φ u (x ≫ g) ((DerivedArrowOver.u x).comp κ (x ≫ g) 0) fun _ => 0) :
    κ.comp u g 0 = 0 := by
  have : JG.IsGE 0 := (isGE_and_isLE_of_isExt0 heG).1
  have sq := IsPullback.of_hasPullback p g
  have hpZ : UniversalPushforwardBaseChange Λ (pullback.snd p g) := hp.bc sq
  obtain ⟨φZ, hbc⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow (pullback.fst p g) JG) (DerivedArrowOver.cartesianArrow g P) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφZ : φZ.IsPush := hp.baseChangeAlong_of_properBaseChange g φZ φ _ _ hbc ⟨0, inferInstance⟩ hφ
  have sqΓ := IsPullback.of_hasPullback jΓ (pullback.fst p g)
  have hψ := DerivedArrowOver.cart_isCartesianOfDegree (Λ := Λ) (pullback.fst p g) JG
  obtain ⟨ez, hez⟩ := (hψ.bij (pullback.snd jΓ (pullback.fst p g))
    (pullback.snd jΓ (pullback.fst p g) ≫ pullback.fst p g) rfl 0 0 (add_zero 0) (done Λ _)).2
    ((DerivedArrowOver.u (pullback.fst jΓ (pullback.fst p g))).comp eG _ 0 sqΓ.w)
  dsimp only at hez
  have hez0 : ez.IsExt0 := by
    refine ⟨?_, ?_⟩
    · refine DerivedArrowOver.IsCartesianOfDegree.of_comp (k := 0) rfl (add_zero 0) ?_ hψ
      rw [hez]
      exact (DerivedArrowOver.cst_isCartesianOfDegree _).comp heG.1 sqΓ.w (add_zero 0)
    · intro q hq
      apply ExtensionByZeroBaseChange.van_pull hψ q
      apply heG.2 ⟨q.Ω, q.x ≫ pullback.fst p g⟩
      intro hmem
      apply hq
      rw [IsOpenImmersion.range_pullbackSnd]
      obtain ⟨a, ha⟩ := hmem
      exact ⟨a, ha⟩
  obtain ⟨c, hc⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree g P).bij (𝟙 Z) g (Category.id_comp g) 0 0 (add_zero 0) (done Λ Z)).2
    (κ.comp u g 0)
  dsimp only at hc
  have hc0 : c = 0 := by
    refine hD κf fZ (pullback.snd p g) hpZ (pullback.snd jΓ (pullback.fst p g)) (fun x hx => fin_pull x (hfin x hx))
      ez hez0 φZ hφZ c 0 fun x hx => ?_
    have h1 := hB p (pullback.snd p g) g (pullback.fst p g) sq jΓ (pullback.snd jΓ (pullback.fst p g))
      (pullback.fst jΓ (pullback.fst p g)) sqΓ eG ez (DerivedArrowOver.cartesianArrow (pullback.fst p g) JG) heG hez0 hez φ φZ
      (DerivedArrowOver.cartesianArrow g P) hbc u c κ hc x (DerivedArrowOver.u x) (fun _ => 0) (hw x hx)
    exact ⟨fun _ => 0, h1, ZeroArrowWeights.hasWeights_zero _ ez φZ x (DerivedArrowOver.u x)⟩
  rw [← hc, hc0, DerivedArrowOver.zero_comp]

end FinitePullbackVanishing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace RestrictionVanishing₂
variable {Λ : Type} [CommRing Λ]

theorem zero_of_res {X V : SmallScheme₂} {j : V ⟶ X} [IsOpenImmersion j] {M P : D Λ X} (hP : VanOn P (Set.range j)ᶜ)
    {w : DerivedArrowOver (𝟙 X) 0 M P} (b : DerivedArrowOver (𝟙 V) 0 ((derivedEtalePullback Λ j).obj M) ((derivedEtalePullback Λ j).obj P))
    (h : (DerivedArrowOver.cartesianArrow j M).comp w j 0 = b.comp (DerivedArrowOver.cartesianArrow j P) j 0) (hb : b = 0) : w = 0 := by
  have hE : (DerivedArrowOver.cartesianArrow j P).IsExt0 := ⟨DerivedArrowOver.cart_isCartesianOfDegree _ _, hP⟩
  have sq : IsPullback j (𝟙 V) (𝟙 X) j := IsPullback.of_vert_isIso ⟨by simp⟩
  obtain ⟨a, -, ha⟩ := hE.bij sq (DerivedArrowOver.cartesianArrow j M) (DerivedArrowOver.cart_isCartesianOfDegree _ _) 0 b
  subst hb
  exact (ha w h).trans (ha 0 (by dsimp only; rw [DerivedArrowOver.comp_zero, DerivedArrowOver.zero_comp])).symm

theorem frame_eq {Ω : Type} [Field Ω] {Z V X : SmallScheme₂} (x : Sp Ω ⟶ Z) (i : Z ⟶ V) (j : V ⟶ X) {JV : D Λ X}
    (eV : DerivedArrowOver j 0 (done Λ V) JV) (r : Sp Ω ⟶ X) (h1 : (x ≫ i) ≫ j = r) (h2 : x ≫ i ≫ j = r) :
    (DerivedArrowOver.u x).comp ((DerivedArrowOver.u i).comp eV (i ≫ j) 0) r 0 h2 = (DerivedArrowOver.u (x ≫ i)).comp eV r 0 h1 := by
  rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.u x) (DerivedArrowOver.u i) eV (a := 0) (b := 0) (c := 0) rfl rfl h1 (by omega) (by omega) (by omega),
    DerivedArrowOver.cst_comp]

theorem resVan_of (hD : WtDet Λ) (hB : WeightUniquenessBaseChange.WeightBaseChange Λ) : RestrictionVanishing.ResVan Λ := by
  intro κ _ _ X V G Γ f _ j _ _ _ p _ hp jΓ _ q hq hfin JV JG eV eG heV heG P φ hφ u t hw Q ρ hρ
  have : X.IsSeparated := ⟨by rw [show terminal.from X = f ≫ terminal.from _ from terminal.hom_ext _ _]; infer_instance⟩
  have : IsQuasiCompactSeparated X := ⟨QuasiCompact.compactSpace_of_compactSpace f, inferInstance⟩
  have : JG.IsGE 0 := (isGE_and_isLE_of_isExt0 heG).1
  have hvan : VanOn P (Set.range j)ᶜ := by
    have h0 := NearbyCycles.PushExtensionByZero.van_push hp heG hφ
    intro y hy
    apply h0 y
    rintro ⟨t, ht⟩
    apply hy
    refine ⟨q t, ?_⟩
    show (q ≫ j) t = _
    rw [← hq]; exact ht
  obtain ⟨Z, i, hi, hri⟩ := ZeroArrowWeights.exists_closedImmersion_range_eq_sectionZeroSet t
  have : IsAffine Z := isAffine_of_isAffineHom i
  have : IsQuasiCompactSeparated Z := of_affine4l Z
  have h0 : ((DerivedArrowOver.u i).comp eV (i ≫ j) 0).comp u (i ≫ j) 0 = 0 := by
    refine FinitePullbackVanishing.pull_zero hD hB κ (i ≫ j ≫ f) p hp jΓ (i ≫ j) (fun x hx => ?_) eG heG φ hφ u _ (fun x hx => ?_)
    · refine (hfin (x ≫ i) (by simpa only [Category.assoc] using hx)).subset fun a ha => ?_
      simp only [Set.mem_ofPred_eq] at ha ⊢
      apply (cancel_mono j).1
      rw [Category.assoc, ← hq, ha, Category.assoc]
    · have hmem : (x ≫ i) (closedPoint κ) ∈ SectionZeroSet t := by
        rw [← hri]; exact ⟨x (closedPoint κ), (Scheme.Hom.comp_apply x i _).symm⟩
      have H := hw (x ≫ i) (by simpa only [Category.assoc] using hx) hmem
      have T : ∀ (r : Sp κ ⟶ X) (h1 : (x ≫ i) ≫ j = r),
          IsStalkWeight jΓ eG φ u r ((DerivedArrowOver.u (x ≫ i)).comp eV r 0 h1) fun _ => 0 := by
        rintro r rfl; exact H
      rw [frame_eq x i j eV (x ≫ i ≫ j) (Category.assoc _ _ _) rfl]
      exact T _ _
  obtain ⟨b₁, hb₁⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree j P).bij (𝟙 V) j (by simp) 0 0 (by simp) (done Λ V)).2 (eV.comp u j 0)
  obtain ⟨ρV, hρV⟩ := (heV.1.bij (𝟙 V) j (by simp) 0 0 (by simp) ((derivedEtalePullback Λ j).obj Q)).2 ((DerivedArrowOver.cartesianArrow j Q).comp ρ j 0)
  dsimp only at hb₁ hρV
  have hresV : IsRes (Set.range i) ρV := by
    have := IsRes.isRes_preimage_of_isCartesianOfDegree eV hρ heV.1 (DerivedArrowOver.cart_isCartesianOfDegree j Q) hρV.symm
    rwa [Set.preimage_image_eq _ j.isOpenEmbedding.injective, ← hri] at this
  obtain ⟨φZ, hφZ, -, hφZρ⟩ := IsRes.exists_push i hresV (χ := DerivedArrowOver.u i) (DerivedArrowOver.cst_isCartesianOfDegree _)
  have hz : ρV.comp b₁ (𝟙 V) 0 = 0 := by
    apply (hφZ.bij (𝟙 V) i (Category.comp_id i) 0 0 (add_zero 0) ((derivedEtalePullback Λ j).obj P)).1
    dsimp only
    rw [DerivedArrowOver.comp_zero, ← DerivedArrowOver.comp_assoc φZ ρV b₁ (a := 0) (b := 0) (c := 0) (Category.comp_id i) (Category.comp_id _)
      (Category.comp_id i) (by omega) (by omega) (by omega), hφZρ]
    apply ((DerivedArrowOver.cart_isCartesianOfDegree j P).bij i (i ≫ j) rfl 0 0 (add_zero 0) (done Λ Z)).1
    dsimp only
    rw [DerivedArrowOver.zero_comp, DerivedArrowOver.comp_assoc (DerivedArrowOver.u i) b₁ (DerivedArrowOver.cartesianArrow j P) (a := 0) (b := 0) (c := 0) (Category.comp_id i)
      (Category.id_comp j) rfl (by omega) (by omega) (by omega), hb₁, ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u i) eV u (a := 0) (b := 0)
      (c := 0) rfl (Category.comp_id j) (Category.comp_id _) (by omega) (by omega) (by omega)]
    exact h0
  refine zero_of_res hvan (ρV.comp b₁ (𝟙 V) 0) ?_ hz
  rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow j Q) ρ u (a := 0) (b := 0) (c := 0) (Category.comp_id j) (Category.comp_id _)
    (Category.comp_id j) (by omega) (by omega) (by omega), ← hρV, DerivedArrowOver.comp_assoc ρV eV u (a := 0) (b := 0) (c := 0)
    (Category.id_comp j) (Category.comp_id j) (Category.id_comp j) (by omega) (by omega) (by omega), ← hb₁]
  exact (DerivedArrowOver.comp_assoc ρV b₁ (DerivedArrowOver.cartesianArrow j P) (a := 0) (b := 0) (c := 0) (Category.id_comp _) (Category.id_comp j)
    (Category.id_comp j) (by omega) (by omega) (by omega)).symm

end RestrictionVanishing₂

theorem resVan (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] : RestrictionVanishing.ResVan Λ :=
  RestrictionVanishing₂.resVan_of (wtDet Λ l k) (weightBaseChange_holds Λ)

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace CartesianBaseChangeMap
variable {Λ : Type} [CommRing Λ]

theorem exists_cartesian_inverse₂ {X : SmallScheme₂} {M M' : D Λ X} {α : DerivedArrowOver (𝟙 X) 0 M M'} (hα : α.IsCartesianOfDegree) :
    ∃ β : DerivedArrowOver (𝟙 X) 0 M' M, β.IsCartesianOfDegree ∧ β.comp α (𝟙 X) 0 = DerivedArrowOver.id M' := by
  obtain ⟨β, hβ0⟩ := (hα.bij (𝟙 X) (𝟙 X) (Category.id_comp _) 0 0 rfl M').2 (DerivedArrowOver.id M')
  have hβ : β.comp α (𝟙 X) 0 = DerivedArrowOver.id M' := hβ0
  refine ⟨β, DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp _) (add_zero 0) ?_ hα, hβ⟩
  rw [hβ]; exact DerivedArrowOver.id_isCartesianOfDegree _

theorem isCartesian_of_comp_cancel {X Y : SmallScheme₂} {f : X ⟶ Y} {M M' : D Λ X} {K : D Λ Y} {α : DerivedArrowOver (𝟙 X) 0 M M'} (hα : α.IsCartesianOfDegree)
    {ψ : DerivedArrowOver f 0 M' K} (h : (α.comp ψ f 0).IsCartesianOfDegree) : ψ.IsCartesianOfDegree := by
  obtain ⟨β, hβ, hβα⟩ := exists_cartesian_inverse₂ hα
  have e : ψ = β.comp (α.comp ψ f 0) f 0 := by
    rw [← DerivedArrowOver.comp_assoc β α ψ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0)
      (add_zero 0) (add_zero 0), hβα, DerivedArrowOver.id_comp]
  rw [e]; exact hβ.comp h (Category.id_comp _) (add_zero 0)

theorem isCartesianOfDegree_comp_of_cartesian {X Y : SmallScheme₂} {f : X ⟶ Y} {M M' : D Λ X} {K K' : D Λ Y} {c : DerivedArrowOver f 0 M K} {c' : DerivedArrowOver f 0 M' K}
    (hc : c.IsCartesianOfDegree) (hc' : c'.IsCartesianOfDegree) {r : DerivedArrowOver (𝟙 Y) 0 K K'} (h : (c.comp r f 0).IsCartesianOfDegree) : (c'.comp r f 0).IsCartesianOfDegree := by
  obtain ⟨α, hα⟩ := (hc.bij (𝟙 X) f (Category.id_comp _) 0 0 rfl M').2 c'
  have hα' : α.comp c f 0 = c' := hα
  have hαc : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp _) (add_zero 0) (by rw [hα']; exact hc') hc
  rw [← hα', DerivedArrowOver.comp_assoc α c r (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
    (add_zero 0) (add_zero 0)]
  exact hαc.comp h (Category.id_comp _) (add_zero 0)

theorem rpm_isCartesian {X S : SmallScheme₂} (p : X ⟶ S) {K K' : D Λ X} {a : DerivedArrowOver (𝟙 X) 0 K K'} (ha : a.IsCartesianOfDegree) (hK : Bdd K)
    (hK' : Bdd K') : (chosenDerivedPushMap p a).IsCartesianOfDegree := by
  have h1 : (a.comp (derivedPushArrow p K') p 0).IsPush :=
    ((DerivedArrowOver.isPush_iff_isCartesianOfDegree a).2 ha).comp (derivedPushArrow_push p hK') (Category.id_comp _) (add_zero 0)
  rw [← PushPullArrowCalculus.pushforwardMap_spec p a hK] at h1
  exact (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).1 (DerivedArrowOver.IsPush.of_comp (Category.comp_id _) (add_zero 0) h1 (derivedPushArrow_push p hK))

end CartesianBaseChangeMap

namespace CartesianBaseChangeMap
variable {Λ : Type} [CommRing Λ] {X S X' S' : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S}

theorem bcm_isCartesian (sq : IsPullback g' p' p g) (hbc : BCAlong Λ p g) {K : D Λ X} (hK : Bdd K) :
    (BaseChangeArrow.derivedBaseChangeArrow sq K).IsCartesianOfDegree := by
  obtain ⟨φ', hφ'⟩ := exists_isBC sq (derivedPushArrow p K) (DerivedArrowOver.cartesianArrow g' K) (DerivedArrowOver.cartesianArrow g (chosenDerivedPush p K)) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp : φ'.IsPush := hbc φ' _ _ _ hφ' hK (derivedPushArrow_push p hK)
  have hK1 := BaseChangeArrow.bdd_pull g' hK
  obtain ⟨ι, hι0⟩ := ((derivedPushArrow_push p' hK1).bij (𝟙 S') p' (Category.comp_id _) 0 0 (add_zero 0) _).2 φ'
  have hι : (derivedPushArrow p' ((derivedEtalePullback Λ g').obj K)).comp ι p' 0 = φ' := hι0
  have hιc : ι.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree ι).1
    (DerivedArrowOver.IsPush.of_comp (Category.comp_id _) (add_zero 0) (by rw [hι]; exact hp) (derivedPushArrow_push p' hK1))
  have e : BaseChangeArrow.derivedBaseChangeArrow sq K = ι.comp (DerivedArrowOver.cartesianArrow g (chosenDerivedPush p K)) g 0 := by
    apply BaseChangeArrow.baseChangeMap_eq sq hK
    rw [← DerivedArrowOver.comp_assoc (derivedPushArrow p' _) ι (DerivedArrowOver.cartesianArrow g (chosenDerivedPush p K)) (Category.comp_id _) (Category.id_comp _) sq.w.symm
      (add_zero 0) (add_zero 0) (add_zero 0), hι]
    exact hφ'.w
  rw [e]; exact hιc.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (Category.id_comp _) (add_zero 0)

theorem proper_base_change_cartesian_arrow (sq : IsPullback g' p' p g) (hbc : BCAlong Λ p g) {K K' : D Λ X} (a : DerivedArrowOver (𝟙 X) 0 K K')
    (hK : Bdd K) (hK' : Bdd K') (ha : (pullbackArrow₃ g' a).IsCartesianOfDegree) :
    ((DerivedArrowOver.cartesianArrow g (chosenDerivedPush p K)).comp (chosenDerivedPushMap p a) g 0).IsCartesianOfDegree := by
  have h1 := BaseChangeArrow.rpm_comp_baseChange sq a hK hK'
  have h2 : ((chosenDerivedPushMap p' (pullbackArrow₃ g' a)).comp (BaseChangeArrow.derivedBaseChangeArrow sq K') g 0).IsCartesianOfDegree :=
    (rpm_isCartesian p' ha (BaseChangeArrow.bdd_pull g' hK) (BaseChangeArrow.bdd_pull g' hK')).comp (bcm_isCartesian sq hbc hK')
      (Category.id_comp _) (add_zero 0)
  rw [← h1] at h2
  exact isCartesianOfDegree_comp_of_cartesian (bcm_isCartesian sq hbc hK) (DerivedArrowOver.cart_isCartesianOfDegree _ _) h2

end CartesianBaseChangeMap
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ComparisonMapRestriction
variable {Λ : Type} [CommRing Λ]

theorem inv_two {X : SmallScheme₂} {M M' : D Λ X} {α : DerivedArrowOver (𝟙 X) 0 M M'} (hα : α.IsCartesianOfDegree) :
    ∃ β : DerivedArrowOver (𝟙 X) 0 M' M, β.IsCartesianOfDegree ∧ β.comp α (𝟙 X) 0 = DerivedArrowOver.id M' ∧ α.comp β (𝟙 X) 0 = DerivedArrowOver.id M := by
  obtain ⟨β, hβ, hβα⟩ := CartesianBaseChangeMap.exists_cartesian_inverse₂ hα
  obtain ⟨β', -, hβ'β⟩ := CartesianBaseChangeMap.exists_cartesian_inverse₂ hβ
  have e : β' = α := by
    have := congrArg (fun t => β'.comp t (𝟙 X) 0) hβα
    simp only [DerivedArrowOver.comp_id] at this
    rw [← this, ← DerivedArrowOver.comp_assoc β' β α (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0)
      (add_zero 0) (add_zero 0), hβ'β, DerivedArrowOver.id_comp]
  refine ⟨β, hβ, hβα, ?_⟩
  rw [← e]; exact hβ'β

theorem kap_ex {C U : SmallScheme₂} (j : U ⟶ C) [IsOpenImmersion j] (F : D Λ C) {JF : D Λ C}
    {e : DerivedArrowOver j 0 ((derivedEtalePullback Λ j).obj F) JF} (he : e.IsExt0) :
    ∃ κ : DerivedArrowOver (𝟙 C) 0 F JF, (DerivedArrowOver.cartesianArrow j F).comp κ j 0 = e := by
  obtain ⟨κ, hκ, -⟩ := existsUnique_cartesian_comp_eq_of_ext0 he (DerivedArrowOver.cartesianArrow j F) (DerivedArrowOver.cart_isCartesianOfDegree _ _) 0 (DerivedArrowOver.id _)
  exact ⟨κ, by rw [hκ, DerivedArrowOver.id_comp]⟩

end ComparisonMapRestriction

namespace ComparisonMapRestriction
variable {Λ : Type} [CommRing Λ]

theorem assocId {W X : SmallScheme₂} {e : W ⟶ X} {J K L M : D Λ _} (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver (𝟙 X) 0 K L) (ψ : DerivedArrowOver (𝟙 X) 0 L M) :
    (α.comp φ e 0).comp ψ e 0 = α.comp (φ.comp ψ (𝟙 X) 0) e 0 :=
  DerivedArrowOver.comp_assoc α φ ψ (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (add_zero 0) (add_zero 0)
    (add_zero 0)

theorem assocId2 {W X : SmallScheme₂} {e : W ⟶ X} {J K : D Λ W} {L M : D Λ X} (α : DerivedArrowOver (𝟙 W) 0 J K) (φ : DerivedArrowOver e 0 K L)
    (ψ : DerivedArrowOver (𝟙 X) 0 L M) : (α.comp φ e 0).comp ψ e 0 = α.comp (φ.comp ψ e 0) e 0 :=
  DerivedArrowOver.comp_assoc α φ ψ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0)
    (add_zero 0)

theorem assocId3 {W X : SmallScheme₂} {e : W ⟶ X} {J K L : D Λ W} {M : D Λ X} (α : DerivedArrowOver (𝟙 W) 0 J K) (φ : DerivedArrowOver (𝟙 W) 0 K L)
    (ψ : DerivedArrowOver e 0 L M) : (α.comp φ (𝟙 W) 0).comp ψ e 0 = α.comp (φ.comp ψ e 0) e 0 :=
  DerivedArrowOver.comp_assoc α φ ψ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0) (add_zero 0)
    (add_zero 0)

theorem kap_res {C : SmallScheme₂} (F : D Λ C) {U U' : C.Opens} (h : U' ≤ U) {JF JF' : D Λ C}
    {e : DerivedArrowOver U.ι 0 ((derivedEtalePullback Λ U.ι).obj F) JF} (he : e.IsExt0) {κ : DerivedArrowOver (𝟙 C) 0 F JF}
    (hκ : (DerivedArrowOver.cartesianArrow U.ι F).comp κ U.ι 0 = e) {e' : DerivedArrowOver U'.ι 0 ((derivedEtalePullback Λ U'.ι).obj F) JF'} (he' : e'.IsExt0)
    {κ' : DerivedArrowOver (𝟙 C) 0 F JF'} (hκ' : (DerivedArrowOver.cartesianArrow U'.ι F).comp κ' U'.ι 0 = e') :
    ∃ κ'' : DerivedArrowOver (𝟙 C) 0 JF JF', κ.comp κ'' (𝟙 C) 0 = κ' := by
  have hi : C.homOfLE h ≫ U.ι = U'.ι := Scheme.homOfLE_ι _ _
  have hc0 : (((DerivedArrowOver.cartesianArrow (C.homOfLE h) ((derivedEtalePullback Λ U.ι).obj F)).comp (DerivedArrowOver.cartesianArrow U.ι F) U'.ι 0 hi).comp κ U'.ι 0).IsCartesianOfDegree := by
    rw [DerivedArrowOver.comp_assoc _ _ κ hi (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), hκ]
    exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp he.1 hi (add_zero 0)
  have hc : ((DerivedArrowOver.cartesianArrow U'.ι F).comp κ U'.ι 0).IsCartesianOfDegree :=
    CartesianBaseChangeMap.isCartesianOfDegree_comp_of_cartesian ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hi (add_zero 0)) (DerivedArrowOver.cart_isCartesianOfDegree _ _) hc0
  have hp : (pullbackArrow₃ U'.ι κ).IsCartesianOfDegree := by
    have e1 := PushPullArrowCalculus.pullbackMap_comp_cart U'.ι κ
    rw [← e1] at hc
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp _) (add_zero 0) hc (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨β, -, -, hαβ⟩ := inv_two hp
  obtain ⟨κ'', hκ'', -⟩ := existsUnique_cartesian_comp_eq_of_ext0 he' (DerivedArrowOver.cartesianArrow U'.ι JF) (DerivedArrowOver.cart_isCartesianOfDegree _ _) 0 β
  refine ⟨κ'', ?_⟩
  obtain ⟨r, -, hr⟩ := existsUnique_cartesian_comp_eq_of_ext0 he' (DerivedArrowOver.cartesianArrow U'.ι F) (DerivedArrowOver.cart_isCartesianOfDegree _ _) 0 (DerivedArrowOver.id _)
  have h1 : (DerivedArrowOver.cartesianArrow U'.ι F).comp (κ.comp κ'' (𝟙 C) 0) U'.ι 0 = (DerivedArrowOver.id _).comp e' U'.ι 0 := by
    rw [← assocId, ← PushPullArrowCalculus.pullbackMap_comp_cart U'.ι κ, assocId2, hκ'', ← assocId3, hαβ]
  have h2 : (DerivedArrowOver.cartesianArrow U'.ι F).comp κ' U'.ι 0 = (DerivedArrowOver.id _).comp e' U'.ι 0 := by rw [hκ', DerivedArrowOver.id_comp]
  exact (hr _ h1).trans (hr _ h2).symm

end ComparisonMapRestriction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace PointwiseCartesianPullback
variable {Λ : Type} [CommRing Λ]

theorem pullbackMap_ofD {X Y : SmallScheme₂} (f : Y ⟶ X) {A A' : D Λ X} (r : A' ⟶ A) :
    pullbackArrow₃ f (DerivedArrowOver.ofD₀ r) = DerivedArrowOver.ofD₀ ((derivedEtalePullback Λ f).map r) :=
  PushPullArrowCalculus.pullbackMap_eq f _ (DerivedPatching.FibreCohomologyAnnihilation.cart_naturality₂ f r)

theorem pbm_isCartesian_of_geometricPoints {W X : SmallScheme₂} (f : W ⟶ X) {K K' : D Λ X} (a : DerivedArrowOver (𝟙 X) 0 K K')
    (h : ∀ y : GPt W, y.Small → (pullbackArrow₃ (y.x ≫ f) a).IsCartesianOfDegree) : (pullbackArrow₃ f a).IsCartesianOfDegree := by
  apply DerivedArrowOver.isCartesianOfDegree_of_small
  intro y hy
  have e1 : ((DerivedArrowOver.cartesianArrow y.x ((derivedEtalePullback Λ f).obj K)).comp (pullbackArrow₃ f a) y.x 0).comp (DerivedArrowOver.cartesianArrow f K') (y.x ≫ f) 0 =
      ((DerivedArrowOver.cartesianArrow y.x ((derivedEtalePullback Λ f).obj K)).comp (DerivedArrowOver.cartesianArrow f K) (y.x ≫ f) 0).comp a (y.x ≫ f) 0 := by
    rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow y.x _) (pullbackArrow₃ f a) (DerivedArrowOver.cartesianArrow f K') (Category.comp_id _) (Category.id_comp _) rfl
      (add_zero 0) (add_zero 0) (add_zero 0), PushPullArrowCalculus.pullbackMap_comp_cart f a, ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow y.x _) (DerivedArrowOver.cartesianArrow f K) a rfl (Category.comp_id _)
      (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0)]
  have h2 : ((DerivedArrowOver.cartesianArrow (y.x ≫ f) K).comp a (y.x ≫ f) 0).IsCartesianOfDegree := by
    rw [← PushPullArrowCalculus.pullbackMap_comp_cart (y.x ≫ f) a]
    exact (h y hy).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (Category.id_comp _) (add_zero 0)
  have h3 := CartesianBaseChangeMap.isCartesianOfDegree_comp_of_cartesian (DerivedArrowOver.cart_isCartesianOfDegree _ _) ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) rfl (add_zero 0)) h2
  rw [← e1] at h3
  have h4 := DerivedArrowOver.IsCartesianOfDegree.of_comp rfl (add_zero 0) h3 (DerivedArrowOver.cart_isCartesianOfDegree f K')
  have key : ∀ (fg : Sp y.Ω ⟶ W) (hfg : y.x = fg) (hh : y.x ≫ 𝟙 W = fg),
      ((DerivedArrowOver.cartesianArrow y.x ((derivedEtalePullback Λ f).obj K)).comp (pullbackArrow₃ f a) fg 0 hh).IsCartesianOfDegree := by
    rintro fg rfl hh; exact h4
  exact key _ (Category.comp_id _).symm _

section bip
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] [HasFiniteBiproducts C]
  (G : C ⥤ D) [G.Additive] {ι : Type} [Fintype ι] (A : ι → C) {B : C} (κ : ∀ i, A i ⟶ B)

theorem iso_one (i : ι) (h : ∀ j, j ≠ i → IsZero (G.obj (A j))) (hi : IsIso (G.map (κ i))) :
    IsIso (G.map (biproduct.desc κ)) := by
  have := isIso_map_ι4j G A i h
  have e : G.map (biproduct.ι A i) ≫ G.map (biproduct.desc κ) = G.map (κ i) := by
    rw [← G.map_comp, biproduct.ι_desc]
  have : IsIso (G.map (biproduct.ι A i) ≫ G.map (biproduct.desc κ)) := by rw [e]; exact hi
  exact IsIso.of_isIso_comp_left (G.map (biproduct.ι A i)) (G.map (biproduct.desc κ))

theorem iso_none (h : ∀ j, IsZero (G.obj (A j))) (hB : IsZero (G.obj B)) : IsIso (G.map (biproduct.desc κ)) := by
  have hz : IsZero (G.obj (⨁ A)) := by
    rw [IsZero.iff_id_eq_zero, ← G.map_id, ← biproduct.total, G.map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [G.map_comp, (h j).eq_of_tgt (G.map (biproduct.π A j)) 0, zero_comp]
  exact isIso_of_isZero_c3 _ hz hB

end bip

end PointwiseCartesianPullback
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ComparisonMapStalk
variable {Λ : Type} [CommRing Λ]

theorem kap_stalk {C : SmallScheme₂} (F : D Λ C) (U : C.Opens) {JF : D Λ C} {e : DerivedArrowOver U.ι 0 ((derivedEtalePullback Λ U.ι).obj F) JF}
    (he : e.IsExt0) {κ : DerivedArrowOver (𝟙 C) 0 F JF} (hκ : (DerivedArrowOver.cartesianArrow U.ι F).comp κ U.ι 0 = e) {Ω : Type} [Field Ω]
    (w : Sp Ω ⟶ C) (hw : w (closedPoint Ω) ∈ U) : (pullbackArrow₃ w κ).IsCartesianOfDegree := by
  have hr : Set.range w ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨q, rfl⟩
    rw [Subsingleton.elim q (closedPoint Ω)]
    exact hw
  have hu : IsOpenImmersion.lift U.ι w hr ≫ U.ι = w := IsOpenImmersion.lift_fac U.ι w hr
  have hc0 : (((DerivedArrowOver.cartesianArrow (IsOpenImmersion.lift U.ι w hr) ((derivedEtalePullback Λ U.ι).obj F)).comp (DerivedArrowOver.cartesianArrow U.ι F) w 0 hu).comp κ w 0).IsCartesianOfDegree := by
    rw [DerivedArrowOver.comp_assoc _ _ κ hu (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), hκ]
    exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp he.1 hu (add_zero 0)
  have hc : ((DerivedArrowOver.cartesianArrow w F).comp κ w 0).IsCartesianOfDegree :=
    CartesianBaseChangeMap.isCartesianOfDegree_comp_of_cartesian ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hu (add_zero 0)) (DerivedArrowOver.cart_isCartesianOfDegree _ _) hc0
  rw [← PushPullArrowCalculus.pullbackMap_comp_cart w κ] at hc
  exact DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp _) (add_zero 0) hc (DerivedArrowOver.cart_isCartesianOfDegree _ _)

theorem ext_van {C : SmallScheme₂} (F : D Λ C) (U : C.Opens) {JF : D Λ C} {e : DerivedArrowOver U.ι 0 ((derivedEtalePullback Λ U.ι).obj F) JF}
    (he : e.IsExt0) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (w : Sp Ω ⟶ C) (hw : w (closedPoint Ω) ∉ U) :
    IsZero ((derivedEtalePullback Λ w).obj JF) := by
  refine he.2 (GPt.mk Ω w) ?_
  rw [Scheme.Opens.range_ι]; exact hw

end ComparisonMapStalk
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace BiproductBounded
variable {Λ : Type} [CommRing Λ]

theorem boundedBelow_biproduct {C : SmallScheme₂} {ι : Type} [Fintype ι] (JF : ι → D Λ C) (h : ∀ i, Bdd (JF i)) : Bdd (⨁ JF) := by
  choose a ha using h
  refine ⟨-∑ i, |a i|, ?_⟩
  have hge : ∀ i, (JF i).IsGE (-∑ i, |a i|) := fun i => by
    have := ha i
    have hle : -∑ i, |a i| ≤ a i := by
      have h1 : |a i| ≤ ∑ j, |a j| :=
        Finset.single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      have h2 := neg_abs_le (a i)
      omega
    exact DerivedCategory.TStructure.t.isGE_of_ge _ _ _ hle
  change DerivedCategory.TStructure.t.IsGE _ _
  rw [DerivedCategory.TStructure.t.isGE_iff_orthogonal (-∑ i, |a i| - 1) (-∑ i, |a i|) (by omega)]
  intro Y f hY
  refine biproduct.hom_ext _ _ fun i => ?_
  rw [zero_comp]
  exact (DerivedCategory.TStructure.t.isGE_iff_orthogonal (-∑ i, |a i| - 1) (-∑ i, |a i|) (by omega) (JF i)).1
    (hge i) Y (f ≫ biproduct.π JF i) hY

end BiproductBounded
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace SplitVanishing
variable {Λ : Type} [CommRing Λ]

theorem split_van {C B S' : SmallScheme₂} (p : C ⟶ B) (g : S' ⟶ B) (hbc : BCAlong Λ p g) {F : D Λ C} (hF : Bdd F)
    {ι : Type} [Fintype ι] (U : ι → C.Opens) (JF : ι → D Λ C)
    (e : ∀ i, DerivedArrowOver (U i).ι 0 ((derivedEtalePullback Λ (U i).ι).obj F) (JF i)) (he : ∀ i, (e i).IsExt0)
    (κ : ∀ i, DerivedArrowOver (𝟙 C) 0 F (JF i)) (hκ : ∀ i, (DerivedArrowOver.cartesianArrow (U i).ι F).comp (κ i) (U i).ι 0 = e i)
    (exists_place_above₆ : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (w : Sp Ω ⟶ C) (s : Sp Ω ⟶ S'), w ≫ p = s ≫ g →
      IsZero ((derivedEtalePullback Λ w).obj F) ∨ ∃ i, w (closedPoint Ω) ∈ U i ∧ ∀ j, j ≠ i → w (closedPoint Ω) ∉ U j)
    {M : D Λ S'} (b : DerivedArrowOver g 0 M (chosenDerivedPush p F)) (hb : ∀ i, b.comp (chosenDerivedPushMap p (κ i)) g 0 = 0) : b = 0 := by
  classical
  have hJ : ∀ i, Bdd (JF i) := fun i => DerivedArrowOver.IsExt0.bdd_c3 (he i) (BaseChangeArrow.bdd_pull _ hF)
  have hE : Bdd (⨁ JF) := BiproductBounded.boundedBelow_biproduct JF hJ
  choose km hkm using fun i => ofD₀_surj4j (κ i)
  let σ : DerivedArrowOver (𝟙 C) 0 F (⨁ JF) := DerivedArrowOver.ofD₀ (biproduct.desc km)
  let Pr : ∀ i, DerivedArrowOver (𝟙 C) 0 (JF i) (⨁ JF) := fun i => DerivedArrowOver.ofD₀ (biproduct.π JF i)
  let f1 : ((⨁ JF) ⟶ F) →+ DerivedArrowOver (𝟙 C) 0 F (⨁ JF) := AddMonoidHom.mk' (fun t => DerivedArrowOver.ofD₀ t) UniformisedCohomology.SheafMapAdditivity.ofD₀_add
  let f2 : DerivedArrowOver (𝟙 C) 0 F (⨁ JF) →+ DerivedArrowOver (𝟙 B) 0 (chosenDerivedPush p F) (chosenDerivedPush p (⨁ JF)) :=
    AddMonoidHom.mk' (chosenDerivedPushMap p) fun x y => PushPullArrowCalculus.chosenDerivedPushMap_add p x y hF
  let f3 : DerivedArrowOver (𝟙 B) 0 (chosenDerivedPush p F) (chosenDerivedPush p (⨁ JF)) →+ DerivedArrowOver g 0 M (chosenDerivedPush p (⨁ JF)) :=
    AddMonoidHom.mk' (fun t => b.comp t g 0) fun x y => DerivedArrowOver.comp_add _ _ _ _ _
  have hσ : σ = ∑ i, (κ i).comp (Pr i) (𝟙 C) 0 := by
    have e1 : σ = f1 (∑ i, biproduct.π JF i ≫ km i) := by
      show DerivedArrowOver.ofD₀ (biproduct.desc km) = DerivedArrowOver.ofD₀ _
      rw [biproduct.desc_eq]
    rw [e1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show DerivedArrowOver.ofD₀ (biproduct.π JF i ≫ km i) = _
    rw [hkm i, DerivedArrowOver.ofD₀_comp]
  have hz : b.comp (chosenDerivedPushMap p σ) g 0 = 0 := by
    have e2 : b.comp (chosenDerivedPushMap p σ) g 0 = f3 (f2 σ) := rfl
    rw [e2, hσ, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    show b.comp (chosenDerivedPushMap p ((κ i).comp (Pr i) (𝟙 C) 0)) g 0 = 0
    rw [PushPullArrowCalculus.chosenDerivedPushMap_comp p (κ i) (Pr i) hF (hJ i), ← ComparisonMapRestriction.assocId, hb i, DerivedArrowOver.zero_comp]
  have hsq := IsPullback.of_hasPullback p g
  have hcart : (pullbackArrow₃ (pullback.fst p g) σ).IsCartesianOfDegree := by
    apply PointwiseCartesianPullback.pbm_isCartesian_of_geometricPoints
    intro y _
    have hw : (y.x ≫ pullback.fst p g) ≫ p = (y.x ≫ pullback.snd p g) ≫ g := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    show (pullbackArrow₃ (y.x ≫ pullback.fst p g) (DerivedArrowOver.ofD₀ (biproduct.desc km))).IsCartesianOfDegree
    rw [PointwiseCartesianPullback.pullbackMap_ofD, DerivedArrowOver.ofD₀_isCartesianOfDegree]
    rcases exists_place_above₆ y.Ω (y.x ≫ pullback.fst p g) _ hw with h0 | ⟨i0, hi0, hj⟩
    · refine PointwiseCartesianPullback.iso_none (derivedEtalePullback Λ (y.x ≫ pullback.fst p g)) JF km (fun j => ?_) h0
      by_cases hjU : (y.x ≫ pullback.fst p g) (closedPoint y.Ω) ∈ U j
      · have hc := ComparisonMapStalk.kap_stalk F (U j) (he j) (hκ j) _ hjU
        rw [hkm j, PointwiseCartesianPullback.pullbackMap_ofD, DerivedArrowOver.ofD₀_isCartesianOfDegree] at hc
        exact h0.of_iso (asIso ((derivedEtalePullback Λ (y.x ≫ pullback.fst p g)).map (km j)))
      · exact ComparisonMapStalk.ext_van F (U j) (he j) _ hjU
    · refine PointwiseCartesianPullback.iso_one (derivedEtalePullback Λ (y.x ≫ pullback.fst p g)) JF km i0
        (fun j hji => ComparisonMapStalk.ext_van F (U j) (he j) _ (hj j hji)) ?_
      have hc := ComparisonMapStalk.kap_stalk F (U i0) (he i0) (hκ i0) _ hi0
      rw [hkm i0, PointwiseCartesianPullback.pullbackMap_ofD, DerivedArrowOver.ofD₀_isCartesianOfDegree] at hc
      exact hc
  have hpc := CartesianBaseChangeMap.proper_base_change_cartesian_arrow hsq hbc σ hF hE hcart
  obtain ⟨b0, hb0⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree g (chosenDerivedPush p F)).bij (𝟙 S') g (Category.id_comp _) 0 0 rfl M).2 b
  have hb0' : b0.comp (DerivedArrowOver.cartesianArrow g (chosenDerivedPush p F)) g 0 = b := hb0
  have h1 : b0.comp ((DerivedArrowOver.cartesianArrow g (chosenDerivedPush p F)).comp (chosenDerivedPushMap p σ) g 0) g 0 = 0 := by
    rw [← ComparisonMapRestriction.assocId2, hb0', hz]
  have h2 : b0 = 0 := by
    apply (hpc.bij (𝟙 S') g (Category.id_comp _) 0 0 rfl M).1
    show b0.comp _ g 0 = (0 : DerivedArrowOver (𝟙 S') 0 M _).comp _ g 0
    rw [h1, DerivedArrowOver.zero_comp]
  rw [← hb0', h2, DerivedArrowOver.zero_comp]

end SplitVanishing
end NearbyCycles
end
end
