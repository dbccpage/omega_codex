import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.CuttingOverValuationRing
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.FiniteMorphismPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.FiniteEtaleTraces
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ProperBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.GenericPointSpecialisation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.BettiComparison.FinitePushforwardStalks
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianBounds
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Statements
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.StalkCriterion
section
open EtaleCohomologyTheory
namespace NearbyCycles
variable {Λ : Type} [CommRing Λ] {l k : ℕ} [hΛ : Coef Λ l k] (p : PieceCalculus Λ)
include hΛ p
theorem opDefP_of : OpDefP Λ l := opDefP p mdA (gcPt (Λ := Λ) mdA) trApi
theorem opDef_of : OpDef Λ l := operator_defined_of_properBaseChange (opDefP_of p)
theorem operator_comp_of_pieceCalculus : OpComp Λ l := opComp p mdA (imgEx l) (gcPt (Λ := Λ) mdA) (opDef_of p) (opZig p mdA trApi)
theorem operator_zero_of_pieceCalculus : OpZero Λ l := opZero p mdA (gcPt (Λ := Λ) mdA) (opDef_of p)
theorem operatorDiagonal_holds₂ : OperatorDiagonal Λ l := operatorDiagonal_of_zigzagOperator p mdA trApi (opDefP_of p) (opZigP p mdA trApi)
theorem operator_generic_of_pieceCalculus : OpGen Λ l := fun O K _ _ _ _ _ hl hL =>
  ⟨opGen1 p mdA trApi (opDefP_of p) O K hl hL, opGen2 p mdA trVal O K hl hL, opGen3 p mdA trVal O K hl hL⟩
end NearbyCycles
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CartesianFactorCancel
variable {Λ : Type} [CommRing Λ]
theorem exists_factor_through_cartesian {X Y W : SmallScheme₂} {p : X ⟶ Y} {A : D Λ X} {B : D Λ Y} {c : DerivedArrowOver p 0 A B} (hc : c.IsCartesianOfDegree) (r : W ⟶ X)
    {p1 : W ⟶ Y} (hr : r ≫ p = p1) {k : ℤ} {A1 : D Λ W} (c1 : DerivedArrowOver p1 k A1 B) :
    ∃ d : DerivedArrowOver r k A1 A, d.comp c p1 k hr (add_zero k) = c1 :=
  (hc.bij r p1 hr k k (add_zero k) A1).2 c1
theorem comp_cartesian_cancel {X Y W : SmallScheme₂} {p : X ⟶ Y} {A : D Λ X} {B : D Λ Y} {c : DerivedArrowOver p 0 A B} (hc : c.IsCartesianOfDegree) {r : W ⟶ X}
    {p1 : W ⟶ Y} (hr : r ≫ p = p1) {k : ℤ} {A1 : D Λ W} {d d' : DerivedArrowOver r k A1 A}
    (e : d.comp c p1 k hr (add_zero k) = d'.comp c p1 k hr (add_zero k)) : d = d' :=
  (hc.bij r p1 hr k k (add_zero k) A1).1 e
theorem vanOn_mono {X : SmallScheme₂} {K : D Λ X} {S T : Set X} (h : VanOn K T) (hs : S ⊆ T) : VanOn K S :=
  fun x hx => h x (hs hx)
theorem res_eq {X Y W Z : SmallScheme₂} {p : X ⟶ Y} {A : D Λ X} {B : D Λ Y} {c : DerivedArrowOver p 0 A B} (hc : c.IsCartesianOfDegree)
    {r : W ⟶ X} {p1 : W ⟶ Y} (hr : r ≫ p = p1) {A1 : D Λ W} (c1 : DerivedArrowOver p1 0 A1 B) {q : Y ⟶ Z} {m : ℤ} {N : D Λ Z}
    {χ χ' : DerivedArrowOver q m B N} {pq : X ⟶ Z} (hpq : p ≫ q = pq) {p1q : W ⟶ Z} (hp1q : p1 ≫ q = p1q)
    (e : c.comp χ pq m hpq (zero_add m) = c.comp χ' pq m hpq (zero_add m)) :
    c1.comp χ p1q m hp1q (zero_add m) = c1.comp χ' p1q m hp1q (zero_add m) := by
  obtain ⟨d, rfl⟩ := exists_factor_through_cartesian hc r hr c1
  rw [DerivedArrowOver.comp_assoc d c χ hr hpq hp1q (add_zero 0) (zero_add m) (zero_add m),
    DerivedArrowOver.comp_assoc d c χ' hr hpq hp1q (add_zero 0) (zero_add m) (zero_add m), e]
end CartesianFactorCancel
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PieceOpenPreimage
open IntegralModel₂ MiddleDegreeVanishing CartesianFactorCancel
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
def Vopen (s' : TruncationPiece Y) (g : Y ⟶ X) (s : TruncationPiece X) : s'.Y.toScheme.Opens := (s'.Y.ι ≫ g) ⁻¹ᵁ s.Y
def vmap (s' : TruncationPiece Y) (g : Y ⟶ X) (s : TruncationPiece X) : (Vopen s' g s).toScheme ⟶ s.Y := (s'.Y.ι ≫ g) ∣_ s.Y
variable {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X}
theorem vmap_comp_inclusion : vmap s' g s ≫ s.Y.ι = ((Vopen s' g s).ι ≫ s'.Y.ι) ≫ g := by
  exact (morphismRestrict_ι _ _).trans (Category.assoc _ _ _).symm
theorem mem_Y (y : s.Y.toScheme) : s.Y.ι y ∈ s.Y := y.2
theorem not_F (y : s.Y.toScheme) : s.Y.ι y ∉ s.F := fun h => Set.disjoint_left.1 s.dj h (mem_Y y)
theorem img_Vopen (x : (Vopen s' g s).toScheme) : g (s'.Y.ι ((Vopen s' g s).ι x)) = s.Y.ι ((vmap s' g s) x) := by
  have := congrArg (fun f => f x) (vmap_comp_inclusion (s' := s') (g := g) (s := s))
  simp only [Scheme.Hom.comp_apply] at this
  exact this.symm
theorem hLe0 (hle : s'.TruncationPieceLeOver g s) : (s'.t.pre ((Vopen s' g s).ι ≫ s'.Y.ι)).ClosedPairMapsTo (vmap s' g s ≫ s.Y.ι) s.t := by
  constructor
  · intro x hx
    have h2 := (hle (s'.Y.ι ((Vopen s' g s).ι x))).2 (mem_Y _) (by rw [img_Vopen]; exact not_F _)
    change ((Vopen s' g s).ι ≫ s'.Y.ι) x ∈ s'.t.T at hx
    change (vmap s' g s ≫ s.Y.ι) x ∈ s.t.T
    rw [Scheme.Hom.comp_apply] at hx; rw [Scheme.Hom.comp_apply, ← img_Vopen]; exact h2.2.1 hx
  · intro x hx
    have h2 := (hle (s'.Y.ι ((Vopen s' g s).ι x))).2 (mem_Y _) (by rw [img_Vopen]; exact not_F _)
    change ((Vopen s' g s).ι ≫ s'.Y.ι) x ∈ s'.t.T' at hx
    change (vmap s' g s ≫ s.Y.ι) x ∈ s.t.T'
    rw [Scheme.Hom.comp_apply] at hx; rw [Scheme.Hom.comp_apply, ← img_Vopen]; exact h2.2.2 hx
theorem off_Vopen (hle : s'.TruncationPieceLeOver g s) (y : s'.Y.toScheme) (hy : y ∉ Set.range (Vopen s' g s).ι) :
    (s'.Y.ι ≫ g) y ∈ s.F := by
  by_contra hF
  apply hy
  rw [Scheme.Hom.comp_apply] at hF
  have h2 := (hle _).2 (mem_Y y) hF
  refine ⟨⟨y, ?_⟩, rfl⟩
  show (s'.Y.ι ≫ g) y ∈ s.Y
  rw [Scheme.Hom.comp_apply]; exact h2.1
end PieceOpenPreimage
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace OpenLocalisationUniqueness
open IntegralModel₂ MiddleDegreeVanishing CartesianFactorCancel PieceOpenPreimage
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
abbrev LocalisationOnOpen (s' : TruncationPiece Y) (g : Y ⟶ X) (s : TruncationPiece X) (K' : D Λ Y) : D Λ (Vopen s' g s) :=
  LocalisedObject (s'.t.pre ((Vopen s' g s).ι ≫ s'.Y.ι)) ((derivedEtalePullback Λ ((Vopen s' g s).ι ≫ s'.Y.ι)).obj K')
theorem exists_localisationOnOpen_arrow (s' : TruncationPiece Y) (g : Y ⟶ X) (s : TruncationPiece X) (K' : D Λ Y) :
    ∃ d : DerivedArrowOver (Vopen s' g s).ι 0 (LocalisationOnOpen s' g s K') (s'.inn K'), d.comp (DerivedArrowOver.cartesianArrow s'.Y.ι (LocalisedObject s'.t K')) ((Vopen s' g s).ι ≫ s'.Y.ι) 0 =
      lo (s' := s'.t.pre ((Vopen s' g s).ι ≫ s'.Y.ι)) (s := s'.t) ⟨subset_rfl, subset_rfl⟩
        (DerivedArrowOver.cartesianArrow ((Vopen s' g s).ι ≫ s'.Y.ι) K') :=
  exists_factor_through_cartesian (DerivedArrowOver.cart_isCartesianOfDegree s'.Y.ι (LocalisedObject s'.t K')) (Vopen s' g s).ι rfl _
def localisationOnOpenIso (s' : TruncationPiece Y) (g : Y ⟶ X) (s : TruncationPiece X) (K' : D Λ Y) : DerivedArrowOver (Vopen s' g s).ι 0 (LocalisationOnOpen s' g s K') (s'.inn K') :=
  (exists_localisationOnOpen_arrow s' g s K').choose
theorem localisationOnOpenIso_spec (s' : TruncationPiece Y) (g : Y ⟶ X) (s : TruncationPiece X) (K' : D Λ Y) :
    (localisationOnOpenIso s' g s K').comp (DerivedArrowOver.cartesianArrow s'.Y.ι (LocalisedObject s'.t K')) ((Vopen s' g s).ι ≫ s'.Y.ι) 0 =
      lo (s' := s'.t.pre ((Vopen s' g s).ι ≫ s'.Y.ι)) (s := s'.t) ⟨subset_rfl, subset_rfl⟩
        (DerivedArrowOver.cartesianArrow ((Vopen s' g s).ι ≫ s'.Y.ι) K') := (exists_localisationOnOpen_arrow s' g s K').choose_spec
theorem isCartesian_localisationOnOpenIso (s' : TruncationPiece Y) (g : Y ⟶ X) (s : TruncationPiece X) (K' : D Λ Y) : (localisationOnOpenIso s' g s K').IsCartesianOfDegree := by
  have h := (localisedArrowFunctoriality_full Λ).2.2.2.1 (g := (Vopen s' g s).ι ≫ s'.Y.ι) s'.t (DerivedArrowOver.cartesianArrow _ K') (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  rw [← localisationOnOpenIso_spec] at h
  exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h (DerivedArrowOver.cart_isCartesianOfDegree _ _)
variable {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X}
theorem exists_arrowOnOpen (hle : s'.TruncationPieceLeOver g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K) :
    ∃ d : DerivedArrowOver (vmap s' g s) m (LocalisationOnOpen s' g s K') (s.inn K), d.comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) (vmap s' g s ≫ s.Y.ι) m =
      lo (hLe0 hle) ((DerivedArrowOver.cartesianArrow ((Vopen s' g s).ι ≫ s'.Y.ι) K').comp φ (vmap s' g s ≫ s.Y.ι) m vmap_comp_inclusion.symm) :=
  exists_factor_through_cartesian (DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (LocalisedObject s.t K)) (vmap s' g s) rfl _
def arrowOnOpen (hle : s'.TruncationPieceLeOver g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K) :
    DerivedArrowOver (vmap s' g s) m (LocalisationOnOpen s' g s K') (s.inn K) := (exists_arrowOnOpen hle φ).choose
theorem arrowOnOpen_spec (hle : s'.TruncationPieceLeOver g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K) :
    (arrowOnOpen hle φ).comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) (vmap s' g s ≫ s.Y.ι) m =
      lo (hLe0 hle) ((DerivedArrowOver.cartesianArrow ((Vopen s' g s).ι ≫ s'.Y.ι) K').comp φ (vmap s' g s ≫ s.Y.ι) m vmap_comp_inclusion.symm) :=
  (exists_arrowOnOpen hle φ).choose_spec
def IsCompatibleOnOpen (hle : s'.TruncationPieceLeOver g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K) (ψ : DerivedArrowOver g m (s'.ob K') (s.ob K)) :
    Prop :=
  ((localisationOnOpenIso s' g s K').comp (s'.res K') ((Vopen s' g s).ι ≫ s'.Y.ι) 0).comp ψ (vmap s' g s ≫ s.Y.ι) m vmap_comp_inclusion.symm =
    (arrowOnOpen hle φ).comp (s.res K) (vmap s' g s ≫ s.Y.ι) m
theorem cond_of (hle : s'.TruncationPieceLeOver g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} {φ : DerivedArrowOver g m K' K} {ψ : DerivedArrowOver g m (s'.ob K') (s.ob K)}
    (H : TruncationPiece.IsLo φ ψ) : IsCompatibleOnOpen hle φ ψ :=
  H (Vopen s' g s).ι (vmap s' g s) vmap_comp_inclusion (hLe0 hle) _ _ (localisationOnOpenIso_spec s' g s K') (arrowOnOpen_spec hle φ)
theorem pullback_piece_vanishes_off_open (A : PieceBoundedness Λ) (hle : s'.TruncationPieceLeOver g s) (K : D Λ X) :
    VanOn ((derivedEtalePullback Λ (s'.Y.ι ≫ g)).obj (s.ob K)) (Set.range (Vopen s' g s).ι)ᶜ :=
  vanOn_mono (VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree _ _) (A.out s K).1) fun y hy => off_Vopen hle y hy
theorem key_eq (_hle : s'.TruncationPieceLeOver g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (ψ : DerivedArrowOver g m (s'.ob K') (s.ob K))
    (β : DerivedArrowOver (𝟙 _) m (s'.inn K') ((derivedEtalePullback Λ (s'.Y.ι ≫ g)).obj (s.ob K)))
    (hβ : β.comp (DerivedArrowOver.cartesianArrow (s'.Y.ι ≫ g) (s.ob K)) (s'.Y.ι ≫ g) m = (s'.res K').comp ψ (s'.Y.ι ≫ g) m)
    (hr : ((Vopen s' g s).ι ≫ 𝟙 _) ≫ s'.Y.ι ≫ g = vmap s' g s ≫ s.Y.ι) :
    ((localisationOnOpenIso s' g s K').comp β ((Vopen s' g s).ι ≫ 𝟙 _) m).comp (DerivedArrowOver.cartesianArrow (s'.Y.ι ≫ g) (s.ob K)) (vmap s' g s ≫ s.Y.ι) m hr =
      ((localisationOnOpenIso s' g s K').comp (s'.res K') ((Vopen s' g s).ι ≫ s'.Y.ι) 0).comp ψ (vmap s' g s ≫ s.Y.ι) m vmap_comp_inclusion.symm := by
  rw [DerivedArrowOver.comp_assoc (localisationOnOpenIso s' g s K') β _ rfl (Category.id_comp _) hr (zero_add m) (add_zero m) (add_zero m), hβ,
    DerivedArrowOver.comp_assoc (localisationOnOpenIso s' g s K') (s'.res K') ψ rfl rfl vmap_comp_inclusion.symm (add_zero 0) (zero_add m) (zero_add m)]
theorem uniq (A : PieceBoundedness Λ) (hle : s'.TruncationPieceLeOver g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (hK' : Bdd K') {φ : DerivedArrowOver g m K' K}
    {ψ₁ ψ₂ : DerivedArrowOver g m (s'.ob K') (s.ob K)} (h₁ : IsCompatibleOnOpen hle φ ψ₁) (h₂ : IsCompatibleOnOpen hle φ ψ₂) : ψ₁ = ψ₂ := by
  apply (A.adj s' g m (s.ob K) hK' (vanOn_mono (VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree g _) (A.out s K).1)
    fun y hy => (hle y).1 hy)).1
  show (s'.res K').comp ψ₁ (s'.Y.ι ≫ g) m = (s'.res K').comp ψ₂ (s'.Y.ι ≫ g) m
  obtain ⟨β₁, hβ₁⟩ := exists_factor_through_cartesian (DerivedArrowOver.cart_isCartesianOfDegree (s'.Y.ι ≫ g) (s.ob K)) (𝟙 _) (Category.id_comp _)
    ((s'.res K').comp ψ₁ (s'.Y.ι ≫ g) m)
  obtain ⟨β₂, hβ₂⟩ := exists_factor_through_cartesian (DerivedArrowOver.cart_isCartesianOfDegree (s'.Y.ι ≫ g) (s.ob K)) (𝟙 _) (Category.id_comp _)
    ((s'.res K').comp ψ₂ (s'.Y.ι ≫ g) m)
  suffices hb : β₁ = β₂ by rw [← hβ₁, ← hβ₂, hb]
  have hr : ((Vopen s' g s).ι ≫ 𝟙 _) ≫ s'.Y.ι ≫ g = vmap s' g s ≫ s.Y.ι := by
    rw [vmap_comp_inclusion, Category.comp_id, Category.assoc]
  have e : (localisationOnOpenIso s' g s K').comp β₁ ((Vopen s' g s).ι ≫ 𝟙 _) m = (localisationOnOpenIso s' g s K').comp β₂ ((Vopen s' g s).ι ≫ 𝟙 _) m :=
    comp_cartesian_cancel (DerivedArrowOver.cart_isCartesianOfDegree (s'.Y.ι ≫ g) (s.ob K)) hr (by rw [key_eq hle ψ₁ β₁ hβ₁ hr, key_eq hle ψ₂ β₂ hβ₂ hr, h₁, h₂])
  have hx : (DerivedArrowOver.cartesianArrow (Vopen s' g s).ι ((derivedEtalePullback Λ (s'.Y.ι ≫ g)).obj (s.ob K))).IsExt0 :=
    ⟨DerivedArrowOver.cart_isCartesianOfDegree _ _, pullback_piece_vanishes_off_open A hle K⟩
  obtain ⟨b, hb⟩ := exists_factor_through_cartesian (DerivedArrowOver.cart_isCartesianOfDegree (Vopen s' g s).ι ((derivedEtalePullback Λ (s'.Y.ι ≫ g)).obj (s.ob K))) (𝟙 _)
    (show 𝟙 _ ≫ (Vopen s' g s).ι = (Vopen s' g s).ι ≫ 𝟙 _ by simp) ((localisationOnOpenIso s' g s K').comp β₁ ((Vopen s' g s).ι ≫ 𝟙 _) m)
  obtain ⟨α, -, hu⟩ := DerivedArrowOver.IsExt0.bij hx (IsPullback.id_horiz (Vopen s' g s).ι).flip (localisationOnOpenIso s' g s K') (isCartesian_localisationOnOpenIso s' g s K') m b
  rw [hu β₁ hb.symm, hu β₂ (e.symm.trans hb.symm)]
end OpenLocalisationUniqueness
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LocalisedArrowCharacterisation
open IntegralModel₂ MiddleDegreeVanishing CartesianFactorCancel PieceOpenPreimage OpenLocalisationUniqueness
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem lo_comp1 {X Y Z : SmallScheme₂} {s'' : ClosedPair Z} {s' : ClosedPair Y} {s : ClosedPair X} {g : Z ⟶ Y} {g' : Y ⟶ X} (gg : Z ⟶ X)
    (hg : g ≫ g' = gg) (h : s''.ClosedPairMapsTo g s') (h' : s'.ClosedPairMapsTo g' s) (h'' : s''.ClosedPairMapsTo gg s) {m m' : ℤ}
    {K'' : D Λ Z} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K'' K') (ψ : DerivedArrowOver g' m' K' K) :
    (lo h φ).comp (lo h' ψ) gg (m + m') = lo h'' (φ.comp ψ gg (m + m')) := by
  obtain ⟨h1, -⟩ := localisedArrowFunctoriality_full Λ
  exact h1 gg hg h h' h'' φ ψ
theorem lo_comp {X Y Z : SmallScheme₂} {s'' : ClosedPair Z} {s' : ClosedPair Y} {s : ClosedPair X} {g : Z ⟶ Y} {g' : Y ⟶ X} (gg : Z ⟶ X)
    (hg : g ≫ g' = gg) (h : s''.ClosedPairMapsTo g s') (h' : s'.ClosedPairMapsTo g' s) (h'' : s''.ClosedPairMapsTo gg s) {m m' n : ℤ} (hn : m + m' = n)
    {K'' : D Λ Z} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K'' K') (ψ : DerivedArrowOver g' m' K' K) :
    (lo h φ).comp (lo h' ψ) gg n hg hn = lo h'' (φ.comp ψ gg n hg hn) := by
  subst hn; exact lo_comp1 gg hg h h' h'' φ ψ
variable {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X}
theorem grow (hle : s'.TruncationPieceLeOver g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} {Ψ : DerivedArrowOver g m K' K} {ψ : DerivedArrowOver g m (s'.ob K') (s.ob K)}
    (hP : IsCompatibleOnOpen hle Ψ ψ) {V : SmallScheme₂} (w : V ⟶ Vopen s' g s) (v' : V ⟶ s'.Y) (hw : w ≫ (Vopen s' g s).ι = v') (v : V ⟶ s.Y)
    (hv : w ≫ vmap s' g s = v) (p : V ⟶ Y) (hp : v' ≫ s'.Y.ι = p) (hwp : w ≫ (Vopen s' g s).ι ≫ s'.Y.ι = p)
    (hpg : p ≫ g = v ≫ s.Y.ι) {u : ClosedPair V} {k n : ℤ} (hn : k + m = n) {M' : D Λ V}
    (β : DerivedArrowOver w k M' ((derivedEtalePullback Λ ((Vopen s' g s).ι ≫ s'.Y.ι)).obj K'))
    (hu : u.ClosedPairMapsTo w (s'.t.pre ((Vopen s' g s).ι ≫ s'.Y.ι))) (hu2 : u.ClosedPairMapsTo (v ≫ s.Y.ι) s.t)
    (A : DerivedArrowOver v n (LocalisedObject u M') (s.inn K))
    (hA : A.comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) (v ≫ s.Y.ι) n rfl (add_zero n) =
      lo hu2 ((β.comp (DerivedArrowOver.cartesianArrow ((Vopen s' g s).ι ≫ s'.Y.ι) K') p k hwp (add_zero k)).comp Ψ (v ≫ s.Y.ι) n hpg hn)) :
    (((lo hu β).comp (localisationOnOpenIso s' g s K') v' k hw (add_zero k)).comp (s'.res K') p k hp (add_zero k)).comp ψ
      (v ≫ s.Y.ι) n hpg hn = A.comp (s.res K) (v ≫ s.Y.ι) n rfl (add_zero n) := by
  have hv2 : w ≫ vmap s' g s ≫ s.Y.ι = v ≫ s.Y.ι := by rw [← Category.assoc, hv]
  rw [DerivedArrowOver.comp_assoc (lo hu β) (localisationOnOpenIso s' g s K') (s'.res K') hw rfl hp (add_zero k) (add_zero 0) (add_zero k),
    DerivedArrowOver.comp_assoc (lo hu β) _ ψ hwp vmap_comp_inclusion.symm hpg (add_zero k) (zero_add m) hn, hP,
    ← DerivedArrowOver.comp_assoc (lo hu β) (arrowOnOpen hle Ψ) (s.res K) hv rfl rfl hn (add_zero m) (add_zero n)]
  have hA' : (lo hu β).comp (arrowOnOpen hle Ψ) v n hv hn = A := by
    apply comp_cartesian_cancel (DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (LocalisedObject s.t K)) (rfl : v ≫ s.Y.ι = v ≫ s.Y.ι)
    refine (DerivedArrowOver.comp_assoc (lo hu β) (arrowOnOpen hle Ψ) (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) hv rfl rfl hn (add_zero m)
      (add_zero n)).trans ?_
    rw [arrowOnOpen_spec, lo_comp (v ≫ s.Y.ι) hv2 hu (hLe0 hle) hu2 hn]
    refine Eq.trans ?_ hA.symm
    rw [DerivedArrowOver.comp_assoc β _ Ψ hwp vmap_comp_inclusion.symm hpg (add_zero k) (zero_add m) hn]
  rw [hA']
theorem isLo_of_cond (hle : s'.TruncationPieceLeOver g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} {Ψ : DerivedArrowOver g m K' K}
    {ψ : DerivedArrowOver g m (s'.ob K') (s.ob K)} (hP : IsCompatibleOnOpen hle Ψ ψ) : TruncationPiece.IsLo Ψ ψ := by
  intro V v' v _ hv h a' a E' E
  have hr : Set.range v' ⊆ Set.range (Vopen s' g s).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show (s'.Y.ι ≫ g) (v' x) ∈ s.Y
    have := congrArg (fun f => f x) hv
    simp only [Scheme.Hom.comp_apply] at this
    rw [Scheme.Hom.comp_apply, ← this]; exact mem_Y _
  obtain ⟨w, hw⟩ : ∃ w, w ≫ (Vopen s' g s).ι = v' := ⟨_, IsOpenImmersion.lift_fac _ _ hr⟩
  have hwv : w ≫ vmap s' g s = v := by
    rw [← cancel_mono s.Y.ι, Category.assoc, vmap_comp_inclusion, hv, ← hw]; simp only [Category.assoc]
  have hwp : w ≫ (Vopen s' g s).ι ≫ s'.Y.ι = v' ≫ s'.Y.ι := by rw [← Category.assoc, hw]
  have e : ∀ x, ((Vopen s' g s).ι ≫ s'.Y.ι) (w x) = (v' ≫ s'.Y.ι) x := fun x => by
    rw [← Scheme.Hom.comp_apply, hwp]
  have hu : (s'.t.pre (v' ≫ s'.Y.ι)).ClosedPairMapsTo w (s'.t.pre ((Vopen s' g s).ι ≫ s'.Y.ι)) :=
    ⟨fun x hx => by show _ ∈ s'.t.T; rw [e]; exact hx, fun x hx => by show _ ∈ s'.t.T'; rw [e]; exact hx⟩
  have hpg : (v' ≫ s'.Y.ι) ≫ g = v ≫ s.Y.ι := hv.symm
  have ha' : a' = (lo hu (DerivedArrowOver.tr K' w _ _ hwp)).comp (localisationOnOpenIso s' g s K') v' 0 hw := by
    apply comp_cartesian_cancel (DerivedArrowOver.cart_isCartesianOfDegree s'.Y.ι (LocalisedObject s'.t K')) (rfl : v' ≫ s'.Y.ι = v' ≫ s'.Y.ι)
    refine E'.trans (Eq.trans ?_ (DerivedArrowOver.comp_assoc _ (localisationOnOpenIso s' g s K') (DerivedArrowOver.cartesianArrow s'.Y.ι (LocalisedObject s'.t K')) hw rfl rfl
      (add_zero 0) (add_zero 0) (add_zero 0)).symm)
    rw [localisationOnOpenIso_spec, lo_comp (v' ≫ s'.Y.ι) hwp hu ⟨subset_rfl, subset_rfl⟩ ⟨subset_rfl, subset_rfl⟩ (add_zero 0), DerivedArrowOver.tr_comp_cart_eq_cart]
  subst ha'
  exact grow hle hP w v' hw v hwv (v' ≫ s'.Y.ι) rfl hwp hpg (zero_add m) (DerivedArrowOver.tr K' w _ _ hwp) hu h a
    (by rw [DerivedArrowOver.tr_comp_cart_eq_cart]; exact E)
theorem exists_cond (A : PieceBoundedness Λ) (hle : s'.TruncationPieceLeOver g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (hK' : Bdd K') (Ψ : DerivedArrowOver g m K' K) :
    ∃ ψ, IsCompatibleOnOpen hle Ψ ψ := by
  have hr : ((Vopen s' g s).ι ≫ 𝟙 _) ≫ s'.Y.ι ≫ g = vmap s' g s ≫ s.Y.ι := by
    rw [vmap_comp_inclusion, Category.comp_id, Category.assoc]
  obtain ⟨γ, hγ⟩ := exists_factor_through_cartesian (DerivedArrowOver.cart_isCartesianOfDegree (s'.Y.ι ≫ g) (s.ob K)) ((Vopen s' g s).ι ≫ 𝟙 _) hr
    ((arrowOnOpen hle Ψ).comp (s.res K) (vmap s' g s ≫ s.Y.ι) m)
  obtain ⟨b, hb⟩ := exists_factor_through_cartesian (DerivedArrowOver.cart_isCartesianOfDegree (Vopen s' g s).ι ((derivedEtalePullback Λ (s'.Y.ι ≫ g)).obj (s.ob K))) (𝟙 _)
    (show 𝟙 _ ≫ (Vopen s' g s).ι = (Vopen s' g s).ι ≫ 𝟙 _ by simp) γ
  obtain ⟨α, hα, -⟩ := DerivedArrowOver.IsExt0.bij ⟨DerivedArrowOver.cart_isCartesianOfDegree _ _, pullback_piece_vanishes_off_open A hle K⟩ (IsPullback.id_horiz (Vopen s' g s).ι).flip
    (localisationOnOpenIso s' g s K') (isCartesian_localisationOnOpenIso s' g s K') m b
  obtain ⟨ψ, hψ⟩ := (A.adj s' g m (s.ob K) hK' (vanOn_mono (VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree g _) (A.out s K).1)
    fun y hy => (hle y).1 hy)).2 (α.comp (DerivedArrowOver.cartesianArrow (s'.Y.ι ≫ g) (s.ob K)) (s'.Y.ι ≫ g) m)
  refine ⟨ψ, ?_⟩
  unfold IsCompatibleOnOpen
  rw [← key_eq hle ψ α hψ.symm hr, hα, hb, hγ]
theorem ex_isLo (A : PieceBoundedness Λ) (hle : s'.TruncationPieceLeOver g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (hK' : Bdd K') (Ψ : DerivedArrowOver g m K' K) :
    ∃ ψ : DerivedArrowOver g m (s'.ob K') (s.ob K), TruncationPiece.IsLo Ψ ψ :=
  let ⟨ψ, h⟩ := exists_cond A hle hK' Ψ; ⟨ψ, isLo_of_cond hle h⟩
theorem lo_isLo (A : PieceBoundedness Λ) (hle : s'.TruncationPieceLeOver g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (hK' : Bdd K') (Ψ : DerivedArrowOver g m K' K) :
    TruncationPiece.IsLo Ψ (TruncationPiece.lo s' s Ψ) :=
  Classical.epsilon_spec (ex_isLo A hle hK' Ψ)
theorem cond_lo (A : PieceBoundedness Λ) (hle : s'.TruncationPieceLeOver g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (hK' : Bdd K') (Ψ : DerivedArrowOver g m K' K) :
    IsCompatibleOnOpen hle Ψ (TruncationPiece.lo s' s Ψ) := cond_of hle (lo_isLo A hle hK' Ψ)
theorem eq_lo (A : PieceBoundedness Λ) (hle : s'.TruncationPieceLeOver g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (hK' : Bdd K') {Ψ : DerivedArrowOver g m K' K}
    {ψ : DerivedArrowOver g m (s'.ob K') (s.ob K)} (hP : IsCompatibleOnOpen hle Ψ ψ) : ψ = TruncationPiece.lo s' s Ψ :=
  uniq A hle hK' hP (cond_lo A hle hK' Ψ)
theorem isLo_iff (A : PieceBoundedness Λ) (hle : s'.TruncationPieceLeOver g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (hK' : Bdd K') (Ψ : DerivedArrowOver g m K' K)
    (ψ : DerivedArrowOver g m (s'.ob K') (s.ob K)) : TruncationPiece.IsLo Ψ ψ ↔ ψ = TruncationPiece.lo s' s Ψ :=
  ⟨fun h => eq_lo A hle hK' (cond_of hle h), fun h => h ▸ lo_isLo A hle hK' Ψ⟩
end LocalisedArrowCharacterisation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LocalisedArrowLinear
open IntegralModel₂ MiddleDegreeVanishing CartesianFactorCancel PieceOpenPreimage OpenLocalisationUniqueness LocalisedArrowCharacterisation
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem le_refl' (s : TruncationPiece X) : s.TruncationPieceLeOver (𝟙 X) s := fun _ => ⟨id, fun hy _ => ⟨hy, id, id⟩⟩
theorem lo_id (A : PieceBoundedness Λ) (s : TruncationPiece X) {K : D Λ X} (hK : Bdd K) : TruncationPiece.lo s s (DerivedArrowOver.id K) = DerivedArrowOver.id _ := by
  refine ((isLo_iff A (le_refl' s) hK (DerivedArrowOver.id K) (DerivedArrowOver.id _)).1 ?_).symm
  intro V v' v _ hv h a' a E' E
  have e : v = v' := (cancel_mono s.Y.ι).1 (hv.trans (Category.comp_id _))
  subst e
  rw [DerivedArrowOver.comp_id]
  have ea : a' = a := by
    apply comp_cartesian_cancel (DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (LocalisedObject s.t K)) (rfl : v ≫ s.Y.ι = v ≫ s.Y.ι)
    refine E'.trans (Eq.trans ?_ E.symm)
    rw [DerivedArrowOver.comp_id]
  rw [ea]
variable {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X}
theorem arrowOnOpen_unique (hle : s'.TruncationPieceLeOver g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K)
    (d : DerivedArrowOver (vmap s' g s) m (LocalisationOnOpen s' g s K') (s.inn K))
    (hd : d.comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) (vmap s' g s ≫ s.Y.ι) m =
      lo (hLe0 hle) ((DerivedArrowOver.cartesianArrow ((Vopen s' g s).ι ≫ s'.Y.ι) K').comp φ (vmap s' g s ≫ s.Y.ι) m vmap_comp_inclusion.symm)) :
    arrowOnOpen hle φ = d :=
  comp_cartesian_cancel (DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (LocalisedObject s.t K)) rfl ((arrowOnOpen_spec hle φ).trans hd.symm)
theorem arrowOnOpen_smul_add_smul (hle : s'.TruncationPieceLeOver g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (a b : Λ) (φ ψ : DerivedArrowOver g m K' K) :
    arrowOnOpen hle (a • φ + b • ψ) = a • arrowOnOpen hle φ + b • arrowOnOpen hle ψ := by
  apply arrowOnOpen_unique
  have e1 := (DerivedArrowOver.smul_comp a (arrowOnOpen hle φ) (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) (rfl : vmap s' g s ≫ s.Y.ι = _) (add_zero m)).trans
    (congrArg (a • ·) (arrowOnOpen_spec hle φ))
  have e2 := (DerivedArrowOver.smul_comp b (arrowOnOpen hle ψ) (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) (rfl : vmap s' g s ≫ s.Y.ι = _) (add_zero m)).trans
    (congrArg (b • ·) (arrowOnOpen_spec hle ψ))
  refine ((DerivedArrowOver.add_comp _ _ (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) rfl (add_zero m)).trans (congrArg₂ (· + ·) e1 e2)).trans ?_
  rw [DerivedArrowOver.comp_add, DerivedArrowOver.comp_smul, DerivedArrowOver.comp_smul]
  exact ((localisedArrowFunctoriality_full Λ).2.2.1 (hLe0 hle) a b _ _).symm
theorem lo_lin (A : PieceBoundedness Λ) (hle : s'.TruncationPieceLeOver g s) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (hK' : Bdd K') (a b : Λ)
    (φ ψ : DerivedArrowOver g m K' K) : TruncationPiece.lo s' s (a • φ + b • ψ) = a • TruncationPiece.lo s' s φ + b • TruncationPiece.lo s' s ψ := by
  refine (eq_lo A hle hK' ?_).symm
  unfold IsCompatibleOnOpen
  rw [DerivedArrowOver.comp_add, DerivedArrowOver.comp_smul, DerivedArrowOver.comp_smul, cond_lo A hle hK' φ, cond_lo A hle hK' ψ, arrowOnOpen_smul_add_smul, DerivedArrowOver.add_comp, DerivedArrowOver.smul_comp,
    DerivedArrowOver.smul_comp]
end LocalisedArrowLinear
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LocalisedArrowMiddlePiece
open IntegralModel₂ MiddleDegreeVanishing CartesianFactorCancel PieceOpenPreimage OpenLocalisationUniqueness LocalisedArrowCharacterisation
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂} {s'' : TruncationPiece Z} {s' : TruncationPiece Y} {s : TruncationPiece X} {g : Z ⟶ Y} {g' : Y ⟶ X}
theorem mid_pts (h1 : s''.TruncationPieceLeOver g s') (h2 : s'.TruncationPieceLeOver g' s) (x : (Vopen s'' (g ≫ g') s).toScheme) :
    g (s''.Y.ι ((Vopen s'' (g ≫ g') s).ι x)) ∈ s'.Y ∧
      (s''.Y.ι ((Vopen s'' (g ≫ g') s).ι x) ∈ s''.t.T → g (s''.Y.ι ((Vopen s'' (g ≫ g') s).ι x)) ∈ s'.t.T) ∧
      (s''.Y.ι ((Vopen s'' (g ≫ g') s).ι x) ∈ s''.t.T' → g (s''.Y.ι ((Vopen s'' (g ≫ g') s).ι x)) ∈ s'.t.T') ∧
      g' (g (s''.Y.ι ((Vopen s'' (g ≫ g') s).ι x))) ∈ s.Y := by
  have hA : g' (g (s''.Y.ι ((Vopen s'' (g ≫ g') s).ι x))) ∈ s.Y := by
    rw [← Scheme.Hom.comp_apply g g', img_Vopen]; exact mem_Y _
  have hB : g (s''.Y.ι ((Vopen s'' (g ≫ g') s).ι x)) ∉ s'.F := fun hF =>
    Set.disjoint_left.1 s.dj ((h2 _).1 hF) hA
  exact ⟨((h1 _).2 (mem_Y _) hB).1, ((h1 _).2 (mem_Y _) hB).2.1, ((h1 _).2 (mem_Y _) hB).2.2, hA⟩
theorem lo_comp' (A : PieceBoundedness Λ) (gg : Z ⟶ X) (hg : g ≫ g' = gg) {m m' n : ℤ} (hn : m + m' = n) {K'' : D Λ Z}
    {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K'' K') (ψ : DerivedArrowOver g' m' K' K) (h1 : s''.TruncationPieceLeOver g s') (h2 : s'.TruncationPieceLeOver g' s)
    (hK'' : Bdd K'') (hK' : Bdd K') :
    (TruncationPiece.lo s'' s' φ).comp (TruncationPiece.lo s' s ψ) gg n hg hn = TruncationPiece.lo s'' s (φ.comp ψ gg n hg hn) := by
  subst hg
  have hle : s''.TruncationPieceLeOver (g ≫ g') s := A.le_comp h1 h2
  obtain ⟨vm, hvm⟩ : ∃ vm, vm ≫ s'.Y.ι = (Vopen s'' (g ≫ g') s).ι ≫ s''.Y.ι ≫ g := by
    refine ⟨_, IsOpenImmersion.lift_fac _ _ ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact (mid_pts h1 h2 x).1
  have ev : ∀ x, s'.Y.ι (vm x) = g (s''.Y.ι ((Vopen s'' (g ≫ g') s).ι x)) := fun x => by
    rw [← Scheme.Hom.comp_apply, hvm, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  obtain ⟨w, hw⟩ : ∃ w, w ≫ (Vopen s' g' s).ι = vm := by
    refine ⟨_, IsOpenImmersion.lift_fac _ _ ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show (s'.Y.ι ≫ g') (vm x) ∈ s.Y
    rw [Scheme.Hom.comp_apply, ev]
    exact (mid_pts h1 h2 x).2.2.2
  have hvw : w ≫ vmap s' g' s = vmap s'' (g ≫ g') s := by
    rw [← cancel_mono s.Y.ι, Category.assoc, vmap_comp_inclusion, vmap_comp_inclusion]
    simp only [Category.assoc]
    rw [← Category.assoc w, hw, ← Category.assoc vm, hvm]
    simp only [Category.assoc]
  have hr : w ≫ (Vopen s' g' s).ι ≫ s'.Y.ι = vm ≫ s'.Y.ι := by rw [← Category.assoc, hw]
  have hvq : ((Vopen s'' (g ≫ g') s).ι ≫ s''.Y.ι) ≫ g = vm ≫ s'.Y.ι := by rw [hvm, Category.assoc]
  have hpg : (vm ≫ s'.Y.ι) ≫ g' = vmap s'' (g ≫ g') s ≫ s.Y.ι := by
    rw [vmap_comp_inclusion, hvm]; simp only [Category.assoc]
  have ew : ∀ x, ((Vopen s' g' s).ι ≫ s'.Y.ι) (w x) = g (s''.Y.ι ((Vopen s'' (g ≫ g') s).ι x)) := fun x => by
    rw [← Scheme.Hom.comp_apply, hr, Scheme.Hom.comp_apply, ev]
  have hu : (s''.t.pre ((Vopen s'' (g ≫ g') s).ι ≫ s''.Y.ι)).ClosedPairMapsTo w (s'.t.pre ((Vopen s' g' s).ι ≫ s'.Y.ι)) :=
    ⟨fun x hx => by show _ ∈ s'.t.T; rw [ew]; exact (mid_pts h1 h2 x).2.1 (by rw [← Scheme.Hom.comp_apply]; exact hx),
      fun x hx => by show _ ∈ s'.t.T'; rw [ew]; exact (mid_pts h1 h2 x).2.2.1 (by rw [← Scheme.Hom.comp_apply]; exact hx)⟩
  have hmid : (s''.t.pre ((Vopen s'' (g ≫ g') s).ι ≫ s''.Y.ι)).ClosedPairMapsTo (vm ≫ s'.Y.ι) s'.t :=
    ⟨fun x hx => by show _ ∈ s'.t.T; rw [Scheme.Hom.comp_apply, ev]; exact (mid_pts h1 h2 x).2.1 (by rw [← Scheme.Hom.comp_apply]; exact hx),
      fun x hx => by show _ ∈ s'.t.T'; rw [Scheme.Hom.comp_apply, ev]; exact (mid_pts h1 h2 x).2.2.1 (by rw [← Scheme.Hom.comp_apply]; exact hx)⟩
  obtain ⟨β, hβ⟩ := exists_factor_through_cartesian (DerivedArrowOver.cart_isCartesianOfDegree ((Vopen s' g' s).ι ≫ s'.Y.ι) K') w hr
    ((DerivedArrowOver.cartesianArrow ((Vopen s'' (g ≫ g') s).ι ≫ s''.Y.ι) K'').comp φ (vm ≫ s'.Y.ι) m hvq (zero_add m))
  have hE : ((lo hu β).comp (localisationOnOpenIso s' g' s K') vm m hw (add_zero m)).comp (DerivedArrowOver.cartesianArrow s'.Y.ι (LocalisedObject s'.t K'))
      (vm ≫ s'.Y.ι) m rfl (add_zero m) =
      lo hmid ((DerivedArrowOver.cartesianArrow ((Vopen s'' (g ≫ g') s).ι ≫ s''.Y.ι) K'').comp φ (vm ≫ s'.Y.ι) m hvq (zero_add m)) := by
    refine (DerivedArrowOver.comp_assoc (lo hu β) (localisationOnOpenIso s' g' s K') (DerivedArrowOver.cartesianArrow s'.Y.ι (LocalisedObject s'.t K')) hw rfl rfl (add_zero m)
      (add_zero 0) (add_zero m)).trans ?_
    rw [localisationOnOpenIso_spec, lo_comp (vm ≫ s'.Y.ι) hr hu ⟨subset_rfl, subset_rfl⟩ hmid (add_zero m), hβ]
  have hφ := lo_isLo A h1 hK'' φ (Vopen s'' (g ≫ g') s).ι vm hvq.symm hmid (localisationOnOpenIso s'' (g ≫ g') s K'') _
    (localisationOnOpenIso_spec s'' (g ≫ g') s K'') hE
  have hψ := grow h2 (cond_lo A h2 hK' ψ) w vm hw (vmap s'' (g ≫ g') s) hvw (vm ≫ s'.Y.ι) rfl hr hpg hn β hu (hLe0 hle)
    (arrowOnOpen hle (φ.comp ψ (g ≫ g') n rfl hn)) (by
      rw [arrowOnOpen_spec, hβ, DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow ((Vopen s'' (g ≫ g') s).ι ≫ s''.Y.ι) K'') φ ψ hvq rfl hpg (zero_add m)
        hn hn])
  refine (eq_lo A hle hK'' ?_)
  unfold IsCompatibleOnOpen
  rw [← DerivedArrowOver.comp_assoc ((localisationOnOpenIso s'' (g ≫ g') s K'').comp (s''.res K'') _ 0) (TruncationPiece.lo s'' s' φ) (TruncationPiece.lo s' s ψ) hvq rfl hpg
    (zero_add m) hn hn, hφ]
  exact hψ
end LocalisedArrowMiddlePiece
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LocalisedArrowZero
open IntegralModel₂ MiddleDegreeVanishing CartesianFactorCancel PieceOpenPreimage OpenLocalisationUniqueness LocalisedArrowCharacterisation LocalisedArrowLinear
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem cutObject_vanishes_on_compl {Z : SmallScheme₂} (u : ClosedPair Z) (M : D Λ Z) : VanOn (LocalisedObject u M) u.Tᶜ := fun x hx => by
  by_cases h : x.pt ∈ u.T'
  · exact (lc u M).hι.1 x h
  · exact cpt_isZero_of_isCartesianOfDegree ((lc u M).hι.2 x h) ((lc u M).hρ.1 x hx)
theorem lo_zero {Z : SmallScheme₂} {u : ClosedPair Z} {gg : Z ⟶ X} {t : ClosedPair X} (h : u.ClosedPairMapsTo gg t) {m : ℤ} {M : D Λ Z} {N : D Λ X} :
    lo h (0 : DerivedArrowOver gg m M N) = 0 := by
  have := (localisedArrowFunctoriality_full Λ).2.2.1 h 0 0 (0 : DerivedArrowOver gg m M N) 0
  simpa using this
theorem lo_eq_zero {Z W : SmallScheme₂} {u : ClosedPair Z} {gg : Z ⟶ X} {t : ClosedPair X} (h : u.ClosedPairMapsTo gg t) {m : ℤ} {M : D Λ Z}
    {N : D Λ X} (x : DerivedArrowOver gg m M N) (ω : W ⟶ Z) [IsOpenImmersion ω] (hT : u.T ⊆ Set.range ω)
    (hx : (DerivedArrowOver.cartesianArrow ω M).comp x (ω ≫ gg) m rfl (zero_add m) = 0) : lo h x = 0 := by
  have hω : (u.pre ω).ClosedPairMapsTo ω u := ⟨subset_rfl, subset_rfl⟩
  have hc : (lo hω (DerivedArrowOver.cartesianArrow ω M)).IsCartesianOfDegree := (localisedArrowFunctoriality_full Λ).2.2.2.1 u (DerivedArrowOver.cartesianArrow ω M) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h' : (u.pre ω).ClosedPairMapsTo (ω ≫ gg) t := ⟨fun y hy => h.1 hy, fun y hy => h.2 hy⟩
  have e1 : (lo hω (DerivedArrowOver.cartesianArrow ω M)).comp (lo h x) (ω ≫ gg) m rfl (zero_add m) =
      (lo hω (DerivedArrowOver.cartesianArrow ω M)).comp 0 (ω ≫ gg) m rfl (zero_add m) := by
    rw [LocalisedArrowCharacterisation.lo_comp (ω ≫ gg) rfl hω h h' (zero_add m), hx, DerivedArrowOver.comp_zero, lo_zero]
  obtain ⟨Zc, i, _, hi⟩ := res_exists_closed u.cT
  have hpush : (DerivedArrowOver.cartesianArrow i (LocalisedObject u M)).IsPush :=
    (DerivedArrowOver.cart_isCartesianOfDegree i _).isPush_closed (by rw [hi]; exact cutObject_vanishes_on_compl u M)
  have hr : Set.range i ⊆ Set.range ω := by rw [hi]; exact hT
  obtain ⟨i', hi'⟩ : ∃ i', i' ≫ ω = i := ⟨_, IsOpenImmersion.lift_fac _ _ hr⟩
  have e2 := res_eq hc hi' (DerivedArrowOver.cartesianArrow i (LocalisedObject u M)) rfl (rfl : i ≫ gg = i ≫ gg) e1
  exact (hpush.bij gg (i ≫ gg) rfl m m (zero_add m) (LocalisedObject t N)).1 e2
variable {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X}
theorem lo_zero' (A : PieceBoundedness Λ) {V : SmallScheme₂} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K) (v : V ⟶ Y)
    [IsOpenImmersion v] (hle : s'.TruncationPieceLeOver g s) (hK' : Bdd K') (hT : (s'.Y : Set Y) ∩ s'.t.T ⊆ Set.range v)
    (hz : (DerivedArrowOver.cartesianArrow v K').comp φ (v ≫ g) m = 0) : TruncationPiece.lo s' s φ = 0 := by
  let W : (Vopen s' g s).toScheme.Opens := ((Vopen s' g s).ι ≫ s'.Y.ι) ⁻¹ᵁ v.opensRange
  have hTW : (s'.t.pre ((Vopen s' g s).ι ≫ s'.Y.ι)).T ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    intro x hx
    show ((Vopen s' g s).ι ≫ s'.Y.ι) x ∈ Set.range v
    exact hT ⟨by rw [Scheme.Hom.comp_apply]; exact mem_Y _, hx⟩
  obtain ⟨r, hr⟩ : ∃ r, r ≫ v = W.ι ≫ (Vopen s' g s).ι ≫ s'.Y.ι := by
    refine ⟨_, IsOpenImmersion.lift_fac _ _ ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact x.2
  have hp1q : (W.ι ≫ (Vopen s' g s).ι ≫ s'.Y.ι) ≫ g = W.ι ≫ vmap s' g s ≫ s.Y.ι := by
    rw [vmap_comp_inclusion]; simp only [Category.assoc]
  have e := res_eq (DerivedArrowOver.cart_isCartesianOfDegree v K') hr ((DerivedArrowOver.cartesianArrow W.ι ((derivedEtalePullback Λ ((Vopen s' g s).ι ≫ s'.Y.ι)).obj K')).comp
    (DerivedArrowOver.cartesianArrow ((Vopen s' g s).ι ≫ s'.Y.ι) K') (W.ι ≫ (Vopen s' g s).ι ≫ s'.Y.ι) 0) (rfl : v ≫ g = v ≫ g) hp1q
    (χ := φ) (χ' := 0) (by rw [hz, DerivedArrowOver.comp_zero])
  rw [DerivedArrowOver.comp_zero] at e
  have hx : (DerivedArrowOver.cartesianArrow W.ι ((derivedEtalePullback Λ ((Vopen s' g s).ι ≫ s'.Y.ι)).obj K')).comp
      ((DerivedArrowOver.cartesianArrow ((Vopen s' g s).ι ≫ s'.Y.ι) K').comp φ (vmap s' g s ≫ s.Y.ι) m vmap_comp_inclusion.symm)
      (W.ι ≫ vmap s' g s ≫ s.Y.ι) m rfl (zero_add m) = 0 := by
    rw [← DerivedArrowOver.comp_assoc _ _ φ rfl vmap_comp_inclusion.symm hp1q (add_zero 0) (zero_add m) (zero_add m)]
    exact e
  have ha : arrowOnOpen hle φ = 0 := by
    apply arrowOnOpen_unique
    refine (DerivedArrowOver.zero_comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) (rfl : vmap s' g s ≫ s.Y.ι = _) (add_zero m)).trans ?_
    exact (lo_eq_zero (hLe0 hle) _ W.ι hTW hx).symm
  refine (eq_lo A hle hK' (ψ := 0) ?_).symm
  unfold IsCompatibleOnOpen
  rw [DerivedArrowOver.comp_zero, ha, DerivedArrowOver.zero_comp]
end LocalisedArrowZero
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing CartesianFactorCancel PieceOpenPreimage OpenLocalisationUniqueness LocalisedArrowCharacterisation
theorem eq_lo_of_one {Λ : Type} [CommRing Λ] (A : PieceBoundedness Λ) {X Y V : SmallScheme₂} {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X}
    {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K) (ψ : DerivedArrowOver g m (s'.ob K') (s.ob K)) (hle : s'.TruncationPieceLeOver g s)
    (hK' : Bdd K') (v' : V ⟶ s'.Y) (v : V ⟶ s.Y) [IsOpenImmersion v'] (hv : v ≫ s.Y.ι = (v' ≫ s'.Y.ι) ≫ g)
    (h : (s'.t.pre (v' ≫ s'.Y.ι)).ClosedPairMapsTo (v ≫ s.Y.ι) s.t)
    (hfull : ∀ y : s'.Y.toScheme, (s'.Y.ι ≫ g) y ∈ s.Y → y ∈ Set.range v')
    (a' : DerivedArrowOver v' 0 (LocalisedObject (s'.t.pre (v' ≫ s'.Y.ι)) ((derivedEtalePullback Λ (v' ≫ s'.Y.ι)).obj K')) (s'.inn K'))
    (a : DerivedArrowOver v m (LocalisedObject (s'.t.pre (v' ≫ s'.Y.ι)) ((derivedEtalePullback Λ (v' ≫ s'.Y.ι)).obj K')) (s.inn K))
    (E' : a'.comp (DerivedArrowOver.cartesianArrow s'.Y.ι (LocalisedObject s'.t K')) (v' ≫ s'.Y.ι) 0 =
      lo (s' := s'.t.pre (v' ≫ s'.Y.ι)) (s := s'.t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow (v' ≫ s'.Y.ι) K'))
    (E : a.comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) (v ≫ s.Y.ι) m =
      lo h ((DerivedArrowOver.cartesianArrow (v' ≫ s'.Y.ι) K').comp φ (v ≫ s.Y.ι) m hv.symm))
    (heq : (a'.comp (s'.res K') (v' ≫ s'.Y.ι) 0).comp ψ (v ≫ s.Y.ι) m hv.symm = a.comp (s.res K) (v ≫ s.Y.ι) m) :
    ψ = TruncationPiece.lo s' s φ := by
  have hlo := lo_isLo A hle hK' φ v' v hv h a' a E' E
  have ha'c : a'.IsCartesianOfDegree := by
    have hc := (localisedArrowFunctoriality_full Λ).2.2.2.1 (g := v' ≫ s'.Y.ι) s'.t (DerivedArrowOver.cartesianArrow _ K') (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    rw [← E'] at hc
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hc (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨w, hw⟩ : ∃ w, w ≫ v' = (Vopen s' g s).ι := ⟨_, IsOpenImmersion.lift_fac _ _ (by
    rintro _ ⟨x, rfl⟩; exact hfull _ x.2)⟩
  have e : a'.comp ((s'.res K').comp ψ (s'.Y.ι ≫ g) m) (v ≫ s.Y.ι) m hv.symm (zero_add m) =
      a'.comp ((s'.res K').comp (TruncationPiece.lo s' s φ) (s'.Y.ι ≫ g) m) (v ≫ s.Y.ι) m hv.symm (zero_add m) := by
    rw [← DerivedArrowOver.comp_assoc a' (s'.res K') ψ rfl rfl hv.symm (add_zero 0) (zero_add m) (zero_add m), heq, ← hlo,
      DerivedArrowOver.comp_assoc a' (s'.res K') _ rfl rfl hv.symm (add_zero 0) (zero_add m) (zero_add m)]
  have hpq : v' ≫ s'.Y.ι ≫ g = v ≫ s.Y.ι := by rw [hv, Category.assoc]
  have hp1q : (Vopen s' g s).ι ≫ s'.Y.ι ≫ g = vmap s' g s ≫ s.Y.ι := by rw [vmap_comp_inclusion, Category.assoc]
  have e' := res_eq ha'c hw (localisationOnOpenIso s' g s K') hpq hp1q e
  apply eq_lo A hle hK'
  unfold IsCompatibleOnOpen
  rw [DerivedArrowOver.comp_assoc (localisationOnOpenIso s' g s K') (s'.res K') ψ rfl rfl vmap_comp_inclusion.symm (add_zero 0) (zero_add m) (zero_add m), e',
    ← DerivedArrowOver.comp_assoc (localisationOnOpenIso s' g s K') (s'.res K') _ rfl rfl vmap_comp_inclusion.symm (add_zero 0) (zero_add m) (zero_add m)]
  exact cond_lo A hle hK' φ
theorem isInducedArrow_iff_eq {Λ : Type} [CommRing Λ] (A : PieceBoundedness Λ) {X Y : SmallScheme₂} {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X}
    {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K) (hle : s'.TruncationPieceLeOver g s) (hK' : Bdd K')
    (ψ : DerivedArrowOver g m (s'.ob K') (s.ob K)) : TruncationPiece.IsLo φ ψ ↔ ψ = TruncationPiece.lo s' s φ := isLo_iff A hle hK' φ ψ
theorem pcB {Λ : Type} [CommRing Λ] (a : PieceBoundedness Λ) : PieceMapLinearity Λ where
  isLo := fun φ hle hK' _ ψ => isLo_iff a hle hK' φ ψ
  comp := by
    intro X Y Z s'' s' s g g' gg hg m m' n hn K'' K' K φ ψ h1 h2 hK'' hK' _
    exact LocalisedArrowMiddlePiece.lo_comp' a gg hg hn φ ψ h1 h2 hK'' hK'
  id := by
    intro X s K hK
    exact LocalisedArrowLinear.lo_id a s hK
  lin := fun x y φ ψ hle hK' _ => LocalisedArrowLinear.lo_lin a hle hK' x y φ ψ
  zero := by
    intro X Y V s' g s m K' K φ v _ hle hK' _ hT hz
    exact LocalisedArrowZero.lo_zero' a φ v hle hK' hT hz
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LocalisedArrowIsoClosed
open MiddleDegreeVanishing LocalisedArrowCompatibility LocalisedArrowStalk LocalisedArrowIsoCriterion
variable {Λ : Type} [CommRing Λ]
theorem isoF_le {X : SmallScheme₂} (s : TruncationPiece X) (t : ClosedPair X) (hY : (s.Y : Set X) = s.Fᶜ) (hT : t.T = s.t.T)
    (hT' : t.T' = s.t.T' ∪ s.F) : (TruncationPiece.cut t).TruncationPieceLeOver (𝟙 X) s := fun y ↦
  ⟨fun h ↦ h.elim, fun _ hF ↦ ⟨show y ∈ (s.Y : Set X) by rw [hY]; exact hF, fun h ↦ show y ∈ s.t.T by rw [← hT]; exact h,
    fun h ↦ (show y ∈ s.t.T' ∪ s.F by rw [← hT']; exact h).resolve_right hF⟩⟩
theorem isoF_lo (pa : PieceBoundedness Λ) (b : PieceMapLinearity Λ) {X : SmallScheme₂} (s : TruncationPiece X) (t : ClosedPair X) {K : D Λ X} (hK : Bdd K)
    (hY : (s.Y : Set X) = s.Fᶜ) (hT : t.T = s.t.T) (hT' : t.T' = s.t.T' ∪ s.F) :
    (TruncationPiece.lo (TruncationPiece.cut t) s (DerivedArrowOver.id K)).IsCartesianOfDegree := by
  have hle := isoF_le s t hY hT hT'
  have htop : s.Y ≤ (TruncationPiece.cut t).Y := by intro x _; trivial
  have hIsLo := (b.isLo (DerivedArrowOver.id K) hle hK hK (TruncationPiece.lo (TruncationPiece.cut t) s (DerivedArrowOver.id K))).2 rfl
  have nF : ∀ u : (s.Y : SmallScheme₂), s.Y.ι u ∉ s.F := fun u hF ↦ by
    have : s.Y.ι u ∈ (s.Y : Set X) := u.2
    rw [hY] at this
    exact this hF
  have hv' : X.homOfLE htop ≫ (TruncationPiece.cut t).Y.ι = s.Y.ι := Scheme.homOfLE_ι X _
  have hv : 𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι = (X.homOfLE htop ≫ (TruncationPiece.cut t).Y.ι) ≫ 𝟙 X := by
    rw [Category.id_comp, Category.comp_id, hv']
  have h : ((TruncationPiece.cut t).t.pre (X.homOfLE htop ≫ (TruncationPiece.cut t).Y.ι)).ClosedPairMapsTo
      (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) s.t := by
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · have hu' : s.Y.ι u ∈ t.T := by rw [← hv']; exact hu
      show (𝟙 _ ≫ s.Y.ι) u ∈ s.t.T
      rw [Category.id_comp, ← hT]; exact hu'
    · have hu' : s.Y.ι u ∈ t.T' := by rw [← hv']; exact hu
      show (𝟙 _ ≫ s.Y.ι) u ∈ s.t.T'
      rw [Category.id_comp]
      rw [hT'] at hu'
      exact hu'.resolve_right (nF u)
  obtain ⟨a', ha'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (TruncationPiece.cut t).Y.ι (LocalisedObject (TruncationPiece.cut t).t K)).bij
    (X.homOfLE htop) _ rfl 0 0 (add_zero 0) _).2
    (lo (s' := (TruncationPiece.cut t).t.pre (X.homOfLE htop ≫ (TruncationPiece.cut t).Y.ι)) (s := (TruncationPiece.cut t).t)
      ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow (X.homOfLE htop ≫ (TruncationPiece.cut t).Y.ι) K))
  simp only at ha'
  have ca' : a'.IsCartesianOfDegree := by
    refine DerivedArrowOver.IsCartesianOfDegree.of_comp rfl (add_zero 0) ?_ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    exact (congrArg DerivedArrowOver.IsCartesianOfDegree ha').mpr ((MiddleDegreeVanishing.localisedArrowFunctoriality_full Λ).2.2.2.1 _ _ (DerivedArrowOver.cart_isCartesianOfDegree _ _))
  obtain ⟨a, ha⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (LocalisedObject s.t K)).bij (𝟙 _) (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) rfl 0 0 (add_zero 0) _).2
    (lo h ((DerivedArrowOver.cartesianArrow (X.homOfLE htop ≫ (TruncationPiece.cut t).Y.ι) K).comp (DerivedArrowOver.id K)
      (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) 0 hv.symm))
  simp only at ha
  have ca : a.IsCartesianOfDegree := by
    refine DerivedArrowOver.IsCartesianOfDegree.of_comp rfl (add_zero 0) ?_ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    refine (congrArg DerivedArrowOver.IsCartesianOfDegree ha).mpr (DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ ↦ lo_stalk _ _ x ?_)
    have e1 : (X.homOfLE htop ≫ (TruncationPiece.cut t).Y.ι) x.pt = s.Y.ι x.pt := by rw [hv']
    have e2 : (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) x.pt = s.Y.ι x.pt := by rw [Category.id_comp]
    have m1 : x.pt ∈ ((TruncationPiece.cut t).t.pre (X.homOfLE htop ≫ (TruncationPiece.cut t).Y.ι)).T ↔
        s.Y.ι x.pt ∈ s.t.T := by
      show (X.homOfLE htop ≫ (TruncationPiece.cut t).Y.ι) x.pt ∈ t.T ↔ _
      rw [e1, hT]
    have m2 : x.pt ∈ ((TruncationPiece.cut t).t.pre (X.homOfLE htop ≫ (TruncationPiece.cut t).Y.ι)).T' ↔
        s.Y.ι x.pt ∈ s.t.T' := by
      show (X.homOfLE htop ≫ (TruncationPiece.cut t).Y.ι) x.pt ∈ t.T' ↔ _
      rw [e1, hT']
      exact ⟨fun h ↦ h.resolve_right (nF x.pt), Or.inl⟩
    rw [e2, ← m1, ← m2]
    by_cases hin : x.pt ∈ ((TruncationPiece.cut t).t.pre (X.homOfLE htop ≫ (TruncationPiece.cut t).Y.ι)).T ∧
        x.pt ∉ ((TruncationPiece.cut t).t.pre (X.homOfLE htop ≫ (TruncationPiece.cut t).Y.ι)).T'
    · exact Or.inl ⟨hin.1, hin.2, hin.1, hin.2,
        (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.id_isCartesianOfDegree _) _ _) _ _⟩
    · exact Or.inr ⟨(not_and_or.1 hin).imp id not_not.1, (not_and_or.1 hin).imp id not_not.1⟩
  have key := hIsLo (X.homOfLE htop) (𝟙 _) hv h a' a ha' ha
  have cL : ((a'.comp ((TruncationPiece.cut t).res K) (X.homOfLE htop ≫ (TruncationPiece.cut t).Y.ι) 0).comp
      (TruncationPiece.lo (TruncationPiece.cut t) s (DerivedArrowOver.id K)) (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) 0 hv.symm).IsCartesianOfDegree :=
    (congrArg DerivedArrowOver.IsCartesianOfDegree key).mpr (ca.comp (pa.res s hK) _ _)
  refine DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ ↦ ?_
  by_cases hxF : x.pt ∈ s.F
  · obtain ⟨e, ce, -⟩ := pa.cut t hK
    refine res_isCartesianOfDegree_of_isZero _ ?_ ?_
    · refine Loc.isZero_of_cartesian_of_isZero_pullback (f := x.x) ((DerivedArrowOver.cart_isCartesianOfDegree x.x _).comp ce (Category.comp_id x.x) (add_zero 0)) ?_
      exact isZero_stalk_cutObject_of_notMem_or_mem t K x (Or.inr (by rw [hT']; exact Or.inr hxF))
    · exact (lc (pairUnivClosed s.F s.cF) (s.mid K)).hι.1 (x.map (𝟙 X)) (by rw [GPt.res_map_pt]; exact hxF)
  · have hxY : x.pt ∈ (s.Y : Set X) := by rw [hY]; exact hxF
    have H : Set.range x.x.base ⊆ Set.range s.Y.ι.base := by
      rintro _ ⟨p, rfl⟩
      rw [Subsingleton.elim p (closedPoint x.Ω), Scheme.Opens.range_ι]
      exact hxY
    have key2 : ∀ w (hw : IsOpenImmersion.lift s.Y.ι x.x H ≫ s.Y.ι = w),
        ((DerivedArrowOver.cartesianArrow w ((TruncationPiece.cut t).ob K)).comp (TruncationPiece.lo (TruncationPiece.cut t) s (DerivedArrowOver.id K)) (w ≫ 𝟙 X) 0).IsCartesianOfDegree := by
      intro w hw
      subst hw
      have hβ := (DerivedArrowOver.cart_isCartesianOfDegree (IsOpenImmersion.lift s.Y.ι x.x H) _).comp (fg := IsOpenImmersion.lift s.Y.ι x.x H ≫ s.Y.ι)
        (ca'.comp (pa.res (TruncationPiece.cut t) hK) rfl (add_zero 0)) (by rw [hv']) (add_zero 0)
      refine (swap_iff rfl hβ _).2 ?_
      have e3 := DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow (IsOpenImmersion.lift s.Y.ι x.x H) _)
        (a'.comp ((TruncationPiece.cut t).res K) (X.homOfLE htop ≫ (TruncationPiece.cut t).Y.ι) 0)
        (TruncationPiece.lo (TruncationPiece.cut t) s (DerivedArrowOver.id K)) (by rw [hv']) hv.symm rfl (add_zero 0) (add_zero 0)
        (add_zero 0)
      exact (congrArg DerivedArrowOver.IsCartesianOfDegree e3).mpr ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp cL _ _)
    exact key2 x.x (IsOpenImmersion.lift_fac _ _ _)
end LocalisedArrowIsoClosed
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
theorem inducedArrow_isPush (b : PieceMapLinearity Λ) {X Y : SmallScheme₂} [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated Y] {g : Y ⟶ X} (s : TruncationPiece X) {m : ℤ} {K' : D Λ Y} {K : D Λ X}
    (φ : DerivedArrowOver g m K' K) (hg : UniversalPushforwardBaseChange Λ g) (hK' : Bdd K') (hφ : φ.IsPush) : (TruncationPiece.lo (s.pre g) s φ).IsPush :=
  LocalisedPushforward.push_lo b s φ hg hK' hφ
theorem isCartesian_lo_pre (b : PieceMapLinearity Λ) {X Y : SmallScheme₂} {g : Y ⟶ X} [Etale g] (s : TruncationPiece X) {m : ℤ} {K' : D Λ Y} {K : D Λ X}
    (φ : DerivedArrowOver g m K' K) (hK : Bdd K) (hφ : φ.IsCartesianOfDegree) : (TruncationPiece.lo (s.pre g) s φ).IsCartesianOfDegree :=
  LocalisedCartesian.isCartesian_lo_pre_of_bounded b s φ hK hφ
theorem inducedArrow_cartesian_of_inter_support_eq (b : PieceMapLinearity Λ) {X : SmallScheme₂} {s' s : TruncationPiece X} {K : D Λ X} (S : Set X) (hle : s'.TruncationPieceLeOver (𝟙 X) s) (hK : Bdd K)
    (hF : s'.F = s.F) (hY : s'.Y = s.Y) (hS : VanOn K Sᶜ) (hL : s'.L ∩ S = s.L ∩ S) :
    (TruncationPiece.lo s' s (DerivedArrowOver.id K)).IsCartesianOfDegree :=
  LocalisedArrowIsoLocal.inducedArrow_id_cartesian_of_support b S hle hK hF hY hS hL
theorem cut_le_and_inducedArrow_cartesian (a : PieceBoundedness Λ) (b : PieceMapLinearity Λ) {X : SmallScheme₂} (s : TruncationPiece X) (t : ClosedPair X) {K : D Λ X} (hK : Bdd K)
    (hY : (s.Y : Set X) = s.Fᶜ) (hT : t.T = s.t.T) (hT' : t.T' = s.t.T' ∪ s.F) :
    (TruncationPiece.cut t).TruncationPieceLeOver (𝟙 X) s ∧ (TruncationPiece.lo (TruncationPiece.cut t) s (DerivedArrowOver.id K)).IsCartesianOfDegree :=
  ⟨LocalisedArrowIsoClosed.isoF_le s t hY hT hT', LocalisedArrowIsoClosed.isoF_lo a b s t hK hY hT hT'⟩
theorem inducedArrow_cartesian_of_open_le (b : PieceMapLinearity Λ) {X : SmallScheme₂} {s' s : TruncationPiece X} {K : D Λ X} (hle : s'.TruncationPieceLeOver (𝟙 X) s) (hK : Bdd K)
    (hF : s'.F = s.F) (hYle : s'.Y ≤ s.Y) (hT : (s.Y : Set X) ∩ s.t.T ⊆ s'.Y) (hL : s'.L = s.L) :
    (TruncationPiece.lo s' s (DerivedArrowOver.id K)).IsCartesianOfDegree :=
  LocalisedArrowIsoOpen.inducedArrow_id_cartesian_of_open_le b hle hK hF hYle hT hL
theorem pcC (a : PieceBoundedness Λ) (b : PieceMapLinearity Λ) : PiecePushforward Λ :=
  ⟨inducedArrow_isPush b, isCartesian_lo_pre b, inducedArrow_cartesian_of_inter_support_eq b, cut_le_and_inducedArrow_cartesian a b, inducedArrow_cartesian_of_open_le b⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace PieceBoundedCut
variable {Λ : Type} [CommRing Λ]

theorem cutObject_isGE {X : SmallScheme₂} (t : ClosedPair X) (K : D Λ X) (a : ℤ) [K.IsGE a] : (LocalisedObject t K).IsGE a :=
  have := (lc t K).hρ.isGE a
  (lc t K).hι.isGE a

theorem truncationPiece_isGE {X : SmallScheme₂} (s : TruncationPiece X) {K : D Λ X} (a : ℤ) (h : K.IsGE a) :
    (s.ob K).IsGE a ∧ (s.inn K).IsGE a ∧ (s.mid K).IsGE a := by
  have h1 : (LocalisedObject s.t K).IsGE a := cutObject_isGE s.t K a
  have h2 : (s.inn K).IsGE a := EtaleCohomologyTheory.derivedEtalePullback_isGE s.Y.ι (LocalisedObject s.t K) a
  have h3 : (s.mid K).IsGE a := push_isGE (derivedPushArrow_push s.Y.ι ⟨a, h2⟩) a
  exact ⟨cutObject_isGE _ (s.mid K) a, h2, h3⟩

theorem bdd_of {X : SmallScheme₂} (s : TruncationPiece X) {K : D Λ X} (hK : Bdd K) :
    Bdd (s.ob K) ∧ Bdd (s.inn K) ∧ Bdd (s.mid K) := by
  obtain ⟨a, ha⟩ := hK
  obtain ⟨h1, h2, h3⟩ := truncationPiece_isGE s a ha
  exact ⟨⟨a, h1⟩, ⟨a, h2⟩, ⟨a, h3⟩⟩

theorem isCartesian_comp_iff_of_eq {W Y Z : SmallScheme₂} {e : W ⟶ Y} {g : Y ⟶ Z} {n m k : ℤ} {J : D Λ W} {K : D Λ Y} {L : D Λ Z}
    (α : DerivedArrowOver e n J K) (φ : DerivedArrowOver g m K L) {fg fg' : W ⟶ Z} (h : e ≫ g = fg) (h' : e ≫ g = fg') (hk : n + m = k) :
    (α.comp φ fg k h hk).IsCartesianOfDegree ↔ (α.comp φ fg' k h' hk).IsCartesianOfDegree := by
  subst h; subst h'; rfl

theorem res_univ {X : SmallScheme₂} {K P : D Λ X} {ρ : DerivedArrowOver (𝟙 X) 0 P K} (h : IsRes Set.univ ρ) : ρ.IsCartesianOfDegree :=
  DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ => (isCartesian_comp_iff_of_eq _ _ _ (Category.comp_id _) _).2 (h.2 x trivial)

theorem sub_of_loc {X : SmallScheme₂} {t : ClosedPair X} (ht : t.T = Set.univ) {M : D Λ X} (L : Loc (Λ := Λ) t M)
    (a : DerivedArrowOver (𝟙 X) 0 M L.J) (ha : L.ρ.comp a (𝟙 X) 0 = L.ι) : IsSub t.T' a := by
  refine ⟨L.hι.1, fun x hx => ?_⟩
  have hρ : IsRes Set.univ L.ρ := ht ▸ L.hρ
  have c1 : ((DerivedArrowOver.cartesianArrow x.x L.P).comp L.ρ x.x 0).IsCartesianOfDegree := hρ.2 x trivial
  have c2 : ((DerivedArrowOver.cartesianArrow x.x L.P).comp L.ι x.x 0).IsCartesianOfDegree := L.hι.2 x hx
  obtain ⟨t, htt⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x.x M).bij (𝟙 _) x.x (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow x.x L.P).comp L.ρ x.x 0)
  simp only at htt
  have tc : t.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (htt ▸ c1) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  refine res_of_comp_left tc ?_
  rw [← DerivedArrowOver.comp_assoc t (DerivedArrowOver.cartesianArrow x.x M) a (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
    (add_zero 0) (add_zero 0) (add_zero 0), htt,
    DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x L.P) L.ρ a (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    (add_zero 0) (add_zero 0) (add_zero 0), ha]
  exact c2

theorem out_eq {X : SmallScheme₂} (s : TruncationPiece X) (K : D Λ X) :
    (lc (pairUnivClosed s.F s.cF) (s.mid K)).ρ.comp (s.out K) (𝟙 X) 0 = (lc (pairUnivClosed s.F s.cF) (s.mid K)).ι := by
  have hc : (lc (pairUnivClosed s.F s.cF) (s.mid K)).ρ.IsCartesianOfDegree := res_univ (lc (pairUnivClosed s.F s.cF) (s.mid K)).hρ
  obtain ⟨d, -, h1, -⟩ := hc.exists_inv 0 (add_zero 0)
  have : ∃ a : DerivedArrowOver (𝟙 X) 0 (s.mid K) (s.ob K), (lc (pairUnivClosed s.F s.cF) (s.mid K)).ρ.comp a (𝟙 X) 0 = (lc (pairUnivClosed s.F s.cF) (s.mid K)).ι :=
    ⟨d.comp (lc (pairUnivClosed s.F s.cF) (s.mid K)).ι (𝟙 X) 0,
      (DerivedArrowOver.comp_assoc _ d _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
        (add_zero 0) (add_zero 0)).symm.trans (by rw [h1]; exact DerivedArrowOver.id_comp _)⟩
  exact Classical.epsilon_spec this

theorem out_sub {X : SmallScheme₂} (s : TruncationPiece X) (K : D Λ X) : IsSub s.F (s.out K) :=
  sub_of_loc (t := pairUnivClosed s.F s.cF) rfl (lc (pairUnivClosed s.F s.cF) (s.mid K)) (s.out K) (out_eq s K)

theorem le_comp' {X Y Z : SmallScheme₂} {s'' : TruncationPiece Z} {s' : TruncationPiece Y} {s : TruncationPiece X} {g : Z ⟶ Y} {g' : Y ⟶ X}
    (h : s''.TruncationPieceLeOver g s') (h' : s'.TruncationPieceLeOver g' s) : s''.TruncationPieceLeOver (g ≫ g') s := by
  intro z
  have e : (g ≫ g') z = g' (g z) := Scheme.Hom.comp_apply _ _ _
  rw [e]
  refine ⟨fun hz => (h' (g z)).1 ((h z).1 hz), fun hz hF => ?_⟩
  have hF' : g z ∉ s'.F := fun hh => hF ((h' (g z)).1 hh)
  obtain ⟨hY, hT, hT'⟩ := (h z).2 hz hF'
  obtain ⟨hY2, hT2, hT2'⟩ := (h' (g z)).2 hY hF
  exact ⟨hY2, fun a => hT2 (hT a), fun a => hT2' (hT' a)⟩

theorem truncationPiece_res_isCartesianOfDegree {X : SmallScheme₂} (s : TruncationPiece X) {K : D Λ X} (hK : Bdd K) : (s.res K).IsCartesianOfDegree := by
  have hi : Bdd (s.inn K) := (bdd_of s hK).2.1
  have hp : (derivedPushArrow s.Y.ι (s.inn K)).IsCartesianOfDegree := EtaleDuality.StalkVanishingContraction.push_open s.Y.ι (derivedPushArrow_push s.Y.ι hi) hi
  refine DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ => ?_
  have hmem : (x.map s.Y.ι).pt ∈ (s.Y : Set X) := by
    rw [← s.Y.range_ι]
    exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
  have hx : (x.map s.Y.ι).pt ∉ s.F := fun h => Set.disjoint_left.1 s.dj h hmem
  have c2 : ((DerivedArrowOver.cartesianArrow (x.x ≫ s.Y.ι) (s.mid K)).comp (s.out K) (x.x ≫ s.Y.ι) 0).IsCartesianOfDegree :=
    (out_sub s K).2 (x.map s.Y.ι) hx
  have c1 : ((DerivedArrowOver.cartesianArrow x.x (s.inn K)).comp (derivedPushArrow s.Y.ι (s.inn K)) (x.x ≫ s.Y.ι) 0).IsCartesianOfDegree :=
    DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hp rfl (add_zero 0)
  obtain ⟨t, ht⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (x.x ≫ s.Y.ι) (s.mid K)).bij (𝟙 _) (x.x ≫ s.Y.ι) (Category.id_comp _) 0 0
    (add_zero 0) ((derivedEtalePullback Λ x.x).obj (s.inn K))).2 ((DerivedArrowOver.cartesianArrow x.x (s.inn K)).comp (derivedPushArrow s.Y.ι (s.inn K)) (x.x ≫ s.Y.ι) 0)
  replace ht : t.comp (DerivedArrowOver.cartesianArrow (x.x ≫ s.Y.ι) (s.mid K)) (x.x ≫ s.Y.ι) 0 =
      (DerivedArrowOver.cartesianArrow x.x (s.inn K)).comp (derivedPushArrow s.Y.ι (s.inn K)) (x.x ≫ s.Y.ι) 0 := ht
  have tc : t.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [ht]; exact c1) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have e : (DerivedArrowOver.cartesianArrow x.x (s.inn K)).comp (s.res K) (x.x ≫ s.Y.ι) 0 =
      t.comp ((DerivedArrowOver.cartesianArrow (x.x ≫ s.Y.ι) (s.mid K)).comp (s.out K) (x.x ≫ s.Y.ι) 0) (x.x ≫ s.Y.ι) 0 := by
    rw [← DerivedArrowOver.comp_assoc t (DerivedArrowOver.cartesianArrow _ _) (s.out K) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
      (add_zero 0) (add_zero 0) (add_zero 0), ht]
    exact (DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x (s.inn K)) (derivedPushArrow s.Y.ι (s.inn K)) (s.out K) rfl (Category.comp_id _)
      (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0)).symm
  rw [e]
  exact DerivedArrowOver.IsCartesianOfDegree.comp tc c2 _ _

theorem comp_sub' {W Y Z : SmallScheme₂} {e : W ⟶ Y} {g : Y ⟶ Z} {fg : W ⟶ Z} {n m k : ℤ} {J : D Λ W} {K : D Λ Y}
    {L : D Λ Z} (α : DerivedArrowOver e n J K) (φ φ' : DerivedArrowOver g m K L) (h : e ≫ g = fg) (hk : n + m = k) :
    α.comp (φ - φ') fg k h hk = α.comp φ fg k h hk - α.comp φ' fg k h hk := by
  rw [eq_sub_iff_add_eq, ← DerivedArrowOver.comp_add, sub_add_cancel]

theorem out_bij {X Y : SmallScheme₂} (s' : TruncationPiece Y) (g : Y ⟶ X) (m : ℤ) (K' : D Λ Y) (M : D Λ X)
    (hv : VanOn ((derivedEtalePullback Λ g).obj M) s'.F) :
    Function.Bijective fun ψ : DerivedArrowOver g m (s'.ob K') M => (s'.out K').comp ψ g m := by
  obtain ⟨C, R, hR⟩ := Tri.exists_cone (s'.out K')
  have hs : IsSub s'.F R.a := hR ▸ out_sub s' K'
  have hC : VanOn C s'.Fᶜ := ((Tri.isSub_iff_isRes R).1 hs).1
  have hz : ∀ (n : ℤ) (y : DerivedArrowOver g n C M), y = 0 := by
    intro n y
    obtain ⟨α, rfl⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree g M).bij (𝟙 Y) g (Category.id_comp g) n n (add_zero n) C).2 y
    have : α = 0 := DerivedArrowOver.eq_zero_of_van α s'.cF hC hv (fun y hy => by simpa using hy)
    show α.comp (DerivedArrowOver.cartesianArrow g M) g n = 0
    rw [this, DerivedArrowOver.zero_comp]
  rw [← hR]
  refine ⟨fun y y' hyy => ?_, fun x => ?_⟩
  · have hd : R.a.comp (y - y') g m = 0 := by
      rw [comp_sub']
      exact sub_eq_zero.2 hyy
    obtain ⟨u, hu⟩ := R.ex₁ (m - 1) m (by omega) M (y - y') hd
    rw [hz _ u, DerivedArrowOver.comp_zero] at hu
    exact sub_eq_zero.1 hu.symm
  · exact R.ex₂ m M x (hz _ _)

theorem adj' {X Y : SmallScheme₂} (s' : TruncationPiece Y) (g : Y ⟶ X) (m : ℤ) {K' : D Λ Y} (M : D Λ X) (hK : Bdd K')
    (hv : VanOn ((derivedEtalePullback Λ g).obj M) s'.F) :
    Function.Bijective fun ψ : DerivedArrowOver g m (s'.ob K') M => (s'.res K').comp ψ (s'.Y.ι ≫ g) m := by
  have hi : Bdd (s'.inn K') := (bdd_of s' hK).2.1
  have hb2 := (derivedPushArrow_push s'.Y.ι hi).bij g (s'.Y.ι ≫ g) rfl m m (zero_add m) M
  have e : (fun ψ : DerivedArrowOver g m (s'.ob K') M => (s'.res K').comp ψ (s'.Y.ι ≫ g) m) =
      (fun χ => (derivedPushArrow s'.Y.ι (s'.inn K')).comp χ (s'.Y.ι ≫ g) m) ∘ (fun ψ => (s'.out K').comp ψ g m) := by
    funext ψ
    simp only [Function.comp]
    unfold TruncationPiece.res
    rw [DerivedArrowOver.comp_assoc (derivedPushArrow s'.Y.ι (s'.inn K')) (s'.out K') ψ (Category.comp_id _) (Category.id_comp _) rfl
      (add_zero 0) (zero_add m) (zero_add m)]
    rfl
  rw [e]
  exact hb2.comp (out_bij s' g m K' M hv)

theorem cut_ex {X : SmallScheme₂} (t : ClosedPair X) {K : D Λ X} (hK : Bdd K) :
    ∃ e : DerivedArrowOver (𝟙 X) 0 ((TruncationPiece.cut t).ob K) (LocalisedObject t K), e.IsCartesianOfDegree ∧
      ((TruncationPiece.cut t).res K).comp e (TruncationPiece.cut t).Y.ι 0 = DerivedArrowOver.cartesianArrow _ _ := by
  have : IsIso (TruncationPiece.cut t).Y.ι := by
    show IsIso (⊤ : X.Opens).ι
    first | exact inferInstance | (rw [← Scheme.topIso_hom]; infer_instance)
  have h1 : ((TruncationPiece.cut t).res K).IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (truncationPiece_res_isCartesianOfDegree _ hK)
  have h2 : (DerivedArrowOver.cartesianArrow (TruncationPiece.cut t).Y.ι (LocalisedObject t K)).IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨e, he, hw⟩ := push_unique h1 h2
  exact ⟨e, he, hw⟩

end PieceBoundedCut

open PieceBoundedCut in
theorem pcA {Λ : Type} [CommRing Λ] : PieceBoundedness Λ :=
  ⟨fun {_} s {_} a h => truncationPiece_isGE s a h, fun s K => out_sub s K, fun {_} s {_} hK => truncationPiece_res_isCartesianOfDegree s hK,
    fun {_ _} s' g m {_} M hK hv => adj' s' g m M hK hv, fun h h' => le_comp' h h', fun {_} t {_} hK => cut_ex t hK⟩

end NearbyCycles
end
end
section
open EtaleCohomologyTheory
namespace NearbyCycles
variable (Λ : Type) [CommRing Λ]
theorem pcApi : PieceCalculus Λ := pieceCalculus_of Λ pcA (pcB pcA) (pcC pcA (pcB pcA)) (pcD pcA (pcB pcA))
theorem genEqM : GenEq Λ := genEq trApi
variable (l : ℕ) {k : ℕ} [hΛ : Coef Λ l k]
include hΛ
theorem opDefM : OpDef Λ l := opDef_of (pcApi Λ)
theorem opCompM : OpComp Λ l := operator_comp_of_pieceCalculus (pcApi Λ)
theorem opZeroM : OpZero Λ l := operator_zero_of_pieceCalculus (pcApi Λ)
theorem operatorDiagonal_holds : OperatorDiagonal Λ l := operatorDiagonal_holds₂ (pcApi Λ)
theorem opGenM : OpGen Λ l := operator_generic_of_pieceCalculus (pcApi Λ)
theorem operatorZigzag_holds : OperatorZigzag Λ l := opZig (pcApi Λ) mdA trApi
end NearbyCycles
end
section
open EtaleCohomologyTheory
namespace NearbyCycles
variable (Λ : Type) [CommRing Λ] (l : ℕ) {k : ℕ} [hΛ : Coef Λ l k]
include hΛ
theorem opLinM : OpLin Λ l :=
  opLin (pcApi Λ) mdA (imgEx l) (gcPt (Λ := Λ) mdA) trApi (opDefP_of (pcApi Λ)) (opZigP (pcApi Λ) mdA trApi)
end NearbyCycles
end
