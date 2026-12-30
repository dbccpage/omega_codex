import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.Localisation
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.MayerVietorisSquare
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Specialization
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ProjectiveSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceFormula
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianBounds
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ArrowCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ProjectiveLine
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ClopenPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.GlobalSectionsCriterion
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace SubRestrictionTriangle
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
theorem tri_sub_res {S : Set X} (hS : IsClosed S) {M₁ M₂ M₃ : D Λ X} {a : DerivedArrowOver (𝟙 X) 0 M₂ M₁}
    {b : DerivedArrowOver (𝟙 X) 0 M₃ M₂} (ha : IsSub S a) (hb : IsRes S b) : ∃ c, IsDist a b c := by
  obtain ⟨N, R, hR⟩ := Tri.exists_fiber b
  have hs : IsSub S R.a := R.isSub_iff_isRes.2 (hR ▸ hb)
  obtain ⟨ψ, hψ, -⟩ := IsSub.lift (m := 0) (DerivedArrowOver.id M₂) ha hs hS (by simp)
  have hψc : ψ.IsCartesianOfDegree := IsSub.lift_isCartesianOfDegree (DerivedArrowOver.id M₂) (by simpa using ha) hs (DerivedArrowOver.id_isCartesianOfDegree _) hψ
  obtain ⟨T, hT⟩ := Tri.exists_pull (T' := R) (𝟙 X) ψ (DerivedArrowOver.id M₂) (DerivedArrowOver.id M₃) hψc (DerivedArrowOver.id_isCartesianOfDegree _) (DerivedArrowOver.id_isCartesianOfDegree _)
  have ea : T.a = a := by
    apply (hψc.bij (𝟙 X) (𝟙 X) (Category.id_comp _) 0 0 (add_zero 0) M₂).1
    simp only
    rw [hT.a, hψ]
  have eb : T.b = b := by
    have := hT.b
    rw [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp, hR] at this
    exact this
  exact ⟨T.c, ea ▸ eb ▸ T.dist⟩
theorem sub₃ {S : Set X} {L₁ L₂ L₃ J₁ J₂ J₃ : D Λ X} {T : Tri L₁ L₂ L₃} {R : Tri J₁ J₂ J₃}
    {φ₁ : DerivedArrowOver (𝟙 X) 0 L₁ J₁} {φ₂ : DerivedArrowOver (𝟙 X) 0 L₂ J₂} {φ₃ : DerivedArrowOver (𝟙 X) 0 L₃ J₃}
    (A : Tri.Arr T R (𝟙 X) φ₁ φ₂ φ₃) (h₁ : IsSub S φ₁) (h₂ : IsSub S φ₂) : IsSub S φ₃ := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨Rx, -⟩ := Tri.exists_pull (T' := R) x.x (DerivedArrowOver.cartesianArrow x.x J₁) (DerivedArrowOver.cartesianArrow x.x J₂) (DerivedArrowOver.cartesianArrow x.x J₃)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have z₁ : IsZero ((derivedEtalePullback Λ x.x).obj J₁) := h₁.1 x hx
    have z₂ : IsZero ((derivedEtalePullback Λ x.x).obj J₂) := h₂.1 x hx
    have : Rx.a.IsCartesianOfDegree := res_isCartesianOfDegree_of_isZero _ z₂ (cpt_isZero_of_isCartesianOfDegree (DerivedArrowOver.id_isCartesianOfDegree _) z₁)
    exact Rx.isCartesianOfDegree_a_iff.1 this
  · obtain ⟨Tx, AT⟩ := Tri.exists_pull (T' := T) x.x (DerivedArrowOver.cartesianArrow x.x L₁) (DerivedArrowOver.cartesianArrow x.x L₂) (DerivedArrowOver.cartesianArrow x.x L₃)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have B := Tri.Arr.trans3e AT A x.x (Category.comp_id _)
    exact B.isCartesian_three_of_one_two (h₁.2 x hx) (h₂.2 x hx)
end SubRestrictionTriangle
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace TriangleOfSubArrow
open SubRestrictionTriangle
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
theorem tri_of_sub {S : Set X} (hS : IsClosed S) {L₁ L₂ L₃ J₁ J₂ J₃ : D Λ X} (T : Tri L₁ L₂ L₃)
    {σ₁ : DerivedArrowOver (𝟙 X) 0 L₁ J₁} {σ₂ : DerivedArrowOver (𝟙 X) 0 L₂ J₂} {σ₃ : DerivedArrowOver (𝟙 X) 0 L₃ J₃} (h₁ : IsSub S σ₁) (h₂ : IsSub S σ₂)
    (h₃ : IsSub S σ₃) {A : DerivedArrowOver (𝟙 X) 0 J₂ J₁} {B : DerivedArrowOver (𝟙 X) 0 J₃ J₂}
    (wa : T.a.comp σ₁ (𝟙 X) 0 = σ₂.comp A (𝟙 X) 0) (wb : T.b.comp σ₂ (𝟙 X) 0 = σ₃.comp B (𝟙 X) 0) :
    ∃ c, IsDist A B c := by
  obtain ⟨C, R, hR⟩ := Tri.exists_cone A
  subst hR
  obtain ⟨φ₃, AR⟩ := Tri.complete₃ (T := T) (T' := R) σ₁ σ₂ wa
  have hφ₃ : IsSub S φ₃ := sub₃ AR h₁ h₂
  obtain ⟨ψ, hψ, -⟩ := IsSub.lift (m := 0) (DerivedArrowOver.id L₃) h₃ hφ₃ hS (by simp)
  have hψc : ψ.IsCartesianOfDegree := IsSub.lift_isCartesianOfDegree (DerivedArrowOver.id L₃) (by simpa using h₃) hφ₃ (DerivedArrowOver.id_isCartesianOfDegree _) hψ
  obtain ⟨T₀, A₀⟩ := Tri.exists_pull (T' := R) (𝟙 X) (DerivedArrowOver.id J₁) (DerivedArrowOver.id J₂) ψ (DerivedArrowOver.id_isCartesianOfDegree _) (DerivedArrowOver.id_isCartesianOfDegree _) hψc
  have ea : T₀.a = R.a := by
    have := A₀.a
    rw [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp] at this
    exact this
  have eb : T₀.b = B := by
    have e1 : T₀.b = ψ.comp R.b (𝟙 X) 0 := by
      have := A₀.b
      rw [DerivedArrowOver.comp_id] at this
      exact this
    have hu := IsSub.lift (m := 0) T.b h₃ h₂ hS (by simp)
    rw [e1]
    refine hu.unique ?_ wb.symm
    rw [← DerivedArrowOver.comp_assoc σ₃ ψ R.b (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
      (add_zero 0) (add_zero 0), hψ, DerivedArrowOver.id_comp]
    exact AR.b.symm
  exact ⟨T₀.c, ea ▸ eb ▸ T₀.dist⟩
theorem isSub_cartesian_comp {S : Set X} {K L J : D Λ X} {ι : DerivedArrowOver (𝟙 X) 0 K J} (h : IsSub S ι) {e : DerivedArrowOver (𝟙 X) 0 L K}
    (he : e.IsCartesianOfDegree) : IsSub S (e.comp ι (𝟙 X) 0) := by
  refine ⟨h.1, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x.x K).bij (𝟙 _) x.x (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow x.x L).comp e x.x 0)
  have hc : ((DerivedArrowOver.cartesianArrow x.x L).comp e x.x 0).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) he _ _
  rw [← ha] at hc
  have hac : a.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hc (DerivedArrowOver.cart_isCartesianOfDegree x.x K)
  rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x L) e ι (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
    (add_zero 0) (add_zero 0), ← ha, DerivedArrowOver.comp_assoc a (DerivedArrowOver.cartesianArrow x.x K) ι (Category.id_comp _) (Category.comp_id _)
    (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0)]
  exact DerivedArrowOver.IsCartesianOfDegree.comp hac (h.2 x hx) _ _
theorem le₂₁ {s₁ s₂ s₃ : TruncationPiece X} (h : TruncationPiece.IsPieceTriple s₁ s₂ s₃) : s₂.TruncationPieceLeOver (𝟙 X) s₁ := by
  intro y
  simp only [show ((𝟙 X : X ⟶ X) y) = y from rfl]
  refine ⟨fun hy => h.F₁ ▸ hy, fun hy _ => ⟨h.Y₁ ▸ hy, fun ht => h.a ▸ ht, fun ht => h.le₁ y hy ht⟩⟩
theorem le₃₂ {s₁ s₂ s₃ : TruncationPiece X} (h : TruncationPiece.IsPieceTriple s₁ s₂ s₃) : s₃.TruncationPieceLeOver (𝟙 X) s₂ := by
  intro y
  simp only [show ((𝟙 X : X ⟶ X) y) = y from rfl]
  refine ⟨fun hy => h.F₃ ▸ hy, fun hy _ => ⟨h.Y₃ ▸ hy, fun ht => h.le₂ y (h.Y₃ ▸ hy) (h.c ▸ ht), fun ht => h.b ▸ ht⟩⟩
end TriangleOfSubArrow
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace TriangleComparisonArrows
open SubRestrictionTriangle TriangleOfSubArrow MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
abbrev pc (F : Set X) (cF : IsClosed F) (Y : X.Opens) (dj : Disjoint F (Y : Set X)) (t : ClosedPair X) : TruncationPiece X := ⟨F, cF, Y, dj, t⟩
abbrev kp (Y : X.Opens) : Y.toScheme ⟶ X := 𝟙 _ ≫ Y.ι
theorem bounded_inner_of_pieceBoundedness (a : PieceBoundedness Λ) (s : TruncationPiece X) {K : D Λ X} (hK : Bdd K) : Bdd (s.inn K) := by
  obtain ⟨n, hn⟩ := hK
  exact ⟨n, (a.bdd s n hn).2.1⟩
theorem exists_θ (Y : X.Opens) (t : ClosedPair X) (K : D Λ X) :
    ∃ θ : DerivedArrowOver (𝟙 Y.toScheme) 0 (LocalisedObject (t.pre (kp Y)) ((derivedEtalePullback Λ (kp Y)).obj K)) ((derivedEtalePullback Λ Y.ι).obj (LocalisedObject t K)),
      θ.IsCartesianOfDegree ∧ θ.comp (DerivedArrowOver.cartesianArrow Y.ι (LocalisedObject t K)) (kp Y) 0 =
        lo (s' := t.pre (kp Y)) (s := t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow (kp Y) K) := by
  obtain ⟨θ, hθ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree Y.ι (LocalisedObject t K)).bij (𝟙 _) (kp Y) rfl 0 0 (add_zero 0) _).2
    (lo (s' := t.pre (kp Y)) (s := t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow (kp Y) K))
  simp only at hθ
  refine ⟨θ, DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := kp Y) (k := 0) rfl (add_zero 0) ?_ (DerivedArrowOver.cart_isCartesianOfDegree _ _), hθ⟩
  rw [hθ]
  exact LocalizationCartesian.lo_isCartesianOfDegree t _ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
theorem exists_σ (a : PieceBoundedness Λ) (s : TruncationPiece X) {K : D Λ X} (hK : Bdd K) {P : D Λ s.Y} {L : D Λ X}
    (θ : DerivedArrowOver (𝟙 s.Y.toScheme) 0 P (s.inn K)) (hθ : θ.IsCartesianOfDegree) (φ : DerivedArrowOver (kp s.Y) 0 P L) (hφ : φ.IsPush) :
    ∃ σ : DerivedArrowOver (𝟙 X) 0 L (s.ob K), IsSub s.F σ ∧ φ.comp σ (kp s.Y) 0 = θ.comp (s.res K) (kp s.Y) 0 := by
  have hp : (θ.comp (derivedPushArrow s.Y.ι (s.inn K)) (kp s.Y) 0).IsPush :=
    DerivedArrowOver.IsPush.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree θ).2 hθ) (derivedPushArrow_push s.Y.ι (bounded_inner_of_pieceBoundedness a s hK)) _ _
  obtain ⟨e, he, hee⟩ := push_unique hφ hp
  refine ⟨e.comp (s.out K) (𝟙 X) 0, isSub_cartesian_comp (a.out s K) he, ?_⟩
  rw [← DerivedArrowOver.comp_assoc φ e (s.out K) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
    (add_zero 0) (add_zero 0), hee, DerivedArrowOver.comp_assoc θ (derivedPushArrow s.Y.ι (s.inn K)) (s.out K) rfl (Category.comp_id _)
    (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0)]
  rfl
end TriangleComparisonArrows
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace TriangleCommutativeSquare
open SubRestrictionTriangle TriangleOfSubArrow TriangleComparisonArrows MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
theorem mem_Y {Y : X.Opens} (y : Y.toScheme) : (kp Y).base y ∈ (Y : Set X) := by
  simp only [kp, Category.id_comp]
  exact (Scheme.Opens.range_ι Y).subset ⟨y, rfl⟩
theorem sq (b : PieceMapLinearity Λ) {F : Set X} {cF : IsClosed F} {Y : X.Opens} {dj : Disjoint F (Y : Set X)} {t' t : ClosedPair X}
    {K : D Λ X} (hK : Bdd K) (hle : (pc F cF Y dj t').TruncationPieceLeOver (𝟙 X) (pc F cF Y dj t))
    (hPr : (t'.pre (kp Y)).ClosedPairMapsTo (𝟙 Y.toScheme) (t.pre (kp Y)))
    {θ' : DerivedArrowOver (𝟙 Y.toScheme) 0 (LocalisedObject (t'.pre (kp Y)) ((derivedEtalePullback Λ (kp Y)).obj K)) ((derivedEtalePullback Λ Y.ι).obj (LocalisedObject t' K))}
    {θ : DerivedArrowOver (𝟙 Y.toScheme) 0 (LocalisedObject (t.pre (kp Y)) ((derivedEtalePullback Λ (kp Y)).obj K)) ((derivedEtalePullback Λ Y.ι).obj (LocalisedObject t K))}
    (hθ' : θ'.comp (DerivedArrowOver.cartesianArrow Y.ι (LocalisedObject t' K)) (kp Y) 0 =
      lo (s' := t'.pre (kp Y)) (s := t') ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow (kp Y) K))
    (hθ : θ.comp (DerivedArrowOver.cartesianArrow Y.ι (LocalisedObject t K)) (kp Y) 0 =
      lo (s' := t.pre (kp Y)) (s := t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow (kp Y) K)) :
    (θ'.comp ((pc F cF Y dj t').res K) (kp Y) 0).comp (TruncationPiece.lo (pc F cF Y dj t') (pc F cF Y dj t) (DerivedArrowOver.id K)) (kp Y) 0 =
      ((lo hPr (DerivedArrowOver.id ((derivedEtalePullback Λ (kp Y)).obj K))).comp θ (𝟙 _) 0).comp ((pc F cF Y dj t).res K) (kp Y) 0 := by
  have isL := (b.isLo (DerivedArrowOver.id K) hle hK hK _).2 rfl
  have hPr' : (t'.pre (kp Y)).ClosedPairMapsTo (kp Y) t := ⟨fun y hy => hPr.1 hy, fun y hy => hPr.2 hy⟩
  have e : (lo hPr (DerivedArrowOver.id ((derivedEtalePullback Λ (kp Y)).obj K))).comp
      (lo (s' := t.pre (kp Y)) (s := t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow (kp Y) K)) (kp Y) 0 =
      lo hPr' ((DerivedArrowOver.id _).comp (DerivedArrowOver.cartesianArrow (kp Y) K) (kp Y) 0) :=
    LocalizationCartesian.lo_comp (kp Y) (Category.id_comp _) hPr ⟨subset_rfl, subset_rfl⟩ hPr' (DerivedArrowOver.id _) (DerivedArrowOver.cartesianArrow (kp Y) K)
  refine isL (V := Y.toScheme) (𝟙 _) (𝟙 _) (Category.comp_id _).symm hPr' θ' _ hθ' ?_
  show ((lo hPr (DerivedArrowOver.id _)).comp θ (𝟙 _) 0).comp (DerivedArrowOver.cartesianArrow Y.ι (LocalisedObject t K)) (kp Y) 0 =
    lo hPr' ((DerivedArrowOver.cartesianArrow (kp Y) K).comp (DerivedArrowOver.id K) (kp Y) 0)
  rw [DerivedArrowOver.comp_assoc _ θ _ (Category.id_comp _) rfl rfl (add_zero 0) (add_zero 0) (add_zero 0), hθ, e, DerivedArrowOver.id_comp,
    DerivedArrowOver.comp_id]
end TriangleCommutativeSquare
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace TruncationPieceTriangle
open SubRestrictionTriangle TriangleOfSubArrow TriangleComparisonArrows TriangleCommutativeSquare MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
theorem tri_core (a : PieceBoundedness Λ) (b : PieceMapLinearity Λ) {F : Set X} (cF : IsClosed F) (Y : X.Opens) (dj : Disjoint F (Y : Set X))
    {t₁ t₂ t₃ : ClosedPair X} (h : TruncationPiece.IsPieceTriple (pc F cF Y dj t₁) (pc F cF Y dj t₂) (pc F cF Y dj t₃)) {K : D Λ X} (hK : Bdd K) :
    ∃ c, IsDist (TruncationPiece.lo (pc F cF Y dj t₂) (pc F cF Y dj t₁) (DerivedArrowOver.id K))
      (TruncationPiece.lo (pc F cF Y dj t₃) (pc F cF Y dj t₂) (DerivedArrowOver.id K)) c := by
  have ea : t₁.T = t₂.T := h.a
  have eb : t₃.T' = t₂.T' := h.b
  have ec : t₃.T = t₁.T' := h.c
  have u₁ : (t₂.pre (kp Y)).ClosedPairMapsTo (𝟙 Y.toScheme) (t₁.pre (kp Y)) :=
    ⟨fun y hy => show (kp Y).base y ∈ t₁.T from ea ▸ hy,
      fun y hy => show (kp Y).base y ∈ t₁.T' from h.le₁ _ (mem_Y y) hy⟩
  have u₂ : (t₃.pre (kp Y)).ClosedPairMapsTo (𝟙 Y.toScheme) (t₂.pre (kp Y)) :=
    ⟨fun y hy => show (kp Y).base y ∈ t₂.T from h.le₂ _ (mem_Y y) (ec ▸ hy),
      fun y hy => show (kp Y).base y ∈ t₂.T' from eb ▸ hy⟩
  have hT : (t₁.pre (kp Y)).T = (t₂.pre (kp Y)).T := by
    show (kp Y).base ⁻¹' t₁.T = (kp Y).base ⁻¹' t₂.T
    rw [ea]
  have hT' : (t₂.pre (kp Y)).T' = (t₃.pre (kp Y)).T' := by
    show (kp Y).base ⁻¹' t₂.T' = (kp Y).base ⁻¹' t₃.T'
    rw [eb]
  have h13 : (t₃.pre (kp Y)).T = (t₁.pre (kp Y)).T' := by
    show (kp Y).base ⁻¹' t₃.T = (kp Y).base ⁻¹' t₁.T'
    rw [ec]
  have hs := LocalizationExactTriple.sub_lo u₁ hT ((derivedEtalePullback Λ (kp Y)).obj K)
  have hr := LocalizationExactTriple.res_lo u₂ hT' ((derivedEtalePullback Λ (kp Y)).obj K)
  rw [h13] at hr
  obtain ⟨cY, hcY⟩ := tri_sub_res (t₁.pre (kp Y)).cT' hs hr
  obtain ⟨θ₁, hθ₁c, hθ₁⟩ := exists_θ Y t₁ K
  obtain ⟨θ₂, hθ₂c, hθ₂⟩ := exists_θ Y t₂ K
  obtain ⟨θ₃, hθ₃c, hθ₃⟩ := exists_θ Y t₃ K
  have bP₁ := hθ₁c.bdd (bounded_inner_of_pieceBoundedness a (pc F cF Y dj t₁) hK)
  have bP₂ := hθ₂c.bdd (bounded_inner_of_pieceBoundedness a (pc F cF Y dj t₂) hK)
  obtain ⟨L₁, L₂, L₃, TX, φ₁, φ₂, φ₃, AX, p₁, p₂, p₃⟩ := Tri.exists_push (Tri.mk _ _ cY hcY) (kp Y) bP₁ bP₂
  obtain ⟨σ₁, hσ₁, kσ₁⟩ := exists_σ a (pc F cF Y dj t₁) hK θ₁ hθ₁c φ₁ p₁
  obtain ⟨σ₂, hσ₂, kσ₂⟩ := exists_σ a (pc F cF Y dj t₂) hK θ₂ hθ₂c φ₂ p₂
  obtain ⟨σ₃, hσ₃, kσ₃⟩ := exists_σ a (pc F cF Y dj t₃) hK θ₃ hθ₃c φ₃ p₃
  have qA := sq b hK (le₂₁ h) u₁ hθ₂ hθ₁
  have qB := sq b hK (le₃₂ h) u₂ hθ₃ hθ₂
  have wa : TX.a.comp σ₁ (𝟙 X) 0 = σ₂.comp (TruncationPiece.lo (pc F cF Y dj t₂) (pc F cF Y dj t₁) (DerivedArrowOver.id K)) (𝟙 X) 0 := by
    apply (p₂.bij (𝟙 X) (kp Y) (Category.comp_id _) 0 0 (add_zero 0) _).1
    simp only
    rw [← DerivedArrowOver.comp_assoc φ₂ TX.a σ₁ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
      (add_zero 0) (add_zero 0), ← AX.a, DerivedArrowOver.comp_assoc _ φ₁ σ₁ (Category.id_comp _) (Category.comp_id _)
      (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), kσ₁,
      ← DerivedArrowOver.comp_assoc φ₂ σ₂ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0)
      (add_zero 0), kσ₂]
    exact (qA.trans (DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) rfl rfl (add_zero 0) (add_zero 0) (add_zero 0))).symm
  have wb : TX.b.comp σ₂ (𝟙 X) 0 = σ₃.comp (TruncationPiece.lo (pc F cF Y dj t₃) (pc F cF Y dj t₂) (DerivedArrowOver.id K)) (𝟙 X) 0 := by
    apply (p₃.bij (𝟙 X) (kp Y) (Category.comp_id _) 0 0 (add_zero 0) _).1
    simp only
    rw [← DerivedArrowOver.comp_assoc φ₃ TX.b σ₂ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
      (add_zero 0) (add_zero 0), ← AX.b, DerivedArrowOver.comp_assoc _ φ₂ σ₂ (Category.id_comp _) (Category.comp_id _)
      (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), kσ₂,
      ← DerivedArrowOver.comp_assoc φ₃ σ₃ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0)
      (add_zero 0), kσ₃]
    exact (qB.trans (DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) rfl rfl (add_zero 0) (add_zero 0) (add_zero 0))).symm
  exact tri_of_sub (S := F) cF TX hσ₁ hσ₂ hσ₃ wa wb
end TruncationPieceTriangle
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace PieceBoundedVanishing
open SubRestrictionTriangle TriangleOfSubArrow TriangleComparisonArrows TriangleCommutativeSquare MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
theorem bounded_object_of_pieceBoundedness (a : PieceBoundedness Λ) (s : TruncationPiece X) {K : D Λ X} (hK : Bdd K) : Bdd (s.ob K) := by
  obtain ⟨n, hn⟩ := hK
  exact ⟨n, (a.bdd s n hn).1⟩
theorem van_mono {K : D Λ X} {S T : Set X} (h : VanOn K T) (hs : S ⊆ T) : VanOn K S := fun x hx => h x (hs hx)
theorem localisation_vanishes_on_compl (t : ClosedPair X) (K : D Λ X) : VanOn (LocalisedObject t K) t.Tᶜ := fun x hx => by
  by_cases hx' : x.pt ∈ t.T'
  · exact (lc t K).hι.1 x hx'
  · exact cpt_isZero_of_isCartesianOfDegree ((lc t K).hι.2 x hx') ((lc t K).hρ.1 x hx)
theorem piece_object_vanishes_on_union (a : PieceBoundedness Λ) (s : TruncationPiece X) {K : D Λ X} (hK : Bdd K) :
    VanOn (s.ob K) (s.F ∪ ((s.Y : Set X) ∩ s.t.T')) := by
  rintro x (hx | ⟨hY, hT⟩)
  · exact (a.out s K).1 x hx
  · obtain ⟨x', hx'⟩ := res_factor_open s.Y.ι x (by rw [Scheme.Opens.range_ι]; exact hY)
    have c1 : ((DerivedArrowOver.cartesianArrow x' (s.inn K)).comp (s.res K) (x' ≫ s.Y.ι) 0).IsCartesianOfDegree :=
      DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (a.res s hK) _ _
    have c2 : ((DerivedArrowOver.cartesianArrow x' (s.inn K)).comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) (x' ≫ s.Y.ι) 0).IsCartesianOfDegree :=
      DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
    have z : IsZero ((derivedEtalePullback Λ (x' ≫ s.Y.ι)).obj (LocalisedObject s.t K)) := by
      rw [hx']
      exact (lc s.t K).hι.1 x hT
    have z' := cpt_isZero_of_isCartesianOfDegree c1 (isZero_of_isCartesianOfDegree_of_isZero_pullback c2 z)
    rw [hx'] at z'
    exact z'
end PieceBoundedVanishing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace PieceTriangleNaturality
open SubRestrictionTriangle TriangleOfSubArrow TriangleComparisonArrows TriangleCommutativeSquare TruncationPieceTriangle PieceBoundedVanishing MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
theorem tri (a : PieceBoundedness Λ) (b : PieceMapLinearity Λ) {s₁ s₂ s₃ : TruncationPiece X} {K : D Λ X} (h : TruncationPiece.IsPieceTriple s₁ s₂ s₃) (hK : Bdd K) :
    ∃ c, IsDist (TruncationPiece.lo s₂ s₁ (DerivedArrowOver.id K)) (TruncationPiece.lo s₃ s₂ (DerivedArrowOver.id K)) c := by
  obtain ⟨F₁, cF₁, Y₁, dj₁, t₁⟩ := s₁
  obtain ⟨F₂, cF₂, Y₂, dj₂, t₂⟩ := s₂
  obtain ⟨F₃, cF₃, Y₃, dj₃, t₃⟩ := s₃
  have e1 : F₁ = F₂ := h.F₁
  have e3 : F₃ = F₂ := h.F₃
  have e4 : Y₁ = Y₂ := h.Y₁
  have e5 : Y₃ = Y₂ := h.Y₃
  subst e1 e3 e4 e5
  exact tri_core a b _ _ _ h hK
theorem zero_m1 (a : PieceBoundedness Λ) {Y : SmallScheme₂} {g : Y ⟶ X} {s₁ s₂ s₃ : TruncationPiece X} {s₃' : TruncationPiece Y} {K : D Λ X} {K' : D Λ Y}
    (h : TruncationPiece.IsPieceTriple s₁ s₂ s₃) (l₃ : s₃'.TruncationPieceLeOver g s₃) (hK' : Bdd K') (hK : Bdd K)
    (y : DerivedArrowOver g (-1) (s₃'.ob K') (s₁.ob K)) : y = 0 := by
  have hv : VanOn ((derivedEtalePullback Λ g).obj (s₁.ob K)) s₃'.F := by
    have := VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree g (s₁.ob K)) (van_mono (piece_object_vanishes_on_union a s₁ hK) Set.subset_union_left)
    refine van_mono this fun z hz => ?_
    have e := (l₃ z).1 hz
    rw [h.F₃, ← h.F₁] at e
    exact e
  apply (a.adj s₃' g (-1) (s₁.ob K) hK' hv).1
  simp only [DerivedArrowOver.comp_zero]
  have hP : VanOn (s₃'.inn K') (s₃'.Y.ι ⁻¹' s₃'.t.T)ᶜ := by
    have := VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree s₃'.Y.ι (LocalisedObject s₃'.t K')) (localisation_vanishes_on_compl s₃'.t K')
    rwa [Set.preimage_compl] at this
  refine DerivedArrowOver.eq_zero_of_van _ (s₃'.t.cT.preimage s₃'.Y.ι.base.hom.continuous) hP (piece_object_vanishes_on_union a s₁ hK) ?_
  intro z hz
  have hw : s₃'.Y.ι z ∈ s₃'.Y := (Scheme.Opens.range_ι s₃'.Y).subset ⟨z, rfl⟩
  show (s₃'.Y.ι ≫ g) z ∈ s₁.F ∪ ((s₁.Y : Set X) ∩ s₁.t.T')
  rw [Scheme.Hom.comp_apply]
  by_cases hF : g (s₃'.Y.ι z) ∈ s₃.F
  · left
    rw [h.F₁, ← h.F₃]
    exact hF
  · obtain ⟨hY, hT, -⟩ := (l₃ _).2 hw hF
    right
    refine ⟨?_, ?_⟩
    · have e : (s₁.Y : Set X) = s₃.Y := by rw [h.Y₁, h.Y₃]
      rw [e]
      exact hY
    · rw [← h.c]
      exact hT hz
theorem nat (a : PieceBoundedness Λ) (b : PieceMapLinearity Λ) {Y : SmallScheme₂} {g : Y ⟶ X} {s₁ s₂ s₃ : TruncationPiece X} {s₁' s₂' s₃' : TruncationPiece Y} {K : D Λ X}
    {K' : D Λ Y} (φ : DerivedArrowOver g 0 K' K) (c : DerivedArrowOver (𝟙 X) 1 (s₁.ob K) (s₃.ob K)) (c' : DerivedArrowOver (𝟙 Y) 1 (s₁'.ob K') (s₃'.ob K'))
    (h : TruncationPiece.IsPieceTriple s₁ s₂ s₃) (h' : TruncationPiece.IsPieceTriple s₁' s₂' s₃') (l₁ : s₁'.TruncationPieceLeOver g s₁) (l₂ : s₂'.TruncationPieceLeOver g s₂) (l₃ : s₃'.TruncationPieceLeOver g s₃)
    (hK' : Bdd K') (hK : Bdd K) (hc : IsDist (TruncationPiece.lo s₂ s₁ (DerivedArrowOver.id K)) (TruncationPiece.lo s₃ s₂ (DerivedArrowOver.id K)) c)
    (hc' : IsDist (TruncationPiece.lo s₂' s₁' (DerivedArrowOver.id K')) (TruncationPiece.lo s₃' s₂' (DerivedArrowOver.id K')) c') :
    c'.comp (TruncationPiece.lo s₃' s₃ φ) g 1 = (TruncationPiece.lo s₁' s₁ φ).comp c g 1 := by
  have ha : (TruncationPiece.lo s₂' s₁' (DerivedArrowOver.id K')).comp (TruncationPiece.lo s₁' s₁ φ) g 0 =
      (TruncationPiece.lo s₂' s₂ φ).comp (TruncationPiece.lo s₂ s₁ (DerivedArrowOver.id K)) g 0 := by
    rw [b.comp g (Category.id_comp g) (add_zero 0) (DerivedArrowOver.id K') φ (le₂₁ h') l₁ hK' hK' hK,
      b.comp g (Category.comp_id g) (add_zero 0) φ (DerivedArrowOver.id K) l₂ (le₂₁ h) hK' hK hK, DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
  have hb : (TruncationPiece.lo s₃' s₂' (DerivedArrowOver.id K')).comp (TruncationPiece.lo s₂' s₂ φ) g 0 =
      (TruncationPiece.lo s₃' s₃ φ).comp (TruncationPiece.lo s₃ s₂ (DerivedArrowOver.id K)) g 0 := by
    rw [b.comp g (Category.id_comp g) (add_zero 0) (DerivedArrowOver.id K') φ (le₃₂ h') l₂ hK' hK' hK,
      b.comp g (Category.comp_id g) (add_zero 0) φ (DerivedArrowOver.id K) l₃ (le₃₂ h) hK' hK hK, DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
  obtain ⟨Ψ₃, AR⟩ := Tri.complete₃ (T := Tri.mk _ _ c' hc') (T' := Tri.mk _ _ c hc) _ _ ha
  have arb : (TruncationPiece.lo s₃' s₂' (DerivedArrowOver.id K')).comp (TruncationPiece.lo s₂' s₂ φ) g 0 = Ψ₃.comp (TruncationPiece.lo s₃ s₂ (DerivedArrowOver.id K)) g 0 := AR.b
  have arc : c'.comp Ψ₃ g 1 = (TruncationPiece.lo s₁' s₁ φ).comp c g 1 := AR.c
  have hD : (TruncationPiece.lo s₃' s₃ φ - Ψ₃).comp (TruncationPiece.lo s₃ s₂ (DerivedArrowOver.id K)) g 0 = 0 := by
    rw [sub_eq_add_neg, DerivedArrowOver.add_comp, ← neg_one_smul Λ Ψ₃, DerivedArrowOver.smul_comp, ← hb, arb, neg_one_smul, add_neg_cancel]
  obtain ⟨y, hy⟩ := (Tri.mk _ _ c hc).triangle_coexact_third g (-1) 0 (by norm_num) _ _ hD
  rw [zero_m1 a h l₃ hK' hK y, DerivedArrowOver.zero_comp] at hy
  have e : TruncationPiece.lo s₃' s₃ φ = Ψ₃ := sub_eq_zero.1 hy.symm
  rw [e]
  exact arc
end PieceTriangleNaturality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
variable {Λ : Type} [CommRing Λ]
theorem pcD (a : PieceBoundedness Λ) (b : PieceMapLinearity Λ) : PieceTriangleData Λ :=
  ⟨fun h hK => PieceTriangleNaturality.tri a b h hK,
    fun φ c c' h h' l₁ l₂ l₃ hK' hK hc hc' => PieceTriangleNaturality.nat a b φ c c' h h' l₁ l₂ l₃ hK' hK hc hc'⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def HasTransversalTangentAtZeros {κ : Type} [Field κ] {Y : SmallScheme₂} (g : Y ⟶ Sp κ) (t : Γ(Y, ⊤)) : Prop :=
  ∀ x : Sp κ ⟶ Y, x ≫ g = 𝟙 _ → x (closedPoint κ) ∉ Y.basicOpen t →
    ∃ ξ : Sp (DualNumber κ) ⟶ Y, ξ ≫ g = specMapOfRingHom₂ (algebraMap κ _) ∧
      specMapOfRingHom₂ (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫ ξ = x ∧ fn ξ t ≠ 0
def SmoothDivisorPurity : Prop := ∀ (k : ℕ) [Coef Λ l k] (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ (n : ℕ) ⦃Y : SmallScheme₂⦄ [IsQuasiCompactSeparated Y]
  (g : Y ⟶ Sp κ) [SmoothOfRelativeDimension n g] (t : Γ(Y, ⊤)), HasTransversalTangentAtZeros g t → ∀ {ζ : Γ(Y, ⊤)} (hζ : Prim (l ^ k) ζ)
  ⦃P : D Λ Y⦄ (ρ : DerivedArrowOver (𝟙 Y) 0 P (done Λ Y)) (hρ : IsRes (SectionZeroSet t) ρ) (M : D Λ Y) (a b : ℤ), M.IsGE a → M.IsLE b →
  VanOn M (SectionZeroSet t)ᶜ → ∀ m : ℤ, Function.Bijective fun c : DerivedArrowOver (𝟙 Y) m P M => (kummerGysinArrow (l ^ k) hζ t hρ).comp c (𝟙 Y) (2 + m)
def FiniteEtaleTraceCompatibility : Prop := ∀ (k : ℕ) [Coef Λ l k] (κ : Type) [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ) (n : ℕ)
  ⦃X U V Ub : SmallScheme₂⦄ (f : X ⟶ Sp κ) [IsProper f], UniversalPushforwardBaseChange Λ f → ∀ (fb : Ub ⟶ Sp κ) [IsProper fb], UniversalPushforwardBaseChange Λ fb →
  ∀ (j : V ⟶ X) [IsOpenImmersion j] [SmoothOfRelativeDimension n (j ≫ f)] (i : U ⟶ Ub) [IsOpenImmersion i]
  [SmoothOfRelativeDimension n (i ≫ fb)] (pb : Ub ⟶ X) (hf : pb ≫ f = fb) (p : U ⟶ V) [IsFinite p] [Etale p] (hpb : i ≫ pb = p ≫ j),
  pb ⁻¹' Set.range j = Set.range i → UniversalPushforwardBaseChange Λ pb →
  ∀ ⦃JV JU : D Λ X⦄ ⦃JUb : D Λ Ub⦄ (eV : DerivedArrowOver j 0 (done Λ V) JV) (eU : DerivedArrowOver i 0 (done Λ U) JUb), eV.IsExt0 → eU.IsExt0 →
  ∀ (φ : DerivedArrowOver pb 0 JUb JU), φ.IsPush → ∀ (τ : DerivedArrowOver (𝟙 X) 0 JV JU) ⦃P₀ : D Λ V⦄ (φ₀ : DerivedArrowOver p 0 (done Λ U) P₀) (τ₀ : DerivedArrowOver (𝟙 V) 0 (done Λ V) P₀)
    (β : DerivedArrowOver j 0 P₀ JU), φ₀.IsPush → IsTr φ₀ τ₀ → β.IsCartesianOfDegree → eU.comp φ (i ≫ pb) 0 = φ₀.comp β (i ≫ pb) 0 (by rw [hpb]) →
    eV.comp τ j 0 = τ₀.comp β j 0 →
  ∀ (tV : EtaleHypercohomology JV (2 * n) →ₗ[Λ] Λ) (tU : EtaleHypercohomology JUb (2 * n) →ₗ[Λ] Λ), Norm (l ^ k) hζ f eV n tV → Norm (l ^ k) hζ fb eU n tU →
    PerfOn (Set.range i) tU → ∀ w : EtaleHypercohomology JU (2 * n), tV (τ.act w (2 * n)) = tU (φ.act w (2 * n))
def SpecializationOfFunctional : Prop := ∀ (k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K],
  IsUnit (l : O) → ∀ {ζ : O} (hζ : Prim (l ^ k) ζ) (n : ℕ) ⦃X V Xs Xe : SmallScheme₂⦄ (f : X ⟶ Sp O), IsProj f →
  ∀ (j : V ⟶ X) [IsOpenImmersion j] [SmoothOfRelativeDimension n (j ≫ f)]
  (is : Xs ⟶ X) (fs : Xs ⟶ Sp (ResidueField O)) (sqs : IsPullback is fs f (specMapOfRingHom₂ (residue O)))
  (ie : Xe ⟶ X) (fe : Xe ⟶ Sp K) (sqe : IsPullback ie fe f (specMapOfRingHom₂ (algebraMap O K)))
  ⦃Vs Ve : SmallScheme₂⦄ (js : Vs ⟶ Xs) (jse : Vs ⟶ V) (specialOpenSquare : IsPullback jse js j is) (je : Ve ⟶ Xe) (jee : Ve ⟶ V)
  (sqw : IsPullback jee je j ie) [IsOpenImmersion js] [IsOpenImmersion je]
  ⦃J : D Λ X⦄ ⦃Js : D Λ Xs⦄ ⦃Je : D Λ Xe⦄ (e : DerivedArrowOver j 0 (done Λ V) J) (es : DerivedArrowOver js 0 (done Λ Vs) Js)
  (ee : DerivedArrowOver je 0 (done Λ Ve) Je), e.IsExt0 → es.IsExt0 → ee.IsExt0 →
  ∀ (as : DerivedArrowOver is 0 Js J) (ae : DerivedArrowOver ie 0 Je J), es.comp as (js ≫ is) 0 = (DerivedArrowOver.u jse).comp e (js ≫ is) 0 (by rw [specialOpenSquare.w]) →
    ee.comp ae (je ≫ ie) 0 = (DerivedArrowOver.u jee).comp e (je ≫ ie) 0 (by rw [sqw.w]) →
  ∀ (ts : EtaleHypercohomology Js (2 * n) →ₗ[Λ] Λ) (te : EtaleHypercohomology Je (2 * n) →ₗ[Λ] Λ),
    Norm (l ^ k) (hζ.map (residue O)) fs es n ts → Norm (l ^ k) (hζ.map (algebraMap O K)) fe ee n te →
    PerfOn (Set.range je) te → ∀ w : EtaleHypercohomology J (2 * n), ts (as.act w (2 * n)) = te (ae.act w (2 * n))
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def LiftOfObstructionVanishing : Prop := ∀ ⦃Y : SmallScheme₂⦄ ⦃N L R Φ₁ Φ₂ Φ₃ : D Λ Y⦄ (T : Tri N L R) (T' : Tri Φ₁ Φ₂ Φ₃)
  (u : DerivedArrowOver (𝟙 Y) 0 L Φ₂) (v : DerivedArrowOver (𝟙 Y) 0 R Φ₃), T.b.comp u (𝟙 Y) 0 = v.comp T'.b (𝟙 Y) 0 →
  u.comp T'.a (𝟙 Y) 0 = 0 → (∀ c : DerivedArrowOver (𝟙 Y) (-1) R Φ₁, c = 0) →
  ∃ x : DerivedArrowOver (𝟙 Y) 0 L Φ₃, T.b.comp x (𝟙 Y) 0 = v
def ShLoc : Prop := ∀ (k : ℕ) [Coef Λ l k] (κ : Type) [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ) (n : ℕ)
  ⦃X X' V V' G Γ : SmallScheme₂⦄ (f : X ⟶ Sp κ) (f' : X' ⟶ Sp κ) [IsProper f] [IsProper f'], UniversalPushforwardBaseChange Λ f → UniversalPushforwardBaseChange Λ f' →
  ∀ (j : V ⟶ X) (j' : V' ⟶ X') [IsOpenImmersion j] [IsOpenImmersion j'] [SmoothOfRelativeDimension n (j ≫ f)]
  [SmoothOfRelativeDimension n (j' ≫ f')] (p₁ : G ⟶ X') (p₂ : G ⟶ X), p₁ ≫ f' = p₂ ≫ f → UniversalPushforwardBaseChange Λ p₁ → UniversalPushforwardBaseChange Λ p₂ →
  ∀ (jΓ : Γ ⟶ G) [IsOpenImmersion jΓ] (q₁ : Γ ⟶ V') (q₂ : Γ ⟶ V), jΓ ≫ p₁ = q₁ ≫ j' → jΓ ≫ p₂ = q₂ ≫ j →
    Set.range jΓ = p₁ ⁻¹' Set.range j' ∩ p₂ ⁻¹' Set.range j →
  ∀ (t' : Γ(V', ⊤)) (t : Γ(V, ⊤)), HasTransversalTangentAtZeros (j' ≫ f') t' → HasTransversalTangentAtZeros (j ≫ f) t →
    (∀ z : Γ, q₁ z ∈ SectionZeroSet t' ↔ q₂ z ∈ SectionZeroSet t) →
  ∀ ⦃JV : D Λ X⦄ ⦃JV' : D Λ X'⦄ ⦃JG : D Λ G⦄ (eV : DerivedArrowOver j 0 (done Λ V) JV) (eV' : DerivedArrowOver j' 0 (done Λ V') JV')
    (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG), eV.IsExt0 → eV'.IsExt0 → eG.IsExt0 →
  ∀ ⦃P : D Λ X⦄ ⦃P' : D Λ X'⦄ (φ : DerivedArrowOver p₂ 0 JG P) (φ' : DerivedArrowOver p₁ 0 JG P'), φ.IsPush → φ'.IsPush →
  ∀ (u : DerivedArrowOver (𝟙 X) 0 JV P) (u' : DerivedArrowOver (𝟙 X') 0 JV' P') (tV : EtaleHypercohomology JV (2 * n) →ₗ[Λ] Λ) (tV' : EtaleHypercohomology JV' (2 * n) →ₗ[Λ] Λ),
    Norm (l ^ k) hζ f eV n tV → Norm (l ^ k) hζ f' eV' n tV' → PerfOn (Set.range j) tV → PerfOn (Set.range j') tV' →
    (∀ (w₂ : EtaleHypercohomology P (2 * n)) (w₁ : EtaleHypercohomology P' (2 * n)), φ.act w₂ (2 * n) = φ'.act w₁ (2 * n) →
      tV (u.act w₂ (2 * n)) = tV' (u'.act w₁ (2 * n))) →
  ∀ ⦃Q' : D Λ X'⦄ (ρ' : DerivedArrowOver (𝟙 X') 0 Q' JV'), IsRes (j' '' SectionZeroSet t') ρ' → ρ'.comp u' (𝟙 X') 0 = 0 →
  ∀ ⦃QΓ : D Λ Γ⦄ (ρΓ : DerivedArrowOver (𝟙 Γ) 0 QΓ (done Λ Γ)) (hρΓ : IsRes (SectionZeroSet (fn q₁ t')) ρΓ) (hζΓ : Prim (l ^ k) (cn (q₁ ≫ j' ≫ f') ζ))
    ⦃QG : D Λ G⦄ (eQ : DerivedArrowOver jΓ 0 QΓ QG), eQ.IsExt0 → ∀ (θG : DerivedArrowOver (𝟙 G) 2 JG QG),
    (kummerGysinArrow (l ^ k) hζΓ (fn q₁ t') hρΓ).comp eQ jΓ 2 = eG.comp θG jΓ 2 →
  ∀ ⦃PZ : D Λ X⦄ (φZ : DerivedArrowOver p₂ 0 QG PZ), φZ.IsPush → PZ.IsLE 0 → ∀ (θ : DerivedArrowOver (𝟙 X) 2 P PZ), φ.comp θ p₂ 2 = θG.comp φZ p₂ 2 →
    u.comp θ (𝟙 X) 2 = 0
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂}
def chosenDerivedPushMap (f : X ⟶ Y) {K K' : D Λ X} (a : DerivedArrowOver (𝟙 X) 0 K K') : DerivedArrowOver (𝟙 Y) 0 (chosenDerivedPush f K) (chosenDerivedPush f K') :=
  Classical.epsilon fun r => (derivedPushArrow f K).comp r f 0 = a.comp (derivedPushArrow f K') f 0
def pullbackArrow₃ (f : X ⟶ Y) {K K' : D Λ Y} (a : DerivedArrowOver (𝟙 Y) 0 K K') : DerivedArrowOver (𝟙 X) 0 ((derivedEtalePullback Λ f).obj K) ((derivedEtalePullback Λ f).obj K') :=
  Classical.epsilon fun r => r.comp (DerivedArrowOver.cartesianArrow f K') f 0 = (DerivedArrowOver.cartesianArrow f K).comp a f 0
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable (Λ) in
def WeightedCorrespondence.pullbackNearbyCyclesArrow {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) : DerivedArrowOver (𝟙 γ.C.M) 0 (γ.C.Ψ Λ) ((derivedEtalePullback Λ γ.c₁).obj (A'.Ψ Λ)) :=
  Classical.epsilon fun r => r.comp (DerivedArrowOver.cartesianArrow γ.c₁ (A'.Ψ Λ)) γ.c₁ 0 = psi Λ γ.c₁ γ.d₁ γ.w₁
variable (Λ) in
def WeightedCorrespondence.trA {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) : DerivedArrowOver (𝟙 A.M) 0 (A.Ψ Λ) (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj (A'.Ψ Λ))) :=
  (γ.tr Λ).comp (chosenDerivedPushMap γ.c₂ (γ.pullbackNearbyCyclesArrow Λ)) (𝟙 A.M) 0
variable (Λ) in
def WeightedCorrespondence.opA {A : IntegralModel₂ O K} (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M) :
    DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ)))) :=
  let X := (s.pre γ.c₂).ob (γ.C.Ψ Λ)
  let pullP' : DerivedArrowOver (𝟙 γ.C.M) 0 X ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ))) := Classical.epsilon fun r =>
    r.comp (DerivedArrowOver.cartesianArrow γ.c₁ (s.ob (A.Ψ Λ))) γ.c₁ 0 (Category.id_comp _) (add_zero 0) = TruncationPiece.lo (s.pre γ.c₂) s (psi Λ γ.c₁ γ.d₁ γ.w₁)
  let ν : DerivedArrowOver (𝟙 A.M) 0 (chosenDerivedPush γ.c₂ X) (s.ob (γ.PP Λ)) := Classical.epsilon fun r =>
    (derivedPushArrow γ.c₂ X).comp r γ.c₂ 0 (Category.comp_id _) (add_zero 0) = TruncationPiece.lo (s.pre γ.c₂) s (derivedPushArrow γ.c₂ (γ.C.Ψ Λ))
  let μ : DerivedArrowOver (𝟙 A.M) 0 (s.ob (γ.PP Λ)) (chosenDerivedPush γ.c₂ X) := Classical.epsilon fun r =>
    ν.comp r (𝟙 A.M) 0 (Category.id_comp _) (add_zero 0) = DerivedArrowOver.id _ ∧ r.comp ν (𝟙 A.M) 0 (Category.id_comp _) (add_zero 0) = DerivedArrowOver.id _
  ((TruncationPiece.lo s s (γ.tr Λ)).comp μ (𝟙 A.M) 0 (Category.id_comp _) (add_zero 0)).comp (chosenDerivedPushMap γ.c₂ pullP') (𝟙 A.M) 0 (Category.id_comp _) (add_zero 0)
def frS {G Γ G' W : SmallScheme₂} {jΓ : Γ ⟶ G} {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) {g' : G' ⟶ G} {J' : D Λ G'}
    (ψ : DerivedArrowOver g' 0 J' JG) (a : W ⟶ Γ) (a' : W ⟶ G') (h : a' ≫ g' = a ≫ jΓ) : DerivedArrowOver a' 0 (done Λ W) J' :=
  Classical.epsilon fun r => r.comp ψ (a ≫ jΓ) 0 h = (DerivedArrowOver.u a).comp eG (a ≫ jΓ) 0
def IsStalkWeight {G Γ : SmallScheme₂} {p : G ⟶ X} (jΓ : Γ ⟶ G) {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) {P K : D Λ X}
    (φ : DerivedArrowOver p 0 JG P) (u : DerivedArrowOver (𝟙 X) 0 K P) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ X) (ε : DerivedArrowOver x 0 (done Λ (Sp Ω)) K)
    (m : (Sp Ω ⟶ Γ) → Λ) : Prop :=
  ∀ ⦃G' : SmallScheme₂⦄ ⦃g' : G' ⟶ G⦄ ⦃p' : G' ⟶ Sp Ω⦄ ⦃J' : D Λ G'⦄ ⦃P' : D Λ (Sp Ω)⦄ (φ' : DerivedArrowOver p' 0 J' P') (ψ : DerivedArrowOver g' 0 J' JG)
    (χ : DerivedArrowOver x 0 P' P), IsBC φ' φ ψ χ → ∀ τ' : DerivedArrowOver (𝟙 _) 0 (done Λ (Sp Ω)) P', τ'.comp χ x 0 = ε.comp u x 0 →
    ∀ w : EtaleHypercohomology P' 0, τ'.act w 0 = ∑ᶠ a : {a : Sp Ω ⟶ Γ // ∃ a' : Sp Ω ⟶ G', a' ≫ p' = 𝟙 _ ∧ a' ≫ g' = a ≫ jΓ},
      m a.1 • (frS eG ψ a.1 (Classical.choose a.2) (Classical.choose_spec a.2).2).act (φ'.act w 0) 0
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def ShY : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s : TruncationPiece A.M) (Z : Set A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], A.HasProperBaseChange Λ → IsClosed Z → Z ⊆ A.sp → DivLoc A s.Y Z → s.F ⊆ A.sp →
  A.spᶜ ⊆ s.Y → s.t = spP A → γ.Adm s s → γ.HasFiniteTargets s.Y s.Y → γ.flip.HasFiniteTargets s.Y s.Y →
  (∀ y' y, γ.Rel y' y → y'.red.pt ∈ s.Y → y.red.pt ∈ s.Y → (y'.red.pt ∈ Z ↔ y.red.pt ∈ Z)) →
  (∀ y' : A.Pt, y'.red.pt ∈ s.Y → y'.red.pt ∈ Z → ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.Y →
    (γ.kh (Finsupp.single y' 1)).mapDomain Pt.red x = 0) →
  ∀ ⦃M : D Λ A.M⦄ (β : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) M), Bdd M → VanOn M (Z ∩ s.Y)ᶜ →
    (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (A.Ψ Λ))).comp ((γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ (pullbackArrow₃ γ.c₁ β)) (𝟙 _) 0) s.Y.ι 0 = 0
variable {Λ}
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable (Λ) in
def IntegralModel₂.eta (A : IntegralModel₂ O K) : DerivedArrowOver (𝟙 A.M) 0 (A.Ψ Λ) (done Λ A.M) :=
  Classical.epsilon fun η => (A.φΨ Λ).comp η A.g 0 = DerivedArrowOver.u A.g
variable (Λ) in
def IntegralModel₂.frm (A : IntegralModel₂ O K) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ A.M) : DerivedArrowOver x 0 (done Λ (Sp Ω)) (A.Ψ Λ) :=
  Classical.epsilon fun e => e.comp (A.eta Λ) x 0 = DerivedArrowOver.u x
variable (Λ) in
def WeightedCorrespondence.uC {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) : DerivedArrowOver (𝟙 A.M) 0 (A.Ψ Λ) (chosenDerivedPush γ.c₂ (done Λ γ.C.M)) :=
  (γ.tr Λ).comp (chosenDerivedPushMap γ.c₂ (γ.C.eta Λ)) (𝟙 A.M) 0
variable (Λ) in
def WeightedCorrespondence.uC' {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) : DerivedArrowOver (𝟙 A'.M) 0 (A'.Ψ Λ) (chosenDerivedPush γ.c₁ (done Λ γ.C.M)) := γ.flip.uC Λ
def WeightedCorrespondence.Γo {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (V' : A'.M.Opens) (V : A.M.Opens) : γ.C.M.Opens := γ.c₂ ⁻¹ᵁ V ⊓ γ.c₁ ⁻¹ᵁ V'
structure LocalCompactificationData (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (V V' : A.M.Opens) where
  X : SmallScheme₂
  f : X ⟶ Sp O
  pf : IsProj f
  j : V.toScheme ⟶ X
  [oj : IsOpenImmersion j]
  hj : j ≫ f = V.ι ≫ A.f
  X' : SmallScheme₂
  f' : X' ⟶ Sp O
  pf' : IsProj f'
  j' : V'.toScheme ⟶ X'
  [oj' : IsOpenImmersion j']
  hj' : j' ≫ f' = V'.ι ≫ A.f
  G : SmallScheme₂
  p₁ : G ⟶ X'
  p₂ : G ⟶ X
  hp : p₁ ≫ f' = p₂ ≫ f
  [pr₁ : IsProper p₁]
  [pr₂ : IsProper p₂]
  pb₁ : UniversalPushforwardBaseChange Λ p₁
  pb₂ : UniversalPushforwardBaseChange Λ p₂
  jΓ : (γ.Γo V' V).toScheme ⟶ G
  [oΓ : IsOpenImmersion jΓ]
  q₁ : (γ.Γo V' V).toScheme ⟶ V'.toScheme
  q₂ : (γ.Γo V' V).toScheme ⟶ V.toScheme
  hq₁ : q₁ ≫ V'.ι = (γ.Γo V' V).ι ≫ γ.c₁
  hq₂ : q₂ ≫ V.ι = (γ.Γo V' V).ι ≫ γ.c₂
  h₁ : jΓ ≫ p₁ = q₁ ≫ j'
  h₂ : jΓ ≫ p₂ = q₂ ≫ j
  rng : Set.range jΓ = p₁ ⁻¹' Set.range j' ∩ p₂ ⁻¹' Set.range j
  JV : D Λ X
  eV : DerivedArrowOver j 0 (done Λ V.toScheme) JV
  hV : eV.IsExt0
  JV' : D Λ X'
  eV' : DerivedArrowOver j' 0 (done Λ V'.toScheme) JV'
  hV' : eV'.IsExt0
  JG : D Λ G
  eG : DerivedArrowOver jΓ 0 (done Λ (γ.Γo V' V).toScheme) JG
  hG : eG.IsExt0
  P : D Λ X
  φ : DerivedArrowOver p₂ 0 JG P
  hφ : φ.IsPush
  P' : D Λ X'
  φ' : DerivedArrowOver p₁ 0 JG P'
  hφ' : φ'.IsPush
  u : DerivedArrowOver (𝟙 X) 0 JV P
  u' : DerivedArrowOver (𝟙 X') 0 JV' P'
  JC : D Λ γ.C.M
  eC : DerivedArrowOver (γ.Γo V' V).ι 0 (done Λ (γ.Γo V' V).toScheme) JC
  hC : eC.IsExt0
  κC : DerivedArrowOver (𝟙 γ.C.M) 0 (done Λ γ.C.M) JC
  hκC : IsKap (γ.Γo V' V).ι (Category.comp_id _) (DerivedArrowOver.id (done Λ γ.C.M)) eC κC
  wt : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ V.toScheme), ∃ m : (Sp Ω ⟶ (γ.Γo V' V).toScheme) → Λ,
    IsStalkWeight (γ.Γo V' V).ι eC (derivedPushArrow γ.c₂ JC) ((γ.uC Λ).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) (x ≫ V.ι) (A.frm Λ (x ≫ V.ι)) m ∧
    IsStalkWeight jΓ eG φ u (x ≫ j) ((DerivedArrowOver.u x).comp eV (x ≫ j) 0) m
  wt' : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ V'.toScheme), ∃ m : (Sp Ω ⟶ (γ.Γo V' V).toScheme) → Λ,
    IsStalkWeight (γ.Γo V' V).ι eC (derivedPushArrow γ.c₁ JC) ((γ.uC' Λ).comp (chosenDerivedPushMap γ.c₁ κC) (𝟙 _) 0) (x ≫ V'.ι) (A.frm Λ (x ≫ V'.ι)) m ∧
    IsStalkWeight jΓ eG φ' u' (x ≫ j') ((DerivedArrowOver.u x).comp eV' (x ≫ j') 0) m
attribute [instance] LocalCompactificationData.oj LocalCompactificationData.oj' LocalCompactificationData.pr₁ LocalCompactificationData.pr₂ LocalCompactificationData.oΓ
variable (Λ)
def LcEx : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s : TruncationPiece A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], A.HasProperBaseChange Λ → A.spᶜ ⊆ s.Y → s.F ⊆ A.sp → γ.Adm s s → γ.HasFiniteTargets s.Y s.Y →
  γ.flip.HasFiniteTargets s.Y s.Y → ∀ (x x' : A.SpecialFibrePoints₂) (W W' : A.M.Opens), x.pt ∈ W → x'.pt ∈ W' → W ≤ s.Y → W' ≤ s.Y →
  ∃ (V V' : A.M.Opens), x.pt ∈ V ∧ x'.pt ∈ V' ∧ V ≤ W ∧ V' ≤ W' ∧ IsAffineOpen V ∧ IsAffineOpen V' ∧
    Nonempty (LocalCompactificationData (Λ := Λ) A γ V V')
def SymLc : Prop := ∀ (k : ℕ) [Coef Λ l k], ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ)
  (V V' : A.M.Opens) [SmoothOfRelativeDimension n (V.ι ≫ A.f)] [SmoothOfRelativeDimension n (V'.ι ≫ A.f)],
  A.HasProperBaseChange Λ → IsAffineOpen V → IsAffineOpen V' → ∀ (L : LocalCompactificationData (Λ := Λ) A γ V V') {ζ : O} (hζ : Prim (l ^ k) ζ)
  ⦃Xs Vs : SmallScheme₂⦄ (is : Xs ⟶ L.X) (fs : Xs ⟶ Sp (ResidueField O)) (_ : IsPullback is fs L.f (specMapOfRingHom₂ (residue O)))
  (js : Vs ⟶ Xs) (jse : Vs ⟶ V.toScheme) (_ : IsPullback jse js L.j is) [IsOpenImmersion js]
  ⦃Xs' Vs' : SmallScheme₂⦄ (is' : Xs' ⟶ L.X') (fs' : Xs' ⟶ Sp (ResidueField O)) (_ : IsPullback is' fs' L.f' (specMapOfRingHom₂ (residue O)))
  (js' : Vs' ⟶ Xs') (specialOpenToSecondOpen : Vs' ⟶ V'.toScheme) (_ : IsPullback specialOpenToSecondOpen js' L.j' is') [IsOpenImmersion js']
  ⦃Js : D Λ Xs⦄ ⦃Js' : D Λ Xs'⦄ (es : DerivedArrowOver js 0 (done Λ Vs) Js) (es' : DerivedArrowOver js' 0 (done Λ Vs') Js'), es.IsExt0 → es'.IsExt0 →
  ∀ (as : DerivedArrowOver is 0 Js L.JV) (as' : DerivedArrowOver is' 0 Js' L.JV'),
    es.comp as (js ≫ is) 0 = (DerivedArrowOver.u jse).comp L.eV (js ≫ is) 0 (by rw [‹IsPullback jse js L.j is›.w]) →
    es'.comp as' (js' ≫ is') 0 = (DerivedArrowOver.u specialOpenToSecondOpen).comp L.eV' (js' ≫ is') 0 (by rw [‹IsPullback specialOpenToSecondOpen js' L.j' is'›.w]) →
  ∀ (ts : EtaleHypercohomology Js (2 * n) →ₗ[Λ] Λ) (ts' : EtaleHypercohomology Js' (2 * n) →ₗ[Λ] Λ),
    Norm (l ^ k) (hζ.map (residue O)) fs es n ts → Norm (l ^ k) (hζ.map (residue O)) fs' es' n ts' →
  ∀ (w₂ : EtaleHypercohomology L.P (2 * n)) (w₁ : EtaleHypercohomology L.P' (2 * n)), L.φ.act w₂ (2 * n) = L.φ'.act w₁ (2 * n) →
    ts (as.act (L.u.act w₂ (2 * n)) (2 * n)) = ts' (as'.act (L.u'.act w₁ (2 * n)) (2 * n))
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
def CompactificationIndependence (Λ : Type) [CommRing Λ] : Prop := ∀ ⦃V Γ G₁ G₂ : SmallScheme₂⦄ [IsQuasiCompactSeparated V] [IsQuasiCompactSeparated G₁] [IsQuasiCompactSeparated G₂] (p₁ : G₁ ⟶ V) (p₂ : G₂ ⟶ V)
  [IsProper p₁] [IsProper p₂], UniversalPushforwardBaseChange Λ p₁ → UniversalPushforwardBaseChange Λ p₂ → ∀ (j₁ : Γ ⟶ G₁) (j₂ : Γ ⟶ G₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂] [QuasiCompact j₁],
  j₁ ≫ p₁ = j₂ ≫ p₂ → ∀ ⦃J₁ : D Λ G₁⦄ ⦃J₂ : D Λ G₂⦄ (e₁ : DerivedArrowOver j₁ 0 (done Λ Γ) J₁) (e₂ : DerivedArrowOver j₂ 0 (done Λ Γ) J₂),
  e₁.IsExt0 → e₂.IsExt0 → ∀ ⦃P₁ P₂ : D Λ V⦄ (φ₁ : DerivedArrowOver p₁ 0 J₁ P₁) (φ₂ : DerivedArrowOver p₂ 0 J₂ P₂), φ₁.IsPush → φ₂.IsPush →
  ∃ ι : DerivedArrowOver (𝟙 V) 0 P₂ P₁, ι.IsCartesianOfDegree ∧ ∀ ⦃K : D Λ V⦄ (u₂ : DerivedArrowOver (𝟙 V) 0 K P₂) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ V)
    (ε : DerivedArrowOver x 0 (done Λ (Sp Ω)) K) (m : (Sp Ω ⟶ Γ) → Λ),
    IsStalkWeight j₂ e₂ φ₂ u₂ x ε m ↔ IsStalkWeight j₁ e₁ φ₁ (u₂.comp ι (𝟙 V) 0) x ε m
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
def WeightedCorrespondence.qt {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (Γ : γ.C.M.Opens) (a : Sp (ResidueField O) ⟶ Γ.toScheme)
    (h : a ≫ Γ.ι ≫ γ.C.f = specMapOfRingHom₂ (residue O)) : γ.C.SpecialFibrePoints₂ := ⟨a ≫ Γ.ι, by rw [Category.assoc]; exact h⟩
def WtL (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A)
  (V : A.M.Opens) [Smooth (V.ι ≫ A.f)] (Γ : γ.C.M.Opens), A'.HasProperBaseChange Λ → Γ ≤ γ.c₂ ⁻¹ᵁ V →
  ∀ ⦃JC : D Λ γ.C.M⦄ (eC : DerivedArrowOver Γ.ι 0 (done Λ Γ.toScheme) JC), eC.IsExt0 → ∀ (κC : DerivedArrowOver (𝟙 γ.C.M) 0 (done Λ γ.C.M) JC),
    IsKap Γ.ι (Category.comp_id _) (DerivedArrowOver.id (done Λ γ.C.M)) eC κC →
  ∀ (y : A.Pt), y.red.pt ∈ V → {z : γ.C.SpecialFibrePoints₂ | z.pt ∈ Γ ∧ z.map γ.c₂ γ.o₂ = y.red}.Finite → IsStalkWeight Γ.ι eC (derivedPushArrow γ.c₂ JC) ((γ.uC Λ).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) y.red.1
      (A.frm Λ y.red.1) fun a => haveI := Classical.propDecidable (a ≫ Γ.ι ≫ γ.C.f = specMapOfRingHom₂ (residue O)); if h : a ≫ Γ.ι ≫ γ.C.f = specMapOfRingHom₂ (residue O) then
        ((∑ᶠ z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y ∧ z.red = γ.qt Γ a h}, γ.wt z.1 : ℤ) : Λ) else 0
def GenericFibreWeightsAgree (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A)
  (V : A.M.Opens) [Smooth (V.ι ≫ A.f)] (Γ : γ.C.M.Opens), A'.HasProperBaseChange Λ → Γ ≤ γ.c₂ ⁻¹ᵁ V →
  ∀ ⦃JC : D Λ γ.C.M⦄ (eC : DerivedArrowOver Γ.ι 0 (done Λ Γ.toScheme) JC), eC.IsExt0 → ∀ (κC : DerivedArrowOver (𝟙 γ.C.M) 0 (done Λ γ.C.M) JC),
    IsKap Γ.ι (Category.comp_id _) (DerivedArrowOver.id (done Λ γ.C.M)) eC κC →
  ∀ (x : Sp K ⟶ A.G), x ≫ A.fG = 𝟙 _ → (x ≫ A.g) (closedPoint K) ∈ V →
    IsStalkWeight Γ.ι eC (derivedPushArrow γ.c₂ JC) ((γ.uC Λ).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) (x ≫ A.g) (A.frm Λ (x ≫ A.g)) fun a =>
      ((∑ᶠ e : {e : Sp K ⟶ γ.E // ∃ z : Sp K ⟶ γ.C.G, e ≫ γ.e = z ∧ z ≫ γ.C.g = a ≫ Γ.ι}, γ.w (e.1 (closedPoint K)) : ℤ) : Λ)
def WtDet (Λ : Type) [CommRing Λ] : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] ⦃V Γ G : SmallScheme₂⦄ [IsQuasiCompactSeparated V] (f : V ⟶ Sp κ)
  [LocallyOfFiniteType f] (p : G ⟶ V) [IsProper p], UniversalPushforwardBaseChange Λ p → ∀ (jΓ : Γ ⟶ G) [IsOpenImmersion jΓ],
  (∀ x : Sp κ ⟶ V, x ≫ f = 𝟙 _ → {a : Sp κ ⟶ Γ | a ≫ jΓ ≫ p = x}.Finite) →
  ∀ ⦃JG : D Λ G⦄ (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG), eG.IsExt0 → ∀ ⦃P : D Λ V⦄ (φ : DerivedArrowOver p 0 JG P), φ.IsPush →
  ∀ (u₁ u₂ : DerivedArrowOver (𝟙 V) 0 (done Λ V) P), (∀ x : Sp κ ⟶ V, x ≫ f = 𝟙 _ → ∃ m : (Sp κ ⟶ Γ) → Λ,
    IsStalkWeight jΓ eG φ u₁ x (DerivedArrowOver.u x) m ∧ IsStalkWeight jΓ eG φ u₂ x (DerivedArrowOver.u x) m) → u₁ = u₂
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PushforwardActionBijective
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
theorem comp_assoc_degree_zero {V : SmallScheme₂} {e : V ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {J : D Λ V} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M) {ef : V ⟶ Y} {fg : X ⟶ Z} {efg : V ⟶ Z}
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) (h₄ : e ≫ fg = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 h₄ :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (add_zero 0) (add_zero 0) (add_zero 0)
theorem pushforwardMap_spec (f : X ⟶ Y) {K K' : D Λ X} (hK : Bdd K) (a : DerivedArrowOver (𝟙 X) 0 K K') :
    (derivedPushArrow f K).comp (chosenDerivedPushMap f a) f 0 = a.comp (derivedPushArrow f K') f 0 := by
  have h := (derivedPushArrow_push f hK).bij (𝟙 Y) f (by simp) 0 0 (by simp) (chosenDerivedPush f K')
  exact Classical.epsilon_spec (p := fun r => (derivedPushArrow f K).comp r f 0 = a.comp (derivedPushArrow f K') f 0) (h.2 _)
theorem eq_chosenDerivedPushMap (f : X ⟶ Y) {K K' : D Λ X} (hK : Bdd K) (a : DerivedArrowOver (𝟙 X) 0 K K') (r : DerivedArrowOver (𝟙 Y) 0 (chosenDerivedPush f K) (chosenDerivedPush f K'))
    (hr : (derivedPushArrow f K).comp r f 0 = a.comp (derivedPushArrow f K') f 0) : r = chosenDerivedPushMap f a :=
  ((derivedPushArrow_push f hK).bij (𝟙 Y) f (by simp) 0 0 (by simp) (chosenDerivedPush f K')).1 (hr.trans (pushforwardMap_spec f hK a).symm)
theorem chosenDerivedPushMap_comp₂ (f : X ⟶ Y) {K K' K'' : D Λ X} (hK : Bdd K) (hK' : Bdd K') (a : DerivedArrowOver (𝟙 X) 0 K K')
    (b : DerivedArrowOver (𝟙 X) 0 K' K'') : chosenDerivedPushMap f (a.comp b (𝟙 X) 0) = (chosenDerivedPushMap f a).comp (chosenDerivedPushMap f b) (𝟙 Y) 0 := by
  symm; apply eq_chosenDerivedPushMap f hK
  rw [← comp_assoc_degree_zero _ _ _ (Category.comp_id f) (Category.id_comp _) (Category.comp_id f) (Category.comp_id f), pushforwardMap_spec f hK,
    comp_assoc_degree_zero _ _ _ (Category.id_comp f) (Category.comp_id f) (Category.comp_id f) (Category.id_comp f), pushforwardMap_spec f hK']
  exact (comp_assoc_degree_zero _ _ _ (Category.id_comp _) (Category.id_comp f) (Category.id_comp f) (Category.id_comp f)).symm
theorem pullbackMap_comp_cart (f : X ⟶ Y) {K K' : D Λ Y} (a : DerivedArrowOver (𝟙 Y) 0 K K') :
    (pullbackArrow₃ f a).comp (DerivedArrowOver.cartesianArrow f K') f 0 = (DerivedArrowOver.cartesianArrow f K).comp a f 0 := by
  have h := (DerivedArrowOver.cart_isCartesianOfDegree f K').bij (𝟙 X) f (by simp) 0 0 (by simp) ((derivedEtalePullback Λ f).obj K)
  exact Classical.epsilon_spec (p := fun (r : DerivedArrowOver (𝟙 X) 0 ((derivedEtalePullback Λ f).obj K) ((derivedEtalePullback Λ f).obj K')) => r.comp (DerivedArrowOver.cartesianArrow f K') f 0 = (DerivedArrowOver.cartesianArrow f K).comp a f 0) (h.2 _)
theorem eq_pbm_of_comp_cart (f : X ⟶ Y) {K K' : D Λ Y} (a : DerivedArrowOver (𝟙 Y) 0 K K') (r : DerivedArrowOver (𝟙 X) 0 ((derivedEtalePullback Λ f).obj K) ((derivedEtalePullback Λ f).obj K'))
    (hr : r.comp (DerivedArrowOver.cartesianArrow f K') f 0 = (DerivedArrowOver.cartesianArrow f K).comp a f 0) : r = pullbackArrow₃ f a :=
  ((DerivedArrowOver.cart_isCartesianOfDegree f K').bij (𝟙 X) f (by simp) 0 0 (by simp) ((derivedEtalePullback Λ f).obj K)).1 (hr.trans (pullbackMap_comp_cart f a).symm)
theorem derivedPullbackMap_comp (f : X ⟶ Y) {K K' K'' : D Λ Y} (a : DerivedArrowOver (𝟙 Y) 0 K K') (b : DerivedArrowOver (𝟙 Y) 0 K' K'') :
    pullbackArrow₃ f (a.comp b (𝟙 Y) 0) = (pullbackArrow₃ f a).comp (pullbackArrow₃ f b) (𝟙 X) 0 := by
  symm; apply eq_pbm_of_comp_cart f
  rw [comp_assoc_degree_zero _ _ _ (Category.id_comp _) (Category.id_comp f) (Category.id_comp f) (Category.id_comp f), pullbackMap_comp_cart f,
    ← comp_assoc_degree_zero _ _ _ (Category.id_comp f) (Category.comp_id f) (Category.id_comp f) (Category.id_comp f), pullbackMap_comp_cart f,
    comp_assoc_degree_zero _ _ _ (Category.comp_id f) (Category.id_comp _) (Category.comp_id f) (Category.comp_id f)]
theorem kap_ex {f : X ⟶ Y} {K : D Λ X} {L L' : D Λ Y} {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsPush) (ψ : DerivedArrowOver f 0 K L') :
    ∃ κ : DerivedArrowOver (𝟙 Y) 0 L L', φ.comp κ f 0 = ψ :=
  (hφ.bij (𝟙 Y) f (by simp) 0 0 (by simp) L').2 ψ
theorem isCartesian_of_isPush_of_isPush {f : X ⟶ Y} {K : D Λ X} {L L' : D Λ Y} {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsPush) {ψ : DerivedArrowOver f 0 K L'}
    (hψ : ψ.IsPush) {κ : DerivedArrowOver (𝟙 Y) 0 L L'} (h : φ.comp κ f 0 = ψ) : κ.IsCartesianOfDegree :=
  (DerivedArrowOver.isPush_iff_isCartesianOfDegree κ).1 (DerivedArrowOver.IsPush.of_comp _ _ (h ▸ hψ) hφ)
theorem hom_eq_zero_of_vanishes_on_range {f : X ⟶ Y} {m : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (h : VanOn L (Set.range f)) : φ = 0 := by
  have hz := h.res_isZero f (fun w => ⟨w, rfl⟩)
  exact hz.eq_of_src _ _
theorem push_act_bij {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsPush) (n : ℤ) :
    Function.Bijective fun c : EtaleHypercohomology L n => φ.act c n :=
  hφ.acyc n n (zero_add n)
theorem id_act {K : D Λ X} (c : EtaleHypercohomology K n) : (DerivedArrowOver.id K).act c n = c := by
  rw [DerivedArrowOver.act_id_map _ _ (zero_add n), DerivedArrowOver.id_comp]
end PushforwardActionBijective
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ProperBaseChangeSpecialization
variable {Λ : Type} [CommRing Λ]

theorem smoothOfRelativeDimension_of_isPullback (n : ℕ) {P X Y Z : SmallScheme₂} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback fst snd f g) [SmoothOfRelativeDimension n f] : SmoothOfRelativeDimension n snd := by
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := n)
  exact MorphismProperty.of_isPullback sq inferInstance

theorem bounded_of_isExtensionByZero {V X : SmallScheme₂} {j : V ⟶ X} [IsOpenImmersion j] {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ V) J}
    (he : e.IsExt0) : Bdd J :=
  bdd_of_isExt0_of_bdd he ⟨0, inferInstance⟩

theorem properBaseChange_closedPoint {O : Type} [CommRing O] [SH O] {X X' : SmallScheme₂} {f : X ⟶ Sp O} (hf : UniversalPushforwardBaseChange Λ f)
    {f' : X' ⟶ Sp (IsLocalRing.ResidueField O)} {g : X' ⟶ X}
    (sq : IsPullback g f' f (specMapOfRingHom₂ (IsLocalRing.residue O))) : AcycMap Λ g := by
  intro M ⟨a, ha⟩
  obtain ⟨L, φ, hL, hφ⟩ := DerivedArrowOver.exists_push f M a
  obtain ⟨φ', hb⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow g M) (DerivedArrowOver.cartesianArrow _ L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h1 := hf.baseChangeAlong_of_properBaseChange _ φ' φ _ _ hb ⟨a, ha⟩ hφ
  refine DerivedArrowOver.Acyc.of_comp_right (ef := g ≫ f) rfl (add_zero 0) ?_ hφ.acyc
  rw [← hb.w]
  exact h1.acyc.comp (acycMap_spm_residue O L ⟨a, hL⟩) _ _

theorem as_bij {l k : ℕ} [Coef Λ l k] {O : Type} [CommRing O] [SH O] (hl : IsUnit ((l ^ k : ℕ) : O))
    {X V Xs Vs : SmallScheme₂} {f : X ⟶ Sp O} (hf : IsProj f) (j : V ⟶ X) [IsOpenImmersion j]
    (is : Xs ⟶ X) (fs : Xs ⟶ Sp (ResidueField O)) (sqs : IsPullback is fs f (specMapOfRingHom₂ (residue O)))
    (js : Vs ⟶ Xs) (jse : Vs ⟶ V) (specialOpenSquare : IsPullback jse js j is) [IsOpenImmersion js]
    {J : D Λ X} {Js : D Λ Xs} (e : DerivedArrowOver j 0 (done Λ V) J) (es : DerivedArrowOver js 0 (done Λ Vs) Js)
    (he : e.IsExt0) (hes : es.IsExt0) (as : DerivedArrowOver is 0 Js J)
    (w : es.comp as (js ≫ is) 0 = (DerivedArrowOver.u jse).comp e (js ≫ is) 0 (by rw [specialOpenSquare.w])) (m : ℤ) :
    Function.Bijective fun c : EtaleHypercohomology J m => as.act c m := by
  have hP : UniversalPushforwardBaseChange Λ f := properBaseChange_of_isProj (Λ := Λ) (n := l ^ k) hl hf
  have hc : as.IsCartesianOfDegree := by
    have hu : (DerivedArrowOver.u (Λ := Λ) jse).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
    exact isCartesianOfDegree_of_isExt0_comp_eq (G := is) (a := jse) specialOpenSquare.flip rfl specialOpenSquare.w hes he hu w
  have hA : AcycMap Λ is := properBaseChange_closedPoint hP sqs
  have hB : Bdd J := bounded_of_isExtensionByZero he
  exact hA.acyc hc hB m m (zero_add m)

theorem specialisation_of_point_classes (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K] [Algebra O K]
    [Trait O K] (hl : IsUnit (l : O)) {ζ : O} (hζ : Prim (l ^ k) ζ) (n : ℕ) ⦃X V Xs Xe : SmallScheme₂⦄ (f : X ⟶ Sp O)
    (hf : IsProj f) (j : V ⟶ X) [IsOpenImmersion j] [SmoothOfRelativeDimension n (j ≫ f)]
    (is : Xs ⟶ X) (fs : Xs ⟶ Sp (ResidueField O)) (sqs : IsPullback is fs f (specMapOfRingHom₂ (residue O)))
    (ie : Xe ⟶ X) ⦃Vs : SmallScheme₂⦄ (js : Vs ⟶ Xs) (jse : Vs ⟶ V) (specialOpenSquare : IsPullback jse js j is)
    [IsOpenImmersion js]
    ⦃J : D Λ X⦄ ⦃Js : D Λ Xs⦄ ⦃Je : D Λ Xe⦄ (e : DerivedArrowOver j 0 (done Λ V) J) (es : DerivedArrowOver js 0 (done Λ Vs) Js)
    (he : e.IsExt0) (hes : es.IsExt0)
    (as : DerivedArrowOver is 0 Js J) (ae : DerivedArrowOver ie 0 Je J)
    (was : es.comp as (js ≫ is) 0 = (DerivedArrowOver.u jse).comp e (js ≫ is) 0 (by rw [specialOpenSquare.w]))
    (ts : EtaleHypercohomology Js (2 * n) →ₗ[Λ] Λ) (te : EtaleHypercohomology Je (2 * n) →ₗ[Λ] Λ)
    (hts : Norm (l ^ k) (hζ.map (residue O)) fs es n ts)
    (hpt : ∀ x : Sp (ResidueField O) ⟶ Vs, x ≫ js ≫ fs = 𝟙 _ → ∃ (V' : SmallScheme₂) (v : V' ⟶ Vs) (h : Fin n → Γ(V', ⊤))
      (x' : Sp (ResidueField O) ⟶ V') (W : EtaleHypercohomology J (2 * n)), x' ≫ v = x ∧
      IsPtCl (l ^ k) (hζ.map (residue O)) fs es v h x' (as.act W (2 * n)) ∧ te (ae.act W (2 * n)) = 1)
    (W : EtaleHypercohomology J (2 * n)) : ts (as.act W (2 * n)) = te (ae.act W (2 * n)) := by
  have hT := (inferInstance : Trait O K)
  have : IsAlgClosed (ResidueField O) := hT.cl'
  have hlk : IsUnit (((l ^ k : ℕ) : O)) := by push_cast; exact hl.pow k
  have hlk' : IsUnit (((l ^ k : ℕ) : ResidueField O)) := by
    have := hlk.map (residue O); rwa [map_natCast] at this
  have hfs : IsProj fs := hf.bc (residue O) sqs
  have : IsProper fs := hfs.isProper
  have hPs : UniversalPushforwardBaseChange Λ fs := properBaseChange_of_isProj (Λ := Λ) (n := l ^ k) hlk' hfs
  have : SmoothOfRelativeDimension n (js ≫ fs) := smoothOfRelativeDimension_of_isPullback n (specialOpenSquare.paste_vert sqs)
  have hb := as_bij hlk hf j is fs sqs js jse specialOpenSquare e es he hes as was (2 * n)
  let E := LinearEquiv.ofBijective (as.actLinearMap (2 * n) (2 * n)) hb
  let t' : EtaleHypercohomology Js (2 * n) →ₗ[Λ] Λ := te ∘ₗ ae.actLinearMap (2 * n) (2 * n) ∘ₗ E.symm.toLinearMap
  have hE : ∀ c : EtaleHypercohomology J (2 * n), E.symm (as.act c (2 * n)) = c := fun c => E.symm_apply_apply c
  have hN : Norm (l ^ k) (hζ.map (residue O)) fs es n t' := by
    intro V₁ v₁ h₁ x₁ w₁ H₁
    have hx₁ : (x₁ ≫ v₁) ≫ js ≫ fs = 𝟙 _ := by rw [Category.assoc]; exact H₁.2.1
    obtain ⟨V', v, h, x', W', hx, H, hW⟩ := hpt (x₁ ≫ v₁) hx₁
    have hw : w₁ = as.act W' (2 * n) := indep_main (hζ.map (residue O)) hes H₁ H hx.symm
    subst hw
    show te (ae.act (E.symm (as.act W' (2 * n))) (2 * n)) = 1
    rw [hE]; exact hW
  have heq : ts = t' := norm_trace_unique (hζ.map (residue O)) hPs hes hts hN
  rw [heq]
  show te (ae.act (E.symm (as.act W (2 * n))) (2 * n)) = _
  rw [hE]

end ProperBaseChangeSpecialization
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace WeightDeterminedByFibre
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂}

theorem comp_sub' {f : X ⟶ Y} {g : Y ⟶ Z} {n m : ℤ} {K : D Λ X} {L : D Λ Y} {M : D Λ Z} (φ : DerivedArrowOver f n K L)
    (ψ ψ' : DerivedArrowOver g m L M) {fg : X ⟶ Z} {k : ℤ} (h : f ≫ g = fg) (hk : n + m = k) :
    φ.comp (ψ - ψ') fg k h hk = φ.comp ψ fg k h hk - φ.comp ψ' fg k h hk := by
  rw [sub_eq_add_neg, ← neg_one_smul Λ ψ', DerivedArrowOver.comp_add, DerivedArrowOver.comp_smul, neg_one_smul, ← sub_eq_add_neg]

theorem sub_comp' {f : X ⟶ Y} {g : Y ⟶ Z} {n m : ℤ} {K : D Λ X} {L : D Λ Y} {M : D Λ Z} (φ φ' : DerivedArrowOver f n K L)
    (ψ : DerivedArrowOver g m L M) {fg : X ⟶ Z} {k : ℤ} (h : f ≫ g = fg) (hk : n + m = k) :
    (φ - φ').comp ψ fg k h hk = φ.comp ψ fg k h hk - φ'.comp ψ fg k h hk := by
  rw [sub_eq_add_neg, ← neg_one_smul Λ φ', DerivedArrowOver.add_comp, DerivedArrowOver.smul_comp, neg_one_smul, ← sub_eq_add_neg]

theorem sub_act' {f : X ⟶ Y} {m n : ℤ} {K : D Λ X} {L : D Λ Y} (φ φ' : DerivedArrowOver f m K L) (c : EtaleHypercohomology L n) {k : ℤ}
    (h : m + n = k) : (φ - φ').act c k h = φ.act c k h - φ'.act c k h := by
  rw [sub_eq_add_neg, ← neg_one_smul Λ φ', DerivedArrowOver.add_act, DerivedArrowOver.smul_act, neg_one_smul, ← sub_eq_add_neg]

theorem comp_zero_congr {f : X ⟶ Y} {g : Y ⟶ Z} {K : D Λ X} {L : D Λ Y} {M : D Λ Z} {φ : DerivedArrowOver f 0 K L}
    {ψ : DerivedArrowOver g 0 L M} {fg fg' : X ⟶ Z} (h : f ≫ g = fg) (h' : f ≫ g = fg') (e : φ.comp ψ fg 0 h = 0) :
    φ.comp ψ fg' 0 h' = 0 := by
  subst h; subst h'; exact e

variable {κ : Type} [Field κ] [IsAlgClosed κ]

theorem pt_isZero (K : D Λ (Sp κ)) [K.IsGE 1] [K.IsLE 0] : IsZero K := by
  rw [isZero_iff_hypercohomology]
  intro n
  by_cases hn : n < 1
  · exact (isGE_iff_hypercohomology K 1).1 inferInstance n hn
  · exact (isLE_iff_hypercohomology K 0).1 inferInstance n (by omega)

theorem tri_third_zero {A B C : D Λ (Sp κ)} (T : Tri A B C) [A.IsLE 0] [B.IsLE 0] [C.IsGE 1] : IsZero C := by
  have : C.IsLE 0 := by
    rw [isLE_iff_hypercohomology]
    intro n hn
    have hz : ∀ c : EtaleHypercohomology C n, c = 0 := fun c => by
      have h1 : T.c.comp c (𝟙 _) (1 + n) = 0 :=
        @Subsingleton.elim _ ((isLE_iff_hypercohomology A 0).1 inferInstance (1 + n) (by omega)) _ _
      obtain ⟨y, hy⟩ := T.ex₃ n (1 + n) rfl (done Λ _) c h1
      have hy0 : y = 0 := @Subsingleton.elim _ ((isLE_iff_hypercohomology B 0).1 inferInstance n hn) _ _
      rw [← hy, hy0, DerivedArrowOver.comp_zero]
    exact ⟨fun c c' => by rw [hz c, hz c']⟩
  exact pt_isZero C

theorem wtDet_of_fib {V Γ G : SmallScheme₂} (f : V ⟶ Sp κ) [LocallyOfFiniteType f] {p : G ⟶ V} {jΓ : Γ ⟶ G}
    {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) [JG.IsGE 0] {P : D Λ V} (φ : DerivedArrowOver p 0 JG P) (hφ : φ.IsPush)
    (exists_place_above₆ : ∀ x : Sp κ ⟶ V, x ≫ f = 𝟙 _ → ∃ (P' : D Λ (Sp κ)) (χ : DerivedArrowOver x 0 P' P), χ.IsCartesianOfDegree ∧ P'.IsLE 0)
    (u₁ u₂ : DerivedArrowOver (𝟙 V) 0 (done Λ V) P)
    (hw : ∀ x : Sp κ ⟶ V, x ≫ f = 𝟙 _ → ∃ m : (Sp κ ⟶ Γ) → Λ,
      IsStalkWeight jΓ eG φ u₁ x (DerivedArrowOver.u x) m ∧ IsStalkWeight jΓ eG φ u₂ x (DerivedArrowOver.u x) m) : u₁ = u₂ := by
  have hP0 : P.IsGE 0 := push_isGE hφ 0
  have hP1 : P.IsLE 0 := by
    obtain ⟨K₁, K₃, T, h1, h3, -, -⟩ := exists_trunc P 0
    have hz : IsZero K₃ := isZero_of_closed f K₃ fun x hx => by
      obtain ⟨P', χ, hχ, hP'⟩ := exists_place_above₆ x hx
      obtain ⟨T', -⟩ := Tri.exists_pull (T' := T) x (DerivedArrowOver.cartesianArrow x K₁) χ (DerivedArrowOver.cartesianArrow x K₃) (DerivedArrowOver.cart_isCartesianOfDegree _ _) hχ
        (DerivedArrowOver.cart_isCartesianOfDegree _ _)
      have : ((derivedEtalePullback Λ x).obj K₁).IsLE 0 := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree x K₁) 0 0 (add_zero 0)
      have : ((derivedEtalePullback Λ x).obj K₃).IsGE 1 := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree x K₃) (0 + 1) 1 (by omega)
      exact tri_third_zero T'
    have hc : T.a.IsCartesianOfDegree := T.isCartesianOfDegree_a_iff.2 hz
    exact IsCartesianOfDegree.isLE hc 0 0 (add_zero 0)
  have key : ∀ x : Sp κ ⟶ V, x ≫ f = 𝟙 _ → (DerivedArrowOver.u x).comp (u₁ - u₂) (x ≫ 𝟙 V) 0 = 0 := by
    intro x hx
    obtain ⟨m, hw₁, hw₂⟩ := hw x hx
    obtain ⟨P', χ, hχ, hP'⟩ := exists_place_above₆ x hx
    have : P'.IsGE 0 := IsCartesianOfDegree.isGE hχ 0 0 (add_zero 0)
    have sq : IsPullback (pullback.fst p x) (pullback.snd p x) p x := IsPullback.of_hasPullback p x
    obtain ⟨φ', hbc⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow (pullback.fst p x) JG) χ (DerivedArrowOver.cart_isCartesianOfDegree _ _) hχ
    obtain ⟨τ₁, hτ₁⟩ := (hχ.bij (𝟙 _) x (Category.id_comp _) 0 0 (add_zero 0) (done Λ _)).2
      ((DerivedArrowOver.u x).comp u₁ x 0)
    obtain ⟨τ₂, hτ₂⟩ := (hχ.bij (𝟙 _) x (Category.id_comp _) 0 0 (add_zero 0) (done Λ _)).2
      ((DerivedArrowOver.u x).comp u₂ x 0)
    have hτ : τ₁ - τ₂ = 0 := ExtensionByZeroVanishing.zero_of_act _ fun w => by
      rw [sub_act', hw₁ φ' _ χ hbc τ₁ hτ₁ w, hw₂ φ' _ χ hbc τ₂ hτ₂ w, sub_self]
    have e : (DerivedArrowOver.u x).comp (u₁ - u₂) x 0 = 0 := by
      rw [comp_sub', ← hτ₁, ← hτ₂, ← sub_comp', hτ, DerivedArrowOver.zero_comp]
    exact comp_zero_congr _ _ e
  exact sub_eq_zero.1 (ExtensionByZeroVanishing.zero_of_closed f (u₁ - u₂) key)

end WeightDeterminedByFibre
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace VanishingLocusUnion
open IntegralModel₂ MiddleDegreeVanishing PushforwardActionBijective
variable {Λ : Type} [CommRing Λ] {U V X Y : SmallScheme₂}
theorem van_of_open (j : U ⟶ X) [IsOpenImmersion j] {K : D Λ X} (h : IsZero ((derivedEtalePullback Λ j).obj K)) :
    VanOn K (Set.range j) := by
  intro x hx
  have hr : Set.range x.x ⊆ Set.range j := by
    rintro _ ⟨p, rfl⟩
    have : p = IsLocalRing.closedPoint x.Ω := Subsingleton.elim _ _
    subst this; exact hx
  have hx' : IsOpenImmersion.lift j x.x hr ≫ j = x.x := IsOpenImmersion.lift_fac _ _ _
  exact ((derivedEtalePullback Λ (IsOpenImmersion.lift j x.x hr)).map_isZero h).of_iso
    ((derivedPullbackCompIso Λ (IsOpenImmersion.lift j x.x hr) j x.x hx').app K).symm
theorem isCartesian_of_isZero {K L : D Λ V} (φ : DerivedArrowOver (𝟙 V) 0 K L) (hK : IsZero K) (hL : IsZero L) : φ.IsCartesianOfDegree :=
  isIso_of_source_target_iso_zero _ ((derivedEtalePullback Λ (𝟙 V)).map_isZero hL).isoZero
    ((shiftFunctor (D Λ V) (0 : ℤ)).map_isZero hK).isoZero
variable {K₁ K₂ K₃ : D Λ X}
theorem zero_of_b (T : Tri K₁ K₂ K₃) (e : V ⟶ X) (β : DerivedArrowOver (𝟙 V) 0 ((derivedEtalePullback Λ e).obj K₃) ((derivedEtalePullback Λ e).obj K₂))
    (hβ : β.IsCartesianOfDegree) (hb : β.comp (DerivedArrowOver.cartesianArrow e K₂) e 0 = (DerivedArrowOver.cartesianArrow e K₃).comp T.b e 0) : IsZero ((derivedEtalePullback Λ e).obj K₁) := by
  obtain ⟨Te, hA⟩ := Tri.exists_pull (T' := T) e (DerivedArrowOver.cartesianArrow e K₁) (DerivedArrowOver.cartesianArrow e K₂) (DerivedArrowOver.cartesianArrow e K₃)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h : Te.b = β := ((DerivedArrowOver.cart_isCartesianOfDegree e K₂).bij (𝟙 V) e (by simp) 0 0 (by simp) _).1 (hA.b.trans hb.symm)
  exact Te.isCartesianOfDegree_b_iff.1 (h ▸ hβ)
theorem zero_of_a (T : Tri K₁ K₂ K₃) (e : V ⟶ X) (β : DerivedArrowOver (𝟙 V) 0 ((derivedEtalePullback Λ e).obj K₂) ((derivedEtalePullback Λ e).obj K₁))
    (hβ : β.IsCartesianOfDegree) (hb : β.comp (DerivedArrowOver.cartesianArrow e K₁) e 0 = (DerivedArrowOver.cartesianArrow e K₂).comp T.a e 0) : IsZero ((derivedEtalePullback Λ e).obj K₃) := by
  obtain ⟨Te, hA⟩ := Tri.exists_pull (T' := T) e (DerivedArrowOver.cartesianArrow e K₁) (DerivedArrowOver.cartesianArrow e K₂) (DerivedArrowOver.cartesianArrow e K₃)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h : Te.a = β := ((DerivedArrowOver.cart_isCartesianOfDegree e K₁).bij (𝟙 V) e (by simp) 0 0 (by simp) _).1 (hA.a.trans hb.symm)
  exact Te.isCartesianOfDegree_a_iff.1 (h ▸ hβ)
theorem van₁ (T : Tri K₁ K₂ K₃) {S : Set X} (h₂ : VanOn K₂ S) (h₃ : VanOn K₃ S) : VanOn K₁ S := fun x hx =>
  zero_of_b T x.x (pullbackArrow₃ x.x T.b) (isCartesian_of_isZero _ (h₃ x hx) (h₂ x hx)) (pullbackMap_comp_cart _ _)
theorem van₃ (T : Tri K₁ K₂ K₃) {S : Set X} (h₁ : VanOn K₁ S) (h₂ : VanOn K₂ S) : VanOn K₃ S := fun x hx =>
  zero_of_a T x.x (pullbackArrow₃ x.x T.a) (isCartesian_of_isZero _ (h₂ x hx) (h₁ x hx)) (pullbackMap_comp_cart _ _)
theorem van_union {K : D Λ X} {S S' : Set X} (h : VanOn K S) (h' : VanOn K S') : VanOn K (S ∪ S') :=
  fun x hx => hx.elim (h x) (h' x)
theorem van_mono {K : D Λ X} {S S' : Set X} (h : VanOn K S) (h' : S' ⊆ S) : VanOn K S' := fun x hx => h x (h' hx)
end VanishingLocusUnion
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PushforwardPieceComparison
open IntegralModel₂ MiddleDegreeVanishing PushforwardActionBijective
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]
variable (Λ) in
def correspondencePullbackArrow {A : IntegralModel₂ O K} (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M) :
    DerivedArrowOver (𝟙 γ.C.M) 0 ((s.pre γ.c₂).ob (γ.C.Ψ Λ)) ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ))) := Classical.epsilon fun r =>
  r.comp (DerivedArrowOver.cartesianArrow γ.c₁ (s.ob (A.Ψ Λ))) γ.c₁ 0 (Category.id_comp _) (add_zero 0) = TruncationPiece.lo (s.pre γ.c₂) s (psi Λ γ.c₁ γ.d₁ γ.w₁)
variable (Λ) in
def pushforwardPieceComparison₂ {A : IntegralModel₂ O K} (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M) :
    DerivedArrowOver (𝟙 A.M) 0 (chosenDerivedPush γ.c₂ ((s.pre γ.c₂).ob (γ.C.Ψ Λ))) (s.ob (γ.PP Λ)) := Classical.epsilon fun r =>
  (derivedPushArrow γ.c₂ ((s.pre γ.c₂).ob (γ.C.Ψ Λ))).comp r γ.c₂ 0 (Category.comp_id _) (add_zero 0) =
    TruncationPiece.lo (s.pre γ.c₂) s (derivedPushArrow γ.c₂ (γ.C.Ψ Λ))
variable (Λ) in
def pushforwardPieceComparisonReverse {A : IntegralModel₂ O K} (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M) :
    DerivedArrowOver (𝟙 A.M) 0 (s.ob (γ.PP Λ)) (chosenDerivedPush γ.c₂ ((s.pre γ.c₂).ob (γ.C.Ψ Λ))) := Classical.epsilon fun r =>
  (pushforwardPieceComparison₂ Λ γ s).comp r (𝟙 A.M) 0 (Category.id_comp _) (add_zero 0) = DerivedArrowOver.id _ ∧
    r.comp (pushforwardPieceComparison₂ Λ γ s) (𝟙 A.M) 0 (Category.id_comp _) (add_zero 0) = DerivedArrowOver.id _
theorem operatorArrow_def {A : IntegralModel₂ O K} (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M) : γ.opA Λ s =
    ((TruncationPiece.lo s s (γ.tr Λ)).comp (pushforwardPieceComparisonReverse Λ γ s) (𝟙 A.M) 0 (Category.id_comp _) (add_zero 0)).comp
      (chosenDerivedPushMap γ.c₂ (correspondencePullbackArrow Λ γ s)) (𝟙 A.M) 0 (Category.id_comp _) (add_zero 0) := rfl
theorem correspondencePullbackArrow_spec {A : IntegralModel₂ O K} (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M) :
    (correspondencePullbackArrow Λ γ s).comp (DerivedArrowOver.cartesianArrow γ.c₁ (s.ob (A.Ψ Λ))) γ.c₁ 0 = TruncationPiece.lo (s.pre γ.c₂) s (psi Λ γ.c₁ γ.d₁ γ.w₁) := by
  have h := (DerivedArrowOver.cart_isCartesianOfDegree γ.c₁ (s.ob (A.Ψ Λ))).bij (𝟙 γ.C.M) γ.c₁ (by simp) 0 0 (by simp) ((s.pre γ.c₂).ob (γ.C.Ψ Λ))
  exact Classical.epsilon_spec (p := fun (r : DerivedArrowOver (𝟙 γ.C.M) 0 ((s.pre γ.c₂).ob (γ.C.Ψ Λ)) ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ)))) =>
    r.comp (DerivedArrowOver.cartesianArrow γ.c₁ (s.ob (A.Ψ Λ))) γ.c₁ 0 (Category.id_comp _) (add_zero 0) = TruncationPiece.lo (s.pre γ.c₂) s (psi Λ γ.c₁ γ.d₁ γ.w₁)) (h.2 _)
theorem pushforwardPieceComparison₂_spec {A : IntegralModel₂ O K} (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M) (hX : Bdd ((s.pre γ.c₂).ob (γ.C.Ψ Λ))) :
    (derivedPushArrow γ.c₂ ((s.pre γ.c₂).ob (γ.C.Ψ Λ))).comp (pushforwardPieceComparison₂ Λ γ s) γ.c₂ 0 = TruncationPiece.lo (s.pre γ.c₂) s (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)) := by
  have h := (derivedPushArrow_push γ.c₂ hX).bij (𝟙 A.M) γ.c₂ (by simp) 0 0 (by simp) (s.ob (γ.PP Λ))
  exact Classical.epsilon_spec (p := fun (r : DerivedArrowOver (𝟙 A.M) 0 (chosenDerivedPush γ.c₂ ((s.pre γ.c₂).ob (γ.C.Ψ Λ))) (s.ob (γ.PP Λ))) =>
    (derivedPushArrow γ.c₂ ((s.pre γ.c₂).ob (γ.C.Ψ Λ))).comp r γ.c₂ 0 (Category.comp_id _) (add_zero 0) =
      TruncationPiece.lo (s.pre γ.c₂) s (derivedPushArrow γ.c₂ (γ.C.Ψ Λ))) (h.2 _)
theorem pushforwardPieceComparisonReverse_spec {A : IntegralModel₂ O K} (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M)
    (hν : (pushforwardPieceComparison₂ Λ γ s).IsPush) :
    (pushforwardPieceComparison₂ Λ γ s).comp (pushforwardPieceComparisonReverse Λ γ s) (𝟙 A.M) 0 = DerivedArrowOver.id _ ∧ (pushforwardPieceComparisonReverse Λ γ s).comp (pushforwardPieceComparison₂ Λ γ s) (𝟙 A.M) 0 = DerivedArrowOver.id _ := by
  have h := hν.bij (𝟙 A.M) (𝟙 A.M) (by simp) 0 0 (by simp) (chosenDerivedPush γ.c₂ ((s.pre γ.c₂).ob (γ.C.Ψ Λ)))
  obtain ⟨r, hr⟩ := h.2 (DerivedArrowOver.id _)
  have hr' : (pushforwardPieceComparison₂ Λ γ s).comp r (𝟙 A.M) 0 = DerivedArrowOver.id _ := hr
  have e : (pushforwardPieceComparison₂ Λ γ s).comp (r.comp (pushforwardPieceComparison₂ Λ γ s) (𝟙 A.M) 0) (𝟙 A.M) 0 = (pushforwardPieceComparison₂ Λ γ s).comp (DerivedArrowOver.id _) (𝟙 A.M) 0 := by
    rw [← comp_assoc_degree_zero _ _ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)]
    rw [hr', DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
  have ex : ∃ r, (pushforwardPieceComparison₂ Λ γ s).comp r (𝟙 A.M) 0 (Category.id_comp _) (add_zero 0) = DerivedArrowOver.id _ ∧
    r.comp (pushforwardPieceComparison₂ Λ γ s) (𝟙 A.M) 0 (Category.id_comp _) (add_zero 0) = DerivedArrowOver.id _ := ⟨r, hr', @(hν.bij (𝟙 A.M) (𝟙 A.M) (by simp) 0 0 (by simp) (s.ob (γ.PP Λ))).1 (r.comp (pushforwardPieceComparison₂ Λ γ s) (𝟙 A.M) 0) (DerivedArrowOver.id _) e⟩
  exact Classical.epsilon_spec ex
theorem op_spec (hP : PieceCalculus Λ) {A : IntegralModel₂ O K} (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M) (hΨC : Bdd (γ.C.Ψ Λ)) (hc₂ : UniversalPushforwardBaseChange Λ γ.c₂)
    (hop : ∀ b y z, γ.IsOp Λ s s b y z ↔ z = γ.op Λ s s b y) (b : ℤ) (z : HS Λ A s b)
    (q : EtaleHypercohomology (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ)))) b)
    (hq : (derivedPushArrow γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ)))).act q b = (DerivedArrowOver.cartesianArrow γ.c₁ (s.ob (A.Ψ Λ))).act z b) :
    γ.op Λ s s b z = (γ.opA Λ s).act q b := by
  have hX : Bdd ((s.pre γ.c₂).ob (γ.C.Ψ Λ)) := by obtain ⟨a, ha⟩ := hΨC; exact ⟨a, (hP.bdd _ a ha).1⟩
  have hpush : (TruncationPiece.lo (s.pre γ.c₂) s (derivedPushArrow γ.c₂ (γ.C.Ψ Λ))).IsPush := hP.push s _ hc₂ hΨC (derivedPushArrow_push _ hΨC)
  have hν : (pushforwardPieceComparison₂ Λ γ s).IsPush := DerivedArrowOver.IsPush.of_comp _ _ (by rw [pushforwardPieceComparison₂_spec γ s hX]; exact hpush) (derivedPushArrow_push _ hX)
  have hm := pushforwardPieceComparisonReverse_spec γ s hν
  refine ((hop b z _).1 ⟨(pushforwardPieceComparisonReverse Λ γ s).act ((chosenDerivedPushMap γ.c₂ (correspondencePullbackArrow Λ γ s)).act q b) b, ?_, ?_⟩).symm
  · rw [← pushforwardPieceComparison₂_spec γ s hX, ← DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (zero_add b) (zero_add b) (add_zero 0),
      DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add b) (zero_add b) (add_zero 0), hm.1, id_act,
      DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (zero_add b) (zero_add b) (add_zero 0), pushforwardMap_spec _ hX,
      ← DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add b) (zero_add b) (add_zero 0), hq,
      DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add b) (zero_add b) (add_zero 0), correspondencePullbackArrow_spec]
  · rw [operatorArrow_def, ← DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add b) (zero_add b) (add_zero 0),
      ← DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add b) (zero_add b) (add_zero 0)]
end PushforwardPieceComparison
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace OperatorPieceNaturality
open IntegralModel₂ MiddleDegreeVanishing PushforwardActionBijective PushforwardPieceComparison
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem hom_comp_assoc_over_id {J K L M : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 J K) (φ : DerivedArrowOver (𝟙 X) 0 K L) (ψ : DerivedArrowOver (𝟙 X) 0 L M) :
    (α.comp φ (𝟙 X) 0).comp ψ (𝟙 X) 0 = α.comp (φ.comp ψ (𝟙 X) 0) (𝟙 X) 0 :=
  comp_assoc_degree_zero α φ ψ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
theorem le_pre (g : Y ⟶ X) (s : TruncationPiece X) : (s.pre g).TruncationPieceLeOver g s := fun _ => ⟨id, fun h _ => ⟨h, id, id⟩⟩
theorem le_refl (s : TruncationPiece X) : s.TruncationPieceLeOver (𝟙 X) s := fun _ => ⟨id, fun h _ => ⟨h, id, id⟩⟩
theorem le_pre_mono {s' s : TruncationPiece X} (h : s'.TruncationPieceLeOver (𝟙 X) s) (g : Y ⟶ X) : (s'.pre g).TruncationPieceLeOver (𝟙 Y) (s.pre g) := fun y =>
  ⟨fun hy => (h (g y)).1 hy, fun hy hF => (h (g y)).2 hy hF⟩
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]
theorem operatorArrow_naturality (hP : PieceCalculus Λ) {A : IntegralModel₂ O K} (γ : WeightedCorrespondence A A) (s s' : TruncationPiece A.M) (hΨ : Bdd (A.Ψ Λ)) (hΨC : Bdd (γ.C.Ψ Λ))
    (hc₂ : UniversalPushforwardBaseChange Λ γ.c₂) (hle : s'.TruncationPieceLeOver (𝟙 A.M) s) (hA : γ.Adm s s) (hA' : γ.Adm s' s') :
    (TruncationPiece.lo s' s (DerivedArrowOver.id (A.Ψ Λ))).comp (γ.opA Λ s) (𝟙 A.M) 0 =
      (γ.opA Λ s').comp (chosenDerivedPushMap γ.c₂ (pullbackArrow₃ γ.c₁ (TruncationPiece.lo s' s (DerivedArrowOver.id (A.Ψ Λ))))) (𝟙 A.M) 0 := by
  have hX : ∀ t : TruncationPiece A.M, Bdd ((t.pre γ.c₂).ob (γ.C.Ψ Λ)) := fun t => by
    obtain ⟨a, ha⟩ := hΨC; exact ⟨a, (hP.bdd _ a ha).1⟩
  have hW : ∀ t : TruncationPiece A.M, Bdd (t.ob (A.Ψ Λ)) := fun t => by
    obtain ⟨a, ha⟩ := hΨ; exact ⟨a, (hP.bdd _ a ha).1⟩
  have hPP : Bdd (γ.PP Λ) := (derivedPushArrow_push γ.c₂ hΨC).bdd hΨC
  have hν : ∀ t : TruncationPiece A.M, (pushforwardPieceComparison₂ Λ γ t).IsPush := fun t => DerivedArrowOver.IsPush.of_comp _ _
    (by rw [pushforwardPieceComparison₂_spec γ t (hX t)]; exact hP.push t _ hc₂ hΨC (derivedPushArrow_push _ hΨC)) (derivedPushArrow_push _ (hX t))
  have hpl : (s'.pre γ.c₂).TruncationPieceLeOver (𝟙 γ.C.M) (s.pre γ.c₂) := le_pre_mono hle γ.c₂
  have hpc₁ : (s'.pre γ.c₂).TruncationPieceLeOver γ.c₁ s := by simpa using hP.le_comp hA' hle
  have hpc₂ : (s'.pre γ.c₂).TruncationPieceLeOver γ.c₂ s := by simpa using hP.le_comp hpl (le_pre γ.c₂ s)
  have n1 : (TruncationPiece.lo s' s (DerivedArrowOver.id (A.Ψ Λ))).comp (TruncationPiece.lo s s (γ.tr Λ)) (𝟙 A.M) 0 =
      (TruncationPiece.lo s' s' (γ.tr Λ)).comp (TruncationPiece.lo s' s (DerivedArrowOver.id (γ.PP Λ))) (𝟙 A.M) 0 := by
    rw [hP.comp (𝟙 A.M) (Category.id_comp _) (add_zero 0) _ _ hle (le_refl s) hΨ hΨ hPP,
      hP.comp (𝟙 A.M) (Category.id_comp _) (add_zero 0) _ _ (le_refl s') hle hΨ hPP hPP, DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
  have e2 : (pushforwardPieceComparison₂ Λ γ s').comp (TruncationPiece.lo s' s (DerivedArrowOver.id (γ.PP Λ))) (𝟙 A.M) 0 =
      (chosenDerivedPushMap γ.c₂ (TruncationPiece.lo (s'.pre γ.c₂) (s.pre γ.c₂) (DerivedArrowOver.id (γ.C.Ψ Λ)))).comp (pushforwardPieceComparison₂ Λ γ s) (𝟙 A.M) 0 := by
    apply ((derivedPushArrow_push γ.c₂ (hX s')).bij (𝟙 A.M) γ.c₂ (by simp) 0 0 (by simp) (s.ob (γ.PP Λ))).1
    simp only
    rw [← comp_assoc_degree_zero _ _ _ (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _),
      pushforwardPieceComparison₂_spec γ s' (hX s'), hP.comp γ.c₂ (Category.comp_id _) (add_zero 0) _ _ (le_pre γ.c₂ s') hle hΨC hPP hPP,
      ← comp_assoc_degree_zero _ _ _ (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _),
      pushforwardMap_spec _ (hX s'), comp_assoc_degree_zero _ _ _ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (Category.id_comp _),
      pushforwardPieceComparison₂_spec γ s (hX s), hP.comp γ.c₂ (Category.id_comp _) (add_zero 0) _ _ hpl (le_pre γ.c₂ s) hΨC hΨC hPP,
      DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
  have hm := pushforwardPieceComparisonReverse_spec γ s (hν s)
  have hm' := pushforwardPieceComparisonReverse_spec γ s' (hν s')
  have n2 : (TruncationPiece.lo s' s (DerivedArrowOver.id (γ.PP Λ))).comp (pushforwardPieceComparisonReverse Λ γ s) (𝟙 A.M) 0 =
      (pushforwardPieceComparisonReverse Λ γ s').comp (chosenDerivedPushMap γ.c₂ (TruncationPiece.lo (s'.pre γ.c₂) (s.pre γ.c₂) (DerivedArrowOver.id (γ.C.Ψ Λ)))) (𝟙 A.M) 0 := by
    apply ((hν s').bij (𝟙 A.M) (𝟙 A.M) (by simp) 0 0 (by simp) _).1
    simp only
    rw [← hom_comp_assoc_over_id, e2, hom_comp_assoc_over_id, hm.1, DerivedArrowOver.comp_id, ← hom_comp_assoc_over_id, hm'.1, DerivedArrowOver.id_comp]
  have hWc : ∀ t : TruncationPiece A.M, Bdd ((derivedEtalePullback Λ γ.c₁).obj (t.ob (A.Ψ Λ))) := fun t => (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd (hW t)
  have e3 : (TruncationPiece.lo (s'.pre γ.c₂) (s.pre γ.c₂) (DerivedArrowOver.id (γ.C.Ψ Λ))).comp (correspondencePullbackArrow Λ γ s) (𝟙 γ.C.M) 0 =
      (correspondencePullbackArrow Λ γ s').comp (pullbackArrow₃ γ.c₁ (TruncationPiece.lo s' s (DerivedArrowOver.id (A.Ψ Λ)))) (𝟙 γ.C.M) 0 := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree γ.c₁ (s.ob (A.Ψ Λ))).bij (𝟙 γ.C.M) γ.c₁ (by simp) 0 0 (by simp) _).1
    simp only
    rw [comp_assoc_degree_zero _ _ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _), correspondencePullbackArrow_spec,
      hP.comp γ.c₁ (Category.id_comp _) (add_zero 0) _ _ hpl hA hΨC hΨC hΨ, DerivedArrowOver.id_comp,
      comp_assoc_degree_zero _ _ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _), pullbackMap_comp_cart,
      ← comp_assoc_degree_zero _ _ _ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (Category.id_comp _), correspondencePullbackArrow_spec,
      hP.comp γ.c₁ (Category.comp_id _) (add_zero 0) _ _ hA' hle hΨC hΨ hΨ, DerivedArrowOver.comp_id]
  have n3 : (chosenDerivedPushMap γ.c₂ (TruncationPiece.lo (s'.pre γ.c₂) (s.pre γ.c₂) (DerivedArrowOver.id (γ.C.Ψ Λ)))).comp (chosenDerivedPushMap γ.c₂ (correspondencePullbackArrow Λ γ s)) (𝟙 A.M) 0 =
      (chosenDerivedPushMap γ.c₂ (correspondencePullbackArrow Λ γ s')).comp (chosenDerivedPushMap γ.c₂ (pullbackArrow₃ γ.c₁ (TruncationPiece.lo s' s (DerivedArrowOver.id (A.Ψ Λ))))) (𝟙 A.M) 0 := by
    rw [← chosenDerivedPushMap_comp₂ _ (hX s') (hX s), ← chosenDerivedPushMap_comp₂ _ (hX s') (hWc s'), e3]
  rw [operatorArrow_def, operatorArrow_def, ← hom_comp_assoc_over_id, ← hom_comp_assoc_over_id, n1, hom_comp_assoc_over_id (TruncationPiece.lo s' s' _), n2, ← hom_comp_assoc_over_id (TruncationPiece.lo s' s' _), hom_comp_assoc_over_id _ (chosenDerivedPushMap γ.c₂ _), n3,
    ← hom_comp_assoc_over_id]
end OperatorPieceNaturality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CartesianExtensionByZero
open IntegralModel₂ MiddleDegreeVanishing PushforwardActionBijective VanishingLocusUnion OperatorPieceNaturality
variable {Λ : Type} [CommRing Λ] {U X Z : SmallScheme₂}
theorem isCart_comp_congr {f : X ⟶ U} {g : U ⟶ Z} {n m : ℤ} {K : D Λ X} {L : D Λ U} {M : D Λ Z} {φ : DerivedArrowOver f n K L} {ψ : DerivedArrowOver g m L M}
    {fg fg' : X ⟶ Z} (hfg : fg = fg') (k : ℤ) (h h') (hk hk') :
    (φ.comp ψ fg k h hk).IsCartesianOfDegree ↔ (φ.comp ψ fg' k h' hk').IsCartesianOfDegree := by subst hfg; rfl
theorem ext_part (j : U ⟶ X) [IsOpenImmersion j] {N : D Λ X} (hN : Bdd N) {F Zs : Set X} (hF : F ⊆ (Set.range j)ᶜ)
    (hNF : VanOn N F) (hNZ : VanOn N Zsᶜ) : ∃ (M Q : D Λ X) (T : Tri M N Q), Bdd M ∧ VanOn M (Zs ∩ Set.range j)ᶜ ∧
      VanOn Q (Set.range j ∪ F) := by
  obtain ⟨M, e, he, hge, -⟩ := exists_isExt0 j ((derivedEtalePullback Λ j).obj N)
  have hb := (DerivedArrowOver.cart_isCartesianOfDegree j N).bdd hN
  obtain ⟨ε, hε, -⟩ := he.bij (IsPullback.of_id_snd (f := j))
    (DerivedArrowOver.cartesianArrow j N) (DerivedArrowOver.cart_isCartesianOfDegree _ _) 0 (DerivedArrowOver.id _)
  have hr : ((DerivedArrowOver.cartesianArrow j N).comp ε j 0).IsCartesianOfDegree := by
    rw [isCart_comp_congr (Category.comp_id j).symm 0 _ (by simp) _ (add_zero 0), hε, isCart_comp_congr (Category.comp_id j) 0 _ (by simp) _ (add_zero 0),
      DerivedArrowOver.id_comp]
    exact he.1
  rw [← pullbackMap_comp_cart] at hr
  have hβ : (pullbackArrow₃ j ε).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hr (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨Q, T, hT⟩ := Tri.exists_cone ε
  have hQ : VanOn Q (Set.range j) := van_of_open j (zero_of_a T j (pullbackArrow₃ j ε) hβ (by rw [hT]; exact pullbackMap_comp_cart j ε))
  refine ⟨M, Q, T, ?_, ?_, van_union hQ (van₃ T (van_mono he.2 hF) hNF)⟩
  · obtain ⟨a, ha⟩ := hb; exact ⟨a, hge a ha⟩
  · refine van_mono (van_union he.2 (gam_van he (VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree j N) hNZ))) ?_
    intro x hx
    by_cases h : x ∈ Set.range j
    · exact Or.inr fun hz => hx ⟨hz, h⟩
    · exact Or.inl h
end CartesianExtensionByZero
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace OpenComplementFibreVanishing
open IntegralModel₂ MiddleDegreeVanishing PushforwardActionBijective VanishingLocusUnion OperatorPieceNaturality CartesianExtensionByZero
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
theorem le_of {s' s : TruncationPiece X} (hF : s'.F ⊆ s.F) (hY : (s'.Y : Set X) ⊆ s.Y) (ht : s'.t = s.t) : s'.TruncationPieceLeOver (𝟙 X) s :=
  fun _ => ⟨fun h => hF h, fun hy _ => ⟨hY hy, by rw [ht]; exact id, by rw [ht]; exact id⟩⟩
def opCo {Zs : Set X} (hZ : IsClosed Zs) : X.Opens := ⟨Zsᶜ, hZ.isOpen_compl⟩
theorem pre_eq {s' s : TruncationPiece X} {Zs : Set X} (hZ : IsClosed Zs) (hF : s'.F = s.F)
    (hY : (s'.Y : Set X) = (s.Y : Set X) \ Zs) (ht : s'.t = s.t) :
    s'.pre (opCo hZ).ι = s.pre (opCo hZ).ι := by
  obtain ⟨F', cF', Y', dj', t'⟩ := s'
  obtain ⟨F, cF, Y, dj, t⟩ := s
  simp only at hF hY ht
  subst hF ht
  unfold TruncationPiece.pre
  congr 1
  ext x
  have hx : (opCo hZ).ι x ∉ Zs := by
    have := (opCo hZ).ι_apply x ▸ x.2; exact this
  show _ ∈ (Y' : Set X) ↔ _ ∈ (Y : Set X)
  rw [hY]; exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
theorem fib_van (hP : PieceCalculus Λ) {s s' : TruncationPiece X} {Zs : Set X} (hZ : IsClosed Zs) (hF : s'.F = s.F)
    (hY : (s'.Y : Set X) = (s.Y : Set X) \ Zs) (ht : s'.t = s.t) {P : D Λ X} (hPb : Bdd P) {N : D Λ X}
    (T : Tri N (s.ob P) (s'.ob P)) (hb : T.b = TruncationPiece.lo s' s (DerivedArrowOver.id P)) : VanOn N Zsᶜ ∧ VanOn N s.F := by
  refine ⟨?_, van₁ T (hP.out s P).1 (hF ▸ (hP.out s' P).1)⟩
  have hle : s'.TruncationPieceLeOver (𝟙 X) s := le_of hF.subset (by rw [hY]; exact Set.sdiff_subset) ht
  have hpe := pre_eq hZ hF hY ht
  have hbι := (DerivedArrowOver.cart_isCartesianOfDegree (opCo hZ).ι P).bdd hPb
  have c' : (TruncationPiece.lo (s'.pre (opCo hZ).ι) s' (DerivedArrowOver.cartesianArrow (opCo hZ).ι P)).comp (TruncationPiece.lo s' s (DerivedArrowOver.id P)) (opCo hZ).ι 0 =
      TruncationPiece.lo (s'.pre (opCo hZ).ι) s (DerivedArrowOver.cartesianArrow (opCo hZ).ι P) := by
    rw [hP.comp (opCo hZ).ι (Category.comp_id _) (add_zero 0) _ _ (le_pre _ _) hle hbι hPb hPb, DerivedArrowOver.comp_id]
  have hc : (TruncationPiece.lo (s'.pre (opCo hZ).ι) s (DerivedArrowOver.cartesianArrow (opCo hZ).ι P)).IsCartesianOfDegree := by
    rw [hpe]; exact hP.cartesianEtale s _ hPb (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨d, hd⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (opCo hZ).ι (s'.ob P)).bij (𝟙 _) (opCo hZ).ι (by simp) 0 0 (by simp) _).2
    (TruncationPiece.lo (s'.pre (opCo hZ).ι) s' (DerivedArrowOver.cartesianArrow (opCo hZ).ι P))
  have hd' : d.comp (DerivedArrowOver.cartesianArrow (opCo hZ).ι (s'.ob P)) (opCo hZ).ι 0 = TruncationPiece.lo (s'.pre (opCo hZ).ι) s' (DerivedArrowOver.cartesianArrow (opCo hZ).ι P) := hd
  have hdc : d.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hd']; exact hP.cartesianEtale s' _ hPb (DerivedArrowOver.cart_isCartesianOfDegree _ _))
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have key : (d.comp (pullbackArrow₃ (opCo hZ).ι (TruncationPiece.lo s' s (DerivedArrowOver.id P))) (𝟙 _) 0).comp (DerivedArrowOver.cartesianArrow (opCo hZ).ι (s.ob P)) (opCo hZ).ι 0 =
      TruncationPiece.lo (s'.pre (opCo hZ).ι) s (DerivedArrowOver.cartesianArrow (opCo hZ).ι P) := by
    rw [comp_assoc_degree_zero _ _ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _), pullbackMap_comp_cart,
      ← comp_assoc_degree_zero _ _ _ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (Category.id_comp _), hd', c']
  have hpb : (pullbackArrow₃ (opCo hZ).ι (TruncationPiece.lo s' s (DerivedArrowOver.id P))).IsCartesianOfDegree :=
    (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).1 (DerivedArrowOver.IsPush.of_comp _ _ ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2
      (DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [key]; exact hc) (DerivedArrowOver.cart_isCartesianOfDegree _ _))) ((DerivedArrowOver.isPush_iff_isCartesianOfDegree d).2 hdc))
  have := van_of_open (opCo hZ).ι (zero_of_b T (opCo hZ).ι _ hpb (by rw [hb]; exact pullbackMap_comp_cart _ _))
  rwa [Scheme.Opens.range_ι] at this
end OpenComplementFibreVanishing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PullPushTriangle
open IntegralModel₂ MiddleDegreeVanishing PushforwardActionBijective
variable {Λ : Type} [CommRing Λ] {C X Y : SmallScheme₂}
theorem phi_tri (f : C ⟶ X) (g : C ⟶ Y) {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃) (h₁ : Bdd K₁) (h₂ : Bdd K₂) :
    ∃ (L₁ L₂ L₃ : D Λ Y) (T' : Tri L₁ L₂ L₃) (ψ₁ : DerivedArrowOver g 0 ((derivedEtalePullback Λ f).obj K₁) L₁) (ψ₂ : DerivedArrowOver g 0 ((derivedEtalePullback Λ f).obj K₂) L₂)
      (ψ₃ : DerivedArrowOver g 0 ((derivedEtalePullback Λ f).obj K₃) L₃) (κ₁ : DerivedArrowOver (𝟙 Y) 0 (chosenDerivedPush g ((derivedEtalePullback Λ f).obj K₁)) L₁)
      (κ₂ : DerivedArrowOver (𝟙 Y) 0 (chosenDerivedPush g ((derivedEtalePullback Λ f).obj K₂)) L₂) (κ₃ : DerivedArrowOver (𝟙 Y) 0 (chosenDerivedPush g ((derivedEtalePullback Λ f).obj K₃)) L₃),
      ψ₁.IsPush ∧ ψ₂.IsPush ∧ ψ₃.IsPush ∧ (derivedPushArrow g _).comp κ₁ g 0 = ψ₁ ∧ (derivedPushArrow g _).comp κ₂ g 0 = ψ₂ ∧
      (derivedPushArrow g _).comp κ₃ g 0 = ψ₃ ∧
      (chosenDerivedPushMap g (pullbackArrow₃ f T.a)).comp κ₁ (𝟙 Y) 0 = κ₂.comp T'.a (𝟙 Y) 0 ∧
      (chosenDerivedPushMap g (pullbackArrow₃ f T.b)).comp κ₂ (𝟙 Y) 0 = κ₃.comp T'.b (𝟙 Y) 0 := by
  have h₃ : Bdd K₃ := T.bdd₃ h₁ h₂
  have hb₁ := (DerivedArrowOver.cart_isCartesianOfDegree f K₁).bdd h₁
  have hb₂ := (DerivedArrowOver.cart_isCartesianOfDegree f K₂).bdd h₂
  have hb₃ := (DerivedArrowOver.cart_isCartesianOfDegree f K₃).bdd h₃
  obtain ⟨TC, hTC⟩ := Tri.exists_pull (T' := T) f (DerivedArrowOver.cartesianArrow f K₁) (DerivedArrowOver.cartesianArrow f K₂) (DerivedArrowOver.cartesianArrow f K₃)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨L₁, L₂, L₃, T', ψ₁, ψ₂, ψ₃, hA, p₁, p₂, p₃⟩ := Tri.exists_push TC g hb₁ hb₂
  obtain ⟨κ₁, k₁⟩ := kap_ex (derivedPushArrow_push g hb₁) ψ₁
  obtain ⟨κ₂, k₂⟩ := kap_ex (derivedPushArrow_push g hb₂) ψ₂
  obtain ⟨κ₃, k₃⟩ := kap_ex (derivedPushArrow_push g hb₃) ψ₃
  have ea : TC.a = pullbackArrow₃ f T.a := eq_pbm_of_comp_cart f T.a TC.a hTC.a
  have eb : TC.b = pullbackArrow₃ f T.b := eq_pbm_of_comp_cart f T.b TC.b hTC.b
  refine ⟨L₁, L₂, L₃, T', ψ₁, ψ₂, ψ₃, κ₁, κ₂, κ₃, p₁, p₂, p₃, k₁, k₂, k₃, ?_, ?_⟩
  · apply ((derivedPushArrow_push g hb₂).bij (𝟙 Y) g (by simp) 0 0 (by simp) L₁).1
    simp only
    rw [← comp_assoc_degree_zero _ _ _ (Category.comp_id g) (Category.id_comp _) (Category.comp_id g) (Category.comp_id g), pushforwardMap_spec g hb₂,
      comp_assoc_degree_zero _ _ _ (Category.id_comp g) (Category.comp_id g) (Category.comp_id g) (Category.id_comp g), k₁, ← ea, hA.a,
      ← k₂, comp_assoc_degree_zero _ _ _ (Category.comp_id g) (Category.id_comp _) (Category.comp_id g) (Category.comp_id g)]
  · apply ((derivedPushArrow_push g hb₃).bij (𝟙 Y) g (by simp) 0 0 (by simp) L₂).1
    simp only
    rw [← comp_assoc_degree_zero _ _ _ (Category.comp_id g) (Category.id_comp _) (Category.comp_id g) (Category.comp_id g), pushforwardMap_spec g hb₃,
      comp_assoc_degree_zero _ _ _ (Category.id_comp g) (Category.comp_id g) (Category.comp_id g) (Category.id_comp g), k₂, ← eb, hA.b,
      ← k₃, comp_assoc_degree_zero _ _ _ (Category.comp_id g) (Category.id_comp _) (Category.comp_id g) (Category.comp_id g)]
end PullPushTriangle
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PullPushVanishingLocus
open IntegralModel₂ MiddleDegreeVanishing PushforwardActionBijective PushforwardPieceComparison OperatorPieceNaturality PullPushTriangle VanishingLocusUnion CartesianExtensionByZero OpenComplementFibreVanishing
variable {Λ : Type} [CommRing Λ]
theorem van_id {X : SmallScheme₂} {K : D Λ X} {S : Set X} (h : VanOn K S) : VanOn ((derivedEtalePullback Λ (𝟙 X)).obj K) S :=
  VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree (𝟙 X) K) h
theorem van_phi {X C Y : SmallScheme₂} [IsQuasiCompactSeparated X] (c₁ : C ⟶ Y) (c₂ : C ⟶ X) (hc₂ : UniversalPushforwardBaseChange Λ c₂) {K : D Λ Y} (hK : Bdd K) {L : D Λ X}
    {ψ : DerivedArrowOver c₂ 0 ((derivedEtalePullback Λ c₁).obj K) L} (hψ : ψ.IsPush) {S : Set X} {S' : Set Y} (hv : VanOn K S')
    (h : ∀ y, c₂ y ∈ S → c₁ y ∈ S') : VanOn L S :=
  vanOn_of_isPush_of_vanOn_preimage hc₂ hψ ((DerivedArrowOver.cart_isCartesianOfDegree c₁ K).bdd hK) (van_mono (VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree c₁ K) hv) fun y hy => h y hy)
end PullPushVanishingLocus
theorem shK_of (Λ : Type) [CommRing Λ] (l : ℕ) {k : ℕ} [Coef Λ l k] (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hD : OpDef Λ l)
    (_hDg : OperatorDiagonal Λ l) (hY : ShY Λ l) (hO : LiftOfObstructionVanishing Λ) : ShK Λ l := by
  open PushforwardActionBijective PushforwardPieceComparison OperatorPieceNaturality PullPushTriangle VanishingLocusUnion CartesianExtensionByZero OpenComplementFibreVanishing PullPushVanishingLocus in
  intro O K _ _ _ _ _ hl hL A γ n s s' Z _ hPB hZ hZsp hDiv hFsp hspY hst hs't hF hYs hAs hAs' hQF hQF' hrel hkh b z
  have hMA := (hM O K hl hL).1
  have hΨ : Bdd (A.Ψ Λ) := ⟨0, (hMA A).2.2.1⟩
  have hΨC : Bdd (γ.C.Ψ Λ) := ⟨0, (hMA γ.C).2.2.1⟩
  have hD' := hD O K hl hL A A γ hPB
  have hc₂ : UniversalPushforwardBaseChange Λ γ.c₂ := hD'.1
  have hop := hD'.2.2.2.2
  have hW : ∀ t : TruncationPiece A.M, Bdd (t.ob (A.Ψ Λ)) := fun t => ⟨0, (hP.bdd t 0 (hMA A).2.2.1).1⟩
  have hcW : ∀ t : TruncationPiece A.M, Bdd ((derivedEtalePullback Λ γ.c₁).obj (t.ob (A.Ψ Λ))) := fun t => (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd (hW t)
  have ht : s'.t = s.t := hs't.trans hst.symm
  have hle : s'.TruncationPieceLeOver (𝟙 A.M) s := le_of hF.subset (by rw [hYs]; exact Set.sdiff_subset) ht
  obtain ⟨N, TN, hTN⟩ := Tri.exists_fiber (TruncationPiece.lo s' s (DerivedArrowOver.id (A.Ψ Λ)))
  have hN : Bdd N := TN.bdd₁ (hW s) (hW s')
  have hcN : Bdd ((derivedEtalePullback Λ γ.c₁).obj N) := (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hN
  obtain ⟨hNZ, hNF⟩ := fib_van hP hZ hF hYs ht hΨ TN hTN
  have hdj : s.F ⊆ (Set.range s.Y.ι)ᶜ := by
    rw [Scheme.Opens.range_ι]; exact fun x hx hy => Set.disjoint_left.1 s.dj hx hy
  obtain ⟨M, Q, TM, hMb, hMv, hQv⟩ := ext_part s.Y.ι hN hdj hNF hNZ
  rw [Scheme.Opens.range_ι] at hMv hQv
  have hSY := hY O K hl hL A γ n s Z hPB hZ hZsp hDiv hFsp hspY hst hAs hQF hQF' hrel hkh
    (TN.a.comp TM.a (𝟙 A.M) 0) hMb hMv
  rw [derivedPullbackMap_comp, chosenDerivedPushMap_comp₂ _ (hcW s) hcN] at hSY
  obtain ⟨L₁, L₂, L₃, T', ψ₁, ψ₂, ψ₃, κ₁, κ₂, κ₃, p₁, p₂, p₃, k₁, k₂, k₃, ea, eb⟩ := phi_tri γ.c₁ γ.c₂ TN hN (hW s)
  obtain ⟨R₁, R₂, R₃, TR, ρ₁, ρ₂, ρ₃, μ₁, μ₂, μ₃, q₁, q₂, q₃, m₁, m₂, m₃, fa, -⟩ := phi_tri γ.c₁ γ.c₂ TM hMb hN
  have ad : ∀ y, γ.c₂ y ∈ (s.Y : Set A.M) → γ.c₁ y ∈ (s.Y : Set A.M) ∪ s.F := fun y hy => by
    by_cases h : γ.c₁ y ∈ s.F
    · exact Or.inr h
    · exact Or.inl ((hAs y).2 hy h).1
  have ad' : ∀ y, γ.c₂ y ∈ (s'.Y : Set A.M) → γ.c₁ y ∈ Zᶜ ∪ s.F := fun y hy => by
    by_cases h : γ.c₁ y ∈ s'.F
    · exact Or.inr (hF ▸ h)
    · have h' := ((hAs' y).2 hy h).1
      have h'' : γ.c₁ y ∈ (s'.Y : Set A.M) := h'
      rw [hYs] at h''; exact Or.inl h''.2
  have hNv : VanOn N (Zᶜ ∪ s.F) := van_union hNZ hNF
  have hL₁Y : VanOn L₁ (s'.Y : Set A.M) := van_phi γ.c₁ γ.c₂ hc₂ hN p₁ hNv ad'
  have hL₁F : VanOn L₁ s'.F := van_phi γ.c₁ γ.c₂ hc₂ hN p₁ hNF fun y hy => hF ▸ (hAs' y).1 hy
  have hRN : VanOn (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N)) s.F :=
    van_phi γ.c₁ γ.c₂ hc₂ hN (derivedPushArrow_push _ hcN) hNF fun y hy => (hAs y).1 hy
  have hR₃ : VanOn R₃ (s.Y : Set A.M) := van_phi γ.c₁ γ.c₂ hc₂ (TM.bdd₃ hMb hN) q₃ hQv ad
  have hG : (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (A.Ψ Λ))).comp ((γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ (pullbackArrow₃ γ.c₁ TN.a)) (𝟙 A.M) 0) s.Y.ι 0 = 0 := by
    have e1 : ((DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (A.Ψ Λ))).comp ((γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ (pullbackArrow₃ γ.c₁ TN.a)) (𝟙 A.M) 0)
        s.Y.ι 0).comp (chosenDerivedPushMap γ.c₂ (pullbackArrow₃ γ.c₁ TM.a)) s.Y.ι 0 = 0 := by
      rw [comp_assoc_degree_zero _ _ _ (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _), hom_comp_assoc_over_id]; exact hSY
    have e2 : (((DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (A.Ψ Λ))).comp ((γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ (pullbackArrow₃ γ.c₁ TN.a)) (𝟙 A.M) 0)
        s.Y.ι 0).comp μ₂ s.Y.ι 0).comp TR.a s.Y.ι 0 = 0 := by
      rw [comp_assoc_degree_zero _ _ _ (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _), ← fa,
        ← comp_assoc_degree_zero _ _ _ (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _), e1, DerivedArrowOver.zero_comp]
    obtain ⟨y, hy⟩ := TR.hom_pullback_exact_two s.Y.ι 0 _ _ e2
    rw [hom_eq_zero_of_vanishes_on_range y (by rw [Scheme.Opens.range_ι]; exact hR₃), DerivedArrowOver.zero_comp] at hy
    apply ((isCartesian_of_isPush_of_isPush (derivedPushArrow_push _ hcN) q₂ m₂).bij s.Y.ι s.Y.ι (by simp) 0 0 (by simp) _).1
    simp only
    rw [DerivedArrowOver.zero_comp]; exact hy.symm
  have hH : (γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ (pullbackArrow₃ γ.c₁ TN.a)) (𝟙 A.M) 0 = 0 := by
    obtain ⟨dr, hdr⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (s.ob (A.Ψ Λ))).bij (𝟙 _) s.Y.ι (by simp) 0 0 (by simp) _).2
      (s.res (A.Ψ Λ))
    have hdr' : dr.comp (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (A.Ψ Λ))) s.Y.ι 0 = s.res (A.Ψ Λ) := hdr
    apply (hP.adj s (𝟙 A.M) 0 _ hΨ (van_id hRN)).1
    simp only
    rw [DerivedArrowOver.comp_zero, ← hdr', comp_assoc_degree_zero _ _ _ (Category.id_comp _) (Category.comp_id _) rfl (by simp), hG, DerivedArrowOver.comp_zero]
  have hu2 : ((γ.opA Λ s).comp κ₂ (𝟙 A.M) 0).comp T'.a (𝟙 A.M) 0 = 0 := by
    rw [hom_comp_assoc_over_id, ← ea, ← hom_comp_assoc_over_id, hH, DerivedArrowOver.zero_comp]
  have h3 : ∀ c : DerivedArrowOver (𝟙 A.M) (-1) (s'.ob (A.Ψ Λ)) L₁, c = 0 := by
    intro c
    apply (hP.adj s' (𝟙 A.M) (-1) _ hΨ (van_id hL₁F)).1
    simp only
    rw [DerivedArrowOver.comp_zero]
    exact hom_eq_zero_of_vanishes_on_range _ (by rw [Category.comp_id, Scheme.Opens.range_ι]; exact hL₁Y)
  have h1 : TN.b.comp ((γ.opA Λ s).comp κ₂ (𝟙 A.M) 0) (𝟙 A.M) 0 =
      ((γ.opA Λ s').comp κ₃ (𝟙 A.M) 0).comp T'.b (𝟙 A.M) 0 := by
    rw [← hom_comp_assoc_over_id, hTN, operatorArrow_naturality hP γ s s' hΨ hΨC hc₂ hle hAs hAs', hom_comp_assoc_over_id, ← hTN, eb, ← hom_comp_assoc_over_id]
  obtain ⟨x, hx⟩ := hO TN T' _ _ h1 hu2 h3
  obtain ⟨q, hq₃⟩ := (push_act_bij p₃ b).2 ((DerivedArrowOver.cartesianArrow γ.c₁ (s'.ob (A.Ψ Λ))).act z b)
  have hq : (derivedPushArrow γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj (s'.ob (A.Ψ Λ)))).act (κ₃.act q b) b =
      (DerivedArrowOver.cartesianArrow γ.c₁ (s'.ob (A.Ψ Λ))).act z b := by
    rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (zero_add b) (zero_add b) (add_zero 0), k₃]; exact hq₃
  refine ⟨x.act q b, ?_⟩
  rw [op_spec hP γ s' hΨC hc₂ (hop s' s' hAs') b z _ hq,
    DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add b) (zero_add b) (add_zero 0), ← hx,
    ← DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add b) (zero_add b) (add_zero 0), hTN]
  rfl
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
theorem liftOfObstructionVanishing_holds (Λ : Type) [CommRing Λ] : LiftOfObstructionVanishing Λ := by
  intro Y N L R Φ₁ Φ₂ Φ₃ T T' u v h₁ h₂ h₃
  obtain ⟨y, hA⟩ := EtaleCohomologyTheory.Tri.complete₁ T T' u v h₁
  have hy : T.a.comp y (𝟙 Y) 0 = 0 := hA.a.trans h₂
  obtain ⟨z, hz⟩ := EtaleCohomologyTheory.Tri.ex₁ T (-1) 0 (by norm_num) Φ₁ y hy
  have hy0 : y = 0 := by rw [← hz, h₃ z, DerivedArrowOver.comp_zero]
  have hc : T.c.comp v (𝟙 Y) 1 = 0 := by rw [hA.c, hy0, DerivedArrowOver.zero_comp]
  exact EtaleCohomologyTheory.Tri.ex₃ T 0 1 (by norm_num) Φ₃ v hc
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PurityFromLocalCase
open HomPurity HomPurityLocal
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def LocalPurityAtDivisorPoints : Prop := ∀ (k : ℕ) [Coef Λ l k] (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ (n : ℕ) ⦃Y : SmallScheme₂⦄
  [IsQuasiCompactSeparated Y] (g : Y ⟶ Sp κ) [SmoothOfRelativeDimension n g] (t : Γ(Y, ⊤)), HasTransversalTangentAtZeros g t → ∀ {ζ : Γ(Y, ⊤)}
  (hζ : Prim (l ^ k) ζ) (x₀ : Sp κ ⟶ Y), x₀ ≫ g = 𝟙 _ → x₀ (closedPoint κ) ∈ SectionZeroSet t →
  ∃ (V : SmallScheme₂) (v : V ⟶ Y) (_ : IsOpenImmersion v), x₀ (closedPoint κ) ∈ Set.range v ∧
    HomPurity₂ Λ (l ^ k) (hζ.fn v) (fn v t)
variable {Λ l}
theorem jac_pt {κ : Type} [Field κ] [IsAlgClosed κ] {Y : SmallScheme₂} (g : Y ⟶ Sp κ) [LocallyOfFiniteType g] (y : Y) :
    ∃ x₀ : Sp κ ⟶ Y, x₀ ≫ g = 𝟙 _ ∧ y ⤳ x₀ (closedPoint κ) := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace g
  obtain ⟨p, hp, hpc⟩ := nonempty_inter_closedPoints (Z := closure {y}) ⟨y, subset_closure rfl⟩
    isClosed_closure.isLocallyClosed
  have hpc' : IsClosed {p} := hpc
  refine ⟨pointOfClosedPoint g p hpc', pointOfClosedPoint_comp g p hpc', ?_⟩
  convert (specializes_iff_mem_closure.2 hp) using 1
  exact pointOfClosedPoint_apply g p hpc' _
theorem smoothDivisorPurity_of_locT (hL : LocalPurityAtDivisorPoints Λ l) : SmoothDivisorPurity Λ l := by
  intro k _ κ _ _ hl n Y _ g _ t hdiv ζ hζ P ρ hρ M a b hGE _ hv m
  refine hp_local hζ (fun x _ hz => ?_) ρ hρ M ⟨a, hGE⟩ hv m
  have : Smooth g := SmoothOfRelativeDimension.smooth (n := n) (f := g)
  have : LocallyOfFiniteType g := inferInstance
  obtain ⟨x₀, hx₀, hsp⟩ := jac_pt g x.pt
  have hz₀ : x₀ (closedPoint κ) ∈ SectionZeroSet t := hsp.mem_closed (isClosed_sectionZeroSet t) hz
  obtain ⟨V, v, hvo, hmem, hV⟩ := hL k κ hl n g t hdiv hζ x₀ hx₀ hz₀
  have hxV : x.pt ∈ Set.range v := hsp.mem_open v.isOpenEmbedding.isOpen_range hmem
  have hr : Set.range x.x ⊆ Set.range v := by rintro _ ⟨w, rfl⟩; rw [geometricPoint_apply_eq_pt]; exact hxV
  exact ⟨V, v, hvo, IsOpenImmersion.lift v x.x hr, IsOpenImmersion.lift_fac v x.x hr, hV⟩
end PurityFromLocalCase
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
def RootOfUnityLocallyConstant : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] ⦃V : SmallScheme₂⦄ (g : V ⟶ Sp κ) (x : Sp κ ⟶ V), x ≫ g = 𝟙 _ →
  ∀ (N : ℕ), 0 < N → ∀ (ζ : Γ(V, ⊤)), Prim N ζ → ∃ (W : V.Opens) (ζ₀ : κ), x (closedPoint κ) ∈ W ∧
    Prim N ζ₀ ∧ fn W.ι ζ = cn (W.ι ≫ g) ζ₀
def TransversalZeroRelativeDimensionZero : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] ⦃Y : SmallScheme₂⦄ (g : Y ⟶ Sp κ) [SmoothOfRelativeDimension 0 g]
  (t : Γ(Y, ⊤)), HasTransversalTangentAtZeros g t → ∀ x : Sp κ ⟶ Y, x ≫ g = 𝟙 _ → x (closedPoint κ) ∈ Y.basicOpen t
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
def ChartT : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (n : ℕ) ⦃Y : SmallScheme₂⦄ (g : Y ⟶ Sp κ)
  [SmoothOfRelativeDimension (n + 1) g] (t : Γ(Y, ⊤)) (x : Sp κ ⟶ Y), x ≫ g = 𝟙 _ → x (closedPoint κ) ∉ Y.basicOpen t →
  (∃ ξ : Sp (DualNumber κ) ⟶ Y, ξ ≫ g = specMapOfRingHom₂ (algebraMap κ _) ∧
      specMapOfRingHom₂ (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫ ξ = x ∧ fn ξ t ≠ 0) →
  ∃ (V : SmallScheme₂) (v : V ⟶ Y) (_ : IsOpenImmersion v) (_ : IsAffine V) (h : Fin (n + 1) → Γ(V, ⊤)),
    x (closedPoint κ) ∈ Set.range v ∧ IsChart (v ≫ g) h ∧ h 0 = fn v t
end NearbyCycles
end
end
