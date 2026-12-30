import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.IntegralPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.FiniteMorphismPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.PushPullCalculus
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace NearbyCyclesUnit
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]
theorem psi_eta {A' A : IntegralModel₂ O K} (a : A'.M ⟶ A.M) (d : A'.G ⟶ A.G) (w : d ≫ A.g = A'.g ≫ a)
    (h' : (A'.φΨ Λ).IsPush) (h : (A.φΨ Λ).IsPush)
    (hc : (A'.φΨ Λ).comp (psi Λ a d w) (A'.g ≫ a) 0 = (DerivedArrowOver.u d).comp (A.φΨ Λ) (A'.g ≫ a) 0 w) :
    (psi Λ a d w).comp (A.eta Λ) a 0 = (A'.eta Λ).comp (DerivedArrowOver.u a) a 0 := by
  apply (h'.bij a (A'.g ≫ a) rfl 0 0 (by simp) (done Λ A.M)).1
  show (A'.φΨ Λ).comp ((psi Λ a d w).comp (A.eta Λ) a 0) (A'.g ≫ a) 0 =
    (A'.φΨ Λ).comp ((A'.eta Λ).comp (DerivedArrowOver.u a) a 0) (A'.g ≫ a) 0
  rw [← DerivedArrowOver.comp_assoc (A'.φΨ Λ) (psi Λ a d w) (A.eta Λ) (ef := A'.g ≫ a) (fg := a) (efg := A'.g ≫ a) (a := 0) (b := 0)
      (c := 0) rfl (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), hc,
    DerivedArrowOver.comp_assoc (DerivedArrowOver.u d) (A.φΨ Λ) (A.eta Λ) (ef := A'.g ≫ a) (fg := A.g) (efg := A'.g ≫ a) (a := 0) (b := 0)
      (c := 0) w (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0),
    LiftedPointFrames.eta_spec h,
    ← DerivedArrowOver.comp_assoc (A'.φΨ Λ) (A'.eta Λ) (DerivedArrowOver.u a) (ef := A'.g) (fg := a) (efg := A'.g ≫ a) (a := 0) (b := 0)
      (c := 0) (Category.comp_id _) (Category.id_comp _) rfl (add_zero 0) (add_zero 0) (add_zero 0),
    LiftedPointFrames.eta_spec h', CompositePresentationTrace.u_comp d A.g w, CompositePresentationTrace.u_comp A'.g a rfl]
end NearbyCyclesUnit
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace SmallPointVanishing
variable {Λ : Type} [CommRing Λ] {Y : SmallScheme₂}

theorem exists_inverse_of_isCartesianOfDegree {F F₀ : D Λ Y} {d : ℤ} (e : DerivedArrowOver (𝟙 Y) d F F₀) (he : e.IsCartesianOfDegree) :
    ∃ δ : DerivedArrowOver (𝟙 Y) (-d) F₀ F, δ.comp e (𝟙 Y) 0 = DerivedArrowOver.id F₀ ∧ e.comp δ (𝟙 Y) 0 = DerivedArrowOver.id F := by
  obtain ⟨δ, hδ⟩ := (he.bij (𝟙 Y) (𝟙 Y) (Category.id_comp _) (-d) 0 (by omega) F₀).2 (DerivedArrowOver.id F₀)
  simp only at hδ
  refine ⟨δ, hδ, ?_⟩
  apply (he.bij (𝟙 Y) (𝟙 Y) (Category.id_comp _) 0 d (by omega) F).1
  simp only
  rw [DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := d) e δ e (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (by omega) (by omega)
    (by omega), hδ, DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]

theorem exists_sh {G F : D Λ Y} (d : ℤ) [G.IsGE d] [G.IsLE d] [F.IsGE d] [F.IsLE d] (a : DerivedArrowOver (𝟙 Y) 0 F G) :
    ∃ (G₀ F₀ : Sh Λ Y) (s : (pb Λ (𝟙 Y)).obj G₀ ⟶ F₀), (s = 0 → a = 0) ∧
      ∀ {T : SmallScheme₂} (x : T ⟶ Y), (DerivedArrowOver.cartesianArrow x F).comp a x 0 = 0 → (pb Λ x).map s = 0 := by
  obtain ⟨G₀, eG, hG⟩ := exists_single_isCartesianOfDegree G d
  obtain ⟨F₀, eF, hF⟩ := exists_single_isCartesianOfDegree F d
  obtain ⟨δ, -, hδ2⟩ := exists_inverse_of_isCartesianOfDegree eF hF
  obtain ⟨s, hs⟩ := DerivedArrowOver.ofSh_bij.2 (δ.comp (a.comp eG (𝟙 Y) d) (𝟙 Y) 0)
  refine ⟨G₀, F₀, s, fun h0 => ?_, fun {T} x hx => ?_⟩
  · have hb0 : δ.comp (a.comp eG (𝟙 Y) d) (𝟙 Y) 0 = 0 := by rw [← hs, h0, ArrowVanishingAtPoints.ofSh_zero]
    have h1 : a.comp eG (𝟙 Y) d = 0 := by
      have e1 : eF.comp (δ.comp (a.comp eG (𝟙 Y) d) (𝟙 Y) 0) (𝟙 Y) d = a.comp eG (𝟙 Y) d := by
        rw [← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := d) eF δ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (by omega)
          (by omega) (by omega), hδ2, DerivedArrowOver.id_comp]
      rw [← e1, hb0, DerivedArrowOver.comp_zero]
    exact (hG.bij (𝟙 Y) (𝟙 Y) (Category.id_comp _) 0 d (by omega) F).1 (by simp only; rw [h1, DerivedArrowOver.zero_comp])
  · obtain ⟨δ', hδ'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x F).bij (𝟙 T) x (Category.id_comp x) (-d) (-d) (by omega)
      ((derivedEtalePullback Λ x).obj ((singleTerm₂ Λ Y).obj F₀))).2 ((DerivedArrowOver.cartesianArrow x ((singleTerm₂ Λ Y).obj F₀)).comp δ x (-d))
    simp only at hδ'
    have hb : (DerivedArrowOver.cartesianArrow x ((singleTerm₂ Λ Y).obj F₀)).comp (δ.comp (a.comp eG (𝟙 Y) d) (𝟙 Y) 0) x 0 = 0 := by
      rw [← DerivedArrowOver.comp_assoc (a := -d) (b := 0) (c := 0) (DerivedArrowOver.cartesianArrow x _) δ _ (Category.comp_id x) (Category.id_comp _) (Category.comp_id x)
        (by omega) (by omega) (by omega), ← hδ',
        DerivedArrowOver.comp_assoc (a := -d) (b := d) (c := 0) δ' (DerivedArrowOver.cartesianArrow x F) _ (Category.id_comp x) (Category.comp_id x) (Category.comp_id x)
          (by omega) (by omega) (by omega),
        ← DerivedArrowOver.comp_assoc (a := 0) (b := d) (c := d) (DerivedArrowOver.cartesianArrow x F) a eG (Category.comp_id x) (Category.id_comp _) (Category.comp_id x)
          (by omega) (by omega) (by omega), hx, DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero]
    obtain ⟨θ, hθ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x ((singleTerm₂ Λ Y).obj F₀)).bij (𝟙 T) x (Category.id_comp x) 0 0 rfl
      ((singleTerm₂ Λ T).obj ((pb Λ x).obj F₀))).2 (DerivedArrowOver.ofSh (𝟙 ((pb Λ x).obj F₀)))
    simp only at hθ
    have h2 : (DerivedArrowOver.ofSh (𝟙 ((pb Λ x).obj F₀))).comp (DerivedArrowOver.ofSh s) x 0 = 0 := by
      rw [← hθ, hs, DerivedArrowOver.comp_assoc θ (DerivedArrowOver.cartesianArrow x _) _ (Category.id_comp x) (Category.comp_id x) (Category.comp_id x)
        (add_zero 0) (add_zero 0) (add_zero 0), hb, DerivedArrowOver.comp_zero]
    rw [DerivedArrowOver.ofSh_comp (𝟙 ((pb Λ x).obj F₀)) s (Category.comp_id x), ← ArrowVanishingAtPoints.ofSh_zero] at h2
    have h3 := DerivedArrowOver.ofSh_bij.1 h2
    rw [Category.comp_id] at h3
    have h4 := congrArg (fun k => (pbComp Λ x (𝟙 Y) x (Category.comp_id x)).hom.app G₀ ≫ k) h3
    simpa using h4

theorem eq_zero_of_small {G F : D Λ Y} (d : ℤ) [G.IsGE d] [G.IsLE d] [F.IsGE d] [F.IsLE d] (a : DerivedArrowOver (𝟙 Y) 0 F G)
    (h : ∀ x : GPt Y, x.Small → (DerivedArrowOver.cartesianArrow x.x F).comp a x.x 0 = 0) : a = 0 := by
  obtain ⟨G₀, F₀, s, h1, h2⟩ := exists_sh d a
  exact h1 (sh_ext_small s 0 fun x hx => by rw [h2 x.x (h x hx), Functor.map_zero])

end SmallPointVanishing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem universalArrowCondition_of {k : ℕ} [Coef Λ l k] (hPN : ConcentratedInDegreeTwo Λ l) (hSG : SheafG Λ l) (hSA : StalkA Λ l) : UniversalArrowCondition Λ l := by
  intro O K _ _ _ _ _ hl hLP A γ n s Z _ hPB hZ hZs hDiv hF hY ht hAdm hQ hQ' hRel hkh N ι hNb hNv huniv
  have hH : PieceStandingHypotheses Λ A γ s Z := ⟨hPB, hZ, hZs, hDiv, hF, hY, ht, hAdm, hQ, hQ', hRel, hkh⟩
  have hU : IsUnivY Λ s.Y Z ι := ⟨hNb, hNv, huniv⟩
  obtain ⟨hN2, hN2'⟩ := hPN k O K hl hLP A γ n s Z hH ι hU
  obtain ⟨hG2, hG2', hGv⟩ := hSG O K hl hLP A γ n s Z hH ι hU
  have hSt := hSA O K hl hLP A γ n s Z hH ι hU
  set v := s.Y.ι with hv
  set Φ := (γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ (pullbackArrow₃ γ.c₁ ι)) (𝟙 A.M) 0 with hΦ
  set G := (derivedEtalePullback Λ v).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N)) with hGdef
  obtain ⟨E, eG, heG, -, -⟩ := exists_isExt0 v G
  have hEv : VanOn E (Z ∩ (s.Y : Set A.M))ᶜ := by
    intro x hx
    by_cases hxY : x.pt ∈ Set.range v
    · obtain ⟨y, hy⟩ := exists_geometricPoint_lift_openImmersion x hxY
      have hy' : (GPt.mk x.Ω y).pt ∈ (v.base ⁻¹' Z)ᶜ := by
        have e0 := congrArg (fun f : Sp x.Ω ⟶ A.M => f (IsLocalRing.closedPoint x.Ω)) hy
        rw [Scheme.Opens.range_ι] at hxY
        intro hz
        have hz' : x.x (IsLocalRing.closedPoint x.Ω) ∈ Z := by rw [← e0]; exact hz
        exact hx ⟨hz', hxY⟩
      have hz : IsZero ((derivedEtalePullback Λ y).obj G) := hGv (GPt.mk x.Ω y) hy'
      have hc : ((DerivedArrowOver.cartesianArrow y G).comp eG x.x 0 hy (add_zero 0)).IsCartesianOfDegree :=
        DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree y G) heG.1 hy (add_zero 0)
      exact res_isZero_tgt hc hz
    · exact heG.2 x hxY
  have sq : IsPullback v (𝟙 s.Y.toScheme) (𝟙 A.M) v := IsPullback.of_vert_isIso ⟨by simp⟩
  obtain ⟨Φ', hΦ'⟩ := (heG.bijective_cartesian_comp_of_ext0 sq (DerivedArrowOver.cartesianArrow v (s.ob (A.Ψ Λ))) (DerivedArrowOver.cart_isCartesianOfDegree _ _) 0 v (Category.comp_id _)).2
    ((pullbackArrow₃ v Φ).comp eG v 0)
  simp only at hΦ'
  obtain ⟨m, hm, -⟩ := huniv hEv Φ'
  obtain ⟨θ, hθ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree v E).bij (𝟙 _) v (Category.id_comp _) 0 0 (add_zero 0) G).2 eG
  simp only at hθ
  have hθc : θ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hθ ▸ heG.1) (DerivedArrowOver.cart_isCartesianOfDegree v E)
  obtain ⟨δ, -, hθδ⟩ := ArrowVanishingAtPoints.exists_inverse_of_isCartesian_zero θ hθc
  have hpΦ' : pullbackArrow₃ v Φ' = (pullbackArrow₃ v Φ).comp θ (𝟙 _) 0 := by
    apply PushPullArrowCalculus.pullbackMap_eq
    rw [DerivedArrowOver.comp_assoc (pullbackArrow₃ v Φ) θ (DerivedArrowOver.cartesianArrow v E) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (add_zero 0) (add_zero 0) (add_zero 0), hθ, hΦ']
  set a : DerivedArrowOver (𝟙 s.Y.toScheme) 0 ((derivedEtalePullback Λ v).obj N) G := (pullbackArrow₃ v m).comp δ (𝟙 _) 0 with ha
  have hrel : (pullbackArrow₃ v ι).comp a (𝟙 _) 0 = pullbackArrow₃ v Φ := by
    rw [ha, ← DerivedArrowOver.comp_assoc (pullbackArrow₃ v ι) (pullbackArrow₃ v m) δ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (add_zero 0) (add_zero 0) (add_zero 0), ← PushPullArrowCalculus.pullbackMap_comp₂, hm, hpΦ',
      DerivedArrowOver.comp_assoc (pullbackArrow₃ v Φ) θ δ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (add_zero 0) (add_zero 0) (add_zero 0), hθδ, DerivedArrowOver.comp_id]
  have ha0 : a = 0 := by
    apply SmallPointVanishing.eq_zero_of_small 2 a
    intro x _
    by_cases hxZ : v x.pt ∈ Z
    · exact hSt a hrel x hxZ
    · refine DerivedArrowOver.eq_zero_of_van _ isClosed_univ (fun p hp => absurd hp (by simp)) hGv (fun p _ => ?_)
      have : p = IsLocalRing.closedPoint x.Ω := Subsingleton.elim _ _
      subst this
      exact hxZ
  rw [← PushPullArrowCalculus.pullbackMap_comp_cart v Φ, ← hrel, ha0, DerivedArrowOver.comp_zero, DerivedArrowOver.zero_comp]

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles

theorem shY_of_parts (Λ : Type) [CommRing Λ] (l : ℕ) {k : ℕ} [Coef Λ l k] (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hPN : ConcentratedInDegreeTwo Λ l)
    (hSG : SheafG Λ l) (hSA : StalkA Λ l) : ShY Λ l :=
  shY_of_universalArrowSheafOnOpen (universalArrowCondition_of (k := k) hPN hSG hSA) hP hM

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

def FibFin : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M) (Z : Set A.M),
  PieceStandingHypotheses Λ A γ s Z → ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ s.Y.toScheme),
  ∃ S : Finset {w : Sp Ω ⟶ pullback γ.c₂ (x ≫ s.Y.ι) // w ≫ pullback.snd _ _ = 𝟙 _},
    (∀ w ∈ S, γ.c₁ (pullback.fst γ.c₂ (x ≫ s.Y.ι) (w.1 (closedPoint Ω))) ∈ Z ∩ (s.Y : Set A.M)) ∧
    (∀ t, γ.c₁ (pullback.fst γ.c₂ (x ≫ s.Y.ι) t) ∈ Z ∩ (s.Y : Set A.M) → ∃ w ∈ S, w.1 (closedPoint Ω) = t) ∧
    (s.Y.ι (x (closedPoint Ω)) ∉ Z → S = ∅)

def FinSupp : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (T : SmallScheme₂) (q : T ⟶ Sp Ω) [IsSeparated q] (K : D Λ T)
  (L : D Λ (Sp Ω)) (φ : DerivedArrowOver q 0 K L) (S : Finset {w : Sp Ω ⟶ T // w ≫ q = 𝟙 _}) (a b : ℤ), φ.IsPush →
  (∀ y : GPt T, (∀ w ∈ S, y.pt ≠ w.1 (closedPoint Ω)) → IsZero ((derivedEtalePullback Λ y.x).obj K)) →
  (∀ w ∈ S, ((derivedEtalePullback Λ w.1).obj K).IsGE a ∧ ((derivedEtalePullback Λ w.1).obj K).IsLE b) →
  L.IsGE a ∧ L.IsLE b ∧ (S = ∅ → IsZero L)

namespace PullbackDegreeBounds
variable {Λ}

def pbIso {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (K : D Λ Z) :
    (derivedEtalePullback Λ f).obj ((derivedEtalePullback Λ g).obj K) ≅ (derivedEtalePullback Λ fg).obj K := (derivedPullbackCompIso Λ f g fg h).app K

theorem isGE_iso {X : SmallScheme₂} {K L : D Λ X} (e : K ≅ L) (n : ℤ) (h : K.IsGE n) : L.IsGE n :=
  DerivedCategory.TStructure.t.isGE_of_iso e n

theorem isLE_iso {X : SmallScheme₂} {K L : D Λ X} (e : K ≅ L) (n : ℤ) (h : K.IsLE n) : L.IsLE n :=
  DerivedCategory.TStructure.t.isLE_of_iso e n

theorem isGE_pull {X Y : SmallScheme₂} (f : X ⟶ Y) {L : D Λ Y} (n : ℤ) (h : L.IsGE n) : ((derivedEtalePullback Λ f).obj L).IsGE n :=
  IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree f L) n n (add_zero n)

theorem isLE_pull {X Y : SmallScheme₂} (f : X ⟶ Y) {L : D Λ Y} (n : ℤ) (h : L.IsLE n) : ((derivedEtalePullback Λ f).obj L).IsLE n :=
  IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree f L) n n (add_zero n)

theorem comp_pt {X Y : SmallScheme₂} {Ω : Type} [Field Ω] (x : Sp Ω ⟶ X) (f : X ⟶ Y) :
    (x ≫ f) (closedPoint Ω) = f (x (closedPoint Ω)) := rfl

end PullbackDegreeBounds
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace CorrespondencePushStalk
variable {Λ : Type} [CommRing Λ]

theorem stalk {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] (hS : FinSupp Λ)
    (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M) (Z : Set A.M) (hY : PieceStandingHypotheses Λ A γ s Z) {N : D Λ A.M}
    (hB : Bdd N) (hV : VanOn N (Z ∩ (s.Y : Set A.M))ᶜ)
    (h2 : ((derivedEtalePullback Λ s.Y.ι).obj N).IsGE 2 ∧ ((derivedEtalePullback Λ s.Y.ι).obj N).IsLE 2)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ s.Y.toScheme)
    (S : Finset {w : Sp Ω ⟶ pullback γ.c₂ (x ≫ s.Y.ι : Sp Ω ⟶ A.M) // w ≫ pullback.snd _ _ = 𝟙 _})
    (hmem : ∀ w ∈ S, γ.c₁ (pullback.fst γ.c₂ (x ≫ s.Y.ι) (w.1 (closedPoint Ω))) ∈ Z ∩ (s.Y : Set A.M))
    (hcov : ∀ t, γ.c₁ (pullback.fst γ.c₂ (x ≫ s.Y.ι) t) ∈ Z ∩ (s.Y : Set A.M) →
      ∃ w ∈ S, w.1 (closedPoint Ω) = t) :
    ((derivedEtalePullback Λ (x ≫ s.Y.ι)).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N))).IsGE 2 ∧
    ((derivedEtalePullback Λ (x ≫ s.Y.ι)).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N))).IsLE 2 ∧
    (S = ∅ → IsZero ((derivedEtalePullback Λ (x ≫ s.Y.ι)).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N)))) := by
  have hB1 : Bdd ((derivedEtalePullback Λ γ.c₁).obj N) := BaseChangeArrow.bdd_pull _ hB
  have hpbc : UniversalPushforwardBaseChange Λ γ.c₂ := hY.pb A.f γ.c₁ γ.c₂ (γ.o₁.trans γ.o₂.symm) γ.cl γ.pr₂
  have hbc : BCAlong Λ γ.c₂ (x ≫ s.Y.ι) := hpbc γ.c₂ (𝟙 _) (𝟙 _) IsPullback.of_id_fst _
  obtain ⟨φ', hφ'⟩ := exists_isBC (IsPullback.of_hasPullback γ.c₂ (x ≫ s.Y.ι))
    (derivedPushArrow γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N)) (DerivedArrowOver.cartesianArrow (pullback.fst γ.c₂ (x ≫ s.Y.ι)) _)
    (DerivedArrowOver.cartesianArrow (x ≫ s.Y.ι) _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp : φ'.IsPush := hbc φ' _ _ _ hφ' hB1 (derivedPushArrow_push _ hB1)
  refine hS Ω _ (pullback.snd γ.c₂ (x ≫ s.Y.ι)) _ _ φ' S 2 2 hp ?_ ?_
  · intro y hy
    have hn : γ.c₁ (pullback.fst γ.c₂ (x ≫ s.Y.ι) y.pt) ∉ Z ∩ (s.Y : Set A.M) := by
      intro hm
      obtain ⟨w, hw, hwe⟩ := hcov _ hm
      exact hy w hw hwe.symm
    have hz : IsZero ((derivedEtalePullback Λ (y.x ≫ pullback.fst γ.c₂ (x ≫ s.Y.ι) ≫ γ.c₁)).obj N) :=
      hV (y.map (pullback.fst γ.c₂ (x ≫ s.Y.ι) ≫ γ.c₁)) hn
    exact hz.of_iso ((derivedEtalePullback Λ y.x).mapIso (PullbackDegreeBounds.pbIso _ _ _ rfl N) ≪≫ PullbackDegreeBounds.pbIso _ _ _ rfl N)
  · intro w hw
    have hm := hmem w hw
    have hr : Set.range (w.1 ≫ pullback.fst γ.c₂ (x ≫ s.Y.ι) ≫ γ.c₁) ⊆ Set.range s.Y.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      rw [Subsingleton.elim p (closedPoint Ω)]
      exact hm.2
    have hu := IsOpenImmersion.lift_fac s.Y.ι _ hr
    have e : (derivedEtalePullback Λ (IsOpenImmersion.lift s.Y.ι _ hr)).obj ((derivedEtalePullback Λ s.Y.ι).obj N) ≅
        (derivedEtalePullback Λ w.1).obj ((derivedEtalePullback Λ (pullback.fst γ.c₂ (x ≫ s.Y.ι))).obj ((derivedEtalePullback Λ γ.c₁).obj N)) :=
      PullbackDegreeBounds.pbIso _ _ _ hu N ≪≫ (PullbackDegreeBounds.pbIso _ _ _ rfl N).symm ≪≫
        (derivedEtalePullback Λ w.1).mapIso (PullbackDegreeBounds.pbIso _ _ _ rfl N).symm
    exact ⟨PullbackDegreeBounds.isGE_iso e 2 (PullbackDegreeBounds.isGE_pull _ 2 h2.1), PullbackDegreeBounds.isLE_iso e 2 (PullbackDegreeBounds.isLE_pull _ 2 h2.2)⟩

end CorrespondencePushStalk

variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem sheafG_of {k : ℕ} [Coef Λ l k] (hP : ConcentratedInDegreeTwo Λ l) (hF : FibFin Λ l) (hS : FinSupp Λ) : SheafG Λ l := by
  intro O K _ _ _ _ _ hl hLP A γ n s Z _ hY N ι hU
  have h2 := hP k O K hl hLP A γ n s Z hY ι hU
  have key : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ s.Y.toScheme),
      ((derivedEtalePullback Λ (x ≫ s.Y.ι)).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N))).IsGE 2 ∧
      ((derivedEtalePullback Λ (x ≫ s.Y.ι)).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N))).IsLE 2 ∧
      (s.Y.ι (x (closedPoint Ω)) ∉ Z → IsZero ((derivedEtalePullback Λ (x ≫ s.Y.ι)).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N)))) := by
    intro Ω _ _ x
    obtain ⟨S, hmem, hcov, hemp⟩ := hF O K hl hLP A γ s Z hY Ω x
    obtain ⟨a, b, c⟩ := CorrespondencePushStalk.stalk hS A γ s Z hY hU.1 hU.2.1 h2 Ω x S hmem hcov
    exact ⟨a, b, fun hx => c (hemp hx)⟩
  refine ⟨isGE_of_small _ 2 fun x _ => ?_, isLE_of_small _ 2 fun x _ => ?_, fun x hx => ?_⟩
  · exact PullbackDegreeBounds.isGE_iso (PullbackDegreeBounds.pbIso x.x s.Y.ι _ rfl _).symm 2 (key x.Ω x.x).1
  · exact PullbackDegreeBounds.isLE_iso (PullbackDegreeBounds.pbIso x.x s.Y.ι _ rfl _).symm 2 (key x.Ω x.x).2.1
  · exact ((key x.Ω x.x).2.2 hx).of_iso (PullbackDegreeBounds.pbIso x.x s.Y.ι _ rfl _)

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CartesianIsoVanishing
variable {Λ : Type} [CommRing Λ]

theorem sub_of_zero {X Y : SmallScheme₂} {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {M : D Λ Y} (hK : IsZero K) :
    Subsingleton (DerivedArrowOver f n K M) := by
  have hz : IsZero ((shiftFunctor (D Λ X) n).obj K) := (shiftFunctor (D Λ X) n).map_isZero hK
  exact ⟨fun a b => hz.eq_of_tgt (a : (derivedEtalePullback Λ f).obj M ⟶ _) b⟩

theorem nonempty_pullback_iso_of_cartesian {X Y : SmallScheme₂} {g : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {ψ : DerivedArrowOver g 0 K L} (h : ψ.IsCartesianOfDegree) :
    Nonempty ((derivedEtalePullback Λ g).obj L ≅ K) := by
  have : IsIso ψ.hom := h
  exact ⟨asIso ψ.hom ≪≫ (shiftFunctorZero (D Λ X) ℤ).app K⟩

theorem subsingleton_hom_of_degree_outside {Ω : Type} [Field Ω] [IsAlgClosed Ω] {T : SmallScheme₂} (q : T ⟶ Sp Ω) [IsSeparated q] (a b : ℤ)
    (S : Finset {w : Sp Ω ⟶ T // w ≫ q = 𝟙 _}) : ∀ (K : D Λ T),
    (∀ y : GPt T, (∀ w ∈ S, y.pt ≠ w.1 (closedPoint Ω)) → IsZero ((derivedEtalePullback Λ y.x).obj K)) →
    (∀ w ∈ S, ((derivedEtalePullback Λ w.1).obj K).IsGE a ∧ ((derivedEtalePullback Λ w.1).obj K).IsLE b) →
    ∀ n : ℤ, (n < a ∨ b < n ∨ S = ∅) → Subsingleton (DerivedArrowOver q n K (done Λ (Sp Ω))) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro K hK _ n _
    exact sub_of_zero (isZero_of_small K fun y _ => hK y (by simp))
  | insert w S hw ih =>
    intro K hK hd n hn
    have hw2 := w.2
    have : IsClosedImmersion (w.1 ≫ q) := by rw [hw2]; infer_instance
    have : IsClosedImmersion w.1 := IsClosedImmersion.of_comp w.1 q
    have hT : IsClosed (Set.range w.1) := w.1.isClosedEmbedding.isClosed_range
    obtain ⟨J, P, R, hsub, hres, -, -⟩ := exists_res_tri hT K
    have hn' : n < a ∨ b < n := by
      rcases hn with hn | hn | hn
      exacts [Or.inl hn, Or.inr hn, absurd hn (Finset.insert_ne_empty w S)]
    have hJ : Subsingleton (DerivedArrowOver q n J (done Λ (Sp Ω))) := by
      refine ih J ?_ ?_ n (hn'.elim Or.inl fun h => Or.inr (Or.inl h))
      · intro y hy
        by_cases hyw : y.pt ∈ Set.range w.1
        · exact hsub.1 y hyw
        · obtain ⟨e⟩ := nonempty_pullback_iso_of_cartesian (hsub.2 y hyw)
          refine (hK y ?_).of_iso e
          intro w' hw'
          rcases Finset.mem_insert.1 hw' with rfl | hw'
          · exact fun h => hyw ⟨closedPoint Ω, h.symm⟩
          · exact hy w' hw'
      · intro w' hw'
        by_cases hyw : w'.1 (closedPoint Ω) ∈ Set.range w.1
        · have hz : IsZero ((derivedEtalePullback Λ w'.1).obj J) := hsub.1 ⟨Ω, w'.1⟩ hyw
          exact ⟨DerivedCategory.TStructure.t.isGE_of_isZero hz a,
            DerivedCategory.TStructure.t.isLE_of_isZero hz b⟩
        · obtain ⟨e⟩ := nonempty_pullback_iso_of_cartesian (hsub.2 ⟨Ω, w'.1⟩ hyw)
          obtain ⟨h1, h2⟩ := hd w' (Finset.mem_insert_of_mem hw')
          exact ⟨PullbackDegreeBounds.isGE_iso e.symm a h1, PullbackDegreeBounds.isLE_iso e.symm b h2⟩
    obtain ⟨φ₀, hp₀, -, -⟩ := IsRes.exists_push w.1 hres (DerivedArrowOver.cart_isCartesianOfDegree w.1 K)
    have hP : Subsingleton (DerivedArrowOver q n P (done Λ (Sp Ω))) := by
      have hinj := (hp₀.bij q (𝟙 _) hw2 n n (zero_add n) (done Λ (Sp Ω))).1
      have : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ w.1).obj K) n) := by
        obtain ⟨h1, h2⟩ := hd w (Finset.mem_insert_self w S)
        rcases hn' with hn' | hn'
        · exact (isGE_iff_hypercohomology _ a).1 h1 n hn'
        · exact (isLE_iff_hypercohomology _ b).1 h2 n hn'
      exact hinj.subsingleton
    have key : ∀ z : DerivedArrowOver q n K (done Λ (Sp Ω)), z = 0 := by
      intro z
      obtain ⟨y', hy'⟩ := R.ex₂ n (done Λ (Sp Ω)) z (Subsingleton.elim _ _)
      rw [← hy', Subsingleton.elim y' 0]
      simp
    exact ⟨fun x y => by rw [key x, key y]⟩

end CartesianIsoVanishing

theorem finSupp (Λ : Type) [CommRing Λ] : FinSupp Λ := by
  intro Ω _ _ T q _ K L φ S a b hp hK hd
  have hsub := CartesianIsoVanishing.subsingleton_hom_of_degree_outside (Λ := Λ) q a b S K hK hd
  have tr : ∀ n, Subsingleton (DerivedArrowOver q n K (done Λ (Sp Ω))) → Subsingleton (EtaleHypercohomology L n) := fun n h =>
    haveI := h; ((hp n n (zero_add n) (done Λ (Sp Ω))).1).subsingleton
  exact ⟨(isGE_iff_hypercohomology L a).2 fun n hn => tr n (hsub n (Or.inl hn)),
    (isLE_iff_hypercohomology L b).2 fun n hn => tr n (hsub n (Or.inr (Or.inl hn))),
    fun h0 => (isZero_iff_hypercohomology L).2 fun n => tr n (hsub n (Or.inr (Or.inr h0)))⟩

theorem sheafG_of_fib (Λ : Type) [CommRing Λ] (l : ℕ) {k : ℕ} [Coef Λ l k] (hP : ConcentratedInDegreeTwo Λ l) (hF : FibFin Λ l) : SheafG Λ l :=
  sheafG_of (k := k) Λ l hP hF (finSupp Λ)

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ClosedPointDegreeBounds
variable {Λ : Type} [CommRing Λ]

theorem nonempty_iso_of_cartesian_over_id {X : SmallScheme₂} {K L : D Λ X} {ψ : DerivedArrowOver (𝟙 X) 0 K L} (h : ψ.IsCartesianOfDegree) : Nonempty (L ≅ K) := by
  obtain ⟨e⟩ := CartesianIsoVanishing.nonempty_pullback_iso_of_cartesian h
  exact ⟨((derivedPullbackIdIso Λ X).app L).symm ≪≫ e⟩

theorem isGE_of_closed {k : Type} [Field k] [IsAlgClosed k] {X : SmallScheme₂} (f : X ⟶ Sp k) [LocallyOfFiniteType f]
    (K : D Λ X) (a : ℤ) (h : ∀ x : Sp k ⟶ X, x ≫ f = 𝟙 _ → ((derivedEtalePullback Λ x).obj K).IsGE a) : K.IsGE a := by
  obtain ⟨K₁, K₃, R, h1, h3, -, -⟩ := exists_trunc K (a - 1)
  have hz : IsZero K₁ := by
    refine isZero_of_closed f K₁ fun x hx => ?_
    obtain ⟨T, -⟩ := Tri.exists_pull R x (DerivedArrowOver.cartesianArrow x K₁) (DerivedArrowOver.cartesianArrow x K) (DerivedArrowOver.cartesianArrow x K₃)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have g1 : ((derivedEtalePullback Λ x).obj K₁).IsLE (a - 1) := PullbackDegreeBounds.isLE_pull x _ h1
    have g2 := (isGE_iff_hypercohomology _ a).1 (h x hx)
    have g3 := (isGE_iff_hypercohomology _ a).1 (by simpa using PullbackDegreeBounds.isGE_pull x _ h3)
    refine (isZero_iff_hypercohomology _).2 fun n => ?_
    by_cases hn : a - 1 < n
    · exact (isLE_iff_hypercohomology _ _).1 g1 n hn
    · refine ⟨fun u v => ?_⟩
      have key : ∀ z : EtaleHypercohomology ((derivedEtalePullback Λ x).obj K₁) n, z = 0 := by
        intro z
        have := g2 n (by omega)
        obtain ⟨y, hy⟩ := T.ex₁ (n - 1) n (by omega) (done Λ (Sp k)) z (Subsingleton.elim _ _)
        have := g3 (n - 1) (by omega)
        rw [← hy, Subsingleton.elim y 0]
        simp
      rw [key u, key v]
  obtain ⟨e⟩ := nonempty_iso_of_cartesian_over_id ((Tri.isCartesianOfDegree_b_iff R).2 hz)
  have h3' : K₃.IsGE a := by simpa using h3
  exact PullbackDegreeBounds.isGE_iso e.symm a h3'

theorem isLE_of_closed {k : Type} [Field k] [IsAlgClosed k] {X : SmallScheme₂} (f : X ⟶ Sp k) [LocallyOfFiniteType f]
    (K : D Λ X) (b : ℤ) (h : ∀ x : Sp k ⟶ X, x ≫ f = 𝟙 _ → ((derivedEtalePullback Λ x).obj K).IsLE b) : K.IsLE b := by
  obtain ⟨K₁, K₃, R, h1, h3, -, -⟩ := exists_trunc K b
  have hz : IsZero K₃ := by
    refine isZero_of_closed f K₃ fun x hx => ?_
    obtain ⟨T, -⟩ := Tri.exists_pull R x (DerivedArrowOver.cartesianArrow x K₁) (DerivedArrowOver.cartesianArrow x K) (DerivedArrowOver.cartesianArrow x K₃)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have g1 := (isLE_iff_hypercohomology _ b).1 (PullbackDegreeBounds.isLE_pull x _ h1)
    have g2 := (isLE_iff_hypercohomology _ b).1 (h x hx)
    have g3 : ((derivedEtalePullback Λ x).obj K₃).IsGE (b + 1) := PullbackDegreeBounds.isGE_pull x _ h3
    refine (isZero_iff_hypercohomology _).2 fun n => ?_
    by_cases hn : n < b + 1
    · exact (isGE_iff_hypercohomology _ _).1 g3 n hn
    · refine ⟨fun u v => ?_⟩
      have key : ∀ z : EtaleHypercohomology ((derivedEtalePullback Λ x).obj K₃) n, z = 0 := by
        intro z
        have := g1 (1 + n) (by omega)
        obtain ⟨y, hy⟩ := T.ex₃ n (1 + n) rfl (done Λ (Sp k)) z (Subsingleton.elim _ _)
        have := g2 n (by omega)
        rw [← hy, Subsingleton.elim y 0]
        simp
      rw [key u, key v]
  obtain ⟨e⟩ := nonempty_iso_of_cartesian_over_id ((Tri.isCartesianOfDegree_a_iff R).2 hz)
  exact PullbackDegreeBounds.isLE_iso e b h1

end ClosedPointDegreeBounds
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

def FibFinQ : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M) (Z : Set A.M),
  PieceStandingHypotheses Λ A γ s Z →
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ s.Y.toScheme),
    A.f (s.Y.ι (x (closedPoint Ω))) ∉ Set.range (specMapOfRingHom₂ (residue O)) →
    ∀ t, γ.c₁ (pullback.fst γ.c₂ (x ≫ s.Y.ι) t) ∉ Z) ∧
  ∀ x : Sp (ResidueField O) ⟶ s.Y.toScheme, x ≫ s.Y.ι ≫ A.f = specMapOfRingHom₂ (residue O) →
  ∃ S : Finset {w : Sp (ResidueField O) ⟶ pullback γ.c₂ (x ≫ s.Y.ι) // w ≫ pullback.snd _ _ = 𝟙 _},
    (∀ w ∈ S, γ.c₁ (pullback.fst γ.c₂ (x ≫ s.Y.ι) (w.1 (closedPoint _))) ∈ Z ∩ (s.Y : Set A.M)) ∧
    (∀ t, γ.c₁ (pullback.fst γ.c₂ (x ≫ s.Y.ι) t) ∈ Z ∩ (s.Y : Set A.M) → ∃ w ∈ S, w.1 (closedPoint _) = t) ∧
    (s.Y.ι (x (closedPoint _)) ∉ Z → S = ∅)

open PullbackDegreeBounds in
theorem sheafG_of_q {k : ℕ} [Coef Λ l k] (hP : ConcentratedInDegreeTwo Λ l) (hF : FibFinQ Λ l) : SheafG Λ l := by
  intro O K _ _ _ _ _ hl hLP A γ n s Z _ hY N ι hU
  have h2 := hP k O K hl hLP A γ n s Z hY ι hU
  obtain ⟨hgen, hcl⟩ := hF O K hl hLP A γ s Z hY
  have : IsAlgClosed (ResidueField O) := Trait.cl' (K := K)
  have : IsClosedImmersion (specMapOfRingHom₂ (residue O)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  set R := chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N) with hR
  have gen : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ s.Y.toScheme),
      A.f (s.Y.ι (x (closedPoint Ω))) ∉ Set.range (specMapOfRingHom₂ (residue O)) → IsZero ((derivedEtalePullback Λ (x ≫ s.Y.ι)).obj R) := by
    intro Ω _ _ x hx
    exact (CorrespondencePushStalk.stalk (finSupp Λ) A γ s Z hY hU.1 hU.2.1 h2 Ω x ∅ (by simp)
      (fun t ht => absurd ht.1 (hgen Ω x hx t))).2.2 rfl
  have clo : ∀ x : Sp (ResidueField O) ⟶ s.Y.toScheme, x ≫ s.Y.ι ≫ A.f = specMapOfRingHom₂ (residue O) →
      ((derivedEtalePullback Λ (x ≫ s.Y.ι)).obj R).IsGE 2 ∧ ((derivedEtalePullback Λ (x ≫ s.Y.ι)).obj R).IsLE 2 ∧
      (s.Y.ι (x (closedPoint _)) ∉ Z → IsZero ((derivedEtalePullback Λ (x ≫ s.Y.ι)).obj R)) := by
    intro x hx
    obtain ⟨S, hmem, hcov, hemp⟩ := hcl x hx
    obtain ⟨a, b, c⟩ := CorrespondencePushStalk.stalk (finSupp Λ) A γ s Z hY hU.1 hU.2.1 h2 _ x S hmem hcov
    exact ⟨a, b, fun h => c (hemp h)⟩
  let i := pullback.fst (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O))
  let p := pullback.snd (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O))
  have pt_i : ∀ x : Sp (ResidueField O) ⟶ pullback (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O)), x ≫ p = 𝟙 _ →
      (x ≫ i) ≫ s.Y.ι ≫ A.f = specMapOfRingHom₂ (residue O) := by
    intro x hx
    rw [Category.assoc, pullback.condition, ← Category.assoc, hx, Category.id_comp]
  have hrange : ∀ y : s.Y.toScheme, y ∉ Set.range i → A.f (s.Y.ι y) ∉ Set.range (specMapOfRingHom₂ (residue O)) := by
    intro y hy h
    apply hy
    rw [Scheme.Pullback.range_fst]
    exact h
  have eI : ∀ {W : SmallScheme₂} (x : W ⟶ pullback (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O))),
      (derivedEtalePullback Λ x).obj ((derivedEtalePullback Λ i).obj ((derivedEtalePullback Λ s.Y.ι).obj R)) ≅ (derivedEtalePullback Λ ((x ≫ i) ≫ s.Y.ι)).obj R := fun x =>
    (derivedEtalePullback Λ x).mapIso (pbIso i s.Y.ι _ rfl R) ≪≫ pbIso x (i ≫ s.Y.ι) _ (Category.assoc _ _ _).symm R
  have hGi : ((derivedEtalePullback Λ i).obj ((derivedEtalePullback Λ s.Y.ι).obj R)).IsGE 2 ∧ ((derivedEtalePullback Λ i).obj ((derivedEtalePullback Λ s.Y.ι).obj R)).IsLE 2 :=
    ⟨ClosedPointDegreeBounds.isGE_of_closed p _ 2 fun x hx => isGE_iso (eI x).symm 2 (clo (x ≫ i) (pt_i x hx)).1,
      ClosedPointDegreeBounds.isLE_of_closed p _ 2 fun x hx => isLE_iso (eI x).symm 2 (clo (x ≫ i) (pt_i x hx)).2.1⟩
  have pt2 : ∀ x : GPt s.Y.toScheme, ((derivedEtalePullback Λ x.x).obj ((derivedEtalePullback Λ s.Y.ι).obj R)).IsGE 2 ∧
      ((derivedEtalePullback Λ x.x).obj ((derivedEtalePullback Λ s.Y.ι).obj R)).IsLE 2 := by
    intro x
    by_cases hx : x.pt ∈ Set.range i
    · obtain ⟨y, hy⟩ := lift_closed4j (i := i) x.x hx
      have e := pbIso y i x.x hy ((derivedEtalePullback Λ s.Y.ι).obj R)
      exact ⟨isGE_iso e 2 (isGE_pull y 2 hGi.1), isLE_iso e 2 (isLE_pull y 2 hGi.2)⟩
    · have hz := (gen x.Ω x.x (hrange _ hx)).of_iso (pbIso x.x s.Y.ι _ rfl R)
      exact ⟨DerivedCategory.TStructure.t.isGE_of_isZero hz 2, DerivedCategory.TStructure.t.isLE_of_isZero hz 2⟩
  refine ⟨isGE_of_small _ 2 fun x _ => (pt2 x).1, isLE_of_small _ 2 fun x _ => (pt2 x).2, fun x hx => ?_⟩
  by_cases hxi : x.pt ∈ Set.range i
  · have hZc : IsOpen (Zᶜ : Set A.M) := hY.cl.isOpen_compl
    let V : (pullback (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O))).Opens :=
      ⟨(i ≫ s.Y.ι).base ⁻¹' Zᶜ, hZc.preimage (i ≫ s.Y.ι).base.hom.continuous⟩
    have hV0 : IsZero ((derivedEtalePullback Λ V.ι).obj ((derivedEtalePullback Λ i).obj ((derivedEtalePullback Λ s.Y.ι).obj R))) := by
      refine isZero_of_closed (V.ι ≫ p) _ fun x hx => ?_
      have hx' : (x ≫ V.ι) ≫ p = 𝟙 _ := by rw [Category.assoc]; exact hx
      have hmem : V.ι (x (closedPoint (ResidueField O))) ∈ (V : Set _) := by
        have h := Set.mem_range_self (f := V.ι) (x (closedPoint (ResidueField O)))
        rwa [Scheme.Opens.range_ι] at h
      have hz := (clo ((x ≫ V.ι) ≫ i) (pt_i _ hx')).2.2 hmem
      exact hz.of_iso (pbIso x V.ι _ rfl _ ≪≫ eI (x ≫ V.ι))
    obtain ⟨y, hy⟩ := lift_closed4j (i := i) x.x hxi
    have e1 : (y ≫ i) (closedPoint x.Ω) = x.pt := by rw [hy]; rfl
    have hyV : Set.range y ⊆ Set.range V.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨q, rfl⟩
      rw [Subsingleton.elim q (closedPoint x.Ω)]
      exact fun h => hx (by rw [← e1]; exact h)
    have hy' := IsOpenImmersion.lift_fac V.ι y hyV
    have hz : IsZero ((derivedEtalePullback Λ (IsOpenImmersion.lift V.ι y hyV)).obj
        ((derivedEtalePullback Λ V.ι).obj ((derivedEtalePullback Λ i).obj ((derivedEtalePullback Λ s.Y.ι).obj R)))) := Functor.map_isZero _ hV0
    exact hz.of_iso (pbIso _ V.ι y hy' _ ≪≫ pbIso y i x.x hy _).symm
  · exact (gen x.Ω x.x (hrange _ hxi)).of_iso (pbIso x.x s.Y.ι _ rfl R)

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace GenericPartReduction
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem structureMap_mem_range_residue (A : IntegralModel₂ O K) (p : A.M) (hp : p ∈ A.sp) : A.f p ∈ Set.range (specMapOfRingHom₂ (residue O)) := by
  have htwo := Trait.two (O := O) (K := K) (A.f p).asIdeal (A.f p).isPrime
  rcases htwo with h | h
  · exfalso
    apply hp
    have hsq := A.sq
    have e : Set.range A.g = A.f ⁻¹' Set.range (specMapOfRingHom₂ (algebraMap O K)) := by
      rw [← Scheme.Pullback.range_fst]
      ext q; constructor
      · rintro ⟨y, rfl⟩
        exact ⟨hsq.isoPullback.hom y, by
          show (hsq.isoPullback.hom ≫ pullback.fst _ _) y = _; rw [hsq.isoPullback_hom_fst]⟩
      · rintro ⟨z, rfl⟩
        exact ⟨hsq.isoPullback.inv z, by
          show (hsq.isoPullback.inv ≫ A.g) z = _; rw [hsq.isoPullback_inv_fst]⟩
    rw [e]
    refine ⟨closedPoint K, PrimeSpectrum.ext ?_⟩
    have : IsDomain O := Trait.dom (K := K)
    have : IsFractionRing O K := Trait.fr
    show Ideal.comap (algebraMap O K) (maximalIdeal K) = _
    rw [h, IsLocalRing.maximalIdeal_eq_bot (R := K)]
    exact (Ideal.comap_bot_of_injective _ (IsFractionRing.injective O K))
  · refine ⟨closedPoint _, PrimeSpectrum.ext ?_⟩
    show Ideal.comap (residue O) (maximalIdeal (ResidueField O)) = _
    rw [h, IsLocalRing.maximalIdeal_eq_bot (R := ResidueField O), ← RingHom.ker_eq_comap_bot,
      IsLocalRing.ker_residue]

theorem fib_pt {A : IntegralModel₂ O K} (γ : WeightedCorrespondence A A) {Y : SmallScheme₂} {Ω : Type} [Field Ω] (x : Sp Ω ⟶ Y) (v : Y ⟶ A.M)
    (t : ↥(pullback γ.c₂ (x ≫ v : Sp Ω ⟶ A.M))) : γ.c₂ (pullback.fst γ.c₂ (x ≫ v) t) = v (x (closedPoint Ω)) := by
  have e : (pullback.fst γ.c₂ (x ≫ v) ≫ γ.c₂) t = (pullback.snd γ.c₂ (x ≫ v) ≫ x ≫ v) t := by
    rw [pullback.condition]
  have e2 : (pullback.snd γ.c₂ (x ≫ v) ≫ x ≫ v) t = (x ≫ v) (closedPoint Ω) := by
    show (x ≫ v) (pullback.snd γ.c₂ (x ≫ v) t) = _
    rw [Subsingleton.elim (pullback.snd γ.c₂ (x ≫ v) t) (closedPoint Ω)]
  exact e.trans e2

theorem gen_part (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M) (Z : Set A.M) (hZ : Z ⊆ A.sp)
    (h₁ : γ.c₁ ⁻¹' A.sp = γ.C.sp) (h₂ : γ.c₂ ⁻¹' A.sp = γ.C.sp)
    (Ω : Type) [Field Ω] (x : Sp Ω ⟶ s.Y.toScheme)
    (hx : A.f (s.Y.ι (x (closedPoint Ω))) ∉ Set.range (specMapOfRingHom₂ (residue O)))
    (t : ↥(pullback γ.c₂ (x ≫ s.Y.ι : Sp Ω ⟶ A.M))) : γ.c₁ (pullback.fst γ.c₂ (x ≫ s.Y.ι) t) ∉ Z := by
  intro hz
  have h1 : pullback.fst γ.c₂ (x ≫ s.Y.ι) t ∈ γ.C.sp := by rw [← h₁]; exact hZ hz
  rw [← h₂] at h1
  have h2 : γ.c₂ (pullback.fst γ.c₂ (x ≫ s.Y.ι) t) ∈ A.sp := h1
  rw [fib_pt γ x s.Y.ι t] at h2
  exact hx (structureMap_mem_range_residue A _ h2)

theorem red_map {A B : IntegralModel₂ O K} (y : A.Pt) (a : A.M ⟶ B.M) (h : a ≫ B.f = A.f) :
    (y.map a h).red = y.red.map a h := Subtype.ext (Category.assoc _ _ _).symm

end GenericPartReduction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace ClosedPartComparison
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem cl_part (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M) (Z : Set A.M) (hcl : IsClosed Z) (hZ : Z ⊆ A.sp)
    (h₁ : γ.c₁ ⁻¹' A.sp = γ.C.sp) (qf : γ.HasFiniteTargets s.Y s.Y)
    (rel : ∀ y' y, γ.Rel y' y → y'.red.pt ∈ s.Y → y.red.pt ∈ s.Y → (y'.red.pt ∈ Z ↔ y.red.pt ∈ Z))
    (hLP : LiftP O K) (injA : Function.Injective (SpecialFibrePoints₂.pt : A.SpecialFibrePoints₂ → A.M))
    (clA : ∀ x : A.SpecialFibrePoints₂, IsClosed ({x.pt} : Set A.M)) (clC : ∀ z : γ.C.SpecialFibrePoints₂, IsClosed ({z.pt} : Set γ.C.M))
    (lcC : ∀ T : Set γ.C.M, IsLocallyClosed T → T ⊆ γ.C.sp → T.Nonempty → ∃ y : γ.C.Pt, y.red.pt ∈ T)
    (x : Sp (ResidueField O) ⟶ s.Y.toScheme) (hx : x ≫ s.Y.ι ≫ A.f = specMapOfRingHom₂ (residue O)) :
    ∃ S : Finset {w : Sp (ResidueField O) ⟶ pullback γ.c₂ (x ≫ s.Y.ι) // w ≫ pullback.snd _ _ = 𝟙 _},
    (∀ w ∈ S, γ.c₁ (pullback.fst γ.c₂ (x ≫ s.Y.ι) (w.1 (closedPoint _))) ∈ Z ∩ (s.Y : Set A.M)) ∧
    (∀ t, γ.c₁ (pullback.fst γ.c₂ (x ≫ s.Y.ι) t) ∈ Z ∩ (s.Y : Set A.M) → ∃ w ∈ S, w.1 (closedPoint _) = t) ∧
    (s.Y.ι (x (closedPoint _)) ∉ Z → S = ∅) := by
  classical
  have : IsClosedImmersion (specMapOfRingHom₂ (residue O)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let X0 : A.SpecialFibrePoints₂ := ⟨x ≫ s.Y.ι, by rw [Category.assoc]; exact hx⟩
  have hX0Y : s.Y.ι (x (closedPoint (ResidueField O))) ∈ s.Y := by
    have h := Set.mem_range_self (f := s.Y.ι) (x (closedPoint (ResidueField O)))
    rwa [Scheme.Opens.range_ι] at h
  let Q : Set γ.C.SpecialFibrePoints₂ := {z | z.1 ≫ γ.c₂ = x ≫ s.Y.ι ∧ γ.c₁ z.pt ∈ Z ∩ (s.Y : Set A.M)}
  have lift : ∀ z : γ.C.SpecialFibrePoints₂, ∃ y : γ.C.Pt, y.red = z := fun z => by
    obtain ⟨y, hy, -⟩ := hLP γ.C z ⊤ (by simp)
    exact ⟨y, hy⟩
  have hQfin : Q.Finite := by
    refine Set.Finite.of_finite_image (f := fun z => z.map γ.c₁ γ.o₁) ((qf X0 hX0Y).subset ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨y, rfl⟩ := lift z
      refine ⟨hz.2.2, y.map γ.c₁ γ.o₁, y.map γ.c₂ γ.o₂, ⟨y, rfl, rfl⟩, GenericPartReduction.red_map _ _ _, ?_⟩
      rw [GenericPartReduction.red_map]
      exact Subtype.ext hz.1
    · intro z hz z' hz' he
      have e1 : z.1 ≫ γ.c₁ = z'.1 ≫ γ.c₁ := congrArg Subtype.val he
      have e2 : z.1 ≫ γ.c₂ = z'.1 ≫ γ.c₂ := hz.1.trans hz'.1.symm
      apply Subtype.ext
      rw [← cancel_mono (pullback.lift γ.c₁ γ.c₂ (γ.o₁.trans γ.o₂.symm))]
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst]; exact e1
      · simp only [Category.assoc, pullback.lift_snd]; exact e2
  have hfc : IsClosedImmersion (x ≫ s.Y.ι) := by
    have : IsClosedImmersion ((x ≫ s.Y.ι) ≫ A.f) := by rw [Category.assoc, hx]; infer_instance
    exact IsClosedImmersion.of_comp (x ≫ s.Y.ι) A.f
  have finj : Function.Injective (pullback.fst γ.c₂ (x ≫ s.Y.ι)) :=
    (pullback.fst γ.c₂ (x ≫ s.Y.ι)).isClosedEmbedding.injective
  have cover : ∀ p : γ.C.M, γ.c₂ p = s.Y.ι (x (closedPoint _)) → γ.c₁ p ∈ Z ∩ (s.Y : Set A.M) →
      ∃ z ∈ Q, z.pt = p := by
    intro p hp2 hp1
    by_contra hno'
    have hno : ∀ z ∈ Q, z.pt ≠ p := fun z hz e => hno' ⟨z, hz, e⟩
    let P : Set γ.C.M := ⋃ z ∈ Q, {z.pt}
    have hPc : IsClosed P := hQfin.isClosed_biUnion fun z _ => clC z
    let W : Set γ.C.M := (γ.c₁ ⁻¹' (s.Y : Set A.M) ∩ Pᶜ) ∩
      (γ.c₂ ⁻¹' {s.Y.ι (x (closedPoint (ResidueField O)))} ∩ γ.c₁ ⁻¹' Z)
    have hWlc : IsLocallyClosed W :=
      ⟨_, _, (s.Y.isOpen.preimage γ.c₁.base.hom.continuous).inter hPc.isOpen_compl,
        ((clA X0).preimage γ.c₂.base.hom.continuous).inter (hcl.preimage γ.c₁.base.hom.continuous), rfl⟩
    have hWsp : W ⊆ γ.C.sp := fun q hq => by rw [← h₁]; exact hZ hq.2.2
    have hpW : p ∈ W := ⟨⟨hp1.2, fun h => by
        obtain ⟨z, hz, e⟩ := Set.mem_iUnion₂.1 h
        exact hno z hz (Set.mem_singleton_iff.1 e).symm⟩, hp2, hp1.1⟩
    obtain ⟨y, hy⟩ := lcC W hWlc hWsp ⟨p, hpW⟩
    have hzQ : y.red ∈ Q := by
      refine ⟨?_, hy.2.2, hy.1.1⟩
      have : y.red.map γ.c₂ γ.o₂ = X0 := injA hy.2.1
      exact congrArg Subtype.val this
    exact hy.1.2 (Set.mem_iUnion₂.2 ⟨y.red, hzQ, rfl⟩)
  let wz : ∀ z : γ.C.SpecialFibrePoints₂, z ∈ Q →
      {w : Sp (ResidueField O) ⟶ pullback γ.c₂ (x ≫ s.Y.ι) // w ≫ pullback.snd _ _ = 𝟙 _} :=
    fun z hz => ⟨pullback.lift z.1 (𝟙 _) (by rw [Category.id_comp]; exact hz.1), pullback.lift_snd _ _ _⟩
  have senTheory_pt : ∀ z hz, pullback.fst γ.c₂ (x ≫ s.Y.ι) ((wz z hz).1 (closedPoint _)) = z.pt := fun z hz => by
    show (pullback.lift z.1 (𝟙 _) _ ≫ pullback.fst γ.c₂ (x ≫ s.Y.ι)) _ = _
    rw [pullback.lift_fst]; rfl
  refine ⟨hQfin.toFinset.attach.image fun z => wz z.1 (hQfin.mem_toFinset.1 z.2), ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hw
    rw [senTheory_pt _ (hQfin.mem_toFinset.1 z.2)]
    exact (hQfin.mem_toFinset.1 z.2).2
  · intro t ht
    obtain ⟨z, hzQ, hzt⟩ := cover _ (GenericPartReduction.fib_pt γ x s.Y.ι t) ht
    refine ⟨wz z hzQ, Finset.mem_image.2 ⟨⟨z, hQfin.mem_toFinset.2 hzQ⟩, Finset.mem_attach _ _, rfl⟩, finj ?_⟩
    rw [senTheory_pt _ hzQ, hzt]
  · intro hnot
    refine Finset.eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hw
    have hzQ := hQfin.mem_toFinset.1 z.2
    obtain ⟨y, hy⟩ := lift z.1
    have h2 : (y.map γ.c₂ γ.o₂).red.pt = s.Y.ι (x (closedPoint _)) := by
      rw [GenericPartReduction.red_map, hy]
      show (z.1.1 ≫ γ.c₂) _ = _
      rw [hzQ.1]; rfl
    have h1 : (y.map γ.c₁ γ.o₁).red.pt = γ.c₁ z.1.pt := by rw [GenericPartReduction.red_map, hy]; rfl
    have m1 : (y.map γ.c₁ γ.o₁).red.pt ∈ s.Y := by rw [h1]; exact hzQ.2.2
    have m2 : (y.map γ.c₂ γ.o₂).red.pt ∈ s.Y := by rw [h2]; exact hX0Y
    have m3 : (y.map γ.c₁ γ.o₁).red.pt ∈ Z := by rw [h1]; exact hzQ.2.1
    have := (rel _ _ ⟨y, rfl, rfl⟩ m1 m2).1 m3
    rw [h2] at this
    exact hnot this

end ClosedPartComparison
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem fibFinQ_of (hM : ModelProperties Λ l) : FibFinQ Λ l := by
  intro O K _ _ _ _ _ hl hLP A γ s Z hY
  obtain ⟨hA, -, -, hmap, -⟩ := hM O K hl hLP
  obtain ⟨-, -, -, -, hqA, injA, -, -, -⟩ := hA A
  obtain ⟨-, -, -, -, hqC, -, -, -, hlcC⟩ := hA γ.C
  have h₁ := ((hmap γ.C A γ.c₁ γ.d₁ γ.w₁).2 γ.o₁).2
  have h₂ := ((hmap γ.C A γ.c₂ γ.d₂ γ.w₂).2 γ.o₂).2
  exact ⟨fun Ω _ _ x hx t => GenericPartReduction.gen_part A γ s Z hY.zs h₁ h₂ Ω x hx t,
    fun x hx => ClosedPartComparison.cl_part A γ s Z hY.cl hY.zs h₁ hY.qf hY.rel hLP injA (fun x => (hqA x).2)
      (fun z => (hqC z).2) hlcC x hx⟩

theorem sheafG_of_modelProperties {k : ℕ} [Coef Λ l k] (hP : ConcentratedInDegreeTwo Λ l) (hM : ModelProperties Λ l) : SheafG Λ l :=
  sheafG_of_q (k := k) Λ l hP (fibFinQ_of Λ l hM)

end NearbyCycles
end
end
