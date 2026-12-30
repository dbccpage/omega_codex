import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.WeilPairingDefs
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.Points
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.Retraction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.TranslationStabilizerSubgroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.TranslationStabilizerClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianReducedClosedSubgroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianProperFiniteIndexAbelianSubvariety

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Rosati
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian MainClauses.AbelianCuspForms

namespace Radical

theorem exists_pow_mem {G S : Type*} [Group G] [Finite S] (K D : Subgroup G) [D.Normal] (s : S → G)
    (h : ∀ t ∈ K, ∃ a, ∃ d ∈ D, t = s a * d) : ∃ N : ℕ, 0 < N ∧ ∀ t ∈ K, t ^ N ∈ D := by
  have : Finite (K.map (QuotientGroup.mk' D)) := by
    refine ((Set.finite_range fun a => QuotientGroup.mk' D (s a)).subset ?_).to_subtype
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨a, d, hd, rfl⟩ := h t ht
    have h1 : QuotientGroup.mk' D d = 1 := (QuotientGroup.eq_one_iff d).2 hd
    exact ⟨a, by rw [map_mul, h1, _root_.mul_one]⟩
  refine ⟨Nat.card (K.map (QuotientGroup.mk' D)), Nat.card_pos, fun t ht => (QuotientGroup.eq_one_iff _).1 ?_⟩
  have h2 := pow_card_eq_one' (x := (⟨QuotientGroup.mk' D t, t, ht, rfl⟩ : K.map (QuotientGroup.mk' D)))
  exact (map_pow (QuotientGroup.mk' D) t _).trans (congrArg Subtype.val h2)

theorem exists_lift {k : Type} [Field k] [IsAlgClosed k] {H X : Scheme.{0}} (i : H ⟶ X) [LocallyOfFiniteType i]
    (t : Spec (.of k) ⟶ X) (h : t (IsLocalRing.closedPoint k) ∈ Set.range i) : ∃ x, x ≫ i = t := by
  obtain ⟨u, hu⟩ := h
  have : JacobsonSpace ↥(pullback i t) := LocallyOfFiniteType.jacobsonSpace (pullback.snd i t)
  obtain ⟨z₀, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := t) u _ hu
  obtain ⟨z, -, hz⟩ :=
    nonempty_inter_closedPoints (X := ↥(pullback i t)) ⟨z₀, Set.mem_univ _⟩ isClosed_univ.isLocallyClosed
  refine ⟨pointOfClosedPoint (pullback.snd i t) z hz ≫ pullback.fst i t, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact (congrArg (· ≫ t) (pointOfClosedPoint_comp (pullback.snd i t) z hz)).trans (Category.id_comp _)

variable {k : Type} [Field k]

def ofSection (A : AbelianVariety k) (x : SchemeHomOver (𝟙 (Spec (.of k))) A.X.hom) : A.Pt :=
  (Over.homMk (𝟙 _) ((Category.id_comp _).trans (RiemannForm.specMap_algebraMap_self (k := k)).symm) :
    specAlong (algebraMap k k) ⟶ Over.mk (𝟙 (Spec (.of k)))) ≫ Over.homMk x.1 x.2

theorem ofSection_left (A : AbelianVariety k) (x : SchemeHomOver (𝟙 (Spec (.of k))) A.X.hom) :
    (ofSection A x).left = x.1 := Category.id_comp x.1

theorem ofSection_one (A : AbelianVariety k) : ofSection A ((law A.X).one (𝟙 _)) = 1 := MonObj.comp_one _

theorem ofSection_mul (A : AbelianVariety k) (x y : SchemeHomOver (𝟙 (Spec (.of k))) A.X.hom) :
    ofSection A ((law A.X).mul (𝟙 _) x y) = ofSection A x * ofSection A y := MonObj.comp_mul _ _ _

theorem exists_subgroup (P : AbelianVariety k) (𝓝 : P.X.left.Modules) :
    ∃ K : Subgroup P.Pt, ∀ y, y ∈ K ↔ TranslationFixesModule P 𝓝 y := by
  obtain ⟨-, hc, -, -⟩ := to_bundle.1 k P
  obtain ⟨H, hH⟩ := RiemannForm.exists_addSubgroup_mem_iff_nonempty_pullback_translation_iso k P.X.hom (law P.X) hc 𝓝
  let e : P.Pt →* Multiplicative ((law P.X).AlgPoints hc k) :=
    MonoidHom.mk' (fun y => .ofAdd (WeilPairingPoints.pt hc y)) fun _ _ => rfl
  exact ⟨H.toSubgroup.comap e, fun y => hH (WeilPairingPoints.pt hc y)⟩

theorem exists_subvariety [IsAlgClosed k] (P : AbelianVariety k) (K : Subgroup P.Pt) (Z : Set P.X.left) (hZ : IsClosed Z)
    (hK : ∀ x, x.1 (IsLocalRing.closedPoint k) ∈ Z ↔ ofSection P x ∈ K) :
    ∃ (C : AbelianVariety k) (j : C.X ⟶ P.X) (N : ℕ), IsMonHom j ∧ IsClosedImmersion j.left ∧ 0 < N ∧
      (∀ y : C.Pt, y ≫ j ∈ K) ∧ ∀ t ∈ K, ∃ y : C.Pt, y ≫ j = t ^ N := by
  obtain ⟨H, κ, M, hκ, -, hr, hM⟩ :=
    RelativeGroupLaw.exists_isClosedImmersion_isReduced_range_eq_of_isClosed_of_mul_mem k P.X.hom (law P.X) Z hZ
      ((hK _).2 (by rw [ofSection_one]; exact K.one_mem)) fun x y hx hy =>
        (hK _).2 (by rw [ofSection_mul]; exact K.mul_mem ((hK x).1 hx) ((hK y).1 hy))
  obtain ⟨G₀, f, L₀, d, ⟨i, rfl⟩, -, hb, -, hi, hadd, S, hS, hcov⟩ :=
    RelativeGroupLaw.exists_abelianSchemePropertyBundle_isClosedImmersion_finiteIndex_of_isProper k M
  have hi' : IsClosedImmersion i := hi
  obtain ⟨h₁, h₂, hL⟩ := of_bundle.1 k G₀ _ L₀ hb
  let C : AbelianVariety k := @AbelianVariety.mk k _ (Over.mk (i ≫ κ ≫ P.X.hom)) L₀.grpObjOverMk h₁ h₂
  let _ : GrpObj C.X := C.grp
  let j : C.X ⟶ P.X := Over.homMk (i ≫ κ) (Category.assoc _ _ _)
  have hL' : law C.X = L₀ := hL
  let c : SchemeHomOver (κ ≫ P.X.hom) P.X.hom := ⟨κ, rfl⟩
  have hj : IsMonHom j := ((law_spec k C.X).2.2 P.X j).2 (by
    rw [hL']
    intro T t x y
    have e : ∀ z : SchemeHomOver t (i ≫ κ ≫ P.X.hom), NeronModelInfra.schemeHomOverComp z (homAsPoint j) =
        NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp z
          (⟨i, rfl⟩ : SchemeHomOver (i ≫ κ ≫ P.X.hom) (κ ≫ P.X.hom))) c :=
      fun z => Subtype.ext (Category.assoc z.1 i κ).symm
    exact (e _).trans ((congrArg (fun z => NeronModelInfra.schemeHomOverComp z c) (hadd t x y)).trans
      ((hM t _ _).trans (congrArg₂ ((law P.X).mul t) (e x).symm (e y).symm))))
  have hs : ∀ y : P.Pt, ofSection P (RiemannForm.toUnitPt _ (homAsPoint y)) = y := fun y =>
    Over.OverMorphism.ext (ofSection_left P _)
  let e : C.Pt →* P.Pt := MonoidHom.mk' (· ≫ j) fun a b => MonObj.mul_comp a b j
  have : e.range.Normal := ⟨fun a ha g => by rwa [GaloisAveragedRetraction.mul_comm' P _ g a, mul_inv_cancel_right]⟩
  have : Finite S := hS
  obtain ⟨N, hN, hpow⟩ := exists_pow_mem K e.range
    (fun s : S => ofSection P (NeronModelInfra.schemeHomOverComp s.1 c)) fun t ht => by
      have h1 := (hK (RiemannForm.toUnitPt _ (homAsPoint t))).2 (by rwa [hs])
      rw [← hr] at h1
      obtain ⟨x, hx⟩ := exists_lift κ _ h1
      obtain ⟨s, hs', a, ha⟩ :=
        hcov ⟨x, by rw [← Category.assoc, hx]; exact (RiemannForm.toUnitPt _ (homAsPoint t)).2⟩
      have h2 := congrArg (ofSection P) ((congrArg (fun z => NeronModelInfra.schemeHomOverComp z c) ha).trans (hM _ _ _))
      rw [ofSection_mul] at h2
      refine ⟨⟨s, hs'⟩, _, ⟨ofSection C a, ?_⟩, (Over.OverMorphism.ext ((ofSection_left P _).trans hx)).symm.trans h2⟩
      exact Over.OverMorphism.ext ((congrArg (· ≫ i ≫ κ) (ofSection_left C a)).trans
        ((ofSection_left P _).trans (Category.assoc a.1 i κ)).symm)
  refine ⟨C, j, N, hj, inferInstanceAs (IsClosedImmersion (i ≫ κ)), hN, fun y => ?_, hpow⟩
  rw [← hs (y ≫ j), ← hK, ← hr]
  let b : Spec (.of k) ⟶ G₀ := y.left
  let p : Spec (.of k) := IsLocalRing.closedPoint k
  refine ⟨(b ≫ i) p, ?_⟩
  rw [← Scheme.Hom.comp_apply, Category.assoc]
  rfl

end Radical

theorem radical : StRadical := by
  intro k _ _ P 𝓝 h𝓝
  obtain ⟨hA, hc, -, -⟩ := to_bundle.1 k P
  obtain ⟨K, hK⟩ := Radical.exists_subgroup P 𝓝
  obtain ⟨Z, hZ, hZ'⟩ :=
    RiemannForm.exists_isClosed_mem_iff_nonempty_pullback_translation_iso k P.X.hom (law P.X) hc hA 𝓝 h𝓝
  obtain ⟨C, j, N, hj, cj, hN, h1, h2⟩ := Radical.exists_subvariety P K Z hZ fun x => by
    rw [hK, ← Radical.ofSection_left P x]
    exact hZ' (WeilPairingPoints.pt hc (Radical.ofSection P x))
  exact ⟨C, j, N, hj, cj, hN, fun y => (hK _).1 (h1 y), fun t ht => h2 t ((hK t).2 ht)⟩

end AbelianMotives.ClassicalResults₂.Rosati
