import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.FullLocalisation
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.Localisation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.DirectSystems
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.QuasiFiniteGenericSplitting
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.SchemeTheoreticImages
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
open MiddleDegreeVanishing ArrowVanishingMonotone
namespace CartesianAtGeometricPoints
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem exists_cartesian_factor₂ {W : SmallScheme₂} (e : W ⟶ X) {A : D Λ W} {K : D Λ X} (c : DerivedArrowOver e 0 A K) (hc : c.IsCartesianOfDegree) :
    ∃ β : DerivedArrowOver (𝟙 W) 0 A ((derivedEtalePullback Λ e).obj K), β.IsCartesianOfDegree ∧ β.comp (DerivedArrowOver.cartesianArrow e K) e 0 = c := by
  obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree e K).bij (𝟙 W) e (Category.id_comp e) 0 0 (add_zero 0) A).2 c
  simp only at hβ
  exact ⟨β, DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hβ ▸ hc) (DerivedArrowOver.cart_isCartesianOfDegree e K), hβ⟩

theorem stalk_aux {t t' : ClosedPair X} {K' K : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 K' K) (x : GPt X)
    (hx : x.pt ∈ t.T) (hx2 : x.pt ∈ t'.T) (hn : x.pt ∉ t.T') (hn2 : x.pt ∉ t'.T')
    (hαx : ((DerivedArrowOver.cartesianArrow x.x K').comp α x.x 0).IsCartesianOfDegree)
    (ψ₁ : DerivedArrowOver (𝟙 X) 0 (lc t K').P (lc t' K).P) (h1 : ψ₁.comp (lc t' K).ρ (𝟙 X) 0 = (lc t K').ρ.comp α (𝟙 X) 0)
    (lA : DerivedArrowOver (𝟙 X) 0 (lc t K').J (lc t' K).J) (h2 : (lc t K').ι.comp lA (𝟙 X) 0 = ψ₁.comp (lc t' K).ι (𝟙 X) 0) :
    ((DerivedArrowOver.cartesianArrow x.x (lc t K').J).comp lA x.x 0).IsCartesianOfDegree := by
  have cρ' := (lc t K').hρ.2 x hx
  have cρ := (lc t' K).hρ.2 x hx2
  have cι' := (lc t K').hι.2 x hn
  have cι := (lc t' K).hι.2 x hn2
  obtain ⟨β, hβ, eβ⟩ := exists_cartesian_factor₂ x.x _ cρ'
  obtain ⟨γ, hγ, eγ⟩ := exists_cartesian_factor₂ x.x _ cι'
  have s1 : ((DerivedArrowOver.cartesianArrow x.x (lc t K').P).comp ψ₁ x.x 0).IsCartesianOfDegree := by
    rw [res_comp_iff cρ]
    rw [asc _ ψ₁ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _), h1,
      ← asc _ _ α (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _), ← eβ,
      asc β _ α (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (Category.id_comp _)]
    exact DerivedArrowOver.IsCartesianOfDegree.comp hβ hαx _ _
  have s2 := (res_comp_iff cι _).1 s1
  rw [asc _ ψ₁ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)] at s2
  have s3 : (γ.comp ((DerivedArrowOver.cartesianArrow x.x (lc t K').J).comp lA x.x 0) x.x 0).IsCartesianOfDegree := by
    have e : γ.comp ((DerivedArrowOver.cartesianArrow x.x (lc t K').J).comp lA x.x 0) x.x 0 =
        (DerivedArrowOver.cartesianArrow x.x (lc t K').P).comp (ψ₁.comp (lc t' K).ι (𝟙 X) 0) x.x 0 := by
      rw [← asc γ _ _ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (Category.id_comp _), eγ,
        asc _ _ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _), h2]
    rw [e]; exact s2
  exact res_of_comp_left hγ s3

theorem stalk_lo {t t' : ClosedPair X} (h : t.ClosedPairMapsTo (𝟙 X) t') {K' K : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 K' K) (x : GPt X)
    (hx : x.pt ∈ t.T) (hx2 : x.pt ∈ t'.T) (hn : x.pt ∉ t.T') (hn2 : x.pt ∉ t'.T')
    (hαx : ((DerivedArrowOver.cartesianArrow x.x K').comp α x.x 0).IsCartesianOfDegree) : ((DerivedArrowOver.cartesianArrow x.x (LocalisedObject t K')).comp (lo h α) x.x 0).IsCartesianOfDegree := by
  obtain ⟨ψ₁, h1, h2⟩ := lo_spec h α
  exact stalk_aux α x hx hx2 hn hn2 hαx ψ₁ h1 _ h2

theorem lo_cartesian_of_geometricPoints (t : ClosedPair X) (h : t.ClosedPairMapsTo (𝟙 X) t) {K' K : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 K' K)
    (hα : ∀ x : GPt X, x.pt ∈ t.T → x.pt ∉ t.T' → ((DerivedArrowOver.cartesianArrow x.x K').comp α x.x 0).IsCartesianOfDegree) :
    (lo h α).IsCartesianOfDegree := by
  refine FullLocalisation.isCartesianOfDegree_of_geometric_points fun x => ?_
  by_cases hx' : x.pt ∈ t.T'
  · exact res_isCartesianOfDegree_of_isZero _ ((lc t K').hι.1 x hx') ((lc t K).hι.1 x hx')
  by_cases hx : x.pt ∈ t.T
  · exact stalk_lo h α x hx hx hx' hx' (hα x hx hx')
  · have z' : IsZero ((derivedEtalePullback Λ x.x).obj (lc t K').J) :=
      res_isZero_tgt ((lc t K').hι.2 x hx') ((lc t K').hρ.1 x hx)
    have z : IsZero ((derivedEtalePullback Λ x.x).obj (lc t K).J) :=
      res_isZero_tgt ((lc t K).hι.2 x hx') ((lc t K).hρ.1 x hx)
    exact res_isCartesianOfDegree_of_isZero _ z' z

end CartesianAtGeometricPoints
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
open MiddleDegreeVanishing ArrowVanishingMonotone
namespace PieceCartesianArrows
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem exists_factor_through_cart {W Y : SmallScheme₂} (e : W ⟶ Y) (f : Y ⟶ X) (ef : W ⟶ X) (h : e ≫ f = ef) {A : D Λ W} {L : D Λ X}
    (c : DerivedArrowOver ef 0 A L) : ∃ β : DerivedArrowOver e 0 A ((derivedEtalePullback Λ f).obj L), β.comp (DerivedArrowOver.cartesianArrow f L) ef 0 h = c ∧ (c.IsCartesianOfDegree → β.IsCartesianOfDegree) := by
  obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree f L).bij e ef h 0 0 (add_zero 0) A).2 c
  simp only at hβ
  exact ⟨β, hβ, fun hc => DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hβ ▸ hc) (DerivedArrowOver.cart_isCartesianOfDegree f L)⟩

theorem truncationPiece_le_refl (s : TruncationPiece X) : s.TruncationPieceLeOver (𝟙 X) s := fun _ =>
  ⟨fun h => h, fun h _ => ⟨h, fun h' => h', fun h' => h'⟩⟩

theorem adj_inj (hP : PieceCalculus Λ) (s : TruncationPiece X) {K₀ M : D Λ X} (hK₀ : Bdd K₀) (hM : VanOn M s.F) {fg : (s.Y : SmallScheme₂) ⟶ X}
    (hfg : s.Y.ι ≫ 𝟙 X = fg) (ψ₁ ψ₂ : DerivedArrowOver (𝟙 X) 0 (s.ob K₀) M)
    (h : (s.res K₀).comp ψ₁ fg 0 hfg = (s.res K₀).comp ψ₂ fg 0 hfg) : ψ₁ = ψ₂ := by
  subst hfg
  have hv : VanOn ((derivedEtalePullback Λ (𝟙 X)).obj M) s.F := fun x hx =>
    VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree (𝟙 X) M) hM x (by simpa using hx)
  exact (hP.adj s (𝟙 X) 0 M hK₀ hv).1 h

theorem adj_surj (hP : PieceCalculus Λ) (s : TruncationPiece X) {K₀ M : D Λ X} (hK₀ : Bdd K₀) (hM : VanOn M s.F) {fg : (s.Y : SmallScheme₂) ⟶ X}
    (hfg : s.Y.ι ≫ 𝟙 X = fg) (c : DerivedArrowOver fg 0 (s.inn K₀) M) : ∃ ψ : DerivedArrowOver (𝟙 X) 0 (s.ob K₀) M, (s.res K₀).comp ψ fg 0 hfg = c := by
  subst hfg
  have hv : VanOn ((derivedEtalePullback Λ (𝟙 X)).obj M) s.F := fun x hx =>
    VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree (𝟙 X) M) hM x (by simpa using hx)
  exact (hP.adj s (𝟙 X) 0 M hK₀ hv).2 c

theorem precomp_inj {V Z : SmallScheme₂} {A B : D Λ V} {g : V ⟶ Z} {M : D Λ Z} (b : DerivedArrowOver (𝟙 V) 0 A B) (hb : b.IsCartesianOfDegree)
    (u v : DerivedArrowOver g 0 B M) (h : b.comp u g 0 (Category.id_comp g) = b.comp v g 0 (Category.id_comp g)) : u = v :=
  (hb.isPush.bij g g (Category.id_comp g) 0 0 (add_zero 0) M).1 h

theorem id_swap {V Z : SmallScheme₂} {f fg : V ⟶ Z} {A : D Λ V} {B : D Λ Z} (r : DerivedArrowOver f 0 A B) (h1 : 𝟙 V ≫ f = fg)
    (h2 : f ≫ 𝟙 Z = fg) : (DerivedArrowOver.id A).comp r fg 0 h1 = r.comp (DerivedArrowOver.id B) fg 0 h2 := by
  have e : f = fg := by simpa using h1
  subst e
  rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]

theorem isCartesianOfDegree_of_inverse {K L : D Λ X} (d : DerivedArrowOver (𝟙 X) 0 K L) (d' : DerivedArrowOver (𝟙 X) 0 L K)
    (h1 : d.comp d' (𝟙 X) 0 = DerivedArrowOver.id K) (h2 : d'.comp d (𝟙 X) 0 = DerivedArrowOver.id L) : d.IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_bij d fun m k hk J => ?_
  have hk' : k = m := by omega
  subst hk'
  refine Function.bijective_iff_has_inverse.2 ⟨fun β => β.comp d' (𝟙 X) k, fun α => ?_, fun β => ?_⟩
  · simp only
    rw [DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := k) (b := 0) (c := k) α d d' (by simp) (by simp)
      (by simp) (by omega) (by omega) (by omega), h1, DerivedArrowOver.comp_id]
  · simp only
    rw [DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := k) (b := 0) (c := k) β d' d (by simp) (by simp)
      (by simp) (by omega) (by omega) (by omega), h2, DerivedArrowOver.comp_id]

theorem piece_lo_cartesian (hP : PieceCalculus Λ) (s : TruncationPiece X) {K' K : D Λ X} (hK' : Bdd K') (hK : Bdd K)
    (α : DerivedArrowOver (𝟙 X) 0 K' K) (hα : (lo (le_refl' s.t) α).IsCartesianOfDegree) : (TruncationPiece.lo s s α).IsCartesianOfDegree := by
  have hL := (hP.isLo α (truncationPiece_le_refl s) hK' hK (TruncationPiece.lo s s α)).2 rfl
  have hg : (s.t.pre (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)).ClosedPairMapsTo (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) s.t := ⟨subset_rfl, subset_rfl⟩
  have c4 : (lo hg (DerivedArrowOver.cartesianArrow (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) K')).IsCartesianOfDegree :=
    (MiddleDegreeVanishing.localisedArrowFunctoriality_full Λ).2.2.2.1 s.t _ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have c5 : (lo hg ((DerivedArrowOver.cartesianArrow (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) K').comp α (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) 0)).IsCartesianOfDegree := by
    rw [← lo_comp2 (Category.comp_id _) hg (le_refl' s.t) hg]
    exact DerivedArrowOver.IsCartesianOfDegree.comp c4 hα _ _
  obtain ⟨a', ha', ha'c⟩ : ∃ β : DerivedArrowOver (𝟙 (s.Y : SmallScheme₂)) 0 (LocalisedObject (s.t.pre (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) ((derivedEtalePullback Λ (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)).obj K')) (s.inn K'),
      β.comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K')) (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) 0 rfl = lo hg (DerivedArrowOver.cartesianArrow (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) K') ∧
      ((lo hg (DerivedArrowOver.cartesianArrow (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) K')).IsCartesianOfDegree → β.IsCartesianOfDegree) :=
    exists_factor_through_cart (𝟙 (s.Y : SmallScheme₂)) s.Y.ι _ rfl (lo hg (DerivedArrowOver.cartesianArrow (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) K'))
  obtain ⟨a, ha, hac⟩ : ∃ β : DerivedArrowOver (𝟙 (s.Y : SmallScheme₂)) 0 (LocalisedObject (s.t.pre (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) ((derivedEtalePullback Λ (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)).obj K')) (s.inn K),
      β.comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) 0 rfl = lo hg ((DerivedArrowOver.cartesianArrow (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) K').comp α (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) 0) ∧
      ((lo hg ((DerivedArrowOver.cartesianArrow (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) K').comp α (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) 0)).IsCartesianOfDegree → β.IsCartesianOfDegree) :=
    exists_factor_through_cart (𝟙 (s.Y : SmallScheme₂)) s.Y.ι _ rfl _
  have E := hL (𝟙 _) (𝟙 _) (by simp) hg a' a ha' ha
  obtain ⟨ai, -, ea1, ea2⟩ := (hac c5).exists_inv 0 (add_zero 0)
  have vK := (hP.out s K).1
  have vK' := (hP.out s K').1
  have hfg0 : s.Y.ι ≫ 𝟙 X = 𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι := by simp
  obtain ⟨Ψ, hΨ⟩ := adj_surj hP s hK vK' hfg0 ((ai.comp a' (𝟙 _) 0).comp (s.res K') (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) 0)
  refine isCartesianOfDegree_of_inverse (TruncationPiece.lo s s α) Ψ ?_ ?_
  · apply adj_inj hP s hK' vK' hfg0
    apply precomp_inj a' (ha'c c4)
    rw [← asc a' (s.res K') ((TruncationPiece.lo s s α).comp Ψ (𝟙 X) 0) (ef := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (fg := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (efg := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (by simp) (by simp) (by simp) (by simp),
      ← asc (a'.comp (s.res K') (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) 0) (TruncationPiece.lo s s α) Ψ (ef := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (fg := 𝟙 X) (efg := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (by simp) (by simp) (by simp) (by simp),
      E, asc a (s.res K) Ψ (ef := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (fg := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (efg := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (by simp) (by simp) (by simp) (by simp), hΨ,
      ← asc a (ai.comp a' (𝟙 _) 0) (s.res K') (ef := 𝟙 _) (fg := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (efg := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (by simp) (by simp) (by simp) (by simp),
      ← asc a ai a' (ef := 𝟙 _) (fg := 𝟙 _) (efg := 𝟙 _) (by simp) (by simp) (by simp) (by simp), ea1, DerivedArrowOver.id_comp,
      ← asc a' (s.res K') (DerivedArrowOver.id _) (ef := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (fg := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (efg := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (by simp) (by simp) (by simp) (by simp), DerivedArrowOver.comp_id]
  · apply adj_inj hP s hK vK hfg0
    rw [← asc (s.res K) Ψ (TruncationPiece.lo s s α) (ef := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (fg := 𝟙 X) (efg := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (by simp) (by simp) (by simp) (by simp), hΨ,
      asc ai a' (s.res K') (ef := 𝟙 _) (fg := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (efg := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (by simp) (by simp) (by simp) (by simp),
      asc ai (a'.comp (s.res K') (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι) 0) (TruncationPiece.lo s s α) (ef := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (fg := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (efg := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (by simp) (by simp) (by simp) (by simp),
      E, ← asc ai a (s.res K) (ef := 𝟙 _) (fg := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (efg := (𝟙 (s.Y : SmallScheme₂) ≫ s.Y.ι)) (by simp) (by simp) (by simp) (by simp), ea2]
    exact id_swap _ _ _

end PieceCartesianArrows
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
open MiddleDegreeVanishing ArrowVanishingMonotone CartesianAtGeometricPoints PieceCartesianArrows
namespace EnlargedCutVanishing
variable {Λ : Type} [CommRing Λ]

theorem pre_le {B X : SmallScheme₂} (π : B ⟶ X) (s : TruncationPiece X) : (s.pre π).TruncationPieceLeOver π s := fun _ =>
  ⟨fun h => h, fun h _ => ⟨h, fun h' => h', fun h' => h'⟩⟩

theorem zero_act_degree_zero {B X : SmallScheme₂} {π : B ⟶ X} {K : D Λ B} {L : D Λ X} {b : ℤ} (c : EtaleHypercohomology L b) (h : 0 + b = b) :
    (0 : DerivedArrowOver π 0 K L).act c b h = 0 := by
  have := DerivedArrowOver.smul_act (0 : Λ) (0 : DerivedArrowOver π 0 K L) c h
  simpa using this

theorem lo_zero (hP : PieceCalculus Λ) {B X : SmallScheme₂} {π : B ⟶ X} {s' : TruncationPiece B} {s : TruncationPiece X} {K : D Λ B} {L : D Λ X}
    (h : s'.TruncationPieceLeOver π s) (hK : Bdd K) (hL : Bdd L) : TruncationPiece.lo s' s (0 : DerivedArrowOver π 0 K L) = 0 := by
  have := hP.lin (0 : Λ) 0 (0 : DerivedArrowOver π 0 K L) 0 h hK hL
  simpa using this

theorem lo_act_eq_zero_of_enlarged_cut (hP : PieceCalculus Λ) {B X : SmallScheme₂} [IsQuasiCompactSeparated B] [IsQuasiCompactSeparated X] (π : B ⟶ X) (K : D Λ B) (W : Set X) (T : Set B)
    (hT : IsClosed T) (hπ : UniversalPushforwardBaseChange Λ π) (hK : Bdd K) (hW : IsClosed W) (hD : ArrowVanishes π K W ∅ T) (s : TruncationPiece X)
    (hsW : s.t.T ⊆ W) (s'' : TruncationPiece B) (hF : s''.F = (s.pre π).F) (hY : s''.Y = (s.pre π).Y)
    (hTT : s''.t.T = (s.pre π).t.T) (hT' : s''.t.T' = (s.pre π).t.T' ∪ T) (b : ℤ) (y : EtaleHypercohomology (s''.ob K) b) :
    (TruncationPiece.lo (s.pre π) s'' (DerivedArrowOver.id K)).act y b = 0 := by
  have hW' : IsClosed (π ⁻¹' W) := hW.preimage π.base.hom.continuous
  let t₁ : ClosedPair B := ⟨π ⁻¹' W, ∅, hW', isClosed_empty⟩
  let t₂ : ClosedPair B := ⟨π ⁻¹' W, T, hW', hT⟩
  have hle : t₁.ClosedPairMapsTo (𝟙 B) t₂ := le_of subset_rfl (Set.empty_subset _)
  have hK₁ : Bdd (LocalisedObject t₁ K) := boundedBelow_localisation t₁ hK
  have hK₂ : Bdd (LocalisedObject t₂ K) := boundedBelow_localisation t₂ hK
  obtain ⟨L, φ, hφ⟩ := push_ex π hK₂
  have hL : Bdd L := hφ.bdd hK₂
  have hz : (lo hle (DerivedArrowOver.id K)).comp φ π 0 = 0 :=
    eq_zero_of_isCartesian_comp_eq_zero (DerivedArrowOver.cartesianArrow (𝟙 B) (LocalisedObject t₁ K)) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ rfl (hD t₁ t₂ hle rfl rfl rfl rfl φ hφ)
  have hι₁ : (lc t₁ K).ι.IsCartesianOfDegree := FullLocalisation.isCartesianOfDegree_of_geometric_points fun x => (lc t₁ K).hι.2 x (fun h => h)
  obtain ⟨d₁, hd₁, -, -⟩ := hι₁.exists_inv 0 (add_zero 0)
  obtain ⟨α, hα⟩ : ∃ α : DerivedArrowOver (𝟙 B) 0 (LocalisedObject t₁ K) K,
      ∀ x : GPt B, x.pt ∈ π ⁻¹' W → ((DerivedArrowOver.cartesianArrow x.x (LocalisedObject t₁ K)).comp α x.x 0).IsCartesianOfDegree := by
    refine ⟨d₁.comp (lc t₁ K).ρ (𝟙 B) 0, fun x hx => ?_⟩
    have c1 : ((DerivedArrowOver.cartesianArrow x.x (lc t₁ K).J).comp d₁ x.x 0).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hd₁ _ _
    obtain ⟨δ, hδ, eδ⟩ := exists_cartesian_factor₂ x.x _ c1
    have c2 := (lc t₁ K).hρ.2 x hx
    show ((DerivedArrowOver.cartesianArrow x.x (lc t₁ K).J).comp (d₁.comp (lc t₁ K).ρ (𝟙 B) 0) x.x 0).IsCartesianOfDegree
    rw [← asc _ d₁ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _), ← eδ,
      asc δ _ _ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (Category.id_comp _)]
    exact DerivedArrowOver.IsCartesianOfDegree.comp hδ c2 _ _
  have hsub : (s.pre π).t.T ⊆ π ⁻¹' W := fun x hx => hsW hx
  have le1 : (s.pre π).TruncationPieceLeOver (𝟙 B) s'' := fun y => ⟨fun h => by rw [hF]; exact h,
    fun hy _ => ⟨by rw [hY]; exact hy, fun h => by rw [hTT]; exact h, fun h => by rw [hT']; exact Or.inl h⟩⟩
  have hA : (TruncationPiece.lo (s.pre π) (s.pre π) α).IsCartesianOfDegree :=
    piece_lo_cartesian hP _ hK₁ hK α (lo_cartesian_of_geometricPoints _ (le_refl' _) α fun x hx _ => hα x (hsub hx))
  have hB : (TruncationPiece.lo s'' s'' (lo hle (DerivedArrowOver.id K))).IsCartesianOfDegree := by
    refine piece_lo_cartesian hP _ hK₁ hK₂ _ (lo_cartesian_of_geometricPoints _ (le_refl' _) _ fun x hx hn => ?_)
    rw [hTT] at hx
    rw [hT'] at hn
    refine stalk_lo hle (DerivedArrowOver.id K) x (hsub hx) (hsub hx) (fun h => h) (fun h => hn (Or.inr h)) ?_
    rw [DerivedArrowOver.comp_id]; exact DerivedArrowOver.cart_isCartesianOfDegree _ _
  have le_s' := truncationPiece_le_refl (s.pre π)
  have le_s'' := truncationPiece_le_refl s''
  have hΦ := hP.push s φ hπ hK₂ hφ
  have e3 : ∀ w : EtaleHypercohomology ((s.pre π).ob (LocalisedObject t₂ K)) b,
      (TruncationPiece.lo (s.pre π) (s.pre π) (lo hle (DerivedArrowOver.id K))).act w b = 0 := by
    intro w
    obtain ⟨v, rfl⟩ := (PushforwardActionBijective₂.act_bij hΦ b).2 w
    rw [DerivedArrowOver.act_act _ _ _ (Category.id_comp π) (by simp : (0:ℤ) + b = b) (by simp : (0:ℤ) + b = b)
      (by simp : (0:ℤ) + 0 = 0), hP.comp π (Category.id_comp π) (by simp : (0:ℤ) + 0 = 0) _ φ le_s' (pre_le π s)
      hK₁ hK₂ hL, hz, lo_zero hP (pre_le π s) hK₁ hL, zero_act_degree_zero]
  have e1 : TruncationPiece.lo (s.pre π) s'' α =
      (TruncationPiece.lo (s.pre π) s'' (DerivedArrowOver.id (LocalisedObject t₁ K))).comp (TruncationPiece.lo s'' s'' α) (𝟙 B) 0 := by
    rw [hP.comp (𝟙 B) (Category.comp_id _) (by simp : (0:ℤ) + 0 = 0) (DerivedArrowOver.id _) α le1 le_s'' hK₁ hK₁ hK, DerivedArrowOver.id_comp]
  have e2 : (TruncationPiece.lo (s.pre π) s'' (DerivedArrowOver.id (LocalisedObject t₁ K))).comp (TruncationPiece.lo s'' s'' (lo hle (DerivedArrowOver.id K))) (𝟙 B) 0 =
      (TruncationPiece.lo (s.pre π) (s.pre π) (lo hle (DerivedArrowOver.id K))).comp (TruncationPiece.lo (s.pre π) s'' (DerivedArrowOver.id (LocalisedObject t₂ K))) (𝟙 B) 0 := by
    rw [hP.comp (𝟙 B) (Category.comp_id _) (by simp : (0:ℤ) + 0 = 0) (DerivedArrowOver.id _) _ le1 le_s'' hK₁ hK₁ hK₂,
      hP.comp (𝟙 B) (Category.comp_id _) (by simp : (0:ℤ) + 0 = 0) _ (DerivedArrowOver.id _) le_s' le1 hK₁ hK₂ hK₂,
      DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
  obtain ⟨z, hzz⟩ := (bijective_act_of_isCartesianOfDegree hB b).2 ((TruncationPiece.lo s'' s'' α).act y b)
  simp only at hzz
  apply (bijective_act_of_isCartesianOfDegree hA b).1
  simp only
  rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id (𝟙 B)) (by simp : (0:ℤ) + b = b) (by simp : (0:ℤ) + b = b)
      (by simp : (0:ℤ) + 0 = 0), hP.comp (𝟙 B) (Category.comp_id _) (by simp : (0:ℤ) + 0 = 0) α (DerivedArrowOver.id K) le_s' le1
      hK₁ hK hK, DerivedArrowOver.comp_id, e1, ← DerivedArrowOver.act_act _ _ _ (Category.comp_id (𝟙 B)) (by simp : (0:ℤ) + b = b)
      (by simp : (0:ℤ) + b = b) (by simp : (0:ℤ) + 0 = 0), ← hzz,
    DerivedArrowOver.act_act _ _ _ (Category.comp_id (𝟙 B)) (by simp : (0:ℤ) + b = b) (by simp : (0:ℤ) + b = b)
      (by simp : (0:ℤ) + 0 = 0), e2, ← DerivedArrowOver.act_act _ _ _ (Category.comp_id (𝟙 B)) (by simp : (0:ℤ) + b = b)
      (by simp : (0:ℤ) + b = b) (by simp : (0:ℤ) + 0 = 0), e3]
  exact ((DerivedArrowOver.actLinearMap (TruncationPiece.lo (s.pre π) (s.pre π) α) b b).map_zero).symm

end EnlargedCutVanishing

theorem dieFin (Λ : Type) [CommRing Λ] (hP : PieceCalculus Λ) : PieceMapOfArrowVanishing Λ := by
  intro B X _ _ π K W T hT hπ hK hW hD s hsW b
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.zero_apply]
  exact EnlargedCutVanishing.lo_act_eq_zero_of_enlarged_cut hP π K W T hT hπ hK hW hD s hsW
    ((s.pre π).wt ⟨(s.t.pre π).T, (s.t.pre π).T' ∪ T, (s.t.pre π).cT, (s.t.pre π).cT'.union hT⟩) rfl rfl rfl rfl b y

end NearbyCycles
end
end
section
open CategoryTheory AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace PullbackCompositionComparison
open AbelianDirectSystem
variable {Λ : Type} [Field Λ] {X U T : SmallScheme₂}
def pullbackCompComparison (K : D Λ X) (u : U ⟶ X) (b : T ⟶ U) :
    DerivedArrowOver (𝟙 T) 0 ((derivedEtalePullback Λ b).obj ((derivedEtalePullback Λ u).obj K)) ((derivedEtalePullback Λ (b ≫ u)).obj K) :=
  EtaleDuality.LimitSystemComparison.psi (𝟙 T) b (b ≫ u) u (Category.id_comp _) K
theorem pullbackComp_spec (K : D Λ X) (u : U ⟶ X) (b : T ⟶ U) :
    (pullbackCompComparison K u b).comp (DerivedArrowOver.cartesianArrow (b ≫ u) K) (b ≫ u) 0 (Category.id_comp _) (zero_add 0) =
      (DerivedArrowOver.cartesianArrow b ((derivedEtalePullback Λ u).obj K)).comp (DerivedArrowOver.cartesianArrow u K) (b ≫ u) 0 rfl (zero_add 0) :=
  EtaleDuality.LimitSystemComparison.psi_spec (𝟙 T) b (b ≫ u) u (Category.id_comp _) K
theorem pullbackComp_cart (K : D Λ X) (u : U ⟶ X) (b : T ⟶ U) : (pullbackCompComparison K u b).IsCartesianOfDegree :=
  EtaleDuality.LimitSystemComparison.psi_isCartesianOfDegree₂ (𝟙 T) b (b ≫ u) u (Category.id_comp _) K
theorem pullbackComp_nat {K L : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 K L) (u : U ⟶ X) (b : T ⟶ U) :
    (auxTermNine Λ (auxTermNine Λ α u) b).comp (pullbackCompComparison L u b) (𝟙 T) 0 = (pullbackCompComparison K u b).comp (auxTermNine Λ α (b ≫ u)) (𝟙 T) 0 := by
  refine ((DerivedArrowOver.cart_isCartesianOfDegree (b ≫ u) L).bij (𝟙 T) (b ≫ u) (Category.id_comp _) 0 0 (add_zero 0) _).1 ?_
  show DerivedArrowOver.comp _ _ _ _ _ _ = DerivedArrowOver.comp _ _ _ _ _ _
  rw [DerivedArrowOver.comp_assoc (ef := 𝟙 T) (fg := b ≫ u) (efg := b ≫ u) _ _ _ (by simp) (by simp) (by simp)
      (add_zero 0) (add_zero 0) (add_zero 0), pullbackComp_spec,
    ← DerivedArrowOver.comp_assoc (ef := b) (fg := b ≫ u) (efg := b ≫ u) _ _ _ (by simp) (by simp) (by simp)
      (add_zero 0) (add_zero 0) (add_zero 0), apb_comp_cart₂,
    DerivedArrowOver.comp_assoc (ef := b) (fg := u) (efg := b ≫ u) _ _ _ (by simp) (by simp) (by simp)
      (add_zero 0) (add_zero 0) (add_zero 0), apb_comp_cart₂,
    ← DerivedArrowOver.comp_assoc (ef := b ≫ u) (fg := u) (efg := b ≫ u) _ _ _ (by simp) (by simp) (by simp)
      (add_zero 0) (add_zero 0) (add_zero 0), ← pullbackComp_spec,
    DerivedArrowOver.comp_assoc (ef := b ≫ u) (fg := b ≫ u) (efg := b ≫ u) _ _ _ (by simp) (by simp) (by simp)
      (add_zero 0) (add_zero 0) (add_zero 0), ← apb_comp_cart₂,
    ← DerivedArrowOver.comp_assoc (ef := 𝟙 T) (fg := b ≫ u) (efg := b ≫ u) _ _ _ (by simp) (by simp) (by simp)
      (add_zero 0) (add_zero 0) (add_zero 0)]
def ppM (S : DerivedDirectSystem Λ X) (u : U ⟶ X) (b : T ⟶ U) : DerivedSystemHom (pull (pull S u) b) (pull S (b ≫ u)) 0 where
  φ m := pullbackCompComparison (S.W m) u b
  φ₀ := pullbackCompComparison S.W₀ u b
  hr m m' h := pullbackComp_nat (S.ρ m m' h) u b
  hb m := pullbackComp_nat (S.β m) u b
theorem ci_pull_pull (S : DerivedDirectSystem Λ X) (u : U ⟶ X) (b : T ⟶ U) (n : ℤ) (h : (pull S (b ≫ u)).IsColimitInDegree n) :
    (pull (pull S u) b).IsColimitInDegree n :=
  ((ppM S u b).ci_iff (fun _ => pullbackComp_cart _ _ _) (pullbackComp_cart _ _ _) n n (zero_add n)).1 h
end PullbackCompositionComparison
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace NatIndexedDirectSystem
open AbelianDirectSystem
variable {Λ : Type} [Field Λ] {X U : SmallScheme₂}
theorem ci_on (hS : StalkwiseColimitIsGlobal Λ) (S : DerivedDirectSystem Λ X) (a : ℤ) (hW : ∀ m, (S.W m).IsGE a) (h0 : S.W₀.IsGE a)
    (hx : ∀ x : GPt X, IsCohomologyColimitAt Λ S.W S.W₀ S.ρ S.β x.x) (u : U ⟶ X) [IsQuasiCompactSeparated U] (n : ℤ) : (pull S u).IsColimitInDegree n := by
  have h1 : IsCohomologyColimitAt Λ (pull S u).W (pull S u).W₀ (pull S u).ρ (pull S u).β (𝟙 U) :=
    hS (pull S u).W (pull S u).W₀ (pull S u).ρ (pull S u).β a
      (fun m => by have := hW m; exact EtaleCohomologyTheory.derivedEtalePullback_isGE u (S.W m) a)
      (by have := h0; exact EtaleCohomologyTheory.derivedEtalePullback_isGE u S.W₀ a) (pull S u).hβ (pull S u).hρ
      (fun y => (isCohomologyColimitAt_iff (pull S u) y.x).2 fun k =>
        PullbackCompositionComparison.ci_pull_pull S u y.x k ((isCohomologyColimitAt_iff S (y.map u).x).1 (hx (y.map u)) k))
  exact ((idM (pull S u)).ci_iff (fun _ => DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) n n (zero_add n)).2
    ((isCohomologyColimitAt_iff (pull S u) (𝟙 U)).1 h1 n)
theorem natSystem (S : DerivedDirectSystem Λ X) (a : ℤ) (hW : ∀ m, (S.W m).IsGE a) (h0 : S.W₀.IsGE a) :
    EtaleDuality.InverseSystemComplexes.IsCofilteredSystemWithCone (I := ℕᵒᵖ) (W := fun _ => X) (P := X) (fun _ => 𝟙 X) (𝟙 X) (fun j => S.W j.unop) S.W₀
      (fun _ _ _ => 𝟙 X) (fun _ => 𝟙 X) (fun l k e => S.ρ k.unop l.unop (leOfHom e.unop)) (fun j => S.β j.unop) a where
  hf _ := Category.comp_id _
  hπ _ := Category.comp_id _
  ff _ _ := Category.comp_id _
  πf _ := Category.comp_id _
  tt _ _ := S.hρ _ _ _ _ _
  τt _ := S.hβ _ _ _
  ge j := hW j.unop
  geP := h0
theorem apb_naturality {K L : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 K L) (u : U ⟶ X) {fg : U ⟶ X} (h₁ : 𝟙 U ≫ u = fg)
    (h₂ : u ≫ 𝟙 X = fg) :
    (auxTermNine Λ α u).comp (DerivedArrowOver.cartesianArrow u L) fg 0 h₁ (zero_add 0) = (DerivedArrowOver.cartesianArrow u K).comp α fg 0 h₂ (zero_add 0) := by
  have hu : u = fg := (Category.id_comp u).symm.trans h₁
  subst hu
  exact apb_comp_cart₂ α u
theorem gePull (S : DerivedDirectSystem Λ X) (a : ℤ) (hW : ∀ m, (S.W m).IsGE a) (u : U ⟶ X) : ∀ m, ((pull S u).W m).IsGE a :=
  fun m => by have := hW m; exact EtaleCohomologyTheory.derivedEtalePullback_isGE u (S.W m) a
theorem pull_isGE (S : DerivedDirectSystem Λ X) (a : ℤ) (h0 : S.W₀.IsGE a) (u : U ⟶ X) : (pull S u).W₀.IsGE a := by
  have := h0; exact EtaleCohomologyTheory.derivedEtalePullback_isGE u S.W₀ a
def natSystemRestriction (S : DerivedDirectSystem Λ X) (a : ℤ) (hW : ∀ m, (S.W m).IsGE a) (h0 : S.W₀.IsGE a) (u : U ⟶ X) :
    EtaleDuality.SystemCartesianMaps.Br (natSystem S a hW h0) (natSystem (pull S u) a (gePull S a hW u) (pull_isGE S a h0 u)) u where
  p _ := u
  pP := u
  sq _ := EtaleDuality.ColimitSystemSquares.sq_id u
  sqP := EtaleDuality.ColimitSystemSquares.sq_id u
  ψ j := DerivedArrowOver.cartesianArrow u (S.W j.unop)
  ψP := DerivedArrowOver.cartesianArrow u S.W₀
  c _ := DerivedArrowOver.cart_isCartesianOfDegree _ _
  cartesianOfDegree := DerivedArrowOver.cart_isCartesianOfDegree _ _
  pf _ := (Category.comp_id _).trans (Category.id_comp _).symm
  pπ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  nat _ := apb_naturality _ u _ _
  natP _ := apb_naturality _ u _ _
end NatIndexedDirectSystem
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace GeneratorStalkColimit
open AbelianDirectSystem NatIndexedDirectSystem
variable {Λ : Type} [Field Λ] {X : SmallScheme₂}
theorem natSystem_gen_of_stalks [IsQuasiCompactSeparated X] [IsNoetherian X] (hS : StalkwiseColimitIsGlobal Λ) (S : DerivedDirectSystem Λ X) (a : ℤ) (hW : ∀ m, (S.W m).IsGE a)
    (h0 : S.W₀.IsGE a) (hx : ∀ x : GPt X, IsCohomologyColimitAt Λ S.W S.W₀ S.ρ S.β x.x) : (natSystem S a hW h0).Gen := by
  intro U _ u _ L η hη n
  have : IsQuasiCompactSeparated U := ⟨inferInstance, inferInstance⟩
  have hc := ci_on hS S a hW h0 hx u n
  have e := (natSystemRestriction S a hW h0 u).iff η n hη
  have d := EtaleDuality.SystemCartesianMaps.SystemAction.H_done (natSystem (pull S u) a (gePull S a hW u) (pull_isGE S a h0 u)) n (fun x => ?_) (fun i y h => ?_)
  · exact ⟨e.1.2 d.1, e.2.2 d.2⟩
  · obtain ⟨m, y, hy⟩ := hc.1 x
    exact ⟨op m, y, (DerivedArrowOver.act_id_map _ _ (zero_add n)).trans hy⟩
  · obtain ⟨m', hm, hy⟩ := hc.2 i.unop y ((DerivedArrowOver.act_id_map _ _ (zero_add n)).symm.trans h)
    exact ⟨op m', (homOfLE hm).op, (DerivedArrowOver.act_id_map _ _ (zero_add n)).trans hy⟩
end GeneratorStalkColimit
theorem homConstructibleDirectSystem_of_stalkwiseColimit (Λ : Type) [Field Λ] (hS : StalkwiseColimitIsGlobal Λ) : HomConstructibleDirectSystem Λ := by
  intro X _ _ W W₀ ρ β a hW h0 hβ hρ hx E hE n m y hy
  let S : AbelianDirectSystem.DerivedDirectSystem Λ X := ⟨W, W₀, ρ, β, hβ, hρ⟩
  have G := (NatIndexedDirectSystem.natSystem S a hW h0).main (EtaleDuality.gen Λ) (EtaleDuality.noe Λ) (EtaleDuality.cd Λ) (GeneratorStalkColimit.natSystem_gen_of_stalks hS S a hW h0 hx) E hE
  obtain ⟨l, e, h⟩ := (G n).2 (op m) y hy
  exact ⟨l.unop, leOfHom e.unop, h⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace LimitDivisibilityRefinement
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

omit [Trait O K] in
theorem cst_dvd (A : IntegralModel₂ O K) (W : A.M.Opens) {t t' : O} (h : t ∣ t') : A.cst W t ∣ A.cst W t' := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨A.cst W c, by unfold IntegralModel₂.cst; rw [map_mul, map_mul]⟩

theorem appLE_rsF {T X : SmallScheme₂} (q : T ⟶ X) {U W : X.Opens} (hW : W ≤ U) (h : q ⁻¹ᵁ W ≤ q ⁻¹ᵁ U) (s : Γ(X, U)) :
    q.appLE U (q ⁻¹ᵁ W) h s = q.appLE W (q ⁻¹ᵁ W) le_rfl (rsF hW s) := by
  rw [rsF, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

omit [Trait O K] in
theorem cstT_restrict (A : IntegralModel₂ O K) {T : SmallScheme₂} (q : T ⟶ A.M) (W : A.M.Opens) (t : O) :
    T.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ W ≤ ⊤)).op (globalConstant (q ≫ A.f) t) = q.appLE W (q ⁻¹ᵁ W) le_rfl (A.cst W t) := by
  have key : (q ≫ A.f).appTop ≫ T.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ W ≤ ⊤)).op =
      A.f.appLE ⊤ W le_top ≫ q.appLE W (q ⁻¹ᵁ W) le_rfl := by
    exact (Scheme.Hom.appLE_comp_appLE q A.f ⊤ W (q ⁻¹ᵁ W) le_top le_rfl).symm
  unfold globalConstant IntegralModel₂.cst
  change ((q ≫ A.f).appTop ≫ T.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ W ≤ ⊤)).op) _ =
    (A.f.appLE ⊤ W le_top ≫ q.appLE W (q ⁻¹ᵁ W) le_rfl) _
  rw [key]

theorem divD_of_local_dvd (ν : TraitValuation O) {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) {T : SmallScheme₂} (q : T ⟶ A.M) (j : J) (r : ℚ)
    (hq : ∀ x : T, ∃ (W : A.M.Opens) (a : Δ.I) (hW : W ≤ Δ.U a) (t : O), q x ∈ W ∧ t ≠ 0 ∧ ν.v t = r ∧
      (A.cst W t ∣ rsF hW (Δ.δ a j) ∨ rsF hW (Δ.δ a j) ∣ A.cst W t)) : DegreeFunctionLocallyComparable ν Δ q j r := by
  intro x
  obtain ⟨W, a, hW, t, hx, ht, hv, hd⟩ := hq x
  have h : q ⁻¹ᵁ W ≤ q ⁻¹ᵁ Δ.U a := fun y hy => hW hy
  refine ⟨q ⁻¹ᵁ W, a, h, t, hx, ht, hv, ?_⟩
  rw [appLE_rsF q hW h, cstT_restrict]
  rcases hd with hd | hd
  · exact Or.inl (map_dvd (q.appLE W (q ⁻¹ᵁ W) le_rfl).hom hd)
  · exact Or.inr (map_dvd (q.appLE W (q ⁻¹ᵁ W) le_rfl).hom hd)

theorem lim_div (ν : TraitValuation O) {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {n : ℕ} {d : J → ℕ} {Y : A.M.Opens}
    (hY : Δ.Lim n d Y) (j : J) (r : ℚ) (hr : 0 ≤ r) (z : A.M) (hz : z ∈ Y) :
    ∃ (W : A.M.Opens) (a : Δ.I) (hW : W ≤ Δ.U a) (t : O), z ∈ W ∧ t ≠ 0 ∧ ν.v t = r ∧
      (A.cst W t ∣ rsF hW (Δ.δ a j) ∨ rsF hW (Δ.δ a j) ∣ A.cst W t) := by
  obtain ⟨a, ha⟩ := Δ.cov z
  obtain ⟨t, ht, hvt⟩ := ν.sur r hr
  obtain ⟨t', ht', hvt'⟩ := ν.sur (d j) (Nat.cast_nonneg _)
  have hass := hY.ass a j t' ht' (by rw [hvt']; exact Rat.cast_natCast _)
  refine ⟨Δ.U a ⊓ Y, a, inf_le_left, t, ⟨ha, hz⟩, ht, hvt, ?_⟩
  rcases le_total (ν.v t) (ν.v t') with h | h
  · exact Or.inl ((cst_dvd A _ ((ν.dvd t t' ht ht').2 h)).trans hass.symm.dvd)
  · exact Or.inr (hass.dvd.trans (cst_dvd A _ ((ν.dvd t' t ht' ht).2 h)))

theorem step_fine (ν : TraitValuation O) {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) {μ₁ μ₂ : ModelModification Λ A} (o : μ₂.Over μ₁) (j : J)
    (r : ℚ) (hr : 0 ≤ r) (hfl : Flat μ₂.B.f)
    (hU : ∀ (T : SmallScheme₂) (q : T ⟶ μ₁.B.M), Flat (q ≫ μ₁.B.f) → DegreeFunctionLocallyComparable ν Δ (q ≫ μ₁.a) j r →
      ∃! q' : T ⟶ μ₂.B.M, q' ≫ o.r = q)
    (h₁ : μ₁.Fine Δ) : μ₂.Fine Δ := by
  intro n d Y hY
  have i₁ : IsIso (μ₁.a ∣_ Y) := h₁ n d Y hY
  have : SmoothOfRelativeDimension n (Y.ι ≫ A.f) := hY.sm
  have : Smooth (Y.ι ≫ A.f) := SmoothOfRelativeDimension.smooth n _
  have hD : ∀ (S : SmallScheme₂) (q : S ⟶ μ₁.B.M), (∀ x, q x ∈ μ₁.a ⁻¹ᵁ Y) → DegreeFunctionLocallyComparable ν Δ (q ≫ μ₁.a) j r :=
    fun S q hq => divD_of_local_dvd ν Δ _ j r fun x => lim_div ν hY j r hr _ (hq x)
  have fT : Flat ((μ₁.a ⁻¹ᵁ Y).ι ≫ μ₁.B.f) := by
    have e : (μ₁.a ⁻¹ᵁ Y).ι ≫ μ₁.B.f = (μ₁.a ∣_ Y) ≫ (Y.ι ≫ A.f) := by
      rw [← μ₁.ov, ← Category.assoc, ← morphismRestrict_ι, Category.assoc]
    rw [e]; infer_instance
  obtain ⟨s, hs, -⟩ := hU _ (μ₁.a ⁻¹ᵁ Y).ι fT (hD _ _ fun x => x.2)
  have hrange : Set.range s.base ⊆ Set.range (o.r ⁻¹ᵁ (μ₁.a ⁻¹ᵁ Y)).ι.base := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show o.r (s x) ∈ μ₁.a ⁻¹ᵁ Y
    rw [← Scheme.Hom.comp_apply, hs]; exact x.2
  let s' := IsOpenImmersion.lift (o.r ⁻¹ᵁ (μ₁.a ⁻¹ᵁ Y)).ι s hrange
  have hs' : s' ≫ (o.r ⁻¹ᵁ (μ₁.a ⁻¹ᵁ Y)).ι = s := IsOpenImmersion.lift_fac _ _ _
  have e1 : s' ≫ (o.r ∣_ (μ₁.a ⁻¹ᵁ Y)) = 𝟙 _ := by
    rw [← cancel_mono (μ₁.a ⁻¹ᵁ Y).ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hs', hs,
      Category.id_comp]
  have e2 : (o.r ∣_ (μ₁.a ⁻¹ᵁ Y)) ≫ s' = 𝟙 _ := by
    rw [← cancel_mono (o.r ⁻¹ᵁ (μ₁.a ⁻¹ᵁ Y)).ι, Category.assoc, hs', Category.id_comp]
    have fR : Flat (((o.r ∣_ (μ₁.a ⁻¹ᵁ Y)) ≫ (μ₁.a ⁻¹ᵁ Y).ι) ≫ μ₁.B.f) := by
      rw [morphismRestrict_ι, Category.assoc, ← μ₁.ov, ← Category.assoc o.r, o.w, μ₂.ov]; infer_instance
    obtain ⟨_, _, hu⟩ := hU _ ((o.r ∣_ (μ₁.a ⁻¹ᵁ Y)) ≫ (μ₁.a ⁻¹ᵁ Y).ι) fR
      (hD _ _ fun x => ((o.r ∣_ (μ₁.a ⁻¹ᵁ Y)) x).2)
    exact (hu _ (by beta_reduce; rw [Category.assoc, hs])).trans (hu _ (by beta_reduce; rw [morphismRestrict_ι])).symm
  have : IsIso (o.r ∣_ (μ₁.a ⁻¹ᵁ Y)) := ⟨⟨s', e2, e1⟩⟩
  rw [← o.w]
  exact IdentityCoverOver.iso_comp_restrict o.r μ₁.a Y

end LimitDivisibilityRefinement
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace RefinedCuts
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem cuts (ν : TraitValuation O) {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J)
    (hB : ∀ (μ : ModelModification Λ A) (j : J) (r : ℚ), 0 ≤ r → ∃ (μ' : ModelModification Λ A) (o : μ'.Over μ), μ'.Cut Δ j r ∧ Flat μ'.B.f ∧
      ∀ (T : SmallScheme₂) (q : T ⟶ μ.B.M), Flat (q ≫ μ.B.f) → DegreeFunctionLocallyComparable ν Δ (q ≫ μ.a) j r → ∃! q' : T ⟶ μ'.B.M, q' ≫ o.r = q)
    (hC : ∀ (μ' μ : ModelModification Λ A) (_ : μ'.Over μ), (∀ j r, μ.Cut Δ j r → μ'.Cut Δ j r) ∧
      ∀ (μ'' : ModelModification Λ A) (_ : μ''.Over μ'), Nonempty (μ''.Over μ))
    (hI : ∀ μ : ModelModification Λ A, Nonempty (μ.Over μ)) (μ : ModelModification Λ A) (S : Finset (J × ℚ)) :
    (∀ x ∈ S, 0 ≤ x.2) → ∃ (μ' : ModelModification Λ A) (_ : μ'.Over μ), (∀ x ∈ S, μ'.Cut Δ x.1 x.2) ∧ (μ.Fine Δ → μ'.Fine Δ) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · intro _
    obtain ⟨o⟩ := hI μ
    exact ⟨μ, o, fun x hx => absurd hx (Finset.notMem_empty x), id⟩
  · intro x S _ ih h0
    have hx0 : 0 ≤ x.2 := h0 x (Finset.mem_insert_self _ _)
    obtain ⟨μ₁, o₁, hc₁, hf₁⟩ := ih fun y hy => h0 y (Finset.mem_insert_of_mem hy)
    obtain ⟨μ₂, o, hcut, hfl, hU⟩ := hB μ₁ x.1 x.2 hx0
    obtain ⟨o₂⟩ := (hC μ₁ μ o₁).2 μ₂ o
    refine ⟨μ₂, o₂, ?_, fun hf => LimitDivisibilityRefinement.step_fine ν Δ o x.1 x.2 hx0 hfl hU (hf₁ hf)⟩
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hcut
    · exact (hC μ₂ μ₁ o).1 _ _ (hc₁ y hy)

end RefinedCuts

variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem modEx_of (hB : BlowupModificationExistsUniversal Λ l) (hO : ModificationOverProperties Λ l) (hF : FibCl2 Λ l) : ModEx Λ l := by
  intro O K _ _ _ _ _ hl hL ν A J Δ
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hO O K hl hL ν A J Δ
  refine ⟨fun μ S hS => RefinedCuts.cuts ν Δ (fun μ j r hr => hB O K hl hL ν A J Δ μ j r hr)
    (fun μ' μ o => ⟨(h1 μ' μ o).2.2.1, fun μ'' o' => ⟨((h1 μ' μ o).2.2.2.2.1 μ'' o').choose⟩⟩)
    (fun μ => ⟨(h3 μ).choose⟩) μ S hS, h1, h2, fun μ => ⟨h3 μ, fun μ₁ => ?_⟩, h4, h5, fun A₀ p μ₀ μ => ?_⟩
  · obtain ⟨μ', o', p', hw, hpbc, hiso⟩ := hF O K hl hL A A (IdentityCoverOver.covId A) μ μ₁
    have hp : UniversalPushforwardBaseChange Λ p'.π := hpbc (universalPushforwardBaseChange_integral (𝟙 A.M))
    exact ⟨μ', ⟨IdentityCoverOver.overOfCovering p' (hw.trans (Category.comp_id _)) hp⟩, ⟨o'⟩,
      fun hf hf₁ n d Y hY => hiso Y Y le_rfl (hf n d Y hY) (hf₁ n d Y hY)⟩
  · obtain ⟨μ', o', p', hw, -, hiso⟩ := hF O K hl hL A A₀ p μ₀ μ
    exact ⟨μ', o', p', hw, hiso⟩

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace ValuationLevelThreshold
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem v_one [Nontrivial O] (ν : TraitValuation O) : ν.v 1 = 0 := by
  have h := ν.mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  linarith

def dg1 (ν : TraitValuation O) (A : IntegralModel₂ O K) : DegreeFunctions ν A PUnit where
  I := A.M.affineOpens
  U a := a.1
  aff a := a.2
  cov x := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      A.M.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨U, hU⟩, hxU⟩
  δ _ _ := 1
  ass a b j := by simp only [map_one]; exact Associated.refl 1
  dv a j := ⟨1, one_ne_zero, one_dvd _⟩
  deg _ _ := 0
  deg_eq a j y h := by simp [Pt.ev, v_one ν]

theorem divD_dg1_zero (ν : TraitValuation O) {A : IntegralModel₂ O K} {T : SmallScheme₂} (q : T ⟶ A.M) :
    DegreeFunctionLocallyComparable ν (dg1 ν A) q PUnit.unit 0 := by
  intro x
  obtain ⟨a, ha⟩ := (dg1 ν A).cov (q x)
  exact ⟨q ⁻¹ᵁ (dg1 ν A).U a, a, le_rfl, 1, ha, one_ne_zero, by rw [v_one]; simp,
    Or.inl (by simp [globalConstant])⟩

omit [Trait O K] in
theorem cstT_restrict_eq_cst {A : IntegralModel₂ O K} (μ : ModelModification Λ A) (V : μ.B.M.Opens) (t : O) :
    μ.B.M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (globalConstant (μ.a ≫ A.f) t) = μ.B.cst V t := by
  rw [μ.ov]; rfl

theorem divD_of_cut (ν : TraitValuation O) {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} (μ : ModelModification Λ A) (j : J) (r : ℚ)
    (h : μ.Cut Δ j r) : DegreeFunctionLocallyComparable ν Δ μ.a j r := by
  intro x
  obtain ⟨V, a, hV, t, hx, ht, hv, hc⟩ := h x
  exact ⟨V, a, hV, t, hx, ht, hv, by rw [cstT_restrict_eq_cst]; exact hc⟩

omit [Trait O K] in
def UPr {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (r : μ'.B.M ⟶ μ.B.M) (P : ∀ ⦃T : SmallScheme₂⦄, (T ⟶ A.M) → Prop) : Prop :=
  ∀ (T : SmallScheme₂) (q : T ⟶ μ.B.M), Flat (q ≫ μ.B.f) → P (q ≫ μ.a) → ∃! q' : T ⟶ μ'.B.M, q' ≫ r = q

omit [Trait O K] in
theorem uPr_comp {A : IntegralModel₂ O K} {μ₂ μ₁ μ₀ : ModelModification Λ A} (o : μ₁.Over μ₀) (r : μ₂.B.M ⟶ μ₁.B.M)
    {P Q : ∀ ⦃T : SmallScheme₂⦄, (T ⟶ A.M) → Prop} (h₁ : UPr o.r P) (h₂ : UPr r Q) :
    UPr (r ≫ o.r) (fun _ q => P q ∧ Q q) := by
  intro T q hf hq
  obtain ⟨q₁, hq₁, hu₁⟩ := h₁ T q hf hq.1
  have e : q₁ ≫ μ₁.a = q ≫ μ₀.a := by rw [← o.w, ← Category.assoc, hq₁]
  have hf₁ : Flat (q₁ ≫ μ₁.B.f) := by
    rw [← μ₁.ov, ← Category.assoc, e, Category.assoc, μ₀.ov]; exact hf
  obtain ⟨q₂, hq₂, hu₂⟩ := h₂ T q₁ hf₁ (by rw [e]; exact hq.2)
  refine ⟨q₂, ?_, fun q' hq' => hu₂ q' (hu₁ _ ?_)⟩
  · show q₂ ≫ r ≫ o.r = q
    rw [← Category.assoc, hq₂, hq₁]
  · show (q' ≫ r) ≫ o.r = q
    rw [Category.assoc]; exact hq'

omit [Trait O K] in
theorem uPr_mono {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} {r : μ'.B.M ⟶ μ.B.M} {P Q : ∀ ⦃T : SmallScheme₂⦄, (T ⟶ A.M) → Prop}
    (h : UPr r P) (hQ : ∀ (T : SmallScheme₂) (q : T ⟶ A.M), Q q → P q) : UPr r Q :=
  fun T q hf hq => h T q hf (hQ T _ hq)

theorem lev (ν : TraitValuation O) {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J)
    (hB : ∀ (J' : Type) (Δ' : DegreeFunctions ν A J') (μ : ModelModification Λ A) (j : J') (r : ℚ), 0 ≤ r →
      ∃ (μ' : ModelModification Λ A) (o : μ'.Over μ), μ'.Cut Δ' j r ∧ Flat μ'.B.f ∧
        ∀ (T : SmallScheme₂) (q : T ⟶ μ.B.M), Flat (q ≫ μ.B.f) → DegreeFunctionLocallyComparable ν Δ' (q ≫ μ.a) j r → ∃! q' : T ⟶ μ'.B.M, q' ≫ o.r = q)
    (hC : ∀ (μ' μ : ModelModification Λ A) (o : μ'.Over μ), (∀ j r, μ.Cut Δ j r → μ'.Cut Δ j r) ∧
      ∀ (μ'' : ModelModification Λ A) (o' : μ''.Over μ'), ∃ o'' : μ''.Over μ, o''.r = o'.r ≫ o.r)
    (μ : ModelModification Λ A) (F : Finset J) (rr : J → ℚ) (hF : ∀ j ∈ F, 0 ≤ rr j) :
    ∃ (μ' : ModelModification Λ A) (o : μ'.Over μ), (∀ j ∈ F, μ'.Cut Δ j (rr j)) ∧ Flat μ'.B.f ∧
      UPr o.r (fun _ q => ∀ j ∈ F, DegreeFunctionLocallyComparable ν Δ q j (rr j)) := by
  classical
  revert hF
  refine Finset.induction_on F ?_ ?_
  · intro _
    obtain ⟨μ', o, -, hfl, hU⟩ := hB PUnit (dg1 ν A) μ PUnit.unit 0 le_rfl
    exact ⟨μ', o, fun j hj => absurd hj (Finset.notMem_empty j), hfl,
      fun T q hf _ => hU T q hf (divD_dg1_zero ν _)⟩
  · intro x F _ ih hF
    obtain ⟨μ₁, o₁, hc₁, -, hU₁⟩ := ih fun y hy => hF y (Finset.mem_insert_of_mem hy)
    obtain ⟨μ₂, o, hcut, hfl, hU⟩ := hB J Δ μ₁ x (rr x) (hF x (Finset.mem_insert_self _ _))
    obtain ⟨o₂, ho₂⟩ := (hC μ₁ μ o₁).2 μ₂ o
    refine ⟨μ₂, o₂, ?_, hfl, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hcut
      · exact (hC μ₂ μ₁ o).1 _ _ (hc₁ y hy)
    · rw [ho₂]
      refine uPr_mono (uPr_comp o₁ o.r hU₁ (Q := fun _ q => DegreeFunctionLocallyComparable ν Δ q x (rr x)) fun T q hf hq => hU T q hf hq) ?_
      intro T q h
      exact ⟨fun j hj => h j (Finset.mem_insert_of_mem hj), h x (Finset.mem_insert_self _ _)⟩

theorem exists_rep_degree_threshold (hL : LiftP O K) {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J}
    (hR : ∀ (μ : ModelModification Λ A) j r, μ.Cut Δ j r → ∃ T, μ.Rep T {y | (r : ℝ) < Δ.deg j y})
    (hd : ∀ j y, 0 ≤ Δ.deg j y) (μ : ModelModification Λ A) (d : J → ℚ) (c : ℚ) (S : Finset J)
    (hc : ∀ j ∈ S, 0 ≤ d j - c → μ.Cut Δ j (d j - c)) :
    ∃ T, μ.Rep T {y | ∀ j ∈ S, (d j : ℝ) - c < Δ.deg j y} := by
  classical
  revert hc
  refine Finset.induction_on S ?_ ?_
  · intro _
    exact ⟨μ.B.sp, μ.B.isClosed_sp₂, subset_rfl, fun y => iff_of_true (ModelValuativeCriterion.residuePoint_mem_specialFibre hL _) (by simp)⟩
  · intro x S _ ih hc
    obtain ⟨T, hT⟩ := ih fun j hj => hc j (Finset.mem_insert_of_mem hj)
    by_cases h0 : 0 ≤ d x - c
    · obtain ⟨T', hT'⟩ := hR μ x _ (hc x (Finset.mem_insert_self _ _) h0)
      refine ⟨T' ∩ T, hT'.1.inter hT.1, Set.inter_subset_left.trans hT'.2.1, fun y => ?_⟩
      rw [Set.mem_inter_iff, hT'.2.2, hT.2.2]
      simp only [Set.mem_ofPred_eq, Finset.forall_mem_insert, Rat.cast_sub]
    · refine ⟨T, hT.1, hT.2.1, fun y => ?_⟩
      rw [hT.2.2]
      simp only [Set.mem_ofPred_eq, Finset.forall_mem_insert]
      have h1 : (d x : ℝ) - c < 0 := by
        have : d x - c < 0 := lt_of_not_ge h0
        exact_mod_cast this
      exact ⟨fun h => ⟨lt_of_lt_of_le h1 (hd _ _), h⟩, fun h => h.2⟩

end ValuationLevelThreshold
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace SequenceSystemConstruction
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A : IntegralModel₂ O K} (nx : ∀ (_ : ℕ) (μ₀ : ModelModification Λ A), Σ μ' : ModelModification Λ A, μ'.Over μ₀)
  (hcomp : ∀ (μ'' μ' μ₀ : ModelModification Λ A) (o' : μ''.Over μ') (o : μ'.Over μ₀), ∃ o'' : μ''.Over μ₀, o''.r = o'.r ≫ o.r)
  (μ : ModelModification Λ A)

def sq : ℕ → ModelModification Λ A
  | 0 => (nx 0 μ).1
  | m + 1 => (nx (m + 1) (sq m)).1

def sp (m : ℕ) : (sq nx μ (m + 1)).Over (sq nx μ m) := (nx (m + 1) (sq nx μ m)).2

def os : ∀ m, (sq nx μ m).Over μ
  | 0 => (nx 0 μ).2
  | m + 1 => (hcomp _ _ _ (sp nx μ m) (os m)).choose

omit [Trait O K] in
theorem os_succ_r (m : ℕ) : (os nx hcomp μ (m + 1)).r = (sp nx μ m).r ≫ (os nx hcomp μ m).r :=
  (hcomp _ _ _ (sp nx μ m) (os nx hcomp μ m)).choose_spec

variable {ν : TraitValuation O} {J : Type} (Δ : DegreeFunctions ν A J) (S : Finset J) (d : J → ℚ) (cs : ℕ → ℚ)

theorem uPr_os_divD (hU : ∀ m μ₀, ValuationLevelThreshold.UPr (nx m μ₀).2.r
      (fun _ q => ∀ j ∈ S, 0 ≤ d j - cs m → DegreeFunctionLocallyComparable ν Δ q j (d j - cs m))) (m : ℕ) :
    ValuationLevelThreshold.UPr (os nx hcomp μ m).r
      (fun _ q => ∀ m' ≤ m, ∀ j ∈ S, 0 ≤ d j - cs m' → DegreeFunctionLocallyComparable ν Δ q j (d j - cs m')) := by
  induction m with
  | zero => exact ValuationLevelThreshold.uPr_mono (hU 0 μ) fun T q h => h 0 le_rfl
  | succ m ih =>
    rw [os_succ_r]
    refine ValuationLevelThreshold.uPr_mono (ValuationLevelThreshold.uPr_comp (os nx hcomp μ m) (sp nx μ m).r ih (hU (m + 1) (sq nx μ m))) ?_
    intro T q h
    exact ⟨fun m' hm' => h m' (Nat.le_succ_of_le hm'), h (m + 1) le_rfl⟩

omit [Trait O K] in
theorem ex_st (hid : ∀ μ₀ : ModelModification Λ A, ∃ o : μ₀.Over μ₀, o.r = 𝟙 _) (m m' : ℕ) (h : m ≤ m') :
    ∃ o : (sq nx μ m').Over (sq nx μ m), o.r ≫ (os nx hcomp μ m).r = (os nx hcomp μ m').r := by
  induction h with
  | refl =>
    obtain ⟨o, ho⟩ := hid (sq nx μ m)
    exact ⟨o, by rw [ho, Category.id_comp]⟩
  | step _ ih =>
    obtain ⟨o, ho⟩ := ih
    obtain ⟨o'', ho''⟩ := hcomp _ _ _ (sp nx μ _) o
    exact ⟨o'', by rw [ho'', Category.assoc, ho]; exact (os_succ_r nx hcomp μ _).symm⟩

def st (hid : ∀ μ₀ : ModelModification Λ A, ∃ o : μ₀.Over μ₀, o.r = 𝟙 _) (m m' : ℕ) (h : m ≤ m') :
    (sq nx μ m').Over (sq nx μ m) := (ex_st nx hcomp μ hid m m' h).choose

omit [Trait O K] in
theorem st_r (hid : ∀ μ₀ : ModelModification Λ A, ∃ o : μ₀.Over μ₀, o.r = 𝟙 _) (m m' : ℕ) (h : m ≤ m') :
    (st nx hcomp μ hid m m' h).r ≫ (os nx hcomp μ m).r = (os nx hcomp μ m').r :=
  (ex_st nx hcomp μ hid m m' h).choose_spec

omit [Trait O K] in
theorem cut_sq (hcut : ∀ m μ₀, ∀ j ∈ S, 0 ≤ d j - cs m → (nx m μ₀).1.Cut Δ j (d j - cs m)) (m : ℕ) :
    ∀ j ∈ S, 0 ≤ d j - cs m → (sq nx μ m).Cut Δ j (d j - cs m) := by
  cases m <;> exact hcut _ _

omit [Trait O K] in
theorem flat_sq (hfl : ∀ m μ₀, Flat (nx m μ₀).1.B.f) (m : ℕ) : Flat (sq nx μ m).B.f := by
  cases m <;> exact hfl _ _

theorem st_comp (hid : ∀ μ₀ : ModelModification Λ A, ∃ o : μ₀.Over μ₀, o.r = 𝟙 _)
    (hpull : ∀ (μ' μ₀ : ModelModification Λ A) (_ : μ'.Over μ₀) j r, μ₀.Cut Δ j r → μ'.Cut Δ j r)
    (hcut : ∀ m μ₀, ∀ j ∈ S, 0 ≤ d j - cs m → (nx m μ₀).1.Cut Δ j (d j - cs m))
    (hfl : ∀ m μ₀, Flat (nx m μ₀).1.B.f)
    (hU : ∀ m μ₀, ValuationLevelThreshold.UPr (nx m μ₀).2.r
      (fun _ q => ∀ j ∈ S, 0 ≤ d j - cs m → DegreeFunctionLocallyComparable ν Δ q j (d j - cs m)))
    (m m' m'' : ℕ) (h : m ≤ m') (h' : m' ≤ m'') :
    (st nx hcomp μ hid m' m'' h').r ≫ (st nx hcomp μ hid m m' h).r = (st nx hcomp μ hid m m'' (h.trans h')).r := by
  have hf : Flat ((os nx hcomp μ m'').r ≫ μ.B.f) := by
    rw [← μ.ov, ← Category.assoc, (os nx hcomp μ m'').w, (sq nx μ m'').ov]
    exact flat_sq nx μ hfl m''
  have hD : ∀ m₁ ≤ m, ∀ j ∈ S, 0 ≤ d j - cs m₁ → DegreeFunctionLocallyComparable ν Δ ((os nx hcomp μ m'').r ≫ μ.a) j (d j - cs m₁) := by
    intro m₁ hm₁ j hj h0
    rw [(os nx hcomp μ m'').w]
    exact ValuationLevelThreshold.divD_of_cut ν _ j _ (hpull _ _ (st nx hcomp μ hid m₁ m'' (hm₁.trans (h.trans h'))) _ _
      (cut_sq nx μ Δ S d cs hcut m₁ j hj h0))
  have hu := uPr_os_divD nx hcomp μ Δ S d cs hU m _ (os nx hcomp μ m'').r hf hD
  refine hu.unique ?_ (st_r nx hcomp μ hid m m'' _)
  rw [Category.assoc, st_r, st_r]

def mk (hid : ∀ μ₀ : ModelModification Λ A, ∃ o : μ₀.Over μ₀, o.r = 𝟙 _)
    (hpull : ∀ (μ' μ₀ : ModelModification Λ A) (_ : μ'.Over μ₀) j r, μ₀.Cut Δ j r → μ'.Cut Δ j r)
    (hcut : ∀ m μ₀, ∀ j ∈ S, 0 ≤ d j - cs m → (nx m μ₀).1.Cut Δ j (d j - cs m))
    (hfl : ∀ m μ₀, Flat (nx m μ₀).1.B.f)
    (hU : ∀ m μ₀, ValuationLevelThreshold.UPr (nx m μ₀).2.r
      (fun _ q => ∀ j ∈ S, 0 ≤ d j - cs m → DegreeFunctionLocallyComparable ν Δ q j (d j - cs m)))
    (hrep : ∀ (μ₀ : ModelModification Λ A) m, (∀ j ∈ S, 0 ≤ d j - cs m → μ₀.Cut Δ j (d j - cs m)) →
      ∃ T, μ₀.Rep T {y | ∀ j ∈ S, (d j : ℝ) - cs m < Δ.deg j y})
    (hpos : ∀ m, 0 < cs m) (hanti : Antitone cs) (hlim : ∀ ε : ℚ, 0 < ε → ∃ m, cs m < ε) : ModificationTower ν Δ S d μ where
  μs := sq nx μ
  os := os nx hcomp μ
  st := st nx hcomp μ hid
  st_r := st_r nx hcomp μ hid
  st_comp := st_comp nx hcomp μ Δ S d cs hid hpull hcut hfl hU
  cs := cs
  pos := hpos
  anti := hanti
  lim := hlim
  Ts m := (hrep (sq nx μ m) m (cut_sq nx μ Δ S d cs hcut m)).choose
  rep m := (hrep (sq nx μ m) m (cut_sq nx μ Δ S d cs hcut m)).choose_spec
  flat := flat_sq nx μ hfl
  cut := cut_sq nx μ Δ S d cs hcut
  univ m T q hf hD := uPr_os_divD nx hcomp μ Δ S d cs hU m T q hf hD

end SequenceSystemConstruction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace AntitoneCutLimit

theorem cs_anti (c : ℚ) (hc : 0 < c) : Antitone fun m : ℕ => c / (m + 1) := by
  intro a b h
  dsimp only
  have ha : (0 : ℚ) < a + 1 := by positivity
  have hab : (a : ℚ) + 1 ≤ b + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  exact div_le_div_of_nonneg_left hc.le ha hab

theorem cs_lim (c : ℚ) (ε : ℚ) (hε : 0 < ε) : ∃ m : ℕ, c / (m + 1) < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (c / ε)
  refine ⟨m, ?_⟩
  have h1 : (0 : ℚ) < m + 1 := by positivity
  rw [div_lt_iff₀ h1]
  rw [div_lt_iff₀ hε] at hm
  nlinarith

end AntitoneCutLimit

variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem twEx_of (hB : BlowupModificationExistsUniversal Λ l) (hO : ModificationOverProperties Λ l) : TwEx Λ l := by
  intro O K _ _ _ _ _ hl hL ν A J Δ S d μ _ c hc
  obtain ⟨h1, h2, h3, -, h5, -⟩ := hO O K hl hL ν A J Δ
  classical
  have hC : ∀ (μ' μ : ModelModification Λ A) (o : μ'.Over μ), (∀ j r, μ.Cut Δ j r → μ'.Cut Δ j r) ∧
      ∀ (μ'' : ModelModification Λ A) (o' : μ''.Over μ'), ∃ o'' : μ''.Over μ, o''.r = o'.r ≫ o.r := fun μ' μ o =>
    ⟨(h1 μ' μ o).2.2.1, fun μ'' o' => by
      obtain ⟨o'', e, -⟩ := (h1 μ' μ o).2.2.2.2.1 μ'' o'
      exact ⟨o'', e⟩⟩
  let cs : ℕ → ℚ := fun m => c / (m + 1)
  have hstep : ∀ (m : ℕ) (μ₀ : ModelModification Λ A), ∃ (μ' : ModelModification Λ A) (o : μ'.Over μ₀),
      (∀ j ∈ S.filter (fun j => 0 ≤ d j - cs m), μ'.Cut Δ j (d j - cs m)) ∧ Flat μ'.B.f ∧
      ValuationLevelThreshold.UPr o.r (fun _ q => ∀ j ∈ S.filter (fun j => 0 ≤ d j - cs m), DegreeFunctionLocallyComparable ν Δ q j (d j - cs m)) :=
    fun m μ₀ => ValuationLevelThreshold.lev ν Δ (fun J' Δ' μ j r hr => hB O K hl hL ν A J' Δ' μ j r hr) hC μ₀ _ _
      fun j hj => (Finset.mem_filter.1 hj).2
  let nx : ∀ (_ : ℕ) (μ₀ : ModelModification Λ A), Σ μ' : ModelModification Λ A, μ'.Over μ₀ :=
    fun m μ₀ => ⟨(hstep m μ₀).choose, (hstep m μ₀).choose_spec.choose⟩
  have hcut : ∀ m μ₀, ∀ j ∈ S, 0 ≤ d j - cs m → (nx m μ₀).1.Cut Δ j (d j - cs m) :=
    fun m μ₀ j hj h0 => (hstep m μ₀).choose_spec.choose_spec.1 j (Finset.mem_filter.2 ⟨hj, h0⟩)
  have hfl : ∀ m μ₀, Flat (nx m μ₀).1.B.f := fun m μ₀ => (hstep m μ₀).choose_spec.choose_spec.2.1
  have hU : ∀ m μ₀, ValuationLevelThreshold.UPr (nx m μ₀).2.r
      (fun _ q => ∀ j ∈ S, 0 ≤ d j - cs m → DegreeFunctionLocallyComparable ν Δ q j (d j - cs m)) := fun m μ₀ =>
    ValuationLevelThreshold.uPr_mono (hstep m μ₀).choose_spec.choose_spec.2.2 fun T q h j hj =>
      h j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2
  have hid : ∀ μ₀ : ModelModification Λ A, ∃ o : μ₀.Over μ₀, o.r = 𝟙 _ := fun μ₀ => by
    obtain ⟨o, e, -⟩ := h3 μ₀
    exact ⟨o, e⟩
  have hrep : ∀ (μ₀ : ModelModification Λ A) m, (∀ j ∈ S, 0 ≤ d j - cs m → μ₀.Cut Δ j (d j - cs m)) →
      ∃ T, μ₀.Rep T {y | ∀ j ∈ S, (d j : ℝ) - cs m < Δ.deg j y} := fun μ₀ m h =>
    ValuationLevelThreshold.exists_rep_degree_threshold hL (fun μ j r hc => (h2 μ j r hc).1) h5 μ₀ d (cs m) S h
  have hpos : ∀ m, 0 < cs m := fun m => div_pos hc (by positivity)
  refine ⟨SequenceSystemConstruction.mk nx (fun μ'' μ' μ₀ o' o => (hC μ' μ₀ o).2 μ'' o') μ Δ S d cs hid
    (fun μ' μ₀ o => (hC μ' μ₀ o).1) hcut hfl hU hrep hpos (AntitoneCutLimit.cs_anti c hc) (AntitoneCutLimit.cs_lim c), ?_⟩
  show c / ((0 : ℕ) + 1 : ℚ) ≤ c
  simp

end NearbyCycles
end
end
