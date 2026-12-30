import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.PairingsBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.Defs
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Specialisation.NoetherianDirectedImages
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.QuasiFiniteGenericSplitting
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace BasicOpenConeLocality
variable {Λ : Type} [Field Λ]
theorem push_into {G W X : SmallScheme₂} (g₀ : G ⟶ W) (kX : W ⟶ X) {K : D Λ G} {B : D Λ X} (φ : DerivedArrowOver (g₀ ≫ kX) 0 K B)
    (hφ : φ.IsPush) (hK : Bdd K) : ∃ (Q : D Λ W) (ψ : DerivedArrowOver kX 0 Q B), ψ.IsPush ∧ Bdd Q := by
  obtain ⟨Q₀, e', he'⟩ := NearbyPushforwardPairingOver.push_ex g₀ hK
  obtain ⟨L₂, ψ₂, hψ₂⟩ := NearbyPushforwardPairingOver.push_ex kX (he'.bdd hK)
  obtain ⟨c, hc⟩ := (hφ 0 0 (add_zero 0) L₂).2 (e'.comp ψ₂ (g₀ ≫ kX) 0)
  simp only at hc
  have hcp : c.IsPush := DerivedArrowOver.IsPush.of_comp _ _ (hc ▸ DerivedArrowOver.IsPush.comp he' hψ₂ rfl (add_zero 0)) hφ
  obtain ⟨d, hd⟩ := (hcp 0 0 (add_zero 0) B).2 (DerivedArrowOver.id B)
  simp only at hd
  have hdp : d.IsPush :=
    DerivedArrowOver.IsPush.of_comp _ _ (hd ▸ (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.id_isCartesianOfDegree B)) hcp
  exact ⟨Q₀, ψ₂.comp d kX 0, DerivedArrowOver.IsPush.comp hψ₂ hdp (Category.comp_id kX) (add_zero 0), he'.bdd hK⟩
theorem cone_local {W X : SmallScheme₂} (kX : W ⟶ X) [IsOpenImmersion kX] {V B C : D Λ X} (R : Tri V B C) {QV QB : D Λ W}
    (ψV : DerivedArrowOver kX 0 QV V) (hV : ψV.IsPush) (hQV : Bdd QV) (ψB : DerivedArrowOver kX 0 QB B) (hB : ψB.IsPush) (hQB : Bdd QB) :
    (DerivedArrowOver.cartesianArrow kX C).IsPush := by
  obtain ⟨T, hA⟩ := Tri.exists_pull (T' := R) kX (DerivedArrowOver.cartesianArrow kX V) (DerivedArrowOver.cartesianArrow kX B) (DerivedArrowOver.cartesianArrow kX C) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  exact hA.push₃ (LiftOfLocalLift.isPush_cartesianArrow_of_isPush kX hV hQV) (LiftOfLocalLift.isPush_cartesianArrow_of_isPush kX hB hQB)
theorem res_local {S X W U : SmallScheme₂} (i : S ⟶ X) [IsClosedImmersion i] (kX : W ⟶ X) (kS : U ⟶ S) (i' : U ⟶ W)
    (sq : IsPullback kS i' i kX) {C : D Λ X} (hC : VanOn C (Set.range i)ᶜ) (hCb : Bdd C)
    (hloc : (DerivedArrowOver.cartesianArrow kX C).IsPush) : (DerivedArrowOver.cartesianArrow kS ((derivedEtalePullback Λ i).obj C)).IsPush := by
  have hχ : (DerivedArrowOver.cartesianArrow i C).IsPush := (DerivedArrowOver.cart_isCartesianOfDegree i C).isPush_closed hC
  obtain ⟨φ', hBC⟩ := exists_isBC sq (DerivedArrowOver.cartesianArrow i C) (DerivedArrowOver.cartesianArrow kS ((derivedEtalePullback Λ i).obj C)) (DerivedArrowOver.cartesianArrow kX C)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ' : φ'.IsPush := baseChangeAlong_integral i kX φ' (DerivedArrowOver.cartesianArrow i C) _ _ hBC ((DerivedArrowOver.cart_isCartesianOfDegree i C).bdd hCb) hχ
  have h1 := DerivedArrowOver.IsPush.comp hφ' hloc sq.w.symm (add_zero 0)
  rw [hBC.w] at h1
  exact LiftOfLocalLift.push_cancel kS i _ (DerivedArrowOver.cartesianArrow i C) hχ h1
end BasicOpenConeLocality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace CanonicalArrowCartesianCriterion
variable {Λ : Type} [Field Λ]

def IsCanonicalOverComp {G' G W S : SmallScheme₂} {ν : G' ⟶ G} {g : G ⟶ W} {e : G' ⟶ W} {s : S ⟶ W} {B' : D Λ G'} {B : D Λ G}
    (x' : NearbyCyclesData e s B') (x : NearbyCyclesData g s B) (a : DerivedArrowOver ν 0 B' B) (h : ν ≫ g = e) (κ : DerivedArrowOver (𝟙 S) 0 x'.B₀ x.B₀) : Prop :=
  ∃ κ₁ : DerivedArrowOver (𝟙 W) 0 x'.B₁ x.B₁, x'.φ.comp κ₁ e 0 (by simp) = a.comp x.φ e 0 h ∧
    κ.comp x.χ s 0 (by simp) = x'.χ.comp κ₁ s 0 (by simp)

theorem can_iff {G' G W S : SmallScheme₂} {ν : G' ⟶ G} {g : G ⟶ W} {s : S ⟶ W} {B' : D Λ G'} {B : D Λ G}
    (x' : NearbyCyclesData (ν ≫ g) s B') (x : NearbyCyclesData g s B) (a : DerivedArrowOver ν 0 B' B) (κ) :
    NearbyCyclesData.Can Λ x' x a κ ↔ IsCanonicalOverComp x' x a rfl κ := Iff.rfl

section
variable {G' G W S : SmallScheme₂} {ν : G' ⟶ G} {g : G ⟶ W} {e : G' ⟶ W} {s : S ⟶ W} {B' : D Λ G'} {B : D Λ G}
  (x' : NearbyCyclesData e s B') (x : NearbyCyclesData g s B) (a : DerivedArrowOver ν 0 B' B) (h : ν ≫ g = e)

theorem exists_can : ∃ κ, IsCanonicalOverComp x' x a h κ := by
  obtain ⟨κ₁, h₁⟩ := (x'.hφ.bij (𝟙 W) e (by simp) 0 0 (by simp) x.B₁).2 (a.comp x.φ e 0 h)
  obtain ⟨κ, hκ⟩ := (x.hχ.bij (𝟙 S) s (by simp) 0 0 (by simp) x'.B₀).2 (x'.χ.comp κ₁ s 0 (by simp))
  exact ⟨κ, κ₁, h₁, hκ⟩

theorem can_unique {κ κ' : DerivedArrowOver (𝟙 S) 0 x'.B₀ x.B₀} (h₁ : IsCanonicalOverComp x' x a h κ) (h₂ : IsCanonicalOverComp x' x a h κ') :
    κ = κ' := by
  obtain ⟨μ, hμ, hμ'⟩ := h₁
  obtain ⟨μ', hν, hν'⟩ := h₂
  have : μ = μ' := (x'.hφ.bij (𝟙 W) e (by simp) 0 0 (by simp) x.B₁).1 (hμ.trans hν.symm)
  subst this
  exact (x.hχ.bij (𝟙 S) s (by simp) 0 0 (by simp) x'.B₀).1 (hμ'.trans hν'.symm)
end

theorem can_comp {G'' G' G W S : SmallScheme₂} {ν₁ : G'' ⟶ G'} {ν₂ : G' ⟶ G} {ν : G'' ⟶ G} {g : G ⟶ W}
    {e' : G' ⟶ W} {e'' : G'' ⟶ W} {s : S ⟶ W} {B'' : D Λ G''} {B' : D Λ G'} {B : D Λ G}
    {x'' : NearbyCyclesData e'' s B''} {x' : NearbyCyclesData e' s B'} {x : NearbyCyclesData g s B} {a₁ : DerivedArrowOver ν₁ 0 B'' B'} {a₂ : DerivedArrowOver ν₂ 0 B' B}
    {h₁ : ν₁ ≫ e' = e''} {h₂ : ν₂ ≫ g = e'} (hν : ν₁ ≫ ν₂ = ν) {κ₁ κ₂}
    (c₁ : IsCanonicalOverComp x'' x' a₁ h₁ κ₁) (c₂ : IsCanonicalOverComp x' x a₂ h₂ κ₂) :
    IsCanonicalOverComp x'' x (a₁.comp a₂ ν 0 hν) (by rw [← hν, Category.assoc, h₂, h₁]) (κ₁.comp κ₂ (𝟙 S) 0) := by
  obtain ⟨μ₁, p₁, q₁⟩ := c₁
  obtain ⟨μ₂, p₂, q₂⟩ := c₂
  refine ⟨μ₁.comp μ₂ (𝟙 W) 0, ?_, ?_⟩
  · rw [← DerivedArrowOver.comp_assoc x''.φ μ₁ μ₂ (ef := e'') (fg := 𝟙 W) (efg := e'') (a := 0) (b := 0) (c := 0)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), p₁,
      DerivedArrowOver.comp_assoc a₁ x'.φ μ₂ (ef := e'') (fg := e') (efg := e'') (a := 0) (b := 0) (c := 0)
      h₁ (by simp) (by simp) (by simp) (by simp) (by simp), p₂,
      ← DerivedArrowOver.comp_assoc a₁ a₂ x.φ (ef := ν) (fg := e') (efg := e'') (a := 0) (b := 0) (c := 0)
      hν h₂ (by rw [← hν, Category.assoc, h₂, h₁]) (by simp) (by simp) (by simp)]
  · rw [DerivedArrowOver.comp_assoc κ₁ κ₂ x.χ (ef := 𝟙 S) (fg := s) (efg := s) (a := 0) (b := 0) (c := 0)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), q₂,
      ← DerivedArrowOver.comp_assoc κ₁ x'.χ μ₂ (ef := s) (fg := s) (efg := s) (a := 0) (b := 0) (c := 0)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), q₁,
      DerivedArrowOver.comp_assoc x''.χ μ₁ μ₂ (ef := s) (fg := 𝟙 W) (efg := s) (a := 0) (b := 0) (c := 0)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]

theorem isCartesian_of_canG_id {G' W S : SmallScheme₂} {g e : G' ⟶ W} {s : S ⟶ W} {B' B : D Λ G'} (x' : NearbyCyclesData e s B')
    (x : NearbyCyclesData g s B) (a : DerivedArrowOver (𝟙 G') 0 B' B) (h : 𝟙 G' ≫ g = e) (ha : a.IsCartesianOfDegree) {κ}
    (c : IsCanonicalOverComp x' x a h κ) : κ.IsCartesianOfDegree := by
  obtain ⟨μ, p, q⟩ := c
  have hp : (a.comp x.φ e 0 h).IsPush := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree a).2 ha).comp x.hφ _ _
  rw [← p] at hp
  have hμ : μ.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree μ).1 (DerivedArrowOver.IsPush.of_comp _ _ hp x'.hφ)
  have : (κ.comp x.χ s 0 (by simp)).IsCartesianOfDegree := by rw [q]; exact x'.hχ.comp hμ _ _
  exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ this x.hχ

theorem nonempty_nearbyCyclesData_of_boundedBelow {G W S : SmallScheme₂} (g : G ⟶ W) (s : S ⟶ W) (B : D Λ G) (hB : Bdd B) :
    Nonempty (NearbyCyclesData g s B) := by
  obtain ⟨n, hn⟩ := hB
  obtain ⟨L, φ, -, hφ⟩ := DerivedArrowOver.exists_push g B n
  exact ⟨⟨L, φ, hφ, _, DerivedArrowOver.cartesianArrow s L, DerivedArrowOver.cart_isCartesianOfDegree s L⟩⟩

def hsm {S : SmallScheme₂} {K L : D Λ S} (κ : DerivedArrowOver (𝟙 S) 0 K L) (m : ℤ) : hs L m ⟶ hs K m :=
  (DerivedCategory.homologyFunctor (Sh Λ S) m).map ((DerivedArrowOver.ofD₀_bij K L).2 κ).choose

theorem homologySheafMap_ofDerivedHom {S : SmallScheme₂} {K L : D Λ S} (t : L ⟶ K) (m : ℤ) :
    hsm (DerivedArrowOver.ofD₀ t) m = (DerivedCategory.homologyFunctor (Sh Λ S) m).map t := by
  unfold hsm
  rw [(DerivedArrowOver.ofD₀_bij K L).1 ((DerivedArrowOver.ofD₀_bij K L).2 (DerivedArrowOver.ofD₀ t)).choose_spec]

theorem homologySheafMap_comp {S : SmallScheme₂} {K L M : D Λ S} (κ : DerivedArrowOver (𝟙 S) 0 K L) (κ' : DerivedArrowOver (𝟙 S) 0 L M) (m : ℤ) :
    hsm (κ.comp κ' (𝟙 S) 0) m = hsm κ' m ≫ hsm κ m := by
  obtain ⟨t, rfl⟩ := (DerivedArrowOver.ofD₀_bij K L).2 κ
  obtain ⟨t', rfl⟩ := (DerivedArrowOver.ofD₀_bij L M).2 κ'
  rw [DerivedArrowOver.ofD₀_comp, homologySheafMap_ofDerivedHom, homologySheafMap_ofDerivedHom, homologySheafMap_ofDerivedHom, Functor.map_comp]

theorem isCartesian_of_isIso_homologySheafMap {S : SmallScheme₂} {K L : D Λ S} (κ : DerivedArrowOver (𝟙 S) 0 K L) (h : ∀ m, IsIso (hsm κ m)) :
    κ.IsCartesianOfDegree := by
  obtain ⟨t, rfl⟩ := (DerivedArrowOver.ofD₀_bij K L).2 κ
  rw [DerivedArrowOver.ofD₀_isCartesianOfDegree, DerivedCategory.isIso_iff]
  intro m
  rw [← homologySheafMap_ofDerivedHom]
  exact h m

end CanonicalArrowCartesianCriterion
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
open NearbyCycles.CanonicalArrowCartesianCriterion
noncomputable section
namespace NearbyCycles
namespace TowerProjectionNaturality
variable {Λ : Type} [Field Λ] {l : ℕ}

theorem wj {G' G : SmallScheme₂} {ν : G' ⟶ G} (τ : Tow l ν) (j : τ.I) : (τ.π.app j).left ≫ (τ.F.obj j).hom = ν :=
  Over.w (τ.π.app j)

theorem tower_projection_comp {G' G W : SmallScheme₂} {ν : G' ⟶ G} (τ : Tow l ν) (g : G ⟶ W) (j : τ.I) :
    (τ.π.app j).left ≫ (τ.F.obj j).hom ≫ g = ν ≫ g := by
  rw [← Category.assoc, wj]

theorem tower_projection_naturality {G' G : SmallScheme₂} {ν : G' ⟶ G} (τ : Tow l ν) {j k : τ.I} (f : j ⟶ k) :
    (τ.π.app j).left ≫ (τ.F.map f).left = (τ.π.app k).left := by
  have := congrArg CommaMorphism.left (τ.π.naturality f)
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Over.comp_left] at this
  exact this.symm

end TowerProjectionNaturality

variable (Λ : Type) [Field Λ] (l : ℕ)

def TwFam {G' G W S : SmallScheme₂} {ν : G' ⟶ G} {g : G ⟶ W} {s : S ⟶ W} (τ : Tow l ν) {B' : D Λ G'} {B : D Λ G}
    (a : DerivedArrowOver ν 0 B' B) (x' : NearbyCyclesData (ν ≫ g) s B')
    (x : ∀ j, NearbyCyclesData ((τ.F.obj j).hom ≫ g) s ((derivedEtalePullback Λ (τ.F.obj j).hom).obj B))
    (κ : ∀ j, DerivedArrowOver (𝟙 S) 0 x'.B₀ (x j).B₀) : Prop :=
  ∀ j, ∃ a' : DerivedArrowOver (τ.π.app j).left 0 B' ((derivedEtalePullback Λ (τ.F.obj j).hom).obj B),
    a'.comp (DerivedArrowOver.cartesianArrow _ B) ν 0 (TowerProjectionNaturality.wj τ j) = a ∧ IsCanonicalOverComp x' (x j) a' (TowerProjectionNaturality.tower_projection_comp τ g j) (κ j)

def TwMono : Prop := ∀ ⦃G' G W S : SmallScheme₂⦄ [IsQuasiCompactSeparated G] [IsQuasiCompactSeparated W] [IsQuasiCompactSeparated S] [IsNoetherian S] (ν : G' ⟶ G) (g : G ⟶ W)
  (s : S ⟶ W) (τ : Tow l ν) ⦃B' : D Λ G'⦄ ⦃B : D Λ G⦄ (a : DerivedArrowOver ν 0 B' B), a.IsCartesianOfDegree → Bdd B →
  ∀ (x' : NearbyCyclesData (ν ≫ g) s B') x κ, TwFam Λ l τ a x' x κ → ∀ j m, Mono (hsm (κ j) m)

def TwCov : Prop := ∀ ⦃G' G W S : SmallScheme₂⦄ [IsQuasiCompactSeparated G] [IsQuasiCompactSeparated W] [IsQuasiCompactSeparated S] [IsNoetherian S] (ν : G' ⟶ G) (g : G ⟶ W)
  (s : S ⟶ W) (τ : Tow l ν) ⦃B' : D Λ G'⦄ ⦃B : D Λ G⦄ (a : DerivedArrowOver ν 0 B' B), a.IsCartesianOfDegree → Bdd B →
  ∀ (x' : NearbyCyclesData (ν ≫ g) s B') x κ, TwFam Λ l τ a x' x κ → ∀ (m : ℤ) (Q : Subobject (hs x'.B₀ m)),
    (∀ j, imageSubobject (hsm (κ j) m) ≤ Q) → Q = ⊤


namespace TowerProjectionNaturality
open NearbyCycles.NoetherianDirectedImages

theorem constructibleLimitFiniteLevel_of_mono_of_cover (hM : TwMono Λ l) (hC : TwCov Λ l) : ConstructibleLimitFiniteLevel Λ l := by
  intro G' G W S _ _ _ _ ν g s τ B' B a ha hB x' hx'
  have hBj : ∀ j, Bdd ((derivedEtalePullback Λ (τ.F.obj j).hom).obj B) := fun j => (DerivedArrowOver.cart_isCartesianOfDegree _ B).bdd hB
  obtain ⟨x⟩ : Nonempty (∀ j, NearbyCyclesData ((τ.F.obj j).hom ≫ g) s ((derivedEtalePullback Λ (τ.F.obj j).hom).obj B)) :=
    ⟨fun j => (nonempty_nearbyCyclesData_of_boundedBelow _ s _ (hBj j)).some⟩
  have ea : ∀ j, ∃ a' : DerivedArrowOver (τ.π.app j).left 0 B' ((derivedEtalePullback Λ (τ.F.obj j).hom).obj B),
      a'.comp (DerivedArrowOver.cartesianArrow _ B) ν 0 (wj τ j) = a := fun j =>
    ((DerivedArrowOver.cart_isCartesianOfDegree _ B).bij (τ.π.app j).left ν (wj τ j) 0 0 (by simp) B').2 a
  choose a' ha' using ea
  have ek : ∀ j, ∃ κ, IsCanonicalOverComp x' (x j) (a' j) (tower_projection_comp τ g j) κ := fun j => exists_can _ _ _ _
  choose κ hκ using ek
  have fam : TwFam Λ l τ a x' x κ := fun j => ⟨a' j, ha' j, hκ j⟩
  have ha'c : ∀ j, (a' j).IsCartesianOfDegree := fun j =>
    DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [ha' j]; exact ha) (DerivedArrowOver.cart_isCartesianOfDegree _ B)
  have dir : ∀ (m : ℤ) {j k : τ.I} (f : j ⟶ k),
      imageSubobject (hsm (κ k) m) ≤ imageSubobject (hsm (κ j) m) := by
    intro m j k f
    have hw : (τ.F.map f).left ≫ (τ.F.obj k).hom = (τ.F.obj j).hom := Over.w (τ.F.map f)
    obtain ⟨t, ht⟩ := exists_can (x j) (x k)
      (DerivedArrowOver.tr B (τ.F.map f).left (τ.F.obj k).hom (τ.F.obj j).hom hw) (by rw [← Category.assoc, hw])
    have c := can_comp (tower_projection_naturality τ f) (hκ j) ht
    have e : (a' j).comp (DerivedArrowOver.tr B (τ.F.map f).left (τ.F.obj k).hom (τ.F.obj j).hom hw)
        (τ.π.app k).left 0 (tower_projection_naturality τ f) = a' k := by
      apply ((DerivedArrowOver.cart_isCartesianOfDegree _ B).bij (τ.π.app k).left ν (wj τ k) 0 0 (by simp) B').1
      beta_reduce
      rw [ha' k, DerivedArrowOver.comp_assoc (a' j) _ (DerivedArrowOver.cartesianArrow _ B) (ef := (τ.π.app k).left) (fg := (τ.F.obj j).hom)
        (efg := ν) (a := 0) (b := 0) (c := 0) (tower_projection_naturality τ f) hw (wj τ k) (by simp) (by simp) (by simp),
        DerivedArrowOver.tr_comp_cart_eq_cart, ha' j]
    rw [e] at c
    rw [can_unique _ _ _ _ (hκ k) c, homologySheafMap_comp]
    exact imageSubobject_comp_le _ _
  obtain ⟨lo, hi, hge, hle⟩ := hx'.1
  have hnoe : ∀ m, IsNoetherianObject (hs x'.B₀ m) := fun m => (EtaleDuality.noe Λ (hs x'.B₀ m)).1 (hx'.2 m)
  obtain ⟨i, hi'⟩ := core_fin (Finset.Icc lo hi) (fun m j => Epi (hsm (κ j) m)) (fun m _ => by
    have := hnoe m
    exact core (fun j => hs (x j).B₀ m) (fun j => hsm (κ j) m) (dir m) (hC ν g s τ a ha hB x' x κ fam m))
  refine ⟨i, fun j f x₀ x'' a'' κ₀ ha'' hc => ?_⟩
  have hiso : (κ j).IsCartesianOfDegree := by
    apply isCartesian_of_isIso_homologySheafMap
    intro m
    have := hM ν g s τ a ha hB x' x κ fam j m
    have : Epi (hsm (κ j) m) := by
      by_cases hm : m ∈ Finset.Icc lo hi
      · exact hi' j f m hm
      · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
        rcases hm with hm | hm
        · exact (DerivedCategory.isZero_of_isGE x'.B₀ lo m hm).epi _
        · exact (DerivedCategory.isZero_of_isLE x'.B₀ hi m hm).epi _
    exact isIso_of_mono_of_epi _
  obtain ⟨α, hα⟩ := ((ha'c j).bij (𝟙 G') (τ.π.app j).left (by simp) 0 0 (by simp) B').2 a''
  beta_reduce at hα
  have hαc : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hα]; exact ha'') (ha'c j)
  obtain ⟨ρ, hρ⟩ := exists_can x'' x' α (by rw [tower_projection_comp τ g j]; exact Category.id_comp _)
  obtain ⟨ι, hι⟩ := exists_can (x j) x₀ (DerivedArrowOver.id _) (by rw [Category.id_comp])
  have c1 := can_comp (by simp : 𝟙 G' ≫ (τ.π.app j).left = (τ.π.app j).left) hρ (hκ j)
  have c2 := can_comp (by simp : (τ.π.app j).left ≫ 𝟙 _ = (τ.π.app j).left) c1 hι
  rw [DerivedArrowOver.comp_id, hα] at c2
  rw [can_unique _ _ _ _ ((can_iff _ _ _ _).1 hc) c2]
  exact ((isCartesian_of_canG_id _ _ _ _ hαc hρ).comp hiso (by simp) (by simp)).comp
    (isCartesian_of_canG_id _ _ _ _ (DerivedArrowOver.id_isCartesianOfDegree _) hι) (by simp) (by simp)

end TowerProjectionNaturality

theorem constructibleLimitFiniteLevel_of_cohomologySheaves (hM : TwMono Λ l) (hC : TwCov Λ l) : ConstructibleLimitFiniteLevel Λ l := TowerProjectionNaturality.constructibleLimitFiniteLevel_of_mono_of_cover Λ l hM hC

end NearbyCycles
end
end
