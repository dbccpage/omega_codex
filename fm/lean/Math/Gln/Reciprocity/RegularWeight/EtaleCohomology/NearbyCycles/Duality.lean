import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.QuasiFiniteGenericSplitting
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.DualityCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedTensorProduct.TotalComplexUnit
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceFormula
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.PairingsBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.ProjectiveSpaceCharts
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.UniversalHomeomorphism
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.Constructibility
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.PairingPullback
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ComparisonArrowLimits
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace ConstructibleRetract
variable {Λ : Type} [Field Λ] {S : SmallScheme₂}

theorem exists_retraction_of_arrow_retraction {K L : D Λ S} (κ : DerivedArrowOver (𝟙 S) 0 L K) (r : DerivedArrowOver (𝟙 S) 0 K L)
    (h : r.comp κ (𝟙 S) 0 = DerivedArrowOver.id K) : ∃ (k : K ⟶ L) (r' : L ⟶ K), k ≫ r' = 𝟙 K := by
  obtain ⟨k, rfl⟩ := (DerivedArrowOver.ofD₀_bij L K).2 κ
  obtain ⟨r', rfl⟩ := (DerivedArrowOver.ofD₀_bij K L).2 r
  refine ⟨k, r', (DerivedArrowOver.ofD₀_bij K K).1 ?_⟩
  rw [← DerivedArrowOver.ofD₀_comp]
  exact h

theorem constructible_of_retract {K L : D Λ S} (k : K ⟶ L) (r : L ⟶ K) (h : k ≫ r = 𝟙 K) (hL : IsConstructibleComplex L) :
    IsConstructibleComplex K := by
  obtain ⟨⟨a, b, ha, hb⟩, hc⟩ := hL
  have fk : ∀ n, (DerivedCategory.homologyFunctor (Sh Λ S) n).map k ≫
      (DerivedCategory.homologyFunctor (Sh Λ S) n).map r = 𝟙 _ := fun n => by
    rw [← Functor.map_comp, h]; exact CategoryTheory.Functor.map_id _ _
  have z : ∀ i, IsZero ((DerivedCategory.homologyFunctor (Sh Λ S) i).obj L) →
      IsZero ((DerivedCategory.homologyFunctor (Sh Λ S) i).obj K) := fun i hz => by
    rw [IsZero.iff_id_eq_zero, ← fk i, hz.eq_of_tgt ((DerivedCategory.homologyFunctor (Sh Λ S) i).map k) 0,
      zero_comp]
  refine ⟨⟨a, b, ?_, ?_⟩, fun n => ?_⟩
  · rw [DerivedCategory.isGE_iff] at ha ⊢
    exact fun i hi => z i (ha i hi)
  · rw [DerivedCategory.isLE_iff] at hb ⊢
    exact fun i hi => z i (hb i hi)
  · have : Epi ((DerivedCategory.homologyFunctor (Sh Λ S) n).map r) := epi_of_epi_fac (fk n)
    exact (basic Λ).1 ((DerivedCategory.homologyFunctor (Sh Λ S) n).map r) (hc n)

theorem constructible_of_arrow_retract {K L : D Λ S} (κ : DerivedArrowOver (𝟙 S) 0 L K) (r : DerivedArrowOver (𝟙 S) 0 K L)
    (h : r.comp κ (𝟙 S) 0 = DerivedArrowOver.id K) (hL : IsConstructibleComplex L) : IsConstructibleComplex K := by
  obtain ⟨k, r', h'⟩ := exists_retraction_of_arrow_retraction κ r h
  exact constructible_of_retract k r' h' hL

end ConstructibleRetract
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace NearbyCycleCartesianLift
variable {Λ : Type} [Field Λ] {l : ℕ}

theorem arrow_comp_assoc_degree_zero {A B C E : SmallScheme₂} {e : A ⟶ B} {f : B ⟶ C} {g : C ⟶ E} {J : D Λ A} {K : D Λ B} {L : D Λ C}
    {M : D Λ E} (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M) (ef : A ⟶ C) (fg : B ⟶ E) (efg : A ⟶ E)
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 (by rw [← h₂, ← h₃, ← h₁]; simp) :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (by norm_num) (by norm_num) (by norm_num)

theorem nonempty_nearbyCyclesData {G W S : SmallScheme₂} (g : G ⟶ W) (s : S ⟶ W) {B : D Λ G} (hB : Bdd B) : Nonempty (NearbyCyclesData g s B) := by
  obtain ⟨a, ha⟩ := hB
  obtain ⟨L, φ, -, hφ⟩ := DerivedArrowOver.exists_push g B a
  exact ⟨⟨L, φ, hφ, _, DerivedArrowOver.cartesianArrow s L, DerivedArrowOver.cart_isCartesianOfDegree s L⟩⟩

def CanAt {G' G W S : SmallScheme₂} {g' : G' ⟶ W} {g : G ⟶ W} {s : S ⟶ W} {B' : D Λ G'} {B : D Λ G} (x' : NearbyCyclesData g' s B')
    (x : NearbyCyclesData g s B) (ν : G' ⟶ G) (hν : ν ≫ g = g') (a : DerivedArrowOver ν 0 B' B) (κ : DerivedArrowOver (𝟙 S) 0 x'.B₀ x.B₀) : Prop :=
  ∃ κ₁ : DerivedArrowOver (𝟙 W) 0 x'.B₁ x.B₁, x'.φ.comp κ₁ g' 0 = a.comp x.φ g' 0 hν ∧ κ.comp x.χ s 0 = x'.χ.comp κ₁ s 0

theorem existsUnique_canonicalArrowAt {G' G W S : SmallScheme₂} {g' : G' ⟶ W} {g : G ⟶ W} {s : S ⟶ W} {B' : D Λ G'} {B : D Λ G}
    (x' : NearbyCyclesData g' s B') (x : NearbyCyclesData g s B) (ν : G' ⟶ G) (hν : ν ≫ g = g') (a : DerivedArrowOver ν 0 B' B) :
    ∃! κ, CanAt x' x ν hν a κ := by
  have b₁ := x'.hφ 0 0 (by norm_num) x.B₁
  have b₂ := x.hχ.bij (𝟙 S) s (by simp) 0 0 (by norm_num) x'.B₀
  obtain ⟨κ₁, h₁⟩ := b₁.2 (a.comp x.φ g' 0 hν)
  obtain ⟨κ, hκ⟩ := b₂.2 (x'.χ.comp κ₁ s 0)
  refine ⟨κ, ⟨κ₁, h₁, hκ⟩, ?_⟩
  rintro κ' ⟨κ₁', h₁', hκ'⟩
  have e₁ : κ₁' = κ₁ := b₁.1 (h₁'.trans h₁.symm)
  subst e₁
  exact b₂.1 (hκ'.trans hκ.symm)

theorem canonicalArrowAt_comp {G'' G' G W S : SmallScheme₂} {g'' : G'' ⟶ W} {g' : G' ⟶ W} {g : G ⟶ W} {s : S ⟶ W}
    {B'' : D Λ G''} {B' : D Λ G'} {B : D Λ G} {x'' : NearbyCyclesData g'' s B''} {x' : NearbyCyclesData g' s B'} {x : NearbyCyclesData g s B}
    {ν' : G'' ⟶ G'} {ν : G' ⟶ G} {μ : G'' ⟶ G} (hμ : ν' ≫ ν = μ) (h' : ν' ≫ g' = g'') (h : ν ≫ g = g')
    {a' : DerivedArrowOver ν' 0 B'' B'} {a : DerivedArrowOver ν 0 B' B} {κ' κ} (c' : CanAt x'' x' ν' h' a' κ') (c : CanAt x' x ν h a κ) :
    CanAt x'' x μ (by rw [← hμ, Category.assoc, h, h']) (a'.comp a μ 0) (κ'.comp κ (𝟙 S) 0) := by
  obtain ⟨κ₁', e₁', f₁'⟩ := c'
  obtain ⟨κ₁, e₁, f₁⟩ := c
  refine ⟨κ₁'.comp κ₁ (𝟙 W) 0, ?_, ?_⟩
  · rw [← arrow_comp_assoc_degree_zero x''.φ κ₁' κ₁ g'' (𝟙 W) g'' (by simp) (by simp) (by simp), e₁',
      arrow_comp_assoc_degree_zero a' x'.φ κ₁ g'' g' g'' h' (by simp) (by simp), e₁,
      arrow_comp_assoc_degree_zero a' a x.φ μ g' g'' hμ h (by rw [← hμ, Category.assoc, h, h'])]
  · rw [arrow_comp_assoc_degree_zero κ' κ x.χ (𝟙 S) s s (by simp) (by simp) (by simp), f₁,
      ← arrow_comp_assoc_degree_zero κ' x'.χ κ₁ s s s (by simp) (by simp) (by simp), f₁',
      arrow_comp_assoc_degree_zero x''.χ κ₁' κ₁ s (𝟙 W) s (by simp) (by simp) (by simp)]

def nearbyCyclesTransport {G W S : SmallScheme₂} {f f' : G ⟶ W} {s : S ⟶ W} {B : D Λ G} (e : f = f') (x : NearbyCyclesData f s B) : NearbyCyclesData f' s B where
  B₁ := x.B₁
  φ := e ▸ x.φ
  hφ := by subst e; exact x.hφ
  B₀ := x.B₀
  χ := x.χ
  hχ := x.hχ

theorem canonicalArrowAt_of_transport {G' G W S : SmallScheme₂} {f f' : G' ⟶ W} {g : G ⟶ W} {s : S ⟶ W} {B' : D Λ G'} {B : D Λ G}
    (e : f = f') (x' : NearbyCyclesData f s B') (x : NearbyCyclesData g s B) (ν : G' ⟶ G) (hν : ν ≫ g = f') (a : DerivedArrowOver ν 0 B' B)
    (κ : DerivedArrowOver (𝟙 S) 0 x'.B₀ x.B₀) (h : CanAt (nearbyCyclesTransport e x') x ν hν a κ) : CanAt x' x ν (hν.trans e.symm) a κ := by
  subst e
  exact h

theorem inv_ex {S : SmallScheme₂} {K L : D Λ S} (κ : DerivedArrowOver (𝟙 S) 0 K L) (h : κ.IsCartesianOfDegree) :
    ∃ α : DerivedArrowOver (𝟙 S) 0 L K, α.comp κ (𝟙 S) 0 = DerivedArrowOver.id L ∧ α.IsCartesianOfDegree := by
  obtain ⟨α, hα⟩ := (h.bij (𝟙 S) (𝟙 S) (by simp) 0 0 (by norm_num) L).2 (DerivedArrowOver.id L)
  beta_reduce at hα
  refine ⟨α, hα, DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := 𝟙 S) (k := 0) (by simp) (by norm_num) ?_ h⟩
  rw [hα]; exact DerivedArrowOver.id_isCartesianOfDegree L

theorem tow_w {G' G : SmallScheme₂} {ν : G' ⟶ G} (τ : Tow l ν) (i : τ.I) :
    (τ.π.app i).left ≫ (τ.F.obj i).hom = ν := by
  simp

theorem exists_isCartesian_lift_tower_level {G' Gi G : SmallScheme₂} {p : G' ⟶ Gi} {νi : Gi ⟶ G} {ν : G' ⟶ G} (hw : p ≫ νi = ν)
    {B' : D Λ G'} {B : D Λ G} (a : DerivedArrowOver ν 0 B' B) (ha : a.IsCartesianOfDegree) :
    ∃ a' : DerivedArrowOver p 0 B' ((derivedEtalePullback Λ νi).obj B), a'.comp (DerivedArrowOver.cartesianArrow νi B) ν 0 = a ∧ a'.IsCartesianOfDegree := by
  obtain ⟨a', h⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree νi B).bij p ν hw 0 0 (by norm_num) B').2 a
  beta_reduce at h
  refine ⟨a', h, DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := ν) (k := 0) hw (by norm_num) ?_ (DerivedArrowOver.cart_isCartesianOfDegree νi B)⟩
  rw [h]; exact ha

theorem part1 (hA : PrimeToEllCoveringRetraction₂ Λ l) (hB : ConstructibleLimitFiniteLevel Λ l) (T : DerivedTensorData Λ) {G' G W S : SmallScheme₂} [IsQuasiCompactSeparated G] [IsQuasiCompactSeparated W] [IsQuasiCompactSeparated S] [IsNoetherian S]
    (ν : G' ⟶ G) (g : G ⟶ W) (s : S ⟶ W) (τ : Tow l ν) {B' : D Λ G'} {B : D Λ G} (a : DerivedArrowOver ν 0 B' B)
    (x' : NearbyCyclesData (ν ≫ g) s B') (x : NearbyCyclesData g s B) (ha : a.IsCartesianOfDegree) (hBd : Bdd B) (hx' : IsConstructibleComplex x'.B₀) : IsConstructibleComplex x.B₀ := by
  obtain ⟨i, hi⟩ := hB ν g s τ a ha hBd x' hx'
  have hw := tow_w τ i
  obtain ⟨a', -, ha'⟩ := exists_isCartesian_lift_tower_level (Λ := Λ) hw a ha
  have hBi : Bdd ((derivedEtalePullback Λ (τ.F.obj i).hom).obj B) := (DerivedArrowOver.cart_isCartesianOfDegree _ B).bdd hBd
  obtain ⟨xi⟩ := nonempty_nearbyCyclesData (Λ := Λ) ((τ.F.obj i).hom ≫ g) s hBi
  have e : ν ≫ g = (τ.π.app i).left ≫ (τ.F.obj i).hom ≫ g := by rw [← Category.assoc, hw]
  obtain ⟨κ, hκ, -⟩ := existsUnique_canonicalArrowAt (nearbyCyclesTransport e x') xi (τ.π.app i).left rfl a'
  have hκc : κ.IsCartesianOfDegree := hi (𝟙 i) xi (nearbyCyclesTransport e x') a' κ ha' hκ
  have hxi : IsConstructibleComplex xi.B₀ := ((cd Λ).iso κ hκc).1 hx'
  obtain ⟨κ0, h0, -⟩ := existsUnique_canonicalArrowAt xi x (τ.F.obj i).hom rfl (DerivedArrowOver.cartesianArrow (τ.F.obj i).hom B)
  obtain ⟨r, hr⟩ := (hA T (τ.F.obj i).hom g s (τ.et i)).1 (DerivedArrowOver.cartesianArrow _ B) xi x κ0 (DerivedArrowOver.cart_isCartesianOfDegree _ B) hBd h0
  exact ConstructibleRetract.constructible_of_arrow_retract κ0 r hr hxi

end NearbyCycleCartesianLift
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace NearbyPairingOverLevels
open NearbyCycleCartesianLift
variable {Λ : Type} [Field Λ]

theorem nearbyPairing_ex (T : DerivedTensorData Λ) {G W S : SmallScheme₂} (g : G ⟶ W) (s : S ⟶ W) {ω E B : D Λ G} (π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B))
    (hω : Bdd ω) (hE : Bdd E) (hB : Bdd B) : Nonempty (NP T g s π) := by
  obtain ⟨o⟩ := nonempty_nearbyCyclesData g s hω
  obtain ⟨e⟩ := nonempty_nearbyCyclesData g s hE
  obtain ⟨b⟩ := nonempty_nearbyCyclesData g s hB
  obtain ⟨π₁, h₁⟩ := (o.hφ 0 0 (by norm_num) (T.ten e.B₁ b.B₁)).2 (π.comp (T.tn e.φ b.φ) g 0)
  beta_reduce at h₁
  obtain ⟨π₀, h₀, -⟩ := (fm1 T).overExists π₁ o.χ e.χ b.χ e.hχ b.hχ
  exact ⟨⟨o, e, b, π₁, h₁.symm, π₀, h₀⟩⟩

theorem pairing_over_level_one (T : DerivedTensorData Λ) {G' G W S : SmallScheme₂} {g' : G' ⟶ W} {g : G ⟶ W} {s : S ⟶ W} {ν : G' ⟶ G} (hν : ν ≫ g = g')
    {ω' E' B' : D Λ G'} {ω E B : D Λ G} {π' : DerivedArrowOver (𝟙 G') 0 ω' (T.ten E' B')} {π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)}
    {w : DerivedArrowOver ν 0 ω' ω} {e : DerivedArrowOver ν 0 E' E} {b : DerivedArrowOver ν 0 B' B} (hov : T.PairingLiesOver π' π w e b)
    (y : NP T g' s π') (x : NP T g s π) {κω₁ : DerivedArrowOver (𝟙 W) 0 y.o.B₁ x.o.B₁} {κE₁ : DerivedArrowOver (𝟙 W) 0 y.e.B₁ x.e.B₁}
    {κB₁ : DerivedArrowOver (𝟙 W) 0 y.b.B₁ x.b.B₁} (hω : y.o.φ.comp κω₁ g' 0 = w.comp x.o.φ g' 0 hν)
    (hE : y.e.φ.comp κE₁ g' 0 = e.comp x.e.φ g' 0 hν) (hB : y.b.φ.comp κB₁ g' 0 = b.comp x.b.φ g' 0 hν) :
    T.PairingLiesOver y.π₁ x.π₁ κω₁ κE₁ κB₁ := by
  show y.π₁.comp (T.tn κE₁ κB₁) (𝟙 W) 0 = κω₁.comp x.π₁ (𝟙 W) 0
  apply (y.o.hφ 0 0 (by norm_num) _).1
  beta_reduce
  have o1 := y.ov₁
  have o2 := x.ov₁
  unfold TD₀.PairingLiesOver at hov o1 o2
  rw [← arrow_comp_assoc_degree_zero y.o.φ y.π₁ (T.tn κE₁ κB₁) g' (𝟙 W) g' (by simp) (by simp) (by simp), ← o1,
    arrow_comp_assoc_degree_zero π' (T.tn y.e.φ y.b.φ) (T.tn κE₁ κB₁) g' g' g' (by simp) (by simp) (by simp),
    ← T.tensorArrow_comp (Category.comp_id g') (add_zero 0) y.e.φ y.b.φ κE₁ κB₁, hE, hB,
    T.tensorArrow_comp hν (add_zero 0) e b x.e.φ x.b.φ,
    ← arrow_comp_assoc_degree_zero π' (T.tn e b) (T.tn x.e.φ x.b.φ) ν g' g' (by simp) hν hν, hov,
    arrow_comp_assoc_degree_zero w π (T.tn x.e.φ x.b.φ) ν g g' (by simp) (by simp) hν, o2,
    ← arrow_comp_assoc_degree_zero w x.o.φ x.π₁ g' g g' hν (by simp) (by simp), ← hω,
    arrow_comp_assoc_degree_zero y.o.φ κω₁ x.π₁ g' (𝟙 W) g' (by simp) (by simp) (by simp)]

theorem pairing_over_level_zero (T : DerivedTensorData Λ) {G' G W S : SmallScheme₂} {g' : G' ⟶ W} {g : G ⟶ W} {s : S ⟶ W} {ν : G' ⟶ G} (hν : ν ≫ g = g')
    {ω' E' B' : D Λ G'} {ω E B : D Λ G} {π' : DerivedArrowOver (𝟙 G') 0 ω' (T.ten E' B')} {π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)}
    {w : DerivedArrowOver ν 0 ω' ω} {e : DerivedArrowOver ν 0 E' E} {b : DerivedArrowOver ν 0 B' B} (hov : T.PairingLiesOver π' π w e b)
    (y : NP T g' s π') (x : NP T g s π) {κω : DerivedArrowOver (𝟙 S) 0 y.o.B₀ x.o.B₀} {κE : DerivedArrowOver (𝟙 S) 0 y.e.B₀ x.e.B₀}
    {κB : DerivedArrowOver (𝟙 S) 0 y.b.B₀ x.b.B₀} (cω : CanAt y.o x.o ν hν w κω) (cE : CanAt y.e x.e ν hν e κE)
    (cB : CanAt y.b x.b ν hν b κB) : T.PairingLiesOver y.π₀ x.π₀ κω κE κB := by
  obtain ⟨κω₁, hω, fω⟩ := cω
  obtain ⟨κE₁, hE, fE⟩ := cE
  obtain ⟨κB₁, hB, fB⟩ := cB
  have h1 := pairing_over_level_one T hν hov y x hω hE hB
  show y.π₀.comp (T.tn κE κB) (𝟙 S) 0 = κω.comp x.π₀ (𝟙 S) 0
  apply ((T.tensor_isCartesian x.e.χ x.b.χ x.e.hχ x.b.hχ).bij (𝟙 S) s (by simp) 0 0 (by norm_num) y.o.B₀).1
  beta_reduce
  have o1 := y.ov₀
  have o2 := x.ov₀
  unfold TD₀.PairingLiesOver at h1 o1 o2
  rw [arrow_comp_assoc_degree_zero y.π₀ (T.tn κE κB) (T.tn x.e.χ x.b.χ) (𝟙 S) s s (by simp) (by simp) (by simp),
    ← T.tensorArrow_comp (Category.id_comp s) (add_zero 0) κE κB x.e.χ x.b.χ, fE, fB,
    T.tensorArrow_comp (Category.comp_id s) (add_zero 0) y.e.χ y.b.χ κE₁ κB₁,
    ← arrow_comp_assoc_degree_zero y.π₀ (T.tn y.e.χ y.b.χ) (T.tn κE₁ κB₁) s s s (by simp) (by simp) (by simp), o1,
    arrow_comp_assoc_degree_zero y.o.χ y.π₁ (T.tn κE₁ κB₁) s (𝟙 W) s (by simp) (by simp) (by simp), h1,
    ← arrow_comp_assoc_degree_zero y.o.χ κω₁ x.π₁ s (𝟙 W) s (by simp) (by simp) (by simp), ← fω,
    arrow_comp_assoc_degree_zero κω x.o.χ x.π₁ s s s (by simp) (by simp) (by simp), ← o2,
    ← arrow_comp_assoc_degree_zero κω x.π₀ (T.tn x.e.χ x.b.χ) (𝟙 S) s s (by simp) (by simp) (by simp)]

theorem isDual_of_cartesian_over_id (T : DerivedTensorData Λ) {S : SmallScheme₂} {ω' E' B' ω E B : D Λ S} (π' : DerivedArrowOver (𝟙 S) 0 ω' (T.ten E' B'))
    (π : DerivedArrowOver (𝟙 S) 0 ω (T.ten E B)) (w : DerivedArrowOver (𝟙 S) 0 ω' ω) (e : DerivedArrowOver (𝟙 S) 0 E' E) (b : DerivedArrowOver (𝟙 S) 0 B' B)
    (hw : w.IsCartesianOfDegree) (he : e.IsCartesianOfDegree) (hb : b.IsCartesianOfDegree) (hov : T.PairingLiesOver π' π w e b) (hd : T.IsDual π') :
    T.IsDual π := by
  obtain ⟨w', hw1, hw2⟩ := inv_ex w hw
  obtain ⟨e', he1, he2⟩ := inv_ex e he
  obtain ⟨b', hb1, hb2⟩ := inv_ex b hb
  obtain ⟨Z, hZ, -⟩ := (fm1 T).overExists π' w' e' b' he2 hb2
  have hc := (fm1 T).overComp₂ (Category.id_comp (𝟙 S)) Z π' π w' e' b' w e b hZ hov
  rw [hw1, he1, hb1] at hc
  have hZπ : Z = π := by
    unfold TD₀.PairingLiesOver at hc
    rwa [T.tensorArrow_id, DerivedArrowOver.comp_id, DerivedArrowOver.id_comp] at hc
  subst hZπ
  exact T.et (𝟙 S) Z π' w' e' b' hw2 he2 hb2 hZ hd

end NearbyPairingOverLevels
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace BoundedTowerLevelDescent
open NearbyCycleCartesianLift NearbyPairingOverLevels
variable {Λ : Type} [Field Λ] {l : ℕ}

theorem bdd_of_bd {X : SmallScheme₂} {K : D Λ X} (h : Bd K) : Bdd K := by
  obtain ⟨a, -, ha, -⟩ := h
  exact ⟨a, ha⟩

theorem level {G' G W S : SmallScheme₂} {ν : G' ⟶ G} {g : G ⟶ W} {s : S ⟶ W} (τ : Tow l ν) {B' : D Λ G'} {B : D Λ G}
    (a : DerivedArrowOver ν 0 B' B) (ha : a.IsCartesianOfDegree) (x' : NearbyCyclesData (ν ≫ g) s B') {i : τ.I}
    (hi : ∀ ⦃j⦄ (_ : j ⟶ i) (x : NearbyCyclesData ((τ.F.obj j).hom ≫ g) s ((derivedEtalePullback Λ (τ.F.obj j).hom).obj B))
      (x'' : NearbyCyclesData ((τ.π.app j).left ≫ (τ.F.obj j).hom ≫ g) s B')
      (a' : DerivedArrowOver (τ.π.app j).left 0 B' ((derivedEtalePullback Λ (τ.F.obj j).hom).obj B)) (κ),
      a'.IsCartesianOfDegree → NearbyCyclesData.Can Λ x'' x a' κ → κ.IsCartesianOfDegree) {j : τ.I} (f : j ⟶ i)
    (xj : NearbyCyclesData ((τ.F.obj j).hom ≫ g) s ((derivedEtalePullback Λ (τ.F.obj j).hom).obj B)) :
    ∃ (a' : DerivedArrowOver (τ.π.app j).left 0 B' ((derivedEtalePullback Λ (τ.F.obj j).hom).obj B)) (κ : DerivedArrowOver (𝟙 S) 0 x'.B₀ xj.B₀),
      a'.comp (DerivedArrowOver.cartesianArrow _ B) ν 0 (tow_w τ j) = a ∧ a'.IsCartesianOfDegree ∧
      CanAt x' xj (τ.π.app j).left (by rw [← Category.assoc, tow_w τ j]) a' κ ∧ κ.IsCartesianOfDegree := by
  obtain ⟨a', h1, h2⟩ := exists_isCartesian_lift_tower_level (tow_w τ j) a ha
  have e : ν ≫ g = (τ.π.app j).left ≫ (τ.F.obj j).hom ≫ g := by rw [← Category.assoc, tow_w τ j]
  obtain ⟨κ, hκ, -⟩ := existsUnique_canonicalArrowAt (nearbyCyclesTransport e x') xj (τ.π.app j).left rfl a'
  exact ⟨a', κ, h1, h2, canonicalArrowAt_of_transport e x' xj _ rfl a' κ hκ, hi f xj (nearbyCyclesTransport e x') a' κ h2 hκ⟩

theorem part2 (hA : PrimeToEllCoveringRetraction₂ Λ l) (hB : ConstructibleLimitFiniteLevel Λ l) (T : DerivedTensorData Λ) {G' G W S : SmallScheme₂} [IsQuasiCompactSeparated G] [IsQuasiCompactSeparated W] [IsQuasiCompactSeparated S] [IsNoetherian S]
    (ν : G' ⟶ G) (g : G ⟶ W) (s : S ⟶ W) (τ : Tow l ν) {ω E B : D Λ G} {ω' E' B' : D Λ G'}
    (π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)) (π' : DerivedArrowOver (𝟙 G') 0 ω' (T.ten E' B')) (w : DerivedArrowOver ν 0 ω' ω) (e : DerivedArrowOver ν 0 E' E)
    (b : DerivedArrowOver ν 0 B' B) (x' : NP T (ν ≫ g) s π') (x : NP T g s π) (κ : DerivedArrowOver (𝟙 S) 0 x'.o.B₀ x.o.B₀)
    (hw : w.IsCartesianOfDegree) (he : e.IsCartesianOfDegree) (hb : b.IsCartesianOfDegree) (hωb : Bdd ω) (hE : Bd E) (hBb : Bd B)
    (hov : T.PairingLiesOver π' π w e b) (hcan : NearbyCyclesData.Can Λ x'.o x.o w κ) (hκ : κ.IsCartesianOfDegree) (hco : IsConstructibleComplex x'.o.B₀)
    (hce : IsConstructibleComplex x'.e.B₀) (hcb : IsConstructibleComplex x'.b.B₀) (hd : T.IsDual x'.π₀) : T.IsDual x.π₀ := by
  obtain ⟨iω, hiω⟩ := hB ν g s τ w hw hωb x'.o hco
  obtain ⟨iE, hiE⟩ := hB ν g s τ e he (bdd_of_bd hE) x'.e hce
  obtain ⟨iB, hiB⟩ := hB ν g s τ b hb (bdd_of_bd hBb) x'.b hcb
  let j := IsCofiltered.min iω (IsCofiltered.min iE iB)
  have fω : j ⟶ iω := IsCofiltered.minToLeft _ _
  have fE : j ⟶ iE := IsCofiltered.minToRight _ _ ≫ IsCofiltered.minToLeft _ _
  have fB : j ⟶ iB := IsCofiltered.minToRight _ _ ≫ IsCofiltered.minToRight _ _
  obtain ⟨πj, hπj, -⟩ := (fm1 T).overExists π (DerivedArrowOver.cartesianArrow (τ.F.obj j).hom ω) (DerivedArrowOver.cartesianArrow (τ.F.obj j).hom E)
    (DerivedArrowOver.cartesianArrow (τ.F.obj j).hom B) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨xj⟩ := nearbyPairing_ex T ((τ.F.obj j).hom ≫ g) s πj ((DerivedArrowOver.cart_isCartesianOfDegree _ ω).bdd hωb)
    ((DerivedArrowOver.cart_isCartesianOfDegree _ E).bdd (bdd_of_bd hE)) ((DerivedArrowOver.cart_isCartesianOfDegree _ B).bdd (bdd_of_bd hBb))
  obtain ⟨aω, κω, haω, haωc, cω, hκω⟩ := level τ w hw x'.o hiω fω xj.o
  obtain ⟨aE, κE, haE, haEc, cE, hκE⟩ := level τ e he x'.e hiE fE xj.e
  obtain ⟨aB, κB, haB, haBc, cB, hκB⟩ := level τ b hb x'.b hiB fB xj.b
  have hov' : T.PairingLiesOver π' πj aω aE aB := by
    obtain ⟨Z, hZ, -⟩ := (fm1 T).overExists πj aω aE aB haEc haBc
    have hc := (fm1 T).overComp₂ (tow_w τ j) Z πj π aω aE aB _ _ _ hZ hπj
    rw [haω, haE, haB] at hc
    obtain ⟨π0, -, hu⟩ := (fm1 T).overExists π w e b he hb
    have hZ' : Z = π' := (hu Z hc).trans (hu π' hov).symm
    rwa [← hZ']
  have hν' : (τ.π.app j).left ≫ (τ.F.obj j).hom ≫ g = ν ≫ g := by rw [← Category.assoc, tow_w τ j]
  have hov0 := pairing_over_level_zero T hν' hov' x' xj cω cE cB
  have hdj : T.IsDual xj.π₀ := isDual_of_cartesian_over_id T x'.π₀ xj.π₀ κω κE κB hκω hκE hκB hov0 hd
  obtain ⟨κ0, h0, -⟩ := existsUnique_canonicalArrowAt xj.o x.o (τ.F.obj j).hom rfl (DerivedArrowOver.cartesianArrow (τ.F.obj j).hom ω)
  have hcomp := canonicalArrowAt_comp (tow_w τ j) hν' rfl cω h0
  rw [haω] at hcomp
  have hcan' : CanAt x'.o x.o ν rfl w κ := hcan
  obtain ⟨κ1, -, hu⟩ := existsUnique_canonicalArrowAt x'.o x.o ν rfl w
  have hk : κω.comp κ0 (𝟙 S) 0 = κ := (hu _ hcomp).trans (hu _ hcan').symm
  obtain ⟨α, hα, hαc⟩ := inv_ex κω hκω
  have hk0 : κ0 = α.comp κ (𝟙 S) 0 := by
    rw [← hk, ← arrow_comp_assoc_degree_zero α κω κ0 (𝟙 S) (𝟙 S) (𝟙 S) (by simp) (by simp) (by simp), hα, DerivedArrowOver.id_comp]
  have hκ0 : κ0.IsCartesianOfDegree := by
    rw [hk0]
    exact DerivedArrowOver.IsCartesianOfDegree.comp hαc hκ (by simp) (by norm_num)
  exact (hA T (τ.F.obj j).hom g s (τ.et j)).2 π πj (DerivedArrowOver.cartesianArrow _ ω) (DerivedArrowOver.cartesianArrow _ E) (DerivedArrowOver.cartesianArrow _ B) xj x κ0
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) hωb hE hBb hπj h0 hκ0 hdj

end BoundedTowerLevelDescent

theorem towerDescentConstructibleDual_of_twA_twB (Λ : Type) [Field Λ] (l : ℕ) (hA : PrimeToEllCoveringRetraction₂ Λ l) (hB : ConstructibleLimitFiniteLevel Λ l) : TowerDescentConstructibleDual Λ l := by
  intro T G' G W S _ _ _ _ ν g s hτ
  obtain ⟨τ⟩ := hτ
  refine ⟨fun B' B a x' x ha hBd hx' => NearbyCycleCartesianLift.part1 hA hB T ν g s τ a x' x ha hBd hx', ?_⟩
  intro ω E B ω' E' B' π π' w e b x' x κ hw he hb hωb hE hBb hov hcan hκ hco hce hcb hd
  exact BoundedTowerLevelDescent.part2 hA hB T ν g s τ π π' w e b x' x κ hw he hb hωb hE hBb hov hcan hκ hco hce hcb hd

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace NearbyCycleFibreExistence
variable {Λ : Type} [Field Λ]
theorem nonempty_nearbyCyclesData_of_bounded {G W S : SmallScheme₂} (g : G ⟶ W) (s : S ⟶ W) {B : D Λ G} (hB : Bd B) : Nonempty (NearbyCyclesData g s B) := by
  obtain ⟨a, b, ha, -⟩ := hB
  obtain ⟨L, φ, -, hφ⟩ := DerivedArrowOver.exists_push g B a
  exact ⟨⟨L, φ, hφ, _, DerivedArrowOver.cartesianArrow s L, DerivedArrowOver.cart_isCartesianOfDegree _ _⟩⟩
variable {O K : Type} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K]
variable {A P : SmallScheme₂} {f : A ⟶ Sp O} {f' : P ⟶ Sp O} (Φ : Fib O K f) (Ψ : Fib O K f') (j : A ⟶ P) (hj : j ≫ f' = f)
include hj
def jG : Φ.G ⟶ Ψ.G := Ψ.sqG.lift (Φ.g ≫ j) Φ.fG (by rw [Category.assoc, hj]; exact Φ.sqG.w)
def jS : Φ.S ⟶ Ψ.S := Ψ.sqS.lift (Φ.i ≫ j) Φ.fS (by rw [Category.assoc, hj]; exact Φ.sqS.w)
theorem sqG : IsPullback (jG Φ Ψ j hj) Φ.g Ψ.g j := by
  refine IsPullback.of_right (h₁₂ := Ψ.fG) (h₂₂ := f') (v₁₃ := specMapOfRingHom₂ (algebraMap O K)) ?_ (by simp [jG]) Ψ.sqG.flip
  have e1 : jG Φ Ψ j hj ≫ Ψ.fG = Φ.fG := by simp [jG]
  rw [e1, hj]; exact Φ.sqG.flip
theorem sqS : IsPullback (jS Φ Ψ j hj) Φ.i Ψ.i j := by
  refine IsPullback.of_right (h₁₂ := Ψ.fS) (h₂₂ := f') (v₁₃ := specMapOfRingHom₂ (residue O)) ?_ (by simp [jS]) Ψ.sqS.flip
  have e1 : jS Φ Ψ j hj ≫ Ψ.fS = Φ.fS := by simp [jS]
  rw [e1, hj]; exact Φ.sqS.flip
omit hj in
theorem res_cons [IsOpenImmersion j] [QuasiCompact j] (hj : j ≫ f' = f) {B : D Λ Φ.G} (x : NearbyCyclesData Φ.g Φ.i B)
    (hB : IsConstructibleComplex B) : ∃ B' : D Λ Ψ.G, IsConstructibleComplex B' ∧ ∀ y : NearbyCyclesData Ψ.g Ψ.i B', IsConstructibleComplex y.B₀ → IsConstructibleComplex x.B₀ := by
  have sG := sqG Φ Ψ j hj
  have sS := sqS Φ Ψ j hj
  have : IsOpenImmersion (jG Φ Ψ j hj) := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sG.flip inferInstance
  have : QuasiCompact (jS Φ Ψ j hj) := MorphismProperty.of_isPullback (P := @QuasiCompact) sS.flip inferInstance
  obtain ⟨B', e, he, hge, -⟩ := exists_isExt0 (jG Φ Ψ j hj) B
  have hB' : IsConstructibleComplex B' := (EtaleDuality.cd Λ).ext0 _ e he hB
  refine ⟨B', hB', fun y hy => ?_⟩
  obtain ⟨a, -, ha, -⟩ := hB'.1
  obtain ⟨φ'', hbc⟩ := exists_isBC sG y.φ e (DerivedArrowOver.cartesianArrow j y.B₁) he.1 (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hpush : φ''.IsPush := baseChangeAlong_etale (Λ := Λ) Ψ.g j φ'' y.φ e (DerivedArrowOver.cartesianArrow j y.B₁) hbc ⟨a, ha⟩ y.hφ
  obtain ⟨κ, hκ, -⟩ := push_unique x.hφ hpush
  have htot : (x.χ.comp (κ.comp (DerivedArrowOver.cartesianArrow j y.B₁) j 0) (Φ.i ≫ j) 0).IsCartesianOfDegree :=
    x.hχ.comp (hκ.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _) _ _
  obtain ⟨α, hα⟩ := (y.hχ.bij (jS Φ Ψ j hj) (Φ.i ≫ j) (by simp [jS]) 0 0 (by omega) x.B₀).2
    (x.χ.comp (κ.comp (DerivedArrowOver.cartesianArrow j y.B₁) j 0) (Φ.i ≫ j) 0)
  have hαc : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by simp only at hα; rw [hα]; exact htot) y.hχ
  exact (EtaleDuality.cd Λ).cart _ α hαc hy
omit hj in
theorem fib_nonempty (f' : P ⟶ Sp O) : Nonempty (Fib O K f') :=
  ⟨{ G := pullback f' (specMapOfRingHom₂ (algebraMap O K)), g := pullback.fst _ _, fG := pullback.snd _ _,
     sqG := IsPullback.of_hasPullback _ _, S := pullback f' (specMapOfRingHom₂ (residue O)), i := pullback.fst _ _,
     fS := pullback.snd _ _, sqS := IsPullback.of_hasPullback _ _ }⟩
end NearbyCycleFibreExistence
variable (Λ : Type) [Field Λ] (l : ℕ)
theorem resCons (hG : ProjectiveChartGeometry l) (N : ℕ) (hP : ProjectiveNearbyConstructible Λ l N) : NearbyCyclesConstructibleInDim Λ l N := by
  intro O K _ _ _ _ _ hl hv hnf A f t hA Φ B x hB
  obtain ⟨j, hj, hjf⟩ := (hG O K hl hv hnf N).1 f t hA
  have hQ : IsQuasiCompactSeparated (PP O N) := (hG O K hl hv hnf N).2.2.1
  have := hj
  obtain ⟨Ψ⟩ := NearbyCycleFibreExistence.fib_nonempty (O := O) (K := K) (ProjSpace.π O N)
  have : IsAffineHom f := hA.isAffineHom
  have : QuasiCompact (j ≫ ProjSpace.π O N) := by rw [hjf]; infer_instance
  have : QuasiSeparated (ProjSpace.π O N) := inferInstance
  have : QuasiCompact j := QuasiCompact.of_comp j (ProjSpace.π O N)
  obtain ⟨B', hB', H⟩ := NearbyCycleFibreExistence.res_cons Φ Ψ j hjf x hB
  obtain ⟨y⟩ := NearbyCycleFibreExistence.nonempty_nearbyCyclesData_of_bounded Ψ.g Ψ.i hB'.1
  exact H y (hP O K hl hv hnf Ψ B' y hB')
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [Field Λ] (l : ℕ)
def ProjectiveNearbyCohomologyFinite (N : ℕ) : Prop := ForallValuationTraits l fun O K _ _ _ _ => ∀ (Φ : Fib O K (ProjSpace.π O N)) (B : D Λ Φ.G)
  (x : NearbyCyclesData Φ.g Φ.i B), IsConstructibleComplex B → (∀ m, Finite (EtaleHypercohomology x.B₀ m)) ∧ ∃ M : ℤ, ∀ m, M < m → Subsingleton (EtaleHypercohomology x.B₀ m)
def ChartFibreNearbyConstructible (N : ℕ) : Prop := 0 < N → ForallValuationTraits l fun O K _ _ _ _ => ∀ (Φ : Fib O K (ProjSpace.π O N)) (O' K' : Type) [CommRing O']
  [Field K'] [CharZero K'] [Algebra O' K'] [Trait O' K'], IsUnit (l : O') → PreValuationRing O' → ¬ IsField O' →
  ∀ (σ : GaussPointFibre l N O' K' Φ) (B : D Λ Φ.G) (x : NearbyCyclesData Φ.g Φ.i B), IsConstructibleComplex B → IsConstructibleComplex ((derivedEtalePullback Λ σ.γ).obj x.B₀)
namespace SpecialFibreGood
variable {Λ} {l}
theorem good_S [Coef Λ l 1] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] (hl : IsUnit (l : O)) {N : ℕ}
    (hsm : SmoothOfRelativeDimension N (ProjSpace.π O N)) (Φ : Fib O K (ProjSpace.π O N)) :
    Good Λ N Φ.fS ∧ IsProj Φ.fS := by
  have hP : IsProj (ProjSpace.π O N) := ⟨N, 𝟙 _, inferInstance, Category.id_comp _⟩
  have hS : IsProj Φ.fS := hP.bc (residue O) Φ.sqS
  have hl1 : IsUnit ((l ^ 1 : ℕ) : O) := by simpa using hl
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := N)
  refine ⟨⟨MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension N) Φ.sqS hsm, hS.isProper,
    (properBaseChange_projSpace (Λ := Λ) hl1 N).bc Φ.sqS⟩, hS⟩
end SpecialFibreGood
theorem projCons [Coef Λ l 1] (hG : ProjectiveChartGeometry l) (h4 : GlC Λ l) (N : ℕ) (hF : ProjectiveNearbyCohomologyFinite Λ l N) (hS : ChartFibreNearbyConstructible Λ l N) :
    ProjectiveNearbyConstructible Λ l N := by
  intro O K _ _ _ _ _ hl hv hnf Φ B x hB
  obtain ⟨-, hsm, -, hcov⟩ := hG O K hl hv hnf N
  obtain ⟨O', K', _, _, _, _, _, ι, _, σ, hl', hv', hnf', h0, hc⟩ := hcov Φ
  obtain ⟨hgood, hproj⟩ := SpecialFibreGood.good_S (Λ := Λ) hl hsm Φ
  have : IsAlgClosed (ResidueField O) := Trait.cl' (K := K)
  have hlk : (l : ResidueField O) ≠ 0 := by
    have := (hl.map (residue O)).ne_zero
    rwa [map_natCast] at this
  obtain ⟨a, -, ha, -⟩ := hB.1
  have hbd : Bdd x.B₀ := x.hχ.bdd (x.hφ.bdd ⟨a, ha⟩)
  obtain ⟨hfin, hvan⟩ := hF O K hl hv hnf Φ B x hB
  refine h4 (ResidueField O) hlk Φ.fS N hgood hproj ι (fun i => (σ i).Φ'.S) (fun i => (σ i).γ)
    (fun i => (σ i).facS) hc x.B₀ hbd (fun i => ?_) hfin hvan
  rcases Nat.eq_zero_or_pos N with hN | hN
  · exact ((h0 hN).false i).elim
  · exact hS hN O K hl hv hnf Φ O' K' hl' hv' hnf' (σ i) B x hB
theorem nearbyCyclesConstructible_of_finite_of_fibres [Coef Λ l 1] (hG : ProjectiveChartGeometry l) (h4 : GlC Λ l) (hF : ∀ N, ProjectiveNearbyCohomologyFinite Λ l N)
    (hS : ∀ N, (∀ M < N, NearbyCyclesConstructibleInDim Λ l M) → ChartFibreNearbyConstructible Λ l N) : NearbyCyclesConstructible Λ l :=
  ncCons_of Λ l (resCons Λ l hG) fun N ih => projCons Λ l hG h4 N (hF N) (hS N ih)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GenericFibreCohomologyBijective
variable {Λ : Type} [Field Λ] {l : ℕ}
theorem good_G [Coef Λ l 1] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] (hl : IsUnit (l : O)) {N : ℕ}
    (hsm : SmoothOfRelativeDimension N (ProjSpace.π O N)) (Φ : Fib O K (ProjSpace.π O N)) :
    Good Λ N Φ.fG ∧ IsProj Φ.fG := by
  have hP : IsProj (ProjSpace.π O N) := ⟨N, 𝟙 _, inferInstance, Category.id_comp _⟩
  have hS : IsProj Φ.fG := hP.bc (algebraMap O K) Φ.sqG
  have hl1 : IsUnit ((l ^ 1 : ℕ) : O) := by simpa using hl
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := N)
  exact ⟨⟨MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension N) Φ.sqG hsm, hS.isProper,
    (properBaseChange_projSpace (Λ := Λ) hl1 N).bc Φ.sqG⟩, hS⟩
theorem nearbyCycles_cohomology_bijective [Coef Λ l 1] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] (hl : IsUnit (l : O)) {N : ℕ}
    (Φ : Fib O K (ProjSpace.π O N)) {B : D Λ Φ.G} (x : NearbyCyclesData Φ.g Φ.i B) (hB : Bdd B) (m : ℤ) :
    Function.Bijective (fun c : EtaleHypercohomology x.B₁ m => x.χ.act c m) ∧ Function.Bijective (fun c : EtaleHypercohomology x.B₁ m => x.φ.act c m) := by
  have hl1 : IsUnit ((l ^ 1 : ℕ) : O) := by simpa using hl
  have hA : AcycMap Λ Φ.i := EtaleDuality.PullbackExtensionInjective.proper_base_change_closed_point (properBaseChange_projSpace (Λ := Λ) hl1 N) Φ.sqS
  exact ⟨hA.acyc x.hχ (x.hφ.bdd hB) m m (by omega), x.hφ.acyc m m (by omega)⟩
end GenericFibreCohomologyBijective
variable (Λ : Type) [Field Λ] (l : ℕ)
theorem projectiveNearbyCohomologyFinite₂ [Coef Λ l 1] (hG : ProjectiveChartGeometry l) (N : ℕ) : ProjectiveNearbyCohomologyFinite Λ l N := by
  intro O K _ _ _ _ _ hl hv hnf Φ B x hB
  obtain ⟨-, hsm, -, -⟩ := hG O K hl hv hnf N
  obtain ⟨hgood, hproj⟩ := GenericFibreCohomologyBijective.good_G (Λ := Λ) hl hsm Φ
  have : IsAlgClosed K := Trait.cl (O := O)
  have hlk : (l : K) ≠ 0 := by
    have := (hl.map (algebraMap O K)).ne_zero
    rwa [map_natCast] at this
  obtain ⟨a, b, ha, hb⟩ := hB.1
  have H := GenericFibreCohomologyBijective.nearbyCycles_cohomology_bijective hl Φ x ⟨a, ha⟩
  refine ⟨fun m => ?_, ⟨2 * N + b, fun m hm => ?_⟩⟩
  · have : Finite (EtaleHypercohomology B m) := EtaleDuality.fin Λ l K hlk Φ.fG hproj B hB m
    have : Finite (EtaleHypercohomology x.B₁ m) := Finite.of_injective _ (H m).2.1
    exact Finite.of_surjective _ (H m).1.2
  · have : Subsingleton (EtaleHypercohomology B m) :=
      subsingleton_HH_of_sheaf_vanishing (2 * N) (fun F n hn => hgood.cd hlk F n (by exact_mod_cast hn)) B ⟨a, ha⟩ b m hm
    have : Subsingleton (EtaleHypercohomology x.B₁ m) := (H m).2.1.subsingleton
    exact (H m).1.2.subsingleton
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace QuasiSeparatedAffineNoetherian
theorem quasiSeparatedSpace_of_qs (X : SmallScheme₂) [IsQuasiCompactSeparated X] : QuasiSeparatedSpace X := by
  have := (IsQuasiCompactSeparated.sep : X.IsSeparated)
  infer_instance
theorem qc_of_fac {S X : SmallScheme₂} (γ : S ⟶ X) (hF : Fac γ) [IsQuasiCompactSeparated X] : QuasiCompact γ := by
  obtain ⟨W, V, a, b, c, rfl, hai, -, -, hb, hV, hc⟩ := hF
  have := quasiSeparatedSpace_of_qs X
  have := hb.isAffineHom
  have : QuasiCompact c := quasiCompact_of_compactSpace c
  infer_instance
theorem qcqs_genericFibre {O K : Type} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] {X : SmallScheme₂} [IsQuasiCompactSeparated X] {f : X ⟶ Sp O}
    (Φ : Fib O K f) : IsQuasiCompactSeparated Φ.G := by
  have : IsAffineHom Φ.g := MorphismProperty.of_isPullback (P := @IsAffineHom) Φ.sqG.flip inferInstance
  exact IsQuasiCompactSeparated.of_hom Φ.g
theorem qcqs_of_isAffine (X : SmallScheme₂) [IsAffine X] : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_isAffine
theorem noeth_S {O' K' : Type} [CommRing O'] [IsLocalRing O'] [Field K'] [Algebra O' K'] {A : SmallScheme₂} {f' : A ⟶ Sp O'}
    {n : ℕ} {t : Fin n → Γ(A, ⊤)} (hA : IsAff f' t) (Φ' : Fib O' K' f') : IsAffine Φ'.S ∧ IsNoetherian Φ'.S := by
  have hS := hA.bc Φ'.sqS
  have : IsAffineHom Φ'.fS := hS.isAffineHom
  have : IsAffine Φ'.S := isAffine_of_isAffineHom Φ'.fS
  obtain ⟨φ, hφ⟩ := IsAff.iso (isAff_spec (ResidueField O') (Fin n)) hS
  have : IsNoetherian (Spec (CommRingCat.of (MvPolynomial (Fin n) (ResidueField O')))) :=
    isNoetherian_Spec.2 inferInstance
  have : IsLocallyNoetherian Φ'.S := isLocallyNoetherian_of_isOpenImmersion φ
  exact ⟨inferInstance, {}⟩
end QuasiSeparatedAffineNoetherian
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [Field Λ] (l : ℕ)
theorem fibStep (hG : ProjectiveChartGeometry l) (hI : IntegralMapPullbackInvariance Λ) (hT : TowerDescentConstructibleDual Λ l) (N : ℕ) (ih : ∀ M < N, NearbyCyclesConstructibleInDim Λ l M) : ChartFibreNearbyConstructible Λ l N := by
  intro hN O K _ _ _ _ _ hl hv hnf Φ O' K' _ _ _ _ _ hl' hv' hnf' σ B x hB
  obtain ⟨-, -, hQ, -⟩ := hG O K hl hv hnf N
  have hQG : IsQuasiCompactSeparated Φ.G := QuasiSeparatedAffineNoetherian.qcqs_genericFibre Φ
  have : IsQuasiCompactSeparated σ.V := IsQuasiCompactSeparated.of_isAffine
  have : IsQuasiCompactSeparated σ.W := IsQuasiCompactSeparated.of_isAffine
  have : IsQuasiCompactSeparated σ.G := IsQuasiCompactSeparated.of_isAffine
  obtain ⟨hSa, hSn⟩ := QuasiSeparatedAffineNoetherian.noeth_S σ.aff σ.Φ'
  have : IsQuasiCompactSeparated σ.Φ'.S := IsQuasiCompactSeparated.of_isAffine
  have s1 : IsPullback (pullback.fst Φ.g σ.c) (pullback.snd Φ.g σ.c) Φ.g σ.c := IsPullback.of_hasPullback _ _
  have : IsAffineHom Φ.g := MorphismProperty.of_isPullback (P := @IsAffineHom) Φ.sqG.flip inferInstance
  have : IsAffineHom (pullback.snd Φ.g σ.c) := MorphismProperty.of_isPullback (P := @IsAffineHom) s1 ‹_›
  have : IsQuasiCompactSeparated (pullback Φ.g σ.c) := IsQuasiCompactSeparated.of_hom (pullback.snd Φ.g σ.c)
  let hW : σ.G ⟶ pullback Φ.g σ.c := pullback.lift σ.h (σ.g ≫ σ.b) (by rw [Category.assoc, σ.sq.w])
  have e1 : hW ≫ pullback.fst Φ.g σ.c = σ.h := pullback.lift_fst _ _ _
  have e2 : hW ≫ pullback.snd Φ.g σ.c = σ.g ≫ σ.b := pullback.lift_snd _ _ _
  have s2 : IsPullback hW σ.g (pullback.snd Φ.g σ.c) σ.b :=
    IsPullback.of_right (h₁₂ := pullback.fst Φ.g σ.c) (h₂₂ := σ.c) (v₁₃ := Φ.g) (by rw [e1]; exact σ.sq.flip) e2 s1
  obtain ⟨a, -, ha, -⟩ := hB.1
  obtain ⟨φ1, hb1⟩ := exists_isBC s1 x.φ (DerivedArrowOver.cartesianArrow (pullback.fst Φ.g σ.c) B) (DerivedArrowOver.cartesianArrow σ.c x.B₁)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp1 : φ1.IsPush := baseChangeAlong_etale (Λ := Λ) Φ.g σ.c φ1 x.φ _ _ hb1 ⟨a, ha⟩ x.hφ
  have hB1 : Bdd ((derivedEtalePullback Λ (pullback.fst Φ.g σ.c)).obj B) := (DerivedArrowOver.cart_isCartesianOfDegree _ B).bdd ⟨a, ha⟩
  obtain ⟨φ2, hb2⟩ := exists_isBC s2 φ1 (DerivedArrowOver.cartesianArrow hW _) (DerivedArrowOver.cartesianArrow σ.b ((derivedEtalePullback Λ σ.c).obj x.B₁))
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp2 : φ2.IsPush := bcAlong_of_isProEt (Λ := Λ) (pullback.snd Φ.g σ.c) σ.b σ.pro φ2 φ1 _ _ hb2 hB1 hp1
  have hcart2 : ((DerivedArrowOver.cartesianArrow σ.b ((derivedEtalePullback Λ σ.c).obj x.B₁)).comp (DerivedArrowOver.cartesianArrow σ.c x.B₁) (σ.b ≫ σ.c) 0).IsCartesianOfDegree :=
    (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  have htot : ((DerivedArrowOver.cartesianArrow σ.γ x.B₀).comp x.χ (σ.γ ≫ Φ.i) 0).IsCartesianOfDegree := (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp x.hχ _ _
  obtain ⟨α, hα⟩ := (hcart2.bij (σ.Φ'.i ≫ σ.ν) (σ.γ ≫ Φ.i) (by rw [σ.wγ]; simp) 0 0 (by omega) _).2
    ((DerivedArrowOver.cartesianArrow σ.γ x.B₀).comp x.χ (σ.γ ≫ Φ.i) 0)
  have hαc : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by simp only at hα; rw [hα]; exact htot) hcart2
  let xσ : NearbyCyclesData σ.g (σ.Φ'.i ≫ σ.ν) ((derivedEtalePullback Λ hW).obj ((derivedEtalePullback Λ (pullback.fst Φ.g σ.c)).obj B)) := ⟨_, φ2, hp2, _, α, hαc⟩
  have hBσ : Bdd ((derivedEtalePullback Λ hW).obj ((derivedEtalePullback Λ (pullback.fst Φ.g σ.c)).obj B)) := (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hB1
  have hcB : ((DerivedArrowOver.cartesianArrow σ.νG ((derivedEtalePullback Λ hW).obj ((derivedEtalePullback Λ (pullback.fst Φ.g σ.c)).obj B))).comp
      ((DerivedArrowOver.cartesianArrow hW _).comp (DerivedArrowOver.cartesianArrow (pullback.fst Φ.g σ.c) B) σ.h 0 e1) (σ.νG ≫ σ.h) 0).IsCartesianOfDegree :=
    (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _) _ _
  have : QuasiCompact (σ.νG ≫ σ.h) := QuasiSeparatedAffineNoetherian.qc_of_fac _ σ.facG
  have hB'' := (EtaleDuality.cd Λ).cart _ _ hcB hB
  obtain ⟨a2, -, ha2, -⟩ := hB''.1
  obtain ⟨L1, φy, -, hφy⟩ := DerivedArrowOver.exists_push σ.Φ'.g
    ((derivedEtalePullback Λ σ.νG).obj ((derivedEtalePullback Λ hW).obj ((derivedEtalePullback Λ (pullback.fst Φ.g σ.c)).obj B))) a2
  let y : NearbyCyclesData σ.Φ'.g σ.Φ'.i _ := ⟨L1, φy, hφy, _, DerivedArrowOver.cartesianArrow σ.Φ'.i L1, DerivedArrowOver.cart_isCartesianOfDegree _ _⟩
  have hyc : IsConstructibleComplex y.B₀ := ih (N - 1) (by omega) O' K' hl' hv' hnf' σ.f' σ.t' σ.aff σ.Φ' _ y hB''
  obtain ⟨a3, ha3⟩ := hφy.bdd ⟨a2, ha2⟩
  obtain ⟨L2, φν, -, hφν⟩ := DerivedArrowOver.exists_push σ.ν L1 a3
  have hint := hI σ.ν σ.Φ'.i σ.uni φν ⟨a3, ha3⟩ hφν
  let x' : NearbyCyclesData (σ.νG ≫ σ.g) (σ.Φ'.i ≫ σ.ν) _ :=
    ⟨L2, φy.comp φν (σ.νG ≫ σ.g) 0 σ.w.symm, hφy.comp hφν _ _, _, _, hint⟩
  obtain ⟨T⟩ := EtaleDuality.tensorDataExists_holds Λ
  exact (hT T σ.νG σ.g (σ.Φ'.i ≫ σ.ν) ⟨σ.tow⟩).1 (DerivedArrowOver.cartesianArrow σ.νG _) x' xσ (DerivedArrowOver.cart_isCartesianOfDegree _ _) hBσ hyc
theorem ncCons [Coef Λ l 1] (hG : ProjectiveChartGeometry l) (h4 : GlC Λ l) (hI : IntegralMapPullbackInvariance Λ) (hT : TowerDescentConstructibleDual Λ l) : NearbyCyclesConstructible Λ l :=
  nearbyCyclesConstructible_of_finite_of_fibres Λ l hG h4 (projectiveNearbyCohomologyFinite₂ Λ l hG) (fibStep Λ l hG hI hT)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ProjectiveTraitFibres
variable {Λ : Type} [Field Λ]
def projSpaceTraitFibres (O K : Type) [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] (N : ℕ) : Fib O K (ProjSpace.π O N) where
  G := pullback (ProjSpace.π O N) (specMapOfRingHom₂ (algebraMap O K))
  g := pullback.fst _ _
  fG := pullback.snd _ _
  sqG := IsPullback.of_hasPullback _ _
  S := pullback (ProjSpace.π O N) (specMapOfRingHom₂ (residue O))
  i := pullback.fst _ _
  fS := pullback.snd _ _
  sqS := IsPullback.of_hasPullback _ _
theorem qcqs_projSpace_genericFibre (O K : Type) [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] (N : ℕ) : IsQuasiCompactSeparated (projSpaceTraitFibres O K N).G := by
  have h1 : AlgebraicGeometry.QuasiCompact (pullback.snd (ProjSpace.π O N) (specMapOfRingHom₂ (algebraMap O K))) :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.QuasiCompact) (IsPullback.of_hasPullback _ _) inferInstance
  have h2 : IsSeparated (pullback.snd (ProjSpace.π O N) (specMapOfRingHom₂ (algebraMap O K))) :=
    MorphismProperty.of_isPullback (P := @IsSeparated) (IsPullback.of_hasPullback _ _) inferInstance
  refine ⟨?_, ⟨?_⟩⟩
  · exact @QuasiCompact.compactSpace_of_compactSpace _ _ (pullback.snd (ProjSpace.π O N) (specMapOfRingHom₂ (algebraMap O K))) h1 _
  · show IsSeparated (terminal.from (pullback (ProjSpace.π O N) (specMapOfRingHom₂ (algebraMap O K))))
    rw [← terminal.comp_from (pullback.snd (ProjSpace.π O N) (specMapOfRingHom₂ (algebraMap O K)))]
    infer_instance
theorem nearbyCyclesDualityAffineDim_of_projective (Λ : Type) [Field Λ] (l : ℕ) [hc : Coef Λ l 1] (N : ℕ) (h : NearbyCycleDualityReduction.NearbyCyclesDualityProjective Λ l N) :
    NearbyCycleDualityReduction.NearbyCyclesDualityAffineDim Λ l N := by
  intro T O K _ _ _ _ _ hl hv hf A f t hA Φ E B π x hE hB hπ
  obtain ⟨j, hj, hjf⟩ := ProjectiveSpaceSmoothCharts.chart_of_isAff O N f t hA
  let ΦP := projSpaceTraitFibres O K N
  have hGw : (Φ.g ≫ j) ≫ ProjSpace.π O N = Φ.fG ≫ specMapOfRingHom₂ (algebraMap O K) := by
    rw [Category.assoc, hjf]; exact Φ.sqG.w
  let jG : Φ.G ⟶ ΦP.G := pullback.lift (Φ.g ≫ j) Φ.fG hGw
  have hSw : (Φ.i ≫ j) ≫ ProjSpace.π O N = Φ.fS ≫ specMapOfRingHom₂ (residue O) := by
    rw [Category.assoc, hjf]; exact Φ.sqS.w
  let jS : Φ.S ⟶ ΦP.S := pullback.lift (Φ.i ≫ j) Φ.fS hSw
  have sqG : IsPullback jG Φ.g ΦP.g j := by
    refine IsPullback.of_right (h₁₂ := ΦP.fG) (v₁₃ := specMapOfRingHom₂ (algebraMap O K)) (h₂₂ := ProjSpace.π O N) ?_
      (pullback.lift_fst _ _ _) ΦP.sqG.flip
    have e1 : jG ≫ ΦP.fG = Φ.fG := pullback.lift_snd _ _ _
    rw [e1, hjf]; exact Φ.sqG.flip
  have sqS : IsPullback jS Φ.i ΦP.i j := by
    refine IsPullback.of_right (h₁₂ := ΦP.fS) (v₁₃ := specMapOfRingHom₂ (residue O)) (h₂₂ := ProjSpace.π O N) ?_
      (pullback.lift_fst _ _ _) ΦP.sqS.flip
    have e1 : jS ≫ ΦP.fS = Φ.fS := pullback.lift_snd _ _ _
    rw [e1, hjf]; exact Φ.sqS.flip
  have : IsOpenImmersion jG := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqG.flip hj
  have : IsOpenImmersion jS := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqS.flip hj
  have hEb : Bdd E := by obtain ⟨⟨a, -, ha, -⟩, -⟩ := hE; exact ⟨a, ha⟩
  have hBb : Bdd B := by obtain ⟨⟨a, -, ha, -⟩, -⟩ := hB; exact ⟨a, ha⟩
  obtain ⟨B', bb, hbb, hbge, -⟩ := exists_isExt0 jG B
  obtain ⟨aE, haE⟩ := hEb
  obtain ⟨E', ee, -, hee⟩ := DerivedArrowOver.exists_push jG E aE
  have hEb : Bdd E := ⟨aE, haE⟩
  have hw : (DerivedArrowOver.u jG : DerivedArrowOver jG 0 (done Λ Φ.G) (done Λ ΦP.G)).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
  obtain ⟨πP, hov, hdP⟩ := (fm2 T (fm1 T)).ext0 jG π (DerivedArrowOver.u jG) ee bb hw hee hbb hπ
  have := qcqs_projSpace_genericFibre O K N
  have : IsAlgClosed K := (inferInstance : Trait O K).cl
  have hft : LocallyOfFiniteType (ProjSpace.π O N) := by
    have := ProjectiveSpaceSmoothCharts.smoothOfRelativeDimension_projSpace O N
    infer_instance
  have : LocallyOfFiniteType ΦP.fG := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) ΦP.sqG hft
  have hlK : (l : K) ≠ 0 := Nat.cast_ne_zero.2 hc.pr.ne_zero
  have hE' : IsConstructibleComplex E' := mainF6 Λ l K hlK ΦP.fG jG ee hee hE
  have hB' : IsConstructibleComplex B' := (cd Λ).ext0 jG bb hbb hB
  have hE'b : Bdd E' := hee.bdd hEb
  have hB'b : Bdd B' := by obtain ⟨a, ha⟩ := hBb; exact ⟨a, hbge a ha⟩
  have hωb : Bdd (done Λ ΦP.G) := bounded_single₂ _
  obtain ⟨xP⟩ := NearbyCyclePairingExistence.nearbyPairing_ex T (fm1 T) ΦP.g ΦP.i πP hωb hE'b hB'b
  have hdual := h T O K hl hv hf ΦP πP xP hE' hB' hdP
  have hSq : jS ≫ ΦP.i = Φ.i ≫ j := pullback.lift_fst _ _ _
  obtain ⟨w₀, e₀, b₀, hw₀, he₀, hb₀, hov₀⟩ := NearbyCyclePairingExistence.nearbyPairing_restrict_etale T sqG hSq (DerivedArrowOver.u jG) ee bb hw
    (hee.isCartesianOfDegree_open hEb) hbb.1 hωb hE'b hB'b hov x xP
  exact T.et jS x.π₀ xP.π₀ w₀ e₀ b₀ hw₀ he₀ hb₀ hov₀ hdual
end ProjectiveTraitFibres
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ProjectiveNearbyDuality
variable (Λ : Type) [Field Λ] (l : ℕ)
def ChartFibrePairingPerfect (N : ℕ) : Prop := 0 < N → ∀ (T : DerivedTensorData Λ), ForallValuationTraits l fun O K _ _ _ _ => ∀ (Φ : Fib O K (ProjSpace.π O N))
  (O' K' : Type) [CommRing O'] [Field K'] [CharZero K'] [Algebra O' K'] [Trait O' K'], IsUnit (l : O') →
  PreValuationRing O' → ¬ IsField O' → ∀ (σ : GaussPointFibre l N O' K' Φ) ⦃E B : D Λ Φ.G⦄
  (π : DerivedArrowOver (𝟙 Φ.G) 0 (done Λ Φ.G) (T.ten E B)) (x : NP T Φ.g Φ.i π), IsConstructibleComplex E → IsConstructibleComplex B → T.IsDual π →
  ∀ π', T.PairingLiesOver π' x.π₀ (DerivedArrowOver.cartesianArrow σ.γ x.o.B₀) (DerivedArrowOver.cartesianArrow σ.γ x.e.B₀) (DerivedArrowOver.cartesianArrow σ.γ x.b.B₀) → T.IsDual π'
def NearbyPairingInjective (N : ℕ) : Prop := ∀ (T : DerivedTensorData Λ), ForallValuationTraits l fun O K _ _ _ _ => ∀ (Φ : Fib O K (ProjSpace.π O N)) ⦃E B : D Λ Φ.G⦄
  (π : DerivedArrowOver (𝟙 Φ.G) 0 (done Λ Φ.G) (T.ten E B)) (x : NP T Φ.g Φ.i π), IsConstructibleComplex E → IsConstructibleComplex B → T.IsDual π →
  ∀ m y, T.toHom x.π₀ m y = 0 → y = 0
def NearbyCohomologyCount (N : ℕ) : Prop := ∀ (T : DerivedTensorData Λ), ForallValuationTraits l fun O K _ _ _ _ => ∀ (Φ : Fib O K (ProjSpace.π O N)) ⦃E B : D Λ Φ.G⦄
  (π : DerivedArrowOver (𝟙 Φ.G) 0 (done Λ Φ.G) (T.ten E B)) (x : NP T Φ.g Φ.i π), IsConstructibleComplex E → IsConstructibleComplex B → T.IsDual π →
  ∀ m, Nat.card (EtaleHypercohomology x.e.B₀ m) = Nat.card (EtaleHypercohomology x.b.B₀ (2 * N - m))
variable {Λ} {l}
theorem unit_o [Coef Λ l 1] (hL : SmoothLocalAcyclicity Λ l) {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
    (hl : IsUnit (l : O)) (hv : PreValuationRing O) (hnf : ¬ IsField O) {N : ℕ}
    (hsm : SmoothOfRelativeDimension N (ProjSpace.π O N)) (hQ : IsQuasiCompactSeparated (PP O N)) (Φ : Fib O K (ProjSpace.π O N))
    (o : NearbyCyclesData Φ.g Φ.i (done Λ Φ.G)) : ∃ u : DerivedArrowOver (𝟙 Φ.S) 0 o.B₀ (done Λ Φ.S), u.IsCartesianOfDegree := by
  have : Smooth (ProjSpace.π O N) := SmoothOfRelativeDimension.smooth N _
  have hp : (DerivedArrowOver.u Φ.g : DerivedArrowOver Φ.g 0 (done Λ Φ.G) (done Λ (PP O N))).IsPush := hL O K hl hv hnf (ProjSpace.π O N) Φ
  obtain ⟨d, hd, -⟩ := NearbyCyclePairingExistence.push_uniq o.φ _ o.hφ hp
  have hc : (o.χ.comp d Φ.i 0).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.comp o.hχ hd _ _
  obtain ⟨u, hu⟩ := ((DerivedArrowOver.cst_isCartesianOfDegree (f := Φ.i) _).bij (𝟙 Φ.S) Φ.i (by simp) 0 0 (by omega) o.B₀).2 (o.χ.comp d Φ.i 0)
  refine ⟨u, DerivedArrowOver.IsCartesianOfDegree.of_comp (by simp : 𝟙 Φ.S ≫ Φ.i = Φ.i) (by omega : (0 : ℤ) + 0 = 0) ?_ (DerivedArrowOver.cst_isCartesianOfDegree _)⟩
  simp only at hu
  rw [hu]; exact hc
variable (Λ) (l) in
theorem projDual [Coef Λ l 1] (hG : ProjectiveChartGeometry l) (h5 : GlD Λ l) (hI : IntegralMapPullbackInvariance Λ) (hT : TowerDescentConstructibleDual Λ l) (hL : SmoothLocalAcyclicity Λ l)
    (hC : NearbyCyclesConstructible Λ l) (N : ℕ) (hF : ChartFibrePairingPerfect Λ l N) (hJ : NearbyPairingInjective Λ l N) (hK : NearbyCohomologyCount Λ l N) : NearbyCycleDualityReduction.NearbyCyclesDualityProjective Λ l N := by
  intro T O K _ _ _ _ _ hl hv hnf Φ E B π x hE hB hπ
  obtain ⟨-, hsm, hQ, hcov⟩ := hG O K hl hv hnf N
  obtain ⟨O', K', _, _, _, _, _, ι, _, σ, hl', hv', hnf', h0, hc⟩ := hcov Φ
  obtain ⟨hgood, hproj⟩ := SpecialFibreGood.good_S (Λ := Λ) hl hsm Φ
  have : IsAlgClosed (ResidueField O) := Trait.cl' (K := K)
  have hlk : (l : ResidueField O) ≠ 0 := by
    have := (hl.map (residue O)).ne_zero
    rwa [map_natCast] at this
  have hPC := projCons Λ l hG (glC_holds Λ l) N (projectiveNearbyCohomologyFinite₂ Λ l hG N) (fibStep Λ l hG hI hT N fun M _ => hC M)
  have hE0 : IsConstructibleComplex x.e.B₀ := hPC O K hl hv hnf Φ E x.e hE
  have hB0 : IsConstructibleComplex x.b.B₀ := hPC O K hl hv hnf Φ B x.b hB
  obtain ⟨u, hu⟩ := unit_o hL hl hv hnf hsm hQ Φ x.o
  refine h5 T (ResidueField O) hlk Φ.fS N hgood hproj ι (fun i => (σ i).Φ'.S) (fun i => (σ i).γ)
    (fun i => (σ i).facS) hc x.π₀ u hu hE0 hB0 (fun i π' hov => ?_) (hJ T O K hl hv hnf Φ π x hE hB hπ)
    (hK T O K hl hv hnf Φ π x hE hB hπ)
  rcases Nat.eq_zero_or_pos N with hN | hN
  · exact ((h0 hN).false i).elim
  · exact hF hN T O K hl hv hnf Φ O' K' hl' hv' hnf' (σ i) π x hE hB hπ π' hov
end ProjectiveNearbyDuality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ProjectiveNearbyDualityStep
variable (Λ : Type) [Field Λ] (l : ℕ)
theorem cntD [Coef Λ l 1] (N : ℕ) : ProjectiveNearbyDuality.NearbyCohomologyCount Λ l N := by
  intro T O K _ _ _ _ _ hl hv hnf Φ E B π x hE hB hπ m
  have hsm := ProjectiveSpaceSmoothCharts.smoothOfRelativeDimension_projSpace O N
  obtain ⟨hgood, hproj⟩ := GenericFibreCohomologyBijective.good_G (Λ := Λ) hl hsm Φ
  have : IsAlgClosed K := Trait.cl (O := O)
  have hlk : (l : K) ≠ 0 := by
    have := (hl.map (algebraMap O K)).ne_zero
    rwa [map_natCast] at this
  have := finite_coef Λ l
  obtain ⟨t, ht, -⟩ := EtaleCohomologyTheory.poincare (Λ := Λ) hlk N
  have perf : PerfOn Set.univ (t Φ.fG) := fun B a b _ _ _ i j h => ht Φ.fG hgood B a b i j h
  have : Finite (EtaleHypercohomology B (2 * N - m)) := EtaleDuality.fin Λ l K hlk Φ.fG hproj B hB (2 * N - m)
  have hc := PairingPullbackLimit.card_cohomology_eq_of_isDual T (fm1 T) (t Φ.fG) perf π hπ hB.1 m (2 * N - m) (by omega)
  have hEb : Bdd E := by obtain ⟨⟨a, -, ha, -⟩, -⟩ := hE; exact ⟨a, ha⟩
  have hBb : Bdd B := by obtain ⟨⟨a, -, ha, -⟩, -⟩ := hB; exact ⟨a, ha⟩
  have He := GenericFibreCohomologyBijective.nearbyCycles_cohomology_bijective hl Φ x.e hEb m
  have Hb := GenericFibreCohomologyBijective.nearbyCycles_cohomology_bijective hl Φ x.b hBb (2 * N - m)
  rw [← Nat.card_congr (Equiv.ofBijective _ He.1), Nat.card_congr (Equiv.ofBijective _ He.2), hc,
    ← Nat.card_congr (Equiv.ofBijective _ Hb.2), Nat.card_congr (Equiv.ofBijective _ Hb.1)]
end ProjectiveNearbyDualityStep
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace DualityInjectivity
variable {Λ : Type} [Field Λ]
theorem act_zero' {X Y : SmallScheme₂} {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (h : m + n = k) :
    φ.act (0 : EtaleHypercohomology L n) k h = 0 := (φ.actLinearMap n k h).map_zero
theorem zero_act' {X Y : SmallScheme₂} {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (c : EtaleHypercohomology L n) (h : m + n = k) :
    (0 : DerivedArrowOver f m K L).act c k h = 0 := by
  simpa using DerivedArrowOver.smul_act (0 : Λ) (0 : DerivedArrowOver f m K L) c h
variable (Λ) (l : ℕ)
theorem nearbyPairingInjective₂ [Coef Λ l 1] (N : ℕ) : ProjectiveNearbyDuality.NearbyPairingInjective Λ l N := by
  intro T O K _ _ _ _ _ hl hv hnf Φ E B π x hE hB hπ m y hy
  have hsm := ProjectiveSpaceSmoothCharts.smoothOfRelativeDimension_projSpace O N
  obtain ⟨hgood, -⟩ := GenericFibreCohomologyBijective.good_G (Λ := Λ) hl hsm Φ
  have : IsAlgClosed K := Trait.cl (O := O)
  have hlk : (l : K) ≠ 0 := by
    have := (hl.map (algebraMap O K)).ne_zero
    rwa [map_natCast] at this
  obtain ⟨t, ht, -⟩ := EtaleCohomologyTheory.poincare (Λ := Λ) hlk N
  have hEb : Bdd E := by obtain ⟨⟨a, -, ha, -⟩, -⟩ := hE; exact ⟨a, ha⟩
  have hBb : Bdd B := by obtain ⟨⟨a, -, ha, -⟩, -⟩ := hB; exact ⟨a, ha⟩
  have hωb : Bdd (done Λ Φ.G) := bounded_single₂ _
  have He := GenericFibreCohomologyBijective.nearbyCycles_cohomology_bijective hl Φ x.e hEb m
  have Hb := GenericFibreCohomologyBijective.nearbyCycles_cohomology_bijective hl Φ x.b hBb (2 * N - m)
  have Ho := GenericFibreCohomologyBijective.nearbyCycles_cohomology_bijective hl Φ x.o hωb (2 * N)
  obtain ⟨c, rfl⟩ := He.1.2 y
  have key : ∀ c' : EtaleHypercohomology x.b.B₁ (2 * N - m), (T.toHom x.π₁ m c).act c' (2 * N) (by omega) = 0 := by
    intro c'
    apply Ho.1.1
    have h1 := (fm1 T).toHomOver x.π₀ x.π₁ x.o.χ x.e.χ x.b.χ x.ov₀ m c
    simp only at hy
    rw [hy, DerivedArrowOver.zero_comp] at h1
    simp only
    rw [act_zero', DerivedArrowOver.act_act (ef := Φ.i) (a := 2 * N) (b := 2 * N) (d := m) x.o.χ (T.toHom x.π₁ m c) c' (by simp)
      (by omega) (by omega) (by omega), ← h1,
      zero_act']
  have hz : T.toHom π m (x.e.φ.act c m) = 0 := by
    obtain ⟨⟨a, b, ha, hb⟩, -⟩ := hB
    apply (ht Φ.fG hgood B a b (2 * N - m) m (by omega)).1
    simp only
    ext b'
    obtain ⟨c', rfl⟩ := Hb.2.2 b'
    simp only [LinearMap.comp_apply]
    have h2 := (fm1 T).toHomOver π x.π₁ x.o.φ x.e.φ x.b.φ x.ov₁ m c
    show t Φ.fG ((T.toHom π m (x.e.φ.act c m)).act (x.b.φ.act c' (2 * N - m)) (2 * N)) =
      t Φ.fG ((0 : DerivedArrowOver (𝟙 Φ.G) m (done Λ Φ.G) B).act (x.b.φ.act c' (2 * N - m)) (2 * N))
    rw [zero_act', DerivedArrowOver.act_act (ef := Φ.g) (a := 2 * N - m) (b := 2 * N) (d := m) _ x.b.φ c' (by simp) (by omega)
      (by omega) (by omega), h2, ← DerivedArrowOver.act_act (ef := Φ.g) (a := 2 * N) (b := 2 * N) (d := m) x.o.φ (T.toHom x.π₁ m c) c'
      (by simp) (by omega) (by omega) (by omega), key, act_zero']
  have hz0 : x.e.φ.act c m = 0 := (fm1 T).toHom_bij π m hπ |>.1 (hz.trans (map_zero _).symm)
  have hc0 : c = 0 := He.2.1 (hz0.trans (act_zero' _ _).symm)
  subst hc0
  exact act_zero' _ _
end DualityInjectivity
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace DualityComparisonTransport
variable {Λ : Type} [Field Λ]
theorem cmp_ex {S' S : SmallScheme₂} {γ : S' ⟶ S} {K₁ K₂ : D Λ S'} {K : D Λ S} (a₁ : DerivedArrowOver γ 0 K₁ K) (a₂ : DerivedArrowOver γ 0 K₂ K)
    (h₁ : a₁.IsCartesianOfDegree) (h₂ : a₂.IsCartesianOfDegree) : ∃ d : DerivedArrowOver (𝟙 S') 0 K₁ K₂, d.IsCartesianOfDegree ∧ d.comp a₂ γ 0 = a₁ := by
  obtain ⟨d, hd⟩ := (h₂.bij (𝟙 S') γ (by simp) 0 0 (by omega) K₁).2 a₁
  simp only at hd
  exact ⟨d, DerivedArrowOver.IsCartesianOfDegree.of_comp (by simp : 𝟙 S' ≫ γ = γ) (by omega : (0 : ℤ) + 0 = 0) (by rw [hd]; exact h₁) h₂, hd⟩
theorem dual_tr (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) {S' S : SmallScheme₂} {γ : S' ⟶ S} {ω₁ E₁ B₁ ω₂ E₂ B₂ : D Λ S'} {ω E B : D Λ S}
    (π₁ : DerivedArrowOver (𝟙 S') 0 ω₁ (T.ten E₁ B₁)) (π₂ : DerivedArrowOver (𝟙 S') 0 ω₂ (T.ten E₂ B₂)) (π₀ : DerivedArrowOver (𝟙 S) 0 ω (T.ten E B))
    (w₁ : DerivedArrowOver γ 0 ω₁ ω) (e₁ : DerivedArrowOver γ 0 E₁ E) (b₁ : DerivedArrowOver γ 0 B₁ B) (w₂ : DerivedArrowOver γ 0 ω₂ ω) (e₂ : DerivedArrowOver γ 0 E₂ E) (b₂ : DerivedArrowOver γ 0 B₂ B)
    (hw₁ : w₁.IsCartesianOfDegree) (he₁ : e₁.IsCartesianOfDegree) (hb₁ : b₁.IsCartesianOfDegree) (hw₂ : w₂.IsCartesianOfDegree) (he₂ : e₂.IsCartesianOfDegree) (hb₂ : b₂.IsCartesianOfDegree)
    (ov1 : T.PairingLiesOver π₁ π₀ w₁ e₁ b₁) (ov2 : T.PairingLiesOver π₂ π₀ w₂ e₂ b₂) (hd : T.IsDual π₁) : T.IsDual π₂ := by
  obtain ⟨dw, hdw, hw⟩ := cmp_ex w₁ w₂ hw₁ hw₂
  obtain ⟨de, hde, he⟩ := cmp_ex e₁ e₂ he₁ he₂
  obtain ⟨db, hdb, hb⟩ := cmp_ex b₁ b₂ hb₁ hb₂
  obtain ⟨ρ, hρ, -⟩ := h1.overExists π₂ dw de db hde hdb
  have hc := h1.overComp₂ (by simp : 𝟙 S' ≫ γ = γ) ρ π₂ π₀ dw de db w₂ e₂ b₂ hρ ov2
  rw [hw, he, hb] at hc
  have e : ρ = π₁ := (h1.overExists π₀ w₁ e₁ b₁ he₁ hb₁).unique hc ov1
  subst e
  exact NearbyPairingOverLevels.isDual_of_cartesian_over_id T ρ π₂ dw de db hdw hde hdb hρ hd
end DualityComparisonTransport
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FibrewiseDuality
variable (Λ : Type) [Field Λ] (l : ℕ)
theorem chartFibrePairingPerfect_of_lower_dim [Coef Λ l 1] (hG : ProjectiveChartGeometry l) (hI : IntegralMapPullbackInvariance Λ) (hT : TowerDescentConstructibleDual Λ l) (hL : SmoothLocalAcyclicity Λ l) (hC : NearbyCyclesConstructible Λ l) (N : ℕ)
    (ih : ∀ m, m < N → NearbyCycleDualityReduction.NearbyCyclesDualityAffineDim Λ l m) : ProjectiveNearbyDuality.ChartFibrePairingPerfect Λ l N := by
  intro hN T O K _ _ _ _ _ hl hv hnf Φ O' K' _ _ _ _ _ hl' hv' hnf' σ E B π x hE hB hπ π' hov
  have h1 := fm1 T
  obtain ⟨-, hsm, hQ, -⟩ := hG O K hl hv hnf N
  have hQG : IsQuasiCompactSeparated Φ.G := QuasiSeparatedAffineNoetherian.qcqs_genericFibre Φ
  have : IsQuasiCompactSeparated σ.V := IsQuasiCompactSeparated.of_isAffine
  have : IsQuasiCompactSeparated σ.W := IsQuasiCompactSeparated.of_isAffine
  have : IsQuasiCompactSeparated σ.G := IsQuasiCompactSeparated.of_isAffine
  obtain ⟨hSa, hSn⟩ := QuasiSeparatedAffineNoetherian.noeth_S σ.aff σ.Φ'
  have : IsQuasiCompactSeparated σ.Φ'.S := IsQuasiCompactSeparated.of_isAffine
  have s1 : IsPullback (pullback.fst Φ.g σ.c) (pullback.snd Φ.g σ.c) Φ.g σ.c := IsPullback.of_hasPullback _ _
  have : IsAffineHom Φ.g := MorphismProperty.of_isPullback (P := @IsAffineHom) Φ.sqG.flip inferInstance
  have : IsAffineHom (pullback.snd Φ.g σ.c) := MorphismProperty.of_isPullback (P := @IsAffineHom) s1 ‹_›
  have : IsQuasiCompactSeparated (pullback Φ.g σ.c) := IsQuasiCompactSeparated.of_hom (pullback.snd Φ.g σ.c)
  let hW : σ.G ⟶ pullback Φ.g σ.c := pullback.lift σ.h (σ.g ≫ σ.b) (by rw [Category.assoc, σ.sq.w])
  have e1 : hW ≫ pullback.fst Φ.g σ.c = σ.h := pullback.lift_fst _ _ _
  have e2 : hW ≫ pullback.snd Φ.g σ.c = σ.g ≫ σ.b := pullback.lift_snd _ _ _
  have s2 : IsPullback hW σ.g (pullback.snd Φ.g σ.c) σ.b :=
    IsPullback.of_right (h₁₂ := pullback.fst Φ.g σ.c) (h₂₂ := σ.c) (v₁₃ := Φ.g) (by rw [e1]; exact σ.sq.flip) e2 s1
  have hEb : Bdd E := by obtain ⟨⟨a, -, ha, -⟩, -⟩ := hE; exact ⟨a, ha⟩
  have hBb : Bdd B := by obtain ⟨⟨a, -, ha, -⟩, -⟩ := hB; exact ⟨a, ha⟩
  have bQE : Bdd ((derivedEtalePullback Λ (pullback.fst Φ.g σ.c)).obj E) := (DerivedArrowOver.cart_isCartesianOfDegree _ E).bdd hEb
  have bQB : Bdd ((derivedEtalePullback Λ (pullback.fst Φ.g σ.c)).obj B) := (DerivedArrowOver.cart_isCartesianOfDegree _ B).bdd hBb
  obtain ⟨πQ, hπQ, -⟩ := h1.overExists π (DerivedArrowOver.u (pullback.fst Φ.g σ.c)) (DerivedArrowOver.cartesianArrow _ E) (DerivedArrowOver.cartesianArrow _ B)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨xQ⟩ := NearbyCyclePairingExistence.nearbyPairing_ex T h1 (pullback.snd Φ.g σ.c) (σ.Φ'.i ≫ σ.ν ≫ σ.b) πQ (bounded_single₂ _) bQE bQB
  have hS1 : σ.γ ≫ Φ.i = (σ.Φ'.i ≫ σ.ν ≫ σ.b) ≫ σ.c := by rw [σ.wγ]; simp only [Category.assoc]
  obtain ⟨w₀, e₀, b₀, hw₀, he₀, hb₀, ov0⟩ := NearbyCycleEtaleRestriction.nearbyPairing_restrict_of_baseChange T (baseChangeAlong_etale (Λ := Λ) Φ.g σ.c) s1 hS1 (DerivedArrowOver.u _)
    (DerivedArrowOver.cartesianArrow _ E) (DerivedArrowOver.cartesianArrow _ B) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (bounded_single₂ _) hEb hBb hπQ xQ x
  have bGE : Bdd ((derivedEtalePullback Λ hW).obj ((derivedEtalePullback Λ (pullback.fst Φ.g σ.c)).obj E)) := (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd bQE
  have bGB : Bdd ((derivedEtalePullback Λ hW).obj ((derivedEtalePullback Λ (pullback.fst Φ.g σ.c)).obj B)) := (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd bQB
  obtain ⟨πG, hπG, -⟩ := h1.overExists πQ (DerivedArrowOver.u hW) (DerivedArrowOver.cartesianArrow hW _) (DerivedArrowOver.cartesianArrow hW _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨xσ⟩ := NearbyCyclePairingExistence.nearbyPairing_ex T h1 σ.g (σ.Φ'.i ≫ σ.ν) πG (bounded_single₂ _) bGE bGB
  have hS2 : 𝟙 σ.Φ'.S ≫ (σ.Φ'.i ≫ σ.ν ≫ σ.b) = (σ.Φ'.i ≫ σ.ν) ≫ σ.b := by simp
  obtain ⟨w₀', e₀', b₀', hw₀', he₀', hb₀', ov0'⟩ := NearbyCycleEtaleRestriction.nearbyPairing_restrict_of_baseChange T
    (bcAlong_of_isProEt (Λ := Λ) (pullback.snd Φ.g σ.c) σ.b σ.pro) s2 hS2 (DerivedArrowOver.u hW) (DerivedArrowOver.cartesianArrow hW _) (DerivedArrowOver.cartesianArrow hW _)
    (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (bounded_single₂ _) bQE bQB hπG xσ xQ
  have ovc := h1.overComp₂ (by simp : 𝟙 σ.Φ'.S ≫ σ.γ = σ.γ) xσ.π₀ xQ.π₀ x.π₀ w₀' e₀' b₀' w₀ e₀ b₀ ov0' ov0
  suffices hdσ : T.IsDual xσ.π₀ from DualityComparisonTransport.dual_tr T h1 xσ.π₀ π' x.π₀ _ _ _ _ _ _
    (DerivedArrowOver.IsCartesianOfDegree.comp hw₀' hw₀ _ _) (DerivedArrowOver.IsCartesianOfDegree.comp he₀' he₀ _ _) (DerivedArrowOver.IsCartesianOfDegree.comp hb₀' hb₀ _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) ovc hov hdσ
  have bGE' := (DerivedArrowOver.cart_isCartesianOfDegree σ.νG ((derivedEtalePullback Λ hW).obj ((derivedEtalePullback Λ (pullback.fst Φ.g σ.c)).obj E))).bdd bGE
  have bGB' := (DerivedArrowOver.cart_isCartesianOfDegree σ.νG ((derivedEtalePullback Λ hW).obj ((derivedEtalePullback Λ (pullback.fst Φ.g σ.c)).obj B))).bdd bGB
  obtain ⟨π'G, hπ'G, -⟩ := h1.overExists πG (DerivedArrowOver.u σ.νG) (DerivedArrowOver.cartesianArrow σ.νG _) (DerivedArrowOver.cartesianArrow σ.νG _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨y⟩ := NearbyCyclePairingExistence.nearbyPairing_ex T h1 σ.Φ'.g σ.Φ'.i π'G (bounded_single₂ _) bGE' bGB'
  have : QuasiCompact (σ.νG ≫ σ.h) := QuasiSeparatedAffineNoetherian.qc_of_fac _ σ.facG
  have hcE : ((DerivedArrowOver.cartesianArrow σ.νG ((derivedEtalePullback Λ hW).obj ((derivedEtalePullback Λ (pullback.fst Φ.g σ.c)).obj E))).comp
      ((DerivedArrowOver.cartesianArrow hW _).comp (DerivedArrowOver.cartesianArrow (pullback.fst Φ.g σ.c) E) σ.h 0 e1) (σ.νG ≫ σ.h) 0).IsCartesianOfDegree :=
    (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _) _ _
  have hcB : ((DerivedArrowOver.cartesianArrow σ.νG ((derivedEtalePullback Λ hW).obj ((derivedEtalePullback Λ (pullback.fst Φ.g σ.c)).obj B))).comp
      ((DerivedArrowOver.cartesianArrow hW _).comp (DerivedArrowOver.cartesianArrow (pullback.fst Φ.g σ.c) B) σ.h 0 e1) (σ.νG ≫ σ.h) 0).IsCartesianOfDegree :=
    (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _) _ _
  have hE' := (EtaleDuality.cd Λ).cart _ _ hcE hE
  have hB' := (EtaleDuality.cd Λ).cart _ _ hcB hB
  obtain ⟨hgoodG, -⟩ := GenericFibreCohomologyBijective.good_G (Λ := Λ) hl hsm Φ
  have : IsLocallyNoetherian Φ.G := GoodSchemeFinitenessProperties.isLocallyNoetherian_of_good hgoodG
  have hDP := (GoodSchemeFinitenessProperties.fac_dp (fm2 T h1) (EtaleDuality.cd Λ) (stProEt T h1 (EtaleDuality.limHom Λ)) (σ.νG ≫ σ.h) σ.facG).2
  have ov1 := h1.overComp₂ e1 πG πQ π (DerivedArrowOver.u hW) (DerivedArrowOver.cartesianArrow hW _) (DerivedArrowOver.cartesianArrow hW _) (DerivedArrowOver.u _) (DerivedArrowOver.cartesianArrow _ E) (DerivedArrowOver.cartesianArrow _ B)
    hπG hπQ
  have ov2 := h1.overComp₂ rfl π'G πG π (DerivedArrowOver.u σ.νG) (DerivedArrowOver.cartesianArrow σ.νG _) (DerivedArrowOver.cartesianArrow σ.νG _) _ _ _ hπ'G ov1
  have hdG : T.IsDual π'G := hDP π'G π _ _ _ ((DerivedArrowOver.cst_isCartesianOfDegree _).comp ((DerivedArrowOver.cst_isCartesianOfDegree _).comp (DerivedArrowOver.cst_isCartesianOfDegree _) _ _) _ _)
    hcE hcB ov2 (bounded_single₂ _) hB hπ
  have hdy : T.IsDual y.π₀ := ih (N - 1) (by omega) T O' K' hl' hv' hnf' σ.f' σ.t' σ.aff σ.Φ' π'G y hE' hB' hdG
  obtain ⟨Lo, φo, ho, co⟩ := NearbyCyclePairingPush.push_ex hI σ.ν σ.uni (bounded_single₂ _) y.o
  obtain ⟨Le, φe, he, ce⟩ := NearbyCyclePairingPush.push_ex hI σ.ν σ.uni bGE' y.e
  obtain ⟨Lb, φb, hb, cb⟩ := NearbyCyclePairingPush.push_ex hI σ.ν σ.uni bGB' y.b
  obtain ⟨π₁', hπ₁'⟩ := (ho 0 0 (by omega) (T.ten Le Lb)).2 (y.π₁.comp (T.tn φe φb) σ.ν 0)
  let x' := NearbyCyclePairingPush.nearbyPairingPush T h1 σ.w.symm y Lo Le Lb φo φe φb ho he hb co ce cb π₁' hπ₁'.symm
  obtain ⟨κ, hκ, -⟩ := NearbyCyclesData.can_existsUnique x'.o xσ.o (DerivedArrowOver.u σ.νG)
  have : Smooth (ProjSpace.π O N) := SmoothOfRelativeDimension.smooth N _
  have hpP : (DerivedArrowOver.u Φ.g : DerivedArrowOver Φ.g 0 (done Λ Φ.G) (done Λ (PP O N))).IsPush := hL O K hl hv hnf (ProjSpace.π O N) Φ
  have bc1 : IsBC (DerivedArrowOver.u (pullback.snd Φ.g σ.c)) (DerivedArrowOver.u Φ.g) (DerivedArrowOver.u (pullback.fst Φ.g σ.c)) (DerivedArrowOver.u σ.c) (Λ := Λ) :=
    ⟨s1, DerivedArrowOver.cst_isCartesianOfDegree _, DerivedArrowOver.cst_isCartesianOfDegree _, by rw [DerivedArrowOver.cst_comp _ s1.w.symm, DerivedArrowOver.cst_comp _ rfl]⟩
  have hp1 := baseChangeAlong_etale (Λ := Λ) Φ.g σ.c _ _ _ _ bc1 (bounded_single₂ _) hpP
  have bc2 : IsBC (DerivedArrowOver.u σ.g) (DerivedArrowOver.u (pullback.snd Φ.g σ.c)) (DerivedArrowOver.u hW) (DerivedArrowOver.u σ.b) (Λ := Λ) :=
    ⟨s2, DerivedArrowOver.cst_isCartesianOfDegree _, DerivedArrowOver.cst_isCartesianOfDegree _, by rw [DerivedArrowOver.cst_comp _ s2.w.symm, DerivedArrowOver.cst_comp _ rfl]⟩
  have hpg := bcAlong_of_isProEt (Λ := Λ) (pullback.snd Φ.g σ.c) σ.b σ.pro _ _ _ _ bc2 (bounded_single₂ _) hp1
  have : IsAffineHom σ.f' := σ.aff.isAffineHom
  have : IsAffine σ.A := isAffine_of_isAffineHom σ.f'
  have : IsQuasiCompactSeparated σ.A := IsQuasiCompactSeparated.of_isAffine
  have := σ.aff.smooth
  have : Smooth σ.f' := SmoothOfRelativeDimension.smooth (N - 1) _
  have hpg₁ : (DerivedArrowOver.u σ.Φ'.g : DerivedArrowOver σ.Φ'.g 0 (done Λ σ.Φ'.G) (done Λ σ.A)).IsPush := hL O' K' hl' hv' hnf' σ.f' σ.Φ'
  have hκc : κ.IsCartesianOfDegree := NearbyCyclePairingPush.nearbyCycles_canonicalArrow_isCartesian σ.w.symm xσ.o y.o Lo φo ho co hpg hpg₁ κ hκ
  have bdc : ∀ {X Y : SmallScheme₂} (f : X ⟶ Y) (L : D Λ Y), Bd L → Bd ((derivedEtalePullback Λ f).obj L) := by
    intro X Y f L ⟨a, b, ha, hb⟩
    exact ⟨a, b, EtaleCohomologyTheory.IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree f L) a a (by omega), EtaleCohomologyTheory.IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree f L) b b (by omega)⟩
  have : IsAffineHom σ.Φ'.g := MorphismProperty.of_isPullback (P := @IsAffineHom) σ.Φ'.sqG.flip inferInstance
  have : IsAffine σ.Φ'.G := isAffine_of_isAffineHom σ.Φ'.g
  have hdone : IsConstructibleComplex (done Λ σ.Φ'.G) := (EtaleDuality.cd Λ).done σ.Φ'.G
  have := hSn
  exact (hT T σ.νG σ.g (σ.Φ'.i ≫ σ.ν) ⟨σ.tow⟩).2 πG π'G (DerivedArrowOver.u σ.νG) (DerivedArrowOver.cartesianArrow σ.νG _) (DerivedArrowOver.cartesianArrow σ.νG _) x' xσ κ
    (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (bounded_single₂ _) (bdc _ _ (bdc _ _ hE.1))
    (bdc _ _ (bdc _ _ hB.1)) hπ'G hκ hκc (hC (N - 1) O' K' hl' hv' hnf' σ.f' σ.t' σ.aff σ.Φ' _ y.o hdone)
    (hC (N - 1) O' K' hl' hv' hnf' σ.f' σ.t' σ.aff σ.Φ' _ y.e hE')
    (hC (N - 1) O' K' hl' hv' hnf' σ.f' σ.t' σ.aff σ.Φ' _ y.b hB') hdy
end FibrewiseDuality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace NearbyDualityFromFibres
variable (Λ : Type) [Field Λ] (l : ℕ)
theorem ncDual_of_fib [Coef Λ l 1] (hG : ProjectiveChartGeometry l) (h5 : GlD Λ l) (hI : IntegralMapPullbackInvariance Λ) (hT : TowerDescentConstructibleDual Λ l) (hL : SmoothLocalAcyclicity Λ l)
    (hC : NearbyCyclesConstructible Λ l) (hF : ∀ N, (∀ m, m < N → NearbyCycleDualityReduction.NearbyCyclesDualityAffineDim Λ l m) → ProjectiveNearbyDuality.ChartFibrePairingPerfect Λ l N) : NearbyCyclesCommuteDuality Λ l :=
  NearbyCycleDualityReduction.ncDual_of_steps Λ l (fun N h => ProjectiveTraitFibres.nearbyCyclesDualityAffineDim_of_projective Λ l N h) fun N ih =>
    ProjectiveNearbyDuality.projDual Λ l hG h5 hI hT hL hC N (hF N ih) (DualityInjectivity.nearbyPairingInjective₂ Λ l N) (ProjectiveNearbyDualityStep.cntD Λ l N)
end NearbyDualityFromFibres
variable (Λ : Type) [Field Λ] (l : ℕ)
theorem ncDual [Coef Λ l 1] (hG : ProjectiveChartGeometry l) (h5 : GlD Λ l) (hI : IntegralMapPullbackInvariance Λ) (hT : TowerDescentConstructibleDual Λ l) (hL : SmoothLocalAcyclicity Λ l)
    (hC : NearbyCyclesConstructible Λ l) : NearbyCyclesCommuteDuality Λ l :=
  NearbyDualityFromFibres.ncDual_of_fib Λ l hG h5 hI hT hL hC fun N ih => FibrewiseDuality.chartFibrePairingPerfect_of_lower_dim Λ l hG hI hT hL hC N ih
end NearbyCycles
end
end
