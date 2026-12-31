import Gln.Results.AllFields.ProperCorrespondences.Steps
import Gln.Results.Clauses.EtaleCohomology.Mixed.OpenClosedFunctors
import Gln.Results.Clauses.EtaleCohomology.Mixed.RelativeCohomologyFunctoriality
import Gln.Results.Clauses.EtaleCohomology.Mixed.LongExactSequence
import Gln.Results.Clauses.EtaleCohomology.Mixed.ChangeOfCoefficients
import Gln.Results.Clauses.EtaleCohomology.Mixed.Excision
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExcisionTowers
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExtTransport
import Gln.Results.Clauses.EtaleCohomology.Mixed.InverseLimits
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.ProperBaseChange

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function DirectSum TensorProduct EtaleCohomologyTheory MainClauses.ArithmeticGeometry.Mixed
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.ProperChow

open Chow (H pull Total pullTotal)

namespace Square

section

variable {G : Type} {ℓ : ℕ} [Fact ℓ.Prime] {A B C D : Tower G ℓ}

theorem tri {u v w} (hu : A.IsHom B u) (hv : B.IsHom C v) (h : ∀ n x, w n x = v n (u n x)) (x) : A.spaceMap C w x = B.spaceMap C v (A.spaceMap B u x) := by
  obtain rfl : w = fun n => v n ∘ₗ u n := funext fun n => LinearMap.ext (h n)
  exact LinearMap.congr_fun (TowerLimits.comp_space hu hv) x

theorem sq {u v u' v'} (hu : A.IsHom B u) (hv : B.IsHom D v) (hu' : A.IsHom C u') (hv' : C.IsHom D v') (h : ∀ n x, v n (u n x) = v' n (u' n x)) (x) :
    B.spaceMap D v (A.spaceMap B u x) = C.spaceMap D v' (A.spaceMap C u' x) :=
  (tri (w := fun n => v n ∘ₗ u n) hu hv (fun _ _ => rfl) x).symm.trans (tri hu' hv' h x)

theorem bij {u} (hu : A.IsHom B u) (h : ∀ n, Bijective (u n)) : Bijective (A.spaceMap B u) := by
  refine ⟨TowerLimits.inj hu fun n => (h n).1, TowerLimits.surj hu (fun n y => ?_) fun n => (h n).2⟩
  have : Subsingleton {x // u n x = y} := ⟨fun a b => Subtype.ext ((h n).1 (a.2.trans b.2.symm))⟩
  infer_instance

theorem zero (h : ∀ n, Subsingleton (A.M n)) : Subsingleton A.space.V :=
  have : Subsingleton A.lim := ⟨fun _ _ => Subtype.ext (funext fun n => (h n).elim _ _)⟩
  inferInstanceAs (Subsingleton (ℚ_[ℓ] ⊗[ℤ_[ℓ]] A.lim))

theorem pi_inj {ι : Type} [Finite ι] {B : ι → Tower G ℓ} {u : ∀ a n, A.M n →ₗ[ℤ_[ℓ]] (B a).M n} (hu : ∀ a, A.IsHom (B a) (u a))
    (h : ∀ n x, (∀ a, u a n x = 0) → x = 0) : ((∀ a, (B a).IsFinite) → A.IsFinite) ∧ ∀ x, (∀ a, A.spaceMap (B a) (u a) x = 0) → x = 0 := by
  have := TowerLimits.flat (ℓ := ℓ)
  refine ⟨fun hB n => ?_, fun x hx => ?_⟩
  · have := fun a => hB a n
    exact Finite.of_injective (LinearMap.pi fun a => u a n) ((injective_iff_map_eq_zero _).2 fun x hx => h n x fun a => congrFun hx a)
  · refine TowerLimits.pi_inj (S := ℚ_[ℓ]) (fun a => A.limMap (B a) (u a)) (fun y hy => Subtype.ext (funext fun n => h n _ fun a => ?_)) x hx
    rw [← TowerLimits.hom_app (hu a), hy a]
    rfl

end

section

variable {K : Type} [Field K] {A B : ℕ → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]

theorem graded (g : ∀ i, A i →ₗ[K] B i) (x : ⨁ i, A i) (m : ℕ) : toModule K ℕ _ (fun i => lof K ℕ B i ∘ₗ g i) x m = g m (x m) := by
  have : component K ℕ B m ∘ₗ toModule K ℕ _ (fun i => lof K ℕ B i ∘ₗ g i) = g m ∘ₗ component K ℕ A m := by
    refine DirectSum.linearMap_ext K fun i => LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, toModule_lof, component.of]
    split_ifs with h
    · subst h
      rfl
    · exact (map_zero _).symm
  exact LinearMap.congr_fun this x

theorem lift {N : ℕ} (h : ∀ i, N < i → Subsingleton (A i)) (x : ∀ i, A i) : ∃ y : ⨁ i, A i, ∀ i, y i = x i := by
  refine ⟨DirectSum.mk A (Finset.range (N + 1)) fun i => x i, fun i => ?_⟩
  by_cases hi : i ∈ Finset.range (N + 1)
  · exact DirectSum.mk_apply_of_mem hi
  · exact (h i (by simpa using hi)).elim _ _

end

section

variable {Λ : Type} [CommRing Λ] {X Y T : Scheme.{0}}

theorem properBaseChange_map {n : ℕ} [Tor Λ n] {R : Type} [CommRing R] (u : IsUnit (n : R)) (f : X ⟶ Sp R) [IsProper f] (π : Y ⟶ X) [IsProper (π ≫ f)] : UniversalPushforwardBaseChange Λ π := by
  have h : UniversalPushforwardBaseChange Λ (π ≫ f) := Proper.pbc u _
  have : IsClosedImmersion (pullback.lift π (𝟙 Y) (Category.id_comp _).symm ≫ pullback.snd f (π ≫ f)) := by
    rw [pullback.lift_snd]
    infer_instance
  have := IsClosedImmersion.of_comp (pullback.lift π (𝟙 Y) (Category.id_comp _).symm) (pullback.snd f (π ≫ f))
  have k := (universalPushforwardBaseChange_integral (Λ := Λ) (pullback.lift π (𝟙 Y) (Category.id_comp _).symm)).comp (h.bc (IsPullback.of_hasPullback f (π ≫ f)).flip)
  rwa [pullback.lift_fst] at k

theorem triple {c : Y ⟶ T} (hc : IsClosedImmersion c) {U V' V : T.Opens} (hU : (U : Set T) = Set.range c) (d : Disjoint U V') (hV : V = U ⊔ V') : IsTriple c V' V ⊤ := by
  have le : U ≤ V := le_sup_left.trans hV.ge
  have le' : V' ≤ V := le_sup_right.trans hV.ge
  refine ⟨hc, Set.ext fun x => ⟨fun hx => ⟨le' hx, fun h => ?_⟩, fun hx => (TopologicalSpace.Opens.mem_sup.1 (hV.le hx.1)).resolve_left fun h => hx.2 (hU.le h)⟩,
    (top_le_iff.1 fun z _ => le (hU.ge ⟨z, rfl⟩)).symm⟩
  have : x ∈ (⊥ : T.Opens) := d.le_bot ⟨hU.ge h, hx⟩
  exact this.elim

theorem part {c : Y ⟶ T} (hc : IsClosedImmersion c) {U : T.Opens} (hU : (U : Set T) = Set.range c) (M : ModuleCat.{0} Λ) (i : ℕ) : Bijective (RelativeEtaleCohomology₂.pull c U ⊤ M i) := by
  obtain ⟨δ, hδ⟩ := longExactSequence_of_openClosedFunctorLaws subs (hrs subs) Λ
  obtain ⟨e, e', -⟩ := ((hδ c _ _ _ (triple hc hU disjoint_bot_right (sup_bot_eq U).symm)).1 M).2 i
  have z (n) := (hrs subs Λ).bot (⊥ : T.Opens) M n rfl
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => (e' y).1 (Subsingleton.elim _ _)⟩
  obtain ⟨y, rfl⟩ := (e x).1 hx
  rw [Subsingleton.elim y 0, map_zero]

theorem level {ι : Type} {Z : ι → Scheme.{0}} {c : ∀ a, Z a ⟶ T} (hc : ∀ a, IsClosedImmersion (c a)) {U : ι → T.Opens} (hU : ∀ a, (U a : Set T) = Set.range (c a))
    (d : ∀ a b, a ≠ b → Disjoint (U a) (U b)) (M : ModuleCat.{0} Λ) (i : ℕ) (S : Finset ι) :
    ∀ V, V = S.sup U → ∀ x : RelativeEtaleCohomology₂ V M i, (∀ a ∈ S, RelativeEtaleCohomology₂.pull (c a) V ⊤ M i x = 0) → x = 0 := by
  classical
  obtain ⟨δ, hδ⟩ := longExactSequence_of_openClosedFunctorLaws subs (hrs subs) Λ
  induction S using Finset.induction_on with
  | empty => exact fun V hV x _ => ((hrs subs Λ).bot V M i (hV.trans Finset.sup_empty)).elim _ _
  | insert a S ha ih =>
    intro V hV x hx
    have e : V = U a ⊔ S.sup U := hV.trans Finset.sup_insert
    obtain ⟨y, rfl⟩ := ((((hδ (c a) _ _ _ (triple (hc a) (hU a) (Finset.disjoint_sup_right.2 fun b hb => d a b fun e => ha (e ▸ hb)) e)).1 M).2 i).1 x).1
      (hx a (Finset.mem_insert_self a S))
    have : y = 0 := ih _ rfl y fun b hb => (congrArg (RelativeEtaleCohomology₂.pull · (S.sup U) ⊤ M i y) (Category.comp_id (c b)).symm).trans
      (((hrs subs Λ).pull_comp (𝟙 T) (c b) _ V ⊤ M i y (le_sup_right.trans e.ge) le_top).trans (hx b (Finset.mem_insert_of_mem hb)))
    rw [this, map_zero]

variable {n : ℕ} {Z : Fin n → Scheme.{0}}

theorem cover (t : (∐ Z : Scheme.{0})) : ∃ a z, Sigma.ι Z a z = t := by
  obtain ⟨⟨a, z⟩, rfl⟩ := (sigmaMk Z).surjective t
  exact ⟨a, z, (sigmaMk_mk Z a z).symm⟩

theorem sigma (i : ∀ a, Z a ⟶ X) (hi : ∀ a, IsClosedImmersion (i a)) (d : ∀ a b, a ≠ b → Disjoint (Set.range (i a)) (Set.range (i b))) :
    IsClosedImmersion (Sigma.desc i) ∧ Set.range (Sigma.desc i) = ⋃ a, Set.range (i a) ∧ ∀ a, IsClosedImmersion (Sigma.ι Z a) := by
  have ap (a) (z : Z a) : Sigma.desc i (Sigma.ι Z a z) = i a z := by rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
  have im (C : Set (∐ Z : Scheme.{0})) : Sigma.desc i '' C = ⋃ a, i a '' (Sigma.ι Z a ⁻¹' C) := by
    refine Set.ext fun x => ⟨?_, fun h => ?_⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨a, z, rfl⟩ := cover t
      exact Set.mem_iUnion.2 ⟨a, z, ht, (ap a z).symm⟩
    · obtain ⟨a, z, hz, rfl⟩ := Set.mem_iUnion.1 h
      exact ⟨_, hz, ap a z⟩
  have : SurjectiveOnStalks (Sigma.desc i) := IsZariskiLocalAtSource.sigmaDesc (P := @SurjectiveOnStalks) fun a => (hi a).toSurjectiveOnStalks
  have cl : IsClosedImmersion (Sigma.desc i) := by
    refine ⟨.of_continuous_injective_isClosedMap (Sigma.desc i).continuous (fun s t h => ?_) fun C hC => ?_⟩
    · obtain ⟨a, z, rfl⟩ := cover s
      obtain ⟨b, w, rfl⟩ := cover t
      rw [ap, ap] at h
      obtain rfl : a = b := by_contra fun ne => Set.disjoint_left.1 (d a b ne) ⟨z, rfl⟩ ⟨w, h.symm⟩
      rw [(i a).isClosedEmbedding.injective h]
    · rw [im]
      exact isClosed_iUnion_of_finite fun a => (i a).isClosedEmbedding.isClosedMap _ (hC.preimage (Sigma.ι Z a).continuous)
  refine ⟨cl, ?_, fun a => ?_⟩
  · simpa using im Set.univ
  · have : IsClosedImmersion (Sigma.ι Z a ≫ Sigma.desc i) := by
      rw [Sigma.ι_comp_desc]
      exact hi a
    exact .of_comp_isClosedImmersion _ (Sigma.desc i)

end

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime] {X X' Y T : Scheme.{0}}

def rel (U : X.Opens) (i : ℕ) : Tower Empty ℓ where
  M n := .of ℤ_[ℓ] (RelativeEtaleCohomology₂ U (Zn ℓ n) i)
  red h := RelativeEtaleCohomology₂.map _ (Zn.r h) i
  act g := g.elim

def cohomologyTower (X : Scheme.{0}) (i : ℕ) : Tower Empty ℓ where
  M n := .of ℤ_[ℓ] (TorsionEtaleCohomology ℓ X n i)
  red h := red _ h i
  act g := g.elim

def relativePullback (γ : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (i n : ℕ) : (rel ℓ U i).M n →ₗ[ℤ_[ℓ]] (rel ℓ V i).M n := RelativeEtaleCohomology₂.pull γ U V (Zn ℓ n) i

def cohomologyPullback (γ : Y ⟶ X) (i n : ℕ) : (cohomologyTower ℓ X i).M n →ₗ[ℤ_[ℓ]] (cohomologyTower ℓ Y i).M n := ConstantSheafCohomology.pull γ (Zn ℓ n) i

def comparisonMap (X : Scheme.{0}) (i n : ℕ) : (rel ℓ (⊤ : X.Opens) i).M n →ₗ[ℤ_[ℓ]] (cohomologyTower ℓ X i).M n := RelativeEtaleCohomology₂.forget ⊤ (Zn ℓ n) i

theorem comparisonMap_relativePullback (γ : Y ⟶ X) (i n y) : comparisonMap ℓ Y i n (relativePullback ℓ γ ⊤ ⊤ i n y) = cohomologyPullback ℓ γ i n (comparisonMap ℓ X i n y) := (hrs subs _).forget_pull γ ⊤ ⊤ (Zn ℓ n) i y le_top

theorem lf_bijective (X : Scheme.{0}) (i n) : Bijective (comparisonMap ℓ X i n) := (hrs subs _).top (⊤ : X.Opens) (Zn ℓ n) i rfl

theorem lawful (U : X.Opens) (i) : (rel ℓ U i).Lawful where
  refl n x := (congrArg (RelativeEtaleCohomology₂.map _ · i x) (zn_r_refl n)).trans ((hrs subs _).map_id _ _ i x)
  trans h h' x := ((hrs subs _).map_comp _ _ _ i x).symm.trans (congrArg (RelativeEtaleCohomology₂.map _ · i x) (zn_r_comp h h'))
  act g := g.elim

theorem cohomologyTower_lawful (X : Scheme.{0}) (i) : (cohomologyTower ℓ X i).Lawful :=
  ⟨fun n x => torsionCohomology_red_refl n i x, fun h h' x => torsionCohomology_red_red h h' i x, fun g => g.elim⟩

theorem hom (γ : Y ⟶ X) {U V} (e : γ ⁻¹ᵁ U ≤ V) (i) : (rel ℓ U i).IsHom (rel ℓ V i) (relativePullback ℓ γ U V i) :=
  ⟨lawful ℓ _ _, lawful ℓ _ _, fun r x => ((hrs subs _).pull_map _ _ _ (Zn.r r) i x e).symm, fun g => g.elim⟩

theorem he_isHom_lh (γ : Y ⟶ X) (i) : (cohomologyTower ℓ X i).IsHom (cohomologyTower ℓ Y i) (cohomologyPullback ℓ γ i) :=
  ⟨cohomologyTower_lawful ℓ _ _, cohomologyTower_lawful ℓ _ _, fun r x => (ConstantSheafCohomology.pull_map γ (Zn.r r) i x).symm, fun g => g.elim⟩

theorem forget (X : Scheme.{0}) (i) : (rel ℓ (⊤ : X.Opens) i).IsHom (cohomologyTower ℓ X i) (comparisonMap ℓ X i) :=
  ⟨lawful ℓ _ _, cohomologyTower_lawful ℓ _ _, fun r x => ((hrs subs _).forget_map _ (Zn.r r) i x).symm, fun g => g.elim⟩

def limEquiv (X : Scheme.{0}) (i : ℕ) : (cohomologyTower ℓ X i).lim ≃ₗ[ℤ_[ℓ]] IntegralAdicCohomology ℓ X i :=
  LinearEquiv.ofEq _ _ (Submodule.ext fun x => Tr.mem_lim ℓ (cohomologyTower ℓ X i) x)

def spaceEquiv (X : Scheme.{0}) (i : ℕ) : (cohomologyTower ℓ X i).space.V ≃ₗ[ℚ_[ℓ]] H ℓ X i := LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ (limEquiv ℓ X i)

theorem spaceEquiv_pull (γ : Y ⟶ X) (i : ℕ) (x) :
    spaceEquiv ℓ Y i ((cohomologyTower ℓ X i).spaceMap (cohomologyTower ℓ Y i) (cohomologyPullback ℓ γ i) x) = pull γ i (spaceEquiv ℓ X i x) :=
  Tr.base_comm ℓ (limEquiv ℓ X i) (limEquiv ℓ Y i) ((cohomologyTower ℓ X i).limMap (cohomologyTower ℓ Y i) (cohomologyPullback ℓ γ i)) (ReciprocityAllWeights.EtaleCohomologyOfVarieties.integralCohomologyPullback ℓ γ i)
    (fun y => Subtype.ext (funext fun n => (TowerLimits.hom_app (he_isHom_lh ℓ γ i) y n).trans (ReciprocityAllWeights.EtaleCohomologyOfVarieties.Functor.integralCohomologyPullback_apply γ i n (limEquiv ℓ X i y)).symm)) x

abbrev R (U : X.Opens) (i : ℕ) : Type := (rel ℓ U i).space.V

def P (γ : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (i : ℕ) : R ℓ U i →ₗ[ℚ_[ℓ]] R ℓ V i := (rel ℓ U i).spaceMap (rel ℓ V i) (relativePullback ℓ γ U V i)

def IsLevelwiseFinite (U : X.Opens) : Prop := ∀ i, (rel ℓ U i).IsFinite

variable {ℓ}

theorem isLevelwiseFinite_top (h : AllFin ℓ X) : IsLevelwiseFinite ℓ (⊤ : X.Opens) := fun i n =>
  have := h n i
  Finite.of_injective (β := TorsionEtaleCohomology ℓ X n i) _ ((hrs subs _).top (⊤ : X.Opens) (Zn ℓ n) i rfl).1

theorem P_comp {γ : Y ⟶ X} {δ : T ⟶ Y} {t : T ⟶ X} (e : δ ≫ γ = t) {U V W} (h : γ ⁻¹ᵁ U ≤ V) (h' : δ ⁻¹ᵁ V ≤ W) (i x) :
    P ℓ δ V W i (P ℓ γ U V i x) = P ℓ t U W i x := by
  subst e
  exact (tri (hom ℓ γ h i) (hom ℓ δ h' i) (fun n y => (hrs subs _).pull_comp γ δ U V W (Zn ℓ n) i y h h') x).symm

theorem bot (i) : Subsingleton (R ℓ (⊥ : X.Opens) i) := zero fun n => (hrs subs _).bot _ (Zn ℓ n) i rfl

theorem part' {c : Y ⟶ T} (hc : IsClosedImmersion c) {U : T.Opens} (hU : (U : Set T) = Set.range c) (i : ℕ) : Bijective (P ℓ c U ⊤ i) :=
  bij (hom ℓ c le_top i) fun n => part hc hU (Zn ℓ n) i

theorem level₀ {ι : Type} [Fintype ι] {Z : ι → Scheme.{0}} {c : ∀ a, Z a ⟶ T} (hc : ∀ a, IsClosedImmersion (c a)) {U : ι → T.Opens} (hU : ∀ a, (U a : Set T) = Set.range (c a))
    (d : ∀ a b, a ≠ b → Disjoint (U a) (U b)) (hT : ⊤ = Finset.univ.sup U) (i n : ℕ) (x) (hx : ∀ a, relativePullback ℓ (c a) ⊤ ⊤ i n x = 0) : x = 0 :=
  level hc hU d (Zn ℓ n) i Finset.univ ⊤ hT x fun a _ => hx a

theorem excision (f : X ⟶ Spec (.of Qb)) [IsProper f] (β : X' ⟶ X) [IsProper (β ≫ f)] (W : X.Opens) (iso : IsIso (β ∣_ W)) (i) : Bijective (P ℓ β W (β ⁻¹ᵁ W) i) := by
  have : IsQuasiCompactSeparated (Spec (.of Qb)) := ⟨inferInstance, inferInstance⟩
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  refine bij (hom ℓ β le_rfl i) fun n => ?_
  have T := Over.transfer (chg subs (hrs subs)) ℓ β W _ rfl i n
  have k (m : ℕ) := exc subs (hrs subs) (ZMod (ℓ ^ (m + 1))) β W
    (properBaseChange_map (n := ℓ ^ (m + 1)) (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (pow_ne_zero _ hℓ.out.ne_zero))) f β) iso (ModuleCat.of _ (ZMod (ℓ ^ (m + 1)))) i
  exact ⟨T.1 fun m => (k m).1, T.2 fun m => (k m).2⟩

variable (ℓ) in
theorem sequence₀ : ∃ δ : ∀ {Z X : Scheme.{0}} (_ : Z ⟶ X) (V : X.Opens) (m n : ℕ), (rel ℓ (⊤ : Z.Opens) m).M n →ₗ[ℤ_[ℓ]] (rel ℓ V (m + 1)).M n,
    ∀ {Z X : Scheme.{0}} (i : Z ⟶ X) (V), IsTriple i V ⊤ ⊤ → (∀ m, (rel ℓ (⊤ : Z.Opens) m).IsHom (rel ℓ V (m + 1)) (δ i V m)) ∧
      (∀ n, Function.Injective (relativePullback ℓ (𝟙 X) V ⊤ 0 n) ∧ ∀ m, Exact (relativePullback ℓ (𝟙 X) V ⊤ m n) (relativePullback ℓ i ⊤ ⊤ m n) ∧ Exact (relativePullback ℓ i ⊤ ⊤ m n) (δ i V m n) ∧
        Exact (δ i V m n) (relativePullback ℓ (𝟙 X) V ⊤ (m + 1) n)) ∧
      ∀ {Z₁ X₁ : Scheme.{0}} (i₁ : Z₁ ⟶ X₁) (V₁), IsTriple i₁ V₁ ⊤ ⊤ → ∀ (γ : X₁ ⟶ X) (ζ : Z₁ ⟶ Z), ζ ≫ i = i₁ ≫ γ → γ ⁻¹ᵁ V ≤ V₁ →
        ∀ m n x, δ i₁ V₁ m n (relativePullback ℓ ζ ⊤ ⊤ m n x) = relativePullback ℓ γ V V₁ (m + 1) n (δ i V m n x) := by
  obtain ⟨δ, hδ⟩ := longExactSequence_of_openClosedFunctorLaws subs (hrs subs) ℤ_[ℓ]
  refine ⟨fun i V m n => δ i V ⊤ ⊤ (Zn ℓ n) m, fun i V t => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hδ i V ⊤ ⊤ t
  refine ⟨fun m => ⟨lawful ℓ _ _, lawful ℓ _ _, fun r x => ?_, fun g => g.elim⟩, fun n => ⟨?_, fun m => ?_⟩, fun i₁ V₁ t₁ γ ζ w h m n y => ?_⟩
  · exact (h₂ (Zn.r r) m x).symm
  · exact (h₁ (Zn ℓ n)).1
  · exact (h₁ (Zn ℓ n)).2 m
  · exact h₃ i₁ V₁ ⊤ ⊤ t₁ γ ζ w le_top h (Zn ℓ n) m y

attribute [local irreducible] rel cohomologyTower relativePullback cohomologyPullback comparisonMap spaceEquiv Tower.spaceMap Tower.space EtaleCohomologyTheory.W

variable (ℓ) in
theorem top : ∃ φ : ∀ (X : Scheme.{0}) (i : ℕ), R ℓ (⊤ : X.Opens) i ≃ₗ[ℚ_[ℓ]] H ℓ X i, ∀ {X Y : Scheme.{0}} (γ : Y ⟶ X) (i x), φ Y i (P ℓ γ ⊤ ⊤ i x) = pull γ i (φ X i x) := by
  refine ⟨fun X i => (LinearEquiv.ofBijective _ (bij (forget ℓ X i) (lf_bijective ℓ X i))).trans (spaceEquiv ℓ X i), fun {X Y} γ i x => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply, ← spaceEquiv_pull, P,
    sq (hom ℓ γ le_top i) (forget ℓ Y i) (forget ℓ X i) (he_isHom_lh ℓ γ i) (comparisonMap_relativePullback ℓ γ i) x]

theorem level' {ι : Type} [Fintype ι] {Z : ι → Scheme.{0}} {c : ∀ a, Z a ⟶ T} (hc : ∀ a, IsClosedImmersion (c a)) {U : ι → T.Opens} (hU : ∀ a, (U a : Set T) = Set.range (c a))
    (d : ∀ a b, a ≠ b → Disjoint (U a) (U b)) (hT : ⊤ = Finset.univ.sup U) :
    ((∀ a, IsLevelwiseFinite ℓ (⊤ : (Z a).Opens)) → IsLevelwiseFinite ℓ (⊤ : T.Opens)) ∧ ∀ i x, (∀ a, P ℓ (c a) ⊤ ⊤ i x = 0) → x = 0 := by
  have k (i) := pi_inj (A := rel ℓ (⊤ : T.Opens) i) (B := fun a => rel ℓ (⊤ : (Z a).Opens) i) (u := fun a => relativePullback ℓ (c a) ⊤ ⊤ i) (fun a => hom ℓ (c a) le_top i)
    (level₀ hc hU d hT i)
  exact ⟨fun h i => (k i).1 fun a => h a i, fun i => (k i).2⟩

variable (ℓ) in
theorem sequence : ∃ δ : ∀ {Z X : Scheme.{0}} (_ : Z ⟶ X) (V : X.Opens) (n : ℕ), R ℓ (⊤ : Z.Opens) n →ₗ[ℚ_[ℓ]] R ℓ V (n + 1),
    ∀ {Z X : Scheme.{0}} (i : Z ⟶ X) (V), IsTriple i V ⊤ ⊤ →
      (IsLevelwiseFinite ℓ (⊤ : X.Opens) → IsLevelwiseFinite ℓ (⊤ : Z.Opens) → ∀ n, Exact (P ℓ (𝟙 X) V ⊤ n) (P ℓ i ⊤ ⊤ n) ∧ Exact (P ℓ i ⊤ ⊤ n) (δ i V n) ∧ Exact (δ i V n) (P ℓ (𝟙 X) V ⊤ (n + 1))) ∧
      ∀ {Z₁ X₁ : Scheme.{0}} (i₁ : Z₁ ⟶ X₁) (V₁), IsTriple i₁ V₁ ⊤ ⊤ → ∀ (γ : X₁ ⟶ X) (ζ : Z₁ ⟶ Z), ζ ≫ i = i₁ ≫ γ → γ ⁻¹ᵁ V ≤ V₁ →
        ∀ n x, δ i₁ V₁ n (P ℓ ζ ⊤ ⊤ n x) = P ℓ γ V V₁ (n + 1) (δ i V n x) := by
  obtain ⟨δ, hδ⟩ := sequence₀ ℓ
  refine ⟨fun {Z X} i V m => (rel ℓ (⊤ : Z.Opens) m).spaceMap (rel ℓ V (m + 1)) (δ i V m), fun {Z X} i V t => ?_⟩
  obtain ⟨h₁, e, h₃⟩ := hδ i V t
  refine ⟨fun hX hZ m => ?_, fun i₁ V₁ t₁ γ ζ w h m x => sq (hom ℓ ζ le_top m) ((hδ i₁ V₁ t₁).1 m) (h₁ m) (hom ℓ γ h _) (h₃ i₁ V₁ t₁ γ ζ w h m) x⟩
  have hV : (rel ℓ V m).IsFinite := by
    rcases m with _ | m
    · exact fun n => have := hX 0 n; Finite.of_injective _ (e n).1
    · exact TowerLimits.finite_ext (u := δ i V m) (v := relativePullback ℓ (𝟙 X) V ⊤ (m + 1)) (fun n => ((e n).2 m).2.2) (hZ m) (hX _)
  exact ⟨TowerLimits.exact (hom ℓ _ le_top m) (hom ℓ i le_top m) hV fun n => ((e n).2 m).1, TowerLimits.exact (hom ℓ i le_top m) (h₁ m) (hX m) fun n => ((e n).2 m).2.1,
    TowerLimits.exact (h₁ m) (hom ℓ _ le_top _) (hZ m) fun n => ((e n).2 m).2.2⟩

attribute [local irreducible] P

theorem one {Z E : Scheme.{0}} {β : X' ⟶ X} {i : Z ⟶ X} {j : E ⟶ X'} {ρ : E ⟶ Z} (w : ρ ≫ i = j ≫ β) {W : X.Opens} (t : IsTriple i W ⊤ ⊤) (t' : IsTriple j (β ⁻¹ᵁ W) ⊤ ⊤)
    (ex : ∀ m, Bijective (P ℓ β W (β ⁻¹ᵁ W) m)) (hX : IsLevelwiseFinite ℓ (⊤ : X.Opens)) (hX' : IsLevelwiseFinite ℓ (⊤ : X'.Opens)) (hZ : IsLevelwiseFinite ℓ (⊤ : Z.Opens)) (hE : IsLevelwiseFinite ℓ (⊤ : E.Opens)) (m : ℕ) :
    (∀ x' u, P ℓ j ⊤ ⊤ m x' = P ℓ ρ ⊤ ⊤ m u → ∃ x, P ℓ β ⊤ ⊤ m x = x' ∧ P ℓ i ⊤ ⊤ m x = u) ∧
      (Function.Injective (P ℓ β ⊤ ⊤ (m + 1)) → ∀ v, ∃ x' u, v = P ℓ j ⊤ ⊤ m x' + P ℓ ρ ⊤ ⊤ m u) := by
  obtain ⟨δ, hδ⟩ := sequence ℓ
  obtain ⟨a₁, a₂, a₃⟩ := (hδ i W t).1 hX hZ m
  obtain ⟨b₁, b₂, b₃⟩ := (hδ j _ t').1 hX' hE m
  have nat := (hδ i W t).2 j _ t' β ρ w le_rfl m
  have s₁ (k y) : P ℓ β ⊤ ⊤ k (P ℓ (𝟙 X) W ⊤ k y) = P ℓ (𝟙 X') (β ⁻¹ᵁ W) ⊤ k (P ℓ β W (β ⁻¹ᵁ W) k y) :=
    (P_comp (Category.comp_id β) le_top le_top k y).trans (P_comp (Category.id_comp β) le_rfl le_top k y).symm
  have s₂ (y) : P ℓ j ⊤ ⊤ m (P ℓ β ⊤ ⊤ m y) = P ℓ ρ ⊤ ⊤ m (P ℓ i ⊤ ⊤ m y) := (P_comp rfl le_top le_top m y).trans (P_comp w le_top le_top m y).symm
  refine ⟨fun x' u h => ?_, fun inj v => ?_⟩
  · obtain ⟨x₀, rfl⟩ := (a₂ u).1 ((ex _).1 (by rw [← nat, ← h, b₂.apply_apply_eq_zero, map_zero]))
    obtain ⟨y', hy⟩ := (b₁ (x' - P ℓ β ⊤ ⊤ m x₀)).1 (by rw [map_sub, s₂, h, sub_self])
    obtain ⟨y, rfl⟩ := (ex m).2 y'
    exact ⟨x₀ + P ℓ (𝟙 X) W ⊤ m y, by rw [map_add, s₁, hy, add_sub_cancel], by rw [map_add, a₁.apply_apply_eq_zero, add_zero]⟩
  · obtain ⟨y, hy⟩ := (ex _).2 (δ j _ m v)
    obtain ⟨u, rfl⟩ := (a₃ y).1 (inj (by rw [s₁, hy, b₃.apply_apply_eq_zero, map_zero]))
    obtain ⟨x', hx⟩ := (b₂ (v - P ℓ ρ ⊤ ⊤ m u)).1 (by rw [map_sub, nat, hy, sub_self])
    exact ⟨x', u, by rw [hx, sub_add_cancel]⟩

variable {n : ℕ} {Z E : Fin n → Scheme.{0}}

theorem union (hc : ∀ a, IsClosedImmersion (Sigma.ι Z a)) : ((∀ a, IsLevelwiseFinite ℓ (⊤ : (Z a).Opens)) → IsLevelwiseFinite ℓ (⊤ : (∐ Z : Scheme.{0}).Opens)) ∧
    ∀ m, (∀ x y, (∀ a, P ℓ (Sigma.ι Z a) ⊤ ⊤ m x = P ℓ (Sigma.ι Z a) ⊤ ⊤ m y) → x = y) ∧ ∀ u : ∀ a, R ℓ (⊤ : (Z a).Opens) m, ∃ x, ∀ a, P ℓ (Sigma.ι Z a) ⊤ ⊤ m x = u a := by
  have d (a b) (h : a ≠ b) : Disjoint (Sigma.ι Z a).opensRange (Sigma.ι Z b).opensRange := disjoint_opensRange_sigmaι Z a b h
  obtain ⟨h₁, h₂⟩ := level' (ℓ := ℓ) hc (U := fun a => (Sigma.ι Z a).opensRange) (fun _ => rfl) d (top_le_iff.1 fun t _ => by
    obtain ⟨a, z, rfl⟩ := cover t
    exact (Finset.le_sup (f := fun a => (Sigma.ι Z a).opensRange) (Finset.mem_univ a) :) ⟨z, rfl⟩).symm
  refine ⟨h₁, fun m => ⟨fun x y h => sub_eq_zero.1 (h₂ m _ fun a => by rw [map_sub, h, sub_self]), fun u => ?_⟩⟩
  choose y hy using fun a => (part' (ℓ := ℓ) (hc a) (U := (Sigma.ι Z a).opensRange) rfl m).2 (u a)
  refine ⟨∑ a, P ℓ (𝟙 _) _ ⊤ m (y a), fun b => ?_⟩
  rw [map_sum, Finset.sum_eq_single b (fun a _ h => ?_) fun h => (h (Finset.mem_univ b)).elim, P_comp (Category.comp_id _) le_top le_top, hy]
  have le : Sigma.ι Z b ⁻¹ᵁ (Sigma.ι Z a).opensRange ≤ ⊥ := fun z hz => (d a b h).le_bot ⟨hz, z, rfl⟩
  rw [P_comp (Category.comp_id _) le_top le_top, ← P_comp (Category.id_comp _) le le_top, (bot m).elim (P ℓ _ _ ⊥ m _) 0, map_zero]

variable {d : ℕ} {f : X ⟶ Spec (.of Qb)} {f' : X' ⟶ Spec (.of Qb)} {β : X' ⟶ X} {e : Fin n → ℕ} {z : ∀ a, Z a ⟶ Spec (.of Qb)} {y : ∀ a, E a ⟶ Spec (.of Qb)}
  {i : ∀ a, Z a ⟶ X} {j : ∀ a, E a ⟶ X'} {ρ : ∀ a, E a ⟶ Z a}

theorem many (F : St_Perfect) (S : IsStep d f f' β e z y i j ρ) (m : ℕ) :
    (∀ x' (u : ∀ a, R ℓ (⊤ : (Z a).Opens) m), (∀ a, P ℓ (j a) ⊤ ⊤ m x' = P ℓ (ρ a) ⊤ ⊤ m (u a)) → ∃ x, P ℓ β ⊤ ⊤ m x = x' ∧ ∀ a, P ℓ (i a) ⊤ ⊤ m x = u a) ∧
      (Function.Injective (P ℓ β ⊤ ⊤ (m + 1)) → ∀ v : ∀ a, R ℓ (⊤ : (E a).Opens) m,
        ∃ (x' : _) (u : ∀ a, R ℓ (⊤ : (Z a).Opens) m), ∀ a, v a = P ℓ (j a) ⊤ ⊤ m x' + P ℓ (ρ a) ⊤ ⊤ m (u a)) := by
  obtain ⟨W, hW, -, -, iso⟩ := S.iso
  obtain ⟨ci, ri, cZ⟩ := sigma i (fun a => (S.centre a).2.2) S.disjoint
  obtain ⟨cj, rj, cE⟩ := sigma j (fun a => (S.divisor a).2.1) fun a b h => by
    rw [(S.divisor a).2.2, (S.divisor b).2.2]
    exact (S.disjoint a b h).preimage _
  obtain ⟨fZ, uZ⟩ := union (ℓ := ℓ) cZ
  obtain ⟨fE, uE⟩ := union (ℓ := ℓ) cE
  have := S.base.2
  have : IsProper (β ≫ f) := S.hβ ▸ S.top.2
  have w : Sigma.desc (fun a => ρ a ≫ Sigma.ι Z a) ≫ Sigma.desc i = Sigma.desc j ≫ β := Sigma.hom_ext _ _ fun a => by
    rw [← Category.assoc, ← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc, Category.assoc, Sigma.ι_comp_desc, S.w]
  have t : IsTriple (Sigma.desc i) W ⊤ ⊤ := ⟨ci, by rw [hW, ri]; exact Set.compl_eq_univ_sdiff _, rfl⟩
  have t' : IsTriple (Sigma.desc j) (β ⁻¹ᵁ W) ⊤ ⊤ := ⟨cj, by
    change β ⁻¹' (W : Set X) = _
    rw [hW, rj, Set.preimage_compl, Set.preimage_iUnion, ← funext fun a => (S.divisor a).2.2]
    exact Set.compl_eq_univ_sdiff _, rfl⟩
  obtain ⟨h₁, h₂⟩ := one w t t' (excision f β W iso) (isLevelwiseFinite_top (F ℓ _ _ _ S.base).1) (isLevelwiseFinite_top (F ℓ _ _ _ S.top).1) (fZ fun a => isLevelwiseFinite_top (F ℓ _ _ _ (S.centre a).1).1)
    (fE fun a => isLevelwiseFinite_top (F ℓ _ _ _ (S.divisor a).1).1) m
  have pi (a x) : P ℓ (Sigma.ι Z a) ⊤ ⊤ m (P ℓ (Sigma.desc i) ⊤ ⊤ m x) = P ℓ (i a) ⊤ ⊤ m x := P_comp (Sigma.ι_comp_desc _ _) le_top le_top m x
  have pj (a x) : P ℓ (Sigma.ι E a) ⊤ ⊤ m (P ℓ (Sigma.desc j) ⊤ ⊤ m x) = P ℓ (j a) ⊤ ⊤ m x := P_comp (Sigma.ι_comp_desc _ _) le_top le_top m x
  have pρ (a x) : P ℓ (Sigma.ι E a) ⊤ ⊤ m (P ℓ (Sigma.desc fun a => ρ a ≫ Sigma.ι Z a) ⊤ ⊤ m x) = P ℓ (ρ a) ⊤ ⊤ m (P ℓ (Sigma.ι Z a) ⊤ ⊤ m x) :=
    (P_comp (Sigma.ι_comp_desc _ _) le_top le_top m x).trans (P_comp rfl le_top le_top m x).symm
  refine ⟨fun x' u h => ?_, fun inj v => ?_⟩
  · obtain ⟨u', hu⟩ := (uZ m).2 u
    obtain ⟨x, hx, rfl⟩ := h₁ x' u' ((uE m).1 _ _ fun a => by rw [pj, pρ, hu, h])
    exact ⟨x, hx, fun a => (pi a x).symm.trans (hu a)⟩
  · obtain ⟨v', hv⟩ := (uE m).2 v
    obtain ⟨x', u, rfl⟩ := h₂ inj v'
    exact ⟨x', fun a => P ℓ (Sigma.ι Z a) ⊤ ⊤ m u, fun a => by rw [← hv, map_add, pj, pρ]⟩

theorem degree (F : St_Perfect) (S : IsStep d f f' β e z y i j ρ) (m : ℕ) :
    (∀ x' (u : ∀ a, H ℓ (Z a) m), (∀ a, pull (j a) m x' = pull (ρ a) m (u a)) → ∃ x, pull β m x = x' ∧ ∀ a, pull (i a) m x = u a) ∧
      (Function.Injective (pull (ℓ := ℓ) β (m + 1)) → ∀ v : ∀ a, H ℓ (E a) m, ∃ (x' : _) (u : ∀ a, H ℓ (Z a) m), ∀ a, v a = pull (j a) m x' + pull (ρ a) m (u a)) := by
  obtain ⟨φ, hφ⟩ := top ℓ
  obtain ⟨h₁, h₂⟩ := many (ℓ := ℓ) F S m
  refine ⟨fun x' u h => ?_, fun inj v => ?_⟩
  · obtain ⟨x, hx, hu⟩ := h₁ ((φ _ m).symm x') (fun a => (φ _ m).symm (u a)) fun a => (φ _ m).injective (by
      rw [hφ, hφ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, h])
    exact ⟨φ _ m x, by rw [← hφ, hx, LinearEquiv.apply_symm_apply], fun a => by rw [← hφ, hu, LinearEquiv.apply_symm_apply]⟩
  · obtain ⟨x', u, h⟩ := h₂ (fun s t h => (φ _ _).injective (inj (by rw [← hφ, ← hφ, h]))) fun a => (φ _ m).symm (v a)
    exact ⟨φ _ m x', fun a => φ _ m (u a), fun a => by rw [← hφ, ← hφ, ← map_add, ← h, LinearEquiv.apply_symm_apply]⟩

theorem pull_apply (a : Y ⟶ X) (x : Total ℓ X) (m : ℕ) : pullTotal ℓ a x m = pull a m (x m) := graded (fun i => pull a i) x m

theorem pull_lof (a : Y ⟶ X) (m : ℕ) (x : H ℓ X m) : pullTotal ℓ a (lof ℚ_[ℓ] ℕ (H ℓ X) m x) = lof ℚ_[ℓ] ℕ (H ℓ Y) m (pull a m x) := by
  rw [pullTotal, toModule_lof, LinearMap.comp_apply]

end Square

attribute [local irreducible] EtaleCohomologyTheory.W pullTotal in
open Square in
theorem square : St_Perfect → St_Square := by
  intro F ℓ _ d X X' f f' β n Z E e z y i j ρ S
  refine ⟨fun x' u h => ?_, fun inj v => ?_⟩
  · choose x hx hu using fun m => (degree F S m).1 (x' m) (fun a => u a m) fun a => by rw [← pull_apply, ← pull_apply, h]
    obtain ⟨x₁, h₁⟩ := lift (F ℓ _ _ _ S.base).2.2.1 x
    exact ⟨x₁, DFinsupp.ext fun m => (pull_apply β x₁ m).trans (h₁ m ▸ hx m), fun a => DFinsupp.ext fun m => (pull_apply (i a) x₁ m).trans (h₁ m ▸ hu m a)⟩
  · have inj' (m) : Function.Injective (pull (ℓ := ℓ) β m) := fun s t h =>
      DirectSum.of_injective (β := H ℓ X) m (inj (a₁ := lof ℚ_[ℓ] ℕ (H ℓ X) m s) (a₂ := lof ℚ_[ℓ] ℕ (H ℓ X) m t) (by rw [pull_lof, pull_lof, h]))
    choose x u h using fun m => (degree F S m).2 (inj' _) fun a => v a m
    obtain ⟨x₁, h₁⟩ := lift (F ℓ _ _ _ S.top).2.2.1 x
    choose u₁ h₂ using fun a => lift (F ℓ _ _ _ (S.centre a).1).2.2.1 fun m => u m a
    refine ⟨x₁, u₁, fun a => DFinsupp.ext fun m => ?_⟩
    change v a m = pullTotal ℓ (j a) x₁ m + pullTotal ℓ (ρ a) (u₁ a) m
    rw [pull_apply, pull_apply, h₁, h₂, h]

end MainClauses.ArithmeticGeometry.ProperChow
