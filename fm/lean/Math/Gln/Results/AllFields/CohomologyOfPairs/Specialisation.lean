import Gln.Results.AllFields.CohomologyOfPairs.Statement
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Specialization
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ExtComparison
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Spec

theorem bij_iff {A B C D : Type*} {f : A → B} {g : C → D} {u : A → C} {v : B → D} (hu : Bijective u) (hv : Bijective v) (h : ∀ x, v (f x) = g (u x)) :
    Bijective f ↔ Bijective g := by
  rw [← Bijective.of_comp_iff' hv f, ← Bijective.of_comp_iff g hu, show v ∘ f = g ∘ u from funext h]

theorem finite_mid {R A B C : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C]
    {a : A →ₗ[R] B} {b : B →ₗ[R] C} (h : Exact a b) (_ : Finite A) (_ : Finite C) : Finite B := by
  refine Finite.of_surjective (fun x : A × C => a x.1 + invFun b x.2) fun y => ?_
  obtain ⟨x, hx⟩ := (h (y - invFun b (b y))).1 (by rw [map_sub, invFun_eq (f := b) ⟨y, rfl⟩, sub_self])
  exact ⟨(x, b y), by simp only [hx, sub_add_cancel]⟩

theorem range_comp {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) : Set.range (a ≫ b) = b '' Set.range a := by
  rw [← Set.range_comp]
  exact congrArg Set.range (funext fun x => Scheme.Hom.comp_apply a b x)

theorem range_snd_comp {Z Z' X : Scheme.{0}} (i : Z ⟶ X) (i' : Z' ⟶ X) : Set.range (pullback.snd i i' ≫ i') = Set.range i' ∩ Set.range i := by
  rw [range_comp, Scheme.Pullback.range_snd, Set.image_preimage_eq_inter_range, Set.inter_comm]

theorem isTriple_baseChange {Z X Z' X' : Scheme.{0}} {i : Z ⟶ X} {V' V W} (t : IsTriple i V' V W) {e : X' ⟶ X} {i' : Z' ⟶ X'} {ζ : Z' ⟶ Z} (sq : IsPullback ζ i' i e) :
    IsTriple i' (e ⁻¹ᵁ V') (e ⁻¹ᵁ V) (ζ ⁻¹ᵁ W) := by
  obtain ⟨c, h, rfl⟩ := t
  refine ⟨MorphismProperty.of_isPullback sq c, ?_, by rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, sq.w]⟩
  have r : Set.range i' = e ⁻¹' Set.range i := by
    rw [← sq.isoPullback_hom_snd, range_comp, sq.isoPullback.hom.surjective.range_eq, Set.image_univ, Scheme.Pullback.range_snd]
  rw [r]
  exact congrArg (fun T => e ⁻¹' T) h

section

variable {S : Scheme.{0}}

structure Stable (P : ∀ X : Scheme.{0}, (X ⟶ S) → X.Opens → Prop) : Prop where
  left {X Z} (f : X ⟶ S) (i : Z ⟶ X) (V' V W) : IsTriple i V' V W → P X f V → P Z (i ≫ f) W → P X f V'
  onto {X Z} (f : X ⟶ S) (i : Z ⟶ X) (V W) : IsTriple i ⊥ V W → (P X f V ↔ P Z (i ≫ f) W)

variable {P P' : ∀ X : Scheme.{0}, (X ⟶ S) → X.Opens → Prop}

theorem Stable.and (h : Stable P) (h' : Stable P') : Stable fun X f V => P X f V ∧ P' X f V where
  left f i V' V W t a b := ⟨h.left f i V' V W t a.1 b.1, h'.left f i V' V W t a.2 b.2⟩
  onto f i V W t := and_congr (h.onto f i V W t) (h'.onto f i V W t)

theorem Stable.surj (h : Stable P) {X Z : Scheme.{0}} (f : X ⟶ S) (i : Z ⟶ X) [IsClosedImmersion i] (hi : Set.range i = Set.univ) : P X f ⊤ ↔ P Z (i ≫ f) ⊤ :=
  h.onto f i ⊤ ⊤ ⟨inferInstance, by rw [hi]; exact (Set.sdiff_univ _).symm, rfl⟩

theorem Stable.congr (h : Stable P) {X Z Z' : Scheme.{0}} (f : X ⟶ S) (i : Z ⟶ X) (i' : Z' ⟶ X) [IsClosedImmersion i] [IsClosedImmersion i']
    (e : Set.range i = Set.range i') (a : P Z (i ≫ f) ⊤) : P Z' (i' ≫ f) ⊤ := by
  rw [h.surj _ (pullback.fst i i') (by rw [Scheme.Pullback.range_fst, ← e, Set.preimage_range]), pullback.condition_assoc] at a
  rwa [h.surj _ (pullback.snd i i') (by rw [Scheme.Pullback.range_snd, e, Set.preimage_range])]

theorem Stable.core (h : Stable P) {X : Scheme.{0}} (f : X ⟶ S) (M : Set X → Prop) (inter : ∀ T T', M T → M T' → M (T ∩ T'))
    (ex : ∀ T, M T → ∃ (Z : Scheme.{0}) (i : Z ⟶ X), IsClosedImmersion i ∧ Set.range i = T ∧ P Z (i ≫ f) ⊤) (n : ℕ) :
    ∀ (T : Fin n → Set X) (U : X.Opens), (∀ a, M (T a)) → (U : Set X)ᶜ = ⋃ a, T a →
      ∀ (Z : Scheme.{0}) (i : Z ⟶ X) [IsClosedImmersion i], M (Set.range i) → P Z (i ≫ f) (i ⁻¹ᵁ U) := by
  induction n with
  | zero =>
    intro T U _ hU Z i _ hi
    obtain ⟨Z', i', _, e, a⟩ := ex _ hi
    obtain rfl : U = ⊤ := SetLike.coe_injective (Set.compl_empty_iff.1 (hU.trans (Set.iUnion_of_empty _)))
    exact h.congr f i' i e a
  | succ n ih =>
    intro T U hT hU Z i _ hi
    obtain ⟨Z₀, i₀, _, e, -⟩ := ex _ (hT 0)
    have cl : IsClosed (⋃ a : Fin n, T a.succ) := isClosed_iUnion_of_finite fun a => by
      obtain ⟨Z₁, i₁, _, e₁, -⟩ := ex _ (hT a.succ)
      exact e₁ ▸ i₁.isClosedEmbedding.isClosed_range
    have k := ih (fun a => T a.succ) ⟨_, cl.isOpen_compl⟩ (fun a => hT _) (compl_compl _)
    have k' := k _ (pullback.snd i₀ i ≫ i) (by rw [range_snd_comp, e]; exact inter _ _ hi (hT 0))
    rw [Category.assoc, Scheme.Hom.comp_preimage] at k'
    refine h.left _ (pullback.snd i₀ i) _ _ _ ⟨inferInstance, ?_, rfl⟩ (k Z i hi) k'
    rw [Scheme.Pullback.range_snd, e]
    ext x
    have : i x ∉ (U : Set X) ↔ i x ∈ ⋃ a, T a := Set.ext_iff.1 hU (i x)
    change i x ∈ (U : Set X) ↔ i x ∉ (⋃ a : Fin n, T a.succ) ∧ i x ∉ T 0
    rw [Set.mem_iUnion, Fin.exists_fin_succ] at this
    rw [Set.mem_iUnion]
    tauto

theorem Stable.family (h : Stable P) {O Y : Scheme.{0}} (f : O ⟶ S) (j : O ⟶ Y) {Q} (hQ : IsFamily (Y := Y) Q)
    (ex : ∀ Z i, Q Z i → ∃ (Z' : Scheme.{0}) (i' : Z' ⟶ O), IsClosedImmersion i' ∧ Set.range i' = j ⁻¹' Set.range i ∧ P Z' (i' ≫ f) ⊤)
    {U : Y.Opens} (hU : IsCovered Q U) {Z Z' : Scheme.{0}} {i : Z ⟶ Y} (hi : Q Z i) (i' : Z' ⟶ O) [IsClosedImmersion i'] (e : Set.range i' = j ⁻¹' Set.range i) :
    P Z' (i' ≫ f) (i' ⁻¹ᵁ j ⁻¹ᵁ U) := by
  obtain ⟨n, A, a, ha, hU⟩ := hU
  refine h.core f (fun T => ∃ Z i, Q Z i ∧ T = j ⁻¹' Set.range i) ?_ ?_ n (fun b => j ⁻¹' Set.range (a b)) _ (fun b => ⟨_, _, ha b, rfl⟩) ?_ Z' i' ⟨Z, i, hi, e⟩
  · rintro _ _ ⟨Z₁, i₁, h₁, rfl⟩ ⟨Z₂, i₂, h₂, rfl⟩
    obtain ⟨Z₃, i₃, h₃, e₃⟩ := hQ.inter _ _ _ _ h₁ h₂
    exact ⟨Z₃, i₃, h₃, by rw [e₃]; rfl⟩
  · rintro _ ⟨Z₁, i₁, h₁, rfl⟩
    exact ex _ _ h₁
  · rw [← Set.preimage_iUnion, ← hU]; rfl

variable {Λ : Type} [CommRing Λ] (H : RelativeCohomologyLaws Λ) (hL : EtaleTripleLongExactSequence) (M : ModuleCat.{0} Λ)
include H hL

theorem onto_bij {X Z : Scheme.{0}} {i : Z ⟶ X} {V' V W} (t : IsTriple i V' V W) (h : V' = ⊥) (n : ℕ) : Bijective (RelativeEtaleCohomology₂.pull i V W M n) := by
  obtain ⟨δ, hδ⟩ := hL Λ
  obtain ⟨-, e⟩ := (hδ _ _ _ _ t).1 M
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ((e n).2.1 y).1 ((H.bot _ M _ h).elim _ _)⟩
  obtain ⟨y, rfl⟩ := ((e n).1 x).1 hx
  rw [(H.bot _ M _ h).elim y 0, map_zero]

theorem stable_finite : Stable (S := S) fun _ _ V => ∀ n, Finite (RelativeEtaleCohomology₂ V M n) where
  left f i V' V W t a b n := by
    obtain ⟨δ, hδ⟩ := hL Λ
    obtain ⟨j, e⟩ := (hδ _ _ _ _ t).1 M
    cases n with
    | zero => exact have := a 0; Finite.of_injective _ j
    | succ n => exact finite_mid (e n).2.2 (b n) (a _)
  onto f i V W t := forall_congr' fun n => (onto_bij H hL M t rfl n).finite_iff

omit hL in
theorem square {Z X Z' X' : Scheme.{0}} {i : Z ⟶ X} {V W} (t : i ⁻¹ᵁ V ≤ W) {e : X' ⟶ X} {i' : Z' ⟶ X'} {ζ : Z' ⟶ Z} (w : ζ ≫ i = i' ≫ e) (n : ℕ) :
    (RelativeEtaleCohomology₂.pull i' (e ⁻¹ᵁ V) (ζ ⁻¹ᵁ W) M n).comp (RelativeEtaleCohomology₂.pull e V _ M n) = (RelativeEtaleCohomology₂.pull ζ W _ M n).comp (RelativeEtaleCohomology₂.pull i V W M n) :=
  LinearMap.ext fun x => by
    have : i' ⁻¹ᵁ e ⁻¹ᵁ V ≤ ζ ⁻¹ᵁ W := by
      rw [← Scheme.Hom.comp_preimage, ← w, Scheme.Hom.comp_preimage]
      exact fun y hy => t hy
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← H.pull_comp _ _ _ _ _ _ _ _ le_rfl this, ← H.pull_comp _ _ _ _ _ _ _ _ t le_rfl, w]

theorem onto_iff {Z X Z' X' : Scheme.{0}} {i : Z ⟶ X} {V W} (t : IsTriple i ⊥ V W) {e : X' ⟶ X} {i' : Z' ⟶ X'} {ζ : Z' ⟶ Z} (sq : IsPullback ζ i' i e) (n : ℕ) :
    Bijective (RelativeEtaleCohomology₂.pull e V (e ⁻¹ᵁ V) M n) ↔ Bijective (RelativeEtaleCohomology₂.pull ζ W (ζ ⁻¹ᵁ W) M n) :=
  bij_iff (onto_bij H hL M t rfl n) (onto_bij H hL M (isTriple_baseChange t sq) rfl n) (LinearMap.congr_fun (square H M t.2.2.ge sq.w n))

theorem stable_baseChange {S' : Scheme.{0}} (s : S' ⟶ S) : Stable fun X f V =>
    ∀ {X' : Scheme.{0}} (e : X' ⟶ X) (f' : X' ⟶ S'), IsPullback e f' f s → ∀ n, Bijective (RelativeEtaleCohomology₂.pull e V (e ⁻¹ᵁ V) M n) where
  left {X Z} f i V' V W t a b X' e f' sq n := by
    have r := IsPullback.of_hasPullback i e
    have t' := isTriple_baseChange t r
    obtain ⟨δ, hδ⟩ := hL Λ
    obtain ⟨i₁, e₁⟩ := (hδ _ _ _ _ t).1 M
    obtain ⟨i₂, e₂⟩ := (hδ _ _ _ _ t').1 M
    have b₁ := a e f' sq
    have b₂ := b _ _ (r.paste_vert sq)
    have le : 𝟙 X ⁻¹ᵁ V' ≤ V := fun x (hx : x ∈ (V' : Set X)) => (t.2.1.le hx).1
    have c₁ := square H M le (i' := 𝟙 X') ((Category.comp_id e).trans (Category.id_comp e).symm)
    have c₂ := square H M t.2.2.ge r.w
    cases n with
    | zero => exact LinearMap.bijective_of_bijective_of_injective_of_left_exact _ _ _ _ _ _ _ (c₁ 0) (c₂ 0) (e₁ 0).1 (e₂ 0).1 (b₁ 0) (b₂ 0).1 i₁ i₂
    | succ n =>
      exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective _ _ _ _ _ _ _ _ _ _ _ _ _ (c₂ n)
        (LinearMap.ext ((hδ _ _ _ _ t).2.2 _ _ _ _ t' e _ r.w le_rfl le_rfl _ n)) (c₁ _) (c₂ _)
        (e₁ n).2.1 (e₁ n).2.2 (e₁ _).1 (e₂ n).2.1 (e₂ n).2.2 (e₂ _).1 (b₁ n).2 (b₂ n) (b₁ _) (b₂ _).1
  onto f i V W t := by
    refine ⟨fun a Z' ζ g sq n => ?_, fun b X' e f' sq n => ?_⟩
    · have p := IsPullback.of_hasPullback f s
      have w : (ζ ≫ i) ≫ f = g ≫ s := (Category.assoc _ _ _).trans sq.w
      refine (onto_iff H hL M t (i' := pullback.lift _ _ w) ?_ n).1 (a _ _ p n)
      refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm p
      rwa [pullback.lift_snd]
    · have r := IsPullback.of_hasPullback i e
      exact (onto_iff H hL M t r n).2 (b _ _ (r.paste_vert sq) n)

end

section

variable {Λ : Type} [CommRing Λ] (H : RelativeCohomologyLaws Λ) {X Y : Scheme.{0}}
include H

theorem pull_top (e : X ⟶ Y) (h : (DerivedArrowOver.u (Λ := Λ) e).Acyc) (n : ℕ) : Bijective (RelativeEtaleCohomology₂.pull e ⊤ (e ⁻¹ᵁ ⊤) (ModuleCat.of Λ Λ) n) :=
  (bij_iff (H.top ⊤ _ n rfl) (H.top _ _ n rfl) fun x => H.forget_pull e ⊤ _ _ n x le_rfl).2
    ((bij_iff (extCohomologyEquiv Y _ n).bijective (extCohomologyEquiv X _ n).bijective (extCohomologyEquiv_pull e n)).2 (h _ _ (zero_add _)))

theorem base {l k : ℕ} [Coef Λ l k] {R : Type} (K : Type) [CommRing R] [Field K] [Algebra R K] [hR : Trait R K] (hl : IsUnit (l : R)) {f : X ⟶ Sp R} {d : ℕ}
    (hf : UnitarySimilitudeShimura.SP d f) : IsLisse Λ K f ⊤ ∧ ∀ n, Finite (RelativeEtaleCohomology₂ (⊤ : X.Opens) (ModuleCat.of Λ Λ) n) := by
  have pr : EtaleCohomologyTheory.IsProj f := hf.2
  have u : IsUnit ((l ^ k : ℕ) : R) := by rw [Nat.cast_pow]; exact hl.pow k
  have G : Good Λ d f := ⟨hf.1, pr.isProper, properBaseChange_of_isProj u pr⟩
  have L : IsLisse Λ K f ⊤ := ⟨fun e f' sq => pull_top H e (isPush_u_genericFibre hl G sq).acyc,
    fun e f' sq => pull_top H e ((acycMap_specialFibre (K := K) hl G sq).acyc (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _))⟩
  refine ⟨L, fun n => ?_⟩
  have p := IsPullback.of_hasPullback f (specMapOfRingHom₂ (algebraMap R K))
  have := hR.cl
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{0} (n := d)
  have G' : Good Λ d (pullback.snd f (specMapOfRingHom₂ (algebraMap R K))) :=
    ⟨MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d) p G.sm, MorphismProperty.of_isPullback (P := @IsProper) p G.pr, G.pbc.bc p⟩
  have hK : (l : K) ≠ 0 := by
    have := (hl.map (algebraMap R K)).ne_zero
    rwa [map_natCast] at this
  have := G'.finite hK n
  exact (L.1 _ _ p n).finite_iff.2 ((H.top _ _ n rfl).finite_iff.2 ((extCohomologyEquiv _ _ n).bijective.finite_iff.2 this))

end

end Spec

open Spec in
theorem spec : OpenClosedFunctorLaws → RelativeCohomologyLawsAllRings → EtaleTripleLongExactSequence → St_SpecOpen → St_Spec := by
  intro _ H hL hO Λ _ l n _ R K _ _ _ _ hl Y O g Q j _ _ W ⟨hQ, hs⟩ hj hW
  have s₁ : Stable fun X (f : X ⟶ Sp R) V => IsLisse Λ K f V := (stable_baseChange (H Λ) hL _ _).and (stable_baseChange (H Λ) hL _ _)
  have s₂ := s₁.and (stable_finite (H Λ) hL (ModuleCat.of Λ Λ))
  have := s₁.family (j ≫ g) j hQ (fun Z i hi => ?_) hW hQ.top (𝟙 O) (by
    rw [(𝟙 O :).surjective.range_eq, (𝟙 Y :).surjective.range_eq, Set.preimage_univ])
  · rwa [Category.id_comp] at this
  have := hQ.closed Z i hi
  obtain ⟨d, hd⟩ := hs Z i hi
  have a := s₂.family g (𝟙 Y) hQ (fun Z i hi => ⟨Z, i, hQ.closed Z i hi, rfl, (hs Z i hi).elim fun d hd => base (H Λ) K hl hd⟩) hj hi i rfl
  have e : i ⁻¹ᵁ 𝟙 Y ⁻¹ᵁ j.opensRange = (pullback.fst i j).opensRange := SetLike.coe_injective (Scheme.Pullback.range_fst i j).symm
  rw [e] at a
  refine ⟨_, pullback.snd i j, inferInstance, Scheme.Pullback.range_snd i j, ?_⟩
  rw [← pullback.condition_assoc]
  exact hO Λ R K hl (i ≫ g) d (pullback.fst i j) hd a.1 a.2

end MainClauses.ArithmeticGeometry.Mixed
