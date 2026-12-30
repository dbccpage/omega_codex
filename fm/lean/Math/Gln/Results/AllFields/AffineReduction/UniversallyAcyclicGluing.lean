import Gln.Results.AllFields.WeightFiltration.GeometricStatements
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ExtComparison
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Product
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ArrowCalculus

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace AffCoh

theorem range_snd {P X Y Z : Scheme.{0}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) :
    Set.range b = g ⁻¹' Set.range f := by
  rw [← Scheme.Pullback.range_snd, ← h.isoPullback_hom_snd]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨h.isoPullback.hom x, (Scheme.Hom.comp_apply _ _ _).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨h.isoPullback.inv x, ?_⟩
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]

def co {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩

theorem triple {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (V : X.Opens) (h : (V : Set X) = (Set.range i)ᶜ) : IsTriple i V ⊤ ⊤ :=
  ⟨inferInstance, h.trans (Set.compl_eq_univ_sdiff _), rfl⟩

section

variable {A B C : ℕ → Type} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)] [∀ n, AddCommGroup (C n)] {R : Type} [CommRing R]
  [∀ n, Module R (A n)] [∀ n, Module R (B n)] [∀ n, Module R (C n)] {a : ∀ n, A n →ₗ[R] B n} {b : ∀ n, B n →ₗ[R] C n} {c : ∀ n, C n →ₗ[R] A (n + 1)}
  (h : ∀ n, Exact (a n) (b n) ∧ Exact (b n) (c n) ∧ Exact (c n) (a (n + 1)))
include h

theorem longExact_zero (h₀ : Injective (a 0)) (hb : ∀ n, Bijective (b n)) (n) : Subsingleton (A n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx : a n x = 0 := (hb n).1 (((h n).1.apply_apply_eq_zero x).trans (map_zero _).symm)
  cases n with
  | zero => exact h₀ (hx.trans (map_zero _).symm)
  | succ n =>
    obtain ⟨y, rfl⟩ := ((h n).2.2 x).1 hx
    obtain ⟨z, rfl⟩ := (hb n).2 y
    exact (h n).2.1.apply_apply_eq_zero z

theorem longExact_bijective_second (hA : ∀ n, Subsingleton (A n)) (n) : Bijective (b n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ((h n).2.1 y).1 (Subsingleton.elim _ _)⟩
  obtain ⟨y, rfl⟩ := ((h n).1 x).1 hx
  rw [Subsingleton.elim y 0, map_zero]

theorem longExact_bijective_third (hB : ∀ n, Subsingleton (B n)) (n) : Bijective (c n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ((h n).2.2 y).1 (Subsingleton.elim _ _)⟩
  obtain ⟨y, rfl⟩ := ((h n).2.1 x).1 hx
  rw [Subsingleton.elim y 0, map_zero]

end

theorem bij_iff {A B C D : Type*} {f : A → B} {g : C → D} {u : A → C} {v : B → D} (hu : Bijective u) (hv : Bijective v) (h : ∀ x, v (f x) = g (u x)) :
    Bijective f ↔ Bijective g := by
  rw [← Bijective.of_comp_iff' hv f, ← Bijective.of_comp_iff g hu, show v ∘ f = g ∘ u from funext h]

variable (Λ : Type) [CommRing Λ] {X Y Z : Scheme.{0}}

def IsCohomologyIsomorphism (f : X ⟶ Y) : Prop := ∀ i, Bijective (ConstantSheafCohomology.pull f (ModuleCat.of Λ Λ) i)

variable {Λ}

theorem ac_iff (f : X ⟶ Y) : IsCohomologyIsomorphism Λ f ↔ (DerivedArrowOver.u (Λ := Λ) f).Acyc := by
  have key (i : ℕ) : Bijective (ConstantSheafCohomology.pull f (ModuleCat.of Λ Λ) i) ↔ Bijective fun c : EtaleHypercohomology (done Λ Y) i => (DerivedArrowOver.u f).act c i :=
    bij_iff (extCohomologyEquiv Y _ i).bijective (extCohomologyEquiv X _ i).bijective (extCohomologyEquiv_pull f i)
  refine ⟨fun h n k hk => ?_, fun h i => (key i).2 (h _ _ (zero_add _))⟩
  obtain rfl : n = k := by omega
  rcases lt_or_ge n 0 with hn | hn
  · exact ⟨fun x y _ => (DerivedArrowOver.eq_zero_of_le x 0 0 (by omega)).trans (DerivedArrowOver.eq_zero_of_le y 0 0 (by omega)).symm,
      fun y => ⟨0, (DerivedArrowOver.eq_zero_of_le _ 0 0 (by omega)).trans (DerivedArrowOver.eq_zero_of_le y 0 0 (by omega)).symm⟩⟩
  · lift n to ℕ using hn
    exact (key n).1 (h n)

theorem IsCohomologyIsomorphism.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsCohomologyIsomorphism Λ f) (hg : IsCohomologyIsomorphism Λ g) : IsCohomologyIsomorphism Λ (f ≫ g) := fun i => by
  rw [ConstantSheafCohomology.pull_comp, LinearMap.coe_comp]
  exact (hf i).comp (hg i)

theorem IsCohomologyIsomorphism.left {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsCohomologyIsomorphism Λ (f ≫ g)) (hg : IsCohomologyIsomorphism Λ g) : IsCohomologyIsomorphism Λ f := fun i => by
  have := h i
  rwa [ConstantSheafCohomology.pull_comp, LinearMap.coe_comp, Bijective.of_comp_iff _ (hg i)] at this

theorem IsCohomologyIsomorphism.right {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsCohomologyIsomorphism Λ (f ≫ g)) (hf : IsCohomologyIsomorphism Λ f) : IsCohomologyIsomorphism Λ g := fun i => by
  have := h i
  rwa [ConstantSheafCohomology.pull_comp, LinearMap.coe_comp, Bijective.of_comp_iff' (hf i)] at this

theorem ac_iso (f : X ⟶ Y) [IsIso f] : IsCohomologyIsomorphism Λ f := (ac_iff f).2 ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cst_isCartesianOfDegree _)).acyc

theorem ac_aff {l n : ℕ} [Coef Λ l n] [IsQuasiCompactSeparated Y] (hl : Inv l Y) (d : ℕ) : ∀ {A : Scheme.{0}} (f : A ⟶ Y) (t : Fin d → Γ(A, ⊤)), IsAff f t → IsCohomologyIsomorphism Λ f := by
  induction d with
  | zero =>
    intro A f t h
    have h' : IsAff (𝟙 Y) (fun i : Fin 0 => i.elim0) := fun T g s => ⟨g, ⟨Category.comp_id g, fun i => i.elim0⟩, fun a ha => (Category.comp_id a).symm.trans ha.1⟩
    obtain ⟨e, rfl, -⟩ := h.uniq_g1 h'
    exact ac_iso _
  | succ d ih =>
    intro A f t h
    obtain ⟨B, g, s, hg⟩ := exists_isAff Y (Fin d)
    obtain ⟨C, p, r, hp⟩ := exists_isAff B Unit
    have hp' : IsAffineLineOver p (r ()) := hp
    obtain ⟨e, rfl, -⟩ := h.uniq_g1 (hg.succ hp')
    have := hg.isAffineHom
    have : IsQuasiCompactSeparated B := IsQuasiCompactSeparated.of_hom g
    exact (ac_iso _).comp (IsCohomologyIsomorphism.comp ((ac_iff p).2 (hp'.isPush (hl.pull g) (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _)).acyc) (ih g s hg))

theorem IsCohomologyIsomorphism.on {T T' A A' : Scheme.{0}} {f : T' ⟶ T} (i : A ⟶ T) (i' : A' ⟶ T') {g : A' ⟶ A} (w : i' ≫ f = g ≫ i) (h : IsCohomologyIsomorphism Λ g) :
    (DerivedArrowOver.u (Λ := Λ) f).AcycOn i i' g w := by
  intro φ hφ
  have c : φ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp w.symm (add_zero 0) (hφ ▸ (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cst_isCartesianOfDegree _) _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have cβ : (DerivedArrowOver.ofD₀ (uIso Λ i).inv).IsCartesianOfDegree := (DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance
  have cu : (DerivedArrowOver.u (Λ := Λ) g).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
  obtain ⟨α, hα⟩ := (cu.bij (𝟙 _) g (Category.id_comp g) 0 0 (add_zero 0) _).2 (φ.comp (DerivedArrowOver.ofD₀ (uIso Λ i).inv) g 0)
  have hα' : α.comp (DerivedArrowOver.u g) g 0 = φ.comp (DerivedArrowOver.ofD₀ (uIso Λ i).inv) g 0 := hα
  have cα : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp g) (add_zero 0) (hα' ▸ c.comp cβ _ _) cu
  exact DerivedArrowOver.Acyc.of_comp_right (Category.comp_id g) (add_zero 0)
    (hα' ▸ ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 cα).acyc.comp ((ac_iff g).1 h) _ _) ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 cβ).acyc

theorem pull_top (H : RelativeCohomologyLaws Λ) (f : X ⟶ Y) (M : ModuleCat.{0} Λ) (i : ℕ) : Bijective (RelativeEtaleCohomology₂.pull f ⊤ ⊤ M i) ↔ Bijective (ConstantSheafCohomology.pull f M i) :=
  bij_iff (H.top ⊤ M i rfl) (H.top ⊤ M i rfl) fun x => H.forget_pull f ⊤ ⊤ M i x le_top

theorem ac_union (H : RelativeCohomologyLaws Λ) (hL : EtaleTripleLongExactSequence) {N₁ N₂ N : Scheme.{0}} (a₁ : N₁ ⟶ X) (a₂ : N₂ ⟶ X) (b : N ⟶ N₂) [IsClosedImmersion a₁] [IsClosedImmersion a₂]
    [IsClosedImmersion b] (hu : Set.range a₁ ∪ Set.range a₂ = Set.univ) (hb : Set.range b = a₂ ⁻¹' Set.range a₁) (h : IsCohomologyIsomorphism Λ b) : IsCohomologyIsomorphism Λ a₁ := by
  obtain ⟨δ, hδ⟩ := hL Λ
  have T₁ := (hδ a₁ _ _ _ (triple a₁ (co a₁) rfl)).1 (ModuleCat.of Λ Λ)
  have T₂ := (hδ a₂ ⊥ (co a₁) _ ⟨inferInstance, by
    refine (Set.eq_empty_of_forall_notMem fun x hx => ?_).symm
    exact Or.elim (hu.ge (Set.mem_univ x)) hx.1 hx.2, rfl⟩).1 (ModuleCat.of Λ Λ)
  have T₃ := (hδ b _ _ _ (triple b (a₂ ⁻¹ᵁ co a₁) (by rw [hb]; rfl))).1 (ModuleCat.of Λ Λ)
  have z₃ := longExact_zero T₃.2 T₃.1 fun n => (pull_top H b _ n).2 (h n)
  have z₂ := longExact_bijective_second T₂.2 fun n => H.bot _ _ n rfl
  exact fun n => (pull_top H a₁ _ n).1 (longExact_bijective_second T₁.2 (fun n => have := z₃ n; (z₂ n).1.subsingleton) n)

theorem down {X M M₁ N T T' N' : Scheme.{0}} {m : M ⟶ X} {m₁ : M₁ ⟶ X} {a : N ⟶ M} {p : N ⟶ M₁} (w : a ≫ m = p ≫ m₁) {t : T ⟶ X} {t' : T' ⟶ M} {m' : T' ⟶ T}
    (sq : IsPullback t' m' m t) {q : N' ⟶ N} {a' : N' ⟶ T'} (sq' : IsPullback q a' a t') :
    ∃ p' : N' ⟶ pullback m₁ t, p' ≫ pullback.snd _ _ = a' ≫ m' ∧ IsPullback q p' p (pullback.fst _ _) := by
  have s := sq'.paste_vert sq
  refine ⟨pullback.lift (q ≫ p) (a' ≫ m') (by rw [Category.assoc, ← w, s.w]), pullback.lift_snd _ _ _, ?_⟩
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback m₁ t)
  rwa [pullback.lift_snd, ← w]

theorem symm {X M M₁ M₂ : Scheme.{0}} {m : M ⟶ X} {m₁ : M₁ ⟶ X} {m₂ : M₂ ⟶ X} : IsGlued m m₁ m₂ → IsGlued m m₂ m₁ :=
  fun ⟨N₁, N₂, N, a₁, a₂, p₁, p₂, n₁, n₂, t₁, t₂, b₁, b₂, c₁, c₂, u, f₁, f₂, w₁, w₂, s, s'⟩ =>
    ⟨N₂, N₁, N, a₂, a₁, p₂, p₁, n₂, n₁, t₂, t₁, b₂, b₁, c₂, c₁, (Set.union_comm _ _).trans u, f₂, f₁, w₂, w₁, s.flip, s'.flip⟩

theorem half (H : RelativeCohomologyLaws Λ) (hL : EtaleTripleLongExactSequence) {l n : ℕ} [Coef Λ l n] {X M M₁ M₂ : Scheme.{0}} {m : M ⟶ X} {m₁ : M₁ ⟶ X} {m₂ : M₂ ⟶ X}
    [QuasiCompact m₁] [IsSeparated m₁] [QuasiCompact m₂] [IsSeparated m₂] (hg : IsGlued m m₁ m₂) {U : X.Opens} (h : IsAcyclicOn U m₁)
    {T T' : Scheme.{0}} [IsQuasiCompactSeparated T] {t : T ⟶ X} {t' : T' ⟶ M} {m' : T' ⟶ T} (hl : Inv l T) (ht : ∀ y, t y ∈ U) (sq : IsPullback t' m' m t) : IsCohomologyIsomorphism Λ m' := by
  obtain ⟨N₁, N₂, N, a₁, a₂, p₁, p₂, n₁, n₂, t₁, t₂, b₁, b₂, c₁, c₂, u, f₁, f₂, w₁, w₂, s, s'⟩ := hg
  have s₁ := IsPullback.of_hasPullback a₁ t'
  have s₂ := IsPullback.of_hasPullback a₂ t'
  have s₃ := IsPullback.of_hasPullback b₂ (pullback.fst a₂ t')
  obtain ⟨q₁, e₁, r₁⟩ := down w₁ sq s₁
  obtain ⟨q₂, -, r₂⟩ := down w₂ sq s₂
  have : IsQuasiCompactSeparated (pullback m₁ t) := IsQuasiCompactSeparated.of_hom (pullback.snd _ _)
  have : IsQuasiCompactSeparated (pullback m₂ t) := IsQuasiCompactSeparated.of_hom (pullback.snd _ _)
  have : IsClosedImmersion b₂ := MorphismProperty.of_isPullback s c₁
  have A₁ : IsCohomologyIsomorphism Λ q₁ := ac_aff (hl.pull (pullback.snd _ _)) _ _ _ (f₁.bc r₁)
  have A₂ : IsCohomologyIsomorphism Λ q₂ := ac_aff (hl.pull (pullback.snd _ _)) _ _ _ (f₂.bc r₂)
  have A₃ : IsCohomologyIsomorphism Λ (pullback.snd m₁ t) := h.2 Λ t _ _ hl ht (IsPullback.of_hasPullback m₁ t)
  have A₄ : IsCohomologyIsomorphism Λ (pullback.snd b₂ (pullback.fst a₂ t') ≫ q₂) :=
    h.2 Λ _ _ _ (hl.pull (pullback.snd _ _)) (fun y => by rw [pullback.condition, Scheme.Hom.comp_apply]; exact ht _) ((s₃.paste_vert r₂).paste_horiz s')
  have A₅ : IsCohomologyIsomorphism Λ (pullback.snd a₁ t') := by
    refine ac_union H hL _ (pullback.snd a₂ t') _ ?_ ?_ (A₄.left A₂)
    · rw [range_snd s₁, range_snd s₂, ← Set.preimage_union, u, Set.preimage_univ]
    · rw [range_snd s₃, range_snd s₁, range_snd s]
      ext y
      simp only [Set.mem_preimage, ← Scheme.Hom.comp_apply, s₂.w]
  exact IsCohomologyIsomorphism.right (e₁ ▸ A₁.comp A₃) A₅

end AffCoh

open AffCoh in
theorem affCoh : RelativeCohomologyLawsAllRings → EtaleTripleLongExactSequence → St_AffCoh := by
  intro H hL κ _ X M M₁ M₂ f _ _ _ m m₁ m₂ U₁ U₂ ⟨_, _, _⟩ hg h₁ h₂
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsSeparated m₁ := IsSeparated.of_comp m₁ f
  have : IsSeparated m₂ := IsSeparated.of_comp m₂ f
  have : QuasiCompact m₁ := QuasiCompact.of_comp m₁ f
  have : QuasiCompact m₂ := QuasiCompact.of_comp m₂ f
  refine ⟨fun y => ?_, fun Λ _ l n _ T T' _ t t' m' hl ht sq => ?_⟩
  · obtain ⟨N₁, N₂, N, a₁, a₂, p₁, p₂, n₁, n₂, t₁, t₂, b₁, b₂, c₁, c₂, u, f₁, f₂, w₁, w₂, s, s'⟩ := hg
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ : y ∈ Set.range a₁ ∪ Set.range a₂ := u ▸ Set.mem_univ y
    · rw [← Scheme.Hom.comp_apply, w₁, Scheme.Hom.comp_apply]
      exact Or.inl (h₁.1 _)
    · rw [← Scheme.Hom.comp_apply, w₂, Scheme.Hom.comp_apply]
      exact Or.inr (h₂.1 _)
  · have r (U : X.Opens) (y : T) : y ∈ Set.range (pullback.snd U.ι t) ↔ t y ∈ U := by
      rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]; rfl
    let u := pullback.snd U₁.ι t
    let v := pullback.snd U₂.ι t
    have : IsQuasiCompactSeparated (pullback U₁.ι t) := IsQuasiCompactSeparated.of_hom u
    have : IsQuasiCompactSeparated (pullback U₂.ι t) := IsQuasiCompactSeparated.of_hom v
    have : IsQuasiCompactSeparated (pullback u v) := IsQuasiCompactSeparated.of_hom (pullback.fst u v)
    have mv : MayerVietorisSquare₂ u v (pullback.fst u v) (pullback.snd u v) :=
      ⟨inferInstance, inferInstance, IsPullback.of_hasPullback u v, fun y => (show t y ∈ U₁ ∨ t y ∈ U₂ from ht y).imp (r U₁ y).2 (r U₂ y).2⟩
    have su := IsPullback.of_hasPullback m' u
    have sv := IsPullback.of_hasPullback m' v
    have sw := IsPullback.of_hasPullback m' (pullback.fst u v ≫ u)
    refine (ac_iff m').2 (acyc_of_mayerVietoris mv su sv sw _ (bounded_single₂ _) (bounded_single₂ _) (IsCohomologyIsomorphism.on _ _ _ ?_) (IsCohomologyIsomorphism.on _ _ _ ?_) (IsCohomologyIsomorphism.on _ _ _ ?_))
    · exact half (H Λ) hL hg h₁ (hl.pull u) (fun y => by rw [Scheme.Hom.comp_apply]; exact (r U₁ _).1 ⟨y, rfl⟩) (su.paste_horiz sq)
    · exact half (H Λ) hL (symm hg) h₂ (hl.pull v) (fun y => by rw [Scheme.Hom.comp_apply]; exact (r U₂ _).1 ⟨y, rfl⟩) (sv.paste_horiz sq)
    · exact half (H Λ) hL hg h₁ (hl.pull (pullback.fst u v ≫ u))
        (fun y => by rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; exact (r U₁ _).1 ⟨_, rfl⟩) (sw.paste_horiz sq)

end MainClauses.ArithmeticGeometry.Mixed
