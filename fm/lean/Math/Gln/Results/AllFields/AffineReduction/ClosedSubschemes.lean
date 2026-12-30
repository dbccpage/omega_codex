import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.Noetherian

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits AffineSpace

namespace MainClauses.ArithmeticGeometry.Mixed.AffGeom

variable {S T X M : Scheme.{0}} {n m : Type}

theorem app_comp {A B C : Scheme.{0}} (a : A ⟶ B) (b : B ⟶ C) (t : Γ(C, ⊤)) : (a ≫ b).appTop t = a.appTop (b.appTop t) := rfl

theorem ext' {a b : T ⟶ 𝔸(n; S)} (h₁ : a ≫ 𝔸(n; S) ↘ S = b ≫ 𝔸(n; S) ↘ S)
    (h₂ : ∀ i, (a.appTop (coord S i) : Γ(T, ⊤)) = b.appTop (coord S i)) : a = b := hom_ext h₁ h₂

theorem hv (f : T ⟶ S) (v : n → Γ(T, ⊤)) (i : n) : (homOfVector f v).appTop (coord S i) = v i := homOfVector_appTop_coord f v i

theorem comp_homOfVector_appTop_coord (a : X ⟶ T) (f : T ⟶ S) (v : n → Γ(T, ⊤)) (i : n) : (a ≫ homOfVector f v).appTop (coord S i) = a.appTop (v i) := by
  rw [app_comp, hv]

theorem univ (e : m ≃ n) (g : T ⟶ S) (s : m → Γ(T, ⊤)) :
    ∃! a : T ⟶ 𝔸(n; S), a ≫ 𝔸(n; S) ↘ S = g ∧ ∀ i, a.appTop (coord S (e i)) = s i := by
  refine ⟨homOfVector g (s ∘ e.symm), ⟨homOfVector_over _ _, fun i => (hv _ _ _).trans (by simp)⟩, fun a ha => ext' ?_ fun i => ?_⟩
  · rw [ha.1, homOfVector_over]
  · obtain ⟨j, rfl⟩ := e.surjective i
    exact (ha.2 j).trans ((hv g (s ∘ e.symm) (e j)).trans (by simp)).symm

theorem exists_closed [IsAffine M] [IsAffine S] (g : M ⟶ S) [LocallyOfFiniteType g] :
    ∃ (a : ℕ) (s : Fin a → Γ(M, ⊤)), IsClosedImmersion (homOfVector g s) := by
  have h : g.appTop.hom.FiniteType := (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp inferInstance
  let _ := g.appTop.hom.toAlgebra
  obtain ⟨a, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (show Algebra.FiniteType Γ(S, ⊤) Γ(M, ⊤) from h)
  refine ⟨a, fun i => φ (.X i), .of_surjective_of_isAffine _ fun y => ?_⟩
  obtain ⟨p, rfl⟩ := hφ y
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨(𝔸(Fin a; S) ↘ S).appTop r, ?_⟩
    refine (app_comp _ _ _).symm.trans ?_
    rw [homOfVector_over]
    exact (φ.commutes r).symm
  | add p q hp hq =>
    obtain ⟨x, hx⟩ := hp
    obtain ⟨y, hy⟩ := hq
    exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩
  | mul_X p i hp =>
    obtain ⟨x, hx⟩ := hp
    exact ⟨x * coord S i, by rw [map_mul, map_mul, hx, hv]⟩

theorem sep_of_over {a : 𝔸(n; S) ⟶ T} (t : T ⟶ S) (h : a ≫ t = 𝔸(n; S) ↘ S) : IsSeparated a :=
  have : IsSeparated (a ≫ t) := by rw [h]; infer_instance
  .of_comp a t

theorem image_finite {D P B : Scheme.{0}} (d : D ⟶ P) (q : P ⟶ B) [IsSeparated q] [LocallyOfFiniteType q] [IsFinite (d ≫ q)] :
    Surjective d.toImage ∧ IsFinite (d.imageι ≫ q) := by
  have : IsFinite d := .of_comp d q
  have h1 : IsFinite (d.toImage ≫ d.imageι ≫ q) := by rw [Scheme.Hom.toImage_imageι_assoc]; infer_instance
  have : IsFinite d.toImage := .of_comp _ (d.imageι ≫ q)
  have hs : Surjective d.toImage := inferInstance
  have : UniversallyClosed (d.imageι ≫ q) := .of_comp_surjective d.toImage _
  have : IsProper (d.imageι ≫ q) := {}
  have : LocallyQuasiFinite (d.imageι ≫ q) := by
    refine .of_finite_preimage_singleton _ fun y => ?_
    refine Set.Finite.of_preimage (f := d.toImage) ?_ hs.1
    refine ((d.toImage ≫ d.imageι ≫ q).finite_preimage_singleton y).subset fun x hx => ?_
    simpa only [Set.mem_preimage, Scheme.Hom.comp_apply] using hx
  exact ⟨hs, .of_isProper_of_locallyQuasiFinite _⟩

theorem prod_closed {k : Type} (g : M ⟶ S) (s : n → Γ(M, ⊤)) [IsClosedImmersion (homOfVector g s)] (u : n → k) (v : m → k)
    (c : 𝔸(m; M) ⟶ 𝔸(k; S)) (h : c ≫ 𝔸(k; S) ↘ S = 𝔸(m; M) ↘ M ≫ g)
    (hu : ∀ i, c.appTop (coord S (u i)) = (𝔸(m; M) ↘ M).appTop (s i)) (hw : ∀ i, c.appTop (coord S (v i)) = coord M i) :
    IsClosedImmersion c := by
  let r : 𝔸(k; S) ⟶ 𝔸(m; 𝔸(n; S)) := homOfVector (homOfVector (𝔸(k; S) ↘ S) fun i => coord S (u i)) fun i => coord S (v i)
  have : IsSeparated r := sep_of_over (𝔸(m; 𝔸(n; S)) ↘ 𝔸(n; S) ≫ 𝔸(n; S) ↘ S) (by simp only [r, homOfVector_over_assoc, homOfVector_over])
  have e : c ≫ r = map m (homOfVector g s) := by
    refine ext' ?_ fun i => ?_
    · rw [Category.assoc, homOfVector_over, map_over]
      refine ext' ?_ fun i => ?_
      · rw [Category.assoc, Category.assoc, homOfVector_over, homOfVector_over, h]
      · rw [comp_homOfVector_appTop_coord, comp_homOfVector_appTop_coord, hu]
    · rw [comp_homOfVector_appTop_coord, hw, map_appTop_coord]
  have : IsClosedImmersion (c ≫ r) := by
    rw [e]
    exact MorphismProperty.of_isPullback (isPullback_map (n := m) (homOfVector g s)).flip inferInstance
  exact .of_comp c r

theorem glue {M₁ M₂ : Scheme.{0}} [IsAffine S] (f : X ⟶ S) [IsSeparated f] [LocallyOfFiniteType f] [IsAffine M₁] [IsAffine M₂]
    (m₁ : M₁ ⟶ X) (m₂ : M₂ ⟶ X) [LocallyOfFiniteType m₁] [LocallyOfFiniteType m₂] :
    ∃ (M : Scheme.{0}) (m : M ⟶ X) (n₁ n₂ : ℕ) (a₁ : 𝔸(Fin n₁; M₁) ⟶ M) (a₂ : 𝔸(Fin n₂; M₂) ⟶ M)
      (b₁ : pullback m₁ m₂ ⟶ 𝔸(Fin n₁; M₁)) (b₂ : pullback m₁ m₂ ⟶ 𝔸(Fin n₂; M₂)), IsAffine M ∧ LocallyOfFiniteType m ∧
      IsClosedImmersion a₁ ∧ IsClosedImmersion a₂ ∧ Set.range a₁ ∪ Set.range a₂ = Set.univ ∧
      a₁ ≫ m = 𝔸(Fin n₁; M₁) ↘ M₁ ≫ m₁ ∧ a₂ ≫ m = 𝔸(Fin n₂; M₂) ↘ M₂ ≫ m₂ ∧ IsPullback b₁ b₂ a₁ a₂ ∧
      IsPullback (b₁ ≫ 𝔸(Fin n₁; M₁) ↘ M₁) (b₂ ≫ 𝔸(Fin n₂; M₂) ↘ M₂) m₁ m₂ := by
  obtain ⟨a, s₁, h₁⟩ := exists_closed (m₁ ≫ f)
  obtain ⟨b, s₂, h₂⟩ := exists_closed (m₂ ≫ f)
  let p₁ := 𝔸(Fin b; M₁) ↘ M₁
  let p₂ := 𝔸(Fin a; M₂) ↘ M₂
  let i₁ : 𝔸(Fin b; M₁) ⟶ 𝔸(Fin a ⊕ Fin b; X) := homOfVector (p₁ ≫ m₁) (Sum.elim (fun i => p₁.appTop (s₁ i)) (coord M₁))
  let i₂ : 𝔸(Fin a; M₂) ⟶ 𝔸(Fin a ⊕ Fin b; X) := homOfVector (p₂ ≫ m₂) (Sum.elim (coord M₂) fun i => p₂.appTop (s₂ i))
  let q := map (Fin a ⊕ Fin b) f
  have : IsSeparated q := MorphismProperty.of_isPullback (isPullback_map (n := Fin a ⊕ Fin b) f).flip inferInstance
  have : LocallyOfFiniteType q := MorphismProperty.of_isPullback (isPullback_map (n := Fin a ⊕ Fin b) f).flip inferInstance
  have c₁ : IsClosedImmersion (i₁ ≫ q) := prod_closed (m₁ ≫ f) s₁ Sum.inl Sum.inr _
    (by rw [Category.assoc, map_over, homOfVector_over_assoc, Category.assoc])
    (fun i => by rw [app_comp, map_appTop_coord, hv]; rfl) (fun i => by rw [app_comp, map_appTop_coord, hv]; rfl)
  have c₂ : IsClosedImmersion (i₂ ≫ q) := prod_closed (m₂ ≫ f) s₂ Sum.inr Sum.inl _
    (by rw [Category.assoc, map_over, homOfVector_over_assoc, Category.assoc])
    (fun i => by rw [app_comp, map_appTop_coord, hv]; rfl) (fun i => by rw [app_comp, map_appTop_coord, hv]; rfl)
  let d := coprod.desc i₁ i₂
  have : IsFinite (d ≫ q) := by rw [coprod.desc_comp]; infer_instance
  obtain ⟨hs, hf⟩ := image_finite d q
  have e₁ : (coprod.inl ≫ d.toImage) ≫ d.imageι = i₁ := by rw [Category.assoc, Scheme.Hom.toImage_imageι, coprod.inl_desc]
  have e₂ : (coprod.inr ≫ d.toImage) ≫ d.imageι = i₂ := by rw [Category.assoc, Scheme.Hom.toImage_imageι, coprod.inr_desc]
  let b₁ : pullback m₁ m₂ ⟶ 𝔸(Fin b; M₁) := homOfVector (pullback.fst _ _) fun i => (pullback.snd m₁ m₂).appTop (s₂ i)
  let b₂ : pullback m₁ m₂ ⟶ 𝔸(Fin a; M₂) := homOfVector (pullback.snd _ _) fun i => (pullback.fst m₁ m₂).appTop (s₁ i)
  have hb₁ : b₁ ≫ p₁ = pullback.fst _ _ := homOfVector_over _ _
  have hb₂ : b₂ ≫ p₂ = pullback.snd _ _ := homOfVector_over _ _
  have w : b₁ ≫ i₁ = b₂ ≫ i₂ := by
    refine ext' ?_ fun i => ?_
    · rw [Category.assoc, Category.assoc, homOfVector_over, homOfVector_over, reassoc_of% hb₁, reassoc_of% hb₂, pullback.condition]
    · rw [comp_homOfVector_appTop_coord, comp_homOfVector_appTop_coord]
      cases i with
      | inl i => exact ((app_comp b₁ p₁ _).symm.trans (by rw [hb₁])).trans (hv _ _ i).symm
      | inr i => exact (hv _ _ i).trans ((app_comp b₂ p₂ _).symm.trans (by rw [hb₂])).symm
  refine ⟨d.image, d.imageι ≫ 𝔸(Fin a ⊕ Fin b; X) ↘ X, b, a, coprod.inl ≫ d.toImage, coprod.inr ≫ d.toImage, b₁, b₂,
    isAffine_of_isAffineHom (d.imageι ≫ q), inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : IsClosedImmersion ((coprod.inl ≫ d.toImage) ≫ d.imageι ≫ q) := by rw [← Category.assoc, e₁]; exact c₁
    exact .of_comp _ (d.imageι ≫ q)
  · have : IsClosedImmersion ((coprod.inr ≫ d.toImage) ≫ d.imageι ≫ q) := by rw [← Category.assoc, e₂]; exact c₂
    exact .of_comp _ (d.imageι ≫ q)
  · refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨x, rfl⟩ := hs.1 y
    obtain ⟨x | x, rfl⟩ := (coprodMk _ _).surjective x
    · exact .inl ⟨x, by rw [coprodMk_inl, Scheme.Hom.comp_apply]⟩
    · exact .inr ⟨x, by rw [coprodMk_inr, Scheme.Hom.comp_apply]⟩
  · rw [← Category.assoc, e₁, homOfVector_over]
  · rw [← Category.assoc, e₂, homOfVector_over]
  · have w' : b₁ ≫ coprod.inl ≫ d.toImage = b₂ ≫ coprod.inr ≫ d.toImage := by
      rw [← cancel_mono d.imageι, Category.assoc, e₁, Category.assoc, e₂, w]
    have key : ∀ {T : Scheme.{0}} (u : T ⟶ _) (v : T ⟶ _), u ≫ coprod.inl ≫ d.toImage = v ≫ coprod.inr ≫ d.toImage → u ≫ i₁ = v ≫ i₂ :=
      fun u v h => by rw [← e₁, ← e₂, ← Category.assoc u, h, Category.assoc]
    have key' : ∀ {T : Scheme.{0}} (u : T ⟶ _) (v : T ⟶ _), u ≫ i₁ = v ≫ i₂ → (u ≫ p₁) ≫ m₁ = (v ≫ p₂) ≫ m₂ := fun u v h => by
      have := congrArg (· ≫ 𝔸(Fin a ⊕ Fin b; X) ↘ X) h
      simpa only [i₁, i₂, Category.assoc, homOfVector_over] using this
    have key'' : ∀ {T : Scheme.{0}} (u : T ⟶ _) (v : T ⟶ _), u ≫ i₁ = v ≫ i₂ → ∀ i,
        (u.appTop (Sum.elim (fun i => p₁.appTop (s₁ i)) (coord M₁) i) : Γ(T, ⊤)) = v.appTop (Sum.elim (coord M₂) (fun i => p₂.appTop (s₂ i)) i) :=
      fun u v h i => (comp_homOfVector_appTop_coord u _ _ i).symm.trans ((congrArg (fun z : _ ⟶ 𝔸(Fin a ⊕ Fin b; X) => (z.appTop (coord X i) : Γ(_, ⊤))) h).trans (comp_homOfVector_appTop_coord v _ _ i))
    refine ⟨⟨w'⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => pullback.lift _ _ (key' _ _ (key _ _ c.condition))) (fun c => ?_) (fun c => ?_) fun c z hz₁ hz₂ => ?_⟩⟩
    · refine ext' ?_ fun i => ?_
      · rw [Category.assoc, homOfVector_over, pullback.lift_fst]
      · rw [comp_homOfVector_appTop_coord, ← app_comp, pullback.lift_snd]
        exact (key'' _ _ (key _ _ c.condition) (.inr i)).symm
    · refine ext' ?_ fun i => ?_
      · rw [Category.assoc, homOfVector_over, pullback.lift_snd]
      · rw [comp_homOfVector_appTop_coord, ← app_comp, pullback.lift_fst]
        exact key'' _ _ (key _ _ c.condition) (.inl i)
    · refine pullback.hom_ext ?_ ?_
      · rw [pullback.lift_fst, ← hz₁, Category.assoc, hb₁]
      · rw [pullback.lift_snd, ← hz₂, Category.assoc, hb₂]
  · rw [hb₁, hb₂]
    exact .of_hasPullback _ _

theorem mem_basic (a : X ⟶ T) (t : Γ(T, ⊤)) (x : X) : a x ∈ T.basicOpen t ↔ x ∈ X.basicOpen (a.appTop t : Γ(X, ⊤)) := by
  rw [← Scheme.Hom.preimage_basicOpen_top]
  rfl

theorem embed [IsAffine S] [IsLocallyNoetherian S] [Nonempty S] [IsAffine M] (f : M ⟶ S) [LocallyOfFiniteType f] (V : M.Opens) :
    ∃ (k : Type) (_ : Finite k) (a : ℕ) (e : M ⟶ 𝔸(k; S)) (l : 𝔸(Fin a; S) ⟶ 𝔸(k; S)), IsClosedImmersion e ∧ IsClosedImmersion l ∧
      e ≫ 𝔸(k; S) ↘ S = f ∧ l ≫ 𝔸(k; S) ↘ S = 𝔸(Fin a; S) ↘ S ∧ e ⁻¹' Set.range l = (V : Set M)ᶜ ∧ (Set.range e ∪ Set.range l)ᶜ.Nonempty := by
  obtain ⟨a, s, hc⟩ := exists_closed f
  have : IsNoetherian M := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  obtain ⟨J, hJ, hV⟩ := (isCompact_and_isOpen_iff_finite_and_eq_biUnion_basicOpen (U := (V : Set M))).mp
    ⟨TopologicalSpace.NoetherianSpace.isCompact _, V.isOpen⟩
  have := hJ.to_subtype
  choose G hG using (IsClosedImmersion.isAffine_surjective_of_isAffine (homOfVector f s)).2
  let g : Option J → Γ(𝔸(Fin a; S), ⊤) := fun j => j.elim 0 fun j => G j.1
  let e : M ⟶ 𝔸(Fin a ⊕ Option J; S) := homOfVector f (Sum.elim s fun _ => 0)
  let l : 𝔸(Fin a; S) ⟶ 𝔸(Fin a ⊕ Option J; S) := homOfVector (𝔸(Fin a; S) ↘ S) (Sum.elim (coord S) g)
  let r : 𝔸(Fin a ⊕ Option J; S) ⟶ 𝔸(Fin a; S) := homOfVector (_ ↘ S) fun i => coord S (.inl i)
  have : IsSeparated r := sep_of_over _ (homOfVector_over _ _)
  have he : e ≫ r = homOfVector f s := by
    refine ext' ?_ fun i => ?_
    · rw [Category.assoc, homOfVector_over, homOfVector_over, homOfVector_over]
    · rw [comp_homOfVector_appTop_coord, hv, hv]; rfl
  have hl : l ≫ r = 𝟙 _ := by
    refine ext' ?_ fun i => ?_
    · rw [Category.assoc, homOfVector_over, homOfVector_over, Category.id_comp]
    · rw [comp_homOfVector_appTop_coord, hv]; rfl
  have h0 : ∀ x j, e x ∉ (𝔸(Fin a ⊕ Option J; S)).basicOpen (coord S (.inr j)) := fun x j h => by
    rw [mem_basic, hv] at h
    have h' : x ∈ M.basicOpen (0 : Γ(M, ⊤)) := h
    rw [Scheme.basicOpen_zero] at h'
    exact h'
  refine ⟨_, inferInstance, a, e, l, ?_, ?_, homOfVector_over _ _, homOfVector_over _ _, ?_, ?_⟩
  · have : IsClosedImmersion (e ≫ r) := by rw [he]; exact hc
    exact .of_comp e r
  · have : IsClosedImmersion (l ≫ r) := by rw [hl]; infer_instance
    exact .of_comp l r
  · ext x
    constructor
    · rintro ⟨y, hy⟩ hx
      rw [hV] at hx
      obtain ⟨j, hj, hx⟩ := Set.mem_iUnion₂.mp hx
      have hy' : y = homOfVector f s x := by
        rw [← he, Scheme.Hom.comp_apply, ← hy, ← Scheme.Hom.comp_apply, hl]; rfl
      refine h0 x (some ⟨j, hj⟩) ?_
      rw [← hy, mem_basic, hv, hy', mem_basic]
      have : (homOfVector f s).appTop (G j) = j := hG j
      change x ∈ M.basicOpen ((homOfVector f s).appTop (G j))
      rw [this]
      exact hx
    · intro hx
      let ξ := M.fromSpecResidueField x
      have : ξ ≫ e = (ξ ≫ homOfVector f s) ≫ l := by
        refine ext' ?_ fun i => ?_
        · rw [Category.assoc, Category.assoc, Category.assoc, homOfVector_over, homOfVector_over, homOfVector_over]
        · rw [comp_homOfVector_appTop_coord, comp_homOfVector_appTop_coord]
          obtain i | _ | j := i
          · exact (comp_homOfVector_appTop_coord ξ f s i).symm
          · exact (map_zero _).trans (map_zero _).symm
          · refine (map_zero _).trans (Eq.symm ?_)
            change ξ.appTop ((homOfVector f s).appTop (G j.1)) = 0
            rw [hG]
            refine (basicOpen_eq_bot_iff _).mp (eq_bot_iff.mpr fun z hz => hx ?_)
            have hz' := (mem_basic ξ j.1 z).mpr hz
            rw [Scheme.fromSpecResidueField_apply] at hz'
            rw [hV]
            exact Set.mem_iUnion₂.mpr ⟨j.1, j.2, hz'⟩
      refine ⟨(ξ ≫ homOfVector f s) default, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← this, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  · obtain ⟨z⟩ : Nonempty S := inferInstance
    let o : S ⟶ 𝔸(Fin a ⊕ Option J; S) := homOfVector (𝟙 S) fun _ => 1
    have ho : o z ∈ (𝔸(Fin a ⊕ Option J; S)).basicOpen (coord S (.inr none)) := by
      rw [mem_basic, hv, Scheme.basicOpen_one]; trivial
    refine ⟨o z, ?_⟩
    rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · exact h0 x none (hx ▸ ho)
    · rw [← hy, mem_basic, hv] at ho
      have h' : y ∈ (𝔸(Fin a; S)).basicOpen (0 : Γ(𝔸(Fin a; S), ⊤)) := ho
      rw [Scheme.basicOpen_zero] at h'
      exact h'

end MainClauses.ArithmeticGeometry.Mixed.AffGeom
