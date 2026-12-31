import Gln.Results.AllFields.NormalCone.Statement
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed.Deform

variable {S S' O O' U U' W W' A B C T X Y Z : Scheme.{0}} {ι ι' : Type}

theorem comp_fn (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := rfl

theorem mul_fn (a : X ⟶ Y) (s t : Γ(Y, ⊤)) : fn a (s * t) = fn a s * fn a t := map_mul a.appTop.hom s t

theorem unit_fn (a : X ⟶ Y) {s : Γ(Y, ⊤)} (h : IsUnit s) : IsUnit (fn a s) := h.map a.appTop.hom

theorem reindex {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) (e : ι' ≃ ι) : IsAff f fun i => t (e i) := fun T g s => by
  obtain ⟨a, ⟨h₁, h₂⟩, h₃⟩ := h T g fun i => s (e.symm i)
  refine ⟨a, ⟨h₁, fun i => (h₂ _).trans (congrArg s (e.symm_apply_apply i))⟩, fun b hb => h₃ b ⟨hb.1, fun i => ?_⟩⟩
  exact (congrArg (fun z => fn b (t z)) (e.apply_symm_apply i)).symm.trans (hb.2 (e.symm i))

theorem aff_smooth [Finite ι] {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) : Smooth f := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have := (reindex h e.symm).smooth
  exact SmoothOfRelativeDimension.smooth n f

theorem aff_ext {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) {a b : T ⟶ A} (h₁ : a ≫ f = b ≫ f) (h₂ : ∀ i, fn a (t i) = fn b (t i)) : a = b :=
  (h T (b ≫ f) fun i => fn b (t i)).unique ⟨h₁, h₂⟩ ⟨rfl, fun _ => rfl⟩

section

variable {p : W ⟶ O} {s t : Γ(W, ⊤)} {u : Γ(O, ⊤)} {p' : W' ⟶ O'} {e : O' ⟶ O} {e' : W' ⟶ W}

theorem conic_ext (h : IsConic p s t u) {a b : T ⟶ W} (h₁ : a ≫ p = b ≫ p) (hs : fn a s = fn b s) (ht : fn a t = fn b t) : a = b :=
  (h.2 T (b ≫ p) (fn b s) (fn b t) (by rw [← mul_fn, h.1, comp_fn])).unique ⟨h₁, hs, ht⟩ ⟨rfl, rfl, rfl⟩

theorem isConic_baseChange (h : IsConic p s t u) (sq : IsPullback e' p' p e) : IsConic p' (fn e' s) (fn e' t) (fn e u) := by
  refine ⟨by rw [← mul_fn, h.1, ← comp_fn, sq.w, comp_fn], fun T g σ τ hg => ?_⟩
  obtain ⟨a, ⟨h₁, h₂, h₃⟩, -⟩ := h.2 T (g ≫ e) σ τ hg
  refine ⟨sq.lift a g h₁, ⟨sq.lift_snd _ _ _, ?_, ?_⟩, fun b hb => sq.hom_ext ?_ ?_⟩
  · rw [← comp_fn, sq.lift_fst, h₂]
  · rw [← comp_fn, sq.lift_fst, h₃]
  · rw [sq.lift_fst]
    exact conic_ext h (by rw [Category.assoc, sq.w, ← Category.assoc, hb.1, h₁]) (hb.2.1.trans h₂.symm) (hb.2.2.trans h₃.symm)
  · rw [sq.lift_snd, hb.1]

theorem isMultiplicativeGroup_baseChange (h : IsGm p s) (sq : IsPullback e' p' p e) : IsGm p' (fn e' s) := by
  refine ⟨unit_fn e' h.1, fun T g σ hg => ?_⟩
  obtain ⟨a, ⟨h₁, h₂⟩, h₃⟩ := h.2 T (g ≫ e) σ hg
  refine ⟨sq.lift a g h₁, ⟨sq.lift_snd _ _ _, ?_⟩, fun b hb => sq.hom_ext ?_ ?_⟩
  · rw [← comp_fn, sq.lift_fst, h₂]
  · rw [sq.lift_fst]
    exact h₃ _ ⟨by rw [Category.assoc, sq.w, ← Category.assoc, hb.1], hb.2⟩
  · rw [sq.lift_snd, hb.1]

theorem conic_sq (h : IsConic p s t u) (e : O' ⟶ O) {s' t' : Γ(W', ⊤)} (h' : IsConic p' s' t' (fn e u)) : ∃ e' : W' ⟶ W, IsPullback e' p' p e := by
  obtain ⟨e', ⟨h₁, h₂, h₃⟩, -⟩ := h.2 W' (p' ≫ e) s' t' h'.1
  have ex (c : PullbackCone p e) : ∃ l : c.pt ⟶ W', l ≫ p' = c.snd ∧ fn l s' = fn c.fst s ∧ fn l t' = fn c.fst t :=
    (h'.2 _ c.snd (fn c.fst s) (fn c.fst t) (by rw [← mul_fn, h.1, ← comp_fn, c.condition, comp_fn])).exists
  choose l l₁ l₂ l₃ using ex
  refine ⟨e', ⟨h₁⟩, ⟨PullbackCone.IsLimit.mk _ l (fun c => ?_) l₁ fun c z z₁ z₂ => ?_⟩⟩
  · exact conic_ext h (by rw [Category.assoc, h₁, ← Category.assoc, l₁, c.condition]) (by rw [comp_fn, h₂, l₂]) (by rw [comp_fn, h₃, l₃])
  · exact conic_ext h' (by rw [z₂, l₁]) (by rw [l₂, ← z₁, comp_fn, h₂]) (by rw [l₃, ← z₁, comp_fn, h₃])

end

theorem plane {α : A ⟶ S} {x : Option ι → Γ(A, ⊤)} (hα : IsAff α x) {β : B ⟶ S} {y : ι → Γ(B, ⊤)} (hβ : IsAff β y) {γ : C ⟶ B} {c : Bool → Γ(C, ⊤)} (hγ : IsAff γ c) :
    ∃ μ : C ⟶ A, μ ≫ α = γ ≫ β ∧ (∀ j, fn μ (x (some j)) = fn γ (y j)) ∧ IsConic μ (c true) (c false) (x none) := by
  obtain ⟨μ, ⟨m₁, m₂⟩, -⟩ := hα C (γ ≫ β) fun o => o.elim (c true * c false) fun j => fn γ (y j)
  have m₃ (j : ι) : fn μ (x (some j)) = fn γ (y j) := m₂ (some j)
  have m₄ : fn μ (x none) = c true * c false := m₂ none
  refine ⟨μ, m₁, m₃, m₄.symm, fun T g σ τ hg => ?_⟩
  obtain ⟨b, ⟨b₁, b₂⟩, b₃⟩ := hβ T (g ≫ α) fun j => fn g (x (some j))
  obtain ⟨a, ⟨a₁, a₂⟩, a₃⟩ := hγ T b fun i => cond i σ τ
  have a₄ : fn a (c true) = σ := a₂ true
  have a₅ : fn a (c false) = τ := a₂ false
  refine ⟨a, ⟨aff_ext hα ?_ ?_, a₄, a₅⟩, fun z hz => a₃ z ⟨b₃ _ ⟨?_, fun j => ?_⟩, ?_⟩⟩
  · rw [Category.assoc, m₁, ← Category.assoc, a₁, b₁]
  · rintro (_ | j)
    · rw [comp_fn, m₄, mul_fn, a₄, a₅, hg]
    · rw [comp_fn, m₃, ← comp_fn, a₁]
      exact b₂ j
  · rw [Category.assoc, ← m₁, ← Category.assoc, hz.1]
  · rw [comp_fn, ← m₃, ← comp_fn, hz.1]
  · rintro (_ | _)
    · exact hz.2.2
    · exact hz.2.1

variable {p : W ⟶ O} {s t : Γ(W, ⊤)} {u : Γ(O, ⊤)}

theorem conic_affine (h : IsConic p s t u) : IsAffineHom p ∧ LocallyOfFiniteType p := by
  obtain ⟨A, α, x, hα⟩ := exists_isAff O (Option Empty)
  obtain ⟨B, β, y, hβ⟩ := exists_isAff O Empty
  obtain ⟨C, γ, c, hγ⟩ := exists_isAff B Bool
  obtain ⟨μ, m₁, -, m₂⟩ := plane hα hβ hγ
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := hα O (𝟙 O) fun _ => u
  obtain ⟨e', sq⟩ := conic_sq m₂ φ ((hφ none).symm ▸ h)
  have := hα.isAffineHom
  have := hβ.isAffineHom
  have := hγ.isAffineHom
  have := aff_smooth hβ
  have := aff_smooth hγ
  have : IsAffineHom (μ ≫ α) := by rw [m₁]; infer_instance
  have : LocallyOfFiniteType (μ ≫ α) := by rw [m₁]; infer_instance
  exact ⟨MorphismProperty.of_isPullback sq (IsAffineHom.of_comp μ α), MorphismProperty.of_isPullback sq (locallyOfFiniteType_of_comp μ α)⟩

theorem conic_smooth (h : IsConic p s t u) (hu : IsUnit u) : Smooth p := by
  obtain ⟨A, α, x, hα⟩ := exists_isAff O Unit
  let i := (A.basicOpen (x ())).ι
  have hi : IsUnit (fn i (x ())) := by
    refine RingedSpace.isUnit_of_isUnit_germ _ ⊤ _ fun z hz => (Scheme.mem_basicOpen _ _ z hz).mp ?_
    rw [← Scheme.Hom.preimage_basicOpen_top]
    exact z.2
  obtain ⟨v, hv⟩ := hi.exists_right_inv
  have hv' : fn i (x ()) * (v * fn (i ≫ α) u) = fn (i ≫ α) u := by rw [← mul_assoc, hv, one_mul]
  have G : IsConic (i ≫ α) (fn i (x ())) (v * fn (i ≫ α) u) u := by
    refine ⟨hv', fun T g σ τ hg => ?_⟩
    have hσ : IsUnit σ := isUnit_of_mul_isUnit_left (hg ▸ unit_fn g hu)
    obtain ⟨a, ⟨a₁, a₂⟩, a₃⟩ := hα T g fun _ => σ
    have le : Set.range a ⊆ Set.range i := by
      rintro _ ⟨z, rfl⟩
      have : z ∈ a ⁻¹ᵁ A.basicOpen (x ()) := by
        rw [Scheme.Hom.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ (show IsUnit (fn a (x ())) from (a₂ ()).symm ▸ hσ)]
        trivial
      exact ⟨⟨_, this⟩, rfl⟩
    have l₁ : IsOpenImmersion.lift i a le ≫ i ≫ α = g := by rw [IsOpenImmersion.lift_fac_assoc, a₁]
    have l₂ : fn (IsOpenImmersion.lift i a le) (fn i (x ())) = σ := by rw [← comp_fn, IsOpenImmersion.lift_fac]; exact a₂ ()
    refine ⟨IsOpenImmersion.lift i a le, ⟨l₁, l₂, hσ.mul_left_cancel ?_⟩, fun z hz => ?_⟩
    · rw [hg, ← l₂, ← mul_fn, hv', ← comp_fn, l₁]
    · rw [← cancel_mono i, IsOpenImmersion.lift_fac]
      exact a₃ _ ⟨by rw [Category.assoc, hz.1], fun _ => hz.2.1⟩
  obtain ⟨e', sq⟩ := conic_sq G (𝟙 O) (s' := s) (t' := t) h
  have := aff_smooth hα
  exact MorphismProperty.of_isPullback sq (inferInstanceAs (Smooth (i ≫ α)))

theorem comap_span [IsAffine U] [IsAffine U'] (g : U' ⟶ U) (D : U.IdealSheafData) {u : Γ(U, ⊤)} (h : D.ideal ⟨⊤, isAffineOpen_top U⟩ = Ideal.span {u}) :
    (D.comap g).ideal ⟨⊤, isAffineOpen_top U'⟩ = Ideal.span {fn g u} := by
  have key (K : U'.IdealSheafData) : D.comap g ≤ K ↔ fn g u ∈ K.ideal ⟨⊤, isAffineOpen_top U'⟩ := by
    have e : (K.map g).ideal ⟨⊤, isAffineOpen_top U⟩ = (K.ideal ⟨⊤, isAffineOpen_top U'⟩).comap g.appTop.hom :=
      Scheme.IdealSheafData.ideal_map K g ⟨⊤, isAffineOpen_top U⟩ (isAffineOpen_top U')
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
    refine ⟨fun H => ?_, fun H => Scheme.IdealSheafData.le_of_isAffine ?_⟩
    · have := H ⟨⊤, isAffineOpen_top U⟩
      rw [h, e, Ideal.span_singleton_le_iff_mem] at this
      exact this
    · rw [h, e, Ideal.span_singleton_le_iff_mem]
      exact H
  obtain ⟨K, hK⟩ := (Scheme.IdealSheafData.equivOfIsAffine (X := U')).surjective (Ideal.span {fn g u})
  have hK' : K.ideal ⟨⊤, isAffineOpen_top U'⟩ = Ideal.span {fn g u} := hK
  refine le_antisymm (hK' ▸ (key K).mpr (hK' ▸ Ideal.mem_span_singleton_self _) _) ?_
  exact (Ideal.span_singleton_le_iff_mem _).mpr ((key _).mp le_rfl)

end MainClauses.ArithmeticGeometry.Mixed.Deform
