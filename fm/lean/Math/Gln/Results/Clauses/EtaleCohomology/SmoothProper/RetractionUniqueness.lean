import Gln.Results.Clauses.EtaleCohomology.Mixed.ModificationInjective
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.DirectSummandSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory MainClauses.ArithmeticGeometry.Mixed MainClauses.ArithmeticGeometry.Mixed.ModificationInjective

namespace MainClauses.ArithmeticGeometry.Proper

namespace Unique

variable {Λ : Type} [CommRing Λ] {X Y : Scheme.{0}} {π : Y ⟶ X} {P : D Λ X} {φ : DerivedArrowOver π 0 (done Λ Y) P} {η : DerivedArrowOver (𝟙 X) 0 P (done Λ X)}

theorem restrict_inj (U : X.Opens) {M : D Λ X} (v : VanOn M (U : Set X)ᶜ) :
    Injective fun x : DerivedArrowOver π 0 (done Λ Y) M => (DerivedArrowOver.u (π ⁻¹ᵁ U).ι).comp x ((π ⁻¹ᵁ U).ι ≫ π) 0 rfl rfl := by
  have c := DerivedArrowOver.cart_isCartesianOfDegree π M
  have v' : VanOn ((derivedEtalePullback Λ π).obj M) ((π ⁻¹ᵁ U : Y.Opens) : Set Y)ᶜ := fun x hx => (v (x.map π) hx).of_iso ((derivedPullbackCompIso Λ x.x π _ rfl).app M)
  intro x y h
  obtain ⟨x, rfl⟩ := (c.bij (𝟙 Y) π (by simp) 0 0 rfl _).2 x
  obtain ⟨y, rfl⟩ := (c.bij (𝟙 Y) π (by simp) 0 0 rfl _).2 y
  beta_reduce at h
  rw [← as₀ _ x _ π (Category.comp_id _) rfl, ← as₀ _ y _ π (Category.comp_id _) rfl] at h
  rw [(key _ v' _ (DerivedArrowOver.cst_isCartesianOfDegree _)).1 ((c.bij _ _ rfl 0 0 rfl _).1 h)]

theorem factor (p : φ.IsPush) (hη : φ.comp η π 0 (by simp) rfl = DerivedArrowOver.u π) (U : X.Opens) [IsIso (π ∣_ U)] {M : D Λ X} (v : VanOn M (U : Set X)ᶜ)
    (b : DerivedArrowOver (𝟙 X) 0 P M) : ∃ a : DerivedArrowOver (𝟙 X) 0 (done Λ X) M, η.comp a (𝟙 X) 0 (by simp) rfl = b := by
  have e := morphismRestrict_ι π U
  have q : (DerivedArrowOver.u (Λ := Λ) (π ∣_ U)).IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cst_isCartesianOfDegree _)
  obtain ⟨a, ha⟩ := ((q.bij U.ι _ e 0 0 rfl M).comp (key U v _ (DerivedArrowOver.cst_isCartesianOfDegree _))).2
    ((DerivedArrowOver.u (π ⁻¹ᵁ U).ι).comp (φ.comp b π 0 (by simp) rfl) _ 0 rfl rfl)
  refine ⟨a, (p 0 0 rfl _).1 (restrict_inj U v ?_)⟩
  beta_reduce
  rw [← ha, comp_apply, ← as₀ φ η a (𝟙 X) (Category.comp_id _) (Category.comp_id _), hη, ← as₀ _ _ a π rfl (Category.comp_id _),
    ← as₀ _ _ a U.ι e (Category.comp_id _), DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]

theorem cancel (S : St_Sub Λ) [IsQuasiCompactSeparated X] (hπ : UniversalPushforwardBaseChange Λ π) (p : φ.IsPush) (hη : φ.comp η π 0 (by simp) rfl = DerivedArrowOver.u π) (U : X.Opens) [IsIso (π ∣_ U)]
    (hY : ∀ (Z : Scheme.{0}) (i : Z ⟶ Y) [IsClosedImmersion i], Set.range i = ((π ⁻¹ᵁ U : Y.Opens) : Set Y)ᶜ → ∀ (L) (c : DerivedArrowOver (i ≫ π) 0 (done Λ Z) L), c.IsPush →
      Subsingleton (DerivedArrowOver (𝟙 X) 0 (done Λ X) L)) :
    Injective fun r : DerivedArrowOver (𝟙 X) 0 (done Λ X) P => r.comp η (𝟙 X) 0 (by simp) rfl := by
  intro r r' h
  obtain ⟨E, i, _, K₁, K₃, T, c, hi, hc, v₁, b₁⟩ := exists_tri S (π ⁻¹ᵁ U)
  obtain ⟨L₁, P', L₃, R, φ₁, φ', φ₃, -, p₁, p', p₃⟩ := T.exists_push π b₁ (bounded_single₂ _)
  have := hY E i hi _ _ (hc.comp p₃ rfl rfl)
  obtain ⟨e, rfl⟩ := (p 0 0 rfl _).2 φ'
  have he : e.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).1 (DerivedArrowOver.IsPush.of_comp _ _ p' p)
  obtain ⟨a, ha⟩ := factor p hη U (vanOn_push hπ p₁ b₁ v₁) (e.comp R.a (𝟙 X) 0 (by simp) rfl)
  obtain ⟨y, hy⟩ := R.hom_pullback_exact_two (𝟙 X) 0 _ ((r - r').comp e (𝟙 X) 0 (by simp) rfl) (by
    rw [as₀ _ _ _ (𝟙 X), ← ha, ← as₀ _ _ _ (𝟙 X) (Category.comp_id _) (Category.comp_id _), sub_comp3e, sub_eq_zero.2 h, DerivedArrowOver.zero_comp])
  rw [Subsingleton.elim y 0, DerivedArrowOver.zero_comp, eq_comm, sub_comp3e, sub_eq_zero] at hy
  exact (he.bij _ _ (by simp) 0 0 rfl _).1 hy

theorem transport (p : φ.IsPush) (hη : φ.comp η π 0 (by simp) rfl = DerivedArrowOver.u π) {r : DerivedArrowOver (𝟙 X) 0 (done Λ X) P} (hr : r.comp η (𝟙 X) 0 (by simp) rfl = DerivedArrowOver.id _)
    (hu : Injective fun r : DerivedArrowOver (𝟙 X) 0 (done Λ X) P => r.comp η (𝟙 X) 0 (by simp) rfl) (γ : X ⟶ X) [IsIso γ] (δ : Y ⟶ Y) (h : δ ≫ π = π ≫ γ) :
    ∃ θ : DerivedArrowOver γ 0 P P, φ.comp θ (π ≫ γ) 0 rfl rfl = (DerivedArrowOver.u δ).comp φ (π ≫ γ) 0 h rfl ∧ r.comp θ γ 0 (by simp) rfl = (DerivedArrowOver.u γ).comp r γ 0 (by simp) rfl := by
  have q : (DerivedArrowOver.u (Λ := Λ) γ).IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cst_isCartesianOfDegree _)
  obtain ⟨θ, hθ⟩ := (p.bij γ _ rfl 0 0 rfl P).2 ((DerivedArrowOver.u δ).comp φ (π ≫ γ) 0 h rfl)
  obtain ⟨r', hr'⟩ := (q 0 0 rfl P).2 (r.comp θ γ 0 (by simp) rfl)
  beta_reduce at hθ hr'
  have e : θ.comp η γ 0 (by simp) rfl = η.comp (DerivedArrowOver.u γ) γ 0 (by simp) rfl := by
    apply (p.bij γ _ rfl 0 0 rfl _).1
    beta_reduce
    rw [← as₀ φ θ η γ rfl (Category.comp_id _), hθ, as₀ _ φ η π, ← as₀ φ η _ γ (Category.comp_id _) rfl, hη, DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]
  obtain rfl : r = r' := hu ((q 0 0 rfl _).1 (by
    beta_reduce
    rw [← as₀ _ r' η (𝟙 X) (Category.comp_id _) (Category.comp_id _), hr', as₀ r θ η γ, e,
      ← as₀ r η _ γ (Category.comp_id _) (Category.id_comp _), hr, DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]))
  exact ⟨θ, hθ, hr'.symm⟩

end Unique

theorem unique : OpenClosedFunctorLaws → RelativeCohomologyLawsAllRings → SchemeBaseChangeLaws → St_Semi → St_Unique := by
  intro hS _ B semi Λ _ l n _ κ _ _ hl X Y _ f d _ π W ⟨pr, iso, sm, sm'⟩ i
  have hπ := (B.pbc f π Λ hl pr).2
  have hY (m : ℤ) (hm : m ≤ 1) (Z : Scheme.{0}) (e : Z ⟶ Y) [IsClosedImmersion e] (he : Set.range e = ((π ⁻¹ᵁ W : Y.Opens) : Set Y)ᶜ) (L)
      (c : DerivedArrowOver (e ≫ π) 0 (done Λ Z) L) (hc : c.IsPush) : Subsingleton (DerivedArrowOver (𝟙 X) m (done Λ X) L) :=
    semi Λ κ hl f d (e ≫ π) ((B.comp f π e).2 pr) (by rw [Category.assoc]; exact (B.finite (π ≫ f) e d).2 (he ▸ sm')) L c hc m hm
  obtain ⟨P, φ, η, r, p, hη, hr⟩ := retraction (hS Λ) hπ W
    (fun Z e _ he L c hc => semi Λ κ hl f d e (by simpa using (B.comp f (𝟙 X) e).2 (B.comp f (𝟙 X) e).1) ((B.finite f e d).2 (he ▸ sm)) L c hc 0 (by omega))
    (hY 1 le_rfl)
  have z := zero_add (i : ℤ)
  let a := (LinearEquiv.ofBijective (φ.actLinearMap i i z) (p.acyc i i z)).trans (extCohomologyEquiv Y (.of Λ Λ) i).symm
  let b := (extCohomologyEquiv X (.of Λ Λ) i).symm.toLinearMap ∘ₗ r.actLinearMap i i z
  have ha (c) : extCohomologyEquiv Y _ i (a c) = φ.act c i := LinearEquiv.apply_symm_apply _ _
  have hb (c) : extCohomologyEquiv X _ i (b c) = r.act c i := LinearEquiv.apply_symm_apply _ _
  refine ⟨(b ∘ₗ a.symm.toLinearMap).toAddMonoidHom, fun x => ?_, fun γ δ _ _ h y => ?_⟩
  · have : ConstantSheafCohomology.pull π _ i x = a (η.act (extCohomologyEquiv X _ i x) i) := (extCohomologyEquiv Y _ i).injective (by
      rw [ha, extCohomologyEquiv_pull, DerivedArrowOver.act_act φ η _ (Category.comp_id π) z z (zero_add 0), hη])
    change b (a.symm _) = x
    apply (extCohomologyEquiv X _ i).injective
    rw [this, a.symm_apply_apply, hb, DerivedArrowOver.act_act r η _ (Category.comp_id _) z z (zero_add 0), hr, DerivedArrowOver.act_id_map _ _ z, DerivedArrowOver.id_comp]
  · obtain ⟨θ, h₁, h₂⟩ := Unique.transport p hη hr (Unique.cancel (hS Λ) hπ p hη W (hY 0 (by omega))) γ δ h
    obtain ⟨c, rfl⟩ := a.surjective y
    have : ConstantSheafCohomology.pull δ _ i (a c) = a (θ.act c i) := (extCohomologyEquiv Y _ i).injective (by
      rw [ha, extCohomologyEquiv_pull, ha, DerivedArrowOver.act_act φ θ _ rfl z z (zero_add 0), DerivedArrowOver.act_act _ φ _ h z z (zero_add 0), h₁])
    change b (a.symm _) = ConstantSheafCohomology.pull γ _ i (b (a.symm _))
    apply (extCohomologyEquiv X _ i).injective
    rw [this, a.symm_apply_apply, a.symm_apply_apply, extCohomologyEquiv_pull, hb, hb, DerivedArrowOver.act_act r θ _ (Category.id_comp _) z z (zero_add 0),
      DerivedArrowOver.act_act _ r _ (Category.comp_id _) z z (zero_add 0), h₂]

end MainClauses.ArithmeticGeometry.Proper
