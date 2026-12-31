import Gln.Results.AllFields.NormalCone.ZeroSection

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Conic

variable {Λ : Type} [CommRing Λ] {U X Z O O' W W' : Scheme.{0}}

theorem acyc_iff_ext0 (i : Z ⟶ X) [IsClosedImmersion i] {j : U ⟶ X} [IsOpenImmersion j] (hr : Set.range i = (Set.range j)ᶜ) {J : D Λ U} {G K : D Λ X}
    {e : DerivedArrowOver j 0 J G} (he : e.IsExt0) {χ : DerivedArrowOver j 0 J K} (hχ : χ.IsCartesianOfDegree) : (DerivedArrowOver.cartesianArrow i K).Acyc ↔ (DerivedArrowOver.cartesianArrow i G).Acyc := by
  obtain ⟨a, ha⟩ := (key_bij_3g j G he.2 χ hχ 0).2 e
  have ha' : χ.comp a j 0 = e := ha
  obtain ⟨R, T, rfl⟩ := Tri.exists_cone a
  obtain ⟨β, hβ⟩ := factor (Category.id_comp j) hχ (DerivedArrowOver.cartesianArrow j K)
  have cβ : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hβ ▸ DerivedArrowOver.cart_isCartesianOfDegree j K) hχ
  have c : ((DerivedArrowOver.cartesianArrow j K).comp T.a j 0).IsCartesianOfDegree := by
    rw [← hβ, assoc β χ T.a _ (Category.comp_id j) _ (Category.id_comp j), ha']
    exact cβ.comp he.1 _ _
  have hR : (DerivedArrowOver.cartesianArrow i R).Acyc := by
    refine ((DerivedArrowOver.cart_isCartesianOfDegree i R).isPush_closed ?_).acyc
    rw [hr, compl_compl]
    exact van_range j ((res_tri_a T j).1 c)
  obtain ⟨T', A⟩ := T.exists_pull i _ _ _ (DerivedArrowOver.cart_isCartesianOfDegree i G) (DerivedArrowOver.cart_isCartesianOfDegree i K) (DerivedArrowOver.cart_isCartesianOfDegree i R)
  exact ⟨fun h => A.acyc₁ h hR, fun h => A.acyc₂ h hR⟩

theorem exists_smooth_base_change_pushforward {l n : ℕ} [Coef Λ l n] [IsQuasiCompactSeparated O] [IsQuasiCompactSeparated O'] [IsQuasiCompactSeparated W] (hl : Inv l O) {p : W ⟶ O} {g' : W' ⟶ W} {p' : W' ⟶ O'} {g : O' ⟶ O} [Smooth g] (sq : IsPullback g' p' p g)
    {L : D Λ O} {L' : D Λ O'} {ψ : DerivedArrowOver p 0 (done Λ W) L} {ψ' : DerivedArrowOver p' 0 (done Λ W') L'} (h : ψ.IsPush) (h' : ψ'.IsPush) :
    ∃ χ : DerivedArrowOver g 0 L' L, χ.IsCartesianOfDegree ∧ ψ'.comp χ (g' ≫ p) 0 sq.w.symm = (DerivedArrowOver.u g').comp ψ (g' ≫ p) 0 := by
  obtain ⟨φ, hb⟩ := exists_isBC sq ψ (DerivedArrowOver.u g') (DerivedArrowOver.cartesianArrow g L) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨e, ce, he⟩ := push_unique h' (smooth_baseChange_along hl p g φ ψ _ _ hb (bounded_single₂ _) h)
  refine ⟨e.comp (DerivedArrowOver.cartesianArrow g L) g 0, ce.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _, ?_⟩
  rw [← assoc ψ' e _ (Category.comp_id p') _ sq.w.symm, he, hb.w]

theorem section_acyc {l n : ℕ} [Coef Λ l n] [IsQuasiCompactSeparated Z] (hl : Inv l Z) {α : X ⟶ Z} {x : Γ(X, ⊤)} (h : IsAffineLineOver α x) {i : Z ⟶ X} (hi : i ≫ α = 𝟙 Z) {J L : D Λ Z} {K : D Λ X}
    {β : DerivedArrowOver i 0 J K} {φ : DerivedArrowOver α 0 K L} (hβ : β.IsCartesianOfDegree) (hφ : φ.IsCartesianOfDegree) (hL : Bdd L) : β.Acyc :=
  DerivedArrowOver.Acyc.of_comp_right hi (add_zero 0) (hβ.comp hφ _ _).isPush.acyc (h.isPush hl hφ hL).acyc

theorem model {S A : Scheme.{0}} {α : A ⟶ S} {x : Γ(A, ⊤)} (h : IsAffineLineOver α x) {r : W ⟶ A} {y : Γ(W, ⊤)} (hr : IsAffineLineOver r y) :
    ∃ p : W ⟶ A, p ≫ α = r ≫ α ∧ IsConic p (fn r x) y x := by
  obtain ⟨p, p₁, p₂⟩ := gam_A1_ex h (r ≫ α) (fn r x * y)
  refine ⟨p, p₁, p₂.symm, fun T c σ τ e => ?_⟩
  obtain ⟨b, b₁, b₂⟩ := gam_A1_ex h (c ≫ α) σ
  obtain ⟨a, a₁, a₂⟩ := gam_A1_ex hr b τ
  have a₃ : fn a (fn r x) = σ := by rw [← gam_fn_comp, a₁, b₂]
  refine ⟨a, ⟨gam_A1_ext h _ _ (by rw [Category.assoc, p₁, ← Category.assoc, a₁, b₁]) (by rw [gam_fn_comp, p₂, fn_mul, a₃, a₂, e]), a₃, a₂⟩, fun d ⟨d₁, d₂, d₃⟩ => ?_⟩
  refine gam_A1_ext hr _ _ (gam_A1_ext h _ _ ?_ ?_) (d₃.trans a₂.symm)
  · rw [a₁, b₁, Category.assoc, ← p₁, ← Category.assoc, d₁]
  · rw [a₁, b₂, gam_fn_comp, d₂]

end Conic

open Conic in
theorem conic : St_Conic := by
  intro Λ _ l n _ κ _ _ hκ O W A _ α x φ _ p s t hα hp L C ψ T hψ hT
  have hl : Inv l (Sp κ) := inv_of_isUnit hκ.isUnit
  have := IsAff.isAffineHom hα
  have : IsAffine A := isAffine_of_isAffineHom α
  have : IsQuasiCompactSeparated A := IsQuasiCompactSeparated.of_isAffine
  have : IsQuasiCompactSeparated O := IsQuasiCompactSeparated.of_isAffine
  have : Smooth α := by
    have h₁ : IsAff α fun _ : Fin 1 => x := fun T g σ => by
      obtain ⟨a, a₁, a₂⟩ := gam_A1_ex hα g (σ 0)
      exact ⟨a, ⟨a₁, fun k => Subsingleton.elim 0 k ▸ a₂⟩, fun b hb => gam_A1_ext hα _ _ (hb.1.trans a₁.symm) ((hb.2 0).trans a₂.symm)⟩
    have := h₁.smooth
    exact SmoothOfRelativeDimension.smooth 1 α
  obtain ⟨B, r, y, hr, _⟩ := exists_a1 A
  have : IsAffine B := isAffine_of_isAffineHom r
  have : IsQuasiCompactSeparated B := IsQuasiCompactSeparated.of_isAffine
  obtain ⟨p₀, w, h₀⟩ := model hα hr
  obtain ⟨L₀, ψ₀, -, hψ₀⟩ := DerivedArrowOver.exists_push p₀ (done Λ B) 0
  obtain ⟨a₀, ha⟩ := (hψ₀ 0 0 (add_zero 0) _).2 (DerivedArrowOver.u p₀)
  have ha₀ : ψ₀.comp a₀ p₀ 0 = DerivedArrowOver.u p₀ := ha
  obtain ⟨C₀, T₀, rfl⟩ := Tri.exists_cone a₀
  have uα : (DerivedArrowOver.u (Λ := Λ) α).Acyc := (hα.isPush hl (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _)).acyc
  have ur : (DerivedArrowOver.u (Λ := Λ) r).Acyc := (hr.isPush (hl.pull α) (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _)).acyc
  have up : (DerivedArrowOver.u (Λ := Λ) p₀).Acyc := by
    refine DerivedArrowOver.Acyc.of_comp_right w (add_zero 0) ?_ uα
    have := ur.comp uα rfl (add_zero 0)
    rw [DerivedArrowOver.cst_comp] at this ⊢
    exact this
  have aa : T₀.a.Acyc := DerivedArrowOver.Acyc.of_comp_left (Category.comp_id p₀) (add_zero 0) (ha₀ ▸ up) hψ₀.acyc
  obtain ⟨i, hi, -, _, ri⟩ := exists_zero hα
  obtain ⟨o, -, ho⟩ := gam_A1_ex hα (𝟙 _) 1
  let j := (A.basicOpen x).ι
  have : IsQuasiCompactSeparated (A.basicOpen x) := IsQuasiCompactSeparated.of_isAffine
  have : IsQuasiCompactSeparated (pullback p₀ o) := IsQuasiCompactSeparated.of_hom (pullback.snd p₀ o)
  obtain ⟨v, hv⟩ := (gam_unit_of_mem j x fun z => z.2).exists_left_inv
  have hU := scale (bc h₀ (IsPullback.of_hasPullback p₀ j)) hv
  rw [← fn_one (j ≫ α), ← ho] at hU
  obtain ⟨g, sq⟩ := square (bc h₀ (IsPullback.of_hasPullback p₀ o)) (j ≫ α) hU
  obtain ⟨L₁, ψ₁, b₁, hψ₁⟩ := DerivedArrowOver.exists_push (pullback.snd p₀ o) (done Λ _) 0
  obtain ⟨J, ψ₂, -, hψ₂⟩ := DerivedArrowOver.exists_push (pullback.snd p₀ j) (done Λ _) 0
  obtain ⟨χ₀, c₀, -⟩ := exists_smooth_base_change_pushforward (hl.pull α) (IsPullback.of_hasPullback p₀ j) hψ₀ hψ₂
  obtain ⟨χ₁, c₁, -⟩ := exists_smooth_base_change_pushforward hl sq hψ₁ hψ₂
  obtain ⟨χ₂, rfl⟩ := factor rfl (DerivedArrowOver.cart_isCartesianOfDegree α L₁) χ₁
  have c₂ : χ₂.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ c₁ (DerivedArrowOver.cart_isCartesianOfDegree α L₁)
  obtain ⟨G, e, he, -⟩ := exists_isExt0 j J
  have rj : Set.range i = (Set.range j)ᶜ := by rw [ri, Scheme.Opens.range_ι]
  have a₁ : (DerivedArrowOver.cartesianArrow i L₀).Acyc := (acyc_iff_ext0 i rj he c₀).2 ((acyc_iff_ext0 i rj he c₂).1
    (section_acyc hl hα hi (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) ⟨0, b₁⟩))
  have ci : (DerivedArrowOver.u (Λ := Λ) i).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
  obtain ⟨β, hβ⟩ := factor (Category.id_comp i) ci ((DerivedArrowOver.cartesianArrow i L₀).comp T₀.a i 0)
  have cβ : β.IsCartesianOfDegree := (DerivedArrowOver.isCartesianOfDegree_iff_acyc β).2 (DerivedArrowOver.Acyc.of_comp_right (Category.id_comp i) (add_zero 0) (hβ ▸ a₁.comp aa _ _)
    (section_acyc hl hα hi ci (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _)))
  have van : VanOn C₀ (Set.range i) := van_range i ((res_tri_a T₀ i).1 (hβ ▸ cβ.comp ci _ _))
  obtain ⟨g', sq'⟩ := square h₀ φ hp
  obtain ⟨χ, c, hχ⟩ := exists_smooth_base_change_pushforward (hl.pull α) sq' hψ₀ hψ
  have e₁ : T.a.comp (DerivedArrowOver.u φ) φ 0 = χ.comp T₀.a φ 0 := by
    refine (hψ.bij φ (g' ≫ p₀) sq'.w.symm 0 0 (add_zero 0) _).1 ?_
    change ψ.comp _ _ 0 sq'.w.symm = ψ.comp _ _ 0 sq'.w.symm
    rw [← assoc ψ T.a _ (Category.comp_id p) _ sq'.w.symm, ← assoc ψ χ _ sq'.w.symm _ (Category.comp_id _), hT, hχ,
      assoc _ ψ₀ _ _ (Category.comp_id p₀) _ rfl, ha₀, DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]
  obtain ⟨γ, hγ⟩ := T.complete₃ T₀ _ _ e₁
  intro z hz
  refine VanOn.pull (hγ.isCartesian_three_of_one_two (DerivedArrowOver.cst_isCartesianOfDegree _) c) van z ?_
  rw [ri]
  exact fun h => hz ((gam_mem φ x _).1 h)

end MainClauses.ArithmeticGeometry.Mixed
