import Gln.Results.AllFields.NormalCone.Statement
import Gln.Results.AllFields.NormalCone.Vanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Restrict

variable {O W A S : Scheme.{0}}

theorem zer (g : W ⟶ O) (r : Γ(O, ⊤)) (y : W) : y ∈ SectionZeroSet (fn g r) ↔ g y ∈ SectionZeroSet r := by
  rw [SectionZeroSet, ← Scheme.preimage_basicOpen_top]; rfl

theorem reindex {ι ι' : Type} {a : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff a t) (e : ι' ≃ ι) : IsAff a fun b => t (e b) := fun T g s => by
  obtain ⟨k, ⟨h₁, h₂⟩, -⟩ := h T g fun b => s (e.symm b)
  refine ⟨k, ⟨h₁, fun b => by rw [h₂, e.symm_apply_apply]⟩, fun k' ⟨h₃, h₄⟩ => h.ext_g1 (h₃.trans h₁.symm) fun b => ?_⟩
  rw [h₂, ← h₄]
  simp only [e.apply_symm_apply]

theorem split {ι : Type} {B : Scheme.{0}} {α : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff α t) {β : B ⟶ S} {x} (hB : IsAffineLineOver β x) (o : ι) :
    ∃ a : A ⟶ B, fn a x = t o ∧ IsAff a fun b : {b // b ≠ o} => t b := by
  classical
  obtain ⟨a, ⟨a₁, a₂⟩, -⟩ := hB A α fun _ => t o
  refine ⟨a, a₂ (), fun T g s => ?_⟩
  obtain ⟨k, ⟨h₁, h₂⟩, -⟩ := h T (g ≫ β) fun b => if e : b = o then fn g x else s ⟨b, e⟩
  refine ⟨k, ⟨IsAff.ext_g1 hB (by rw [Category.assoc, a₁, h₁]) fun _ => by rw [fn_comp_g1, a₂ (), h₂, dite_eq_left rfl], fun b => by rw [h₂, dite_eq_right b.2]⟩,
    fun k' ⟨h₃, h₄⟩ => h.ext_g1 (by rw [h₁, ← h₃, Category.assoc, a₁]) fun b => ?_⟩
  rw [h₂]
  split_ifs with e
  · rw [e, ← a₂ (), ← fn_comp_g1, h₃]
  · exact h₄ ⟨b, e⟩

theorem isConic_baseChange {O' W' : Scheme.{0}} {p : W ⟶ O} {s t u} (h : IsConic p s t u) {p' : W' ⟶ O'} {g' : W' ⟶ W} {g : O' ⟶ O} (sq : IsPullback g' p' p g) :
    IsConic p' (fn g' s) (fn g' t) (fn g u) := by
  refine ⟨by rw [← fn_comp_g1, ← sq.w, fn_comp_g1, ← h.1]; exact (map_mul _ _ _).symm, fun T k σ τ e => ?_⟩
  obtain ⟨a, ⟨a₁, a₂, a₃⟩, hu⟩ := h.2 T (k ≫ g) σ τ (by rw [e, fn_comp_g1])
  refine ⟨sq.lift a k a₁, ⟨sq.lift_snd _ _ _, by rw [← fn_comp_g1, sq.lift_fst, a₂], by rw [← fn_comp_g1, sq.lift_fst, a₃]⟩, fun b ⟨b₁, b₂, b₃⟩ => sq.hom_ext ?_ ?_⟩
  · rw [sq.lift_fst]
    exact hu _ ⟨by rw [Category.assoc, sq.w, ← Category.assoc, b₁], by rw [fn_comp_g1, b₂], by rw [fn_comp_g1, b₃]⟩
  · rw [sq.lift_snd, b₁]

theorem unit_iff (r : Γ(W, ⊤)) : IsUnit r ↔ ∀ y, y ∉ SectionZeroSet r := by
  refine ⟨fun h y hy => hy (by rw [W.basicOpen_of_isUnit h]; trivial), fun h => W.toRingedSpace.isUnit_of_isUnit_germ ⊤ r fun y hy => ?_⟩
  exact (W.mem_basicOpen r y hy).1 (not_not.1 (h y))

theorem conic_gm {p : W ⟶ O} {s t u} (h : IsConic p s t u) : IsGm ((W.basicOpen s).ι ≫ p) (fn (W.basicOpen s).ι s) := by
  refine ⟨(unit_iff _).2 fun y hy => (zer _ _ _).1 hy y.2, fun T g σ hσ => ?_⟩
  obtain ⟨σ, rfl⟩ := hσ
  obtain ⟨a, ⟨a₁, a₂, -⟩, hu⟩ := h.2 T g σ (σ⁻¹ * fn g u) (σ.mul_inv_cancel_left _)
  have r : Set.range a ⊆ Set.range (W.basicOpen s).ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact not_not.1 fun hy => (unit_iff _).1 σ.isUnit y (a₂ ▸ (zer a s y).2 hy)
  have e := IsOpenImmersion.lift_fac (W.basicOpen s).ι a r
  refine ⟨IsOpenImmersion.lift _ a r, ⟨by rw [← Category.assoc, e, a₁], by rw [← fn_comp_g1, e, a₂]⟩, fun b ⟨b₁, b₂⟩ => ?_⟩
  rw [← cancel_mono (W.basicOpen s).ι, e]
  rw [← fn_comp_g1] at b₂
  refine hu _ ⟨by rw [Category.assoc, b₁], b₂, ?_⟩
  rw [Units.eq_inv_mul_iff_mul_eq, ← b₂, ← b₁, ← Category.assoc, fn_comp_g1 _ p, ← h.1]
  exact (map_mul _ _ _).symm

variable (Λ : Type) [CommRing Λ]

def Fib (p : W ⟶ O) (T : Set O) : Prop := ∀ {Z F : Scheme.{0}} (i : Z ⟶ O) [IsClosedImmersion i] (i' : F ⟶ W) (p' : F ⟶ Z), Set.range i ⊆ T →
  IsPullback i' p' p i → (DerivedArrowOver.u (Λ := Λ) p').IsPush

theorem strata (con : St_Conic) {l n : ℕ} [Coef Λ l n] {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0) {B : Scheme.{0}} {β : B ⟶ Sp κ} {x} (hB : IsAffineLineOver β x) (d : ℕ) :
    ∀ {U W A : Scheme.{0}} [IsAffine U] (a : A ⟶ B) (v : Fin d → Γ(A, ⊤)) (φ : U ⟶ A) [Smooth φ] (p : W ⟶ U) (s t u) (T : Set U) (E : Set W), IsAff a v → fn (φ ≫ a) x = u →
      IsConic p s t u → T = SectionZeroSet u → Fib Λ p T → (∀ y, y ∈ E ↔ p y ∈ T ∨ ∃ b, φ (p y) ∈ SectionZeroSet (v b)) → Van Λ p E T := by
  induction d with
  | zero =>
    rintro U W A _ a v φ _ p s t u T E ha rfl h hT fib hE
    have := ha.smooth
    have : Smooth a := SmoothOfRelativeDimension.smooth 0 a
    obtain ⟨Z, i, _, hi⟩ := res_exists_closed (isClosed_sectionZeroSet (fn (φ ≫ a) x))
    obtain rfl : E = Set.range (pullback.fst p i) := by
      ext y
      rw [Scheme.Pullback.range_fst, hE, hi, hT]
      simp
    rw [hT, ← hi]
    exact base pullback.condition (fib i _ _ (hi.trans hT.symm).le (.of_hasPullback p i)) (hi ▸ con Λ κ hl β x (φ ≫ a) p s t hB h)
  | succ d ih =>
    intro U W A _ a v φ _ p s t u T E ha hu h hT fib hE
    obtain ⟨A', g, w, hg⟩ := exists_isAff B (Fin d)
    obtain ⟨C, q, r, hq⟩ := exists_isAff A' Unit
    obtain ⟨e, rfl, he⟩ := ha.uniq_g1 (hg.succ (show IsAffineLineOver q (r ()) from hq))
    have := (reindex hq finOneEquiv).smooth
    have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
    have := hq.isAffineHom
    obtain ⟨σ, ⟨σ₁, σ₂⟩, -⟩ := hq A' (𝟙 _) fun _ => 0
    have : IsClosedImmersion (σ ≫ q) := σ₁ ▸ inferInstance
    have : IsClosedImmersion σ := IsClosedImmersion.of_comp σ q
    let i := pullback.fst (φ ≫ e.hom) σ
    let ψ := pullback.snd (φ ≫ e.hom) σ
    have hψ : ψ = i ≫ φ ≫ e.hom ≫ q := by rw [← Category.assoc φ, pullback.condition_assoc, σ₁, Category.comp_id]
    have : IsAffine (pullback (φ ≫ e.hom) σ) := isAffine_of_isAffineHom i
    have sq := IsPullback.of_hasPullback p i
    let E' : Set W := p ⁻¹' (T ∪ ⋃ b, (φ ≫ e.hom ≫ q) ⁻¹' SectionZeroSet (w b))
    have hE' (y) : y ∈ E' ↔ p y ∈ T ∨ ∃ b, (φ ≫ e.hom ≫ q) (p y) ∈ SectionZeroSet (w b) := or_congr_right Set.mem_iUnion
    obtain rfl : E = E' ∪ Set.range (pullback.fst p i) := by
      ext y
      rw [hE, Set.mem_union, hE', Scheme.Pullback.range_fst, Scheme.Pullback.range_fst, ← zer_eq_range_of_section hq σ₁ σ₂, Fin.exists_fin_succ, or_assoc, or_comm (a := ∃ _, _)]
      refine or_congr_right (or_congr ?_ (exists_congr fun b => ?_))
      · rw [← he, zer]
        exact ⟨fun h _ => h, fun h => h ()⟩
      · rw [← he, zer, Fin.cons_succ, zer]; rfl
    refine Van.step sq.w (((hT ▸ isClosed_sectionZeroSet u).union (isClosed_iUnion_of_finite fun b => (isClosed_sectionZeroSet _).preimage (Scheme.Hom.continuous _))).preimage p.continuous)
      (ih g w (φ ≫ e.hom ≫ q) p s t u T E' hg (by simpa only [Category.assoc] using hu) h hT fib hE')
      (ih g w ψ _ _ _ (fn i u) _ _ hg ?_ (isConic_baseChange h sq) (Set.ext fun y => by rw [zer, hT]; rfl) ?_ fun y => ?_)
    · rw [← hu, hψ, ← fn_comp_g1]; simp only [Category.assoc]
    · intro Z F k _ k' p' hk sq'
      exact fib (k ≫ i) _ _ (by rintro _ ⟨z, rfl⟩; exact hk ⟨z, rfl⟩) (sq'.paste_horiz sq)
    · rw [Set.mem_preimage, hE', ← Scheme.Hom.comp_apply, sq.w, hψ]; rfl

variable {m : ℕ} {f : O ⟶ S} {U : Scheme.{0}} [IsAffine U] {j : U ⟶ O}

theorem support {D : Fin m → O.IdealSheafData} {u} (h : IsChart f D j u) (a) (y : U) : j y ∈ (D a).support ↔ y ∈ SectionZeroSet (u a) := by
  have : y ∈ ((D a).comap j).support ↔ j y ∈ (D a).support := by rw [Scheme.IdealSheafData.support_comap]; rfl
  rw [← this, Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨⊤, isAffineOpen_top U⟩) trivial, h.2.1, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]

theorem chart_id {D : Fin m → O.IdealSheafData} {u} (h : IsChart f D j u) : IsChart (j ≫ f) (fun a => (D a).comap j) (𝟙 U) u :=
  ⟨inferInstance, fun a => by rw [Scheme.IdealSheafData.comap_id]; exact h.2.1 a, by rw [Category.id_comp]; exact h.2.2⟩

theorem deformation {D : Fin (m + 1) → O.IdealSheafData} {u} (h : IsChart f D j u) {p : W ⟶ U} {s t} (c : IsConic p s t (u 0)) :
    IsDeformation (j ≫ f) (fun a => (D a).comap j) p s :=
  ⟨conic_gm c, fun y => ⟨U, inferInstance, 𝟙 U, u, ⟨y, rfl⟩, chart_id h, _, fn_id_g1 (u 0) ▸ isConic_baseChange c (.of_hasPullback p (𝟙 U))⟩⟩

theorem isSub (S : St_Sub Λ) (V : W.Opens) : IsSub (K := done Λ W) (V : Set W)ᶜ (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ W).map ((subι Λ V).app (one Λ W)))) := by
  refine ⟨ModificationInjective.vanOn_sub S V _, fun x hx => ?_⟩
  have := S.inside x.x V (one Λ W) fun y => by
    rw [show y = IsLocalRing.closedPoint x.Ω from Subsingleton.elim (α := PrimeSpectrum x.Ω) _ _]; exact not_not.1 hx
  have c : ((DerivedArrowOver.u x.x).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ W).map ((subι Λ V).app (one Λ W)))) x.x 0).IsCartesianOfDegree :=
    (ofSh_comp_ofD_single_map ((constantSheafPullbackIso Λ x.x).hom.app _) ((subι Λ V).app (one Λ W))).symm ▸ (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 (IsIso.comp_isIso' this inferInstance)
  obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cst_isCartesianOfDegree (f := x.x) (ModuleCat.of Λ Λ)).bij (𝟙 _) x.x (Category.id_comp _) 0 0 rfl _).2 (DerivedArrowOver.cartesianArrow x.x (done Λ W))
  replace hβ : β.comp (DerivedArrowOver.u x.x) x.x 0 = DerivedArrowOver.cartesianArrow x.x (done Λ W) := hβ
  have cβ : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hβ.symm ▸ DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cst_isCartesianOfDegree _)
  rw [← hβ, ModificationInjective.as₀ _ _ _ x.x]
  exact cβ.comp c _ _

end Restrict

open Restrict in
theorem restrict : OpenClosedFunctorLaws → RelativeCohomologyLawsAllRings → St_Fibre → St_GmVan → St_Conic → St_Restrict := by
  intro hS hH fib gm con Λ _ l n _ κ _ _ hl O W _ f m D p s V h hV i
  have S := hS Λ
  have inv : Inv l O := Inv.pull (Y := Sp κ) (by simpa [EtaleCohomologyTheory.Inv] using hl.isUnit.map (Scheme.ΓSpecIso (.of κ)).inv.hom) f
  have cl : IsClosed ((p ⁻¹ᵁ V : W.Opens) : Set W)ᶜ := (p ⁻¹ᵁ V).isOpen.isClosed_compl
  have sW := isSub Λ S (p ⁻¹ᵁ V)
  have sO := isSub Λ S V
  have cov (y : W) (hy : p y ∉ ((D 0).support : Set O)) : y ∈ Set.range (W.basicOpen s).ι := by
    obtain ⟨U, _, j, u, ⟨z, hz⟩, ch, t, c⟩ := h.2 (p y)
    obtain ⟨y, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback y z hz.symm
    rw [← hz, SetLike.mem_coe, support ch, ← zer, ← c.1, SectionZeroSet, Scheme.basicOpen_mul] at hy
    rw [Scheme.Opens.range_ι]
    exact not_not.1 fun r => hy fun r' => (zer _ _ _).2 r r'.1
  have van : Van Λ p ((p ⁻¹ᵁ V : W.Opens) : Set W)ᶜ (D 0).support := fun J ι hι M ψ hψ x hx => by
    obtain ⟨U, _, j, u, hz, ch, t, c⟩ := h.2 x.pt
    have := ch.1
    have : IsQuasiCompactSeparated U := .of_isAffine
    refine Van.open (.of_hasPullback p j) cl ?_ J ι hι M ψ hψ x ⟨hx, hz⟩
    obtain ⟨z, hz⟩ := hz
    obtain ⟨I, un, A, α, v, φ, hA, -, _, hv⟩ := ch.2.2
    have o : 0 ∈ I := not_not.1 fun r => (unit_iff _).1 (un 0 r) z ((support ch 0 z).1 (hz ▸ hx))
    obtain ⟨B, β, r, hB⟩ := exists_isAff (Sp κ) Unit
    obtain ⟨a, a₁, a₂⟩ := split hA (show IsAffineLineOver β (r ()) from hB) ⟨0, o⟩
    refine strata Λ con hl (show IsAffineLineOver β (r ()) from hB) _ a _ φ _ _ t (u 0) _ _ (reindex a₂ (Finite.equivFin _).symm) (by rw [fn_comp_g1, a₁, hv]) c
      (Set.ext (support ch 0)) (fun k _ k' p' hk sq => ?_) fun y => ?_
    · exact fib Λ _ m _ _ _ k k' p' (inv.pull j) (deformation ch c) (fun y hy => (support (chart_id ch) 0 y).2 ((support ch 0 y).1 (hk hy))) sq _ _ _
        (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _)
    · change (pullback.fst p j ≫ p) y ∈ (V : Set O)ᶜ ↔ _
      rw [pullback.condition, show _ = _ from hV, Set.mem_iUnion]
      refine ⟨fun ⟨b, hb⟩ => ?_, ?_⟩
      · by_cases e : b = 0
        · exact .inl (e ▸ hb)
        replace hb := (support ch b _).1 hb
        have ib : b ∈ I := not_not.1 fun r => (unit_iff _).1 (un b r) _ hb
        refine .inr ⟨Finite.equivFin _ ⟨⟨b, ib⟩, fun r => e (congrArg Subtype.val r)⟩, ?_⟩
        rw [Equiv.symm_apply_apply, ← zer, hv]
        exact hb
      · rintro (hb | ⟨b, hb⟩)
        · exact ⟨0, hb⟩
        · rw [← zer, hv] at hb
          exact ⟨_, (support ch _ _).2 hb⟩
  obtain ⟨χ, cχ⟩ := sub_pull p V.isOpen.isClosed_compl sO sW
  obtain ⟨e, he⟩ := (hH Λ).arrow
  obtain ⟨c, hc⟩ := S.iso (W.basicOpen s).ι (p ⁻¹ᵁ V)
  rw [Scheme.Hom.comp_preimage]
  have : IsIso (subPull (W.basicOpen s).ι (p ⁻¹ᵁ V) ((W.basicOpen s).ι ⁻¹ᵁ p ⁻¹ᵁ V) ((cst Λ W).obj (ModuleCat.of Λ Λ))) := by rw [← hc]; exact (c.app _).isIso_hom
  have ac := acyc (W.basicOpen s).ι (D 0).support.isClosed cov (sub_bdd sW)
    ((DerivedArrowOver.ofSh_isCartesianOfDegree (_ ≫ (sub Λ _).map ((constantSheafPullbackIso Λ (W.basicOpen s).ι).hom.app (ModuleCat.of Λ Λ)))).2 (IsIso.comp_isIso' this inferInstance)) (van _ _ sW)
    fun M ψ hψ => gm Λ _ _ inv h.1 _ _ _ _ ψ _ ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp cχ rfl (add_zero 0)) hψ (sub_bdd sO) fun x hx => sO.1 x (by
      rw [show _ = _ from hV]; exact Set.mem_iUnion.2 ⟨0, hx⟩)
  have hb := (ac i i (zero_add _)).comp (e _ _ i).bijective
  refine (Bijective.of_comp_iff' (e _ _ i).bijective _).1 ?_
  convert hb using 1
  funext x
  exact he _ _ _ _ i x

end MainClauses.ArithmeticGeometry.Mixed
