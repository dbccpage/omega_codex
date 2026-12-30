import Gln.Results.Clauses.Motives.Correspondences.CohomologicalSteps
import Gln.Results.Clauses.Motives.ChowGeometry.StandardChart

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties EtaleCohomologyTheory.Loc
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ fn IsAff IsAffineLineOver Contr EtaleHypercohomology done DerivedArrowOver Coef IsQuasiCompactSeparated)

namespace MainClauses.ArithmeticGeometry.Chow

namespace FirstOrderChartsLocalClass

variable {κ : Type} [Field κ] {V A B C P : Scheme.{0}}

theorem at_pt {Ω : Type} [Field Ω] {g g' : Sp Ω ⟶ V} (h : g = g') : g (pt Ω) = g' (pt Ω) := h ▸ rfl

theorem exists_homotopy [IsAffine V] [IsAffine A] {d : ℕ} {α : A ⟶ Sp κ} {τ : Fin d → Γ(A, ⊤)} (hA : IsAff α τ) (o : Sp κ ⟶ A) (ho : o ≫ α = 𝟙 _)
    (h₀ : ∀ i, fn o (τ i) = 0) (hτ : van (o (pt κ)) = Ideal.span (Set.range τ)) (a b : V ⟶ A) [Etale b] (hab : a ≫ α = b ≫ α) (y : Sp κ ⟶ V)
    (ya : y ≫ a = o) (yb : y ≫ b = o) (h : ∀ w, IsVector (b ≫ α) y w → w ≫ b = w ≫ a) :
    ∃ (B : Scheme.{0}) (pr : B ⟶ V) (s : Γ(B, ⊤)) (G : B ⟶ A) (O : B.Opens) (s₀ s₁ : V ⟶ B), IsAffineLineOver pr s ∧ s₀ ≫ pr = 𝟙 _ ∧ s₁ ≫ pr = 𝟙 _ ∧
      s₀ ≫ G = b ∧ s₁ ≫ G = a ∧ (∀ e, pr e = y (pt κ) → e ∈ O) ∧ ∀ e ∈ O, G e = o (pt κ) → b (pr e) = o (pt κ) := by
  obtain ⟨c, ⟨cα, cτ⟩, -⟩ := hA V (b ≫ α) fun i => fn b (τ i) - fn a (τ i)
  have yc : y ≫ c = o := aff_ext hA (by rw [Category.assoc, cα, reassoc_of% yb]) fun i => by
    rw [fn_comp, cτ, fn_sub, ← fn_comp, ← fn_comp, ya, yb, sub_self, h₀]
  have cb : Contr c b (y (pt κ)) := contr c b _ τ ((congrArg van (at_pt yc)).trans hτ) fun i =>
    mem_sq (b ≫ α) y (by rw [reassoc_of% yb, ho]) _ fun w hw => by rw [cτ, fn_sub, ← fn_comp, ← fn_comp, h w hw, sub_self]
  obtain ⟨r, M, hr, hM, rel⟩ := exists_mat (a := c) (b := b) (p := y (pt κ)) (at_pt (yc.trans yb.symm)) cb τ ((congrArg van (at_pt yb)).trans hτ)
  obtain ⟨B, pr, t, hB⟩ := EtaleCohomologyTheory.exists_isAff V Unit
  obtain ⟨G, ⟨Gα, Gτ⟩, -⟩ := hA B (pr ≫ b ≫ α) fun i => fn pr (fn b (τ i)) - t () * fn pr (fn c (τ i))
  have sec : ∀ x : Γ(V, ⊤), ∃ σ : V ⟶ B, σ ≫ pr = 𝟙 _ ∧ (σ ≫ G) ≫ α = b ≫ α ∧ ∀ i, fn (σ ≫ G) (τ i) = fn b (τ i) - x * fn c (τ i) := fun x => by
    obtain ⟨σ, ⟨e, e'⟩, -⟩ := hB V (𝟙 V) fun _ => x
    refine ⟨σ, e, by rw [Category.assoc, Gα, reassoc_of% e], fun i => ?_⟩
    rw [fn_comp, Gτ, fn_sub, fn_mul, e', ← fn_comp σ pr, ← fn_comp σ pr, e, fn_id, fn_id]
  obtain ⟨s₀, e₀, f₀, g₀⟩ := sec 0
  obtain ⟨s₁, e₁, f₁, g₁⟩ := sec 1
  have mem : ∀ (Ω : Type) [Field Ω] (β : Sp Ω ⟶ B), β (pt Ω) ∈ B.basicOpen (fn pr r • (1 : Matrix _ _ _) - t () • M.map pr.appTop.hom).det ↔
      (ev (β ≫ pr) r • (1 : Matrix _ _ _) - ev β (t ()) • M.map (ev (β ≫ pr))).det ≠ 0 := fun Ω _ β => by
    have : (M.map pr.appTop.hom).map (ev β) = M.map (ev (β ≫ pr)) := Matrix.ext fun i j => (ev_comp β pr _).symm
    rw [← ev_ne, map_det', this, ev_comp]
  refine ⟨B, pr, t (), G, B.basicOpen (fn pr r • (1 : Matrix _ _ _) - t () • M.map pr.appTop.hom).det, s₀, s₁, hB, e₀, e₁,
    aff_ext hA f₀ fun i => by rw [g₀, zero_mul, sub_zero], aff_ext hA (f₁.trans hab.symm) fun i => by rw [g₁, one_mul, cτ, sub_sub_cancel],
    fun e he => ?_, fun e he hG => ?_⟩
  · obtain ⟨Ω, _, β, -, rfl, -⟩ := exists_field_point_of_mem_range pr y e ⟨_, he.symm⟩
    have v : ∀ x, x ∈ van (y (pt κ)) ↔ ev (β ≫ pr) x = 0 := fun x => he ▸ ev_van (β ≫ pr) x
    exact (mem Ω β).2 (det_ne (fun z => hr ((v r).2 z)) _ fun i j => (v _).1 (hM i j))
  · obtain ⟨Ω, _, β, l, rfl, hl⟩ := exists_field_point_of_mem_range G o e ⟨_, hG.symm⟩
    have z := kill (a := fun i => ev (β ≫ pr) (fn c (τ i))) (b := fun i => ev (β ≫ pr) (fn b (τ i)))
      (fun i => by rw [← map_mul, rel, map_sum]; exact Finset.sum_congr rfl fun j _ => map_mul _ _ _)
      (fun i => by rw [ev_comp, ev_comp, ← map_mul, ← sub_eq_zero, ← map_sub, ← Gτ, ← ev_comp, hl, ev_comp, h₀, map_zero]) ((mem Ω β).1 he)
    have : (β ≫ pr) ≫ b = l ≫ o := aff_ext hA (by rw [← hl]; simp only [Category.assoc, Gα]) fun i =>
      ev_inj (by rw [ev_comp, ev_comp l, h₀, map_zero]; exact congrFun z i)
    exact (at_pt this).trans (congrArg o (Subsingleton.elim (α := Sp κ) _ _))

theorem germ_eq {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] [IsAlgClosed κ] [IsAffine V] (hl : EtaleCohomologyTheory.Inv l V) {pr : B ⟶ V} {s : Γ(B, ⊤)} (hB : IsAffineLineOver pr s)
    (y : Sp κ ⟶ V) [IsClosedImmersion y] (O : B.Opens) (hO : ∀ e, pr e = y (pt κ) → e ∈ O) (G : B ⟶ P) {Z : Set P} (hG : ∀ e ∈ O, G e ∈ Z → pr e = y (pt κ))
    {s₀ s₁ : V ⟶ B} (e₀ : s₀ ≫ pr = 𝟙 _) (e₁ : s₁ ≫ pr = 𝟙 _) (v : V ⟶ C) [IsOpenImmersion v] {φ ψ : C ⟶ P} (f₀ : s₀ ≫ G = v ≫ φ) (f₁ : s₁ ≫ G = v ≫ ψ)
    {F : Set C} (hF : IsClosed F) (hy : v (y (pt κ)) ∈ F) (SC : RS F (done Λ C)) (SP : RS Z (done Λ P)) (k₁ k₂) (n : ℤ) (θ : EtaleHypercohomology SP.R n) :
    (SC.map SP (DerivedArrowOver.u φ) k₁).act θ n - (SC.map SP (DerivedArrowOver.u ψ) k₂).act θ n ∈ G0 (y ≫ v) SC.R n := by
  have : IsQuasiCompactSeparated V := IsQuasiCompactSeparated.of_isAffine
  have lift : ∀ {T : Scheme.{0}} (g : T ⟶ B), (∀ x, g x ∈ O) → ∃ g' : T ⟶ O.toScheme, g' ≫ O.ι = g := fun g hg =>
    ⟨_, IsOpenImmersion.lift_fac O.ι g (by rintro _ ⟨x, rfl⟩; exact ⟨⟨_, hg x⟩, rfl⟩)⟩
  have line : Set.range (pullback.fst pr y) = pr ⁻¹' Set.range y := Scheme.Pullback.range_fst pr y
  have one : ∀ x, x ∈ Set.range y ↔ x = y (pt κ) := fun x => by rw [range_pt]; rfl
  obtain ⟨σ, hσ⟩ := lift (pullback.fst pr y) fun x => hO _ ((one _).1 (line.le ⟨x, rfl⟩))
  have : IsClosedImmersion (σ ≫ O.ι) := hσ ▸ inferInstance
  have : IsClosedImmersion σ := .of_comp σ O.ι
  have r₂ : Set.range (σ ≫ O.ι) = pr ⁻¹' Set.range y := hσ ▸ line
  have r₁ : Set.range σ = (O.ι ≫ pr) ⁻¹' Set.range y := Set.ext fun e =>
    ⟨fun ⟨x, hx⟩ => r₂.le ⟨x, congrArg O.ι hx⟩, fun he => (r₂.ge he).imp fun x hx => O.ι.isOpenEmbedding.injective hx⟩
  let W : V.Opens := s₀ ⁻¹ᵁ O ⊓ s₁ ⁻¹ᵁ O
  have yW : y (pt κ) ∈ W := ⟨hO _ (congrArg (fun g : V ⟶ V => g (y (pt κ))) e₀), hO _ (congrArg (fun g : V ⟶ V => g (y (pt κ))) e₁)⟩
  obtain ⟨y', hy'⟩ := lift_pt W.ι y ⟨⟨_, yW⟩, rfl⟩
  obtain ⟨σ₀, a₀⟩ := lift (W.ι ≫ s₀) fun x => x.2.1
  obtain ⟨σ₁, a₁⟩ := lift (W.ι ≫ s₁) fun x => x.2.2
  have b₀ : σ₀ ≫ O.ι ≫ pr = W.ι := by rw [reassoc_of% a₀, e₀, Category.comp_id]
  have b₁ : σ₁ ≫ O.ι ≫ pr = W.ι := by rw [reassoc_of% a₁, e₁, Category.comp_id]
  have closed := y.isClosedEmbedding.isClosed_range
  obtain ⟨SO⟩ := RS.nonempty (closed.preimage (O.ι ≫ pr).continuous) (bdd_one (Λ := Λ) O.toScheme)
  obtain ⟨SW⟩ := RS.nonempty (hF.preimage (W.ι ≫ v).continuous) (bdd_one (Λ := Λ) W.toScheme)
  have sub : ∀ {g : W.toScheme ⟶ V}, g = W.ι → g ⁻¹' Set.range y ⊆ (W.ι ≫ v) ⁻¹' F := by
    rintro _ rfl x hx
    show v (W.ι x) ∈ F
    rwa [(one _).1 hx]
  have hO' : (O.ι ≫ G) ⁻¹' Z ⊆ (O.ι ≫ pr) ⁻¹' Set.range y := fun e he => (one _).2 (hG _ e.2 he)
  have both : ∀ {ρ : W.toScheme ⟶ O.toScheme} {χ : C ⟶ P} (_ : ρ ≫ O.ι ≫ G = (W.ι ≫ v) ≫ χ) m m' m'',
      (SW.map SC (DerivedArrowOver.u (W.ι ≫ v)) m).act ((SC.map SP (DerivedArrowOver.u χ) m').act θ n) n = (SW.map SO (DerivedArrowOver.u ρ) m'').act ((SO.map SP (DerivedArrowOver.u (O.ι ≫ G)) hO').act θ n) n := by
    intro ρ χ e m m' m''
    have w : ((W.ι ≫ v) ≫ χ) ⁻¹' Z ⊆ (W.ι ≫ v) ⁻¹' F := fun x hx => m' hx
    rw [RS.map_act SW SC SP rfl _ _ _ _ w, RS.map_act SW SO SP e _ _ _ _ w, unitArrow_comp, unitArrow_comp]
  refine G0.of_pull (show y' ≫ W.ι ≫ v = y ≫ v by rw [reassoc_of% hy']) (RS.map_isCartesianOfDegree_of_bcAlong SW SC (isCart_unit (W.ι ≫ v)) rfl (EtaleCohomologyTheory.baseChangeAlong_etale _ _)) ?_
  have := act_sub_smul (SW.map SC (DerivedArrowOver.u (W.ι ≫ v)) Set.Subset.rfl) ((SC.map SP (DerivedArrowOver.u φ) k₁).act θ n) ((SC.map SP (DerivedArrowOver.u ψ) k₂).act θ n) 1
  rw [one_smul, one_smul, both (ρ := σ₀) (by rw [reassoc_of% a₀, f₀, Category.assoc]) _ _ (sub b₀),
    both (ρ := σ₁) (by rw [reassoc_of% a₁, f₁, Category.assoc]) _ _ (sub b₁),
    homotopy_invariance_with_supports hl hB closed O.ι σ r₁ r₂ σ₀ σ₁ (b₀.trans b₁.symm) SO SW (sub b₀) (sub b₁) (sub b₁), sub_self] at this
  exact this ▸ zero_mem _

end FirstOrderChartsLocalClass

open _root_.MainClauses.ArithmeticGeometry.Chow.FirstOrderChartsLocalClass in
theorem st_germ : All FirstOrderChartsLocalClass := by
  intro Λ _ l k _ κ _ _ hl d C φ ψ _ z p hψ hp hz h F hF _ SC SP k₁ k₂ n θ
  have back : specMapOfRingHom₂ (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫ specMapOfRingHom₂ (algebraMap κ (DualNumber κ)) = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    rfl
  have hz' : z ≫ ψ = p := by
    have := specMapOfRingHom₂ (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫= h (specMapOfRingHom₂ (algebraMap κ (DualNumber κ)) ≫ z) ⟨by rw [reassoc_of% back], Category.assoc _ _ _⟩
    simpa only [Category.assoc, reassoc_of% back, hz] using this.symm
  obtain ⟨u, _, hu, hpu⟩ := exists_open d (p (pt κ))
  obtain ⟨o, rfl⟩ := lift_pt u p hpu
  rw [Category.assoc, hu] at hp
  obtain ⟨τ, hA, h₀, hτ⟩ := origin o hp
  have := locallyQuasiFinite_of_etale₅ φ
  obtain ⟨N, hN, hN'⟩ := iso_open φ (z (pt κ))
  obtain ⟨V, _, v, _, a, b, hv, ha, hb, vN⟩ := exists_affine_open_neighbourhood_factor u ψ φ (z (pt κ)) ⟨_, (at_pt hz').symm⟩ ⟨_, (at_pt hz).symm⟩ N hN
  obtain ⟨y, rfl⟩ := lift_pt v z hv
  have : Etale (b ≫ u) := hb ▸ inferInstance
  have : Etale b := .of_comp b u
  have bq : b ≫ specMapOfRingHom₂ (algebraMap κ _) = v ≫ φ ≫ Space.π κ d := by rw [← hu, reassoc_of% hb]
  have yb : y ≫ b = o := by rw [← cancel_mono u, ← hz, Category.assoc, hb, Category.assoc]
  obtain ⟨B, pr, s, G, O, s₀, s₁, hB, e₀, e₁, f₀, f₁, hO, hG⟩ := exists_homotopy hA o hp h₀ hτ a b (by rw [bq, ← hu, reassoc_of% ha, hψ]) y
    (by rw [← cancel_mono u, ← hz', Category.assoc, ha, Category.assoc]) yb fun w hw => by
      rw [← cancel_mono u, Category.assoc, Category.assoc, ha, hb, ← Category.assoc, ← Category.assoc]
      exact h _ ⟨by rw [← hw.1, Category.assoc], by simpa only [Category.assoc, bq] using hw.2⟩
  have : IsClosedImmersion y := isClosedImmersion_of_section_of_isSeparated (f := b ≫ specMapOfRingHom₂ (algebraMap κ _)) (by rw [reassoc_of% yb, hp])
  refine germ_eq (inv_of hl (b ≫ specMapOfRingHom₂ (algebraMap κ _))) hB y O hO (G ≫ u) (fun e he hx => ?_) e₀ e₁ v (by rw [reassoc_of% f₀, hb]) (by rw [reassoc_of% f₁, ha])
    hF (k₁ ⟨_, (at_pt hz).symm⟩) SC SP k₁ k₂ n θ
  rw [range_pt] at hx
  have e₂ : (b ≫ u) (pr e) = (o ≫ u) (pt κ) := congrArg u (hG e he (u.isOpenEmbedding.injective hx))
  rw [hb, ← hz] at e₂
  exact v.isOpenEmbedding.injective (hN' _ (vN _) e₂)

end MainClauses.ArithmeticGeometry.Chow
