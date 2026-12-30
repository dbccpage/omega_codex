import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.Statements
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.WeightsUnderBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.StalkCriterion
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace OpenSubmodelDivisibility
section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

def sub (B : IntegralModel₂ O K) (V : B.M.Opens) (hV : IsAffineOpen V) : IntegralModel₂ O K where
  M := V
  f := V.ι ≫ B.f
  qs := by
    have : IsAffine (V : SmallScheme₂) := hV
    exact ⟨inferInstance, inferInstance⟩
  lft := inferInstance
  G := B.g ⁻¹ᵁ V
  g := B.g ∣_ V
  fG := (B.g ⁻¹ᵁ V).ι ≫ B.fG
  sq := (isPullback_morphismRestrict B.g V).paste_vert B.sq
  dense := by
    have ho : IsOpenImmersion B.g := by
      have := (inferInstance : Trait O K).op
      exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) B.sq.flip inferInstance
    have hd : Dense ((V.ι : (V : SmallScheme₂) ⟶ B.M) ⁻¹' Set.range B.g) :=
      B.dense.preimage V.ι.isOpenEmbedding.isOpenMap
    refine hd.mono ?_
    rintro x ⟨y, hy⟩
    have hy' : y ∈ B.g ⁻¹ᵁ V := by
      have hx : V.ι x ∈ (V : Set B.M) := by rw [← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩
      show B.g y ∈ (V : Set B.M)
      rw [hy]; exact hx
    obtain ⟨z, hz⟩ : y ∈ Set.range (B.g ⁻¹ᵁ V).ι := by rw [Scheme.Opens.range_ι]; exact hy'
    refine ⟨z, V.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply, hz, hy]

def dvdComparable {R : Type*} [CommMonoid R] (x y : R) : Prop := x ∣ y ∨ y ∣ x
theorem dvdComparable_map {R S : CommRingCat} (φ : R ⟶ S) {x y : R} (h : dvdComparable x y) : dvdComparable (φ x) (φ y) :=
  h.imp (map_dvd φ.hom) (map_dvd φ.hom)
theorem dvdComparable_of_associated {R : Type*} [CommMonoid R] {x x' y y' : R} (hx : Associated x x') (hy : Associated y y')
    (h : dvdComparable x y) : dvdComparable x' y' := by
  rcases h with h | h
  · exact Or.inl ((hx.dvd_iff_dvd_left.mp h).trans hy.dvd)
  · exact Or.inr ((hy.dvd_iff_dvd_left.mp h).trans hx.dvd)
theorem dvdComparable_symm {R : Type*} [CommMonoid R] {x y : R} (h : dvdComparable x y) : dvdComparable y x := h.symm
theorem appLE_constSection_preimage {T T' : SmallScheme₂} (g : T' ⟶ T) (p : T ⟶ Sp O) (V : T.Opens) (t : O) :
    g.appLE V (g ⁻¹ᵁ V) le_rfl (T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (globalConstant p t)) =
      T'.presheaf.map (homOfLE (le_top : g ⁻¹ᵁ V ≤ ⊤)).op (globalConstant (g ≫ p) t) := by
  have e : p.appTop ≫ T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ g.appLE V (g ⁻¹ᵁ V) le_rfl =
      (g ≫ p).appTop ≫ T'.presheaf.map (homOfLE (le_top : g ⁻¹ᵁ V ≤ ⊤)).op := by
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appTop, Scheme.Hom.appTop, Scheme.Hom.comp_app, Scheme.Hom.appLE]
    rfl
  simp only [globalConstant]
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, e]
  rfl
theorem map_appLE' {T T' Z : SmallScheme₂} (g : T' ⟶ T) (q : T ⟶ Z) (U : Z.Opens) (V : T.Opens) (h : V ≤ q ⁻¹ᵁ U) (s : Γ(Z, U)) :
    g.appLE V (g ⁻¹ᵁ V) le_rfl (q.appLE U V h s) = (g ≫ q).appLE U (g ⁻¹ᵁ V) (g.preimage_mono h) s := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
variable {ν : TraitValuation O}
theorem degreeDivisible_precomp {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {T T' : SmallScheme₂} (q : T ⟶ A.M) (g : T' ⟶ T) (j : J) (r : ℚ)
    (h : DegreeFunctionLocallyComparable ν Δ q j r) : DegreeFunctionLocallyComparable ν Δ (g ≫ q) j r := by
  intro x
  obtain ⟨V, a, hV, t, hx, ht, hv, hc⟩ := h (g x)
  refine ⟨g ⁻¹ᵁ V, a, g.preimage_mono hV, t, hx, ht, hv, ?_⟩
  have := dvdComparable_map (g.appLE V (g ⁻¹ᵁ V) le_rfl) hc
  rw [appLE_constSection_preimage, map_appLE'] at this
  simpa only [Category.assoc, dvdComparable] using this
end
section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O}
theorem appLE_constSection {T T' : SmallScheme₂} (g : T' ⟶ T) (p : T ⟶ Sp O) (V : T.Opens) (W : T'.Opens) (h : W ≤ g ⁻¹ᵁ V) (t : O) :
    g.appLE V W h (T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (globalConstant p t)) =
      T'.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (globalConstant (g ≫ p) t) := by
  have e : p.appTop ≫ T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ g.appLE V W h =
      (g ≫ p).appTop ≫ T'.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appTop, Scheme.Hom.appTop, Scheme.Hom.comp_app, Scheme.Hom.appLE]
    rfl
  simp only [globalConstant]
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, e]
  rfl
theorem res_appTop {T Y Z : SmallScheme₂} (p : T ⟶ Y) (φ : Y ⟶ Z) (U : Z.Opens) (hU : ⊤ ≤ φ ⁻¹ᵁ U) (W : T.Opens)
    (hW : W ≤ (p ≫ φ) ⁻¹ᵁ U) (s : Γ(Z, U)) :
    T.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (p.appTop (φ.appLE U ⊤ hU s)) = (p ≫ φ).appLE U W hW s := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    show p.appTop ≫ T.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op = p.appLE ⊤ W (show W ≤ p ⁻¹ᵁ ⊤ from le_top) from rfl,
    Scheme.Hom.appLE_comp_appLE]
def DAt (ν : TraitValuation O) {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) {T : SmallScheme₂} (q : T ⟶ A.M) (j : J) (r : ℚ) (x : T) : Prop :=
  ∃ (V : T.Opens) (a : Δ.I) (h : V ≤ q ⁻¹ᵁ Δ.U a) (t : O), x ∈ V ∧ t ≠ 0 ∧ ν.v t = r ∧
    (T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (globalConstant (q ≫ A.f) t) ∣ q.appLE (Δ.U a) V h (Δ.δ a j) ∨
      q.appLE (Δ.U a) V h (Δ.δ a j) ∣ T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (globalConstant (q ≫ A.f) t))
theorem degreeDivisible_iff_forall_point {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {T : SmallScheme₂} (q : T ⟶ A.M) (j : J) (r : ℚ) :
    DegreeFunctionLocallyComparable ν Δ q j r ↔ ∀ x, DAt ν Δ q j r x := Iff.rfl
theorem dAt_img {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {T T' : SmallScheme₂} (q : T ⟶ A.M) (g : T' ⟶ T)
    [IsOpenImmersion g] (j : J) (r : ℚ) (x : T') (h : DAt ν Δ (g ≫ q) j r x) : DAt ν Δ q j r (g x) := by
  obtain ⟨V, a, hV, t, hx, ht, hv, hc⟩ := h
  have hW : g ''ᵁ V ≤ q ⁻¹ᵁ Δ.U a := by
    rintro _ ⟨z, hz, rfl⟩; exact hV hz
  refine ⟨g ''ᵁ V, a, hW, t, ⟨x, hx, rfl⟩, ht, hv, ?_⟩
  have h1 : (g.appIso V).hom (q.appLE (Δ.U a) (g ''ᵁ V) hW (Δ.δ a j)) = (g ≫ q).appLE (Δ.U a) V hV (Δ.δ a j) := by
    rw [Scheme.Hom.appIso_hom', ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  have h2 : (g.appIso V).hom (T.presheaf.map (homOfLE (le_top : g ''ᵁ V ≤ ⊤)).op (globalConstant (q ≫ A.f) t)) =
      T'.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (globalConstant ((g ≫ q) ≫ A.f) t) := by
    rw [Scheme.Hom.appIso_hom', appLE_constSection, Category.assoc]
  rw [← h1, ← h2] at hc
  have := dvdComparable_map (g.appIso V).inv hc
  simpa only [dvdComparable, Iso.hom_inv_id_apply] using this
end
section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O}
variable {A B : IntegralModel₂ O K} (α : B.M ⟶ A.M) {J : Type} (Δ : DegreeFunctions ν A J) (j : J)
theorem top_le {V : B.M.Opens} {a : Δ.I} (hV : V ≤ α ⁻¹ᵁ Δ.U a) : ⊤ ≤ (V.ι ≫ α) ⁻¹ᵁ Δ.U a := by
  intro x _
  have hx : V.ι x ∈ (V : Set B.M) := by rw [← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩
  exact hV hx
def sgV (V : B.M.Opens) (a : Δ.I) (hV : V ≤ α ⁻¹ᵁ Δ.U a) : Γ((V : SmallScheme₂), ⊤) :=
  (V.ι ≫ α).appLE (Δ.U a) ⊤ (top_le α Δ hV) (Δ.δ a j)
theorem cst_eq (hα : α ≫ A.f = B.f) {T : SmallScheme₂} (q : T ⟶ B.M) (t : O) : globalConstant ((q ≫ α) ≫ A.f) t = globalConstant (q ≫ B.f) t := by
  rw [Category.assoc, hα]
theorem degreeDivisible_of_locallyComparable (hα : α ≫ A.f = B.f) (V : B.M.Opens) (a : Δ.I) (hV : V ≤ α ⁻¹ᵁ Δ.U a) {T : SmallScheme₂} (p : T ⟶ V)
    (t : O) (ht : t ≠ 0) (r : ℚ) (hv : ν.v t = r) (h : LocallyDvdComparable (p ≫ V.ι ≫ B.f) (p.appTop (sgV α Δ j V a hV)) t) :
    DegreeFunctionLocallyComparable ν Δ (p ≫ V.ι ≫ α) j r := by
  intro x
  obtain ⟨W, hx, hc⟩ := h x
  have hW : W ≤ (p ≫ V.ι ≫ α) ⁻¹ᵁ Δ.U a := fun z _ => top_le α Δ hV (show p z ∈ (⊤ : Scheme.Opens (V : SmallScheme₂)) from trivial)
  refine ⟨W, a, hW, t, hx, ht, hv, ?_⟩
  rw [sgV, res_appTop p (V.ι ≫ α) _ _ W hW] at hc
  have ec : globalConstant ((p ≫ V.ι ≫ α) ≫ A.f) t = globalConstant (p ≫ V.ι ≫ B.f) t := by simp only [Category.assoc, hα]
  rw [ec]
  exact hc
omit [Trait O K] in
theorem associated_of_traitValuation_eq [IsDomain O] {t t' : O} (ht : t ≠ 0) (ht' : t' ≠ 0) (h : ν.v t = ν.v t') : Associated t t' := associated_of_dvd_dvd ((ν.dvd t t' ht ht').2 h.le) ((ν.dvd t' t ht' ht).2 h.ge)
theorem locallyComparable_of_degreeDivisible (hα : α ≫ A.f = B.f) (V : B.M.Opens) (a : Δ.I) (hV : V ≤ α ⁻¹ᵁ Δ.U a) {T : SmallScheme₂} (p : T ⟶ V)
    (t : O) (ht : t ≠ 0) (r : ℚ) (hv : ν.v t = r) (h : DegreeFunctionLocallyComparable ν Δ (p ≫ V.ι ≫ α) j r) :
    LocallyDvdComparable (p ≫ V.ι ≫ B.f) (p.appTop (sgV α Δ j V a hV)) t := by
  intro x
  obtain ⟨W, a', hW', t', hx, ht', hv', hc⟩ := h x
  refine ⟨W, hx, ?_⟩
  have hW : W ≤ (p ≫ V.ι ≫ α) ⁻¹ᵁ Δ.U a := fun z _ => top_le α Δ hV (show p z ∈ (⊤ : Scheme.Opens (V : SmallScheme₂)) from trivial)
  rw [sgV, res_appTop p (V.ι ≫ α) _ _ W hW]
  have hW2 : W ≤ (p ≫ V.ι ≫ α) ⁻¹ᵁ (Δ.U a ⊓ Δ.U a') := le_inf hW hW'
  have e1 := (Δ.ass a a' j).map ((p ≫ V.ι ≫ α).appLE (Δ.U a ⊓ Δ.U a') W hW2).hom
  simp only [rsF, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE] at e1
  haveI := (inferInstance : Trait O K).dom
  have e2 := (associated_of_traitValuation_eq (ν := ν) ht' ht (by rw [hv, hv'])).map
    ((Scheme.ΓSpecIso (.of O)).inv ≫ (p ≫ V.ι ≫ B.f).appTop ≫ T.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
  have ec : globalConstant ((p ≫ V.ι ≫ α) ≫ A.f) t' = globalConstant (p ≫ V.ι ≫ B.f) t' := by simp only [Category.assoc, hα]
  rw [ec] at hc
  have := dvdComparable_of_associated e2 e1.symm hc
  exact this
end
end OpenSubmodelDivisibility
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace LocalModelGluing
open OpenSubmodelDivisibility
section
variable {S : SmallScheme₂} (G : ∀ ⦃T : SmallScheme₂⦄, (T ⟶ S) → Prop)
structure Loc (V : S.Opens) where
  P : SmallScheme₂
  p : P ⟶ (V : SmallScheme₂)
  gd : G (p ≫ V.ι)
  up : ∀ ⦃T : SmallScheme₂⦄ (q : T ⟶ S), Set.range q ⊆ (V : Set S) → G q → ∃! q' : T ⟶ P, q' ≫ p ≫ V.ι = q
variable {G}
theorem range_sub {V : S.Opens} {T T' : SmallScheme₂} (u : T ⟶ T') (v : T' ⟶ (V : SmallScheme₂)) : Set.range (u ≫ v ≫ V.ι) ⊆ (V : Set S) := by
  rintro _ ⟨x, rfl⟩; rw [← Scheme.Opens.range_ι]; exact ⟨_, rfl⟩
theorem mem_ι {X : SmallScheme₂} (U : X.Opens) (x : (U : SmallScheme₂)) : U.ι x ∈ (U : Set X) := by
  rw [← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩
theorem Loc.ext {V : S.Opens} (L : Loc G V) {T : SmallScheme₂} (l₁ l₂ : T ⟶ L.P) (h : G (l₁ ≫ L.p ≫ V.ι))
    (e : l₁ ≫ L.p ≫ V.ι = l₂ ≫ L.p ≫ V.ι) : l₁ = l₂ :=
  (L.up _ (range_sub l₁ L.p) h).unique rfl e.symm
def tr {V W : S.Opens} (LV : Loc G V) (LW : Loc G W) (h : V ≤ W) : LV.P ⟶ LW.P :=
  (LW.up (LV.p ≫ V.ι) ((range_sub (𝟙 _) LV.p).trans (by simpa using h)) LV.gd).exists.choose
theorem tr_spec {V W : S.Opens} (LV : Loc G V) (LW : Loc G W) (h : V ≤ W) :
    tr LV LW h ≫ LW.p ≫ W.ι = LV.p ≫ V.ι :=
  (LW.up (LV.p ≫ V.ι) ((range_sub (𝟙 _) LV.p).trans (by simpa using h)) LV.gd).exists.choose_spec
abbrev opQ {V W : S.Opens} (LW : Loc G W) (_h : V ≤ W) : LW.P.Opens := (LW.p ≫ W.ι) ⁻¹ᵁ V
theorem range_tr_le {V W : S.Opens} (LV : Loc G V) (LW : Loc G W) (h : V ≤ W) :
    Set.range (tr LV LW h) ⊆ (opQ LW h : Set LW.P) := by
  rintro _ ⟨x, rfl⟩
  show (tr LV LW h ≫ LW.p ≫ W.ι) x ∈ (V : Set S)
  rw [tr_spec]; exact range_sub (𝟙 _) LV.p ⟨x, rfl⟩
variable (hG : ∀ ⦃T T' : SmallScheme₂⦄ (g : T' ⟶ T) [IsOpenImmersion g] (q : T ⟶ S), G q → G (g ≫ q))
include hG
def trInv {V W : S.Opens} (LV : Loc G V) (LW : Loc G W) (h : V ≤ W) : (opQ LW h : SmallScheme₂) ⟶ LV.P :=
  (LV.up ((opQ LW h).ι ≫ LW.p ≫ W.ι) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]; exact mem_ι (opQ LW h) x) (hG _ _ LW.gd)).exists.choose
theorem trInv_spec {V W : S.Opens} (LV : Loc G V) (LW : Loc G W) (h : V ≤ W) :
    trInv hG LV LW h ≫ LV.p ≫ V.ι = (opQ LW h).ι ≫ LW.p ≫ W.ι :=
  (LV.up ((opQ LW h).ι ≫ LW.p ≫ W.ι) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]; exact mem_ι (opQ LW h) x) (hG _ _ LW.gd)).exists.choose_spec
omit hG in
def trQ {V W : S.Opens} (LV : Loc G V) (LW : Loc G W) (h : V ≤ W) : LV.P ⟶ (opQ LW h : SmallScheme₂) :=
  IsOpenImmersion.lift (opQ LW h).ι (tr LV LW h) (by rw [Scheme.Opens.range_ι]; exact range_tr_le LV LW h)
omit hG in
theorem transitionLift_comp_incl {V W : S.Opens} (LV : Loc G V) (LW : Loc G W) (h : V ≤ W) : trQ LV LW h ≫ (opQ LW h).ι = tr LV LW h :=
  IsOpenImmersion.lift_fac _ _ _
theorem transitionLift_comp_inv {V W : S.Opens} (LV : Loc G V) (LW : Loc G W) (h : V ≤ W) : trQ LV LW h ≫ trInv hG LV LW h = 𝟙 _ := by
  refine (LV.ext _ _ (by rw [Category.id_comp]; exact LV.gd) ?_).symm
  rw [Category.assoc, trInv_spec, ← Category.assoc (trQ LV LW h), transitionLift_comp_incl, tr_spec, Category.id_comp]
theorem transitionInv_comp_eq_id {V W : S.Opens} (LV : Loc G V) (LW : Loc G W) (h : V ≤ W) : trInv hG LV LW h ≫ trQ LV LW h = 𝟙 _ := by
  rw [← cancel_mono (opQ LW h).ι, Category.assoc, transitionLift_comp_incl, Category.id_comp]
  refine (LW.ext _ _ (hG _ _ LW.gd) ?_).symm
  rw [Category.assoc, tr_spec, trInv_spec]
theorem isIso_trQ {V W : S.Opens} (LV : Loc G V) (LW : Loc G W) (h : V ≤ W) : IsIso (trQ LV LW h) :=
  ⟨trInv hG LV LW h, transitionLift_comp_inv hG LV LW h, transitionInv_comp_eq_id hG LV LW h⟩
theorem isOpenImmersion_transition {V W : S.Opens} (LV : Loc G V) (LW : Loc G W) (h : V ≤ W) : IsOpenImmersion (tr LV LW h) := by
  have := isIso_trQ hG LV LW h
  rw [← transitionLift_comp_incl]; infer_instance
theorem range_tr {V W : S.Opens} (LV : Loc G V) (LW : Loc G W) (h : V ≤ W) :
    Set.range (tr LV LW h) = (opQ LW h : Set LW.P) := by
  refine (range_tr_le LV LW h).antisymm ?_
  intro x hx
  obtain ⟨z, rfl⟩ : x ∈ Set.range (opQ LW h).ι := by rw [Scheme.Opens.range_ι]; exact hx
  refine ⟨trInv hG LV LW h z, ?_⟩
  rw [← transitionLift_comp_incl, ← Scheme.Hom.comp_apply, ← Category.assoc, transitionInv_comp_eq_id, Category.id_comp]
theorem isPullback_restriction_openImmersion {V W : S.Opens} (LV : Loc G V) (LW : Loc G W) (h : V ≤ W) (m : (V : SmallScheme₂) ⟶ (W : SmallScheme₂)) [IsOpenImmersion m]
    (hm : m ≫ W.ι = V.ι) : IsPullback (tr LV LW h) LV.p LW.p m := by
  have := isOpenImmersion_transition hG LV LW h
  refine (IsOpenImmersion.isPullback LV.p (tr LV LW h) m LW.p ?_ ?_).flip
  · rw [← cancel_mono W.ι, Category.assoc, tr_spec, Category.assoc, hm]
  · ext x
    change LW.p x ∈ Set.range m ↔ x ∈ Set.range (tr LV LW h)
    rw [range_tr hG]
    change _ ↔ W.ι (LW.p x) ∈ (V : Set S)
    constructor
    · rintro ⟨z, hz⟩
      rw [← hz, ← Scheme.Hom.comp_apply, hm]; exact mem_ι V z
    · intro hx
      obtain ⟨z, hz⟩ : W.ι (LW.p x) ∈ Set.range V.ι := by rw [Scheme.Opens.range_ι]; exact hx
      refine ⟨z, W.ι.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, hm, hz]
end
section
variable {S : SmallScheme₂} (𝔅 : Set S.Opens) (hB : TopologicalSpace.Opens.IsBasis 𝔅)
abbrev cov : S.OpenCover where
  I₀ := 𝔅
  X V := V.1
  f V := V.1.ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, inferInstance⟩
    obtain ⟨U, hU, hx, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp hB) (TopologicalSpace.Opens.mem_top x)
    exact ⟨⟨U, hU⟩, by simpa using hx⟩
instance : Preorder (cov 𝔅 hB).I₀ := inferInstanceAs (Preorder 𝔅)
instance : (cov 𝔅 hB).LocallyDirected :=
  .ofIsBasisOpensRange (fun {i j} => by simp only [cov, Scheme.Opens.opensRange_ι]; rfl) (by
    have : Set.range (fun i : (cov 𝔅 hB).I₀ => ((cov 𝔅 hB).f i).opensRange) = 𝔅 := by
      ext U; simp [cov]
    rw [this]; exact hB)
variable {𝔅 hB} {G : ∀ ⦃T : SmallScheme₂⦄, (T ⟶ S) → Prop}
  (hG : ∀ ⦃T T' : SmallScheme₂⦄ (g : T' ⟶ T) [IsOpenImmersion g] (q : T ⟶ S), G q → G (g ≫ q))
theorem nat_aux {V W : S.Opens} (LV : Loc G V) (LW : Loc G W) (h : V ≤ W) (m : (V : SmallScheme₂) ⟶ (W : SmallScheme₂))
    (hm : m ≫ W.ι = V.ι) : tr LV LW h ≫ LW.p = LV.p ≫ m := by
  rw [← cancel_mono W.ι, Category.assoc, tr_spec, Category.assoc, hm]
def fct (L : ∀ V : (cov 𝔅 hB).I₀, Loc G V.1) : (cov 𝔅 hB).I₀ ⥤ SmallScheme₂ where
  obj V := (L V).P
  map {V W} f := tr (L V) (L W) (leOfHom f)
  map_id V := ((L V).ext _ _ (by rw [Category.id_comp]; exact (L V).gd) (by rw [Category.id_comp, tr_spec])).symm
  map_comp {U V W} f g := by
    refine (L W).ext _ _ ?_ ?_
    · rw [tr_spec]; exact (L U).gd
    · simp only [Category.assoc, tr_spec]
def nat (L : ∀ V : (cov 𝔅 hB).I₀, Loc G V.1) : fct L ⟶ (cov 𝔅 hB).functorOfLocallyDirected where
  app V := (L V).p
  naturality {V W} f := by
    exact nat_aux (L V) (L W) (leOfHom f) _ (Scheme.Cover.trans_map (cov 𝔅 hB) f)
include hG in
theorem equifibered_gluing_natTrans (L : ∀ V : (cov 𝔅 hB).I₀, Loc G V.1) : (nat L).Equifibered := by
  intro V W f
  have : IsOpenImmersion ((cov 𝔅 hB).trans f) := Scheme.Cover.LocallyDirected.property_trans f
  exact isPullback_restriction_openImmersion hG (L V) (L W) (leOfHom f) ((cov 𝔅 hB).trans f) (Scheme.Cover.trans_map _ f)
def glD (L : ∀ V : (cov 𝔅 hB).I₀, Loc G V.1) : (cov 𝔅 hB).RelativeGluingData := ⟨fct L, nat L, equifibered_gluing_natTrans hG L⟩
end
section
variable {S : SmallScheme₂} {𝔅 : Set S.Opens} {hB : TopologicalSpace.Opens.IsBasis 𝔅} {G : ∀ ⦃T : SmallScheme₂⦄, (T ⟶ S) → Prop}
  (hG : ∀ ⦃T T' : SmallScheme₂⦄ (g : T' ⟶ T) [IsOpenImmersion g] (q : T ⟶ S), G q → G (g ≫ q))
  (L : ∀ V : (cov 𝔅 hB).I₀, Loc G V.1)
abbrev GluedScheme₂ : SmallScheme₂ := (glD hG L).glued
abbrev tb : GluedScheme₂ hG L ⟶ S := (glD hG L).toBase
abbrev ιg (V : (cov 𝔅 hB).I₀) : (L V).P ⟶ GluedScheme₂ hG L := (glD hG L).cover.f V
theorem sq (V : (cov 𝔅 hB).I₀) : IsPullback (L V).p (ιg hG L V) V.1.ι (tb hG L) := by
  exact (glD hG L).isPullback_natTrans_ι_toBase V
theorem glueInclusion_comp_toBase (V : (cov 𝔅 hB).I₀) : ιg hG L V ≫ tb hG L = (L V).p ≫ V.1.ι := (sq hG L V).w.symm
theorem ex_mem (x : S) : ∃ V : (cov 𝔅 hB).I₀, x ∈ (V.1 : Set S) := by
  obtain ⟨U, hU, hx, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp hB) (TopologicalSpace.Opens.mem_top x)
  exact ⟨⟨U, hU⟩, hx⟩
theorem ex_pt (x : GluedScheme₂ hG L) : ∃ (V : (cov 𝔅 hB).I₀) (y : (L V).P), ιg hG L V y = x := by
  obtain ⟨V, hV⟩ := ex_mem (hB := hB) (tb hG L x)
  have : x ∈ (tb hG L) ⁻¹' Set.range ((cov 𝔅 hB).f V) := by
    show tb hG L x ∈ Set.range V.1.ι
    rw [Scheme.Opens.range_ι]; exact hV
  rw [(glD hG L).preimage_toBase_eq_range_ι V] at this
  obtain ⟨y, hy⟩ := this
  exact ⟨V, y, hy⟩
theorem range_in' {T : SmallScheme₂} (k : T ⟶ S) (V : S.Opens) (h : ∀ x, k x ∈ (V : Set S)) : Set.range k ⊆ Set.range V.ι := by
  rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩; exact h x
def fac (V : (cov 𝔅 hB).I₀) {T : SmallScheme₂} (l : T ⟶ GluedScheme₂ hG L) (h : ∀ x, (l ≫ tb hG L) x ∈ (V.1 : Set S)) : T ⟶ (L V).P :=
  (sq hG L V).lift (IsOpenImmersion.lift V.1.ι (l ≫ tb hG L) (range_in' _ _ h)) l (by simp)
theorem fac_ι (V : (cov 𝔅 hB).I₀) {T : SmallScheme₂} (l : T ⟶ GluedScheme₂ hG L) (h : ∀ x, (l ≫ tb hG L) x ∈ (V.1 : Set S)) :
    fac hG L V l h ≫ ιg hG L V = l := (sq hG L V).lift_snd _ _ _
theorem fac_p (V : (cov 𝔅 hB).I₀) {T : SmallScheme₂} (l : T ⟶ GluedScheme₂ hG L) (h : ∀ x, (l ≫ tb hG L) x ∈ (V.1 : Set S)) :
    fac hG L V l h ≫ (L V).p ≫ V.1.ι = l ≫ tb hG L := by
  rw [← Category.assoc, fac, (sq hG L V).lift_fst, IsOpenImmersion.lift_fac]
theorem uniq {T : SmallScheme₂} (l₁ l₂ : T ⟶ GluedScheme₂ hG L) (hg : G (l₁ ≫ tb hG L)) (e : l₁ ≫ tb hG L = l₂ ≫ tb hG L) : l₁ = l₂ := by
  refine Scheme.hom_ext_of_forall _ _ fun z => ?_
  obtain ⟨V, hV⟩ := ex_mem (hB := hB) ((l₁ ≫ tb hG L) z)
  let U : T.Opens := (l₁ ≫ tb hG L) ⁻¹ᵁ V.1
  refine ⟨U, hV, ?_⟩
  have h₁ : ∀ x, ((U.ι ≫ l₁) ≫ tb hG L) x ∈ (V.1 : Set S) := fun x => by
    rw [Category.assoc, Scheme.Hom.comp_apply]; exact mem_ι U x
  have h₂ : ∀ x, ((U.ι ≫ l₂) ≫ tb hG L) x ∈ (V.1 : Set S) := fun x => by
    rw [Category.assoc, ← e]; exact h₁ x
  rw [← fac_ι hG L V _ h₁, ← fac_ι hG L V _ h₂]
  congr 1
  refine (L V).ext _ _ ?_ ?_
  · rw [fac_p, Category.assoc]; exact hG _ _ hg
  · rw [fac_p, fac_p, Category.assoc, Category.assoc, e]
abbrev preimageBasisCover {T : SmallScheme₂} (q : T ⟶ S) : T.OpenCover where
  I₀ := T
  X z := (q ⁻¹ᵁ (ex_mem (hB := hB) (q z)).choose.1 : T.Opens)
  f z := (q ⁻¹ᵁ (ex_mem (hB := hB) (q z)).choose.1 : T.Opens).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun z ↦ ⟨z, ?_⟩, inferInstance⟩
    rw [Scheme.Opens.range_ι]; exact (ex_mem (hB := hB) (q z)).choose_spec
theorem range_preimageBasisCover_subset {T : SmallScheme₂} (q : T ⟶ S) (z : T) :
    Set.range ((preimageBasisCover (hB := hB) q).f z ≫ q) ⊆ ((ex_mem (hB := hB) (q z)).choose.1 : Set S) := by
  rintro _ ⟨x, rfl⟩; rw [Scheme.Hom.comp_apply]; exact mem_ι (q ⁻¹ᵁ (ex_mem (hB := hB) (q z)).choose.1) x
def llift {T : SmallScheme₂} (q : T ⟶ S) (hq : G q) (z : T) : (preimageBasisCover (hB := hB) q).X z ⟶ GluedScheme₂ hG L :=
  ((L _).up ((preimageBasisCover (hB := hB) q).f z ≫ q) (range_preimageBasisCover_subset q z) (hG _ _ hq)).exists.choose ≫ ιg hG L _
theorem localLift_comp_toBase {T : SmallScheme₂} (q : T ⟶ S) (hq : G q) (z : T) :
    llift hG L q hq z ≫ tb hG L = (preimageBasisCover (hB := hB) q).f z ≫ q := by
  rw [llift, Category.assoc, glueInclusion_comp_toBase]
  exact ((L _).up ((preimageBasisCover (hB := hB) q).f z ≫ q) (range_preimageBasisCover_subset q z) (hG _ _ hq)).exists.choose_spec
theorem exist {T : SmallScheme₂} (q : T ⟶ S) (hq : G q) : ∃ l : T ⟶ GluedScheme₂ hG L, l ≫ tb hG L = q := by
  refine ⟨(preimageBasisCover (hB := hB) q).glueMorphisms (llift hG L q hq) fun x y => ?_, ?_⟩
  · refine uniq hG L _ _ ?_ ?_
    · rw [Category.assoc, localLift_comp_toBase, ← Category.assoc]; exact hG _ _ hq
    · rw [Category.assoc, Category.assoc, localLift_comp_toBase, localLift_comp_toBase, ← Category.assoc, ← Category.assoc, pullback.condition]
  · refine Scheme.Cover.hom_ext (preimageBasisCover (hB := hB) q) _ _ fun z => ?_
    rw [Scheme.Cover.ι_glueMorphisms_assoc, localLift_comp_toBase]
theorem iSup_top : (⨆ V : (cov 𝔅 hB).I₀, V.1) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨V, hV⟩ := ex_mem (hB := hB) x
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨V, hV⟩
theorem loc_tgt (P : MorphismProperty Scheme) [IsZariskiLocalAtTarget P] (h : ∀ V, P (L V).p) : P (tb hG L) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun V : (cov 𝔅 hB).I₀ => V.1) iSup_top fun V => ?_
  let e := (sq hG L V).isoIsPullback _ _ (isPullback_morphismRestrict (tb hG L) V.1)
  have he : e.hom ≫ (tb hG L ∣_ V.1) = (L V).p := IsPullback.isoIsPullback_hom_fst _ _ _ _
  rw [← MorphismProperty.cancel_left_of_respectsIso P e.hom, he]; exact h V
end
section
variable {S : SmallScheme₂} {𝔅 : Set S.Opens} {hB : TopologicalSpace.Opens.IsBasis 𝔅} {G : ∀ ⦃T : SmallScheme₂⦄, (T ⟶ S) → Prop}
  (hG : ∀ ⦃T T' : SmallScheme₂⦄ (g : T' ⟶ T) [IsOpenImmersion g] (q : T ⟶ S), G q → G (g ≫ q))
  (L : ∀ V : (cov 𝔅 hB).I₀, Loc G V.1)
theorem local_in (A : Type) [CommRing A] [IsLocalRing A] (g : Sp A ⟶ S) (V : S.Opens)
    (h : g (IsLocalRing.closedPoint A) ∈ (V : Set S)) (x : Sp A) : g x ∈ (V : Set S) :=
  ((IsLocalRing.specializes_closedPoint (R := A) x).map g.base.hom.continuous).mem_open V.2 h
theorem pstalk (Λ : Type) [CommRing Λ] (h : ∀ V, PStalk Λ (L V).p) : PStalk Λ (tb hG L) := by
  intro A _ _ g XA X₀ pA gA i p₀ s₁ s₂
  obtain ⟨V, hV⟩ := ex_mem (hB := hB) (g (IsLocalRing.closedPoint A))
  have hg : ∀ x, g x ∈ (V.1 : Set S) := local_in A g V.1 hV
  let g' : Sp A ⟶ (V.1 : SmallScheme₂) := IsOpenImmersion.lift V.1.ι g (by rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩; exact hg x)
  have hg' : g' ≫ V.1.ι = g := IsOpenImmersion.lift_fac _ _ _
  have hm : ∀ x, (gA ≫ tb hG L) x ∈ (V.1 : Set S) := fun x => by rw [s₁.w, Scheme.Hom.comp_apply]; exact hg _
  have hw : fac hG L V gA hm ≫ (L V).p = pA ≫ g' := by
    rw [← cancel_mono V.1.ι, Category.assoc, fac_p, Category.assoc, hg', s₁.w]
  have s₃ : IsPullback (fac hG L V gA hm) pA (L V).p g' := by
    refine IsPullback.of_right ?_ hw (sq hG L V).flip
    rw [fac_ι, hg']; exact s₁
  exact h V A g' pA _ i p₀ s₃ s₂
theorem pbc (Λ : Type) [CommRing Λ] (hp : ∀ V, IsProper (L V).p) (h : ∀ V, UniversalPushforwardBaseChange Λ (L V).p) : UniversalPushforwardBaseChange Λ (tb hG L) := by
  have : IsProper (tb hG L) := loc_tgt hG L @IsProper hp
  exact PStalk.pbc (pstalk hG L Λ fun V => (h V).pstalk)
end
end LocalModelGluing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FrameUniqueness₂
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K]

theorem eta_spec (A : IntegralModel₂ O K) (hP : (A.φΨ Λ).IsPush) : (A.φΨ Λ).comp (A.eta Λ) A.g 0 = DerivedArrowOver.u A.g := by
  have h := hP.bij (𝟙 A.M) A.g (Category.comp_id _) 0 0 (add_zero 0) (done Λ A.M)
  exact Classical.epsilon_spec (p := fun η => (A.φΨ Λ).comp η A.g 0 = DerivedArrowOver.u A.g) (h.2 _)

theorem frm_uniq (A : IntegralModel₂ O K) {V : SmallScheme₂} (v : V ⟶ A.M) (hv : ((DerivedArrowOver.cartesianArrow v (A.Ψ Λ)).comp (A.eta Λ) v 0).IsCartesianOfDegree)
    {Ω : Type} [Field Ω] (xM : Sp Ω ⟶ A.M) (xV : Sp Ω ⟶ V) (hx : xV ≫ v = xM) (e₁ e₂ : DerivedArrowOver xM 0 (done Λ (Sp Ω)) (A.Ψ Λ))
    (h : e₁.comp (A.eta Λ) xM 0 = e₂.comp (A.eta Λ) xM 0) : e₁ = e₂ := by
  have hb := (DerivedArrowOver.cart_isCartesianOfDegree v (A.Ψ Λ)).bij xV xM hx 0 0 (add_zero 0) (done Λ (Sp Ω))
  obtain ⟨r₁, hr₁⟩ := hb.2 e₁
  obtain ⟨r₂, hr₂⟩ := hb.2 e₂
  simp only at hr₁ hr₂
  subst hr₁ hr₂
  have key : ∀ r : DerivedArrowOver xV 0 (done Λ (Sp Ω)) ((derivedEtalePullback Λ v).obj (A.Ψ Λ)),
      (r.comp (DerivedArrowOver.cartesianArrow v (A.Ψ Λ)) xM 0 hx).comp (A.eta Λ) xM 0 =
        r.comp ((DerivedArrowOver.cartesianArrow v (A.Ψ Λ)).comp (A.eta Λ) v 0) xM 0 hx := fun r =>
    PushforwardActionBijective.comp_assoc_degree_zero r _ _ hx (Category.comp_id v) (Category.comp_id xM) hx
  rw [key, key] at h
  rw [(hv.bij xV xM hx 0 0 (add_zero 0) (done Λ (Sp Ω))).1 h]

theorem frm_eq (A : IntegralModel₂ O K) (hP : (A.φΨ Λ).IsPush) {V : SmallScheme₂} (v : V ⟶ A.M)
    (hv : ((DerivedArrowOver.cartesianArrow v (A.Ψ Λ)).comp (A.eta Λ) v 0).IsCartesianOfDegree) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ A.G) (xV : Sp Ω ⟶ V)
    (hx : xV ≫ v = x ≫ A.g) : A.frm Λ (x ≫ A.g) = (DerivedArrowOver.u x).comp (A.φΨ Λ) (x ≫ A.g) 0 rfl := by
  have h0 : ((DerivedArrowOver.u x).comp (A.φΨ Λ) (x ≫ A.g) 0 rfl).comp (A.eta Λ) (x ≫ A.g) 0 = DerivedArrowOver.u (x ≫ A.g) := by
    rw [PushforwardActionBijective.comp_assoc_degree_zero (DerivedArrowOver.u x) (A.φΨ Λ) (A.eta Λ) rfl (Category.comp_id _) (Category.comp_id _) rfl, eta_spec A hP,
      u_comp_u₂]
  have hs : (A.frm Λ (x ≫ A.g)).comp (A.eta Λ) (x ≫ A.g) 0 = DerivedArrowOver.u (x ≫ A.g) :=
    Classical.epsilon_spec (p := fun e : DerivedArrowOver (x ≫ A.g) 0 (done Λ (Sp Ω)) (A.Ψ Λ) =>
      e.comp (A.eta Λ) (x ≫ A.g) 0 = DerivedArrowOver.u (x ≫ A.g)) ⟨_, h0⟩
  exact frm_uniq A v hv (x ≫ A.g) xV hx _ _ (hs.trans h0.symm)

end FrameUniqueness₂
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PushforwardTraceRegrouping
variable {Λ : Type} [CommRing Λ]

theorem regroup {X Y T : SmallScheme₂} {x : T ⟶ X} {gA : X ⟶ Y} {M₁ : D Λ T} {M₂ : D Λ X} {M₃ M₄ : D Λ Y}
    (χd : DerivedArrowOver x 0 M₁ M₂) (χ : DerivedArrowOver gA 0 M₂ M₃) (rE : DerivedArrowOver (𝟙 Y) 0 M₃ M₄) {M₅ : D Λ Y} (rK : DerivedArrowOver (𝟙 Y) 0 M₄ M₅) :
    ((χd.comp χ (x ≫ gA) 0).comp rE (x ≫ gA) 0).comp rK (x ≫ gA) 0 =
      χd.comp ((χ.comp rE gA 0).comp rK gA 0) (x ≫ gA) 0 := by
  rw [PushforwardActionBijective.comp_assoc_degree_zero χd χ rE rfl (Category.comp_id _) (Category.comp_id _) rfl,
    PushforwardActionBijective.comp_assoc_degree_zero χd (χ.comp rE gA 0) rK rfl (Category.comp_id _) (Category.comp_id _) rfl]


theorem tau_eq {CM AM CG AG T : SmallScheme₂} {c : CM ⟶ AM} {d : CG ⟶ AG} {gA : AG ⟶ AM} {x : T ⟶ AG}
    {JC ΨC : D Λ CM} (κ : DerivedArrowOver (𝟙 CM) 0 (done Λ CM) JC) (ηC : DerivedArrowOver (𝟙 CM) 0 ΨC (done Λ CM))
    {ΨA : D Λ AM} (φA : DerivedArrowOver gA 0 (done Λ AG) ΨA) (tr : DerivedArrowOver (𝟙 AM) 0 ΨA (chosenDerivedPush c ΨC))
    (trG : DerivedArrowOver (𝟙 AG) 0 (done Λ AG) (chosenDerivedPush d (done Λ CG))) (χ : DerivedArrowOver gA 0 (chosenDerivedPush d (done Λ CG)) (chosenDerivedPush c ΨC))
    (htr : φA.comp tr gA 0 = trG.comp χ gA 0)
    {Pd' : D Λ T} (χd : DerivedArrowOver x 0 Pd' (chosenDerivedPush d (done Λ CG))) (τd : DerivedArrowOver (𝟙 T) 0 (done Λ T) Pd')
    (hτd : τd.comp χd x 0 = (DerivedArrowOver.u x).comp trG x 0)
    {P1 : D Λ T} (χ1 : DerivedArrowOver (x ≫ gA) 0 P1 (chosenDerivedPush c JC)) (ρ : DerivedArrowOver (𝟙 T) 0 Pd' P1)
    (hρ : ρ.comp χ1 (x ≫ gA) 0 =
      ((χd.comp χ (x ≫ gA) 0).comp (chosenDerivedPushMap c ηC) (x ≫ gA) 0).comp (chosenDerivedPushMap c κ) (x ≫ gA) 0) :
    (τd.comp ρ (𝟙 T) 0).comp χ1 (x ≫ gA) 0 =
      ((DerivedArrowOver.u x).comp φA (x ≫ gA) 0).comp ((tr.comp (chosenDerivedPushMap c ηC) (𝟙 AM) 0).comp (chosenDerivedPushMap c κ) (𝟙 AM) 0) (x ≫ gA) 0 := by
  have hT : trG.comp ((χ.comp (chosenDerivedPushMap c ηC) gA 0).comp (chosenDerivedPushMap c κ) gA 0) gA 0 =
      φA.comp ((tr.comp (chosenDerivedPushMap c ηC) (𝟙 AM) 0).comp (chosenDerivedPushMap c κ) (𝟙 AM) 0) gA 0 := by
    rw [← PushforwardActionBijective.comp_assoc_degree_zero trG (χ.comp (chosenDerivedPushMap c ηC) gA 0) (chosenDerivedPushMap c κ) (Category.id_comp gA) (Category.comp_id gA)
      (Category.comp_id gA) (Category.id_comp gA),
      ← PushforwardActionBijective.comp_assoc_degree_zero trG χ (chosenDerivedPushMap c ηC) (Category.id_comp gA) (Category.comp_id gA) (Category.comp_id gA)
      (Category.id_comp gA), ← htr,
      PushforwardActionBijective.comp_assoc_degree_zero φA tr (chosenDerivedPushMap c ηC) (Category.comp_id gA) (Category.comp_id _) (Category.comp_id gA)
      (Category.comp_id gA),
      PushforwardActionBijective.comp_assoc_degree_zero φA (tr.comp (chosenDerivedPushMap c ηC) (𝟙 AM) 0) (chosenDerivedPushMap c κ) (Category.comp_id gA) (Category.comp_id _)
      (Category.comp_id gA) (Category.comp_id gA)]
  rw [PushforwardActionBijective.comp_assoc_degree_zero τd ρ χ1 (Category.comp_id _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _), hρ,
    regroup, ← PushforwardActionBijective.comp_assoc_degree_zero τd χd _ (Category.id_comp x) rfl rfl (Category.id_comp _), hτd,
    PushforwardActionBijective.comp_assoc_degree_zero (DerivedArrowOver.u x) trG _ (Category.comp_id x) (Category.id_comp gA) rfl rfl, hT,
    PushforwardActionBijective.comp_assoc_degree_zero (DerivedArrowOver.u x) φA _ rfl (Category.comp_id gA) (Category.comp_id _) rfl]

theorem push_eq {CM AM CG AG : SmallScheme₂} {c : CM ⟶ AM} {d : CG ⟶ AG} {gC : CG ⟶ CM} {gA : AG ⟶ AM}
    (hw : d ≫ gA = gC ≫ c) {JC ΨC : D Λ CM} (κ : DerivedArrowOver (𝟙 CM) 0 (done Λ CM) JC) (ηC : DerivedArrowOver (𝟙 CM) 0 ΨC (done Λ CM))
    (φC : DerivedArrowOver gC 0 (done Λ CG) ΨC) (hηC : φC.comp ηC gC 0 = DerivedArrowOver.u gC) (hΨC : Bdd ΨC)
    (χ : DerivedArrowOver gA 0 (chosenDerivedPush d (done Λ CG)) (chosenDerivedPush c ΨC))
    (hχ : (derivedPushArrow d (done Λ CG)).comp χ (gC ≫ c) 0 hw = φC.comp (derivedPushArrow c ΨC) (gC ≫ c) 0) :
    (derivedPushArrow d (done Λ CG)).comp ((χ.comp (chosenDerivedPushMap c ηC) gA 0).comp (chosenDerivedPushMap c κ) gA 0) (gC ≫ c) 0 hw =
      ((DerivedArrowOver.u gC).comp κ gC 0).comp (derivedPushArrow c JC) (gC ≫ c) 0 := by
  rw [← PushforwardActionBijective.comp_assoc_degree_zero (derivedPushArrow d _) (χ.comp (chosenDerivedPushMap c ηC) gA 0) (chosenDerivedPushMap c κ) hw (Category.comp_id gA) (Category.comp_id _) hw,
    ← PushforwardActionBijective.comp_assoc_degree_zero (derivedPushArrow d _) χ (chosenDerivedPushMap c ηC) hw (Category.comp_id gA) (Category.comp_id _) hw, hχ,
    PushforwardActionBijective.comp_assoc_degree_zero φC (derivedPushArrow c ΨC) (chosenDerivedPushMap c ηC) rfl (Category.comp_id c) (Category.comp_id _) rfl,
    PushforwardActionBijective.pushforwardMap_spec c hΨC ηC,
    ← PushforwardActionBijective.comp_assoc_degree_zero φC ηC (derivedPushArrow c (done Λ CM)) (Category.comp_id gC) (Category.id_comp c) rfl rfl, hηC,
    PushforwardActionBijective.comp_assoc_degree_zero (DerivedArrowOver.u gC) (derivedPushArrow c _) (chosenDerivedPushMap c κ) rfl (Category.comp_id c) (Category.comp_id _) rfl,
    PushforwardActionBijective.pushforwardMap_spec c ⟨0, inferInstance⟩ κ,
    ← PushforwardActionBijective.comp_assoc_degree_zero (DerivedArrowOver.u gC) κ (derivedPushArrow c JC) (Category.comp_id gC) (Category.id_comp c) rfl rfl]


theorem phi_eq {CM AM CG AG F T : SmallScheme₂} {c : CM ⟶ AM} {d : CG ⟶ AG} {gC : CG ⟶ CM} {gA : AG ⟶ AM}
    (hw : d ≫ gA = gC ≫ c) {x : T ⟶ AG} {gF : F ⟶ CG} {cF : F ⟶ T}
    {JC ΨC : D Λ CM} (κ : DerivedArrowOver (𝟙 CM) 0 (done Λ CM) JC) (ηC : DerivedArrowOver (𝟙 CM) 0 ΨC (done Λ CM))
    (φC : DerivedArrowOver gC 0 (done Λ CG) ΨC) (hηC : φC.comp ηC gC 0 = DerivedArrowOver.u gC) (hΨC : Bdd ΨC)
    (χ : DerivedArrowOver gA 0 (chosenDerivedPush d (done Λ CG)) (chosenDerivedPush c ΨC))
    (hχ : (derivedPushArrow d (done Λ CG)).comp χ (gC ≫ c) 0 hw = φC.comp (derivedPushArrow c ΨC) (gC ≫ c) 0)
    {Pd' : D Λ T} (χd : DerivedArrowOver x 0 Pd' (chosenDerivedPush d (done Λ CG))) (φd' : DerivedArrowOver cF 0 (done Λ F) Pd')
    (hbd : IsBC φd' (derivedPushArrow d (done Λ CG)) (DerivedArrowOver.u gF) χd)
    {P1 : D Λ T} {J1 : D Λ F} (χ1 : DerivedArrowOver (x ≫ gA) 0 P1 (chosenDerivedPush c JC)) (φ1 : DerivedArrowOver cF 0 J1 P1) (ψ1 : DerivedArrowOver (gF ≫ gC) 0 J1 JC)
    (hb1 : IsBC φ1 (derivedPushArrow c JC) ψ1 χ1)
    (κ1 : DerivedArrowOver (𝟙 F) 0 (done Λ F) J1) (hκ1 : κ1.comp ψ1 (gF ≫ gC) 0 = (DerivedArrowOver.u (gF ≫ gC)).comp κ (gF ≫ gC) 0)
    (ρ : DerivedArrowOver (𝟙 T) 0 Pd' P1)
    (hρ : ρ.comp χ1 (x ≫ gA) 0 =
      ((χd.comp χ (x ≫ gA) 0).comp (chosenDerivedPushMap c ηC) (x ≫ gA) 0).comp (chosenDerivedPushMap c κ) (x ≫ gA) 0) :
    φd'.comp ρ cF 0 = κ1.comp φ1 cF 0 := by
  have h₃ : (gF ≫ d) ≫ gA = (gF ≫ gC) ≫ c := by simp only [Category.assoc, hw]
  apply (hb1.c₂.bij cF ((gF ≫ gC) ≫ c) hb1.sq.w.symm 0 0 (add_zero 0) (done Λ F)).1
  simp only
  rw [PushforwardActionBijective.comp_assoc_degree_zero κ1 φ1 χ1 (Category.id_comp cF) hb1.sq.w.symm hb1.sq.w.symm (Category.id_comp _), hb1.w,
    ← PushforwardActionBijective.comp_assoc_degree_zero κ1 ψ1 (derivedPushArrow c JC) (Category.id_comp _) rfl rfl (Category.id_comp _), hκ1,
    PushforwardActionBijective.comp_assoc_degree_zero φd' ρ χ1 (Category.comp_id cF) (Category.id_comp _) hb1.sq.w.symm hb1.sq.w.symm, hρ, regroup,
    ← PushforwardActionBijective.comp_assoc_degree_zero φd' χd _ hbd.sq.w.symm rfl h₃ hb1.sq.w.symm, hbd.w,
    PushforwardActionBijective.comp_assoc_degree_zero (DerivedArrowOver.u gF) (derivedPushArrow d _) _ rfl hw h₃ (Category.assoc _ _ _).symm,
    push_eq hw κ ηC φC hηC hΨC χ hχ,
    ← PushforwardActionBijective.comp_assoc_degree_zero (DerivedArrowOver.u gF) ((DerivedArrowOver.u gC).comp κ gC 0) (derivedPushArrow c JC) rfl rfl rfl (Category.assoc _ _ _).symm,
    ← PushforwardActionBijective.comp_assoc_degree_zero (DerivedArrowOver.u gF) (DerivedArrowOver.u gC) κ rfl (Category.comp_id gC) (Category.comp_id _) rfl, u_comp_u₂]

end PushforwardTraceRegrouping
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PointLiftSummation
variable {Λ : Type} [CommRing Λ]

theorem lift_pt {X : SmallScheme₂} (U : X.Opens) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ X) (hx : x (closedPoint Ω) ∈ U) :
    ∃ v : Sp Ω ⟶ U.toScheme, v ≫ U.ι = x := by
  refine ⟨IsOpenImmersion.lift U.ι x ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨p, rfl⟩
  have : p = closedPoint Ω := Subsingleton.elim _ _
  subst this
  rw [Scheme.Opens.range_ι]
  exact hx

theorem sum_step {G Γ F : SmallScheme₂} {jΓ : Γ ⟶ G} [IsOpenImmersion jΓ] {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG)
    {κ : DerivedArrowOver (𝟙 G) 0 (done Λ G) JG} (hκ : IsKap jΓ (Category.comp_id _) (DerivedArrowOver.id (done Λ G)) eG κ)
    (hv : VanOn JG (Set.range jΓ)ᶜ) {g1 : F ⟶ G} {J1 : D Λ F} {ψ1 : DerivedArrowOver g1 0 J1 JG} (hψ1 : ψ1.IsCartesianOfDegree)
    {κ1 : DerivedArrowOver (𝟙 F) 0 (done Λ F) J1} (hκ1 : κ1.comp ψ1 g1 0 = (DerivedArrowOver.u g1).comp κ g1 0)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] {cF : F ⟶ Sp Ω}
    (hsec : ∀ a a' : Sp Ω ⟶ F, a ≫ cF = a' ≫ cF → a ≫ g1 = a' ≫ g1 → a = a')
    (μ : (Sp Ω ⟶ F) → Λ) (m : (Sp Ω ⟶ Γ) → Λ) (hm : ∀ a b, a ≫ g1 = b ≫ jΓ → μ a = m b) (v : EtaleHypercohomology J1 0) :
    ∑ᶠ a : {a : Sp Ω ⟶ F // a ≫ cF = 𝟙 _}, μ a.1 • (DerivedArrowOver.u a.1).act (κ1.act v 0) 0 =
      ∑ᶠ b : {b : Sp Ω ⟶ Γ // ∃ a' : Sp Ω ⟶ F, a' ≫ cF = 𝟙 _ ∧ a' ≫ g1 = b ≫ jΓ},
        m b.1 • (frS eG ψ1 b.1 (Classical.choose b.2) (Classical.choose_spec b.2).2).act v 0 := by
  let f : {a : Sp Ω ⟶ F // a ≫ cF = 𝟙 _} → EtaleHypercohomology (done Λ (Sp Ω)) 0 := fun a => μ a.1 • (DerivedArrowOver.u a.1).act (κ1.act v 0) 0
  let Φ : {b : Sp Ω ⟶ Γ // ∃ a' : Sp Ω ⟶ F, a' ≫ cF = 𝟙 _ ∧ a' ≫ g1 = b ≫ jΓ} → {a : Sp Ω ⟶ F // a ≫ cF = 𝟙 _} :=
    fun b => ⟨Classical.choose b.2, (Classical.choose_spec b.2).1⟩
  have hΦ : Function.Injective Φ := by
    intro b₁ b₂ h
    apply Subtype.ext
    have h1 := (Classical.choose_spec b₁.2).2
    have h2 := (Classical.choose_spec b₂.2).2
    have e : Classical.choose b₁.2 = Classical.choose b₂.2 := congrArg Subtype.val h
    rw [← cancel_mono jΓ, ← h1, ← h2, e]
  have hsupp : Function.support f ⊆ Set.range Φ := by
    intro a ha
    by_contra hn
    apply ha
    have hq : g1 (a.1 (closedPoint Ω)) ∉ Set.range jΓ := by
      rintro ⟨p, hp⟩
      apply hn
      have H : Set.range (a.1 ≫ g1) ⊆ Set.range jΓ := by
        rintro _ ⟨t, rfl⟩
        have : t = closedPoint Ω := Subsingleton.elim _ _
        subst this
        exact ⟨p, by rw [hp]; rfl⟩
      have hb : IsOpenImmersion.lift jΓ (a.1 ≫ g1) H ≫ jΓ = a.1 ≫ g1 := IsOpenImmersion.lift_fac _ _ _
      let b : {b : Sp Ω ⟶ Γ // ∃ a' : Sp Ω ⟶ F, a' ≫ cF = 𝟙 _ ∧ a' ≫ g1 = b ≫ jΓ} :=
        ⟨IsOpenImmersion.lift jΓ (a.1 ≫ g1) H, a.1, a.2, hb.symm⟩
      refine ⟨b, Subtype.ext ?_⟩
      apply hsec
      · rw [(Classical.choose_spec b.2).1, a.2]
      · rw [(Classical.choose_spec b.2).2, hb]
    have h0 := ExtensionByZeroFramePullback.kap_van hv hψ1 κ1 a.1 hq
    show μ a.1 • (DerivedArrowOver.u a.1).act (κ1.act v 0) 0 = 0
    rw [DerivedArrowOver.act_act (ef := a.1) (a := 0) (b := 0) (d := 0) (DerivedArrowOver.u a.1) κ1 v (Category.comp_id a.1) (by omega)
      (by omega) (by omega), h0, ← zero_smul Λ (0 : DerivedArrowOver a.1 0 (done Λ (Sp Ω)) J1), DerivedArrowOver.smul_act, zero_smul,
      smul_zero]
  have e1 : ∑ᶠ a, f a = ∑ᶠ b, f (Φ b) := by
    rw [← finsum_mem_range hΦ, ← finsum_mem_univ]
    apply finsum_mem_inter_support_eq
    ext a
    simp only [Set.mem_inter_iff, Set.mem_univ, true_and]
    exact ⟨fun h => ⟨hsupp h, h⟩, fun h => h.2⟩
  refine e1.trans (finsum_congr fun b => ?_)
  show μ (Classical.choose b.2) • (DerivedArrowOver.u (Classical.choose b.2)).act (κ1.act v 0) 0 = _
  rw [hm _ _ (Classical.choose_spec b.2).2, ExtensionByZeroFramePullback.extensionFrame_act eG hκ hψ1 hκ1]

end PointLiftSummation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles

theorem genericFibreWeightsAgree_of_modelProperties (Λ : Type) [CommRing Λ] (l : ℕ) (hM : ModelProperties Λ l) (hO : OpDef Λ l) : GenericFibreWeightsAgree Λ l := by
  intro O K _ _ _ _ _ hl hLift A' A γ V _ Γ hPB _ JC eC heC κC hκC x hx hxV
  obtain ⟨hA, -, -, hmap, hcart⟩ := hM O K hl hLift
  obtain ⟨-, -, ⟨χ, -, hχ1, hχ2⟩, hW, -⟩ := hO O K hl hLift A' A γ hPB
  have : IsAlgClosed K := (inferInstance : Trait O K).cl
  have hPA : (A.φΨ Λ).IsPush := (hA A).2.2.2.1
  have hPC : (γ.C.φΨ Λ).IsPush := (hA γ.C).2.2.2.1
  have hBC : Bdd (γ.C.Ψ Λ) := ⟨0, (hA γ.C).2.2.1⟩
  have sqA : IsPullback γ.C.g γ.d₂ γ.c₂ A.g := ((hmap γ.C A γ.c₂ γ.d₂ γ.w₂).2 γ.o₂).1
  have : Mono γ.C.g := by
    have := (inferInstance : Trait O K).op
    have : IsOpenImmersion γ.C.g := MorphismProperty.of_isPullback (P := @IsOpenImmersion) γ.C.sq.flip inferInstance
    infer_instance
  have sqF : IsPullback (pullback.fst γ.d₂ x) (pullback.snd γ.d₂ x) γ.d₂ x := IsPullback.of_hasPullback _ _
  have sq1 : IsPullback (pullback.fst γ.d₂ x ≫ γ.C.g) (pullback.snd γ.d₂ x) γ.c₂ (x ≫ A.g) := sqF.paste_horiz sqA
  obtain ⟨φ1, hb1⟩ := exists_isBC sq1 (derivedPushArrow γ.c₂ JC) (DerivedArrowOver.cartesianArrow (pullback.fst γ.d₂ x ≫ γ.C.g) JC)
    (DerivedArrowOver.cartesianArrow (x ≫ A.g) (chosenDerivedPush γ.c₂ JC)) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨φd', hbd⟩ := exists_isBC sqF (derivedPushArrow γ.d₂ (done Λ γ.C.G)) (DerivedArrowOver.u (pullback.fst γ.d₂ x))
    (DerivedArrowOver.cartesianArrow x (chosenDerivedPush γ.d₂ (done Λ γ.C.G))) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨τd, hτd⟩ := (hbd.c₂.bij (𝟙 _) x (Category.id_comp x) 0 0 (add_zero 0) (done Λ (Sp K))).2
    ((DerivedArrowOver.u x).comp (γ.trG Λ) x 0)
  obtain ⟨ρ, hρ⟩ := (hb1.c₂.bij (𝟙 _) (x ≫ A.g) (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((((DerivedArrowOver.cartesianArrow x (chosenDerivedPush γ.d₂ (done Λ γ.C.G))).comp χ (x ≫ A.g) 0).comp (chosenDerivedPushMap γ.c₂ (γ.C.eta Λ)) (x ≫ A.g) 0).comp
      (chosenDerivedPushMap γ.c₂ κC) (x ≫ A.g) 0)
  obtain ⟨κ1, hκ1⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst γ.d₂ x ≫ γ.C.g) JC).bij (𝟙 _) (pullback.fst γ.d₂ x ≫ γ.C.g)
    (Category.id_comp _) 0 0 (add_zero 0) (done Λ (pullback γ.d₂ x))).2
    ((DerivedArrowOver.u (pullback.fst γ.d₂ x ≫ γ.C.g)).comp κC (pullback.fst γ.d₂ x ≫ γ.C.g) 0)
  obtain ⟨xV, hxV'⟩ := PointLiftSummation.lift_pt V (x ≫ A.g) hxV
  have hε := FrameUniqueness₂.frm_eq A hPA V.ι (hcart A V.ι (A.eta Λ) (FrameUniqueness₂.eta_spec A hPA)) x xV hxV'
  have hτ1 := PushforwardTraceRegrouping.tau_eq κC (γ.C.eta Λ) (A.φΨ Λ) (γ.tr Λ) (γ.trG Λ) χ hχ2 _ τd hτd _ ρ hρ
  have hφ := PushforwardTraceRegrouping.phi_eq γ.w₂ κC (γ.C.eta Λ) (γ.C.φΨ Λ) (FrameUniqueness₂.eta_spec γ.C hPC) hBC χ hχ1 _ φd' hbd _ φ1 _ hb1
    κ1 hκ1 ρ hρ
  refine ExtensionByZeroFrames.isWeight_of_one_baseChange hb1 (τ1 := τd.comp ρ (𝟙 _) 0) ?_ ?_
  · rw [hε]
    unfold WeightedCorrespondence.uC
    exact hτ1
  · intro w
    have hact : φd'.act (ρ.act w 0) 0 = κ1.act (φ1.act w 0) 0 := by
      rw [DerivedArrowOver.act_act (ef := pullback.snd γ.d₂ x) (a := 0) (b := 0) (d := 0) φd' ρ w (Category.comp_id _) (by omega)
        (by omega) (by omega), hφ, ← DerivedArrowOver.act_act (ef := pullback.snd γ.d₂ x) (a := 0) (b := 0) (d := 0) κ1 φ1 w
        (Category.id_comp _) (by omega) (by omega) (by omega)]
    rw [← DerivedArrowOver.act_act (ef := 𝟙 _) (a := 0) (b := 0) (d := 0) τd ρ w (Category.comp_id _) (by omega) (by omega)
      (by omega), hW x hx φd' _ hbd τd hτd 0 (ρ.act w 0)]
    simp only [hact]
    have hm : ∀ (a : Sp K ⟶ pullback γ.d₂ x) (b : Sp K ⟶ Γ.toScheme), a ≫ (pullback.fst γ.d₂ x ≫ γ.C.g) = b ≫ Γ.ι →
        ((∑ᶠ e : {e : Sp K ⟶ γ.E // e ≫ γ.e = a ≫ pullback.fst γ.d₂ x}, γ.w (e.1 (closedPoint K)) : ℤ) : Λ) =
        ((∑ᶠ e : {e : Sp K ⟶ γ.E // ∃ z : Sp K ⟶ γ.C.G, e ≫ γ.e = z ∧ z ≫ γ.C.g = b ≫ Γ.ι},
          γ.w (e.1 (closedPoint K)) : ℤ) : Λ) := by
      intro a b hab
      have h : ∀ e : Sp K ⟶ γ.E, e ≫ γ.e = a ≫ pullback.fst γ.d₂ x ↔
          ∃ z : Sp K ⟶ γ.C.G, e ≫ γ.e = z ∧ z ≫ γ.C.g = b ≫ Γ.ι := fun e =>
        ⟨fun h => ⟨_, h, by rw [Category.assoc]; exact hab⟩, fun ⟨z, hz, hz'⟩ =>
          hz.trans ((cancel_mono γ.C.g).1 (hz'.trans (by rw [Category.assoc]; exact hab.symm)))⟩
      exact congrArg (fun n : ℤ => (n : Λ)) (finsum_comp_equiv (Equiv.subtypeEquivRight h)
        (f := fun e => γ.w (e.1 (closedPoint K))))
    have key := PointLiftSummation.sum_step (g1 := pullback.fst γ.d₂ x ≫ γ.C.g) (cF := pullback.snd γ.d₂ x) eC hκC heC.2
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) hκ1 (fun a a' h1 h2 => sq1.hom_ext h2 h1)
      (fun a => ((∑ᶠ e : {e : Sp K ⟶ γ.E // e ≫ γ.e = a ≫ pullback.fst γ.d₂ x}, γ.w (e.1 (closedPoint K)) : ℤ) : Λ))
      (fun b => ((∑ᶠ e : {e : Sp K ⟶ γ.E // ∃ z : Sp K ⟶ γ.C.G, e ≫ γ.e = z ∧ z ≫ γ.C.g = b ≫ Γ.ι},
          γ.w (e.1 (closedPoint K)) : ℤ) : Λ)) hm (φ1.act w 0)
    beta_reduce at key
    exact key

end NearbyCycles
end
end
