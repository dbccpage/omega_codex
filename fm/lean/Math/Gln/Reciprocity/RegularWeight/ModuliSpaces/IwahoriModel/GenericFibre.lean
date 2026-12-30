import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Defs
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.IwahoriMatrices
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleCohomologyTheory NearbyCycles
noncomputable section
variable [Rank]
namespace IwahoriModel.DegreeCellExistence
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

instance gOpen (A : IntegralModel₂ O K) : IsOpenImmersion A.g :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) A.sq.flip (Trait.op (O := O) (K := K))

abbrev genericFibreOpen (A : IntegralModel₂ O K) : A.M.Opens := A.g.opensRange

theorem cst_unit (A : IntegralModel₂ O K) (W : A.M.Opens) (hW : W ≤ genericFibreOpen A) (t : O) (ht : t ≠ 0) : IsUnit (A.cst W t) := by
  have hI : IsIso (A.g.app W) := A.g.isIso_app W hW
  let e := (asIso (A.g.app W)).commRingCatIsoToRingEquiv
  rw [← MulEquiv.isUnit_map e.toMulEquiv]
  have := Trait.fr (O := O) (K := K)
  have hu : IsUnit (algebraMap O K t) := ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr ht).isUnit
  have hW' : A.g ⁻¹ᵁ W ≤ (A.g ≫ A.f) ⁻¹ᵁ ⊤ := le_top
  have key : ∀ (φ' : A.G ⟶ Sp O) (hφ : A.g ≫ A.f = φ') (e : A.g ⁻¹ᵁ W ≤ (A.g ≫ A.f) ⁻¹ᵁ ⊤),
      (A.g ≫ A.f).appLE ⊤ (A.g ⁻¹ᵁ W) e = φ'.appLE ⊤ (A.g ⁻¹ᵁ W) (hφ ▸ e) := by
    intro φ' hφ e; subst hφ; rfl
  have e1 : A.f.appLE ⊤ W le_top ≫ A.g.app W =
      (Scheme.ΓSpecIso (.of O)).hom ≫ CommRingCat.ofHom (algebraMap O K) ≫ (Scheme.ΓSpecIso (.of K)).inv ≫
        A.fG.appLE ⊤ (A.g ⁻¹ᵁ W) le_top := by
    have e1' : A.f.appLE ⊤ W le_top ≫ A.g.appLE W (A.g ⁻¹ᵁ W) le_rfl = (A.g ≫ A.f).appLE ⊤ (A.g ⁻¹ᵁ W) hW' :=
      Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
    rw [← A.g.appLE_eq_app, e1', key _ A.sq.w, Scheme.Hom.comp_appLE]
    rw [← Category.assoc (CommRingCat.ofHom _), Scheme.ΓSpecIso_inv_naturality]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  have e2 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of O)).inv t)) e1
  simp only [CommRingCat.comp_apply, Iso.inv_hom_id_apply] at e2
  show IsUnit ((A.g.app W) (A.f.appLE ⊤ W le_top ((Scheme.ΓSpecIso (.of O)).inv t)))
  rw [e2]
  exact hu.map ((Scheme.ΓSpecIso (.of K)).inv ≫ A.fG.appLE ⊤ (A.g ⁻¹ᵁ W) le_top).hom

theorem red_not_gen (A : IntegralModel₂ O K) (hm : IsLocalRing.maximalIdeal O ≠ ⊥) (y : A.Pt) : y.red.pt ∉ genericFibreOpen A := by
  have := Trait.fr (O := O) (K := K)
  rintro ⟨z, hz⟩
  have h1 : A.f (A.g z) = A.f y.red.pt := by rw [hz]
  have h2 : A.f y.red.pt = (specMapOfRingHom₂ (IsLocalRing.residue O)) (IsLocalRing.closedPoint _) := by
    change A.f (y.1 ((specMapOfRingHom₂ (IsLocalRing.residue O)) _)) = _
    rw [← Scheme.Hom.comp_apply, y.2]; rfl
  have h3 : A.f (A.g z) = specMapOfRingHom₂ (algebraMap O K) (A.fG z) := by
    rw [← Scheme.Hom.comp_apply, A.sq.w, Scheme.Hom.comp_apply]
  rw [h1, h2] at h3
  have h4 := congrArg PrimeSpectrum.asIdeal h3
  change Ideal.comap (IsLocalRing.residue O) (IsLocalRing.closedPoint _).asIdeal =
    Ideal.comap (algebraMap O K) (A.fG z).asIdeal at h4
  have h5 : (A.fG z).asIdeal = ⊥ := by have := (A.fG z).isPrime; exact Ideal.eq_bot_of_prime _
  rw [h5, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective O K)] at h4
  apply hm
  rw [← h4]
  simp only [IsLocalRing.closedPoint]
  rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]

theorem restrict_const₂ (A : IntegralModel₂ O K) {W W' : A.M.Opens} (h : W' ≤ W) (t : O) : rsF h (A.cst W t) = A.cst W' t := by
  have e := Scheme.Hom.appLE_map A.f (U := ⊤) (V := W) (V' := W') le_top (homOfLE h).op
  exact congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of O)).inv t)) e

theorem assoc_units {R : Type*} [CommMonoid R] {a b : R} (ha : IsUnit a) (hb : IsUnit b) : Associated a b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨u⁻¹ * v, by rw [Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]⟩

theorem smooth_genericFibreOpen (A : IntegralModel₂ O K) (n : ℕ) (hs : SmoothOfRelativeDimension n A.fG) :
    SmoothOfRelativeDimension n ((genericFibreOpen A).ι ≫ A.f) := by
  have : IsOpenImmersion (specMapOfRingHom₂ (algebraMap O K)) := Trait.op
  have e : (genericFibreOpen A).ι ≫ A.f = A.g.isoOpensRange.inv ≫ A.fG ≫ specMapOfRingHom₂ (algebraMap O K) := by
    rw [← A.sq.w, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
  rw [e]
  have h1 : SmoothOfRelativeDimension (n + 0) (A.fG ≫ specMapOfRingHom₂ (algebraMap O K)) := inferInstance
  have h2 : SmoothOfRelativeDimension (0 + (n + 0)) (A.g.isoOpensRange.inv ≫ A.fG ≫ specMapOfRingHom₂ (algebraMap O K)) :=
    inferInstance
  simpa using h2

theorem isUnit_restrict_degreeFunction (A : IntegralModel₂ O K) {ν : TraitValuation O} {J : Type} (Δ : DegreeFunctions ν A J) (a : Δ.I) (j : J) (W : A.M.Opens)
    (h : W ≤ Δ.U a) (hW : W ≤ genericFibreOpen A) : IsUnit (rsF h (Δ.δ a j)) := by
  obtain ⟨t₀, h0, hdv⟩ := Δ.dv a j
  have hd := map_dvd (A.M.presheaf.map (homOfLE h).op).hom hdv
  rw [show (A.M.presheaf.map (homOfLE h).op).hom (A.cst (Δ.U a) t₀) = A.cst _ t₀ from restrict_const₂ A _ t₀] at hd
  exact isUnit_of_dvd_unit hd (cst_unit A _ hW t₀ h0)

theorem lim_gen (A : IntegralModel₂ O K) {ν : TraitValuation O} {J : Type} (Δ : DegreeFunctions ν A J) (n : ℕ) (d : J → ℕ)
    (hs : SmoothOfRelativeDimension n A.fG) (hm : IsLocalRing.maximalIdeal O ≠ ⊥)
    (hno : ∀ y : A.Pt, ¬ ∀ j, Δ.deg j y = d j) : Δ.Lim n d (genericFibreOpen A) where
  sm := smooth_genericFibreOpen A n hs
  gen := by intro x hx; simpa using hx
  mem := fun y => iff_of_false (red_not_gen A hm y) (hno y)
  ass := by
    intro a j t ht _
    apply assoc_units
    · exact isUnit_restrict_degreeFunction A Δ a j _ inf_le_left inf_le_right
    · exact cst_unit A _ inf_le_right t ht
end IwahoriModel.DegreeCellExistence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleCohomologyTheory NearbyCycles
noncomputable section
variable [Rank]
namespace IwahoriModel.DegreeCellExistence
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem smoothOfRelativeDimension_sup {X S : SmallScheme₂} (f : X ⟶ S) (n : ℕ) (V G : X.Opens) (hV : SmoothOfRelativeDimension n (V.ι ≫ f))
    (hG : SmoothOfRelativeDimension n (G.ι ≫ f)) : SmoothOfRelativeDimension n ((V ⊔ G).ι ≫ f) := by
  let U : Bool → (V ⊔ G).toScheme.Opens := fun b => (V ⊔ G).ι ⁻¹ᵁ (if b then V else G)
  have hU : iSup U = ⊤ := by
    ext x
    simp only [TopologicalSpace.Opens.iSup_def, SetLike.mem_coe, TopologicalSpace.Opens.coe_top, Set.mem_univ,
      iff_true]
    rcases x.2 with h | h
    · exact Set.mem_iUnion.mpr ⟨true, by simp only [U, if_true]; exact h⟩
    · exact Set.mem_iUnion.mpr ⟨false, by simp only [U]; exact h⟩
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension n) := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension n) U hU fun b => ?_
  have key : ∀ W : X.Opens, W ≤ V ⊔ G → SmoothOfRelativeDimension n (W.ι ≫ f) →
      SmoothOfRelativeDimension n (((V ⊔ G).ι ⁻¹ᵁ W).ι ≫ (V ⊔ G).ι ≫ f) := by
    intro W hW hs
    have hr : Set.range (((V ⊔ G).ι ⁻¹ᵁ W).ι ≫ (V ⊔ G).ι) = Set.range W.ι := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      exact Set.image_preimage_eq_of_subset (by rw [Scheme.Opens.range_ι]; exact hW)
    rw [← Category.assoc, ← IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr, Category.assoc]
    have h2 : SmoothOfRelativeDimension (0 + n)
        ((IsOpenImmersion.isoOfRangeEq _ _ hr).hom ≫ W.ι ≫ f) := inferInstance
    simpa using h2
  cases b
  · exact key G le_sup_right hG
  · exact key V le_sup_left hV

abbrev restrictionHom {X : SmallScheme₂} {A B : X.Opens} (h : B ≤ A) : Γ(X, A) →+* Γ(X, B) := (X.presheaf.map (homOfLE h).op).hom

theorem restrictionHom_restrictionHom {X : SmallScheme₂} {A B D : X.Opens} (h : B ≤ A) (h' : D ≤ B) (x : Γ(X, A)) :
    restrictionHom h' (restrictionHom h x) = restrictionHom (h'.trans h) x := by
  simp only [restrictionHom]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem eq_two {X : SmallScheme₂} {W₁ W₂ W : X.Opens} (hc : W ≤ W₁ ⊔ W₂) (hW1 : W₁ ≤ W) (hW2 : W₂ ≤ W) (s t : Γ(X, W))
    (e1 : restrictionHom hW1 s = restrictionHom hW1 t) (e2 : restrictionHom hW2 s = restrictionHom hW2 t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq₂ X.sheaf (homOfLE hW1) (homOfLE hW2) hc s t e1 e2

theorem glue_two {X : SmallScheme₂} {W₁ W₂ W : X.Opens} (hc : W ≤ W₁ ⊔ W₂) (hW1 : W₁ ≤ W) (hW2 : W₂ ≤ W)
    (s₁ : Γ(X, W₁)) (s₂ : Γ(X, W₂))
    (e : restrictionHom (inf_le_left : W₁ ⊓ W₂ ≤ W₁) s₁ = restrictionHom (inf_le_right : W₁ ⊓ W₂ ≤ W₂) s₂) :
    ∃ s : Γ(X, W), restrictionHom hW1 s = s₁ ∧ restrictionHom hW2 s = s₂ := by
  let fam : Bool → X.Opens := fun b => if b then W₁ else W₂
  let sf : ∀ b, Γ(X, fam b) := fun b => match b with | true => s₁ | false => s₂
  have hcov : W ≤ iSup fam := hc.trans (sup_le (le_iSup fam true) (le_iSup fam false))
  have hle : ∀ b, fam b ≤ W := fun b => by cases b; exacts [hW2, hW1]
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf fam W (fun b => homOfLE (hle b)) hcov sf (by
    intro i j
    cases i <;> cases j
    · rfl
    · have e' := congrArg (restrictionHom (inf_comm W₂ W₁).le) e
      rw [restrictionHom_restrictionHom, restrictionHom_restrictionHom] at e'
      exact e'.symm
    · exact e
    · rfl)
  exact ⟨s, hs true, hs false⟩

theorem assoc_sup {X : SmallScheme₂} {U W₁ W₂ W : X.Opens} (h1 : W₁ ≤ U) (h2 : W₂ ≤ U) (hW : W ≤ U) (hc : W ≤ W₁ ⊔ W₂)
    (hW1 : W₁ ≤ W) (hW2 : W₂ ≤ W) (δ c : Γ(X, U)) (hA : Associated (restrictionHom h1 δ) (restrictionHom h1 c))
    (hδ : IsUnit (restrictionHom h2 δ)) (hc2 : IsUnit (restrictionHom h2 c)) : Associated (restrictionHom hW δ) (restrictionHom hW c) := by
  obtain ⟨u₁, hu₁⟩ := hA
  obtain ⟨d₂, hd₂⟩ := hδ
  obtain ⟨c₂, hc₂⟩ := hc2
  let u₂ : (Γ(X, W₂))ˣ := d₂⁻¹ * c₂
  have i1 : W₁ ⊓ W₂ ≤ W₁ := inf_le_left
  have i2 : W₁ ⊓ W₂ ≤ W₂ := inf_le_right
  have hdu : restrictionHom i1 (restrictionHom h1 δ) * restrictionHom i1 (u₁ : Γ(X, W₁)) = restrictionHom i1 (restrictionHom h1 c) := by
    rw [← map_mul, hu₁]
  have ed : restrictionHom i1 (restrictionHom h1 δ) = restrictionHom i2 (d₂ : Γ(X, W₂)) := by
    rw [hd₂, restrictionHom_restrictionHom, restrictionHom_restrictionHom]
  have ec : restrictionHom i1 (restrictionHom h1 c) = restrictionHom i2 (c₂ : Γ(X, W₂)) := by
    rw [hc₂, restrictionHom_restrictionHom, restrictionHom_restrictionHom]
  let D₂ := Units.map (restrictionHom i2).toMonoidHom d₂
  have ov : restrictionHom i1 (u₁ : Γ(X, W₁)) = restrictionHom i2 (u₂ : Γ(X, W₂)) := by
    rw [ed, ec] at hdu
    have hD : (D₂ : Γ(X, W₁ ⊓ W₂)) = restrictionHom i2 (d₂ : Γ(X, W₂)) := rfl
    rw [← hD] at hdu
    simp only [u₂, Units.val_mul, map_mul]
    have : restrictionHom i2 ((d₂⁻¹ : (Γ(X, W₂))ˣ) : Γ(X, W₂)) = ((D₂⁻¹ : (Γ(X, W₁ ⊓ W₂))ˣ) : Γ(X, W₁ ⊓ W₂)) := rfl
    rw [this, ← hdu, ← mul_assoc, Units.inv_mul, one_mul]
  have ovi : restrictionHom i1 ((u₁⁻¹ : (Γ(X, W₁))ˣ) : Γ(X, W₁)) = restrictionHom i2 ((u₂⁻¹ : (Γ(X, W₂))ˣ) : Γ(X, W₂)) := by
    have a1 : restrictionHom i1 ((u₁⁻¹ : (Γ(X, W₁))ˣ) : Γ(X, W₁)) =
      (((Units.map (restrictionHom i1).toMonoidHom u₁)⁻¹ : (Γ(X, W₁ ⊓ W₂))ˣ) : Γ(X, W₁ ⊓ W₂)) := rfl
    have a2 : restrictionHom i2 ((u₂⁻¹ : (Γ(X, W₂))ˣ) : Γ(X, W₂)) =
      (((Units.map (restrictionHom i2).toMonoidHom u₂)⁻¹ : (Γ(X, W₁ ⊓ W₂))ˣ) : Γ(X, W₁ ⊓ W₂)) := rfl
    have a3 : Units.map (restrictionHom i1).toMonoidHom u₁ = Units.map (restrictionHom i2).toMonoidHom u₂ := Units.ext ov
    rw [a1, a2, a3]
  obtain ⟨s, hs1, hs2⟩ := glue_two hc hW1 hW2 _ _ ov
  obtain ⟨s', hs1', hs2'⟩ := glue_two hc hW1 hW2 _ _ ovi
  have one : s * s' = 1 := by
    apply eq_two hc hW1 hW2
    · rw [map_mul, map_one, hs1, hs1', Units.mul_inv]
    · rw [map_mul, map_one, hs2, hs2', Units.mul_inv]
  refine ⟨⟨s, s', one, by rw [mul_comm, one]⟩, ?_⟩
  show restrictionHom hW δ * s = restrictionHom hW c
  apply eq_two hc hW1 hW2
  · rw [map_mul, hs1, restrictionHom_restrictionHom, restrictionHom_restrictionHom, ← hu₁]
  · rw [map_mul, hs2, restrictionHom_restrictionHom, restrictionHom_restrictionHom, ← hd₂, ← hc₂]
    simp only [u₂, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]

theorem lim_sup (A : IntegralModel₂ O K) {ν : TraitValuation O} {J : Type} (Δ : DegreeFunctions ν A J) (n : ℕ) (d : J → ℕ) (V : A.M.Opens)
    (hs : SmoothOfRelativeDimension n A.fG) (hm : IsLocalRing.maximalIdeal O ≠ ⊥)
    (smV : SmoothOfRelativeDimension n (V.ι ≫ A.f)) (memV : ∀ y : A.Pt, y.red.pt ∈ V ↔ ∀ j, Δ.deg j y = d j)
    (assV : ∀ a j (t : O), t ≠ 0 → ν.v t = d j →
      Associated (rsF (inf_le_left : Δ.U a ⊓ V ≤ _) (Δ.δ a j)) (A.cst _ t)) :
    Δ.Lim n d (V ⊔ genericFibreOpen A) where
  sm := smoothOfRelativeDimension_sup A.f n V (genericFibreOpen A) smV (smooth_genericFibreOpen A n hs)
  gen := by intro x hx; exact le_sup_right (a := V) (by simpa using hx)
  mem := by
    intro y
    rw [← memV y, TopologicalSpace.Opens.mem_sup]
    exact or_iff_left (red_not_gen A hm y)
  ass := by
    intro a j t ht hv
    have hc : Δ.U a ⊓ (V ⊔ genericFibreOpen A) ≤ (Δ.U a ⊓ V) ⊔ (Δ.U a ⊓ genericFibreOpen A) := inf_sup_left _ _ _ |>.le
    have key := assoc_sup (U := Δ.U a) inf_le_left inf_le_left inf_le_left hc
      (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right) (Δ.δ a j) (A.cst _ t)
      (by rw [show restrictionHom (inf_le_left : Δ.U a ⊓ V ≤ _) (A.cst _ t) = A.cst _ t from restrict_const₂ A _ t]; exact assV a j t ht hv)
      (isUnit_restrict_degreeFunction A Δ a j _ inf_le_left inf_le_right)
      (by rw [show restrictionHom (inf_le_left : Δ.U a ⊓ genericFibreOpen A ≤ _) (A.cst _ t) = A.cst _ t from restrict_const₂ A _ t]
          exact cst_unit A _ inf_le_right t ht)
    rw [show restrictionHom (inf_le_left : Δ.U a ⊓ (V ⊔ genericFibreOpen A) ≤ _) (A.cst _ t) = A.cst _ t from restrict_const₂ A _ t] at key
    exact key
end IwahoriModel.DegreeCellExistence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Classical
noncomputable section
namespace IwahoriModel.IntegralBaseValuation
open UnitarySimilitudeShimura DefiniteUnitaryGroup CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Matrix IwahoriModel.IwahoriLevelModel₂
variable {k : Fld} [NumberField k] [IsCMField k] {w : Pl k} {N : ℕ}
def dgMat (ϖ : Ew k w) (N j : ℕ) : Matrix (Fin N) (Fin N) (Ew k w) :=
  diagonal fun i => if i.val < j then ϖ⁻¹ else 1
theorem kerS_eq_Hf {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
    {C : AdConj k} (ψ : Spl B N w) (δ : UnitarySimilitudeGroupType B C) (j : ℕ) (ϖ : Ew k w)
    (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (hδ : cw ψ δ = dgMat ϖ N j) : kerS ψ δ = TorsionFlagSubgroup k w N j := by
  have hϖ0 : ϖ ≠ 0 := by rintro rfl; rw [map_zero] at hϖ; exact WithZero.exp_ne_zero hϖ.symm
  have hinv : Valued.v ϖ⁻¹ = WithZero.exp (1 : ℤ) := by rw [map_inv₀, hϖ, ← WithZero.exp_neg, neg_neg]
  ext x
  simp only [kerS, TorsionFlagSubgroup, Set.mem_ofPred_eq, hδ, dgMat]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun l => if l.val < j then ϖ⁻¹ * y l else 0, fun l => ⟨fun h => by simp [Nat.not_lt.2 h], ?_⟩, ?_⟩
    · dsimp only
      split_ifs
      · rw [map_mul, hinv]
        calc WithZero.exp (1 : ℤ) * Valued.v (y l) ≤ WithZero.exp 1 * 1 := by gcongr; exact hy l
          _ = _ := mul_one _
      · simp
    · rw [QuotientAddGroup.eq]
      intro l
      simp only [Pi.add_apply, Pi.neg_apply, mulVec_diagonal]
      split_ifs with h
      · simp
      · simpa using hy l
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun l => if l.val < j then ϖ * y l else 0, fun l => ?_, ?_⟩
    · dsimp only [IsIntegralVector₆]
      split_ifs
      · rw [map_mul, hϖ]
        calc WithZero.exp (-1 : ℤ) * Valued.v (y l) ≤ WithZero.exp (-1) * WithZero.exp 1 :=
              by gcongr; exact (hy l).2
          _ = 1 := by rw [← WithZero.exp_add]; simp
      · simp
    · congr 1
      funext l
      rw [mulVec_diagonal]
      split_ifs with h
      · rw [← mul_assoc, inv_mul_cancel₀ hϖ0, one_mul]
      · rw [one_mul, (hy l).1 (Nat.not_lt.1 h)]
section
variable {E₀ : Fld} {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [NeZero N]
  {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K KI : Subgroup (UnitarySimilitudeGroupType B C)} {ψ : Spl B N w}
  {M : Model T E₀ K ψ} [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb] {Z : ITower M} {v : Over k w}
theorem iwahoriBase_smallLevel_isLevel (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (b : IwahoriBase Z KI v) : IsOpenCompactConjugateInto K b.K' := by
  have hKI : KI ≤ K := fun a ha => ((hs.2.2.1 a).1 ha).1
  exact ⟨(T.small_isOpen_isCompact _ b.smK').1, (T.small_isOpen_isCompact _ b.smK').2, 1, fun a ha => by simpa using hKI (b.le ha)⟩
end
end IwahoriModel.IntegralBaseValuation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Classical
noncomputable section
namespace IwahoriModel.IntegralBaseValuation
open UnitarySimilitudeShimura DefiniteUnitaryGroup CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Matrix IwahoriModel.IwahoriLevelModel₂
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K KI : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w}
theorem localComponent_mul (a b : UnitarySimilitudeGroupType B C) : cw ψ (a * b) = cw ψ a * cw ψ b := by
  simp [UnitarySimilitudeShimura.cw, map_mul]
theorem localComponent_one : cw ψ (1 : UnitarySimilitudeGroupType B C) = 1 := by
  simp [UnitarySimilitudeShimura.cw]
theorem localComponent_inv_mul (a : UnitarySimilitudeGroupType B C) : cw ψ a⁻¹ * cw ψ a = 1 := by
  rw [← localComponent_mul, inv_mul_cancel, localComponent_one]
def diagonalUniformizerInverse (ϖ : Ew k w) (N j : ℕ) : Matrix (Fin N) (Fin N) (Ew k w) :=
  diagonal fun i => if i.val < j then ϖ else 1
theorem dgMat_mul_diagonalUniformizerInverse (ϖ : Ew k w) (h : ϖ ≠ 0) (j : ℕ) : dgMat ϖ N j * diagonalUniformizerInverse ϖ N j = 1 := by
  rw [dgMat, diagonalUniformizerInverse, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; split_ifs <;> simp [h]
theorem diagonalUniformizerInverse_mul_dgMat (ϖ : Ew k w) (h : ϖ ≠ 0) (j : ℕ) : diagonalUniformizerInverse ϖ N j * dgMat ϖ N j = 1 := by
  rw [dgMat, diagonalUniformizerInverse, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; split_ifs <;> simp [h]
theorem intMat_mul {n : ℕ} {a b : Matrix (Fin n) (Fin n) (Ew k w)} (ha : IsIntegralLocalMatrix₂ a) (hb : IsIntegralLocalMatrix₂ b) : IsIntegralLocalMatrix₂ (a * b) :=
  fun i j => by
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul]; exact mul_le_one' (ha i l) (hb l j)
theorem le_exp_neg_one {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h0 : x = 0
  · rw [h0]; exact zero_le'
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    exact WithZero.exp_le_exp.2 (by omega)
theorem cw_inv_eq_dgInv (ϖ : Ew k w) (h0 : ϖ ≠ 0) (j : ℕ) (δ : UnitarySimilitudeGroupType B C) (hδ : cw ψ δ = dgMat ϖ N j) :
    cw ψ δ⁻¹ = diagonalUniformizerInverse ϖ N j :=
  calc cw ψ δ⁻¹ = cw ψ δ⁻¹ * (cw ψ δ * diagonalUniformizerInverse ϖ N j) := by rw [hδ, dgMat_mul_diagonalUniformizerInverse ϖ h0, mul_one]
    _ = diagonalUniformizerInverse ϖ N j := by rw [← mul_assoc, localComponent_inv_mul, one_mul]
theorem conj_int (ϖ : Ew k w) (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (j : ℕ) (A : Matrix (Fin N) (Fin N) (Ew k w))
    (hA : IsIntegralLocalMatrix₂ A) (hl : ∀ i l : Fin N, l < i → Valued.v (A i l) < 1) : IsIntegralLocalMatrix₂ (diagonalUniformizerInverse ϖ N j * A * dgMat ϖ N j) := by
  have h0 : ϖ ≠ 0 := by rintro rfl; rw [map_zero] at hϖ; exact WithZero.exp_ne_zero hϖ.symm
  have hinv : Valued.v ϖ⁻¹ = WithZero.exp (1 : ℤ) := by rw [map_inv₀, hϖ, ← WithZero.exp_neg, neg_neg]
  have hle : Valued.v ϖ ≤ 1 := by rw [hϖ]; exact WithZero.exp_le_exp.2 (by norm_num)
  intro i l
  rw [diagonalUniformizerInverse, dgMat, mul_diagonal, diagonal_mul]
  split_ifs with h1 h2 h2
  · rw [mul_comm ϖ, mul_assoc, mul_inv_cancel₀ h0, mul_one]; exact hA i l
  · rw [mul_one, map_mul]; exact mul_le_one' hle (hA i l)
  · rw [one_mul, map_mul, hinv]
    have := le_exp_neg_one (hl i l (by rw [Fin.lt_def]; omega))
    calc Valued.v (A i l) * WithZero.exp 1 ≤ WithZero.exp (-1) * WithZero.exp 1 := by gcongr
      _ = 1 := by rw [← WithZero.exp_add]; simp
  · rw [one_mul, mul_one]; exact hA i l
theorem concentratedAt_mul_of_concentratedAt {a b : UnitarySimilitudeGroupType B C} (ha : AtW w a) (hb : AtW w b) : AtW w (a * b) := by
  obtain ⟨g, hg, e⟩ := ha
  obtain ⟨g', hg', e'⟩ := hb
  exact ⟨g * g', mul_mem hg hg', by simp [e, e']⟩
theorem concentratedAt_inv_of_concentratedAt {a : UnitarySimilitudeGroupType B C} (ha : AtW w a) : AtW w a⁻¹ := by
  obtain ⟨g, hg, e⟩ := ha
  exact ⟨g⁻¹, inv_mem hg, by simp [e]⟩
theorem conj_mem (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (ϖ : Ew k w) (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (j : ℕ)
    (δ : UnitarySimilitudeGroupType B C) (hw : AtW w δ) (hδ : cw ψ δ = dgMat ϖ N j) : ∀ a ∈ KI, δ⁻¹ * a * δ ∈ K := by
  have h0 : ϖ ≠ 0 := by rintro rfl; rw [map_zero] at hϖ; exact WithZero.exp_ne_zero hϖ.symm
  have hi := cw_inv_eq_dgInv ϖ h0 j δ hδ
  intro a ha
  have haK := ((hs.2.2.1 a).1 ha)
  have hbK := ((hs.2.2.1 a⁻¹).1 (KI.inv_mem ha))
  have hm : ∀ x y : UnitarySimilitudeGroupType B C, cw ψ (x * y) = cw ψ x * cw ψ y := localComponent_mul
  have hA : IsIntegralLocalMatrix₂ (diagonalUniformizerInverse ϖ N j * cw ψ a * dgMat ϖ N j) := conj_int ϖ hϖ j _ (hs.2.1.1 a haK.1) haK.2
  have hB : IsIntegralLocalMatrix₂ (diagonalUniformizerInverse ϖ N j * cw ψ a⁻¹ * dgMat ϖ N j) := conj_int ϖ hϖ j _ (hs.2.1.1 _ hbK.1) hbK.2
  have hc : a⁻¹ * (δ⁻¹ * a * δ) ∈ K := by
    refine hs.2.1.2.1 _ ?_ ?_ ?_
    · have := UnitaryShimuraModels.Tw.atPlace_conj₂ a δ⁻¹ (concentratedAt_inv_of_concentratedAt hw)
      rw [show a⁻¹ * (δ⁻¹ * a * δ) = (a⁻¹ * δ⁻¹ * a) * δ by group]
      exact concentratedAt_mul_of_concentratedAt this hw
    · rw [hm, hm, hm, hi, hδ]
      exact intMat_mul (hs.2.1.1 _ hbK.1) hA
    · rw [show (a⁻¹ * (δ⁻¹ * a * δ))⁻¹ = (δ⁻¹ * a⁻¹ * δ) * a by group, hm, hm, hm, hi, hδ]
      exact intMat_mul hB (hs.2.1.1 a haK.1)
  rw [show δ⁻¹ * a * δ = a * (a⁻¹ * (δ⁻¹ * a * δ)) by group]
  exact K.mul_mem haK.1 hc
theorem exists_diag_element_conj_mem (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (ϖ : Ew k w) (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (j : ℕ) :
    ∃ δ : UnitarySimilitudeGroupType B C, cw ψ δ = dgMat ϖ N j ∧ IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) ∧ ∀ a ∈ KI, δ⁻¹ * a * δ ∈ K := by
  have h0 : ϖ ≠ 0 := by rintro rfl; rw [map_zero] at hϖ; exact WithZero.exp_ne_zero hϖ.symm
  let Y : GL (Fin N) (Ew k w) := ⟨dgMat ϖ N j, diagonalUniformizerInverse ϖ N j, dgMat_mul_diagonalUniformizerInverse ϖ h0 j, diagonalUniformizerInverse_mul_dgMat ϖ h0 j⟩
  obtain ⟨δ, hw, hδ⟩ := hs.2.2.2.2 Y
  refine ⟨δ, hδ, ?_, conj_mem hs ϖ hϖ j δ hw hδ⟩
  have hi : cw ψ δ⁻¹ = diagonalUniformizerInverse ϖ N j := by
    calc cw ψ δ⁻¹ = cw ψ δ⁻¹ * (cw ψ δ * diagonalUniformizerInverse ϖ N j) := by rw [hδ, dgMat_mul_diagonalUniformizerInverse ϖ h0, mul_one]
      _ = diagonalUniformizerInverse ϖ N j := by rw [← mul_assoc, localComponent_inv_mul, one_mul]
  intro a b
  rw [hi, diagonalUniformizerInverse, diagonal_apply]
  split_ifs
  · rw [hϖ]; exact WithZero.exp_le_exp.2 (by norm_num)
  · simp
  · simp
end IwahoriModel.IntegralBaseValuation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
open scoped Classical TensorProduct
noncomputable section
namespace IwahoriModel.IwahoriDoubleCosetMatrices
open UnitarySimilitudeShimura
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k} {w : Pl k}

theorem fd_of_spl (ψ : Spl B N w) : FiniteDimensional k B := by
  have h1 : Module.rank (Ew k w) (LocalAlgebraAt B w) < Cardinal.aleph0 := by
    rw [ψ.toLinearEquiv.rank_eq]; exact Module.rank_lt_aleph0_iff.2 inferInstance
  rw [Module.rank_baseChange] at h1
  exact Module.rank_lt_aleph0_iff.1 (Cardinal.lift_lt_aleph0.1 h1)

theorem mul_comm_of_concentratedAt_of_localComponent_eq_one (ψ : Spl B N w) {a m : UnitarySimilitudeGroupType B C} (ha : AtW w a) (hm : cw ψ m = 1) : a * m = m * a := by
  haveI := fd_of_spl ψ
  have hmw : DefiniteUnitaryGroup.pr B w (m.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := ψ.injective (by rw [map_one]; exact hm)
  obtain ⟨g, hg, e⟩ := ha
  have hag : (a.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = g.1.1 := by rw [← e]
  obtain ⟨ν, hν⟩ := m.2
  apply Subtype.ext; apply Units.ext
  show (a.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (m.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = (m.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (a.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val
  apply DefiniteUnitaryGroup.ext_localComponent₂; intro u
  rw [map_mul, map_mul]
  by_cases hu : u = w
  · subst hu; rw [hmw, mul_one, one_mul]
  by_cases hu' : u = conjPlace k w
  · have h1 : DefiniteUnitaryGroup.pr B u (m.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = DefiniteUnitaryGroup.pr B u ((((ν : RationalFiniteAdeles k) : Ad k)) ⊗ₜ[k] (1 : B)) := by
      have := congrArg (DefiniteUnitaryGroup.pr B u) hν
      rw [map_mul, map_mul, DefiniteUnitaryGroup.pr_dagger_eq_localDagger C hu'.symm, hmw, DefiniteUnitaryGroup.localDagger_one, one_mul, ← Algebra.TensorProduct.one_def,
        map_one, one_mul] at this
      exact this
    rw [h1, ← map_mul, ← map_mul, cen]
  · rw [hag, (DefiniteUnitaryGroup.mem_localUnitarySubgroup_iff₂ C).1 hg u hu hu', one_mul, mul_one]

theorem mul_concentratedAt {a b : UnitarySimilitudeGroupType B C} (ha : AtW w a) (hb : AtW w b) : AtW w (a * b) := by
  obtain ⟨g, hg, e⟩ := ha; obtain ⟨g', hg', e'⟩ := hb
  exact ⟨g * g', mul_mem hg hg', by rw [Subgroup.coe_mul, e, e']; rfl⟩

theorem inv_concentratedAt {a : UnitarySimilitudeGroupType B C} (ha : AtW w a) : AtW w a⁻¹ := by
  obtain ⟨g, hg, e⟩ := ha
  exact ⟨g⁻¹, inv_mem hg, by rw [Subgroup.coe_inv, e]; rfl⟩

section
variable {E₀ : Fld} {K KI : Subgroup (UnitarySimilitudeGroupType B C)} (ψ : Spl B N w) (hK : GoodAt E₀ K ψ) (hI : IwahoriModel.IwahoriLevelModel₂.IsIwahoriSubgroup K KI ψ)
  (hC : IwahoriModel.IwahoriLevelModel₂.LocalComponentSurjective C ψ)

def IwahoriSubgroupImage (KI : Subgroup (UnitarySimilitudeGroupType B C)) : Subgroup (GLw w N) := KI.map (cwG ψ)

include hK hI in
theorem isIwahoriElement_localComponentGL {m : UnitarySimilitudeGroupType B C} (hm : m ∈ KI) : IsIwahoriElementGL (cwG ψ m) := by
  obtain ⟨hmK, hl⟩ := (hI m).1 hm
  refine ⟨fun x y => hK.1 m hmK x y, fun x y => ?_, fun x y h => hl x y h⟩
  rw [← map_inv]; exact hK.1 _ ((hI _).1 (inv_mem hm)).1 x y

include hK hI in
theorem mem_iwahori_of_concentratedAt {x : UnitarySimilitudeGroupType B C} (hx : AtW w x) (h : IsIwahoriElementGL (cwG ψ x)) : x ∈ KI :=
  (hI x).2 ⟨hK.2.1 x hx h.1 (by intro i j; have := h.2.1 i j; rwa [← map_inv] at this), h.2.2⟩

include hK hI hC in
theorem mem_HI (Y : GLw w N) : Y ∈ IwahoriSubgroupImage ψ KI ↔ IsIwahoriElementGL Y := by
  constructor
  · rintro ⟨m, hm, rfl⟩; exact isIwahoriElement_localComponentGL ψ hK hI hm
  · intro h
    obtain ⟨δ, hδ, e⟩ := hC Y
    have e' : cwG ψ δ = Y := Units.ext e
    exact ⟨δ, mem_iwahori_of_concentratedAt ψ hK hI hδ (e' ▸ h), e'⟩

def iota (Y : GLw w N) : UnitarySimilitudeGroupType B C := Classical.choose (hC Y)
theorem concentratedAt_iota (Y : GLw w N) : AtW w (iota ψ hC Y) := (Classical.choose_spec (hC Y)).1
theorem localComponentGL_iota (Y : GLw w N) : cwG ψ (iota ψ hC Y) = Y := Units.ext (Classical.choose_spec (hC Y)).2

include hK hI hC in
theorem iota_mem {Y : GLw w N} (hY : Y ∈ IwahoriSubgroupImage ψ KI) : iota ψ hC Y ∈ KI :=
  mem_iwahori_of_concentratedAt ψ hK hI (concentratedAt_iota ψ hC Y) (by rw [localComponentGL_iota]; exact (mem_HI ψ hK hI hC Y).1 hY)

include hK hI hC in
theorem exists_eq_mul_of_localComponentGL_eq {x y : UnitarySimilitudeGroupType B C} (hx : AtW w x) (hy : AtW w y) (e : cwG ψ x = cwG ψ y) : ∃ r ∈ KI, x = y * r :=
  ⟨y⁻¹ * x, mem_iwahori_of_concentratedAt ψ hK hI (mul_concentratedAt (inv_concentratedAt hy) hx)
    (by rw [map_mul, map_inv, e, inv_mul_cancel]; exact (mem_HI ψ hK hI hC 1).1 (one_mem _)), by group⟩

include hK hI hC in
theorem exists_eq_iota_mul_of_mem_iwahori {m : UnitarySimilitudeGroupType B C} (hm : m ∈ KI) : ∃ r ∈ KI, cw ψ r = 1 ∧ m = iota ψ hC (cwG ψ m) * r := by
  have hi := iota_mem ψ hK hI hC (Y := cwG ψ m) ⟨m, hm, rfl⟩
  refine ⟨(iota ψ hC (cwG ψ m))⁻¹ * m, mul_mem (inv_mem hi) hm, ?_, by group⟩
  change (cwG ψ ((iota ψ hC (cwG ψ m))⁻¹ * m)).val = 1
  rw [map_mul, map_inv, localComponentGL_iota, inv_mul_cancel, Units.val_one]
end

theorem mem_iwahoriSet_iff (g : GLw w N) : g ∈ EichlerShimuraIwahori.V.IwahoriSet w N ↔ IsIwahoriElementGL g :=
  ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem mem_iwahoriDoubleCoset_iff₂ (j : ℕ) (g : GLw w N) : g ∈ EichlerShimuraIwahori.V.IwahoriDoubleCoset₂ w N j ↔ g ∈ IwahoriDiagonalDoubleCoset j :=
  ⟨fun ⟨a, ha, b, hb, r⟩ => ⟨a, (mem_iwahoriSet_iff a).1 ha, b, (mem_iwahoriSet_iff b).1 hb, r⟩,
    fun ⟨a, ha, b, hb, r⟩ => ⟨a, (mem_iwahoriSet_iff a).2 ha, b, (mem_iwahoriSet_iff b).2 hb, r⟩⟩
end IwahoriModel.IwahoriDoubleCosetMatrices
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
namespace IwahoriModel.FrobeniusReducedCount
open UnitarySimilitudeShimura
open scoped Pointwise
variable {k : Fld} [NumberField k] {w : Pl k}

theorem toQ_alg (v : Over k w) (x : Zb) : ClosureValuationRing.toQ v.P (algebraMap Zb (ClosureValuationRing v.P) x) = (x : Qb) := by
  unfold ClosureValuationRing.toQ; exact IsLocalization.lift_eq _ _

theorem dec_mem (v : Over k w) (g : G) (hg : g ∈ AutomorphyLiftingStatement.loc k v.P) (x : Zb) : g • x ∈ v.P ↔ x ∈ v.P := by
  have h : g • v.P = v.P := MulAction.mem_stabilizer_iff.1 hg.1
  conv_lhs => rw [← h]
  exact Ideal.smul_mem_pointwise_smul_iff

theorem frob_cong (v : Over k w) (σ : ClosureValuationRing v.P ≃+* ClosureValuationRing v.P) (g : G) (hg : g ∈ AutomorphyLiftingStatement.loc k v.P)
    (hf : IsFrob k v.P g⁻¹) (hσ : ∀ a, ClosureValuationRing.toQ v.P (σ a) = g (ClosureValuationRing.toQ v.P a)) (a : ClosureValuationRing v.P) :
    σ a ^ qw w - a ∈ IsLocalRing.maximalIdeal (ClosureValuationRing v.P) := by
  have hP : v.P.IsPrime := v.max.isPrime
  have hq : Nat.card (𝓞 k ⧸ v.P.under (𝓞 k)) = qw w := by
    unfold qw; rw [Ideal.under_def, ← v.ov]
  have fr' : ∀ x : Zb, x - (g • x) ^ qw w ∈ v.P := fun x => by
    have := hf.2 (g • x); rw [hq, inv_smul_smul] at this; exact this
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective v.P.primeCompl a
  obtain ⟨⟨y, t⟩, hb⟩ := IsLocalization.mk'_surjective v.P.primeCompl (σ (IsLocalization.mk' _ x s))
  simp only at hb
  have e1 : algebraMap Zb (ClosureValuationRing v.P) t * σ (IsLocalization.mk' _ x s) = algebraMap Zb (ClosureValuationRing v.P) y := by
    rw [← hb]; exact IsLocalization.mk'_spec' _ _ _
  have e2 : algebraMap Zb (ClosureValuationRing v.P) s * IsLocalization.mk' (ClosureValuationRing v.P) x s = algebraMap Zb (ClosureValuationRing v.P) x :=
    IsLocalization.mk'_spec' _ _ _
  have key : y * g • (s : Zb) = t * g • x := by
    apply RingOfIntegers.coe_injective
    have q1 := congrArg (ClosureValuationRing.toQ v.P) e1
    have q2 := congrArg (ClosureValuationRing.toQ v.P) e2
    simp only [map_mul, toQ_alg, hσ] at q1 q2
    have q3 := congrArg g q2
    simp only [map_mul] at q3
    change (y : Qb) * g ((s : Zb) : Qb) = ((t : Zb) : Qb) * g (x : Qb)
    rw [← q1, ← q3]; ring
  have hs : (s : Zb) ∉ v.P := s.2
  have ht : (t : Zb) ∉ v.P := t.2
  have mem : y ^ qw w * s - x * t ^ qw w ∈ v.P := by
    have h1 : (g • (s : Zb)) ^ qw w * (y ^ qw w * s - x * t ^ qw w) =
        t ^ qw w * (s * ((g • x) ^ qw w - x) - x * ((g • (s : Zb)) ^ qw w - s)) := by
      have h2 : (y * g • (s : Zb)) ^ qw w = (t * g • x) ^ qw w := by rw [key]
      linear_combination (s : Zb) * h2
    have h3 : (g • (s : Zb)) ^ qw w * (y ^ qw w * s - x * t ^ qw w) ∈ v.P := by
      rw [h1]
      refine Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ?_))
      · simpa using v.P.neg_mem (fr' x)
      · simpa using v.P.neg_mem (fr' s)
    rcases hP.mem_or_mem h3 with h | h
    · exact absurd ((dec_mem v g hg _).1 (hP.mem_of_pow_mem _ h)) hs
    · exact h
  have hu : IsUnit (algebraMap Zb (ClosureValuationRing v.P) (t ^ qw w * s)) :=
    IsLocalization.map_units (ClosureValuationRing v.P) (⟨t ^ qw w * s, v.P.primeCompl.mul_mem (v.P.primeCompl.pow_mem t.2 _) s.2⟩ :
      v.P.primeCompl)
  rw [← Ideal.unit_mul_mem_iff_mem _ hu]
  have e3 : algebraMap Zb (ClosureValuationRing v.P) (t ^ qw w * s) * (σ (IsLocalization.mk' _ x s) ^ qw w - IsLocalization.mk' _ x s) =
      algebraMap Zb (ClosureValuationRing v.P) (y ^ qw w * s - x * t ^ qw w) := by
    simp only [map_mul, map_pow, map_sub]
    rw [← e1, ← e2]; ring
  rw [e3, IsLocalization.AtPrime.to_map_mem_maximal_iff (ClosureValuationRing v.P) v.P]
  exact mem

theorem exists_prime_pow_eq_residueCard (v : Over k w) : ∃ p r : ℕ, p.Prime ∧ ((p : ClosureValuationRing v.P) ∈ IsLocalRing.maximalIdeal (ClosureValuationRing v.P)) ∧
    p ^ r = qw w := by
  have hP : v.P.IsPrime := v.max.isPrime
  have : w.asIdeal.IsMaximal := w.isMaximal
  let := Ideal.Quotient.field w.asIdeal
  let : Fintype (𝓞 k ⧸ w.asIdeal) := Fintype.ofFinite _
  obtain ⟨p, hc, n, hp, hn⟩ := FiniteField.card' (𝓞 k ⧸ w.asIdeal)
  refine ⟨p, n, hp, ?_, ?_⟩
  · have h0 : ((p : 𝓞 k) : 𝓞 k ⧸ w.asIdeal) = 0 := by
      rw [map_natCast]; exact CharP.cast_eq_zero _ p
    have h1 : (p : 𝓞 k) ∈ w.asIdeal := Ideal.Quotient.eq_zero_iff_mem.1 h0
    rw [v.ov, Ideal.mem_comap, map_natCast] at h1
    rw [← map_natCast (algebraMap Zb (ClosureValuationRing v.P)), IsLocalization.AtPrime.to_map_mem_maximal_iff (ClosureValuationRing v.P) v.P]
    exact h1
  · unfold qw; rw [Nat.card_eq_fintype_card, hn]
end IwahoriModel.FrobeniusReducedCount
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
open scoped Classical TensorProduct
noncomputable section
namespace IwahoriModel.IwahoriDoubleCosetMatrices
open UnitarySimilitudeShimura

theorem mul_central_mul_comm {G : Type*} [Group G] {z : G} (hz : ∀ h, z * h = h * z) (x y : G) : x * z * y = x * y * z := by
  rw [mul_assoc, hz y, ← mul_assoc]

def doubleCosetSet {G : Type*} [Group G] (H : Subgroup G) (s : G) : Set G := {x | ∃ h₁ ∈ H, ∃ h₂ ∈ H, x = h₁ * s * h₂}

theorem biInvariant_doubleCosetSet {G : Type*} [Group G] (H : Subgroup G) (s : G) : BiInv H (doubleCosetSet H s) := by
  intro x h hh
  constructor
  · constructor
    · rintro ⟨h₁, h1m, h₂, h2m, e⟩
      exact ⟨h⁻¹ * h₁, mul_mem (inv_mem hh) h1m, h₂, h2m, by rw [show x = h⁻¹ * (h * x) by group, e]; group⟩
    · rintro ⟨h₁, h1m, h₂, h2m, rfl⟩
      exact ⟨h * h₁, mul_mem hh h1m, h₂, h2m, by group⟩
  · constructor
    · rintro ⟨h₁, h1m, h₂, h2m, e⟩
      exact ⟨h₁, h1m, h₂ * h⁻¹, mul_mem h2m (inv_mem hh), by rw [show x = x * h * h⁻¹ by group, e]; group⟩
    · rintro ⟨h₁, h1m, h₂, h2m, rfl⟩
      exact ⟨h₁, h1m, h₂ * h, mul_mem h2m hh, by group⟩

variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k} {w : Pl k}
variable {E₀ : Fld} {K KI : Subgroup (UnitarySimilitudeGroupType B C)} (ψ : Spl B N w) (hK : GoodAt E₀ K ψ) (hI : IwahoriModel.IwahoriLevelModel₂.IsIwahoriSubgroup K KI ψ)
  (hC : IwahoriModel.IwahoriLevelModel₂.LocalComponentSurjective C ψ) (ϖ : Ew k w) (hv : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (hϖ : ϖ ≠ 0)

include hK hI hv in
theorem mul_mem_doubleCosetSet_cocharacter_mul (j j' : ℕ) {z z' : UnitarySimilitudeGroupType B C} (hz : ∀ h, z * h = h * z) (hz' : ∀ h, z' * h = h * z') {m : UnitarySimilitudeGroupType B C}
    (hm : m ∈ KI) : (iota ψ hC (cocharacterGL ϖ hϖ j) * z) * m * (iota ψ hC (cocharacterGL ϖ hϖ j') * z') ∈
      doubleCosetSet KI ((iota ψ hC (cocharacterGL ϖ hϖ j) * z) * (iota ψ hC (cocharacterGL ϖ hϖ j') * z')) := by
  obtain ⟨r, hr, hr1, hm'⟩ := exists_eq_iota_mul_of_mem_iwahori ψ hK hI hC hm
  set L := iota ψ hC (cocharacterGL ϖ hϖ j)
  set L' := iota ψ hC (cocharacterGL ϖ hϖ j')
  set Y := iota ψ hC (cwG ψ m)
  obtain ⟨a, ha, b, hb, e⟩ := pos_mem (IwahoriSubgroupImage ψ KI) (mem_HI ψ hK hI hC) ϖ hv hϖ j j' (cwG ψ m) ⟨m, hm, rfl⟩
  have hL := concentratedAt_iota ψ hC (cocharacterGL ϖ hϖ j)
  have hL' := concentratedAt_iota ψ hC (cocharacterGL ϖ hϖ j')
  obtain ⟨r', hr', e2⟩ := exists_eq_mul_of_localComponentGL_eq ψ hK hI hC (x := L * Y * L') (y := iota ψ hC a * L * L' * iota ψ hC b)
    (mul_concentratedAt (mul_concentratedAt hL (concentratedAt_iota ψ hC _)) hL')
    (mul_concentratedAt (mul_concentratedAt (mul_concentratedAt (concentratedAt_iota ψ hC _) hL) hL') (concentratedAt_iota ψ hC _))
    (by simp only [L, L', Y, map_mul, localComponentGL_iota]; rw [e]; simp only [mul_assoc])
  have hrc : r * L' = L' * r := (mul_comm_of_concentratedAt_of_localComponent_eq_one ψ hL' hr1).symm
  have hzz : ∀ h, z' * z * h = h * (z' * z) := fun h => by rw [mul_assoc, hz, ← mul_assoc, hz', mul_assoc]
  refine ⟨iota ψ hC a, iota_mem ψ hK hI hC ha, iota ψ hC b * r' * r,
    mul_mem (mul_mem (iota_mem ψ hK hI hC hb) hr') hr, ?_⟩
  have lhs : L * z * m * (L' * z') = L * Y * L' * r * (z' * z) := by
    rw [hm', mul_central_mul_comm hz L (Y * r), mul_central_mul_comm hz (L * (Y * r)) (L' * z'), ← mul_assoc (L * (Y * r)) L' z',
      ← mul_assoc L Y r, mul_assoc (L * Y) r L', hrc, ← mul_assoc]
    simp only [mul_assoc]
  have rhs : iota ψ hC a * (L * z * (L' * z')) * (iota ψ hC b * r' * r) =
      iota ψ hC a * (L * L') * (iota ψ hC b * r' * r) * (z' * z) := by
    rw [mul_central_mul_comm hz L (L' * z'), ← mul_assoc L L' z', mul_assoc (L * L') z' z, ← mul_assoc (iota ψ hC a) (L * L'),
      mul_central_mul_comm hzz]
  rw [lhs, rhs, e2]; group
end IwahoriModel.IwahoriDoubleCosetMatrices
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
open scoped Classical TensorProduct
noncomputable section
namespace IwahoriModel.IwahoriDoubleCosetMatrices
open UnitarySimilitudeShimura
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k} {w : Pl k}
variable {E₀ : Fld} {K KI : Subgroup (UnitarySimilitudeGroupType B C)} (ψ : Spl B N w) (hK : GoodAt E₀ K ψ) (hI : IwahoriModel.IwahoriLevelModel₂.IsIwahoriSubgroup K KI ψ)
  (hC : IwahoriModel.IwahoriLevelModel₂.LocalComponentSurjective C ψ) (ϖ : Ew k w) (hv : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (hϖ : ϖ ≠ 0)

include hK hI hv in
theorem lift_indicator_eq_ite_mem_doubleCosetSet (j : ℕ) (x : UnitarySimilitudeGroupType B C) : upW KI ψ ((EichlerShimuraIwahori.V.IwahoriDoubleCoset₂ w N j).indicator 1) x =
    if x ∈ doubleCosetSet KI (iota ψ hC (cocharacterGL ϖ hϖ j)) then 1 else 0 := by
  have hIwD : ∀ Y, Y ∈ EichlerShimuraIwahori.V.IwahoriDoubleCoset₂ w N j ↔ ∃ h₁ ∈ IwahoriSubgroupImage ψ KI, ∃ h₂ ∈ IwahoriSubgroupImage ψ KI, Y = h₁ * cocharacterGL ϖ hϖ j * h₂ := fun Y =>
    (mem_iwahoriDoubleCoset_iff₂ j Y).trans (mem_iwahoriDiagonalDoubleCoset_iff (IwahoriSubgroupImage ψ KI) (mem_HI ψ hK hI hC) ϖ hv hϖ j Y)
  set L := iota ψ hC (cocharacterGL ϖ hϖ j) with hLdef
  have hL := concentratedAt_iota ψ hC (cocharacterGL ϖ hϖ j)
  unfold upW
  by_cases hx : x ∈ doubleCosetSet KI L
  · rw [if_pos hx]
    obtain ⟨k₁, hk1, k₂, hk2, rfl⟩ := hx
    obtain ⟨r₁, hr1, hr1w, e1⟩ := exists_eq_iota_mul_of_mem_iwahori ψ hK hI hC hk1
    set Y₁ := iota ψ hC (cwG ψ k₁)
    have hrc : r₁ * L = L * r₁ := (mul_comm_of_concentratedAt_of_localComponent_eq_one ψ hL hr1w).symm
    have hcond : ∃ a, AtW w a ∧ a⁻¹ * (k₁ * L * k₂) ∈ KI := by
      refine ⟨Y₁ * L, mul_concentratedAt (concentratedAt_iota ψ hC _) hL, ?_⟩
      have : (Y₁ * L)⁻¹ * (k₁ * L * k₂) = r₁ * k₂ := by
        rw [e1, mul_assoc Y₁ r₁ L, hrc]; group
      rw [this]; exact mul_mem hr1 hk2
    rw [if_pos hcond, Set.indicator_of_mem, Pi.one_apply]
    rw [hIwD]
    exact ⟨cwG ψ k₁, ⟨k₁, hk1, rfl⟩, cwG ψ k₂, ⟨k₂, hk2, rfl⟩, by rw [map_mul, map_mul, hLdef, localComponentGL_iota]⟩
  · rw [if_neg hx]
    split_ifs with h
    · obtain ⟨a, ha, hm⟩ := h
      refine Set.indicator_of_notMem (fun hY => hx ?_) _
      obtain ⟨h₁, hh1, h₂, hh2, e⟩ := (hIwD _).1 hY
      have hh2' : h₂ * (cwG ψ (a⁻¹ * x))⁻¹ ∈ IwahoriSubgroupImage ψ KI := mul_mem hh2 (inv_mem ⟨_, hm, rfl⟩)
      obtain ⟨r, hr, e2⟩ := exists_eq_mul_of_localComponentGL_eq ψ hK hI hC (x := a) (y := iota ψ hC h₁ * L * iota ψ hC (h₂ * (cwG ψ (a⁻¹ * x))⁻¹))
        ha (mul_concentratedAt (mul_concentratedAt (concentratedAt_iota ψ hC _) hL) (concentratedAt_iota ψ hC _)) (by
          have : cwG ψ a = cwG ψ x * (cwG ψ (a⁻¹ * x))⁻¹ := by rw [map_mul, map_inv]; group
          rw [this, e]; simp only [map_mul, hLdef, localComponentGL_iota, mul_assoc])
      refine ⟨iota ψ hC h₁, iota_mem ψ hK hI hC hh1, iota ψ hC (h₂ * (cwG ψ (a⁻¹ * x))⁻¹) * r * (a⁻¹ * x),
        mul_mem (mul_mem (iota_mem ψ hK hI hC hh2') hr) hm, ?_⟩
      have hxm : x = a * (a⁻¹ * x) := by group
      nth_rewrite 1 [hxm]; nth_rewrite 1 [e2]; simp only [mul_assoc]
    · rfl

theorem mul_inv_mem_doubleCosetSet_iff_of_central {G : Type*} [Group G] (H : Subgroup G) {z : G} (hz : ∀ h, z * h = h * z) (s x : G) :
    x * z⁻¹ ∈ doubleCosetSet H s ↔ x ∈ doubleCosetSet H (s * z) := by
  have hz' : ∀ h, z⁻¹ * h = h * z⁻¹ := fun h => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hz, mul_assoc, mul_inv_cancel, mul_one]
  constructor
  · rintro ⟨h₁, h1m, h₂, h2m, e⟩
    exact ⟨h₁, h1m, h₂, h2m, by rw [show x = x * z⁻¹ * z by group, e, ← mul_assoc h₁ s z, mul_central_mul_comm hz (h₁ * s) h₂]⟩
  · rintro ⟨h₁, h1m, h₂, h2m, rfl⟩
    exact ⟨h₁, h1m, h₂, h2m, by rw [← mul_assoc h₁ s z, mul_central_mul_comm hz (h₁ * s) h₂]; group⟩

include hK hI hv in
theorem uf_eq_indicator_doubleCoset (c : UnitarySimilitudeGroupType B C) (hc : ∀ h, c * h = h * c) (j : ℕ) (b : Bool) (x : UnitarySimilitudeGroupType B C) :
    EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c j b x = if x ∈ doubleCosetSet KI (iota ψ hC (cocharacterGL ϖ hϖ j) * c ^ (if b then 1 else 0)) then 1 else 0 := by
  have hz : ∀ h, c ^ (if b then 1 else 0) * h = h * c ^ (if b then 1 else 0) := fun h => ((Commute.pow_left (hc h) _))
  unfold EichlerShimuraIwahori.V.IwahoriHeckeFunction
  rw [lift_indicator_eq_ite_mem_doubleCosetSet ψ hK hI hC ϖ hv hϖ j, ← mul_inv_mem_doubleCosetSet_iff_of_central KI hz]
end IwahoriModel.IwahoriDoubleCosetMatrices
end
end
