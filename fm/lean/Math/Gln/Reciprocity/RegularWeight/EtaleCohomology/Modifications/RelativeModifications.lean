import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.HenselianLifting
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.Localisation
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.FieldExtensionLimit
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.Existence
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianBounds
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.ConstantSheaf
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ModificationOverBasic
open IntegralModel₂ MiddleDegreeVanishing
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem isOpenImmersion_genericIncl (A : IntegralModel₂ O K) : IsOpenImmersion A.g := by
  have := (inferInstance : Trait O K).op
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) A.sq.flip inferInstance

theorem d_eq {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ) : o.d ≫ μ.d = μ'.d := by
  have := isOpenImmersion_genericIncl A
  rw [← cancel_mono A.g, Category.assoc, μ.w, ← Category.assoc, o.wd, Category.assoc, o.w, μ'.w]

theorem d_iso {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ) : IsIso o.d := by
  have e : o.d = μ'.d ≫ inv μ.d := by rw [← d_eq o]; simp
  rw [e]; infer_instance

theorem r_proper {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ) : IsProper o.r := by
  haveI : IsProper (o.r ≫ μ.a) := by rw [o.w]; infer_instance
  exact IsProper.of_comp o.r μ.a

theorem over_comp_structureMap {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ) : o.r ≫ μ.B.f = μ'.B.f := by
  rw [← μ.ov, ← Category.assoc, o.w, μ'.ov]

def relativeModification {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ) : ModelModification Λ μ.B where
  B := μ'.B
  a := o.r
  ov := over_comp_structureMap o
  pr := r_proper o
  pbc := o.pbc
  d := o.d
  w := o.wd
  iso := d_iso o

theorem appLE_app {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (U V W e₁ e₂ e₃)
    (s : Γ(Z, U)) : f.appLE V W e₂ (g.appLE U V e₁ s) = fg.appLE U W e₃ s := by
  subst h
  rw [← Scheme.Hom.appLE_comp_appLE f g U V W e₁ e₂]; rfl

theorem red_map {A B : IntegralModel₂ O K} (y : A.Pt) (a : A.M ⟶ B.M) (h : a ≫ B.f = A.f) :
    (y.map a h).red.pt = a y.red.pt := rfl

theorem map_map {A B C : IntegralModel₂ O K} (y : A.Pt) (a : A.M ⟶ B.M) (h : a ≫ B.f = A.f) (b : B.M ⟶ C.M)
    (h' : b ≫ C.f = B.f) (ab : A.M ⟶ C.M) (h'' : ab ≫ C.f = A.f) (e : a ≫ b = ab) :
    (y.map a h).map b h' = y.map ab h'' := Subtype.ext (by simp [Pt.map, ← e])

theorem cut_pull {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ) {ν : TraitValuation O} {J : Type} (Δ : DegreeFunctions ν A J)
    (j : J) (r : ℚ) (hc : μ.Cut Δ j r) : μ'.Cut Δ j r := by
  intro x
  obtain ⟨V, a, h, t, hx, ht, hv, hd⟩ := hc (o.r x)
  have h' : o.r ⁻¹ᵁ V ≤ μ'.a ⁻¹ᵁ Δ.U a := by
    intro y hy
    have := h hy
    rw [← o.w]
    simpa [Scheme.Hom.comp_apply] using this
  refine ⟨o.r ⁻¹ᵁ V, a, h', t, hx, ht, hv, ?_⟩
  have e₁ : o.r.appLE V (o.r ⁻¹ᵁ V) le_rfl (μ.a.appLE (Δ.U a) V h (Δ.δ a j)) =
      μ'.a.appLE (Δ.U a) (o.r ⁻¹ᵁ V) h' (Δ.δ a j) := appLE_app _ _ _ o.w _ _ _ _ _ _ _
  have e₂ : o.r.appLE V (o.r ⁻¹ᵁ V) le_rfl (μ.B.cst V t) = μ'.B.cst (o.r ⁻¹ᵁ V) t :=
    appLE_app _ _ _ (over_comp_structureMap o) _ _ _ _ _ _ _
  rcases hd with hd | hd
  · left; rw [← e₁, ← e₂]; exact map_dvd (o.r.appLE V (o.r ⁻¹ᵁ V) le_rfl).hom hd
  · right; rw [← e₁, ← e₂]; exact map_dvd (o.r.appLE V (o.r ⁻¹ᵁ V) le_rfl).hom hd

theorem rep_pull {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ) (hsp : o.r ⁻¹' μ.B.sp = μ'.B.sp)
    (T : Set μ.B.M) (S : Set A.Pt) (h : μ.Rep T S) : μ'.Rep (o.r ⁻¹' T) S := by
  obtain ⟨hc, hs, hm⟩ := h
  refine ⟨hc.preimage o.r.continuous, fun x hx => hsp ▸ hs hx, fun y => ?_⟩
  have := hm (y.map o.r (over_comp_structureMap o))
  rw [red_map, map_map _ _ _ _ _ _ μ'.ov o.w] at this
  exact this

theorem rep_sub {A : IntegralModel₂ O K}
    (hlc : ∀ (T : Set A.M), IsLocallyClosed T → T ⊆ A.sp → T.Nonempty → ∃ y : A.Pt, y.red.pt ∈ T)
    {T T' : Set A.M} (hT : IsClosed T) (hT' : IsClosed T') (hs : T ⊆ A.sp)
    (hm : ∀ y : A.Pt, y.red.pt ∈ T → y.red.pt ∈ T') : T ⊆ T' := by
  by_contra hne
  rw [Set.not_subset] at hne
  obtain ⟨x, hx, hx'⟩ := hne
  obtain ⟨y, hy⟩ := hlc (T ∩ T'ᶜ) (hT.isLocallyClosed.inter hT'.isOpen_compl.isLocallyClosed)
    (fun z hz => hs hz.1) ⟨x, hx, hx'⟩
  exact hy.2 (hm y hy.1)

theorem rep_uniq {A : IntegralModel₂ O K} (μ : ModelModification Λ A)
    (hlc : ∀ (T : Set μ.B.M), IsLocallyClosed T → T ⊆ μ.B.sp → T.Nonempty → ∃ y : μ.B.Pt, y.red.pt ∈ T)
    (T T' : Set μ.B.M) (S : Set A.Pt) (h : μ.Rep T S) (h' : μ.Rep T' S) : T = T' :=
  subset_antisymm (rep_sub hlc h.1 h'.1 h.2.1 fun y hy => (h'.2.2 y).2 ((h.2.2 y).1 hy))
    (rep_sub hlc h'.1 h.1 h'.2.1 fun y hy => (h.2.2 y).2 ((h'.2.2 y).1 hy))

theorem refl_fine (A : IntegralModel₂ O K) {ν : TraitValuation O} {J : Type} (Δ : DegreeFunctions ν A J) : (ModelModification.refl Λ A).Fine Δ := by
  intro n d Y _
  show IsIso (𝟙 A.M ∣_ Y)
  infer_instance

end ModificationOverBasic
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ValuationEvaluation
open IntegralModel₂ MiddleDegreeVanishing ModificationOverBasic
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

def evR {A : IntegralModel₂ O K} (y : A.Pt) {W : A.M.Opens} (h : ⊤ ≤ y.1 ⁻¹ᵁ W) : Γ(A.M, W) →+* O :=
  (Scheme.ΓSpecIso (.of O)).hom.hom.comp (y.1.appLE W ⊤ h).hom

theorem ev_eq {A : IntegralModel₂ O K} (y : A.Pt) {W : A.M.Opens} (h : ⊤ ≤ y.1 ⁻¹ᵁ W) (s : Γ(A.M, W)) :
    y.ev h s = evR y h s := rfl

theorem ev_cst {A : IntegralModel₂ O K} (y : A.Pt) {W : A.M.Opens} (h : ⊤ ≤ y.1 ⁻¹ᵁ W) (t : O) :
    evR y h (A.cst W t) = t := by
  show (Scheme.ΓSpecIso (.of O)).hom (y.1.appLE W ⊤ h (A.f.appLE ⊤ W le_top _)) = t
  have e := appLE_app y.1 A.f (𝟙 _) y.2 ⊤ W ⊤ le_top h (by simp) ((Scheme.ΓSpecIso (.of O)).inv t)
  rw [e]
  have e2 : Scheme.Hom.appLE (𝟙 (Sp O)) ⊤ ⊤ (by simp) = 𝟙 _ := by
    rw [Scheme.Hom.appLE]; simp only [Scheme.Hom.id_app, Category.id_comp]; exact (Sp O).presheaf.map_id _
  rw [e2]; simp

theorem ev_map {A B : IntegralModel₂ O K} (y : A.Pt) (a : A.M ⟶ B.M) (ha : a ≫ B.f = A.f) {U : B.M.Opens}
    {V : A.M.Opens} (hV : V ≤ a ⁻¹ᵁ U) (hy : ⊤ ≤ y.1 ⁻¹ᵁ V) (h₁ : ⊤ ≤ (y.map a ha).1 ⁻¹ᵁ U) (s : Γ(B.M, U)) :
    (y.map a ha).ev h₁ s = evR y hy (a.appLE U V hV s) := by
  show (Scheme.ΓSpecIso (.of O)).hom _ = (Scheme.ΓSpecIso (.of O)).hom _
  rw [appLE_app y.1 a (y.1 ≫ a) rfl _ _ _ _ _ h₁]; rfl

theorem ev_unit {A : IntegralModel₂ O K} (y : A.Pt) {W : A.M.Opens} (h : ⊤ ≤ y.1 ⁻¹ᵁ W) (u : Γ(A.M, W))
    (hu : IsUnit (evR y h u)) : IsUnit (y.1.appLE W ⊤ h u) := by
  have e : y.1.appLE W ⊤ h u = (Scheme.ΓSpecIso (.of O)).inv (evR y h u) := by
    simp [evR]
  rw [e]; exact hu.map _

section val
variable {O : Type} [CommRing O] [Nontrivial O]
theorem v_one (ν : TraitValuation O) : ν.v 1 = 0 := by
  have h := ν.mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h; linarith

theorem v_nonneg (ν : TraitValuation O) {a : O} (ha : a ≠ 0) : 0 ≤ ν.v a := by
  rw [← v_one ν]; exact (ν.dvd 1 a one_ne_zero ha).1 (one_dvd a)

theorem v_unit (ν : TraitValuation O) {a : O} (ha : IsUnit a) : ν.v a = 0 := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have a0 : a ≠ 0 := ha.ne_zero
  have b0 : b ≠ 0 := by rintro rfl; simp at hb
  have h := ν.mul a b a0 b0
  rw [hb, v_one] at h
  have := v_nonneg ν a0; have := v_nonneg ν b0; linarith

theorem v_pos (ν : TraitValuation O) {a : O} (ha : a ≠ 0) (hu : ¬ IsUnit a) : 0 < ν.v a := by
  by_contra hle
  push Not at hle
  have : a ∣ 1 := (ν.dvd a 1 ha one_ne_zero).2 (by rw [v_one]; exact hle)
  exact hu (isUnit_of_dvd_one this)

theorem v_le (ν : TraitValuation O) {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ∣ b) : ν.v a ≤ ν.v b :=
  (ν.dvd a b ha hb).1 h

end val
end ValuationEvaluation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace FlatTorsionFree
variable {O : Type} [CommRing O] [IsDomain O]

theorem valuationRing_of_traitValuation (ν : TraitValuation O) : ValuationRing O := by
  refine ValuationRing.iff_dvd_total.2 ⟨fun a b ↦ ?_⟩
  by_cases ha : a = 0
  · exact Or.inr (by simp [ha])
  by_cases hb : b = 0
  · exact Or.inl (by simp [hb])
  rcases le_total (ν.v a) (ν.v b) with h | h
  · exact Or.inl ((ν.dvd a b ha hb).2 h)
  · exact Or.inr ((ν.dvd b a hb ha).2 h)

theorem flat_of_torsionFree (ν : TraitValuation O) (M : Type) [AddCommGroup M] [Module O M]
    (H : ∀ (a : O) (m : M), a ≠ 0 → a • m = 0 → m = 0) : Module.Flat O M := by
  have := valuationRing_of_traitValuation ν
  refine (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).2 ?_
  rw [eq_bot_iff]
  intro m hm
  obtain ⟨⟨a, ha⟩, hm⟩ := (Submodule.mem_torsion_iff m).1 hm
  exact (Submodule.mem_bot O).2 (H a m (nonZeroDivisors.ne_zero ha) hm)

theorem torsionFree_of_flat (M : Type) [AddCommGroup M] [Module O M] [Module.Flat O M] (a : O) (m : M) (ha : a ≠ 0)
    (hm : a • m = 0) : m = 0 := by
  have h := Module.Flat.torsion_eq_bot (R := O) (M := M)
  have : m ∈ Submodule.torsion O M := (Submodule.mem_torsion_iff m).2 ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, hm⟩
  rw [h] at this
  exact (Submodule.mem_bot O).1 this

abbrev oV {X : SmallScheme₂} (f : X ⟶ Sp O) (V : X.Opens) : O →+* Γ(X, V) :=
  (f.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom

theorem flat_of_torsionFree_sections (ν : TraitValuation O) {X : SmallScheme₂} (f : X ⟶ Sp O)
    (H : ∀ (V : X.affineOpens) (a : O) (s : Γ(X, V)), a ≠ 0 → oV f V a * s = 0 → s = 0) : Flat f := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @Flat) (fun V : X.affineOpens ↦ V)
    (iSup_affineOpens_eq_top X) fun V ↦ ?_
  have e : (f.appLE ⊤ V.1 le_top).hom = (oV f V.1).comp (Scheme.ΓSpecIso (.of O)).hom.hom := by
    ext x; simp [oV]
  rw [e]
  refine RingHom.Flat.comp (RingHom.Flat.of_bijective ?_) ?_
  · exact (Scheme.ΓSpecIso (.of O)).commRingCatIsoToRingEquiv.bijective
  · letI := (oV f V.1).toAlgebra
    change Module.Flat O Γ(X, V.1)
    refine flat_of_torsionFree ν _ fun a s ha hs ↦ H V a s ha ?_
    rwa [Algebra.smul_def] at hs

theorem torsionFree_sections_of_flat {X : SmallScheme₂} (f : X ⟶ Sp O) [Flat f] (V : X.affineOpens) (a : O) (s : Γ(X, V)) (ha : a ≠ 0)
    (hs : oV f V a * s = 0) : s = 0 := by
  have h1 : (f.appLE ⊤ V.1 le_top).hom.Flat :=
    HasRingHomProperty.appLE (P := @Flat) f (inferInstance : Flat f) ⟨⊤, isAffineOpen_top _⟩ V le_top
  have h2 : (oV f V.1).Flat := RingHom.Flat.comp (RingHom.Flat.of_bijective
    (Scheme.ΓSpecIso (.of O)).symm.commRingCatIsoToRingEquiv.bijective) h1
  letI := (oV f V.1).toAlgebra
  have : Module.Flat O Γ(X, V.1) := h2
  exact torsionFree_of_flat _ a s ha (by rwa [Algebra.smul_def])
end FlatTorsionFree
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace DenseRestrictionKernel
open EtaleDuality EtaleDuality.FunctionPullbackUnits FlatTorsionFree
variable {O : Type} [CommRing O] [IsDomain O]

omit [IsDomain O] in
theorem restrict_const_eq_constOn {Y : SmallScheme₂} (h : Y ⟶ Sp O) (V : Y.Opens) (a : O) :
    Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (fn h (gf a)) = oV h V a := by
  simp only [oV, Scheme.Hom.appLE, RingHom.comp_apply]
  rfl

theorem basicOpen_incl_ker_eq_bot {Y : SmallScheme₂} (h : Y ⟶ Sp O) [Flat h] {π : O} (hπ : π ≠ 0) :
    (Y.basicOpen (fn h (gf π))).ι.ker = ⊥ := by
  ext1
  funext V
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot]
  refine (RingHom.injective_iff_ker_eq_bot _).1 ?_
  set gV : Γ(Y, V) := Y.presheaf.map (homOfLE (le_top : (V : Y.Opens) ≤ ⊤)).op (fn h (gf π)) with hgV
  have nzd : gV ∈ nonZeroDivisors Γ(Y, V) := by
    have H : ∀ s, gV * s = 0 → s = 0 := by
      intro s hs
      rw [hgV, restrict_const_eq_constOn] at hs
      exact torsionFree_sections_of_flat h V π s hπ hs
    exact mem_nonZeroDivisors_iff.2 ⟨H, fun s hs ↦ H s (by rw [mul_comm]; exact hs)⟩
  have inj1 : Function.Injective (Y.presheaf.map (homOfLE (Y.basicOpen_le gV)).op).hom := by
    have := V.2.isLocalization_basicOpen gV
    exact IsLocalization.injective (M := Submonoid.powers gV) Γ(Y, Y.basicOpen gV)
      (Submonoid.powers_le.2 nzd)
  have key : ∀ (W' : Y.Opens) (_ : W' = Y.basicOpen gV) (i : W' ≤ V),
      Function.Injective (Y.presheaf.map (homOfLE i).op).hom := by
    rintro _ rfl i; exact inj1
  have hE : (Y.basicOpen (fn h (gf π))).ι ''ᵁ ((Y.basicOpen (fn h (gf π))).ι ⁻¹ᵁ V) = Y.basicOpen gV := by
    rw [hgV, Scheme.basicOpen_res]
    ext x
    simp only [Scheme.Hom.coe_image, Scheme.Hom.coe_preimage, Set.mem_image, Set.mem_preimage, SetLike.mem_coe,
      TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [Scheme.Opens.ι_app]
  exact key _ hE _
end DenseRestrictionKernel
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace EqualityOnDenseOpen
open EtaleDuality EtaleDuality.FunctionPullbackUnits FlatTorsionFree DenseRestrictionKernel
variable {O : Type} [CommRing O] [IsDomain O]

theorem eq_over {Y W S : SmallScheme₂} (p : W ⟶ S) (Z : S.Opens) [IsIso (p ∣_ Z)] (u₁ u₂ : Y ⟶ W) (hu : u₁ ≫ p = u₂ ≫ p)
    (h₁ : ∀ y, u₁ y ∈ p ⁻¹ᵁ Z) : u₁ = u₂ := by
  have h₂ : ∀ y, u₂ y ∈ p ⁻¹ᵁ Z := fun y ↦ by
    have e : p (u₂ y) = p (u₁ y) := by rw [← Scheme.Hom.comp_apply, ← hu, Scheme.Hom.comp_apply]
    show p (u₂ y) ∈ Z; rw [e]; exact h₁ y
  have r₁ : Set.range u₁ ⊆ Set.range (p ⁻¹ᵁ Z).ι := by
    rintro _ ⟨y, rfl⟩; rw [Scheme.Opens.range_ι]; exact h₁ y
  have r₂ : Set.range u₂ ⊆ Set.range (p ⁻¹ᵁ Z).ι := by
    rintro _ ⟨y, rfl⟩; rw [Scheme.Opens.range_ι]; exact h₂ y
  have e : IsOpenImmersion.lift (p ⁻¹ᵁ Z).ι u₁ r₁ = IsOpenImmersion.lift (p ⁻¹ᵁ Z).ι u₂ r₂ := by
    rw [← cancel_mono (p ∣_ Z), ← cancel_mono Z.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac_assoc, hu]
  rw [← IsOpenImmersion.lift_fac (p ⁻¹ᵁ Z).ι u₁ r₁, ← IsOpenImmersion.lift_fac (p ⁻¹ᵁ Z).ι u₂ r₂, e]

theorem eq_dense {Y W S : SmallScheme₂} (h : Y ⟶ Sp O) [Flat h] {π : O} (hπ : π ≠ 0) (p : W ⟶ S) [IsSeparated p]
    (u₁ u₂ : Y ⟶ W) (hu : u₁ ≫ p = u₂ ≫ p)
    (hD : (Y.basicOpen (fn h (gf π))).ι ≫ u₁ = (Y.basicOpen (fn h (gf π))).ι ≫ u₂) : u₁ = u₂ := by
  set D := Y.basicOpen (fn h (gf π))
  let e : pullback (pullback.diagonal p) (pullback.lift u₁ u₂ hu) ⟶ Y := pullback.snd _ _
  have k : D.ι ≫ u₁ ≫ pullback.diagonal p = D.ι ≫ pullback.lift u₁ u₂ hu := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.diagonal_fst, pullback.lift_fst, Category.comp_id]
    · simp only [Category.assoc, pullback.diagonal_snd, pullback.lift_snd, Category.comp_id]
      exact hD
  have hk : (pullback.lift (D.ι ≫ u₁) D.ι (by rw [Category.assoc]; exact k) ≫ e).ker = ⊥ := by
    simp only [e, pullback.lift_snd]
    exact basicOpen_incl_ker_eq_bot h hπ
  have hb : e.ker = ⊥ := le_bot_iff.1 (hk ▸ Scheme.Hom.le_ker_comp _ e)
  have : IsIso e := (IsClosedImmersion.isIso_iff_ker_eq_bot (f := e)).2 hb
  have c := pullback.condition (f := pullback.diagonal p) (g := pullback.lift u₁ u₂ hu)
  have c₁ := c =≫ pullback.fst p p
  have c₂ := c =≫ pullback.snd p p
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, pullback.lift_fst, pullback.lift_snd,
    Category.comp_id] at c₁ c₂
  rw [← cancel_epi e]
  exact c₁.symm.trans c₂
end EqualityOnDenseOpen
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace TraitGenericPointRange
open EtaleDuality EtaleDuality.FunctionPullbackUnits EtaleDuality.ProjStandardCharts
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem genericPoint_mem_basicOpen (a : O) (ha : a ≠ 0) (y : Sp K) : specMapOfRingHom₂ (algebraMap O K) y ∈ (Sp O).basicOpen (gf a) := by
  have : IsFractionRing O K := Trait.fr
  have : IsDomain O := Trait.dom (K := K)
  have hu : IsUnit (fn (specMapOfRingHom₂ (algebraMap O K)) (gf a)) := by
    rw [fn_specMap]
    refine IsUnit.map _ ?_
    refine isUnit_iff_ne_zero.2 ?_
    change algebraMap O K a ≠ 0
    exact (map_ne_zero_iff _ (IsFractionRing.injective O K)).2 ha
  exact (isUnit_fn _ _).1 hu y

section
variable {O : Type} [CommRing O] [IsDomain O]
theorem vOne (ν : TraitValuation O) : ν.v 1 = 0 := by
  have h := ν.mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  linarith

theorem vPow (ν : TraitValuation O) (π : O) (hπ : π ≠ 0) (n : ℕ) : ν.v (π ^ n) = n * ν.v π := by
  induction n with
  | zero => simp [vOne ν]
  | succ n ih =>
    rw [pow_succ, ν.mul _ _ (pow_ne_zero _ hπ) hπ, ih]
    push_cast; ring

theorem piE (ν : TraitValuation O) : ∃ π : O, π ≠ 0 ∧ ¬ IsUnit π ∧ ν.v π = 1 := by
  obtain ⟨π, hπ, hv⟩ := ν.sur 1 zero_le_one
  refine ⟨π, hπ, fun hu ↦ ?_, by simpa using hv⟩
  have h1 := (ν.dvd π 1 hπ one_ne_zero).1 hu.dvd
  rw [vOne ν, hv] at h1
  norm_num at h1

theorem dvdPow (ν : TraitValuation O) {π : O} (hπ : π ≠ 0) (hv : ν.v π = 1) (a : O) (ha : a ≠ 0) :
    ∃ n : ℕ, a ∣ π ^ (n + 1) := by
  refine ⟨⌈ν.v a⌉₊, (ν.dvd a _ ha (pow_ne_zero _ hπ)).2 ?_⟩
  rw [vPow ν π hπ, hv, mul_one]
  push_cast
  linarith [Nat.le_ceil (ν.v a)]

theorem dPi (ν : TraitValuation O) {π : O} (hπ : π ≠ 0) (hv : ν.v π = 1) (a : O) (ha : a ≠ 0) :
    (Sp O).basicOpen (gf π) ≤ (Sp O).basicOpen (gf a) := by
  obtain ⟨n, c, hc⟩ := dvdPow ν hπ hv a ha
  have e : (Sp O).basicOpen (gf π) = (Sp O).basicOpen (gf (π ^ (n + 1))) := by
    have hp : (gf (π ^ (n + 1)) : Γ(Sp O, ⊤)) = gf π ^ (n + 1) := map_pow _ _ _
    rw [hp, Scheme.basicOpen_pow _ _ (Nat.succ_pos n)]
  have hm : (gf (a * c) : Γ(Sp O, ⊤)) = gf a * gf c := map_mul _ _ _
  rw [e, hc, hm, Scheme.basicOpen_mul]
  exact inf_le_left

end

theorem range_genericPoint_eq_basicOpen {π : O} (hπ : π ≠ 0) (hu : ¬ IsUnit π) :
    Set.range (specMapOfRingHom₂ (algebraMap O K)) = ((Sp O).basicOpen (gf π) : Set (Sp O)) := by
  have : IsFractionRing O K := Trait.fr
  have : IsDomain O := Trait.dom (K := K)
  ext x
  constructor
  · rintro ⟨y, rfl⟩; exact genericPoint_mem_basicOpen π hπ y
  · intro hx
    rw [SetLike.mem_coe, basicOpen_eq_of_affine] at hx
    have hx' : π ∉ x.asIdeal := hx
    have hb : x.asIdeal = ⊥ := by
      rcases (Trait.two (K := K)) x.asIdeal x.isPrime with h | h
      · exact h
      · exact absurd (h ▸ (IsLocalRing.mem_maximalIdeal π).2 hu) hx'
    refine ⟨IsLocalRing.closedPoint K, ?_⟩
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap O K) (IsLocalRing.maximalIdeal K) = x.asIdeal
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _ (IsFractionRing.injective O K), hb]
end TraitGenericPointRange
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace AcyclicFibreCriterion
variable {Λ : Type} [CommRing Λ]

theorem subsingleton_cohomology_of_isZero₄ {X : SmallScheme₂} {K : D Λ X} (h : IsZero K) (n : ℤ) : Subsingleton (EtaleHypercohomology K n) := by
  have h' : IsZero ((shiftFunctor (D Λ X) n).obj K) := (shiftFunctor (D Λ X) n).map_isZero h
  exact ⟨fun a b => h'.eq_of_tgt (a : _ ⟶ _) b⟩

theorem acyc_of_sub {X Y : SmallScheme₂} {f : X ⟶ Y} {m : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L)
    (hK : ∀ n, Subsingleton (EtaleHypercohomology K n)) (hL : ∀ n, Subsingleton (EtaleHypercohomology L n)) : φ.Acyc := by
  intro n k h
  exact ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

theorem isCartesianOfDegree_congr {X Y Z : SmallScheme₂} {f : X ⟶ Y} {g : Y ⟶ Z} {n m k : ℤ} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {fg fg' : X ⟶ Z} (e : fg = fg') (h h' hk) :
    (φ.comp ψ fg k h hk).IsCartesianOfDegree ↔ (φ.comp ψ fg' k h' hk).IsCartesianOfDegree := by
  subst e; rfl


theorem acyc_fib {k : Type} [Field k] [IsAlgClosed k] {X S : SmallScheme₂} [IsQuasiCompactSeparated S] (c : X ⟶ S) (hc : UniversalPushforwardBaseChange Λ c)
    (s : S ⟶ Sp k) [LocallyOfFiniteType s] {K : D Λ X} {L : D Λ S} (hL : Bdd L) (ψ : DerivedArrowOver c 0 K L)
    (hψ : ψ.IsCartesianOfDegree)
    (H : ∀ x : Sp k ⟶ S, x ≫ s = 𝟙 _ → IsZero ((derivedEtalePullback Λ x).obj L) ∨
      ∀ (F : SmallScheme₂) (pF : F ⟶ Sp k) (xF : F ⟶ X), IsPullback xF pF c x →
        IsFinite pF ∧ ∃! z : Sp k ⟶ F, z ≫ pF = 𝟙 _) :
    ψ.Acyc := by
  have hK : Bdd K := hψ.bdd hL
  obtain ⟨L₀, φ₀, hφ₀, -⟩ := exists_push_n c K hK 0
  obtain ⟨θ, hθ⟩ := (hφ₀.bij (𝟙 S) c (Category.comp_id c) 0 0 (add_zero 0) L).2 ψ
  simp only at hθ
  have hθc : θ.IsCartesianOfDegree := by
    refine DerivedArrowOver.isCartesianOfDegree_of_closed s θ fun x hx => ?_
    obtain ⟨θ', hθ'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x L).bij (𝟙 _) (x ≫ 𝟙 S) (by simp) 0 0 (add_zero 0)
      ((derivedEtalePullback Λ x).obj L₀)).2 ((DerivedArrowOver.cartesianArrow x L₀).comp θ (x ≫ 𝟙 S) 0)
    simp only at hθ'
    rw [← hθ']
    suffices θ'.IsCartesianOfDegree from DerivedArrowOver.IsCartesianOfDegree.comp this (DerivedArrowOver.cart_isCartesianOfDegree x L) _ _
    have sq := IsPullback.of_hasPullback c x
    obtain ⟨φ', hφ'⟩ := exists_isBC_cart (K := K) sq φ₀
    have hp : φ'.IsPush := hc.baseChangeAlong_of_properBaseChange x φ' φ₀ _ _ hφ' hK hφ₀
    have hω : ((DerivedArrowOver.cartesianArrow (pullback.fst c x) K).comp ψ (pullback.fst c x ≫ c) 0).IsCartesianOfDegree :=
      DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hψ _ _
    have key : (φ'.comp θ' (pullback.snd c x) 0).comp (DerivedArrowOver.cartesianArrow x L) (pullback.fst c x ≫ c) 0 sq.w.symm =
        (DerivedArrowOver.cartesianArrow (pullback.fst c x) K).comp ψ (pullback.fst c x ≫ c) 0 := by
      rw [DerivedArrowOver.comp_assoc φ' θ' (DerivedArrowOver.cartesianArrow x L) (Category.comp_id _) (by simp : 𝟙 _ ≫ x = x ≫ 𝟙 S) sq.w.symm
        (add_zero 0) (add_zero 0) (add_zero 0), hθ',
        ← DerivedArrowOver.comp_assoc φ' (DerivedArrowOver.cartesianArrow x L₀) θ sq.w.symm rfl (Category.comp_id _)
        (add_zero 0) (add_zero 0) (add_zero 0), hφ'.w,
        DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow (pullback.fst c x) K) φ₀ θ rfl (Category.comp_id c) (Category.comp_id _)
        (add_zero 0) (add_zero 0) (add_zero 0), hθ]
    have hω' : (φ'.comp θ' (pullback.snd c x) 0).IsCartesianOfDegree :=
      DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (key ▸ hω) (DerivedArrowOver.cart_isCartesianOfDegree x L)
    have ha : (φ'.comp θ' (pullback.snd c x) 0).Acyc := by
      rcases H x hx with hz | hf
      · have hz' : IsZero ((derivedEtalePullback Λ (pullback.fst c x)).obj K) :=
          isZero_of_isCartesianOfDegree_of_isZero_pullback hω' ((derivedEtalePullback Λ (pullback.snd c x)).map_isZero hz)
        exact acyc_of_sub _ (subsingleton_cohomology_of_isZero₄ hz') ((isZero_iff_hypercohomology _).1 hz)
      · obtain ⟨hfin, z, hz, hzu⟩ := hf _ _ _ sq
        have := hfin
        let _ : Unique {y : Sp k ⟶ pullback c x // y ≫ pullback.snd c x = 𝟙 _} :=
          ⟨⟨⟨z, hz⟩⟩, fun y => Subtype.ext (hzu y.1 y.2)⟩
        have hzA : (DerivedArrowOver.cartesianArrow z ((derivedEtalePullback Λ (pullback.fst c x)).obj K)).Acyc := by
          intro n k' h
          obtain rfl : n = k' := by omega
          have hb := (HH_finite_scheme_bijective_points (Λ := Λ) (pullback.snd c x) ((derivedEtalePullback Λ (pullback.fst c x)).obj K) n).2
          exact (Equiv.piUnique _).bijective.comp hb
        have hc2 : ((DerivedArrowOver.cartesianArrow z _).comp (φ'.comp θ' (pullback.snd c x) 0) (z ≫ pullback.snd c x) 0).Acyc :=
          (DerivedArrowOver.isCartesianOfDegree_iff_acyc _).1 (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hω' _ _)
        exact DerivedArrowOver.Acyc.of_comp_left _ _ hc2 hzA
    exact (DerivedArrowOver.isCartesianOfDegree_iff_acyc θ').2 (DerivedArrowOver.Acyc.of_comp_left _ _ ha hp.acyc)
  have hθp := (DerivedArrowOver.isPush_iff_isCartesianOfDegree θ).2 hθc
  rw [← hθ]
  exact DerivedArrowOver.Acyc.comp hφ₀.acyc hθp.acyc _ _

end AcyclicFibreCriterion
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace DegreeLocusRepresentatives
open IntegralModel₂ MiddleDegreeVanishing ModificationOverBasic ValuationEvaluation
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem mem_unit {B : IntegralModel₂ O K} (hU : ∀ (U : B.M.Opens) (y : B.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U)
    (y : B.Pt) {V : B.M.Opens} (hy : ⊤ ≤ y.1 ⁻¹ᵁ V) (u : Γ(B.M, V)) (hm : y.red.pt ∈ B.M.basicOpen u) :
    IsUnit (evR y hy u) := by
  have hb := (hU _ y).1 hm
  have e : evR y hb (B.M.presheaf.map (homOfLE (B.M.basicOpen_le u)).op u) = evR y hy u := by
    simp only [evR, RingHom.comp_apply]
    congr 1
    have := Scheme.Hom.map_appLE y.1 hb (homOfLE (B.M.basicOpen_le u)).op
    exact congrArg (fun φ => φ.hom u) this
  rw [← e]
  exact (B.M.toLocallyRingedSpace.toRingedSpace.isUnit_res_basicOpen u).map _

theorem unit_mem {B : IntegralModel₂ O K} (hU : ∀ (U : B.M.Opens) (y : B.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U)
    (y : B.Pt) {V : B.M.Opens} (hy : ⊤ ≤ y.1 ⁻¹ᵁ V) (u : Γ(B.M, V)) (hu : IsUnit (evR y hy u)) :
    y.red.pt ∈ B.M.basicOpen u := by
  rw [hU]
  have h1 := Scheme.basicOpen_appLE y.1 ⊤ V hy u
  rw [Scheme.basicOpen_of_isUnit _ (ev_unit y hy u hu)] at h1
  rw [h1]; exact inf_le_right

theorem loc {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (μ : ModelModification Λ A) (Δ : DegreeFunctions ν A J) (j : J) {V : μ.B.M.Opens}
    {a : Δ.I} (hV : V ≤ μ.a ⁻¹ᵁ Δ.U a) (y : μ.B.Pt) (hy : ⊤ ≤ y.1 ⁻¹ᵁ V) :
    Δ.deg j (y.map μ.a μ.ov) = ν.v (evR y hy (μ.a.appLE (Δ.U a) V hV (Δ.δ a j))) ∧
      evR y hy (μ.a.appLE (Δ.U a) V hV (Δ.δ a j)) ≠ 0 := by
  have h₁ : ⊤ ≤ (y.map μ.a μ.ov).1 ⁻¹ᵁ Δ.U a := fun p hp => hV (hy hp)
  rw [Δ.deg_eq a j _ h₁, ← ev_map y μ.a μ.ov hV hy h₁]
  refine ⟨rfl, ?_⟩
  obtain ⟨t₀, ht₀, hd⟩ := Δ.dv a j
  have := map_dvd (evR (y.map μ.a μ.ov) h₁) hd
  rw [ev_cst] at this
  rw [ev_eq]; intro h0; rw [h0, zero_dvd_iff] at this; exact ht₀ this

theorem rep_gt {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (μ : ModelModification Λ A) (Δ : DegreeFunctions ν A J) (j : J) (r : ℚ)
    (hc : μ.Cut Δ j r) (hQ : ∀ x : μ.B.SpecialFibrePoints₂, x.pt ∈ μ.B.sp)
    (hU : ∀ (U : μ.B.M.Opens) (y : μ.B.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U) :
    ∃ T, μ.Rep T {y | (r : ℝ) < Δ.deg j y} := by
  have := (inferInstance : Trait O K).dom
  let R : Set μ.B.M := {x | ∃ y : μ.B.Pt, y.red.pt = x ∧ (r : ℝ) < Δ.deg j (y.map μ.a μ.ov)}
  refine ⟨closure R, isClosed_closure, closure_minimal (by rintro _ ⟨y, rfl, -⟩; exact hQ _) μ.B.isClosed_sp₂,
    fun y => ⟨fun hy => ?_, fun hy => subset_closure ⟨y, rfl, hy⟩⟩⟩
  have near : ∀ W : μ.B.M.Opens, y.red.pt ∈ W →
      ∃ y' : μ.B.Pt, y'.red.pt ∈ W ∧ (r : ℝ) < Δ.deg j (y'.map μ.a μ.ov) := by
    intro W hW
    obtain ⟨_, hxW, y', rfl, hd⟩ := mem_closure_iff.1 hy W W.isOpen hW
    exact ⟨y', hxW, hd⟩
  obtain ⟨V, a, hV, t, hx, ht, hv, hd⟩ := hc y.red.pt
  rcases hd with ⟨u, hu⟩ | hd
  · have ev' : ∀ (y' : μ.B.Pt) (hy' : ⊤ ≤ y'.1 ⁻¹ᵁ V),
        evR y' hy' (μ.a.appLE (Δ.U a) V hV (Δ.δ a j)) = t * evR y' hy' u := by
      intro y' hy'; rw [hu, map_mul, ev_cst]
    have hy := (hU V y).1 hx
    obtain ⟨hdeg, hne⟩ := loc μ Δ j hV y hy
    show (r : ℝ) < Δ.deg j (y.map μ.a μ.ov)
    rw [hdeg, ev' y hy]; rw [ev' y hy] at hne
    have hu0 : evR y hy u ≠ 0 := right_ne_zero_of_mul hne
    rw [ν.mul t _ ht hu0, hv]
    by_cases hun : IsUnit (evR y hy u)
    · exfalso
      obtain ⟨y', hm, hd'⟩ := near _ (unit_mem hU y hy u hun)
      have hy' := (hU V y').1 (μ.B.M.basicOpen_le u hm)
      obtain ⟨hdeg', hne'⟩ := loc μ Δ j hV y' hy'
      rw [ev' y' hy'] at hne'
      rw [hdeg', ev' y' hy', ν.mul t _ ht (right_ne_zero_of_mul hne'), hv,
        v_unit ν (mem_unit hU y' hy' u hm)] at hd'
      linarith
    · have := v_pos ν hu0 hun; linarith
  · exfalso
    obtain ⟨y', hm, hd'⟩ := near V hx
    have hy' := (hU V y').1 hm
    obtain ⟨hdeg', hne'⟩ := loc μ Δ j hV y' hy'
    have h2 := map_dvd (evR y' hy') hd
    rw [ev_cst] at h2
    have := v_le ν hne' ht h2
    rw [hdeg'] at hd'; linarith

theorem rep_lt {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (μ : ModelModification Λ A) (Δ : DegreeFunctions ν A J) (j : J) (r : ℚ)
    (hc : μ.Cut Δ j r) (hQ : ∀ x : μ.B.SpecialFibrePoints₂, x.pt ∈ μ.B.sp)
    (hU : ∀ (U : μ.B.M.Opens) (y : μ.B.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U) :
    ∃ T, μ.Rep T {y | Δ.deg j y < r} := by
  have := (inferInstance : Trait O K).dom
  let R : Set μ.B.M := {x | ∃ y : μ.B.Pt, y.red.pt = x ∧ Δ.deg j (y.map μ.a μ.ov) < r}
  refine ⟨closure R, isClosed_closure, closure_minimal (by rintro _ ⟨y, rfl, -⟩; exact hQ _) μ.B.isClosed_sp₂,
    fun y => ⟨fun hy => ?_, fun hy => subset_closure ⟨y, rfl, hy⟩⟩⟩
  have near : ∀ W : μ.B.M.Opens, y.red.pt ∈ W →
      ∃ y' : μ.B.Pt, y'.red.pt ∈ W ∧ Δ.deg j (y'.map μ.a μ.ov) < r := by
    intro W hW
    obtain ⟨_, hxW, y', rfl, hd⟩ := mem_closure_iff.1 hy W W.isOpen hW
    exact ⟨y', hxW, hd⟩
  obtain ⟨V, a, hV, t, hx, ht, hv, hd⟩ := hc y.red.pt
  rcases hd with hd | ⟨u, hu⟩
  · exfalso
    obtain ⟨y', hm, hd'⟩ := near V hx
    have hy' := (hU V y').1 hm
    obtain ⟨hdeg', hne'⟩ := loc μ Δ j hV y' hy'
    have h2 := map_dvd (evR y' hy') hd
    rw [ev_cst] at h2
    have := v_le ν ht hne' h2
    rw [hdeg'] at hd'; linarith
  · have ev' : ∀ (y' : μ.B.Pt) (hy' : ⊤ ≤ y'.1 ⁻¹ᵁ V),
        t = evR y' hy' (μ.a.appLE (Δ.U a) V hV (Δ.δ a j)) * evR y' hy' u := by
      intro y' hy'; rw [← map_mul, ← hu, ev_cst]
    have hy := (hU V y).1 hx
    obtain ⟨hdeg, hne⟩ := loc μ Δ j hV y hy
    show Δ.deg j (y.map μ.a μ.ov) < r
    have ht' := ht; rw [ev' y hy] at ht'
    have hu0 : evR y hy u ≠ 0 := right_ne_zero_of_mul ht'
    have hvt := hv; rw [ev' y hy, ν.mul _ _ hne hu0] at hvt
    rw [hdeg]
    by_cases hun : IsUnit (evR y hy u)
    · exfalso
      obtain ⟨y', hm, hd'⟩ := near _ (unit_mem hU y hy u hun)
      have hy' := (hU V y').1 (μ.B.M.basicOpen_le u hm)
      obtain ⟨hdeg', hne'⟩ := loc μ Δ j hV y' hy'
      have ht'' := ht; rw [ev' y' hy'] at ht''
      have hv' := hv; rw [ev' y' hy', ν.mul _ _ hne' (right_ne_zero_of_mul ht''),
        v_unit ν (mem_unit hU y' hy' u hm)] at hv'
      rw [hdeg'] at hd'; linarith
    · have := v_pos ν hu0 hun; linarith

end DegreeLocusRepresentatives
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace IdentityModificationPullback
open IntegralModel₂ MiddleDegreeVanishing ModificationOverBasic
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem act_bij {X Y : SmallScheme₂} {f : X ⟶ Y} {A : D Λ X} {B : D Λ Y} {φ : DerivedArrowOver f 0 A B} (hφ : φ.IsPush) (n : ℤ) :
    Function.Bijective fun c : EtaleHypercohomology B n => φ.act c n := by
  have hb := hφ.bij (𝟙 Y) f (Category.comp_id f) n n (zero_add n) (done Λ Y)
  refine ⟨fun c c' e => hb.1 ?_, fun w => ?_⟩
  · simp only at e ⊢
    rw [← DerivedArrowOver.act_comp_u, ← DerivedArrowOver.act_comp_u, e]
  · obtain ⟨c, hc⟩ := hb.2 (w.comp (DerivedArrowOver.u f) f n)
    refine ⟨c, DerivedArrowOver.act_inj f ?_⟩
    simp only at hc ⊢
    rw [DerivedArrowOver.act_comp_u, hc]

variable (Λ O K) in
def PsiDef : Prop := ∀ (A' A : IntegralModel₂ O K) (a : A'.M ⟶ A.M) (d : A'.G ⟶ A.G) (w : d ≫ A.g = A'.g ≫ a),
  (A'.φΨ Λ).comp (psi Λ a d w) (A'.g ≫ a) 0 = (DerivedArrowOver.u d).comp (A.φΨ Λ) (A'.g ≫ a) 0 w

theorem psi_uniq {A' A : IntegralModel₂ O K} (a : A'.M ⟶ A.M) (d : A'.G ⟶ A.G) (w : d ≫ A.g = A'.g ≫ a)
    (hpush : (A'.φΨ Λ).IsPush)
    (hdef : (A'.φΨ Λ).comp (psi Λ a d w) (A'.g ≫ a) 0 = (DerivedArrowOver.u d).comp (A.φΨ Λ) (A'.g ≫ a) 0 w)
    (ψ : DerivedArrowOver a 0 (A'.Ψ Λ) (A.Ψ Λ)) (fg : A'.G ⟶ A.M) (h₁ : A'.g ≫ a = fg) (h₂ : d ≫ A.g = fg)
    (hψ : (A'.φΨ Λ).comp ψ fg 0 h₁ = (DerivedArrowOver.u d).comp (A.φΨ Λ) fg 0 h₂) : ψ = psi Λ a d w := by
  subst h₁
  exact (hpush.bij a _ rfl 0 0 (by simp) (A.Ψ Λ)).1 (hψ.trans hdef.symm)

theorem psi_id (hdef : PsiDef Λ O K) (A : IntegralModel₂ O K) (hpush : (A.φΨ Λ).IsPush) (w : 𝟙 A.G ≫ A.g = A.g ≫ 𝟙 A.M) :
    psi Λ (𝟙 A.M) (𝟙 A.G) w = DerivedArrowOver.id (A.Ψ Λ) :=
  (psi_uniq _ _ _ hpush (hdef A A _ _ w) (DerivedArrowOver.id _) A.g (by simp) (by simp)
    (by rw [DerivedArrowOver.comp_id, DerivedArrowOver.u, DerivedArrowOver.cst_id, DerivedArrowOver.id_comp])).symm

theorem psi_comp (hdef : PsiDef Λ O K) {A'' A' A : IntegralModel₂ O K} (hpush : (A''.φΨ Λ).IsPush)
    (a' : A''.M ⟶ A'.M) (d' : A''.G ⟶ A'.G) (w' : d' ≫ A'.g = A''.g ≫ a')
    (a : A'.M ⟶ A.M) (d : A'.G ⟶ A.G) (w : d ≫ A.g = A'.g ≫ a) (w'' : (d' ≫ d) ≫ A.g = A''.g ≫ a' ≫ a) :
    (psi Λ a' d' w').comp (psi Λ a d w) (a' ≫ a) 0 = psi Λ (a' ≫ a) (d' ≫ d) w'' := by
  apply psi_uniq _ _ _ hpush (hdef _ _ _ _ w'') _ (A''.g ≫ a' ≫ a) rfl w''
  rw [← DerivedArrowOver.comp_assoc (A''.φΨ Λ) (psi Λ a' d' w') (psi Λ a d w) (ef := A''.g ≫ a') (fg := a' ≫ a)
    (efg := A''.g ≫ a' ≫ a) (a := 0) (b := 0) (c := 0) rfl rfl (by simp) (by simp) (by simp) (by simp)]
  rw [hdef A'' A' a' d' w']
  rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u d') (A'.φΨ Λ) (psi Λ a d w) (ef := A''.g ≫ a') (fg := A'.g ≫ a)
    (efg := A''.g ≫ a' ≫ a) (a := 0) (b := 0) (c := 0) w' rfl (by simp) (by simp) (by simp) (by simp)]
  rw [hdef A' A a d w]
  rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.u d') (DerivedArrowOver.u d) (A.φΨ Λ) (ef := d' ≫ d) (fg := A'.g ≫ a)
    (efg := A''.g ≫ a' ≫ a) (a := 0) (b := 0) (c := 0) rfl w (by rw [w'']) (by simp) (by simp) (by simp)]
  rw [DerivedArrowOver.u, DerivedArrowOver.u, DerivedArrowOver.cst_comp _ rfl]

def overComp {A : IntegralModel₂ O K} {μ'' μ' μ : ModelModification Λ A} (o' : μ''.Over μ') (o : μ'.Over μ) : μ''.Over μ where
  r := o'.r ≫ o.r
  w := by rw [Category.assoc, o.w, o'.w]
  pbc := by
    have := r_proper o
    exact UniversalPushforwardBaseChange.comp o'.pbc o.pbc
  d := o'.d ≫ o.d
  wd := by rw [Category.assoc, o.wd, ← Category.assoc, o'.wd, Category.assoc]

theorem overComp_pullback (hpc : PieceCalculus Λ) (hdef : PsiDef Λ O K) {A : IntegralModel₂ O K} {μ'' μ' μ : ModelModification Λ A}
    (hpush : (μ''.B.φΨ Λ).IsPush) (hb'' : Bdd (μ''.B.Ψ Λ)) (hb' : Bdd (μ'.B.Ψ Λ)) (hb : Bdd (μ.B.Ψ Λ))
    (o' : μ''.Over μ') (o : μ'.Over μ) (s : TruncationPiece μ.B.M) (s' : TruncationPiece μ'.B.M) (s'' : TruncationPiece μ''.B.M)
    (h : s'.TruncationPieceLeOver o.r s) (h' : s''.TruncationPieceLeOver o'.r s') (b : ℤ) :
    (overComp o' o).pul s s'' b = o'.pul s' s'' b ∘ₗ o.pul s s' b := by
  ext y
  show (TruncationPiece.lo s'' s (psi Λ (o'.r ≫ o.r) (o'.d ≫ o.d) _)).act y b =
    (TruncationPiece.lo s'' s' (psi Λ o'.r o'.d o'.wd)).act ((TruncationPiece.lo s' s (psi Λ o.r o.d o.wd)).act y b) b
  rw [DerivedArrowOver.act_act _ _ y (ef := o'.r ≫ o.r) (a := b) (b := b) (d := 0) rfl (by simp) (by simp) (by simp)]
  rw [hpc.comp (o'.r ≫ o.r) rfl (by simp : (0 : ℤ) + 0 = 0) _ _ h' h hb'' hb' hb]
  rw [psi_comp hdef hpush _ _ o'.wd _ _ o.wd (by rw [Category.assoc, o.wd, ← Category.assoc, o'.wd, Category.assoc])]

theorem pul_bijective (hpc : PieceCalculus Λ) {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ) (hb' : Bdd (μ'.B.Ψ Λ))
    (hp : (psi Λ o.r o.d o.wd).IsPush) (s : TruncationPiece μ.B.M) (b : ℤ) :
    Function.Bijective (o.pul s (s.pre o.r) b) :=
  act_bij (hpc.push s _ o.pbc hb' hp) b

def overId {A : IntegralModel₂ O K} (μ : ModelModification Λ A) : μ.Over μ where
  r := 𝟙 _
  w := Category.id_comp _
  pbc := universalPushforwardBaseChange_integral _
  d := 𝟙 _
  wd := by simp

theorem pul_overId (hdef : PsiDef Λ O K) {A : IntegralModel₂ O K} (μ : ModelModification Λ A) (hpush : (μ.B.φΨ Λ).IsPush)
    (s s' : TruncationPiece μ.B.M) (b : ℤ) : (overId μ).pul s s' b = dgo Λ μ.B s s' b := by
  have e : psi Λ (overId μ).r (overId μ).d (overId μ).wd = DerivedArrowOver.id (μ.B.Ψ Λ) := psi_id hdef μ.B hpush _
  unfold ModelModification.Over.pul dgo; rw [e]; rfl

end IdentityModificationPullback
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace IdentityTraceMap
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ]

theorem comp_id_u {X : SmallScheme₂} {P : D Λ X} (φ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (fg : X ⟶ X)
    (h1 : 𝟙 X ≫ 𝟙 X = fg) (h2 : 𝟙 X ≫ 𝟙 X = fg) :
    φ.comp (DerivedArrowOver.id P) fg 0 h1 = (DerivedArrowOver.u (𝟙 X)).comp φ fg 0 h2 := by
  have e : fg = 𝟙 X := by rw [← h1]; simp
  subst e
  rw [DerivedArrowOver.comp_id, DerivedArrowOver.u, DerivedArrowOver.cst_id, DerivedArrowOver.id_comp]

theorem act_eq {X : SmallScheme₂} {P : D Λ X} (φ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P)
    (h : IsTr φ τ) (n : ℤ) (w : EtaleHypercohomology P n) : τ.act w n = φ.act w n := by
  have hbc : IsBC φ φ (DerivedArrowOver.u (𝟙 X)) (DerivedArrowOver.id P) :=
    ⟨IsPullback.of_id_fst, DerivedArrowOver.cst_isCartesianOfDegree _, DerivedArrowOver.id_isCartesianOfDegree _, comp_id_u φ _ _ _⟩
  have := h φ (DerivedArrowOver.id P) hbc Unit (fun _ => 𝟙 X) (fun _ => by simp)
    (fun x => ⟨(), ⟨x, rfl⟩, fun _ _ => rfl⟩) τ
    (by rw [DerivedArrowOver.comp_id, DerivedArrowOver.u, DerivedArrowOver.cst_id, DerivedArrowOver.id_comp]) n w
  rw [this, Fintype.sum_unique, DerivedArrowOver.u, DerivedArrowOver.cst_id, DerivedArrowOver.act_id_map _ _ (by simp), DerivedArrowOver.id_comp]

theorem isTr_one {X : SmallScheme₂} {P : D Λ X} (φ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (hφ : φ.IsPush)
    (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (h : IsTr φ τ) : τ = φ := by
  have bd := hφ.bij (𝟙 X) (𝟙 X) (by simp) 0 0 (by simp) (done Λ X)
  have bP := hφ.bij (𝟙 X) (𝟙 X) (by simp) 0 0 (by simp) P
  obtain ⟨w, hw⟩ := bd.2 (DerivedArrowOver.id _)
  obtain ⟨ψ₀, hψ₀⟩ := bP.2 τ
  simp only at hw hψ₀
  have e1 : τ.comp w (𝟙 X) 0 = φ.comp w (𝟙 X) 0 := by
    rw [← DerivedArrowOver.act_id_map τ w (by simp), ← DerivedArrowOver.act_id_map φ w (by simp)]; exact act_eq φ τ h 0 w
  have e2 : w.comp φ (𝟙 X) 0 = DerivedArrowOver.id P := by
    apply bP.1; simp only
    rw [← DerivedArrowOver.comp_assoc φ w φ (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := 0) (c := 0) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp), hw, DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
  have e3 : ψ₀.comp w (𝟙 X) 0 = w := by
    apply bd.1; simp only
    rw [← DerivedArrowOver.comp_assoc φ ψ₀ w (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := 0) (c := 0) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp), hψ₀, e1]
  have e4 : ψ₀ = DerivedArrowOver.id P := by
    rw [← DerivedArrowOver.comp_id ψ₀, ← e2, ← DerivedArrowOver.comp_assoc ψ₀ w φ (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := 0)
      (c := 0) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), e3, e2]
  rw [← hψ₀, e4, DerivedArrowOver.comp_id]

theorem isTr_one' {X : SmallScheme₂} (c : X ⟶ X) (hc : c = 𝟙 X) {P Q : D Λ X} (φ : DerivedArrowOver c 0 (done Λ X) P)
    (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (h : IsTr φ τ) (η : DerivedArrowOver (𝟙 X) 0 P Q) (h₁ : c ≫ 𝟙 X = 𝟙 X) :
    τ.comp η (𝟙 X) 0 = φ.comp η (𝟙 X) 0 h₁ := by
  subst hc
  rw [isTr_one φ hφ τ h]

end IdentityTraceMap
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GraphCorrespondence₂
open IntegralModel₂ MiddleDegreeVanishing ModificationOverBasic IdentityModificationPullback IdentityTraceMap
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem graph_cl {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ) :
    IsClosedImmersion (pullback.lift o.r (𝟙 μ'.B.M) ((over_comp_structureMap o).trans (Category.id_comp _).symm)) := by
  have h : pullback.lift o.r (𝟙 μ'.B.M) ((over_comp_structureMap o).trans (Category.id_comp _).symm) ≫
      pullback.snd μ.B.f μ'.B.f = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsClosedImmersion (pullback.lift o.r (𝟙 μ'.B.M) ((over_comp_structureMap o).trans (Category.id_comp _).symm) ≫
      pullback.snd μ.B.f μ'.B.f) := by rw [h]; infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.snd μ.B.f μ'.B.f)

def graphCorrespondence₃ {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ) : WeightedCorrespondence μ.B μ'.B where
  C := μ'.B
  c₁ := o.r
  c₂ := 𝟙 _
  o₁ := over_comp_structureMap o
  o₂ := Category.id_comp _
  cl := graph_cl o
  pr₁ := r_proper o
  pr₂ := inferInstance
  d₁ := o.d
  d₂ := 𝟙 _
  w₁ := o.wd
  w₂ := by simp
  E := μ'.B.G
  e := 𝟙 _
  sur := inferInstance
  fin₁ := by have := d_iso o; infer_instance
  et₁ := by have := d_iso o; infer_instance
  fin₂ := inferInstance
  et₂ := inferInstance
  w := 1

theorem map_id {B : IntegralModel₂ O K} (z : B.Pt) : z.map (𝟙 B.M) (Category.id_comp _) = z :=
  Subtype.ext (Category.comp_id _)

theorem grph_rel_iff {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ)
    (hinj : Function.Injective fun y : μ.B.Pt => y.map μ.a μ.ov) (y : μ.B.Pt) (y' : μ'.B.Pt) :
    (graphCorrespondence₃ o).Rel y y' ↔ y.map μ.a μ.ov = y'.map μ'.a μ'.ov := by
  have key : ∀ z : μ'.B.Pt, (z.map o.r (over_comp_structureMap o)).map μ.a μ.ov = z.map μ'.a μ'.ov :=
    fun z => map_map _ _ _ _ _ _ _ o.w
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact (key z).trans (congrArg (fun w => Pt.map w μ'.a μ'.ov) (map_id (B := μ'.B) z)).symm
  · intro h
    exact ⟨y', hinj ((key y').trans h.symm), map_id y'⟩

theorem grph_hk_single {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ)
    (hinj : Function.Injective fun y : μ.B.Pt => y.map μ.a μ.ov) (y : μ.B.Pt) (y' : μ'.B.Pt)
    (h : y.map μ.a μ.ov = y'.map μ'.a μ'.ov) : (graphCorrespondence₃ o).hk (Finsupp.single y' 1) = Finsupp.single y 1 := by
  have key : (y'.map o.r (over_comp_structureMap o)).map μ.a μ.ov = y'.map μ'.a μ'.ov := map_map _ _ _ _ _ _ _ o.w
  have hy : y'.map o.r (over_comp_structureMap o) = y := hinj (key.trans h.symm)
  simp only [WeightedCorrespondence.hk, Finsupp.linearCombination_single, one_smul]
  change (∑ᶠ z : {z : μ'.B.Pt // Pt.map (A := μ'.B) z (𝟙 μ'.B.M) (Category.id_comp _) = y'},
    Finsupp.single (Pt.map (A := μ'.B) z.1 o.r (over_comp_structureMap o)) ((graphCorrespondence₃ o).wt z.1)) = _
  rw [finsum_eq_single _ (⟨y', map_id y'⟩ : {z : μ'.B.Pt // z.map (𝟙 _) (Category.id_comp _) = y'})
    (fun z hz => absurd (Subtype.ext ((map_id z.1).symm.trans z.2)) hz)]
  have hw : (graphCorrespondence₃ o).wt y' = 1 := by
    unfold WeightedCorrespondence.wt
    change ∑ᶠ x : {x : Sp K ⟶ μ'.B.G // x ≫ 𝟙 μ'.B.G = Pt.gen (A := μ'.B) y'},
      (1 : LocallyConstant μ'.B.G ℤ) (x.1 (closedPoint K)) = 1
    rw [finsum_eq_single _ (⟨y'.gen, Category.comp_id _⟩ : {x : Sp K ⟶ μ'.B.G // x ≫ 𝟙 _ = y'.gen})
      (fun x hx => absurd (Subtype.ext ((Category.comp_id _).symm.trans x.2)) hx)]
    rfl
  show Finsupp.single (y'.map o.r (over_comp_structureMap o)) ((graphCorrespondence₃ o).wt y') = _
  rw [hw, hy]

theorem pre_id {X : SmallScheme₂} (s : TruncationPiece X) : s.pre (𝟙 X) = s := by
  rcases s with ⟨F, cF, Y, dj, ⟨T, T', cT, cT'⟩⟩
  simp [TruncationPiece.pre, ClosedPair.pre]

theorem grph_adm_iff {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ) (s : TruncationPiece μ.B.M) (s' : TruncationPiece μ'.B.M) :
    (graphCorrespondence₃ o).Adm s s' ↔ s'.TruncationPieceLeOver o.r s := by
  show (s'.pre (𝟙 _)).TruncationPieceLeOver o.r s ↔ _
  rw [pre_id]

end GraphCorrespondence₂
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace TraceOperatorComparison
open IntegralModel₂ MiddleDegreeVanishing ModificationOverBasic IdentityModificationPullback IdentityTraceMap GraphCorrespondence₂
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem grph_wcl_eq_id {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ) : (graphCorrespondence₃ o).weightClass Λ = DerivedArrowOver.id _ := by
  unfold WeightedCorrespondence.weightClass
  rw [LinearEquiv.symm_apply_eq]
  ext x
  rw [lcEquiv_id]
  exact Int.cast_one

theorem core {G : SmallScheme₂} {P Q : D Λ G} (φ : DerivedArrowOver (𝟙 G ≫ 𝟙 G) 0 (done Λ G) P) (hφ : φ.IsPush)
    (τE : DerivedArrowOver (𝟙 G) 0 (done Λ G) P) (htr : IsTr φ τE) (η : DerivedArrowOver (𝟙 G) 0 P Q) (W : EtaleHypercohomology (done Λ G) 0)
    (hW : W = DerivedArrowOver.id _) (ρ : DerivedArrowOver (𝟙 G) 0 (done Λ G) Q)
    (hη : φ.comp η (𝟙 G ≫ 𝟙 G) 0 = (W.comp (DerivedArrowOver.u (𝟙 G)) (𝟙 G) 0).comp ρ (𝟙 G ≫ 𝟙 G) 0) :
    τE.comp η (𝟙 G) 0 = ρ := by
  rw [isTr_one' _ (by simp) φ hφ τE htr η (by simp)]
  have t := congrArg (fun x => x.comp (DerivedArrowOver.id Q) (𝟙 G) 0 (by simp)) hη
  rw [DerivedArrowOver.comp_assoc φ η (DerivedArrowOver.id Q) (ef := 𝟙 G ≫ 𝟙 G) (fg := 𝟙 G) (efg := 𝟙 G) (a := 0) (b := 0) (c := 0)
    rfl (by simp) (by simp) (by simp) (by simp) (by simp), DerivedArrowOver.comp_id] at t
  rw [DerivedArrowOver.comp_assoc (W.comp (DerivedArrowOver.u (𝟙 G)) (𝟙 G) 0) ρ (DerivedArrowOver.id Q) (ef := 𝟙 G ≫ 𝟙 G) (fg := 𝟙 G) (efg := 𝟙 G)
    (a := 0) (b := 0) (c := 0) rfl (by simp) (by simp) (by simp) (by simp) (by simp), DerivedArrowOver.comp_id, hW, DerivedArrowOver.u,
    DerivedArrowOver.cst_id, DerivedArrowOver.id_comp, DerivedArrowOver.id_comp] at t
  exact t

theorem isT_ex {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ) : ∃ τ, (graphCorrespondence₃ o).IsWeightedTrace Λ τ := by
  have hp := derivedPushArrow_push ((graphCorrespondence₃ o).e ≫ (graphCorrespondence₃ o).d₂) (bounded_single₂ (Λ := Λ) (one Λ (graphCorrespondence₃ o).E))
  obtain ⟨τE, hτE, -⟩ := exists_isTr ((graphCorrespondence₃ o).e ≫ (graphCorrespondence₃ o).d₂) hp
  obtain ⟨η, hη⟩ := (hp.bij (𝟙 _) ((graphCorrespondence₃ o).e ≫ (graphCorrespondence₃ o).d₂) (by simp) 0 0 (by simp)
    (chosenDerivedPush (graphCorrespondence₃ o).d₂ (done Λ (graphCorrespondence₃ o).C.G))).2
    ((((graphCorrespondence₃ o).weightClass Λ).comp (DerivedArrowOver.u (graphCorrespondence₃ o).e) (graphCorrespondence₃ o).e 0).comp (derivedPushArrow (graphCorrespondence₃ o).d₂ _) ((graphCorrespondence₃ o).e ≫ (graphCorrespondence₃ o).d₂) 0)
  exact ⟨_, _, _, τE, η, hp, hτE, hη, rfl⟩

theorem graph_genericTrace_eq {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ) :
    (graphCorrespondence₃ o).trG Λ = derivedPushArrow (𝟙 μ'.B.G) (done Λ μ'.B.G) := by
  obtain ⟨P, φ, τE, η, hφ, htr, hη, he⟩ := Classical.epsilon_spec (isT_ex (Λ := Λ) o)
  unfold WeightedCorrespondence.trG
  rw [he]
  exact core φ hφ τE htr η _ (grph_wcl_eq_id o) _ hη

theorem tr_eq {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ) (hpush : (μ'.B.φΨ Λ).IsPush) :
    (graphCorrespondence₃ o).tr Λ = derivedPushArrow (𝟙 μ'.B.M) (μ'.B.Ψ Λ) := by
  have hρG := derivedPushArrow_push (𝟙 μ'.B.G) (bounded_single₂ (Λ := Λ) (one Λ μ'.B.G))
  have hbij := hρG.bij μ'.B.g (μ'.B.g ≫ 𝟙 _) (by simp) 0 0 (by simp) (chosenDerivedPush (𝟙 μ'.B.M) (μ'.B.Ψ Λ))
  obtain ⟨χ0, hχ0⟩ := hbij.2 ((μ'.B.φΨ Λ).comp (derivedPushArrow (𝟙 μ'.B.M) (μ'.B.Ψ Λ)) (μ'.B.g ≫ 𝟙 _) 0)
  have t : (derivedPushArrow (𝟙 μ'.B.G) (done Λ μ'.B.G)).comp χ0 μ'.B.g 0 =
      (μ'.B.φΨ Λ).comp (derivedPushArrow (𝟙 μ'.B.M) (μ'.B.Ψ Λ)) μ'.B.g 0 := by
    have t := congrArg (fun x => x.comp (DerivedArrowOver.id (chosenDerivedPush (𝟙 μ'.B.M) (μ'.B.Ψ Λ))) μ'.B.g 0 (by simp)) hχ0
    rw [DerivedArrowOver.comp_assoc (derivedPushArrow _ _) χ0 (DerivedArrowOver.id _) (ef := μ'.B.g ≫ 𝟙 _) (fg := μ'.B.g) (efg := μ'.B.g)
      (a := 0) (b := 0) (c := 0) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), DerivedArrowOver.comp_id,
      DerivedArrowOver.comp_assoc (μ'.B.φΨ Λ) (derivedPushArrow _ _) (DerivedArrowOver.id _) (ef := μ'.B.g ≫ 𝟙 _) (fg := 𝟙 _) (efg := μ'.B.g)
      (a := 0) (b := 0) (c := 0) rfl (by simp) (by simp) (by simp) (by simp) (by simp), DerivedArrowOver.comp_id] at t
    exact t
  have key : ∀ τ, (∃ χ : DerivedArrowOver μ'.B.g 0 (chosenDerivedPush (graphCorrespondence₃ o).d₂ (done Λ (graphCorrespondence₃ o).C.G)) ((graphCorrespondence₃ o).PP Λ),
      (derivedPushArrow (graphCorrespondence₃ o).d₂ (done Λ (graphCorrespondence₃ o).C.G)).comp χ ((graphCorrespondence₃ o).C.g ≫ (graphCorrespondence₃ o).c₂) 0 (graphCorrespondence₃ o).w₂ =
        ((graphCorrespondence₃ o).C.φΨ Λ).comp (derivedPushArrow (graphCorrespondence₃ o).c₂ ((graphCorrespondence₃ o).C.Ψ Λ)) ((graphCorrespondence₃ o).C.g ≫ (graphCorrespondence₃ o).c₂) 0 ∧
      (μ'.B.φΨ Λ).comp τ μ'.B.g 0 = ((graphCorrespondence₃ o).trG Λ).comp χ μ'.B.g 0) →
      τ = derivedPushArrow (𝟙 μ'.B.M) (μ'.B.Ψ Λ) := by
    rintro τ ⟨χ, h1, h2⟩
    have hχ : χ = χ0 := hbij.1 (h1.trans hχ0.symm)
    subst hχ
    have h3 : (μ'.B.φΨ Λ).comp τ μ'.B.g 0 = (μ'.B.φΨ Λ).comp (derivedPushArrow (𝟙 μ'.B.M) (μ'.B.Ψ Λ)) μ'.B.g 0 := by
      rw [h2, graph_genericTrace_eq]; exact t
    exact (hpush.bij (𝟙 _) μ'.B.g (by simp) 0 0 (by simp) _).1 h3
  have ex : ∃ τ : DerivedArrowOver (𝟙 μ'.B.M) 0 (μ'.B.Ψ Λ) ((graphCorrespondence₃ o).PP Λ), ∃ χ : DerivedArrowOver μ'.B.g 0 (chosenDerivedPush (graphCorrespondence₃ o).d₂ (done Λ (graphCorrespondence₃ o).C.G)) ((graphCorrespondence₃ o).PP Λ),
      (derivedPushArrow (graphCorrespondence₃ o).d₂ (done Λ (graphCorrespondence₃ o).C.G)).comp χ ((graphCorrespondence₃ o).C.g ≫ (graphCorrespondence₃ o).c₂) 0 (graphCorrespondence₃ o).w₂ =
        ((graphCorrespondence₃ o).C.φΨ Λ).comp (derivedPushArrow (graphCorrespondence₃ o).c₂ ((graphCorrespondence₃ o).C.Ψ Λ)) ((graphCorrespondence₃ o).C.g ≫ (graphCorrespondence₃ o).c₂) 0 ∧
      (μ'.B.φΨ Λ).comp τ μ'.B.g 0 = ((graphCorrespondence₃ o).trG Λ).comp χ μ'.B.g 0 :=
    ⟨derivedPushArrow (𝟙 μ'.B.M) (μ'.B.Ψ Λ), χ0, hχ0, by rw [graph_genericTrace_eq]; exact t.symm⟩
  unfold WeightedCorrespondence.tr
  exact key _ (Classical.epsilon_spec ex)

theorem op_eq (hpc : PieceCalculus Λ) {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ) (hpush : (μ'.B.φΨ Λ).IsPush)
    (hb : Bdd (μ'.B.Ψ Λ)) (s : TruncationPiece μ.B.M) (s' : TruncationPiece μ'.B.M) (b : ℤ) :
    (graphCorrespondence₃ o).op Λ s s' b = o.pul s s' b := by
  have hL := act_bij (hpc.push s' (derivedPushArrow (𝟙 μ'.B.M) (μ'.B.Ψ Λ)) (universalPushforwardBaseChange_integral _) hb (derivedPushArrow_push _ hb)) b
  rw [pre_id] at hL
  have key : ∀ y z, (graphCorrespondence₃ o).IsOp Λ s s' b y z ↔ z = o.pul s s' b y := by
    intro y z
    change (∃ w : EtaleHypercohomology (s'.ob (chosenDerivedPush (𝟙 μ'.B.M) (μ'.B.Ψ Λ))) b,
      (TruncationPiece.lo (s'.pre (𝟙 μ'.B.M)) s' (derivedPushArrow (𝟙 μ'.B.M) (μ'.B.Ψ Λ))).act w b =
        (TruncationPiece.lo (s'.pre (𝟙 μ'.B.M)) s (psi Λ o.r o.d o.wd)).act y b ∧
      (TruncationPiece.lo s' s' ((graphCorrespondence₃ o).tr Λ)).act w b = z) ↔ z = (TruncationPiece.lo s' s (psi Λ o.r o.d o.wd)).act y b
    rw [tr_eq o hpush, pre_id]
    constructor
    · rintro ⟨w, h1, h2⟩; rw [← h2]; exact h1
    · rintro rfl
      obtain ⟨w, hw⟩ := hL.2 ((TruncationPiece.lo s' s (psi Λ o.r o.d o.wd)).act y b)
      exact ⟨w, hw, hw⟩
  have hs := Classical.epsilon_spec (p := fun T : HS Λ μ.B s b →ₗ[Λ] HS Λ μ'.B s' b =>
    ∀ y, (graphCorrespondence₃ o).IsOp Λ s s' b y (T y)) ⟨o.pul s s' b, fun y => (key y _).2 rfl⟩
  ext y
  exact (key y _).1 (hs y)

end TraceOperatorComparison
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace DivisibilityGluing
open FlatTorsionFree

variable {O : Type} [CommRing O] [IsDomain O]

omit [IsDomain O] in
theorem restrict_constOn {Z : SmallScheme₂} (f : Z ⟶ Sp O) {V U : Z.Opens} (h : U ≤ V) (a : O) :
    Z.presheaf.map (homOfLE h).op (oV f V a) = oV f U a := by
  simp only [oV, RingHom.comp_apply, Scheme.Hom.appLE]
  rw [← CommRingCat.comp_apply, Category.assoc, ← Functor.map_comp]
  rfl

theorem eq_zero_of_const_mul_eq_zero_of_flat {Z : SmallScheme₂} (f : Z ⟶ Sp O) [Flat f] (V : Z.Opens) {a : O} (ha : a ≠ 0) (s : Γ(Z, V))
    (hs : oV f V a * s = 0) : s = 0 := by
  let ι := {U : Z.affineOpens // U.1 ≤ V}
  refine Z.sheaf.eq_of_locally_eq' (fun i : ι => i.1.1) V (fun i => homOfLE i.2) ?_ s 0 fun i => ?_
  · intro x hx
    obtain ⟨U, hU, hxU, hUV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 Z.isBasis_affineOpens hx
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨⟨U, hU⟩, hUV⟩, hxU⟩
  · rw [map_zero]
    refine torsionFree_sections_of_flat f i.1 a _ ha ?_
    have := congrArg (Z.presheaf.map (homOfLE i.2).op) hs
    rw [map_mul, map_zero, restrict_constOn] at this
    exact this

theorem glue_div {Z : SmallScheme₂} (f : Z ⟶ Sp O) [Flat f] {ι : Type} (U : ι → Z.Opens) (Y : Z.Opens) (hU : ∀ i, U i ≤ Y)
    {u : O} (hu : u ≠ 0) (δ : Γ(Z, Y)) (hd : ∀ i, oV f (U i) u ∣ Z.presheaf.map (homOfLE (hU i)).op δ) :
    ∃ x : Γ(Z, iSup U), oV f (iSup U) u * x = Z.presheaf.map (homOfLE (iSup_le hU)).op δ := by
  choose y hy using hd
  have hc0 : ∀ i j, Z.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (y i) =
      Z.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (y j) := by
    intro i j
    refine sub_eq_zero.1 (eq_zero_of_const_mul_eq_zero_of_flat f _ hu _ ?_)
    have h1 : oV f (U i ⊓ U j) u * Z.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (y i) =
        Z.presheaf.map (homOfLE ((inf_le_left : U i ⊓ U j ≤ U i).trans (hU i))).op δ := by
      rw [← restrict_constOn f (inf_le_left : U i ⊓ U j ≤ U i), ← map_mul, ← hy i, ← CommRingCat.comp_apply,
        ← Functor.map_comp]; rfl
    have h2 : oV f (U i ⊓ U j) u * Z.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (y j) =
        Z.presheaf.map (homOfLE ((inf_le_left : U i ⊓ U j ≤ U i).trans (hU i))).op δ := by
      rw [← restrict_constOn f (inf_le_right : U i ⊓ U j ≤ U j), ← map_mul, ← hy j, ← CommRingCat.comp_apply,
        ← Functor.map_comp]; rfl
    rw [mul_sub, h1, h2, sub_self]
  have hc : TopCat.Presheaf.IsCompatible Z.sheaf.1 U y := fun i j => hc0 i j
  obtain ⟨x, hx, -⟩ := Z.sheaf.existsUnique_gluing U y hc
  let x' : Γ(Z, iSup U) := x
  have hxi : ∀ i, Z.presheaf.map (homOfLE (le_iSup U i)).op x' = y i := hx
  refine ⟨x', Z.sheaf.eq_of_locally_eq U _ _ fun i => ?_⟩
  have e : Z.presheaf.map (homOfLE (le_iSup U i)).op (oV f (iSup U) u * x') =
      Z.presheaf.map (homOfLE (le_iSup U i)).op (Z.presheaf.map (homOfLE (iSup_le hU)).op δ) := by
    rw [map_mul, restrict_constOn, hxi, ← CommRingCat.comp_apply, ← Functor.map_comp, ← hy i]
    rfl
  exact e

end DivisibilityGluing
end NearbyCycles
end
end
