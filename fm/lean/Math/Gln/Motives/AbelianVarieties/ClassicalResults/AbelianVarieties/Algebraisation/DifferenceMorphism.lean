import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Sections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.ReducedPerfectField

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian MvPolynomial
open ShtukaTheory.Abelian (Same)
open VersalFamily (sp PP IsCoords)
open AppellHumbert₂ (In val CPt)
open AppellHumbert₂.Sections

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DifferenceMorphism
variable {T : Scheme.{0}} {n : ℕ}

def ev (x : CPt T) (U : T.Opens) (h : In x U) : Γ(T, U) →+* ℂ :=
  (x.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom

theorem val_eq_ev {x : CPt T} {U : T.Opens} (h : In x U) (a : Γ(T, U)) : val x U a = ev x U h a := dite_eq_left h

theorem DifferenceMorphismMembership.mono {x : CPt T} {U V : T.Opens} (e : U ≤ V) (h : In x U) : In x V := (in_iff _ _).2 (e ((in_iff _ _).1 h))

theorem val_res {x : CPt T} {U V : T.Opens} (e : U ≤ V) (h : In x U) (a : Γ(T, V)) :
    val x U (T.presheaf.map (homOfLE e).op a) = val x V a := by
  rw [val_eq_ev h, val_eq_ev (DifferenceMorphismMembership.mono e h)]
  exact congrArg (fun φ : Γ(T, V) ⟶ Γ(Spec (CommRingCat.of ℂ), ⊤) => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (φ a))
    (x.map_appLE h (homOfLE e).op)

theorem val_specMap {R : Type} [CommRing R] (ψ : R →+* ℂ) (b : R) :
    val (sp ψ) ⊤ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv b) = ψ b := by
  rw [val_eq_ev (in_top _)]
  have h1 : (sp ψ).appLE ⊤ ⊤ (in_top _) = (sp ψ).appTop := Scheme.Hom.appLE_eq_app _
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (sp ψ).appLE ⊤ ⊤ (in_top _) ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom =
      CommRingCat.ofHom ψ := by
    rw [h1, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of ℂ => φ.hom b) h2

theorem exists_const (t : T ⟶ Spec (.of ℂ)) (U : T.Opens) : ∃ κ : ℂ →+* Γ(T, U),
    ∀ x : CPt T, x ≫ t = 𝟙 _ → In x U → ∀ c, val x U (κ c) = c := by
  refine ⟨((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ t.app ⊤ ≫ T.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom,
    fun x hx hU c => ?_⟩
  have h1 := val_comp x t ⊤ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)
  have h2 : x ≫ t = sp (RingHom.id ℂ) := hx.trans (Spec.map_id _).symm
  rw [h2, val_specMap] at h1
  exact (val_res (le_top : U ≤ ⊤) hU _).trans h1.symm

theorem exists_chart {R : Type} [CommRing R] (c : Spec (.of R) ⟶ T) [IsOpenImmersion c] (b : R) :
    ∃ a : Γ(T, c.opensRange), ∀ ψ : R →+* ℂ, val (sp ψ ≫ c) c.opensRange a = ψ b := by
  have := c.isIso_app c.opensRange le_rfl
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (c.app c.opensRange)).2
    ((Spec (.of R)).presheaf.map (homOfLE (le_top : c ⁻¹ᵁ c.opensRange ≤ ⊤)).op ((Scheme.ΓSpecIso (CommRingCat.of R)).inv b))
  refine ⟨a, fun ψ => ?_⟩
  have hi : In (sp ψ) (c ⁻¹ᵁ c.opensRange) := fun p _ => ⟨sp ψ p, rfl⟩
  rw [val_comp, ha, val_res _ hi, val_specMap]

theorem exists_local (y : T ⟶ PP ℂ n) (x : CPt T) {P : Fin (n + 1) → ℂ} (h : IsCoords (x ≫ y) P) :
    ∃ (U : T.Opens) (a : Fin (n + 1) → Γ(T, U)), In x U ∧ ∀ x' : CPt T, In x' U → IsCoords (x' ≫ y) fun j => val x' U (a j) := by
  obtain ⟨i, ψ, e, -, -⟩ := h
  set c := Proj.awayι (homogeneousSubmodule (Fin (n + 1)) ℂ) (X i) (ProjSpace.X_mem_one ℂ n i) one_pos with hc
  choose a ha using fun j => exists_chart c (ProjSpace.ratio ℂ n i j)
  refine ⟨y ⁻¹ᵁ c.opensRange, fun j => y.app _ (a j), ?_, fun x' hx' => ?_⟩
  · change In (x ≫ y) c.opensRange
    rw [e]
    exact (in_iff _ _).2 ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
  · have h1 : In (x' ≫ y) c.opensRange := hx'
    have h2 : Set.range (x' ≫ y) ⊆ Set.range c := by
      rintro _ ⟨z, rfl⟩
      exact h1 (Set.mem_univ z)
    obtain ⟨χ, hχ⟩ := Spec.map_surjective (IsOpenImmersion.lift c (x' ≫ y) h2)
    have h3 : x' ≫ y = sp χ.hom ≫ c := by
      rw [← IsOpenImmersion.lift_fac c (x' ≫ y) h2, ← hχ]
      rfl
    have h4 : ∀ j, val x' (y ⁻¹ᵁ c.opensRange) (y.app _ (a j)) = χ.hom (ProjSpace.ratio ℂ n i j) := fun j => by
      rw [← val_comp, h3, ha]
    refine ⟨i, χ.hom, h3, ?_, fun j => ?_⟩
    · simp only [h4, ProjSpace.ratio_self, map_one, isUnit_one]
    · simp only [h4, ProjSpace.ratio_self, map_one, mul_one]

theorem exists_factor {Y Z : Scheme.{0}} (t : T ⟶ Spec (.of ℂ)) [IsReduced T] [LocallyOfFiniteType t] (φ : T ⟶ Y) (ι : Z ⟶ Y)
    [IsClosedImmersion ι] (h : ∀ x : CPt T, x ≫ t = 𝟙 _ → ∃ z, z ≫ ι = x ≫ φ) : ∃ δ : T ⟶ Z, δ ≫ ι = φ := by
  have : JacobsonSpace T := LocallyOfFiniteType.jacobsonSpace t
  have : Surjective (pullback.fst φ ι) := by
    refine ⟨Set.range_eq_univ.1 (Set.eq_univ_of_univ_subset ?_)⟩
    rw [← closure_closedPoints, (pullback.fst φ ι).isClosedEmbedding.isClosed_range.closure_subset_iff]
    intro p hp
    obtain ⟨x, hx⟩ := exists_over_hom_base_closedPoint_eq_of_isClosed_singleton ℂ t p hp
    obtain ⟨z, hz⟩ := h x.left (Over.w x)
    refine ⟨pullback.lift _ _ hz.symm (IsLocalRing.closedPoint ℂ), ?_⟩
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans
      ((congrArg (fun u : CPt T => u (IsLocalRing.closedPoint ℂ)) (pullback.lift_fst _ _ hz.symm)).trans hx)
  have := isIso_of_isClosedImmersion_of_surjective (pullback.fst φ ι)
  exact ⟨inv (pullback.fst φ ι) ≫ pullback.snd φ ι, by rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

variable {V : Type} [AddCommGroup V] {P : V → Fin (n + 1) → ℂ}

theorem exists_ne (I : Image P) (z : V) : ∃ j, P z j ≠ 0 := by
  obtain ⟨i, -, -, h, -⟩ := I.coords z
  exact ⟨i, h.ne_zero⟩

theorem pt_sub (hc : VersalFamily.LCoords) (I : Image P) (hP : SubLaw P) {z z' w w' : V} (hz : I.pt z' = I.pt z) (hw : I.pt w' = I.pt w) :
    (I.pt (z' - w')).1 ≫ I.ι = (I.pt (z - w)).1 ≫ I.ι := by
  have key := (hc ℂ ℂ n).2.2.2
  obtain ⟨s, hs⟩ := (key _ _ _ _ (hz ▸ I.coords z') (I.coords z) rfl).1 rfl
  obtain ⟨t, ht⟩ := (key _ _ _ _ (hw ▸ I.coords w') (I.coords w) rfl).1 rfl
  obtain ⟨G, c, a, b, h0, hG⟩ := hP z w
  have h1 : ∀ j, c z' w' * P (z' - w') j = (s : ℂ) ^ a * (t : ℂ) ^ b * c z w * P (z - w) j := fun j => by
    have := hG z' w' 1 1 j
    rw [one_smul, one_smul, hs, ht, hG, one_pow, one_pow, one_mul, one_mul] at this
    exact this.symm
  have h2 : (s : ℂ) ^ a * (t : ℂ) ^ b * c z w ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ s.ne_zero) (pow_ne_zero _ t.ne_zero)) h0
  obtain ⟨j, hj⟩ := exists_ne I (z - w)
  have h3 : c z' w' ≠ 0 := left_ne_zero_of_mul (h1 j ▸ mul_ne_zero h2 hj)
  refine (key _ _ _ _ (I.coords _) (I.coords _) ?_).2 ⟨Units.mk0 _ (mul_ne_zero (inv_ne_zero h3) h2), funext fun j => ?_⟩
  · rw [Category.assoc, Category.assoc, (I.pt _).2, (I.pt _).2]
  · rw [Units.val_mk0, Pi.smul_apply, smul_eq_mul, mul_assoc, ← h1, inv_mul_cancel_left₀ h3]

theorem exists_sub (hc : VersalFamily.LCoords) (I : Image P) (hP : SubLaw P) (t : T ⟶ Spec (.of ℂ)) (p q : T ⟶ I.Z)
    (z w : SchemeHomOver (𝟙 _) t → V) (hz : ∀ x, (I.pt (z x)).1 = x.1 ≫ p) (hw : ∀ x, (I.pt (w x)).1 = x.1 ≫ q)
    (x : SchemeHomOver (𝟙 _) t) : ∃ (U : T.Opens) (r : Fin (n + 1) → Γ(T, U)), In x.1 U ∧
      ∀ y : SchemeHomOver (𝟙 _) t, In y.1 U → Same (fun j => val y.1 U (r j)) (P (z y - w y)) := by
  have key := (hc ℂ ℂ n).2.2.2
  have cz : ∀ y, IsCoords (y.1 ≫ p ≫ I.ι) (P (z y)) := fun y => by
    rw [← Category.assoc, ← hz]; exact I.coords _
  have cw : ∀ y, IsCoords (y.1 ≫ q ≫ I.ι) (P (w y)) := fun y => by
    rw [← Category.assoc, ← hw]; exact I.coords _
  obtain ⟨U₁, a₁, x₁, h₁⟩ := exists_local _ _ (cz x)
  obtain ⟨U₂, a₂, x₂, h₂⟩ := exists_local _ _ (cw x)
  obtain ⟨κ, hκ⟩ := exists_const t (U₁ ⊓ U₂)
  obtain ⟨G, c, a, b, h0, hG⟩ := hP (z x) (w x)
  let r : Fin (n + 1) → Γ(T, U₁ ⊓ U₂) := fun j => eval₂ κ (Sum.elim
    (fun i => T.presheaf.map (homOfLE inf_le_left).op (a₁ i)) fun i => T.presheaf.map (homOfLE inf_le_right).op (a₂ i)) (G j)
  have hr : ∀ y : SchemeHomOver (𝟙 _) t, In y.1 (U₁ ⊓ U₂) → ∃ e : ℂ, e ≠ 0 ∧
      ∀ j, val y.1 (U₁ ⊓ U₂) (r j) = e * c (z y) (w y) * P (z y - w y) j := fun y hy => by
    obtain ⟨s, hs⟩ := (key _ _ _ _ (h₁ y.1 (DifferenceMorphismMembership.mono inf_le_left hy)) (cz y) rfl).1 rfl
    obtain ⟨u, hu⟩ := (key _ _ _ _ (h₂ y.1 (DifferenceMorphismMembership.mono inf_le_right hy)) (cw y) rfl).1 rfl
    refine ⟨(s : ℂ) ^ a * (u : ℂ) ^ b, mul_ne_zero (pow_ne_zero _ s.ne_zero) (pow_ne_zero _ u.ne_zero), fun j => ?_⟩
    have e1 : (ev y.1 _ hy).comp κ = RingHom.id ℂ := RingHom.ext fun k => (val_eq_ev hy _).symm.trans (hκ y.1 y.2 hy k)
    rw [← hG, ← hs, ← hu, val_eq_ev hy, eval₂_comp_left, e1, ← eval₂_id]
    congr 1
    funext i
    rcases i with i | i
    · exact (val_eq_ev hy _).symm.trans (val_res _ hy _)
    · exact (val_eq_ev hy _).symm.trans (val_res _ hy _)
  have hx : In x.1 (U₁ ⊓ U₂) := (in_iff _ _).2 ⟨(in_iff _ _).1 x₁, (in_iff _ _).1 x₂⟩
  obtain ⟨j₀, hj⟩ := exists_ne I (z x - w x)
  refine ⟨T.basicOpen (r j₀), fun j => T.presheaf.map (homOfLE (T.basicOpen_le _)).op (r j), ?_, fun y hy => ?_⟩
  · obtain ⟨e, he, h⟩ := hr x hx
    rw [← val_ne_iff hx, h]
    exact mul_ne_zero (mul_ne_zero he h0) hj
  · have hy' := DifferenceMorphismMembership.mono (T.basicOpen_le _) hy
    obtain ⟨e, -, h⟩ := hr y hy'
    refine ⟨fun h' => (val_ne_iff hy' _).2 hy ((val_res _ hy _).symm.trans (congrFun h' j₀)), e * c (z y) (w y), funext fun j => ?_⟩
    exact (val_res _ hy _).trans (h j)

end DifferenceMorphism

open DifferenceMorphism in
theorem sSub : VersalFamily.LCoords → RegularCoordinatesMorphism → DifferenceIsMorphism := fun hc hm V _ n P I hP => by
  have := I.closed
  have := I.integral
  set f := I.ι ≫ ProjSpace.π ℂ n with hf
  have : LocallyOfFiniteType f := by rw [hf]; infer_instance
  have := GeometricallyReduced.of_isReduced_of_perfectField f
  have : IsLocallyNoetherian I.Z := LocallyOfFiniteType.isLocallyNoetherian f
  have hred : IsReduced (pullback f f) := inferInstance
  choose z hz using fun x : SchemeHomOver (𝟙 _) (pullback.fst f f ≫ f) =>
    I.surj ⟨x.1 ≫ pullback.fst f f, (Category.assoc _ _ _).trans x.2⟩
  choose w hw using fun x : SchemeHomOver (𝟙 _) (pullback.fst f f ≫ f) =>
    I.surj ⟨x.1 ≫ pullback.snd f f, (Category.assoc _ _ _).trans ((congrArg (x.1 ≫ ·) pullback.condition).symm.trans x.2)⟩
  obtain ⟨φ, hφ, hφ'⟩ := hm n _ (pullback.fst f f ≫ f) (fun x => P (z x - w x)) hred inferInstance
    (exists_sub hc I hP _ _ _ z w (fun x => congrArg Subtype.val (hz x)) fun x => congrArg Subtype.val (hw x))
  have h1 : ∀ x, (I.pt (z x - w x)).1 ≫ I.ι = x.1 ≫ φ := fun x =>
    ((hc ℂ ℂ n).2.2.2 _ _ _ _ (I.coords _) (hφ' x) (by rw [Category.assoc, Category.assoc, hφ, x.2]; exact (I.pt _).2)).2
      ⟨1, by rw [Units.val_one, one_smul]⟩
  obtain ⟨δ, hδ⟩ := exists_factor (pullback.fst f f ≫ f) φ I.ι fun x hx => ⟨_, h1 ⟨x, hx⟩⟩
  refine ⟨δ, by rw [← hφ, ← hδ, Category.assoc], fun a b => ?_⟩
  let x : SchemeHomOver (𝟙 _) (pullback.fst f f ≫ f) :=
    ⟨pullback.lift (I.pt a).1 (I.pt b).1 ((I.pt a).2.trans (I.pt b).2.symm), by rw [pullback.lift_fst_assoc]; exact (I.pt a).2⟩
  rw [← cancel_mono I.ι, Category.assoc, hδ]
  exact (h1 x).symm.trans (pt_sub hc I hP ((hz x).trans (Subtype.ext (pullback.lift_fst _ _ _)))
    ((hw x).trans (Subtype.ext (pullback.lift_snd _ _ _))))

end AbelianMotives.ClassicalResults₂.SiegelFamily
