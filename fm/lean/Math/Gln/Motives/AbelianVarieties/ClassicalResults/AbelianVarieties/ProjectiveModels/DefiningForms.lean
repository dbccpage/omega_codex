import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ProjectiveModels.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomogeneousCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ProjectiveOpenSets

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization
open VersalFamily (sp PP IsCoords)
open VersalFamily.HomogeneousCoords (AffineChartRing₂ ch chart_π ringHom_eq_of_specMap_eq₅ specMap_surjective)
open VersalFamily.ProjectiveBasicOpens (eval₂_scale)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectiveSubschemeForms
variable {R : Type} [CommRing R] {n : ℕ}

theorem exists_ideal {A Z : Scheme.{0}} (j : A ⟶ Z) [IsClosedImmersion j] {B : Type} [CommRing B] (u : Spec (.of B) ⟶ Z) :
    ∃ J : Ideal B, ∀ (S : Type) [CommRing S] (ψ : B →+* S),
      (∃ x : Spec (.of S) ⟶ A, x ≫ j = sp ψ ≫ u) ↔ ∀ a ∈ J, ψ a = 0 := by
  obtain ⟨J, e, he⟩ := IsClosedImmersion.Spec_iff.mp (inferInstance : IsClosedImmersion (pullback.snd j u))
  refine ⟨J, fun S _ ψ => ⟨fun ⟨x, hx⟩ a ha => ?_, fun h => ?_⟩⟩
  · obtain ⟨χ, hχ⟩ := specMap_surjective (A := B ⧸ J) (pullback.lift x (sp ψ) hx ≫ e.hom)
    have h1 : χ.comp (Ideal.Quotient.mk J) = ψ := by
      apply ringHom_eq_of_specMap_eq₅
      rw [← sp_comp, hχ, Category.assoc]
      exact (congrArg (pullback.lift x (sp ψ) hx ≫ ·) he.symm).trans (pullback.lift_snd _ _ _)
    rw [← h1, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · refine ⟨sp (Ideal.Quotient.lift J ψ h) ≫ e.inv ≫ pullback.fst j u, ?_⟩
    have h1 : e.inv ≫ pullback.snd j u = sp (Ideal.Quotient.mk J) := (Iso.inv_comp_eq e).mpr he
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc e.inv, h1, ← Category.assoc, sp_comp]
    rfl

def dehomogenize₃ (i : Fin (n + 1)) (F : MvPolynomial (Fin (n + 1)) R) : AffineChartRing₂ R n i :=
  eval₂ (algebraMap R (AffineChartRing₂ R n i)) (ProjSpace.ratio R n i) F

theorem mk_eq_dehomogenisation (i : Fin (n + 1)) {F : MvPolynomial (Fin (n + 1)) R} {k : ℕ} (hF : F.IsHomogeneous k)
    (h : F ∈ homogeneousSubmodule (Fin (n + 1)) R (k • 1)) :
    Away.mk (homogeneousSubmodule (Fin (n + 1)) R) (ProjSpace.X_mem_one R n i) k F h = dehomogenize₃ i F := by
  apply HomogeneousLocalization.val_injective
  let L := Localization.Away (X i : MvPolynomial (Fin (n + 1)) R)
  let v : AffineChartRing₂ R n i →+* L := algebraMap _ _
  let a : MvPolynomial (Fin (n + 1)) R →+* L := algebraMap _ _
  let w : Submonoid.powers (X i : MvPolynomial (Fin (n + 1)) R) := ⟨X i ^ 1, 1, rfl⟩
  let c : L := Localization.mk 1 w
  have h1 : v ∘ ProjSpace.ratio R n i = fun j => (a ∘ X) j * c := by
    funext j
    change Localization.mk (X j) w = Localization.mk (X j) 1 * Localization.mk 1 w
    rw [Localization.mk_mul, mul_one, one_mul]
  have h2 : v.comp (algebraMap R (AffineChartRing₂ R n i)) = a.comp C := RingHom.ext fun r => ProjSpace.val_algebraMap R n i r
  change _ = v (eval₂ _ _ _)
  rw [eval₂_comp_left, h1, h2, eval₂_scale _ _ _ hF, ← eval₂_comp_left, eval₂_eta, Away.val_mk]
  change _ = Localization.mk F 1 * Localization.mk 1 w ^ k
  rw [Localization.mk_pow, Localization.mk_mul, one_pow, mul_one, one_mul]
  congr 1
  exact Subtype.ext (by simp [w])

theorem exists_dehomogenisation_eq (i : Fin (n + 1)) (a : AffineChartRing₂ R n i) : ∃ (k : ℕ) (F : MvPolynomial (Fin (n + 1)) R), F.IsHomogeneous k ∧ dehomogenize₃ i F = a := by
  obtain ⟨k, F, hF, rfl⟩ := Away.mk_surjective _ (ProjSpace.X_mem_one R n i) a
  have h : F.IsHomogeneous k := by simpa using hF
  exact ⟨k, F, h, (mk_eq_dehomogenisation i h hF).symm⟩

theorem eval₂_coords {S : Type} [CommRing S] {i : Fin (n + 1)} (ψ : AffineChartRing₂ R n i →+* S) {φ : R →+* S} {p : Fin (n + 1) → S}
    (hφ : ψ.comp (algebraMap R (AffineChartRing₂ R n i)) = φ) (hp : ∀ l, ψ (ProjSpace.ratio R n i l) * p i = p l)
    {F : MvPolynomial (Fin (n + 1)) R} {k : ℕ} (hF : F.IsHomogeneous k) : eval₂ φ p F = ψ (dehomogenize₃ i F) * p i ^ k := by
  rw [dehomogenize₃, eval₂_comp_left, hφ, ← eval₂_scale _ _ _ hF]
  congr 1
  exact funext fun l => (hp l).symm

theorem change_chart (h : VersalFamily.LCoords) {S : Type} [CommRing S] {l : Fin (n + 1)} (i : Fin (n + 1)) (ψ : AffineChartRing₂ R n l →+* S)
    (hu : IsUnit (ψ (ProjSpace.ratio R n l i))) : ∃ χ : AffineChartRing₂ R n i →+* S, sp χ ≫ ch R n i = sp ψ ≫ ch R n l ∧
      χ.comp (algebraMap R (AffineChartRing₂ R n i)) = ψ.comp (algebraMap R (AffineChartRing₂ R n l)) ∧
      ∀ m, χ (ProjSpace.ratio R n i m) * ψ (ProjSpace.ratio R n l i) = ψ (ProjSpace.ratio R n l m) := by
  let _ : Algebra R S := (ψ.comp (algebraMap R (AffineChartRing₂ R n l))).toAlgebra
  obtain ⟨u, hu'⟩ := hu
  obtain ⟨χ, hχ⟩ := ProjSpace.exists_algHom_away_apply_ratio_eq R n i (fun m => ψ (ProjSpace.ratio R n l m) * ↑u⁻¹)
    (by simp only [← hu', Units.mul_inv])
  have h1 : χ.toRingHom.comp (algebraMap R (AffineChartRing₂ R n i)) = ψ.comp (algebraMap R (AffineChartRing₂ R n l)) := RingHom.ext fun r => χ.commutes r
  have h2 : ∀ m, χ.toRingHom (ProjSpace.ratio R n i m) * ψ (ProjSpace.ratio R n l i) = ψ (ProjSpace.ratio R n l m) := fun m => by
    change χ _ * _ = _
    rw [hχ, ← hu', Units.inv_mul_cancel_right]
  refine ⟨χ.toRingHom, ?_, h1, h2⟩
  refine ((h R S n).2.2.2 _ _ (fun m => ψ (ProjSpace.ratio R n l m)) (fun m => ψ (ProjSpace.ratio R n l m))
    ⟨i, χ.toRingHom, rfl, ⟨u, hu'⟩, h2⟩ ⟨l, ψ, rfl, ?_, fun m => ?_⟩ ?_).mpr ⟨1, by simp⟩
  · simp only [ProjSpace.ratio_self, map_one, isUnit_one]
  · simp only [ProjSpace.ratio_self, map_one, mul_one]
  · rw [chart_π, chart_π, h1]

theorem exists_forms (h : VersalFamily.LCoords) [IsNoetherianRing R] {A : Scheme.{0}} (j : A ⟶ PP R n) [IsClosedImmersion j] :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin (n + 1)) R), (∀ a, ∃ e, (G a).IsHomogeneous e) ∧
      ∀ (S : Type) [CommRing S] (φ : R →+* S) (y : Spec (.of S) ⟶ PP R n) (p : Fin (n + 1) → S), y ≫ ProjSpace.π R n = sp φ →
        IsCoords y p → ((∃ x : Spec (.of S) ⟶ A, x ≫ j = y) ↔ ∀ a, eval₂ φ p (G a) = 0) := by
  classical
  choose J hJ using fun i => exists_ideal j (ch R n i)
  have key : ∀ (i l : Fin (n + 1)) (F : MvPolynomial (Fin (n + 1)) R) (k : ℕ), F.IsHomogeneous k → dehomogenize₃ i F ∈ J i →
      ∃ m : ℕ, ProjSpace.ratio R n l i ^ m * dehomogenize₃ l F ∈ J l := by
    intro i l F k hF hi
    let q : AffineChartRing₂ R n l ⧸ J l := Ideal.Quotient.mk (J l) (ProjSpace.ratio R n l i)
    let ψ : AffineChartRing₂ R n l →+* Localization.Away q := (algebraMap (AffineChartRing₂ R n l ⧸ J l) (Localization.Away q)).comp (Ideal.Quotient.mk (J l))
    obtain ⟨χ, h1, h2, h3⟩ := change_chart h i ψ (IsLocalization.Away.algebraMap_isUnit q)
    have h4 : χ (dehomogenize₃ i F) = 0 := by
      refine (hJ i _ χ).mp ?_ _ hi
      rw [h1]
      refine (hJ l _ ψ).mpr fun a ha => ?_
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have h5 : ψ (dehomogenize₃ l F) = 0 := by
      rw [dehomogenize₃, eval₂_comp_left, eval₂_coords χ h2 (p := ψ ∘ ProjSpace.ratio R n l) h3 hF, h4, zero_mul]
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers q) (Localization.Away q) _).mp h5
    refine ⟨m, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_mul, map_pow]
    exact hm
  let T : Set (MvPolynomial (Fin (n + 1)) R) := {F | (∃ e, F.IsHomogeneous e) ∧ ∀ l, dehomogenize₃ l F ∈ J l}
  obtain ⟨t, ht, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (Fin (n + 1)) R) T).mp
    (IsNoetherian.noetherian _)
  have hmem : ∀ a : Fin t.card, (t.equivFin.symm a : MvPolynomial (Fin (n + 1)) R) ∈ T := fun a => ht (t.equivFin.symm a).2
  refine ⟨t.card, fun a => t.equivFin.symm a, fun a => (hmem a).1, ?_⟩
  rintro S _ φ _ p hy ⟨i, ψ, rfl, hu, hp⟩
  have hφ := ringHom_eq_of_specMap_eq₅ ((chart_π i ψ).symm.trans hy)
  refine (hJ i S ψ).trans ⟨fun H a => ?_, fun H a ha => ?_⟩
  · obtain ⟨⟨e, he⟩, h2⟩ := hmem a
    rw [eval₂_coords ψ hφ hp he, H _ (h2 i), zero_mul]
  · obtain ⟨k, F, hF, rfl⟩ := exists_dehomogenisation_eq i a
    choose m hm using fun l => key i l F k hF ha
    have hT : X i ^ (∑ l, m l) * F ∈ T := by
      refine ⟨⟨_, ((isHomogeneous_X R i).pow _).mul hF⟩, fun l => ?_⟩
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
      rw [dehomogenize₃, eval₂_mul, eval₂_pow, eval₂_X, hc, pow_add, mul_assoc]
      exact Ideal.mul_mem_left _ _ (hm l)
    have hle : Submodule.span (MvPolynomial (Fin (n + 1)) R) (t : Set (MvPolynomial (Fin (n + 1)) R)) ≤
        RingHom.ker (eval₂Hom φ p) := by
      refine Submodule.span_le.mpr fun b hb => ?_
      have := H (t.equivFin ⟨b, hb⟩)
      simp only [Equiv.symm_apply_apply] at this
      exact this
    have h0 : eval₂ φ p (X i ^ (∑ l, m l) * F) = 0 := hle (hspan.le (Submodule.subset_span hT))
    rw [eval₂_mul, eval₂_pow, eval₂_X, eval₂_coords ψ hφ hp hF] at h0
    exact (hu.pow k).mul_left_eq_zero.mp ((hu.pow _).mul_right_eq_zero.mp h0)

end ProjectiveSubschemeForms

theorem wCuts_of (h : VersalFamily.LCoords) : ClosedSubschemeCutOutByForms := by
  intro g N n R _ _ X j hj hπ
  obtain ⟨k, G, h1, h2⟩ := ProjectiveSubschemeForms.exists_forms h j
  exact ⟨k, G, hj, hπ, h1, h2⟩

end AbelianMotives.ClassicalResults₂.Cv
