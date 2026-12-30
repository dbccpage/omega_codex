import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ChartAlgHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ChartPointsAgree

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HomogeneousCoords
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

abbrev AffineChartRing₂ (R : Type) [CommRing R] (n : ℕ) (i : Fin (n + 1)) : Type :=
  Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)

abbrev ch (R : Type) [CommRing R] (n : ℕ) (i : Fin (n + 1)) : Spec (.of (AffineChartRing₂ R n i)) ⟶ PP R n :=
  Proj.awayι _ (MvPolynomial.X i) (ProjSpace.X_mem_one R n i) one_pos

theorem sp_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    sp g ≫ sp f = sp (g.comp f) := by
  rw [← Spec.map_comp]; rfl

theorem ringHom_eq_of_specMap_eq₅ {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : sp f = sp g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem specMap_surjective {A B : Type} [CommRing A] [CommRing B] (u : Spec (.of B) ⟶ Spec (.of A)) : ∃ f : A →+* B, sp f = u := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective u
  exact ⟨f.hom, rfl⟩

theorem chart_π (i : Fin (n + 1)) (ψ : AffineChartRing₂ R n i →+* S) :
    (sp ψ ≫ ch R n i) ≫ ProjSpace.π R n = sp (ψ.comp (algebraMap R (AffineChartRing₂ R n i))) := by
  rw [Category.assoc, ProjSpace.awayι_comp_π]
  exact sp_comp _ _

theorem exists_coords [IsLocalRing S] (y : Spec (.of S) ⟶ PP R n) : ∃ P, IsCoords y P := by
  have htop := Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) _ (ProjSpace.irrelevant_le_span_X R n)
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (htop.ge (Set.mem_univ (y (IsLocalRing.closedPoint S))))
  have h1 := Scheme.preimage_eq_top_of_closedPoint_mem (R := .of S) y hi
  have h2 : Set.range y ⊆ Set.range (ch R n i) := by
    rintro _ ⟨z, rfl⟩
    change y z ∈ (ch R n i).opensRange
    rw [Proj.opensRange_awayι]
    exact h1.ge (Set.mem_univ z)
  obtain ⟨ψ, hψ⟩ := specMap_surjective (IsOpenImmersion.lift (ch R n i) y h2)
  refine ⟨fun j => ψ (ProjSpace.ratio R n i j), i, ψ, ?_, ?_, fun j => ?_⟩
  · rw [hψ]; exact (IsOpenImmersion.lift_fac _ _ _).symm
  · simp only [ProjSpace.ratio_self, map_one, isUnit_one]
  · simp only [ProjSpace.ratio_self, map_one, mul_one]

theorem comp_coords {T : Type} [CommRing T] (h : S →+* T) {y : Spec (.of S) ⟶ PP R n} {P : Fin (n + 1) → S} (hy : IsCoords y P) :
    IsCoords (sp h ≫ y) (h ∘ P) := by
  obtain ⟨i, ψ, rfl, hu, hψ⟩ := hy
  refine ⟨i, h.comp ψ, ?_, hu.map h, fun j => ?_⟩
  · rw [← Category.assoc, sp_comp]
  · simp only [RingHom.comp_apply, Function.comp_apply, ← map_mul, hψ]

theorem exists_point (φ : R →+* S) (P : Fin (n + 1) → S) (i : Fin (n + 1)) (hi : IsUnit (P i)) :
    ∃ y : Spec (.of S) ⟶ PP R n, y ≫ ProjSpace.π R n = sp φ ∧ IsCoords y P := by
  let _ : Algebra R S := φ.toAlgebra
  obtain ⟨u, hu⟩ := hi
  obtain ⟨ψ, hψ⟩ := ProjSpace.exists_algHom_away_apply_ratio_eq R n i (fun k => P k * ↑u⁻¹) (by simp only [← hu, Units.mul_inv])
  refine ⟨sp ψ.toRingHom ≫ ch R n i, ?_, i, ψ.toRingHom, rfl, ⟨u, hu⟩, fun j => ?_⟩
  · rw [chart_π]
    congr 1
    exact RingHom.ext fun r => ψ.commutes r
  · change ψ _ * _ = _
    rw [hψ, ← hu, Units.inv_mul_cancel_right]

theorem ratio_mul (i j l : Fin (n + 1)) :
    awayMap (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (ProjSpace.X_mem_one R n i)
        (mul_comm (MvPolynomial.X i) (MvPolynomial.X j)) (ProjSpace.ratio R n j l) *
      awayMap _ (ProjSpace.X_mem_one R n j) rfl (ProjSpace.ratio R n i j) =
    awayMap _ (ProjSpace.X_mem_one R n j) rfl (ProjSpace.ratio R n i l) :=
  FermatProofs.S_AlgebraicGeometry_ProjSpace_specMap_comp_awayInclusion_eq_of_forall_apply_ratio_mul_eq.ProjPointEq.overlapRight_ratio_mul_overlapLeft_ratio
    R n i j l

theorem cocycle {i j : Fin (n + 1)} (ψ : AffineChartRing₂ R n i →+* S) (ψ' : AffineChartRing₂ R n j →+* S) (h : sp ψ ≫ ch R n i = sp ψ' ≫ ch R n j)
    (l : Fin (n + 1)) : ψ' (ProjSpace.ratio R n j l) * ψ (ProjSpace.ratio R n i j) = ψ (ProjSpace.ratio R n i l) := by
  obtain ⟨χ, hχ⟩ := specMap_surjective (pullback.lift _ _ h ≫
    (Proj.pullbackAwayιIso _ (ProjSpace.X_mem_one R n i) one_pos (ProjSpace.X_mem_one R n j) one_pos rfl).hom)
  have h1 : χ.comp (awayMap _ (ProjSpace.X_mem_one R n j) rfl) = ψ := by
    apply ringHom_eq_of_specMap_eq₅
    rw [← sp_comp, hχ, Category.assoc, Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left, pullback.lift_fst]
  have h2 : χ.comp (awayMap _ (ProjSpace.X_mem_one R n i) (mul_comm (MvPolynomial.X i) (MvPolynomial.X j))) = ψ' := by
    apply ringHom_eq_of_specMap_eq₅
    rw [← sp_comp, hχ, Category.assoc, Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right, pullback.lift_snd]
  rw [← h1, ← h2]
  simp only [RingHom.comp_apply]
  rw [← map_mul, ratio_mul]

theorem unit_of_eq {y : Spec (.of S) ⟶ PP R n} {P P' : Fin (n + 1) → S} (h : IsCoords y P) (h' : IsCoords y P') :
    ∃ c : Sˣ, P = (c : S) • P' := by
  obtain ⟨i, ψ, rfl, ⟨u, hu⟩, hψ⟩ := h
  obtain ⟨j, ψ', e, ⟨v, hv⟩, hψ'⟩ := h'
  have hc := cocycle ψ ψ' e
  have h1 := hc i
  rw [ProjSpace.ratio_self, map_one] at h1
  obtain ⟨w, hw⟩ : IsUnit (ψ (ProjSpace.ratio R n i j)) := (IsUnit.mul_iff.mp (h1 ▸ isUnit_one)).2
  refine ⟨w * u * v⁻¹, funext fun l => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, ← hψ l, ← hψ' l, ← hc l, ← hw, ← hu, ← hv, Units.val_mul, Units.val_mul]
  linear_combination (-(ψ' (ProjSpace.ratio R n j l)) * w * u) * v.inv_mul

theorem eq_of_unit {y y' : Spec (.of S) ⟶ PP R n} {P' : Fin (n + 1) → S} (c : Sˣ) (h : IsCoords y ((c : S) • P')) (h' : IsCoords y' P')
    (e : y ≫ ProjSpace.π R n = y' ≫ ProjSpace.π R n) : y = y' := by
  obtain ⟨i, ψ, rfl, hu, hψ⟩ := h
  obtain ⟨j, ψ', rfl, hv, hψ'⟩ := h'
  have e' := ringHom_eq_of_specMap_eq₅ ((chart_π i ψ).symm.trans (e.trans (chart_π j ψ')))
  let _ : Algebra R S := (ψ.comp (algebraMap R (AffineChartRing₂ R n i))).toAlgebra
  refine ProjSpace.specMap_comp_awayInclusion_eq_of_forall_apply_ratio_mul_eq R n S ((c : S) • P') i j hu (c.isUnit.mul hv)
    { toRingHom := ψ, commutes' := fun _ => rfl } { toRingHom := ψ', commutes' := fun r => (RingHom.congr_fun e' r).symm } hψ fun l => ?_
  change ψ' _ * (c * P' j) = c * P' l
  rw [← hψ' l, mul_left_comm]

end HomogeneousCoords

open HomogeneousCoords in
theorem coords : LCoords := fun _ _ _ _ _ =>
  ⟨fun y _ => exists_coords y, fun _ _ h _ _ hy => comp_coords h hy, fun φ P ⟨i, hi⟩ => exists_point φ P i hi,
    fun _ _ _ _ h h' e => ⟨fun hy => unit_of_eq h (hy ▸ h'), fun ⟨c, hc⟩ => eq_of_unit c (hc ▸ h) h' e⟩⟩

end AbelianMotives.ClassicalResults₂.VersalFamily
