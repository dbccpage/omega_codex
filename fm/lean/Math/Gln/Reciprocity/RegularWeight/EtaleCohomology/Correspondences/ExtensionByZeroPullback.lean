import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.StalkCriterion
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.FiniteMorphismPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.OpenPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.NearbyCyclesUnit
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace PieceRestrictionPullbackComputation
open PushforwardActionBijective
variable {Λ : Type} [CommRing Λ]
variable {G C A Yc Y3 YA : SmallScheme₂} {i : G ⟶ C} {c₁ : C ⟶ A} {ιc : Yc ⟶ C} {ι₃ : Y3 ⟶ G} {gY₁ : Y3 ⟶ Yc}
  {q : G ⟶ YA} {ιA : YA ⟶ A}
variable {XC ΨC JC PW : D Λ C} {W ΨA : D Λ A} {X3 Pi PG : D Λ G} {MC : D Λ Yc} {M3 : D Λ Y3} {MA : D Λ YA}

theorem pullback_comp_restrict_eq (hg₁ : gY₁ ≫ ιc = ι₃ ≫ i) (a₁ : DerivedArrowOver gY₁ 0 M3 MC) (cMC : DerivedArrowOver ιc 0 MC XC) (cM3 : DerivedArrowOver ι₃ 0 M3 X3)
    (lo₁ : DerivedArrowOver i 0 X3 XC) (correspondencePullbackArrow : DerivedArrowOver (𝟙 C) 0 XC PW) (ρ : DerivedArrowOver (𝟙 C) 0 PW JC) (cPi : DerivedArrowOver i 0 PG PW)
    (D : DerivedArrowOver (𝟙 G) 0 X3 PG) (β : DerivedArrowOver (𝟙 G) 0 PG (done Λ G)) (eC : DerivedArrowOver i 0 (done Λ G) JC)
    (ha₁ : a₁.comp cMC (ι₃ ≫ i) 0 = cM3.comp lo₁ (ι₃ ≫ i) 0) (hD : D.comp cPi i 0 = lo₁.comp correspondencePullbackArrow i 0)
    (hρ : cPi.comp ρ i 0 = β.comp eC i 0) :
    a₁.comp (cMC.comp (correspondencePullbackArrow.comp ρ (𝟙 C) 0) ιc 0) (gY₁ ≫ ιc) 0 =
      ((cM3.comp D ι₃ 0).comp β ι₃ 0).comp eC (gY₁ ≫ ιc) 0 := by
  calc a₁.comp (cMC.comp (correspondencePullbackArrow.comp ρ (𝟙 C) 0) ιc 0) (gY₁ ≫ ιc) 0
      = (a₁.comp cMC (ι₃ ≫ i) 0).comp (correspondencePullbackArrow.comp ρ (𝟙 C) 0) (gY₁ ≫ ιc) 0 := (comp_assoc_degree_zero _ _ _ _ _ _ _).symm
    _ = (cM3.comp lo₁ (ι₃ ≫ i) 0).comp (correspondencePullbackArrow.comp ρ (𝟙 C) 0) (gY₁ ≫ ιc) 0 := by rw [ha₁]
    _ = cM3.comp (lo₁.comp (correspondencePullbackArrow.comp ρ (𝟙 C) 0) i 0) (gY₁ ≫ ιc) 0 := comp_assoc_degree_zero _ _ _ _ _ _ _
    _ = cM3.comp ((lo₁.comp correspondencePullbackArrow i 0).comp ρ i 0) (gY₁ ≫ ιc) 0 := by
      rw [comp_assoc_degree_zero lo₁ correspondencePullbackArrow ρ (Category.comp_id i) (Category.id_comp _) (Category.comp_id i) (Category.comp_id i)]
    _ = cM3.comp ((D.comp cPi i 0).comp ρ i 0) (gY₁ ≫ ιc) 0 := by rw [hD]
    _ = cM3.comp (D.comp (cPi.comp ρ i 0) i 0) (gY₁ ≫ ιc) 0 := by
      rw [comp_assoc_degree_zero D cPi ρ (Category.id_comp i) (Category.comp_id i) (Category.comp_id i) (Category.id_comp i)]
    _ = cM3.comp (D.comp (β.comp eC i 0) i 0) (gY₁ ≫ ιc) 0 := by rw [hρ]
    _ = cM3.comp ((D.comp β (𝟙 G) 0).comp eC i 0) (gY₁ ≫ ιc) 0 := by
      rw [comp_assoc_degree_zero D β eC (Category.id_comp _) (Category.id_comp i) (Category.id_comp i) (Category.id_comp i)]
    _ = (cM3.comp (D.comp β (𝟙 G) 0) ι₃ 0).comp eC (gY₁ ≫ ιc) 0 := (comp_assoc_degree_zero _ _ _ _ _ _ _).symm
    _ = ((cM3.comp D ι₃ 0).comp β ι₃ 0).comp eC (gY₁ ≫ ιc) 0 := by
      rw [comp_assoc_degree_zero cM3 D β (Category.comp_id ι₃) (Category.id_comp _) (Category.comp_id ι₃) (Category.comp_id ι₃)]

theorem unit_comp_restrict_eq (hg₁ : gY₁ ≫ ιc = ι₃ ≫ i) (a₁ : DerivedArrowOver gY₁ 0 M3 MC) (pwC : DerivedArrowOver ιc 0 MC ΨC) (pw3 : DerivedArrowOver ι₃ 0 M3 Pi)
    (φ₁ : DerivedArrowOver i 0 Pi ΨC) (etaC : DerivedArrowOver (𝟙 C) 0 ΨC (done Λ C)) (κ : DerivedArrowOver (𝟙 C) 0 (done Λ C) JC)
    (E : DerivedArrowOver (𝟙 G) 0 Pi (done Λ G)) (eC : DerivedArrowOver i 0 (done Λ G) JC)
    (hL1 : a₁.comp pwC (ι₃ ≫ i) 0 = pw3.comp φ₁ (ι₃ ≫ i) 0) (hE : E.comp (DerivedArrowOver.u i) i 0 = φ₁.comp etaC i 0)
    (hκ : (DerivedArrowOver.u i).comp κ i 0 = eC) :
    a₁.comp (pwC.comp (etaC.comp κ (𝟙 C) 0) ιc 0) (gY₁ ≫ ιc) 0 = (pw3.comp E ι₃ 0).comp eC (gY₁ ≫ ιc) 0 := by
  calc a₁.comp (pwC.comp (etaC.comp κ (𝟙 C) 0) ιc 0) (gY₁ ≫ ιc) 0
      = (a₁.comp pwC (ι₃ ≫ i) 0).comp (etaC.comp κ (𝟙 C) 0) (gY₁ ≫ ιc) 0 := (comp_assoc_degree_zero _ _ _ _ _ _ _).symm
    _ = (pw3.comp φ₁ (ι₃ ≫ i) 0).comp (etaC.comp κ (𝟙 C) 0) (gY₁ ≫ ιc) 0 := by rw [hL1]
    _ = pw3.comp (φ₁.comp (etaC.comp κ (𝟙 C) 0) i 0) (gY₁ ≫ ιc) 0 := comp_assoc_degree_zero _ _ _ _ _ _ _
    _ = pw3.comp ((φ₁.comp etaC i 0).comp κ i 0) (gY₁ ≫ ιc) 0 := by
      rw [comp_assoc_degree_zero φ₁ etaC κ (Category.comp_id i) (Category.id_comp _) (Category.comp_id i) (Category.comp_id i)]
    _ = pw3.comp ((E.comp (DerivedArrowOver.u i) i 0).comp κ i 0) (gY₁ ≫ ιc) 0 := by rw [hE]
    _ = pw3.comp (E.comp ((DerivedArrowOver.u i).comp κ i 0) i 0) (gY₁ ≫ ιc) 0 := by
      rw [comp_assoc_degree_zero E (DerivedArrowOver.u i) κ (Category.id_comp i) (Category.comp_id i) (Category.comp_id i) (Category.id_comp i)]
    _ = pw3.comp (E.comp eC i 0) (gY₁ ≫ ιc) 0 := by rw [hκ]
    _ = (pw3.comp E ι₃ 0).comp eC (gY₁ ≫ ιc) 0 := (comp_assoc_degree_zero _ _ _ _ _ _ _).symm

theorem arrows_agree_after_unit_comp (hq : q ≫ ιA = i ≫ c₁) (cM3 : DerivedArrowOver ι₃ 0 M3 X3) (D : DerivedArrowOver (𝟙 G) 0 X3 PG) (β : DerivedArrowOver (𝟙 G) 0 PG (done Λ G))
    (pw3 : DerivedArrowOver ι₃ 0 M3 Pi) (E : DerivedArrowOver (𝟙 G) 0 Pi (done Λ G)) (τ : DerivedArrowOver q 0 PG MA) (ω : DerivedArrowOver (𝟙 YA) 0 MA (done Λ YA))
    (pwA : DerivedArrowOver ιA 0 MA ΨA) (etaA : DerivedArrowOver (𝟙 A) 0 ΨA (done Λ A)) (etaC : DerivedArrowOver (𝟙 C) 0 ΨC (done Λ C))
    (φ₁ : DerivedArrowOver i 0 Pi ΨC) (ψ : DerivedArrowOver c₁ 0 ΨC ΨA) (cMA : DerivedArrowOver ιA 0 MA W) (cPi : DerivedArrowOver i 0 PG PW) (cW : DerivedArrowOver c₁ 0 PW W)
    (lo₁ : DerivedArrowOver i 0 X3 XC) (correspondencePullbackArrow : DerivedArrowOver (𝟙 C) 0 XC PW) (loψ : DerivedArrowOver c₁ 0 XC W) (lo₂ : DerivedArrowOver (i ≫ c₁) 0 X3 W)
    (hD : D.comp cPi i 0 = lo₁.comp correspondencePullbackArrow i 0) (hE : E.comp (DerivedArrowOver.u i) i 0 = φ₁.comp etaC i 0)
    (hpull : correspondencePullbackArrow.comp cW c₁ 0 = loψ) (hcomp : lo₁.comp loψ (i ≫ c₁) 0 = lo₂)
    (hτ : τ.comp cMA (i ≫ c₁) 0 hq = cPi.comp cW (i ≫ c₁) 0) (hτω : τ.comp ω q 0 = β.comp (DerivedArrowOver.u q) q 0)
    (hω : ω.comp (DerivedArrowOver.u ιA) ιA 0 = pwA.comp etaA ιA 0) (hψη : ψ.comp etaA c₁ 0 = etaC.comp (DerivedArrowOver.u c₁) c₁ 0)
    (hLo2 : ∀ a : DerivedArrowOver (ι₃ ≫ q) 0 M3 MA, a.comp cMA (ι₃ ≫ (i ≫ c₁)) 0 (by rw [Category.assoc, hq]) =
      cM3.comp lo₂ (ι₃ ≫ (i ≫ c₁)) 0 →
      a.comp pwA (ι₃ ≫ (i ≫ c₁)) 0 (by rw [Category.assoc, hq]) = pw3.comp (φ₁.comp ψ (i ≫ c₁) 0) (ι₃ ≫ (i ≫ c₁)) 0) :
    (cM3.comp D ι₃ 0).comp β ι₃ 0 = pw3.comp E ι₃ 0 := by
  have hqa : (ι₃ ≫ q) ≫ ιA = ι₃ ≫ (i ≫ c₁) := by rw [Category.assoc, hq]
  have ha₂ : ((cM3.comp D ι₃ 0).comp τ (ι₃ ≫ q) 0).comp cMA (ι₃ ≫ (i ≫ c₁)) 0 hqa =
      cM3.comp lo₂ (ι₃ ≫ (i ≫ c₁)) 0 := by
    calc ((cM3.comp D ι₃ 0).comp τ (ι₃ ≫ q) 0).comp cMA (ι₃ ≫ (i ≫ c₁)) 0 hqa
        = (cM3.comp D ι₃ 0).comp (τ.comp cMA (i ≫ c₁) 0 hq) (ι₃ ≫ (i ≫ c₁)) 0 := comp_assoc_degree_zero _ _ _ _ _ _ _
      _ = (cM3.comp D ι₃ 0).comp (cPi.comp cW (i ≫ c₁) 0) (ι₃ ≫ (i ≫ c₁)) 0 := by rw [hτ]
      _ = ((cM3.comp D ι₃ 0).comp cPi (ι₃ ≫ i) 0).comp cW (ι₃ ≫ (i ≫ c₁)) 0 := (comp_assoc_degree_zero _ _ _ _ _ _ _).symm
      _ = (cM3.comp (D.comp cPi i 0) (ι₃ ≫ i) 0).comp cW (ι₃ ≫ (i ≫ c₁)) 0 := by
        rw [comp_assoc_degree_zero cM3 D cPi (Category.comp_id ι₃) (Category.id_comp i) rfl rfl]
      _ = (cM3.comp (lo₁.comp correspondencePullbackArrow i 0) (ι₃ ≫ i) 0).comp cW (ι₃ ≫ (i ≫ c₁)) 0 := by rw [hD]
      _ = cM3.comp ((lo₁.comp correspondencePullbackArrow i 0).comp cW (i ≫ c₁) 0) (ι₃ ≫ (i ≫ c₁)) 0 := comp_assoc_degree_zero _ _ _ _ _ _ _
      _ = cM3.comp (lo₁.comp (correspondencePullbackArrow.comp cW c₁ 0) (i ≫ c₁) 0) (ι₃ ≫ (i ≫ c₁)) 0 := by
        rw [comp_assoc_degree_zero lo₁ correspondencePullbackArrow cW (Category.comp_id i) (Category.id_comp c₁) rfl rfl]
      _ = cM3.comp lo₂ (ι₃ ≫ (i ≫ c₁)) 0 := by rw [hpull, hcomp]
  have hL2 := hLo2 _ ha₂
  have hu : (DerivedArrowOver.u (Λ := Λ) (i ≫ c₁)).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
  apply (hu.bij ι₃ (ι₃ ≫ (i ≫ c₁)) rfl 0 0 (add_zero 0) M3).1
  show ((cM3.comp D ι₃ 0).comp β ι₃ 0).comp (DerivedArrowOver.u (i ≫ c₁)) (ι₃ ≫ (i ≫ c₁)) 0 =
    (pw3.comp E ι₃ 0).comp (DerivedArrowOver.u (i ≫ c₁)) (ι₃ ≫ (i ≫ c₁)) 0
  calc ((cM3.comp D ι₃ 0).comp β ι₃ 0).comp (DerivedArrowOver.u (i ≫ c₁)) (ι₃ ≫ (i ≫ c₁)) 0
      = ((cM3.comp D ι₃ 0).comp β ι₃ 0).comp ((DerivedArrowOver.u q).comp (DerivedArrowOver.u ιA) (i ≫ c₁) 0 hq) (ι₃ ≫ (i ≫ c₁)) 0 := by
        rw [CompositePresentationTrace.u_comp q ιA hq]
    _ = (cM3.comp D ι₃ 0).comp (β.comp ((DerivedArrowOver.u q).comp (DerivedArrowOver.u ιA) (i ≫ c₁) 0 hq) (i ≫ c₁) 0) (ι₃ ≫ (i ≫ c₁)) 0 :=
        comp_assoc_degree_zero _ _ _ _ _ _ _
    _ = (cM3.comp D ι₃ 0).comp ((β.comp (DerivedArrowOver.u q) q 0).comp (DerivedArrowOver.u ιA) (i ≫ c₁) 0) (ι₃ ≫ (i ≫ c₁)) 0 := by
        rw [comp_assoc_degree_zero β (DerivedArrowOver.u q) (DerivedArrowOver.u ιA) (Category.id_comp q) hq hq (Category.id_comp _)]
    _ = (cM3.comp D ι₃ 0).comp ((τ.comp ω q 0).comp (DerivedArrowOver.u ιA) (i ≫ c₁) 0) (ι₃ ≫ (i ≫ c₁)) 0 := by rw [hτω]
    _ = (cM3.comp D ι₃ 0).comp (τ.comp (pwA.comp etaA ιA 0) (i ≫ c₁) 0) (ι₃ ≫ (i ≫ c₁)) 0 := by
        rw [comp_assoc_degree_zero τ ω (DerivedArrowOver.u ιA) (Category.comp_id q) (Category.id_comp ιA) hq hq, hω]
    _ = (cM3.comp D ι₃ 0).comp ((τ.comp pwA (i ≫ c₁) 0).comp etaA (i ≫ c₁) 0) (ι₃ ≫ (i ≫ c₁)) 0 := by
        rw [comp_assoc_degree_zero τ pwA etaA hq (Category.comp_id ιA) (Category.comp_id _) hq]
    _ = ((cM3.comp D ι₃ 0).comp (τ.comp pwA (i ≫ c₁) 0) (ι₃ ≫ (i ≫ c₁)) 0).comp etaA (ι₃ ≫ (i ≫ c₁)) 0 :=
        (comp_assoc_degree_zero _ _ _ _ _ _ _).symm
    _ = (((cM3.comp D ι₃ 0).comp τ (ι₃ ≫ q) 0).comp pwA (ι₃ ≫ (i ≫ c₁)) 0 hqa).comp etaA (ι₃ ≫ (i ≫ c₁)) 0 := by
        rw [comp_assoc_degree_zero (cM3.comp D ι₃ 0) τ pwA rfl hq hqa rfl]
    _ = (pw3.comp (φ₁.comp ψ (i ≫ c₁) 0) (ι₃ ≫ (i ≫ c₁)) 0).comp etaA (ι₃ ≫ (i ≫ c₁)) 0 := by rw [hL2]
    _ = pw3.comp ((φ₁.comp ψ (i ≫ c₁) 0).comp etaA (i ≫ c₁) 0) (ι₃ ≫ (i ≫ c₁)) 0 := comp_assoc_degree_zero _ _ _ _ _ _ _
    _ = pw3.comp (φ₁.comp (etaC.comp (DerivedArrowOver.u c₁) c₁ 0) (i ≫ c₁) 0) (ι₃ ≫ (i ≫ c₁)) 0 := by
        rw [comp_assoc_degree_zero φ₁ ψ etaA rfl (Category.comp_id c₁) (Category.comp_id _) rfl, hψη]
    _ = pw3.comp ((φ₁.comp etaC i 0).comp (DerivedArrowOver.u c₁) (i ≫ c₁) 0) (ι₃ ≫ (i ≫ c₁)) 0 := by
        rw [comp_assoc_degree_zero φ₁ etaC (DerivedArrowOver.u c₁) (Category.comp_id i) (Category.id_comp c₁) rfl rfl]
    _ = pw3.comp ((E.comp (DerivedArrowOver.u i) i 0).comp (DerivedArrowOver.u c₁) (i ≫ c₁) 0) (ι₃ ≫ (i ≫ c₁)) 0 := by rw [hE]
    _ = pw3.comp (E.comp (DerivedArrowOver.u (i ≫ c₁)) (i ≫ c₁) 0) (ι₃ ≫ (i ≫ c₁)) 0 := by
        rw [comp_assoc_degree_zero E (DerivedArrowOver.u i) (DerivedArrowOver.u c₁) (Category.id_comp i) rfl rfl (Category.id_comp _), CompositePresentationTrace.u_comp i c₁ rfl]
    _ = (pw3.comp E ι₃ 0).comp (DerivedArrowOver.u (i ≫ c₁)) (ι₃ ≫ (i ≫ c₁)) 0 := (comp_assoc_degree_zero _ _ _ _ _ _ _).symm

theorem core [IsOpenImmersion i] (hg₁ : gY₁ ≫ ιc = ι₃ ≫ i) (hq : q ≫ ιA = i ≫ c₁) (sq : IsPullback gY₁ ι₃ ιc i)
    (cMC : DerivedArrowOver ιc 0 MC XC) (cM3 : DerivedArrowOver ι₃ 0 M3 X3) (lo₁ : DerivedArrowOver i 0 X3 XC) (correspondencePullbackArrow : DerivedArrowOver (𝟙 C) 0 XC PW)
    (ρ : DerivedArrowOver (𝟙 C) 0 PW JC) (cPi : DerivedArrowOver i 0 PG PW) (β : DerivedArrowOver (𝟙 G) 0 PG (done Λ G)) (eC : DerivedArrowOver i 0 (done Λ G) JC)
    (pwC : DerivedArrowOver ιc 0 MC ΨC) (pw3 : DerivedArrowOver ι₃ 0 M3 Pi) (φ₁ : DerivedArrowOver i 0 Pi ΨC) (etaC : DerivedArrowOver (𝟙 C) 0 ΨC (done Λ C))
    (κ : DerivedArrowOver (𝟙 C) 0 (done Λ C) JC) (τ : DerivedArrowOver q 0 PG MA) (ω : DerivedArrowOver (𝟙 YA) 0 MA (done Λ YA))
    (pwA : DerivedArrowOver ιA 0 MA ΨA) (etaA : DerivedArrowOver (𝟙 A) 0 ΨA (done Λ A)) (ψ : DerivedArrowOver c₁ 0 ΨC ΨA) (cMA : DerivedArrowOver ιA 0 MA W)
    (cW : DerivedArrowOver c₁ 0 PW W) (loψ : DerivedArrowOver c₁ 0 XC W) (lo₂ : DerivedArrowOver (i ≫ c₁) 0 X3 W)
    (hcMC : cMC.IsCartesianOfDegree) (hcM3 : cM3.IsCartesianOfDegree) (hlo₁ : lo₁.IsCartesianOfDegree) (hcPi : cPi.IsCartesianOfDegree) (heC : eC.IsExt0)
    (hρ : cPi.comp ρ i 0 = β.comp eC i 0) (hκ : (DerivedArrowOver.u i).comp κ i 0 = eC)
    (hpull : correspondencePullbackArrow.comp cW c₁ 0 = loψ) (hcomp : lo₁.comp loψ (i ≫ c₁) 0 = lo₂)
    (hτ : τ.comp cMA (i ≫ c₁) 0 hq = cPi.comp cW (i ≫ c₁) 0) (hτω : τ.comp ω q 0 = β.comp (DerivedArrowOver.u q) q 0)
    (hω : ω.comp (DerivedArrowOver.u ιA) ιA 0 = pwA.comp etaA ιA 0) (hψη : ψ.comp etaA c₁ 0 = etaC.comp (DerivedArrowOver.u c₁) c₁ 0)
    (hLo1 : ∀ a : DerivedArrowOver gY₁ 0 M3 MC, a.comp cMC (ι₃ ≫ i) 0 = cM3.comp lo₁ (ι₃ ≫ i) 0 →
      a.comp pwC (ι₃ ≫ i) 0 = pw3.comp φ₁ (ι₃ ≫ i) 0)
    (hLo2 : ∀ a : DerivedArrowOver (ι₃ ≫ q) 0 M3 MA, a.comp cMA (ι₃ ≫ (i ≫ c₁)) 0 (by rw [Category.assoc, hq]) =
      cM3.comp lo₂ (ι₃ ≫ (i ≫ c₁)) 0 →
      a.comp pwA (ι₃ ≫ (i ≫ c₁)) 0 (by rw [Category.assoc, hq]) = pw3.comp (φ₁.comp ψ (i ≫ c₁) 0) (ι₃ ≫ (i ≫ c₁)) 0) :
    cMC.comp (correspondencePullbackArrow.comp ρ (𝟙 C) 0) ιc 0 = pwC.comp (etaC.comp κ (𝟙 C) 0) ιc 0 := by
  obtain ⟨a₁, ha₁⟩ := (hcMC.bij gY₁ (ι₃ ≫ i) hg₁ 0 0 (add_zero 0) M3).2 (cM3.comp lo₁ (ι₃ ≫ i) 0)
  have ha₁' : a₁.comp cMC (ι₃ ≫ i) 0 = cM3.comp lo₁ (ι₃ ≫ i) 0 := ha₁
  have ha₁c : a₁.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp hg₁ (add_zero 0) (by rw [ha₁']; exact hcM3.comp hlo₁ _ _) hcMC
  obtain ⟨D, hD⟩ := (hcPi.bij (𝟙 G) i (Category.id_comp i) 0 0 (add_zero 0) X3).2 (lo₁.comp correspondencePullbackArrow i 0)
  have hui : (DerivedArrowOver.u (Λ := Λ) i).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
  obtain ⟨E, hE⟩ := (hui.bij (𝟙 G) i (Category.id_comp i) 0 0 (add_zero 0) Pi).2 (φ₁.comp etaC i 0)
  have hB := arrows_agree_after_unit_comp hq cM3 D β pw3 E τ ω pwA etaA etaC φ₁ ψ cMA cPi cW lo₁ correspondencePullbackArrow loψ lo₂ hD hE hpull hcomp hτ hτω hω
    hψη hLo2
  have hL := pullback_comp_restrict_eq hg₁ a₁ cMC cM3 lo₁ correspondencePullbackArrow ρ cPi D β eC ha₁' hD hρ
  have hR := unit_comp_restrict_eq hg₁ a₁ pwC pw3 φ₁ etaC κ E eC (hLo1 a₁ ha₁') hE hκ
  rw [hB] at hL
  obtain ⟨a, -, hu⟩ := heC.bij sq a₁ ha₁c 0 (pw3.comp E ι₃ 0)
  exact (hu _ hL).trans (hu _ hR).symm

end PieceRestrictionPullbackComputation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace PieceRestrictionUnitIdentity
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

theorem omega_comp_unit_eq (A : IntegralModel₂ O K) (s : TruncationPiece A.M) :
    (constantSheafToPiece Λ A s).comp (DerivedArrowOver.u s.Y.ι) s.Y.ι 0 = (pw Λ s (A.Ψ Λ)).comp (A.eta Λ) s.Y.ι 0 := by
  have hu : (DerivedArrowOver.u (Λ := Λ) s.Y.ι).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
  obtain ⟨r, hr⟩ := (hu.bij (𝟙 _) s.Y.ι (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((pw Λ s (A.Ψ Λ)).comp (A.eta Λ) s.Y.ι 0)
  exact Classical.epsilon_spec (p := fun ω : DerivedArrowOver (𝟙 s.Y.toScheme) 0 ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ)))
    (done Λ s.Y.toScheme) => ω.comp (DerivedArrowOver.u s.Y.ι) s.Y.ι 0 = (pw Λ s (A.Ψ Λ)).comp (A.eta Λ) s.Y.ι 0) ⟨r, hr⟩

end PieceRestrictionUnitIdentity

variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem pwPull (hLo : PieceRestrictionNaturality Λ) : PieceRestrictionPull Λ l := by
  intro hM hP O K _ _ _ _ _ hl hlift A γ n s _ hPB hst hAdm Γ q hq hΓ JC eC heC κC hκ ρ β τ hτ hτω hρ
  obtain ⟨hMA, -, -, hMpsi, -⟩ := hM O K hl hlift
  have hBC : Bdd (γ.C.Ψ Λ) := ⟨0, (hMA γ.C).2.2.1⟩
  have hBA : Bdd (A.Ψ Λ) := ⟨0, (hMA A).2.2.1⟩
  have hB1 : Bdd ((derivedEtalePullback Λ Γ.ι).obj (γ.C.Ψ Λ)) := (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hBC
  have hT : s.t.T' = ∅ := by rw [hst]; rfl
  have hT' : (s.pre γ.c₂).t.T' = ∅ := by
    show γ.c₂.base ⁻¹' s.t.T' = ∅
    rw [hT]; rfl
  have hT₃ : ((s.pre γ.c₂).pre Γ.ι).t.T' = ∅ := by
    show Γ.ι.base ⁻¹' (γ.c₂.base ⁻¹' s.t.T') = ∅
    rw [hT]; rfl
  have hle₁ : ((s.pre γ.c₂).pre Γ.ι).TruncationPieceLeOver Γ.ι (s.pre γ.c₂) := fun _ => ⟨id, fun h _ => ⟨h, id, id⟩⟩
  have hle₂ : ((s.pre γ.c₂).pre Γ.ι).TruncationPieceLeOver (Γ.ι ≫ γ.c₁) s := hP.le_comp hle₁ hAdm
  have hcomp := hP.comp (Γ.ι ≫ γ.c₁) rfl (add_zero 0) (DerivedArrowOver.cartesianArrow Γ.ι (γ.C.Ψ Λ)) (psi Λ γ.c₁ γ.d₁ γ.w₁) hle₁ hAdm hB1
    hBC hBA
  have hκ' : (DerivedArrowOver.u Γ.ι).comp κC Γ.ι 0 = eC := by
    have h := hκ
    unfold EtaleCohomologyTheory.IsKap at h
    rwa [DerivedArrowOver.comp_id] at h
  have hψη := NearbyCyclesUnit.psi_eta (Λ := Λ) γ.c₁ γ.d₁ γ.w₁ (hMA γ.C).2.2.2.1 (hMA A).2.2.2.1 (hMpsi γ.C A γ.c₁ γ.d₁ γ.w₁).1
  exact PieceRestrictionPullbackComputation.core (morphismRestrict_ι Γ.ι (s.pre γ.c₂).Y) hq (isPullback_morphismRestrict Γ.ι (s.pre γ.c₂).Y)
    _ _ _ _ ρ _ β eC _ _ _ _ κC τ _ _ _ _ _ _ _ _
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (hP.cartesianEtale (s.pre γ.c₂) _ hBC (DerivedArrowOver.cart_isCartesianOfDegree _ _)) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    heC hρ hκ' (PushforwardPieceComparison.correspondencePullbackArrow_spec γ s) hcomp hτ hτω (PieceRestrictionUnitIdentity.omega_comp_unit_eq A s) hψη
    (fun a ha => hLo hP hT₃ hT' hle₁ (DerivedArrowOver.cartesianArrow Γ.ι (γ.C.Ψ Λ)) hB1 hBC (Γ.ι ∣_ (s.pre γ.c₂).Y) _
      (morphismRestrict_ι Γ.ι (s.pre γ.c₂).Y) rfl a ha)
    (fun a ha => hLo hP hT₃ hT hle₂ ((DerivedArrowOver.cartesianArrow Γ.ι (γ.C.Ψ Λ)).comp (psi Λ γ.c₁ γ.d₁ γ.w₁) (Γ.ι ≫ γ.c₁) 0) hB1 hBA
      (((s.pre γ.c₂).pre Γ.ι).Y.ι ≫ q) (((s.pre γ.c₂).pre Γ.ι).Y.ι ≫ (Γ.ι ≫ γ.c₁))
      (by rw [Category.assoc, hq]) rfl a ha)

end NearbyCycles
end
end
