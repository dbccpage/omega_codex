import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.ImageClosureGroups
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.FrobeniusEigenvalues

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter Complex Polynomial Matrix FontaineMazurTheory.Elliptic
open GeneralLinearForms.MainStatements₂ (AllFieldsComplements unitaryMatrixEigenvalues)
open GeneralLinearForms.MainStatements₂.Classical2 (two)

namespace MainClauses.ArithmeticGeometry.Joint
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param Law
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob satI)
open Lift (U)

variable {D : Datum} {k : Fld} [NumberField k]

theorem part_iff (W : WeierstrassCurve k) [W.IsElliptic] {B : Isob k} : IsUnitaryPart (eigenvalues W) B ↔ AutomorphicTensorProduct.Unit B ∧ satI B =ᶠ[cofinite] eigenvalues W := by
  have (v : RamanujanSelberg.Pl k) : (eigenvalues W v).map (fun α : ℂ => α / ‖α‖) = eigenvalues W v :=
    (Multiset.map_congr rfl fun z m => by simp [(of_mem_eigenvalues W v z m).1]).trans (Multiset.map_id _)
  simp only [IsUnitaryPart, this]
  rfl

theorem normalised_part (T : Twists k) (W : WeierstrassCurve k) [W.IsElliptic] {B : Isob k} (h : IsUnitaryPart (eigenvalues W) B) : IsNormalised B := fun π m =>
  ((T π).2 (h.1 π m)).2.2 (.inr (((part_iff W).1 h).2.mono fun v e z hz => (of_mem_eigenvalues W v z (e ▸ Multiset.mem_bind.2 ⟨π, m, by simpa [satI] using hz⟩)).2)) π
    (Multiset.mem_singleton_self π)

theorem s_elliptic (Dc : AutomorphicFormDictionary) (M : AllFieldsComplements) (C : Law.Curves) (L : Laws) (T : Twists k) (S : Sums D k) : EllipticCurves D k := by
  refine ⟨fun W _ => ?_, fun J _ W _ B ρ h ap s => ?_⟩
  · obtain ⟨P, root, rank, -⟩ := (M.fields k).classical.elliptic W
    obtain ⟨B, same, -⟩ := (Dc.2 k).bijection.1 P
    have e : satI B =ᶠ[cofinite] eigenvalues W := same.2.trans ((root.and (eigenvalues_eq (M.free.elliptic.counts k W))).mono fun v a => a.1.trans a.2)
    have n := normalised_part T W ((part_iff W).2 ⟨same.1, e⟩)
    refine ⟨B, fun B' => (part_iff W).trans ⟨fun h => Dict.isobaric_unique (h.2.trans e.symm), fun h => h ▸ ⟨same.1, e⟩⟩, n, (((Dc.2 k).isobaric _ _ same).rank).trans rank,
      fun ρ ℓ _ ι R G a hR max => ?_⟩
    choose z f using S.frobenius
    have d := (S.single 2 ρ).1 z f
    have := d.compact
    have side {H μ} (law : HasLaw W H μ) (pick) := conjugate (image ρ) (g := fun v => toImage ρ (z v)) (y := normalisedTrace W) (d.natural.1.2 ((S.single 2 ρ).2 B a n)) (((Joint.classes S a f).and e).mono fun v b => b.1.trans b.2)
      law.follows pick (((law.group ℓ).2.2 ι R hR).2 G max).1
    by_cases cm : ∃ (e : k →+* ℂ), ∃ α, HasComplexMultiplier (W.map e) α
    · obtain ⟨e, α, cm⟩ := cm
      by_cases mem : α ∈ Set.range e
      · exact side (((C k W).2 e α cm).1 mem) fun _ h => h.2.1 rfl
      · exact side (((C k W).2 e α cm).2 mem) fun _ h => h.2.2 rfl
    · exact side ((C k W).1 fun e α h => cm ⟨e, α, h⟩) fun _ h => h.1 rfl
  · exact Set.ext_iff.1 (((L.1 k J W fun i => (h i).2.2).2.2 ap).2 _ (lawIn_family S (fun i => (h i).2.1)
      ((S.joint J _ ρ).2.2 B fun i => ⟨(h i).2.1, normalised_part T _ (h i).1⟩) fun i => ((part_iff _).1 (h i).1).2)) s

end MainClauses.ArithmeticGeometry.Joint
