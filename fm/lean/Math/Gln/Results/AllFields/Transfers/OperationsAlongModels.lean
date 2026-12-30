import Gln.Results.AllFields.LHomomorphisms.HeckeCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts LiftsAlongModels Twist
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob twI)

theorem a_models : A_charts → A_models := by
  intro ch x ε rec H F _ _ k _ σ n ψ A h
  refine ⟨fun _ _ _ _ _ _ χ p e => Twist.has_iff H h p e χ, fun ℓ _ ι ρ θ i t => ?_, fun L _ _ _ f _ le σ' e m χ c he => ?_⟩
  · obtain ⟨g, -, w, -⟩ := (((FunctorialLifts.result x ε rec H F).2.2.2.2.1 ℓ n ι).1.models k σ).2.2 θ ρ ψ A t h
    exact ⟨fun p => ((LawsOfLifts.result.1.2.2.2.1.1.2.2.2.2.2.1 k i ℓ n ι _ (g.1 p.1)).2 A).2 (w.1 p.2.2), fun p => ⟨g.2 p.geometric, isobaric_univ H h, w.2 p.weak⟩⟩
  have R : Representations L (fun _ : Fin 1 => F) fun _ => n := ((FunctorialLifts.result x ε rec H L).2.2.2.2.2.2 1 _ _).1
  have C : Charts rec L (fun _ : Fin 1 => F) fun _ => n := ch x ε rec H L 1 _ _
  have T : LawsOfLifts.TensorLifts := LawsOfLifts.result.1.1.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨J, lies, Φ, right, left, -⟩ := st_chartOn x ε rec H L 1 (fun _ => F) (fun _ => n) f σ' (fun _ => k) (fun _ => le) (fun _ => σ) fun _ => c
  have key (r : LRes L F n →* GL (Fin m) ℂ) (s : IsAsai r 0 e) : IsFunctorialLift r (fun _ => ψ) χ ↔ ∃ Y, Has σ' χ Y ∧ Rest.TensorInduction₂.IsTensorInduction f e A Y := by
    obtain ⟨-, a, l⟩ := (((C f σ').2 J).2 (fun _ => k) (fun _ => σ) Φ (fun _ => ψ) (fun _ => A) ⟨lies, fun _ => le, fun _ => c, right, left⟩ fun _ => h).1 m r
    exact (l χ ((R.algebraic m r).1.1 ((R.asai 0 e he).2 m r s).2.1)).trans (exists_congr fun Y => and_congr_right'
      (T.1 f 1 (fun _ => k) (fun _ => le) (fun _ => A) _ m _ 0 e Y (fun _ => has_rank H h) (((a 0).2 e he).1 s)))
  refine ⟨fun ⟨r, s, l⟩ => (key r s).1 l, fun ⟨Y, y, t⟩ => ?_⟩
  have := ((LawsOfLifts.result.1.2.2.1.2.2.2.1 f k le e A).2.2 Y t).1
  rw [has_rank H y, has_rank H h, degree le σ' σ] at this
  subst this
  exact (R.asai 0 e he).1.imp fun r s => ⟨s, (key r s).2 ⟨Y, y, t⟩⟩

end SectionsAndComplements.Close.Gq
