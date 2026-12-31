import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.CharacterGroupOrbits

set_option autoImplicit false

noncomputable section

open GeneralLinearForms.Unique (CircleCharacters IdentityComponentCentre₂ t_s t_cut)

namespace MainClauses.ArithmeticGeometry.Name

theorem s_abel : St_abel := by
  intro G G' Γ _ γ γ' S st Φ al ε η ⟨m0, _, e2, W, s, a, θ, _, o, n, ha, hθ, u⟩ hη
  obtain ⟨Q, q⟩ := (t_s G G' Γ γ γ' S st Φ al).1
  have := q.1
  have : W.Normal := ⟨fun w h g => by simpa using n g⁻¹ trivial w h⟩
  let θ' : Fin s → CircleCharacters W := fun i => .mk' (fun w => θ i w) fun w w' => ((hθ i).2.2 w w.2).1 w' w'.2
  obtain ⟨X, g, hX⟩ := CharacterGroupOrbits.first o (.mk' (fun g => a ⟨g, trivial⟩) fun g h => a.map_mul ⟨g, trivial⟩ ⟨h, trivial⟩) (fun g i => ha ⟨g, trivial⟩ i) θ' (fun i => (hθ i).1.domRestrict)
    (fun g i => MonoidHom.ext fun w => by
      show θ i (g⁻¹ * w * g⁻¹⁻¹) = θ (a ⟨g, trivial⟩ i) w
      rw [inv_inv]
      exact (((hθ i).2.2 w w.2).2 ⟨g, trivial⟩).symm)
    q.2.1 ⟨ε, m0⟩ (Subtype.ext e2) (GeneralLinearForms.Unique.AbelP.G0_le o) (fun i => (hθ i).2.1)
    (fun χ c k => by
      simp only [CharacterGroupOrbits.mon_apply]
      exact u ⟨χ, c⟩ fun x h => (congrArg χ (Subtype.ext h)).trans k) η hη
  obtain ⟨Q₁, q₁⟩ := t_cut G G' Γ γ γ' S st Φ al Q _ X q g
  have := q₁.1
  obtain ⟨Y, g₁, hY⟩ := CharacterGroupOrbits.single q₁.2.1 q₁.2.2.1 η
  obtain ⟨Q₂, q₂⟩ := t_cut G G' Γ γ γ' S st Φ al Q₁ _ Y q₁ g₁
  rw [Subgroup.ext fun x => (hY x).trans (hX x)] at q₂
  exact ⟨Q₂, q₂⟩

end MainClauses.ArithmeticGeometry.Name
