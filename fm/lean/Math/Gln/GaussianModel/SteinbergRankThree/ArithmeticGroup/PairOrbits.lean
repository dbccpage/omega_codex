import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Orbits.Main

namespace SteinbergRankThree

variable [Datum]

theorem Γ.far_or_near (g : G) : (∀ s s', (g, s, s') ∈ closure (Set.range fun p : Γ × Γ => (toG p.2 * g * (toG p.1)⁻¹, toSL p.1, toSL p.2))) ∨
    ∃ γ h, toG γ * h = g ∧ ∀ s, (h, s) ∈ closure (Set.range fun δ : Γ => (toG δ * h * (toG δ)⁻¹, toSL δ)) :=
  (em' (IsNearlyCentralTranslate g)).imp (fun far _ _ => denseRange_pair far _) fun near => let ⟨γ, h⟩ := near.exists_Γ; ⟨γ⁻¹, toG γ * g, by simp, h.mem_closure⟩

end SteinbergRankThree
