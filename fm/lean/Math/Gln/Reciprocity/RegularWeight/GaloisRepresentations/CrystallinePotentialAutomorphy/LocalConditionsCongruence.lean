import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws

open scoped Matrix TensorProduct

noncomputable section
namespace DeRhamReciprocity.N
namespace LocalConditionCongr

variable {p n : ℕ} [Fact p.Prime] {H : Subgroup (PadicHodge.Γ p)} {ρ ρ' : PadicHodge.LRep p n}

theorem isRepL_congr (e : ∀ g ∈ H, ρ g = ρ' g) (h : PadicHodge.IsRepL H ρ) : PadicHodge.IsRepL H ρ' :=
  ⟨h.1, fun a ha b hb => by rw [← e _ (mul_mem ha hb), ← e a ha, ← e b hb]; exact h.2.1 a ha b hb,
    h.2.2.congr fun g hg => by simp only [e g hg]⟩

theorem deRham_congr₂ (e : ∀ g ∈ H, ρ g = ρ' g) (h : PadicHodge.DeR H ρ) : PadicHodge.DeR H ρ' := by
  obtain ⟨W, hW⟩ := h.2
  refine ⟨isRepL_congr e h.1, W, fun g hg => ?_⟩
  have := hW g hg
  unfold PadicHodge.act at this ⊢
  rwa [e g hg] at this

theorem hodgeTateSpace_congr₂ (e : ∀ g ∈ H, ρ g = ρ' g) (γ : PadicHodge.Γ p) (i : ℤ) : PadicHodge.HodgeTateSpace H ρ γ i = PadicHodge.HodgeTateSpace H ρ' γ i := by
  ext x
  constructor
  · intro hx
    refine ⟨fun g hg => ?_, hx.2⟩
    rw [← e g hg]
    exact hx.1 g hg
  · intro hx
    refine ⟨fun g hg => ?_, hx.2⟩
    rw [e g hg]
    exact hx.1 g hg

theorem hasHodgeTateWeights_congr (e : ∀ g ∈ H, ρ g = ρ' g) {γ : PadicHodge.Γ p} {M : Multiset ℤ} (h : PadicHodge.HasHT H ρ γ M) :
    PadicHodge.HasHT H ρ' γ M := fun i => by rw [h i, hodgeTateSpace_congr₂ e]

end LocalConditionCongr
end DeRhamReciprocity.N
