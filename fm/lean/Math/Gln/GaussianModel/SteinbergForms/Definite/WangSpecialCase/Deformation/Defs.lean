import Gln.GaussianModel.SteinbergForms.Model.MixedCMPoints

noncomputable section

namespace SteinbergForms.Definite.Wang
open GaussianFoundations GaussianFoundations.Motives Maass RankTwoForms SteinbergRankThree.Half Theta CM SteinbergForms.Deform
open SteinbergRankThree (AdicField)

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] (num : Qbar →+* Cl)

def HasTurns (z : Hs₂) (t : (Full D)ˣ) : Prop := ∀ (α : Type) [Fintype α] (site : α → D), (∃ k, ∀ a, addrLevel ^ k • site a ∈ lattice 1) → ∀ R > (0 : ℝ),
  ∃ c, ∀ h, Model.Plain h → modulus h = 1 → ∃ B : Bounds, B.C ≤ c ∧ ∀ w ∈ Set.Icc R⁻¹ R, ∀ ν : α → ℝ, (∀ a, |ν a| ≤ R) → ∀ r : Width, r.Pos → r 0 ≤ r 1 →
    ∃ X : Deformation (Option α) K 6 B r, (∀ g u : G, G.toGc u ∈ realFactor.rotations → X.fibre (g * u) = X.fibre g) ∧
      ∀ g ∈ CM.units, g ∈ fits {column} → (∃ a : F, reducedNorm₂ g.1 = algebraMap F FullAdeleRing a) → ∀ (d : D'ˣ) (g' : G), unitAddr d * g'.1 = Full.toAddr g →
        (X.fibre g' (unitMat d)⁻¹ z).Computes ((Model.special K num (t * g) h r w).comap fun a => (site a, ν a))

variable {K num} in
theorem HasTurns.hasDeformations {z t} (H : HasTurns K num z t) : HasDeformations K num z t := fun α _ site l R o =>
  (H α site l R o).imp fun _ H h p m => (H h p m).imp fun _ H => ⟨H.1, fun w a ν b r c d => (H.2 w a ν b r c d).imp fun X H => ⟨H.1, fun g f => by
    simpa only [map_one, inv_one] using H.2 g.1 (Model.mem_units g) f ⟨1, by simp⟩ 1 (Full.toG g) (by simp)⟩⟩

end SteinbergForms.Definite.Wang
