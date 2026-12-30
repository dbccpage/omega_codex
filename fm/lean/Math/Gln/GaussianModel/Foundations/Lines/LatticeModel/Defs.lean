import Gln.GaussianModel.Foundations.Lines.Frame

namespace GaussianFoundations.Lines
open ENNReal NNReal
variable {Λ : Type} (L L' : Type) [CompleteLattice L] [Legs Λ L] [CompleteLattice L'] [Legs Λ L']

structure Legs.Ext extends CompleteLatticeHom L L' where
  lies_iff {S : Set Λ} {X} : Lies S (toCompleteLatticeHom X) ↔ Lies S X
  excess_eq {S : Set Λ} {X Y} : Lies S X → Lies S Y → excess S (toCompleteLatticeHom X) (toCompleteLatticeHom Y) = excess S X Y
  map_span {S : Set Λ} {K} (X) : Lies S K → toCompleteLatticeHom (span S K X) = span S (toCompleteLatticeHom K) (toCompleteLatticeHom X)

class StrongSpans : Prop where
  out {R S : Set Λ} {X K : L} : Disjoint R S → Lies (R ∪ S) X → Lies S K → ∃ W, Lies R W ∧ X ≤ W ⊔ K ∧
    ∀ W₀ ≤ W, ∀ B, Lies R W₀ → Lies R B → excess R W₀ B ≠ ∞ → ∀ η : ℝ≥0, 0 < η → ∃ C : ℝ≥0, ∀ {T} {V V' Z : L}, Disjoint (R ∪ S) T →
      Lies T V → Lies T V' → Lies (R ∪ T) Z → B ≤ Z → V' ≤ Z →
        excess (R ∪ T) (W₀ ⊓ V) Z ≤ η * excess T V V' + C * excess (R ∪ S ∪ T) (X ⊓ V) (Z ⊔ K)

namespace Legs.Ext
variable {L L'}

instance : CoeFun (Ext L L') fun _ => L → L' := ⟨fun f => f.toCompleteLatticeHom⟩

variable (f : Ext L L') {X Y : L}

@[simp] theorem le_iff : f X ≤ f Y ↔ X ≤ Y := by
  have u {L} [LegData Λ L] {X : L} : Lies .univ X := fun _ h => (h trivial).elim
  rw [← Legs.excess_eq_zero u u, f.excess_eq u u, Legs.excess_eq_zero u u]

@[simp] theorem inj : f X = f Y ↔ X = Y := by simp only [le_antisymm_iff, le_iff]

theorem isGround : IsGround (· ∈ Set.range f) where
  sSup {s} h := ⟨sSup (f ⁻¹' s), by rw [map_sSup, Set.image_preimage_eq_of_subset h]⟩
  sInf {s} h := ⟨sInf (f ⁻¹' s), by rw [map_sInf, Set.image_preimage_eq_of_subset h]⟩
  span := by rintro S _ _ l ⟨K, rfl⟩ ⟨X, rfl⟩; exact ⟨_, f.map_span X (f.lies_iff.1 l)⟩

end Legs.Ext
end GaussianFoundations.Lines
