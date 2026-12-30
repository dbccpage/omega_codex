import Gln.Reciprocity.LocalLanglands.EulerFactors.InertiaInvariants
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem

open scoped Classical
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory.InertiaInvariants₂
open WeilDeligneTheory LocalLanglandsCorrespondence
variable {x : Pt}
theorem m1_one (G : GaloisWeilCharacterProperties) (a : BoundedIrreducibleWeilCharacter x.k x.P) (z : ℂ) : (∃ n, IC x n (a.1 * nrm x.k x.P z)) ∧
    m1 x (a.1 * nrm x.k x.P z) = if IsUnramifiedIrreducible a ∧ (x.q : ℂ) ^ z = a.1 (Phi x.k x.P) then 1 else 0 := by
  obtain ⟨n, ρ, s, i, -, e⟩ := a.2
  have I : IrC x n (a.1 * nrm x.k x.P z) := ⟨_, s.tw weil z, i.tw _, by rw [character_twist_weilNormHom, e]⟩
  have T : IrC x 1 (WeilDeligneTheory.triv x.W) := ⟨1, ⟨⊥, inferInstance, fun _ _ _ => rfl⟩, irred_one _, by
    funext g; simp [WeilDeligneTheory.triv, WeilDeligneTheory.ch, subgroupExtendByZero₃]⟩
  have k := (G x n 1 _ (WeilDeligneTheory.triv x.W)).2.1 I
  refine ⟨⟨n, k.2.1⟩, ?_⟩
  have e2 : a.1 * nrm x.k x.P z * dv (WeilDeligneTheory.triv x.W) = a.1 * nrm x.k x.P z := by
    funext g
    by_cases h : g ∈ x.W
    · simp [dv, triv_mem (inv_mem h)]
    · simp [BoundedIrreducibleWeilCharacter.not_mem _ h]
  have := k.2.2.2.2 T
  rw [e2] at this
  rw [this]
  exact if_congr (triv_iff a z) rfl rfl
theorem m1_sum (G : GaloisWeilCharacterProperties) {α : Type} (f : α → GQ → ℂ) (h : ∀ c, ∃ n, IC x n (f c)) (M : Multiset α) :
    (∃ n, IC x n (M.map f).sum) ∧ m1 x (M.map f).sum = (M.map fun c => m1 x (f c)).sum := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨⟨0, (G x 0 0 0 0).2.2.1⟩, (G x 0 0 0 0).2.2.2.1⟩
  | cons a M ih =>
    obtain ⟨⟨n', h'⟩, e⟩ := ih
    obtain ⟨n, h⟩ := h a
    have k := ((G x n n' _ _).1 h).2.2.2.2.1 h'
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ⟨⟨_, k.1⟩, by rw [k.2.2, e]⟩

end LocalLanglandsTheory.InertiaInvariants₂
