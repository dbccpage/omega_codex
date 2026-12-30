import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Defs
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField

open CharactersWithLocalConditions

noncomputable section
namespace DeRhamReciprocity.F.FiniteTowerPowers

theorem pow_mem (N : Fld) [FiniteDimensional ℚ N] (g : G) : ∃ m : ℕ, 0 < m ∧ g ^ m ∈ Gal N := by
  have := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional N
  obtain ⟨x, y, hxy, e⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => ((g ^ k : G) : G ⧸ Gal N))
  have e' : (g ^ x)⁻¹ * g ^ y ∈ Gal N := QuotientGroup.eq.1 e
  rcases lt_or_gt_of_ne hxy with h | h
  · refine ⟨y - x, by omega, ?_⟩
    have : g ^ y = g ^ x * g ^ (y - x) := by rw [← pow_add, Nat.add_sub_cancel' h.le]
    rwa [this, inv_mul_cancel_left] at e'
  · refine ⟨x - y, by omega, ?_⟩
    have e2 := inv_mem e'
    have : g ^ x = g ^ y * g ^ (x - y) := by rw [← pow_add, Nat.add_sub_cancel' h.le]
    rwa [mul_inv_rev, inv_inv, this, inv_mul_cancel_left] at e2

theorem step_fd {d : ℕ} {K K' : Fld} [FiniteDimensional ℚ K] (h : PolarisedDeformation.Step d K K') :
    FiniteDimensional ℚ K' := by
  obtain ⟨-, -, hd, hKK, ⟨ξ, hξ, hker, -⟩, -⟩ := h
  have : NeZero d := ⟨hd.ne_zero⟩
  let f : Gal K →* Multiplicative (ZMod d) := MonoidHom.mk' (fun g => ξ g) (fun a b => hξ a a.2 b b.2)
  have hk : (Gal K').subgroupOf (Gal K) = f.ker := by
    ext g
    simp only [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    exact (hker g g.2).symm
  have hr : (Gal K').relIndex (Gal K) ≠ 0 := by
    rw [Subgroup.relIndex, hk, Subgroup.index_ker]
    exact Nat.card_pos.ne'
  have hle : Gal K' ≤ Gal K := IntermediateField.fixingSubgroup_antitone hKK
  have hi : (Gal K').index ≠ 0 := by
    rw [← Subgroup.relIndex_mul_index hle]
    exact mul_ne_zero hr (WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional K).index_ne_zero
  have : (K'.fixingSubgroup).FiniteIndex := ⟨hi⟩
  have hc : IsClosed (K'.fixingSubgroup : Set G) := InfiniteGalois.fixingSubgroup_isClosed K'
  exact (InfiniteGalois.isOpen_iff_finite K').1 (Subgroup.isOpen_of_isClosed_of_finiteIndex _ hc)

theorem finiteDimensional_of_tower {L L' : Fld} (hL : FiniteDimensional ℚ L) (h : PolarisedDeformation.FieldTower₃ L L') : FiniteDimensional ℚ L' := by
  induction h with
  | refl => exact hL
  | tail _ s ih =>
    obtain ⟨d, s⟩ := s
    have := ih
    exact step_fd s

end DeRhamReciprocity.F.FiniteTowerPowers
