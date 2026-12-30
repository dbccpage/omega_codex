import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.SingleSiteAutomorphism
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.ExtensionToFibres

namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations GaussianFoundations.Galois Maass Filter
open Nullstellensatz.Constants (auxiliary_comparison le_baseConstantPart)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  (Φ : HugePrime Q W)

theorem bounded_le_associatedSubfield_range : Φ.bounded ≤ Maass.old (Φ.diag.comp Φ.baseSubspaceEmb).range := by
  have old {ι : Type} [Finite ι] (X : L.Sub ι) : Φ.old X = Φ.baseSubspaceEmb X := (Φ.limit.diagPoint_apply X).symm
  refine (sInf_le fun _ _ _ => IsBounded.old : Φ.bounded ≤ Maass.old Φ.consts).trans (auxiliary_comparison (sInf_le fun ι _ C _ => exchangeable_of_dist_turn_perm_lt fun g ε e => ?_))
  obtain ⟨Ξ, -, -, p, h⟩ := Remote.exists_exact_swap g Set.countable_empty (by simp) C
  refine ⟨_, SitedFieldEmbedding.range_self _ Ξ, (dist_eq_zero.2 ?_).trans_lt e⟩
  rw [SitedFieldEmbedding.comp_apply, ← Φ.pow.lim_perm, ValuedPow.turn_lim _ (p.hom Φ.baseSubspaceEmb.toHom)]
  simp only [old, ← Galois.map_turn, h, SitedFieldEmbedding.map_perm]

theorem rich_sup_range {j : SitedFieldEmbedding L Φ.Star.Res} (h : ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), j X = ValuedField.red (Φ.diag (Φ.old X))) {E : SubField Φ.Star.Res}
    (l : E ≤ Φ.bounded.fibres) : (E ⊔ j.range).Rich := by
  have e {ι : Type} [Finite ι] (X : L.Sub ι) : ValuedField.red (Φ.diag (Φ.baseSubspaceEmb X)) = j X := by rw [h]; rfl
  obtain ⟨σ, s⟩ := (Galois.Point.Over.toPPoint (x := ValuedField.red) (i := Φ.diag.comp Φ.baseSubspaceEmb) (j := j) ⟨e⟩).exists_extends
  refine j.rich_range.hasPackingsAndSwaps_of_le_of_le le_sup_right (sup_le (l.trans (SubField.fibres_le.2 fun ι _ X b => ?_)) le_baseConstantPart)
  exact (SitedFieldEmbedding.rich_range _).value_mem_overfield s (fun _ _ _ m => have ⟨Y, _, y⟩ := m; ⟨Y, trivial, by rw [← s.eq m, ← y]; exact (e Y).symm⟩) trivial (Φ.bounded_le_associatedSubfield_range b)

end RankTwoForms.Integers.HugePrime
