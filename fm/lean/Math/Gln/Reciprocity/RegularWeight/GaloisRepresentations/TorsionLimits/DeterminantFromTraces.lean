import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.NewtonIdentities
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.ResiduesSeparateBlocks
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.PowerSums

namespace Classicality
namespace DeterminantTracePowers

theorem trace_pow_list {K : Type} [Field K] [IsAlgClosed K] {N : ℕ} (A : Matrix (Fin N) (Fin N) K) (j : ℕ) :
    (A ^ j).trace = ∑ s : Fin A.charpoly.roots.toList.length, A.charpoly.roots.toList.get s ^ j := by
  rw [DworkFamily.G.JacobiEigenspaceCharacter.tr_pow_roots]
  generalize hl : A.charpoly.roots.toList = l
  rw [← Multiset.coe_toList A.charpoly.roots, hl, Multiset.map_coe, Multiset.sum_coe]
  simpa using (Fin.sum_univ_fun_getElem l (fun x => x ^ j)).symm

theorem det_list {K : Type} [Field K] [IsAlgClosed K] {N : ℕ} (A : Matrix (Fin N) (Fin N) K) :
    NewtonIdentitiesIntegral.elemSym A.charpoly.roots.toList.get N = A.det := by
  have hlen : A.charpoly.roots.toList.length = N := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  rw [Matrix.det_eq_prod_roots_charpoly, ← Multiset.prod_toList]
  generalize A.charpoly.roots.toList = l at hlen ⊢
  have hc : (Finset.univ : Finset (Fin l.length)).card = N := by simp [hlen]
  rw [NewtonIdentitiesIntegral.elemSym, ← hc, Finset.powersetCard_self, Finset.sum_singleton]
  simp

end DeterminantTracePowers

theorem detTr_holds : Classicality.NewtonDeterminantTraceDefs.DetTr := by
  intro N
  obtain ⟨Q, hQ⟩ := NewtonIdentitiesIntegral.newton_poly N
  refine ⟨Q N, fun K _ _ _ A => ?_⟩
  have htr : (fun k => (A ^ k).trace) =
      fun j => ∑ s : Fin A.charpoly.roots.toList.length, A.charpoly.roots.toList.get s ^ j :=
    funext (DeterminantTracePowers.trace_pow_list A)
  rw [htr, hQ N le_rfl K _ A.charpoly.roots.toList.get, DeterminantTracePowers.det_list]

end Classicality
