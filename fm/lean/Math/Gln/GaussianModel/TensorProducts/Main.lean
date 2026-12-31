import Gln.GaussianModel.TensorProducts.WeilInequality.Main
import Gln.GaussianModel.TensorProducts.FibreProduct.Main
import Gln.GaussianModel.TensorProducts.Zeros.Main

namespace GaussianTensorProducts.Main
open Filter

theorem geometry : Zeros.Geometry := fun I _ _ n f two => by
  obtain ⟨P, ⟨_⟩⟩ := exists_setting n two
  choose N F v using fun i => exists_vector (f i)
  have ne : ∏ i, N i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (v i).level_ne
  refine ⟨_, .inl rfl, (Nat.infinite_setOfPred_prime.sdiff (6 * ∏ i, N i).divisors.finite_toSet).nontrivial.mono ?_⟩
  rintro q ⟨pr, out⟩
  exact ⟨pr, WeilInequalityCycles.sharp P (fun i => (v i).mono (Finset.dvd_prod_of_mem N (Finset.mem_univ i)) ne) pr fun d => out (Nat.mem_divisors.2 ⟨d, by positivity⟩)⟩

theorem riemannHypothesis : Statement.RiemannHypothesis := geometry.weak.riemannHypothesis

theorem primeSums : Statement.PrimeSums := geometry.primeSums

theorem smallRanks : Statement.SmallRanks := geometry.smallRanks

theorem symmetricPowers : Statement.SymmetricPowers := geometry.weak.symmetricPowers

end GaussianTensorProducts.Main
