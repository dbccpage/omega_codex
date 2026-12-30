import Gln.GaussianModel.Foundations.Moduli.Matrices.Defs
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Types

namespace GaussianFoundations.Moduli.Matrices
open Galois Nullstellensatz Filter

theorem imitates_of_flat {K Ω : Lin} [Sited K] [Sited Ω] {j : SitedFieldEmbedding K Ω} (h : FlatExt j) : Imitates (⊤ : Class K) (⊤ : Class Ω) := by
  intro I ι _ _ X _ ε p
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  choose S c o using fun i => Sited.exists_fixed ((X i).reindex e)
  obtain ⟨τ, m, lim⟩ := mem_closure_iff_ultrafilter.1 (h _ (Set.countable_iUnion c))
  let a (i) : {a : Ω.Sub (Fin n) // On (⋃ i, S i) a} := ⟨(X i).reindex e, S i, Set.subset_iUnion .., c i, o i⟩
  have near (i k) := Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 (tendsto_id'.2 lim) ⟨n, .inf (.var (.inr (a i))) (.var (.inr (a k)))⟩) ε p
  obtain ⟨_, d, u, s, B, -, -, rfl⟩ := ((eventually_all.2 fun i => eventually_all.2 (near i)).and m).exists
  refine ⟨Fin n, inferInstance, fun i => B n (a i), 1, 0, one_pos, fun _ => trivial, fun i k => ?_⟩
  rw [one_mul, sub_zero, ← rk_reindex e (X i ⊓ X k)]; exact (d i k).le

end GaussianFoundations.Moduli.Matrices
