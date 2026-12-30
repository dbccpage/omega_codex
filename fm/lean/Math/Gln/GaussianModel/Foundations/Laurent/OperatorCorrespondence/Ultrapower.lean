import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import Gln.GaussianModel.Foundations.Ultralimits.Sites

namespace GaussianFoundations.Laurent
open Lin.Sub Filter Topology
open Galois (SubField SitedFieldEmbedding turn)

theorem products_ultra {I : Type} [Countable I] {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {L : I → Lin} [∀ i, Tensor (L i)] {K : Lin} [Sited K]
    (Λ : Ultra 𝒰 L K) [Λ.Termwise] (r : ∀ i, (⊤ : SubField (L i)).Rich) : Products K := by
  have packing {ι : Type} [Finite ι] {Φ : ∀ i, (L i).Sub (ι ⊕ Unit)} (h : ∀ i, IsPacking (Φ i)) : IsPacking (Λ.lim Φ) := by
    have e {κ : Type} [Finite κ] {X Y : ∀ i, (L i).Sub κ} (h : ∀ i, X i = Y i) : Λ.lim X = Λ.lim Y := congrArg _ (funext h)
    exact ⟨⟨Λ.lim fun i => packBase (Φ i), by simpa using e fun i => (h i).packs.map_fst⟩, by simpa using e fun i => (h i).target,
      by simpa using e fun i => (h i).functional, by simpa using e fun i => (h i).injective⟩
  refine ⟨fun ι _ _ => ?_, fun g R ι _ Y c f _ => ?_⟩
  · choose Φ p _ using fun i => (r i).packings ι
    exact ⟨_, packing p, trivial⟩
  choose X e using fun n => Ultra.surjective Λ (Y n)
  have near (k : ℕ) i : ∃ Θ, On Rᶜ Θ ∧ IsPacking Θ ∧ ∀ n < k, dist (turn Θ (X n i)) (perm g (X n i)) ≤ 1 / (k + 1) := by
    obtain ⟨Θ, -, o, p, d⟩ := (r i).swaps g R c f (X := sigma fun n : Fin k => X n i) trivial (1 / (k + 1)) (by positivity)
    obtain ⟨θ, u, rfl⟩ := Op.exists_unit p
    rw [← Op.turnEmb_apply u, Lax.map_sigma, Lax.map_sigma, dist_sigma] at d
    exact ⟨_, o, p, fun n l => le_trans (by exact Finset.single_le_sum (f := fun n : Fin k => dist (turn θ.graph (X n i)) (perm g (X n i))) (fun _ _ => dist_nonneg) (Finset.mem_univ ⟨n, l⟩)) d.le⟩
  choose Θ o p d using near
  obtain ⟨k, l⟩ := Unbounded.out (l := (𝒰 : Filter I))
  refine ⟨Λ.lim fun i => Θ (k i) i, trivial, Λ.on_lim trivial (.of_forall fun _ => o ..), packing fun _ => p .., fun n => ?_⟩
  simpa [turn, pack, packAlong, e] using (Ultra.lim_eq_iff Λ).2 (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((l.eventually_gt_atTop n).mono fun i => d (k i) i n) (tendsto_one_div_add_atTop_nhds_zero_nat.comp l))

theorem exists_products {L : Lin} [Tensor L] (r : (⊤ : SubField L).Rich) :
    ∃ (K : Lin) (_ : Tensor K) (_ : Complete K), Products K ∧ Nonempty (SitedFieldEmbedding L K) :=
  let ⟨K, _, Λ, _⟩ := Ultra.exists_tensor (hyperfilter ℕ) fun _ => L
  ⟨K, _, Ultra.complete Λ, products_ultra Λ fun _ => r, ⟨Λ.diag, Λ.diag_perm⟩⟩

end GaussianFoundations.Laurent
