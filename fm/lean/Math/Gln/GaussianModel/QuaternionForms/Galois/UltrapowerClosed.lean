import Gln.GaussianModel.QuaternionForms.Galois.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Hensel.Main
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Ultrapower

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Filter Topology Lin.Sub Op

variable {I F K : Type} [Countable I] [OpField F] [OpField K] {k : I → Type} [∀ i, OpField (k i)]

theorem algClosed_of_limit [∀ i, AlgClosed (k i)] (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (π : (∀ i, k i) →+* K) (s : Surjective π)
    (e : ∀ (g : Sym) a, g • π a = π fun i => g • a i) (r : ∀ a, Tendsto (‖a ·‖) 𝒰 (𝓝 ‖π a‖)) : AlgClosed K := by
  obtain ⟨Ω, _, Λ, t⟩ := UltraOn.exists_tensor 𝒰 (⊤ : Families fun i => lin (k i))
  have rich i := (Products.out (L := lin (k i))).rich
  have : Complete Ω := Ultra.complete Λ
  have : Products Ω := products_ultra Λ rich
  let Λ' : Nullstellensatz.SitedUltraproduct 𝒰 (fun i => lin (k i)) Ω := ⟨Λ.lim, fun Y => by
    obtain ⟨X, -, h⟩ := Λ.surjective Y
    exact ⟨X, Families.exists_support ⊤ trivial, h⟩, fun _ _ => Λ.lim_inf trivial trivial, fun f _ _ => Λ.lim_map f trivial,
    fun f _ _ => Λ.lim_comap f trivial, fun _ => Λ.tendsto_rk trivial⟩
  have : Λ'.Termwise := ⟨fun g _ _ => t.out g trivial⟩
  have iff (M : Lin) [Tensor M] [Complete M] [Products M] : Nullstellensatz.SeparablyClosed M ↔ AlgClosed (Op M) := by
    constructor
    · intro h
      obtain ⟨N, _, _, σ, c⟩ := Galois.isGalois_top.exists_closure (Products.out (L := M)).rich
      have q : (⊤ : Galois.SubField M).image σ = ⊤ := top_unique fun _ _ X _ => let ⟨Y, e⟩ := h ⟨N, σ⟩ c.1.isGalois X; ⟨Y, trivial, e⟩
      exact algClosed_op.2 (.of_image σ (by rwa [q] at c ⊢) Products.out.rich)
    · intro h E g _ _ X
      obtain ⟨Y, -, e⟩ := (algClosed_op.1 h).2 _ E.j ⊤ g.top (X := X) trivial
      exact ⟨Y, e⟩
  have : AlgClosed (Op Ω) := (iff Ω).1 (Nullstellensatz.theorem89Closed 𝒰 _ rich Ω Λ' fun i => (iff _).2 (.of_surjective toOp_surjective))
  have ex (a : ∀ i, k i) : ∃ x : Op Ω, x.graph = Λ.lim fun i => (toOp _ (a i)).graph := exists_graph.2 <| by
    rw [← Λ.lim_map _ trivial, ← Λ.lim_comap _ trivial]; simp only [graph_fst, graph_inr]; simp
  choose f gr using ex
  let α : (∀ i, k i) →+* Op Ω := .mk' ⟨⟨f, graph_inj.1 (by simp [gr, graph_one, relOfMat, Lin.Sub.ker])⟩,
    fun _ _ => graph_inj.1 (by simp [gr, graph_mul, relComp, relSymm])⟩ fun _ _ => graph_inj.1 (by simp [gr, graph_add, relComp, relProd, relSymm, relOfMat, Lin.Sub.ker])
  have rk' a : ‖α a‖ = ‖π a‖ := tendsto_nhds_unique (by
    have := Λ.tendsto_rk (X := fun i => (toOp _ (a i)).range) trivial
    simp only [rk_range, OpHom.rank_map] at this
    simp only [Op.range] at this
    rwa [Λ.lim_map _ trivial, ← gr] at this) (r a)
  let β := π.liftOfSurjective s ⟨α, fun a (h : π a = 0) => show α a = 0 by rwa [← norm_eq_zero, rk', norm_eq_zero]⟩
  have b a : β (π a) = f a := π.liftOfSurjective_comp_apply s _ a
  let ψ : K →ₒ Op Ω := ⟨β, fun g => s.forall.2 fun a => graph_inj.1 (by rw [e, b, b, graph_smul, gr, gr, t.out g trivial]; simp),
    s.forall.2 fun a => by rw [b]; exact rk' a⟩
  have onto : Surjective ψ := fun y => by
    obtain ⟨X, -, h⟩ := Λ.surjective y.graph
    choose A n using fun i => exists_null (X i)
    have : y.graph = null fun p q => ψ (π fun i => ofOp _ (A i p q)) := by
      rw [← h, ← funext n]; simp [ψ, b, gr, null, relPreimage]
    let σ := (ψ.comp (ofOp K)).toSitedFieldEmbedding
    obtain ⟨x, w⟩ := (range_graph_iff σ).1 (this ▸ null_mem (P := σ.range.toClass) fun _ _ => (range_graph_iff _).2 (by simp [σ, toOp_surjective.exists]))
    exact ⟨ofOp K x, by simpa [σ] using w⟩
  obtain ⟨χ, -, h⟩ := ψ.exists_inverse onto
  exact .of_surjective (φ := χ) fun x => ⟨ψ x, DFunLike.congr_fun h x⟩

instance UltraPower.algClosed {ι : Type} [Countable ι] (U : Ultrafilter ι) [AlgClosed F] : AlgClosed (UltraPower F U) := by
  obtain h | ⟨i, rfl⟩ := U.le_cofinite_or_eq_pure
  · have := Unbounded.of_le_cofinite h
    exact algClosed_of_limit (k := fun _ => F) U (mk U) (mk_surjective U) (smul_mk U) (tendsto_rank U)
  · exact .of_surjective (φ := diag _) ((mk_surjective _).forall.2 fun x => ⟨x i, mk_congr _ (by simp)⟩)

end GaussianFoundations.Laurent
