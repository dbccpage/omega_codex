import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields
import Gln.GaussianModel.MaassForms.AdicConstants.SmithNormalForm

noncomputable section

namespace SteinbergRankThree.Lam.Dim

open Half Matrix Submodule IsUltrametricDist

variable [Datum] {𝕜 : Coef} {X n B : Type} [Fintype n] [DecidableEq n] [Fintype B] (φ : (X → Cl) →ₗ[Cl] n → Cl)

structure Pivots (𝕜 : Coef) (b : B → X → Cl) (D : Finset n) (e : n → X → Cl) : Prop where
  mem (w) : e w ∈ span 𝕜.field (.range b)
  eq_zero : ∀ w ∉ D, e w = 0
  norm_le (w u) : ‖φ (e w) u‖ ≤ 1
  dual (w) : ∀ u ∈ D, φ (e w) u = if u = w then 1 else 0
  sum_eq : ∀ f ∈ span Cl (.range b), φ (∑ w, φ f w • e w) = φ f
  card_le : D.card ≤ Fintype.card B
  card_eq : LinearIndependent 𝕜.field (φ ∘ b) → D.card = Fintype.card B

theorem exists_pivots {b : B → X → Cl} (h : ∀ k u, φ (b k) u ∈ 𝕜) : ∃ D e, Pivots φ 𝕜 b D e := by
  let v (k) (u) : 𝕜.field := ⟨_, h k u⟩
  let c := (Algebra.linearMap 𝕜.field Cl).compLeft n
  obtain ⟨D, p, j, d, l, r⟩ := Maass.Adic.exists_pivots (span 𝕜.field (.range v))
  have k (w) : ∃ e ∈ span 𝕜.field (.range b), (w ∉ D → e = 0) ∧ ∀ u, φ e u = p u w := by
    by_cases m : w ∈ D
    · obtain ⟨x, e⟩ := (mem_span_range_iff_exists_fun _).1 (j.mem (Pi.single w 1))
      refine ⟨∑ k, x k • b k, sum_mem fun k _ => smul_mem _ _ (subset_span ⟨k, rfl⟩), (absurd m ·), fun u => ?_⟩
      simpa [v, Algebra.smul_def (R := 𝕜.field) (A := Cl)] using congr(($e u : Cl))
    · exact ⟨0, zero_mem _, fun _ => rfl, fun u => by rw [← r]; simp [Maass.Adic.coords, m]⟩
  choose e m z k using k
  refine ⟨D, e, m, z, fun w u => k w u ▸ j.norm_le u w, fun w u m => ?_, fun f m => ?_, d ▸ finrank_range_le_card v,
    fun i => d.trans (finrank_span_eq_card (.of_comp c i))⟩
  · have := congr(($l u w : Cl))
    rw [Maass.Adic.coords, diagonal_mul] at this
    simpa [k, m, diagonal_apply, apply_ite] using this
  · induction m using span_induction with
    | mem f m =>
      obtain ⟨a, rfl⟩ := m
      ext u; simpa [k, mulVec, dotProduct, v, mul_comm] using congr(($(j.fix _ (subset_span ⟨a, rfl⟩)) u : Cl))
    | zero => simp
    | add f g _ _ a b => simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, a, b]
    | smul c f _ a => simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, a]

end SteinbergRankThree.Lam.Dim
