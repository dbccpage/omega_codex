import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Points.StableSubfield
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Points.LimitAtInfinity

namespace SteinbergRankThree.Constants.Small
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter Topology Points

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}

def HasLimitTypesAtInfinity (𝔽 : SmallField N) : Prop :=
  ∀ ⦃k Ω Ω' : Lin⦄ [Tensor k] [Tensor Ω] [Tensor Ω'] (j : SitedFieldEmbedding k Ω) (j' : SitedFieldEmbedding k Ω') ⦃ξ : PartialFieldEmb 𝔽.field Ω⦄ ⦃ξ' : PartialFieldEmb 𝔽.field Ω'⦄,
    (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, 𝔽.field X → Neutral X → ∃ C, ξ X = j C ∧ ξ' X = j' C) → ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, 𝔽.field A →
      ∀ (X) ⦃I : Type⦄ ⦃l : Filter I⦄ ⦃z z' : I → Z⦄, Tendsto z l (cocompact Z) → Tendsto z' l (cocompact Z) →
        Tendsto (fun i => dist (rk (ξ (N.act (z i) A) ⊓ j X)) (rk (ξ' (N.act (z' i) A) ⊓ j' X))) l (𝓝 0)

theorem Sums.eventually_test {Ω : Lin} [Tensor Ω] {ι : Type} [Finite ι] {A : L.Sub ι} {S n w m ε Γ} {K : L.Sub (Fin w)} (h : Sums N S n m ε Γ K A)
    {F} (stable : IsStable N F) (ξ : PartialFieldEmb F Ω) (g : F Γ) (k : F K) (a : F A) {X} (o : On S X) :
    ∀ᶠ z in cocompact Z, dist (rk (ξ (N.act z A) ⊓ X)) (rk (ξ Γ ⊓ X.right _) / w) ≤ ε := by
  have k (z : Fin (n + 1) → Z) (s : Spread z) :=
    ((h.presents s).map ξ g (fun _ => stable.act_mem _ k) fun _ => stable.act_mem _ a).abs_sum_le (X := X) (by simpa)
  simp only [abs_le', ← Finset.sum_neg_distrib, Nat.card_fin, Fintype.card_fin, Nat.cast_succ] at k
  filter_upwards [eventually_le_of_spread (f := fun z => rk (ξ (N.act z A) ⊓ X) - _) fun z h => (k z h).1,
    eventually_le_of_spread (f := fun z => -(rk (ξ (N.act z A) ⊓ X) - _)) fun z h => (k z h).2] with z a b using abs_le'.2 ⟨a, b⟩

theorem eventually_hasLimitTypesAtInfinity [HasCopies L] (N : Cover Θ Z) : ∀ᶠ 𝔽 : SmallField N in atTop, HasLimitTypesAtInfinity 𝔽 := by
  obtain ⟨P, le, part, served⟩ := exists_kernels N
  filter_upwards [SmallField.eventually_ge part le] with 𝔽 le k Ω Ω' _ _ _ j j' ξ ξ' h ι _ A a X I l z z' far far'
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨S, s, o, o'⟩ := Site.exists_large ((eventually_on X).and (eventually_on A))
  obtain ⟨n, w, m, Γ, K, g, k, sums⟩ := 𝔽.isStable.exists_sums (ε := ε / 3) served le a s o' (by positivity)
  obtain ⟨C, c, c'⟩ := h g sums.neutral
  filter_upwards [far.eventually (sums.eventually_test 𝔽.isStable ξ g (le k) a (j.on o)),
    far'.eventually (sums.eventually_test 𝔽.isStable ξ' g (le k) a (j'.on o))] with i x y
  simp only [c, c', ← Lax.map_right, ← Hom.map_inf, Emb.rk_eq] at x y
  rw [Real.dist_0_eq_abs, abs_dist]
  exact (dist_triangle_right ..).trans_lt ((add_le_add x y).trans_lt (by linarith))

end SteinbergRankThree.Constants.Small
