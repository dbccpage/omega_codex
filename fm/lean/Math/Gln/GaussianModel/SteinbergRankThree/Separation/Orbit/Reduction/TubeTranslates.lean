import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.ReductionToExactPairs

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {I : Type}
  {l : Filter I} {L : I → Lin} [∀ i, Tensor (L i)] [∀ i, ValuedField (L i)] {x y : ∀ i, Ω.Sub Unit → (L i).Sub Unit}

theorem Contacts.exists_translate {V T ψ} (h : v.Contacts V T ψ) {𝒰 : Ultrafilter I} (pair : ∀ t, ∀ᶠ i in 𝒰, v.IsPair t (x i) (y i))
    (share : ∀ i, exc (red (x i (T.K v.pt ψ))) (red (y i (T.K v.pt ψ))) < T.unit * ψ.area / 2) : ∃ u ∈ (tsupport ψ)⁻¹ * tsupport ψ,
      ∀ X ∈ v.slim V (T.width / ψ.peak), X ∈ v.regular → ∀ ε > 0, ∀ᶠ i in 𝒰, exc (red (x i (v.act u X))) (red (y i X)) ≤ ε := by
  classical
  by_contra! far
  obtain ⟨𝒳, c, s, ε, e, k⟩ : ∃ 𝒳, IsCompact 𝒳 ∧ 𝒳 ⊆ v.slim V (T.width / ψ.peak) ∧ ∃ ε > 0, ∀ᶠ i in 𝒰, ∀ u ∈ (tsupport ψ)⁻¹ * tsupport ψ,
      ∃ X ∈ 𝒳, ε < exc (red (x i (v.act u X))) (red (y i X)) := by
    refine (ψ.hasCompactSupport.isCompact.inv.mul ψ.hasCompactSupport).induction_on (p := fun A => ∃ 𝒳, IsCompact 𝒳 ∧ 𝒳 ⊆ v.slim V (T.width / ψ.peak) ∧
      ∃ ε > 0, ∀ᶠ i in 𝒰, ∀ u ∈ A, ∃ X ∈ 𝒳, ε < exc (red (x i (v.act u X))) (red (y i X))) ⟨∅, by simp, by simp, 1, by simp⟩
        (fun _ _ l ⟨𝒳, c, s, ε, e, k⟩ => ⟨𝒳, c, s, ε, e, k.mono fun _ k u m => k u (l m)⟩) ?_ fun u m => ?_
    · rintro _ _ ⟨_, c, s, ε, e, k⟩ ⟨_, c', s', ε', e', k'⟩
      exact ⟨_, c.union c', Set.union_subset s s', _, lt_min e e', (k.and k').mono fun i k u m => m.elim
        (fun m => (k.1 u m).imp fun _ a => ⟨.inl a.1, min_lt_of_left_lt a.2⟩) fun m => (k.2 u m).imp fun _ a => ⟨.inr a.1, min_lt_of_right_lt a.2⟩⟩
    obtain ⟨X, s, r, ε, e, k⟩ := far u m
    refine ⟨_, nhdsWithin_le_nhds (Metric.tendsto_nhds.1 ((v.act.continuous (field_of_regular r)).tendsto u) _ (half_pos e)), {X}, isCompact_singleton,
      by simpa, _, half_pos e, ?_⟩
    filter_upwards [k, pair default] with i k p w (d : dist _ _ < _)
    have a := (excess_le_dist₂ ..).trans ((p.left.point red).dist_le (regular_act u r) (regular_act w r))
    exact ⟨X, rfl, by linarith [excess_triangle₄ (red (x i (v.act u X))) (red (x i (v.act w X))) (red (y i X)), dist_comm (v.act u X) (v.act w X)]⟩
  obtain ⟨c, pos, g⟩ := h.gap c s e
  obtain ⟨t, g⟩ := g.exists
  obtain ⟨i, k, p⟩ := (k.and (pair t)).exists
  obtain ⟨θ, q, d⟩ := (eventually_mem_nhdsWithin.and ((tendsto_excMod_zero _ _).eventually_le_const (share i))).exists
  obtain ⟨u, m, g⟩ := g _ _ _ p θ q d
  obtain ⟨X, m, k⟩ := k u m
  exact k.not_ge ((red_le_excMod _ _ (mul_pos pos q)).trans (g X m))

end SteinbergRankThree.Surface.Var
