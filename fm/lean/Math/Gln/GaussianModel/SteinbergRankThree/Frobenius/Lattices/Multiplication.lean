import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.ReductionCriterion

namespace SteinbergRankThree.Frobenius.Valuation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  {η : Valuation 𝒞 x}

namespace Metric

theorem IsRed.raw_le_of_isRed {X : η.Metric} {V} (r : X.IsRed V) {t : ℝ} (p : 0 ≤ t) : V.raw η.scales.res.range t ≤ (base X).1.raw 𝓕.const.range t := by
  obtain ⟨N, A, Λ, B, E, b, h, rfl, e⟩ := r
  rw [h.base_eq, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull]
  refine le_rawHull ?_
  rintro _ ⟨C, -, rfl⟩
  grw [rawHull_le p (η.scales.res.range_self (red (b.rel.relPreimage (η.old C)))), η.scales.res_red]
  gcongr ?_ + _ * ?_
  · grw [Spec.excess_spec_le, Emb.excess_hom_eq]
    simpa [← h.span_eq] using (excess_relPreimage_le b.rel b.rel (η.old N) (η.old C)).trans_eq (by simp : _ = exc N C)
  · grw [← e.ge.trans inf_le_right, Spec.excess_spec_le, Hom.map_relPreimage, excess_relPreimage_le, ← η.emb_const]; simp

variable (η) in
theorem exists_enters_mul {C ε : ℝ} (c : 0 < C) (e : 0 < ε) : ∃ δ > 0, ∀ (P X Y V : η.Metric) (κ Λ : ℝ), 0 < κ → P.Wide κ δ → Maps (δ * κ) δ (P * X) Y →
    C * κ / δ ≤ Λ → (base (P * V)).1.hull 𝓕.const.range Λ < C * κ → (X * V).Enters ε (Y * V) := by
  obtain ⟨γ, g, g₁, g₂⟩ := exists_between (show (0 : ℝ) < min (ε / 10) (1 / 2) by positivity) |>.imp fun _ h => And.intro h.1 (lt_min_iff.1 h.2)
  obtain ⟨δ, d, d₁, d₂⟩ := exists_between (show 0 < min γ (γ ^ 2 / C) by positivity) |>.imp fun _ h => And.intro h.1 (lt_min_iff.1 h.2)
  refine ⟨δ, d, fun P X Y V κ Λ k wide h l few => ?_⟩
  obtain ⟨P', p⟩ := P.exists_isRed
  obtain ⟨X', x⟩ := X.exists_isRed
  obtain ⟨Y', y⟩ := Y.exists_isRed
  obtain ⟨V', v⟩ := V.exists_isRed
  have rp := P.rank_pos; have rx := X.rank_pos; have rv := V.rank_pos
  have l0 : 0 < C * κ / δ := by positivity
  obtain ⟨B, sub, corank, r⟩ := (h.relates (p.mul x) y).times η.scales.res.rich_range p.over.source x.over.source v.over.source
    (t := C * V.rank / γ) (by positivity) l0 (((p.mul v).raw_le_of_isRed l0.le).trans_lt ((Sys.unnormalizedHull_mono l0.le l).trans_lt ((div_lt_iff₀ (P * V).rank_pos).1 few)))
  have corank : P'.size - B.size ≤ γ * κ * P.rank := le_of_mul_le_mul_left (corank.trans_eq (by rw [rank_mul]; field_simp)) (by positivity)
  obtain ⟨kb, hi, raw⟩ : η.scales.res.range B.source ∧ B.rank ≤ P.rank ∧ (1 - 2 * γ) * κ * P.rank ≤ B.raw η.scales.res.range κ := by
    rw [p.wide_iff k.le, Sys.hull_eq_div, p.rank_eq, le_div_iff₀ rp] at wide
    obtain ⟨B, N, A, b, le, rfl, rfl⟩ := sub
    simp only [Sys.raw_sys_eq_unnormalisedHull, Sys.size_sys, ← excess_of_ge₂ le] at wide corank ⊢
    refine ⟨Sys.source_mem_sys.2 b, by rw [← p.rank_eq, Sys.rank_sys, Sys.rank_sys]; gcongr, le_rawHull fun J j => ?_⟩
    linarith [rawHull_le (N := N) (A := A) k.le j, excess_triangle₄ N B J, show δ * κ * P.rank ≤ γ * κ * P.rank by gcongr]
  have g₃ : 0 < 1 - 2 * γ := by linarith
  have lo : (1 - 2 * γ) * P.rank ≤ B.rank := le_of_mul_le_mul_left (by linarith [Sys.raw_le_mul_rank kb k.le]) k
  have rb : 0 < B.rank := lt_of_lt_of_le (by positivity) lo
  refine (p.enters (δ := 2 * γ) (γ := 2 * γ) (x.mul v) (y.mul v) sub ⟨kb, trivial, rb⟩ k ?_ ?_ ?_ (r.mono ?_ ?_)).mono (by linarith)
  · rw [Sys.hull_eq_div, le_div_iff₀ rb]; grw [hi, raw]
  all_goals simp only [rank_mul, h.1, x.rank_eq, v.rank_eq]
  · grw [← lo]; exact le_of_eq (by ring)
  · grw [hi, mul_assoc]
  · grw [d₂]; field_simp; norm_num
  · field_simp; linarith

end Metric

end
end SteinbergRankThree.Frobenius.Valuation
