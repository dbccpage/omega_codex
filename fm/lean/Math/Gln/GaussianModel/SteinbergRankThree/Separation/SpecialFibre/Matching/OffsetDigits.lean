import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Matching.PairTests

noncomputable section
namespace SteinbergRankThree.Separation.Matching.Laws
open GaussianFoundations Filter Topology Coords

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {good : Val K → CMPoint → Prop} (H : Laws 𝒞 good) (ch : 𝒞.Charts (Fin 2))
include H

theorem few_blocks (C : ℝ) : ∃ l : ℕ, ∀ {P y y' r} {J : ℕ}, good P y → good P y' → Splits ch P ![y, y'] (C * dilRatio ^ J) r → ∀ p q : ℕ → RealAddress,
    ¬ ∀ i < l, ∀ j < i, ∀ a a' b b', ‖dilRe J a‖ ≤ 1 → ‖dilRe J a'‖ ≤ 1 → ‖dilRe J b‖ ≤ 1 → ‖dilRe J b'‖ ≤ 1 →
      r ![re (p i + a), re (q i + a')] ![re (p j + b), re (q j + b')] := by
  obtain ⟨l, h⟩ := ch.few_blocks H.algebraic H.windows one_ne_zero C
  refine ⟨l, fun {P y y' r J} g g' s p q k => ?_⟩
  obtain ⟨t, t0, s⟩ := Eventually.exists_gt s
  refine h (J := J) (fun i => ![re (p i), re (q i)]) t0 (by simp) (Fin.forall_fin_two.2 ⟨g, g'⟩) (by simpa using s) fun i j l v w a b => ?_
  convert k i i.2 j l _ _ _ _ (a 0) (a 1) (b 0) (b 1) using 1 <;> simp [funext_iff]

theorem splits_shell : ∃ ε > 0, ∃ C ≥ 0, ∃ η > 0, ∀ᶠ R in atTop, ∃ ρ, ∀ P y y', good P y' →
    ∀ s h h', Mimics 𝒞 P 𝒞.ruler y s h ρ η → Mimics 𝒞 P 𝒞.ruler y' s h' ρ η → ∀ μ (i : ℤ), Splits ch P ![y, y'] (C * dilRatio ^ i) fun u u' =>
      (∀ x, x = u 0 ∨ x = u' 0 → 𝒞.meanGap P R 𝒞.ruler y y' (x * (dil ^ i).1.1 * h) (x * (dil ^ i).1.1 * h * μ) ≤ ε) ∧
        ∃ x ∈ shell, ((u 1 - u' 1) * h' - (u 0 - u' 0) * h * μ) * (dil ^ i).1.1 = re x := by
  obtain ⟨δ, p, clear⟩ := H.windows.clear
  have q : 0 < δ / 4 := by positivity
  obtain ⟨C, c, η, e, k⟩ := H.splits_meanGap ch plain_ruler q
  obtain ⟨r, r0, near⟩ := exists_re_mem (𝒞.eventually_meanGap 𝒞.ruler q)
  obtain ⟨t, sub, cover⟩ := isCompact_shell.elim_nhds_subcover (Metric.closedBall · r) fun x _ => Metric.closedBall_mem_nhds x r0
  refine ⟨_, q, t.card * C, by positivity, η, e, ?_⟩
  filter_upwards [clear, k] with R clear ⟨ρ, k⟩
  refine ⟨ρ, fun P y y' g s h h' m m' μ i => ?_⟩
  refine (Splits.sum t fun x _ => k P y y' g s h h' m m' i 0 fun u => u 0 * (dil ^ i).1.1 * h * μ + re x - u 1 * (dil ^ i).1.1 * h').mono (by simp [mul_assoc]) ?_
  rintro u u' ⟨f, x, a, b⟩
  obtain ⟨z, z₁, z₂⟩ := Set.mem_iUnion₂.1 (cover a)
  refine ⟨z, z₁, ?_⟩
  have comm := dil_mul_comm i
  generalize (dil ^ i).1.1 = d at *
  have : u' 1 * d * h' + (u 0 * d * h * μ + re z - u 1 * d * h') = u' 0 * d * h * μ + re (z - x) := by
    have c x y : x * d * y = x * y * d := by rw [mul_assoc, comm, mul_assoc]
    simp only [map_sub, ← b, c, sub_mul]; abel
  rw [this, add_sub_cancel, add_zero, add_zero]
  have f₁ := f _ (.inl rfl); have f₂ := f _ (.inr rfl)
  generalize u 0 * d * h = v, u' 0 * d * h = w at *
  linarith [clear P y' g (v * μ) z (sub z z₁), 𝒞.meanGap_triangle P R 𝒞.ruler y' y y' (v * μ) v (v * μ + re z), 𝒞.meanGap_comm P R 𝒞.ruler y y' v (v * μ),
    𝒞.meanGap_triangle P R 𝒞.ruler y y' y' w (w * μ) (w * μ + re (z - x)), 𝒞.meanGap_comm P R 𝒞.ruler y' y' (w * μ) (w * μ + re (z - x)),
    near (z - x) (mem_closedBall_iff_norm'.1 z₂) P R y' (w * μ)]

theorem splits_offset : ∃ ε > 0, ∃ C, ∃ η > 0, ∀ᶠ R in atTop, ∃ ρ, ∀ P y y', good P y' →
    ∀ s h h', Mimics 𝒞 P 𝒞.ruler y s h ρ η → Mimics 𝒞 P 𝒞.ruler y' s h' ρ η → ∀ μ (i j : ℤ), Splits ch P ![y, y'] (C * dilRatio ^ j) fun u u' =>
      (∀ k > i, ∀ x, x = u 0 ∨ x = u' 0 → 𝒞.meanGap P R 𝒞.ruler y y' (x * (dil ^ k).1.1 * h) (x * (dil ^ k).1.1 * h * μ) ≤ ε) ∧
        ∃ x, (u 1 - u' 1) * h' - (u 0 - u' 0) * h * μ = re x ∧ 1 < ‖dilRe i x‖ ∧ ‖dilRe j x‖ ≤ 1 := by
  obtain ⟨ε, p, C, c, η, e, k⟩ := H.splits_shell ch
  refine ⟨ε, p, C * 2, η, e, k.mono fun R ⟨ρ, k⟩ => ⟨ρ, fun P y y' g s h h' m m' μ i j => ?_⟩⟩
  refine (Splits.sum (.Icc i j) fun i _ => k P y y' g s h h' m m' μ i).mono (by grw [← Finset.mul_sum, sum_dilRatio_le, mul_assoc]) fun u u' ⟨f, x, e, a, b⟩ => ?_
  obtain ⟨k, a, b, c⟩ := exists_mem_shell_between a b
  exact ⟨k, Finset.mem_Icc.2 ⟨a.le, b⟩, f k a, _, c, by rw [e, re_dilRe]⟩

end SteinbergRankThree.Separation.Matching.Laws
