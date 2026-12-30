import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.NonvanishingNearDiagonal

open scoped Classical
open AutomorphyLiftingStatement Polynomial

noncomputable section
namespace ReciprocityAssembly.MonicRootMargin

theorem pos_min {ι : Type} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ ε > (0 : ℝ), ∀ i, ε ≤ f i := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  | inr h =>
    obtain ⟨j, hj⟩ := Finite.exists_min f
    exact ⟨f j, hf j, hj⟩

theorem core {l : ℕ} [Fact l.Prime] {m d : ℕ} (cc : Fin d → Fin d) (q : Ql l) (β : Fin d → Fin m → Ql l)
    (κ₀ : ℝ) (𝒳 : Set ℤ) (hκ0 : 0 < κ₀) (hβ0 : ∀ c j, β c j ≠ 0) (hβq : ∀ c j j', β c j ≠ q * β c j')
    (hmarg : ∀ c j j', ∀ e ∈ 𝒳, κ₀ ≤ ‖β c j * β (cc c) j' - q ^ e‖) :
    ∃ ε > (0 : ℝ), ∀ v : Fin d → Fin m → Ql l, (∀ c (e : Fin m), ‖v c e - (∏ s, (X - C (β c s))).coeff e‖ ≤ ε) →
      ∃ α : Fin d → Fin m → Ql l, (∀ c (e : Fin m), (∏ s, (X - C (α c s))).coeff e = v c e) ∧
        (∀ c s, α c s ≠ 0) ∧ (∀ c s s', α c s ≠ q * α c s') ∧ ∀ c s s', ∀ e ∈ 𝒳, α c s * α (cc c) s' ≠ q ^ e := by
  obtain ⟨κ₁, hκ₁, hκ₁le⟩ := pos_min (fun p : Fin d × Fin m × Fin m =>
    min ‖β p.1 p.2.1‖ ‖β p.1 p.2.1 - q * β p.1 p.2.2‖)
    (fun p => lt_min (norm_pos_iff.2 (hβ0 _ _)) (norm_pos_iff.2 (sub_ne_zero.2 (hβq _ _ _))))
  set κ := min κ₀ κ₁ with hκdef
  have hκ : 0 < κ := lt_min hκ0 hκ₁
  have h1 : ∀ c t, κ ≤ ‖β c t‖ := fun c t =>
    (min_le_right _ _).trans ((hκ₁le (c, t, t)).trans (min_le_left _ _))
  have h2 : ∀ c t t', κ ≤ ‖β c t - q * β c t'‖ := fun c t t' =>
    (min_le_right _ _).trans ((hκ₁le (c, t, t')).trans (min_le_right _ _))
  have h3 : ∀ c t t', ∀ e ∈ 𝒳, κ ≤ ‖β c t * β (cc c) t' - q ^ e‖ := fun c t t' e he =>
    (min_le_left _ _).trans (hmarg c t t' e he)
  choose R hR1 hRα hRc using fun c => NormFunctor.RootContinuity.roots_cont m (β c)
  set Rall := ∑ c, R c with hRall
  have hRle : ∀ c, R c ≤ Rall := fun c =>
    Finset.single_le_sum (f := R) (fun c _ => zero_le_one.trans (hR1 c)) (Finset.mem_univ c)
  have hR0 : 0 ≤ Rall := Finset.sum_nonneg fun c _ => zero_le_one.trans (hR1 c)
  set qn := ‖q‖ with hqn
  have hqn0 : 0 ≤ qn := norm_nonneg _
  set θ := κ / (2 * (1 + qn + 2 * Rall)) with hθdef
  have hden : 0 < 2 * (1 + qn + 2 * Rall) := by positivity
  have hθ : 0 < θ := div_pos hκ hden
  have hθκ : θ * (1 + qn + 2 * Rall) < κ := by
    rw [hθdef, div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  choose ε hε hεc using fun c => hRc c θ hθ
  obtain ⟨ε₁, hε₁, hε₁le⟩ := NormFunctor.NonvanishingNearDiagonalPoint.fin_min d ε hε
  refine ⟨ε₁, hε₁, fun v hv => ?_⟩
  choose αz hαz using fun c => NormFunctor.RootContinuity.split_fin m (v c)
  have hclose : ∀ c, ∀ e : Fin m,
      ‖(∏ s, (X - C (β c s))).coeff e - (∏ s, (X - C (αz c s))).coeff e‖ ≤ ε c := by
    intro c e
    rw [hαz, NormFunctor.RootContinuity.monicOfLowerCoeffs_coeff, norm_sub_rev]
    exact (hv c e).trans (hε₁le c)
  have hz := fun c s => hεc c (αz c) (hclose c) s
  refine ⟨αz, fun c e => by rw [hαz, NormFunctor.RootContinuity.monicOfLowerCoeffs_coeff], ?_, ?_, ?_⟩
  · intro c s
    obtain ⟨_, t, ht⟩ := hz c s
    exact NormFunctor.NonvanishingNearDiagonalPoint.ne_of_near _ _ κ θ (h1 c t) ht.le (by nlinarith)
  · intro c s s'
    obtain ⟨_, t, ht⟩ := hz c s
    obtain ⟨_, t', ht'⟩ := hz c s'
    rw [Ne, ← sub_eq_zero]
    refine NormFunctor.NonvanishingNearDiagonalPoint.ne_of_near _ _ κ (θ * (1 + qn)) (h2 c t t') ?_ (by nlinarith)
    have : αz c s - q * αz c s' - (β c t - q * β c t') = (αz c s - β c t) - q * (αz c s' - β c t') := by ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    nlinarith
  · intro c s s' e he
    obtain ⟨hbs, t, ht⟩ := hz c s
    obtain ⟨_, t', ht'⟩ := hz (cc c) s'
    rw [Ne, ← sub_eq_zero]
    refine NormFunctor.NonvanishingNearDiagonalPoint.ne_of_near _ _ κ (θ * (2 * Rall)) (h3 c t t' e he) ?_ (by nlinarith)
    rw [sub_sub_sub_cancel_right]
    refine (NormFunctor.NonvanishingNearDiagonalPoint.norm_mul_sub _ _ _ _).trans ?_
    have hα' := hRα (cc c) t'
    have hRc' := hRle (cc c)
    have hRc := hRle c
    nlinarith [norm_nonneg (αz c s), norm_nonneg (β (cc c) t'), norm_nonneg (αz c s - β c t),
      norm_nonneg (αz (cc c) s' - β (cc c) t')]

end ReciprocityAssembly.MonicRootMargin
