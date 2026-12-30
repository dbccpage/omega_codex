import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.PoincareSeries.Series
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar

noncomputable section
namespace AutomorphicGLn.Family.Spectral.Poincare
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}
  {f φ Φ : G k n → ℂ} {μ μ' : Measure (G k n)}

omit [IsImaginaryQuadratic k] in
theorem integral_eq_zero_of_isQuot {H H' : Set (G k n)} (h : IsQuot H H' μ) (h' : IsQuot H H' μ') (cont : Continuous Φ)
    (inv : LeftInv H Φ) (zero : ∫ g, Φ g ∂μ' = 0) : ∫ g, Φ g ∂μ = 0 := by
  obtain ⟨c, -, same⟩ := h.unique h'
  rw [same.integral cont.measurable inv, integral_smul_nnreal_measure, zero, smul_zero]

omit [IsImaginaryQuadratic k] in
theorem integral_mconv_swap [SFinite μ] [SFinite μ'] (h : Integrable Φ (μ ∗ₘ μ')) :
    ∫ g, Φ g ∂(μ ∗ₘ μ') = ∫ g, ∫ u, Φ (u * g) ∂μ ∂μ' :=
  (integral_map measurable_mul.aemeasurable h.1).trans (integral_prod_symm _ (h.comp_measurable measurable_mul))

theorem petersson_eq_zero (hψ : IsChar p₀ ψ) (hn : 0 < n) (h : IsSeed ψ f) (hφ : φ ∈ cusp k n)
    (zero : ∀ g, f g ≠ 0 → whittaker ψ φ g = 0) : petersson (poincare f) φ = 0 := by
  have all := (unimodular_univ k n).toIsClosedSub
  have uni := unimodular_unipotent k n
  have per := h.whittaker.isPeriodic hψ
  have aut := hφ.1.automorphic
  have cφ : Continuous fun g => conj (φ g) := Complex.continuous_conj.comp hφ.1.toIsSmooth.cont
  have c₁ : Continuous fun g => f g * conj (φ g) := h.smooth.cont.mul cφ
  have c₂ : Continuous fun g => orbitSum ⊤ f g * conj (φ g) := (continuous_orbitSum ⊤ h.compact h.smooth.cont).mul cφ
  have i₁ : LeftInv (global k n ∩ unipotent k n) fun g => f g * conj (φ g) := fun γ hγ g => by
    simp only [per γ hγ, aut γ hγ.1]
  have i₂ : LeftInv (global k n ∩ Set.univ) fun g => orbitSum ⊤ f g * conj (φ g) := fun γ hγ g => by
    simp only [orbitSum_mul (H := ⊤) per hγ, aut γ hγ.1]
  obtain ⟨C, hC, s⟩ := h.compact.global
  have int₁ {μ} (hμ : IsQuot (global k n ∩ unipotent k n) .univ μ) : Integrable (fun g => f g * conj (φ g)) μ :=
    hμ.integrable c₁ (fun γ hγ g => congrArg _ (i₁ γ hγ g)) hC fun g _ hg => s g (left_ne_zero_of_mul hg)
  have q₁ := uni.toIsClosedSub.isQuot_global
  have q₂ := uni.isQuot all (Set.subset_univ _)
  have q₃ : IsQuot (global k n ∩ unipotent k n) .univ (dquot (global k n ⊓ ⊤ ⊓ Uni k n) .univ) := by
    rw [inf_top_eq]
    exact isQuot_dquot (Γ := global k n ⊓ Uni k n) inf_le_left all (Set.subset_univ _)
  have q₄ := isQuot_dquot (Γ := global k n ⊓ ⊤) inf_le_left all (Set.subset_univ _)
  have q₅ := isQuot_autMeasure hn all (Set.subset_univ _)
  have := q₁.sfinite
  have := q₂.sfinite
  have z₁ := integral_eq_zero_of_isQuot q₃ (q₁.trans q₂) c₁ i₁ (by
    rw [integral_mconv_swap (int₁ (q₁.trans q₂))]
    refine integral_eq_zero_of_ae (.of_forall fun g => Eq.trans (b := f g * conj (whittaker ψ φ g)) ?_ ?_)
    · rw [whittaker, ← integral_conj, ← integral_const_mul]
      refine integral_congr_ae (q₁.ae_mem.mono fun u hu => ?_)
      simp only [h.whittaker u hu, map_mul, Complex.conj_conj]; ring
    · by_cases z : f g = 0 <;> simp [z, zero g])
  have z₂ := integral_eq_zero_of_isQuot q₅ q₄ c₂ i₂ (by
    rw [← z₁, ← ((isTransversal_cosets ⊤).integral inf_le_left all (Set.subset_univ _) c₁.measurable
      (fun γ hγ => i₁ γ ⟨hγ.1.1, hγ.2⟩) (int₁ q₃)).2]
    simp only [orbitSum, ← tsum_mul_right]
    exact integral_congr_ae (.of_forall fun g => tsum_congr fun c => by rw [aut _ c.out.2.1]))
  rw [← z₂, integral_mconv_swap (q₅.integrable c₂ (fun γ hγ g => congrArg _ (i₂ γ hγ g)) hC fun g _ hg => ?_)]
  · refine integral_congr_ae (.of_forall fun g => ?_)
    refine Eq.trans ?_ (integral_map continuous_scalar.aemeasurable
      (c₂.comp (continuous_id.mul (continuous_const (y := g)))).aestronglyMeasurable).symm
    refine (integral_mul_const _ _).symm.trans (integral_congr_ae (.of_forall fun x => ?_))
    have : φ (scalar k n x * g) = φ g := by
      rw [(commute_torus_const _ g).eq, hφ.2 _ (mem_scalars_iff.2 ⟨x, rfl⟩)]
    simp [this]
  · obtain ⟨c, hc⟩ : ∃ c : Cosets (⊤ : Subgroup (G k n)), f (c.out.1 * g) ≠ 0 := by
      by_contra! h
      simp [orbitSum, h] at hg
    obtain ⟨u, hu, mem⟩ := s _ hc
    exact ⟨u * c.out.1, ⟨(global k n).mul_mem hu.1 c.out.2.1, trivial⟩, by rwa [mul_assoc]⟩

end AutomorphicGLn.Family.Spectral.Poincare
