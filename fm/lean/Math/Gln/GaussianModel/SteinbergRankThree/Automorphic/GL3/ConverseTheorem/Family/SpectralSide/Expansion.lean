import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.CuspidalSpace
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke

noncomputable section
namespace AutomorphicGLn.Family.Spectral
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate Filter Topology

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)} {pr : F.Form → Module.End ℂ (G k n → ℂ)}
  {φ φ' : G k n → ℂ} {σ : F.Form}

namespace Expansion

theorem period_sum {ι : Type*} (s : Finset ι) {φ : ι → G k n → ℂ} (h : ∀ i, φ i ∈ cusp k n) :
    period (∑ i ∈ s, φ i) = ∑ i ∈ s, period (φ i) := by
  simp only [period, Finset.sum_apply]
  exact integral_finsetSum _ fun i _ => (memLp_cusp (h i) 1 _).integrable le_rfl

omit [IsImaginaryQuadratic k] in
theorem fixed_projection (hpr : IsDecomposition F V n pr) (h : φ ∈ cusp k n) {H : Set (G k n)} (fix : Fixed H φ) (σ) :
    Fixed H (pr σ φ) := fun a ha g => by
  have := hpr.right σ a φ h
  rw [show right a φ = φ from funext (fix a ha)] at this
  exact (congrFun this g).symm

omit [IsImaginaryQuadratic k] in
theorem fixed_sum_projection (hpr : IsDecomposition F V n pr) (h : φ ∈ cusp k n) {H : Set (G k n)} (fix : Fixed H φ) (s : Finset F.Form) :
    Fixed H (∑ σ ∈ s, pr σ φ) := fun a ha g => by
  simp only [Finset.sum_apply, fixed_projection hpr h fix _ a ha]

def levelNorm (e : Place k →₀ ℕ) : ℝ := e.prod fun v l => (ResidueFieldSize v : ℝ) ^ l

omit [IsImaginaryQuadratic k] in
theorem levelNorm_nonneg (e : Place k →₀ ℕ) : 0 ≤ levelNorm e := Finset.prod_nonneg fun _ _ => by positivity

theorem exists_period_le (hV : Adelic.AdelicCuspFormHypotheses F V) (hn : 2 ≤ n) : ∃ (d : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ φ ∈ cusp k n, ∀ e, HasLevel e φ →
    ∀ A : ℝ, (∀ L ∈ words n d, ‖toL2 (derivs L φ)‖ ≤ A) → ‖period φ‖ ≤ c * levelNorm e ^ d * A := by
  obtain ⟨d, c, hc⟩ := hV.sobolev n hn
  refine ⟨d, |c| * (autMeasure k n (real k n)).real .univ, by positivity, fun φ h e he A hA => ?_⟩
  have pos : 0 ≤ A := (norm_nonneg _).trans (hA [] (by simp [words]))
  have := levelNorm_nonneg e
  have le (g) : ‖φ g‖ ≤ |c| * levelNorm e ^ d * A := by
    refine (hc φ h e he A.toNNReal (fun L hL => ?_) g).trans ?_
    · rw [eLpNorm_eq (derivs_mem_cusp h L), ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hA L hL)
    · rw [Real.coe_toNNReal _ pos, ← levelNorm]; gcongr; exact le_abs_self c
  exact (norm_integral_le_of_norm_le_const (.of_forall le)).trans_eq (by ring)

theorem hasSum_period (hV : Adelic.AdelicCuspFormHypotheses F V) (hpr : IsDecomposition F V n pr) (hn : 2 ≤ n) (h : φ ∈ cusp k n) :
    HasSum (fun σ => period (pr σ φ)) (period φ) := by
  obtain ⟨d, c, -, hc⟩ := exists_period_le hV hn
  obtain ⟨e, he⟩ := h.1.level
  obtain ⟨W, -, hW⟩ := exists_finset_words (k := k) n d
  have mem (s) : φ - ∑ σ ∈ s, pr σ φ ∈ cusp k n := (cuspSpace k n).sub_mem h (sum_projection_mem_cusp hpr h s)
  have lim (L) : Tendsto (fun s => ‖toL2 (derivs L (φ - ∑ σ ∈ s, pr σ φ))‖) atTop (𝓝 0) := by
    refine (tendsto_iff_norm_sub_tendsto_zero.1 (hasSum_toL2_projection hpr (derivs_mem_cusp h L))).congr fun s => ?_
    rw [derivs_sub h.1.toIsSmooth (sum_projection_mem_cusp hpr h s).1.toIsSmooth, derivs_sum fun σ _ => (hpr.mem σ φ h).1.1.toIsSmooth,
      map_sub, map_sum, norm_sub_rev]
    simp only [hpr.derivs _ L φ h]
  have := (tendsto_finsetSum W fun L _ => lim L).const_mul (c * levelNorm e ^ d)
  rw [Finset.sum_const_zero, mul_zero] at this
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) this)
  have eq := period_add (mem s) (sum_projection_mem_cusp hpr h s)
  rw [sub_add_cancel, period_sum s fun σ => (hpr.mem σ φ h).1] at eq
  rw [norm_sub_rev, eq, add_sub_cancel_right]
  refine hc _ (mem s) e (fun a ha g => by simp only [Pi.sub_apply, he a ha, fixed_sum_projection hpr h he s a ha]) _ fun L hL => ?_
  have hm := mem s
  generalize φ - ∑ σ ∈ s, pr σ φ = Φ at hm
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  simp only [ofReal_norm, ← eLpNorm_eq (derivs_mem_cusp hm _)]
  calc _ ≤ eLpNorm (∑ L' ∈ W, fun g => ‖derivs L' Φ g‖) 2 (autMeasure k n .univ) :=
        eLpNorm_mono_real (hm.1.continuous L).aestronglyMeasurable fun g => by simpa using hW Φ hm.1.toIsSmooth L hL g
    _ ≤ _ := (eLpNorm_sum_le (by norm_num)).trans_eq
        (Finset.sum_congr rfl fun L' _ => eLpNorm_norm _ (hm.1.continuous L').aestronglyMeasurable)

theorem norm_sum_sq (hpr : IsDecomposition F V n pr) (h : φ ∈ cusp k n) (c : F.Form → ℂ) (s : Finset F.Form) :
    ‖∑ σ ∈ s, c σ • toL2 (pr σ φ)‖ ^ 2 = ∑ σ ∈ s, ‖c σ • toL2 (pr σ φ)‖ ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons σ s hσ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih, sq, sq, sq]
    refine norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    rw [inner_smul_left, inner_smul_right, ← petersson_eq (hpr.mem τ φ h).1 (hpr.mem σ φ h).1,
      hpr.orthogonal τ σ (fun e => hσ (e ▸ hτ)) _ (hpr.mem τ φ h) _ (hpr.mem σ φ h), mul_zero, mul_zero]

theorem norm_sum_le (hpr : IsDecomposition F V n pr) (h : φ ∈ cusp k n) {c : F.Form → ℂ} {s : Finset F.Form}
    (hc : ∀ σ ∈ s, ‖c σ‖ ≤ 1) : ‖∑ σ ∈ s, c σ • toL2 (pr σ φ)‖ ≤ ‖toL2 φ‖ := by
  refine ge_of_tendsto (x := atTop) (Tendsto.norm (hasSum_toL2_projection hpr h)) ((eventually_ge_atTop s).mono fun t ht => ?_)
  have := norm_sum_sq hpr h (fun _ => 1) t
  simp only [one_smul] at this
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), this, norm_sum_sq hpr h]
  refine (Finset.sum_le_sum fun σ hσ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => sq_nonneg _)
  rw [norm_smul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hc σ hσ)) 2

theorem exists_tail (hV : Adelic.AdelicCuspFormHypotheses F V) (hpr : IsDecomposition F V n pr) (hn : 2 ≤ n) : ∃ (d : ℕ) (c : ℝ), 0 ≤ c ∧
    ∀ φ ∈ cusp k n, ∀ φ' ∈ cusp k n, ∀ e, (∀ σ, HasLevel e (pr σ φ)) → ∀ A, Tame d A φ' → ∀ S : Finset F.Form,
      (∀ σ ∉ S, period (pr σ φ) ≠ 0 → ∃ z : ℂ, ‖z‖ ≤ 1 ∧ pr σ φ = z • pr σ φ') →
      ‖period φ - ∑ σ ∈ S, period (pr σ φ)‖ ≤ c * levelNorm e ^ d * A := by
  classical
  obtain ⟨d, c, pos, hc⟩ := exists_period_le hV hn
  obtain ⟨m, m0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ ∀ φ ∈ cusp k n, ∀ A, (∀ g, ‖φ g‖ ≤ A) → ‖toL2 φ‖ ≤ m * A :=
    ⟨_, Real.rpow_nonneg (NNReal.coe_nonneg _) _, fun φ h A hA =>
      Lp.norm_le_of_ae_bound ((norm_nonneg _).trans (hA 1)) ((toL2_ae_eq h).mono fun g e => e ▸ hA g)⟩
  refine ⟨d, c * m, by positivity, fun φ h φ' h' e he A hA S hS => ?_⟩
  choose! z hz eq using hS
  refine le_of_tendsto (x := atTop) (Tendsto.sub_const (hasSum_period hV hpr hn h) _).norm
    ((eventually_ge_atTop S).mono fun t ht => ?_)
  rw [← Finset.sum_sdiff_eq_sub ht, ← Finset.sum_filter_ne_zero, ← period_sum _ fun σ => (hpr.mem σ φ h).1]
  refine (hc _ (sum_projection_mem_cusp hpr h _) e (fun a ha g => by simp only [Finset.sum_apply, he _ a ha]) (m * A)
    fun L hL => ?_).trans_eq (by ring)
  rw [derivs_sum fun σ _ => (hpr.mem σ φ h).1.1.toIsSmooth, map_sum,
    Finset.sum_congr rfl (g := fun σ => z σ • toL2 (pr σ (derivs L φ')))]
  · refine (norm_sum_le hpr (derivs_mem_cusp h' L) fun σ hσ => ?_).trans (hm _ (derivs_mem_cusp h' L) A (hA L hL))
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hσ
    exact hz σ hσ.1.2 hσ.2
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hσ
    rw [eq σ hσ.1.2 hσ.2, derivs_smul, map_smul, hpr.derivs σ L φ' h']

omit [IsImaginaryQuadratic k] in
variable (n) in
theorem act_eq (B : Poly k) : ∃ (S : Finset (G k n)) (c : G k n → ℂ), ∀ φ, act B φ = ∑ a ∈ S, c a • right a⁻¹ φ :=
  have ⟨S, c, h, _⟩ := act_eq_sum n B
  ⟨S, c, fun φ => funext fun g => by simp [h, right]⟩

theorem act_mem (h : φ ∈ cusp k n) (B : Poly k) : act B φ ∈ cusp k n := by
  obtain ⟨S, c, e⟩ := act_eq n B
  rw [e]
  exact (cuspSpace k n).sum_mem fun a _ => (cuspSpace k n).smul_mem _ (right_mem_cusp h _)

omit [IsImaginaryQuadratic k] in
theorem projection_act (hpr : IsDecomposition F V n pr) (h : φ ∈ cusp k n) (B : Poly k) : pr σ (act B φ) = act B (pr σ φ) := by
  obtain ⟨S, c, e⟩ := act_eq n B
  simp only [e, map_sum, map_smul, hpr.right σ _ φ h]

end Expansion

end AutomorphicGLn.Family.Spectral
