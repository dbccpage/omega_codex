import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth

noncomputable section
namespace AutomorphicGLn.Family.Spectral
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate Filter Topology

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)} {pr : F.Form → Module.End ℂ (G k n → ℂ)}
  {φ φ' φ'' : G k n → ℂ} {σ : F.Form}

theorem integrable_radical (h : φ ∈ cusp k n) (r : ℕ) (g : G k n) :
    Integrable (fun u => φ (u * g)) (quot (global k n ∩ radical k n r) (radical k n r)) := by
  obtain ⟨C, -, hC, cover⟩ := exists_compact_Rad (k := k) (n := n) r
  refine (unimodular_radical k n r).1.isQuot_global.integrable (h.1.toIsSmooth.cont.comp (by fun_prop))
    (fun γ hγ u => ?_) hC fun u hu _ => cover u hu
  simp only [mul_assoc, h.1.automorphic γ hγ.1]

variable (k n) in
def cuspSpace : Submodule ℂ (G k n → ℂ) where
  carrier := cusp k n
  zero_mem' := ⟨⟨isSmooth_zero, fun _ _ _ => rfl, fun L => ⟨0, by simp⟩, by simp⟩, fun _ _ _ => rfl⟩
  add_mem' {φ φ'} h h' := by
    refine ⟨⟨h.1.toIsSmooth.add h'.1.toIsSmooth, fun γ hγ g => ?_, fun L => ?_, fun r hr g => ?_⟩, fun a ha g => ?_⟩
    · simp only [Pi.add_apply, h.1.automorphic γ hγ, h'.1.automorphic γ hγ]
    · obtain ⟨A, hA⟩ := h.1.bounded L
      obtain ⟨A', hA'⟩ := h'.1.bounded L
      rw [derivs_add h.1.toIsSmooth h'.1.toIsSmooth]
      exact ⟨A + A', fun g => norm_add_le_of_le (hA g) (hA' g)⟩
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_radical h r g) (integrable_radical h' r g), h.1.cuspidal r hr, h'.1.cuspidal r hr, add_zero]
    · simp only [Pi.add_apply, h.2 a ha, h'.2 a ha]
  smul_mem' c φ h := by
    refine ⟨⟨h.1.toIsSmooth.smul c, fun γ hγ g => ?_, fun L => ?_, fun r hr g => ?_⟩, fun a ha g => ?_⟩
    · simp only [Pi.smul_apply, h.1.automorphic γ hγ]
    · obtain ⟨A, hA⟩ := h.1.bounded L
      rw [derivs_smul]
      exact ⟨‖c‖ * A, fun g => norm_mul_le_of_le le_rfl (hA g)⟩
    · simp only [Pi.smul_apply]
      rw [integral_smul, h.1.cuspidal r hr, smul_zero]
    · simp only [Pi.smul_apply, h.2 a ha]

omit [IsImaginaryQuadratic k] in
theorem right_mem_cusp (h : φ ∈ cusp k n) (a : G k n) : right a φ ∈ cusp k n := by
  refine ⟨⟨h.1.toIsSmooth.right a, fun γ hγ g => ?_, fun L => ?_, fun r hr g => ?_⟩, fun z hz g => ?_⟩
  · simp only [right, mul_assoc, h.1.automorphic γ hγ]
  · obtain ⟨A, hA⟩ := h.1.bounded (L.map (conjLie a))
    rw [derivs_right]
    exact ⟨A, fun g => hA _⟩
  · simpa only [right, mul_assoc] using h.1.cuspidal r hr (g * a)
  · obtain ⟨x, rfl⟩ := mem_scalars_iff.1 hz
    rw [right, mul_assoc, (commute_torus_const _ a).eq, ← mul_assoc, h.2 _ hz, right]

theorem derivs_mem_cusp (h : φ ∈ cusp k n) (L : List (Lie n)) : derivs L φ ∈ cusp k n := by
  refine ⟨⟨h.1.toIsSmooth.derivs L, fun γ hγ => derivs_left_invariant (h.1.automorphic γ hγ) L, fun L' => ?_,
    fun r hr g => ?_⟩, fun z hz g => ?_⟩
  · rw [← derivs_append]; exact h.1.bounded _
  · obtain ⟨C, -, hC, cover⟩ := exists_compact_Rad (k := k) (n := n) r
    have one := (unimodular_radical k n r).1.isQuot_global.integrable (F := fun _ => 1) continuous_const
      (fun _ _ _ => rfl) hC fun u hu _ => cover u hu
    have := congrFun ((isSmooth_integral_left h.1.toIsSmooth measurable_id one (.inl h.1.bounded)).2 L) g
    simp only [id, mul_one, h.1.cuspidal r hr] at this
    exact this.symm.trans (congrFun (derivs_zero L) g)
  · obtain ⟨x, rfl⟩ := mem_scalars_iff.1 hz
    rw [← (commute_torus_const _ g).eq]
    exact derivs_left_invariant (fun g => by rw [(commute_torus_const _ g).eq, h.2 _ hz]) L g

omit [IsImaginaryQuadratic k] in
theorem mem_cusp_of_distinguished (hV : Adelic.AdelicCuspFormHypotheses F V) (h : Distinguished F V n σ) (hφ : φ ∈ V n σ) : φ ∈ cusp k n := by
  obtain ⟨φ', ⟨hc, hσ⟩, ne⟩ := h
  refine ⟨(hV.meaning n σ).cuspidal φ hφ, fun z hz g => ?_⟩
  obtain ⟨c, e⟩ := (hV.meaning n σ).central z hz
  have ne' : φ' ≠ 0 := by rintro rfl; simp [period] at ne
  have : c = 1 := smul_left_injective ℂ ne' (by simpa [← e φ' hσ] using show right z φ' = φ' from funext (hc.2 z hz))
  simpa [this, right] using congrFun (e φ hφ) g

omit [IsImaginaryQuadratic k] in
theorem memLp_cusp (h : φ ∈ cusp k n) (p) (μ : Measure (G k n)) [IsFiniteMeasure μ] : MemLp φ p μ :=
  have ⟨A, hA⟩ := h.1.bounded []
  .of_bound h.1.toIsSmooth.cont.aestronglyMeasurable A (.of_forall hA)

theorem exists_linear {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M'] (S : Submodule ℂ M)
    (f : M → M') (add : ∀ x ∈ S, ∀ y ∈ S, f (x + y) = f x + f y) (smul : ∀ c : ℂ, ∀ x ∈ S, f (c • x) = c • f x) :
    ∃ l : M →ₗ[ℂ] M', ∀ x ∈ S, l x = f x := by
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (K := ℂ) (p := S) ⟨⟨fun x => f x, fun x y => add x x.2 y y.2⟩, fun c x => smul c x x.2⟩
  exact ⟨l, fun x hx => LinearMap.congr_fun hl ⟨x, hx⟩⟩

variable (k n) in
theorem exists_toL2 : ∃ l : (G k n → ℂ) →ₗ[ℂ] Lp ℂ 2 (autMeasure k n .univ),
    ∀ φ (h : φ ∈ cusp k n), l φ = (memLp_cusp h 2 _).toLp φ := by
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (K := ℂ) (p := cuspSpace k n) (V' := Lp ℂ 2 (autMeasure k n .univ))
    ⟨⟨fun x => (memLp_cusp x.2 2 _).toLp x.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact ⟨l, fun x hx => LinearMap.congr_fun hl ⟨x, hx⟩⟩

def toL2 : (G k n → ℂ) →ₗ[ℂ] Lp ℂ 2 (autMeasure k n .univ) := (exists_toL2 k n).choose

theorem toL2_ae_eq (h : φ ∈ cusp k n) : toL2 φ =ᵐ[autMeasure k n .univ] φ := by
  rw [toL2, (exists_toL2 k n).choose_spec φ h]; exact MemLp.coeFn_toLp _

theorem eLpNorm_eq (h : φ ∈ cusp k n) : eLpNorm φ 2 (autMeasure k n .univ) = ‖toL2 φ‖ₑ := by
  rw [Lp.enorm_def, eLpNorm_congr_ae (toL2_ae_eq h)]

theorem petersson_eq (h : φ ∈ cusp k n) (h' : φ' ∈ cusp k n) : petersson φ φ' = inner ℂ (toL2 φ') (toL2 φ) := by
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae_eq h, toL2_ae_eq h'] with g e e'
  simp [e, e']

omit [IsImaginaryQuadratic k] in
theorem conj_petersson (φ φ' : G k n → ℂ) : conj (petersson φ φ') = petersson φ' φ := by
  simp [petersson, ← integral_conj, mul_comm]

omit [IsImaginaryQuadratic k] in
theorem petersson_smul_left (c : ℂ) (φ φ' : G k n → ℂ) : petersson (c • φ) φ' = c * petersson φ φ' := by
  simp [petersson, mul_assoc, integral_const_mul]

theorem petersson_add_left (h : φ ∈ cusp k n) (h' : φ' ∈ cusp k n) (h'' : φ'' ∈ cusp k n) :
    petersson (φ + φ') φ'' = petersson φ φ'' + petersson φ' φ'' := by
  rw [petersson_eq ((cuspSpace k n).add_mem h h') h'', petersson_eq h h'', petersson_eq h' h'', map_add, inner_add_right]

theorem petersson_self_pos (hn : 2 ≤ n) (h : φ ∈ cusp k n) (ne : φ ≠ 0) : ∃ t : ℝ, 0 < t ∧ petersson φ φ = t := by
  refine ⟨‖toL2 φ‖ ^ 2, pow_pos (norm_pos_iff.2 fun e => ne ?_) 2, by simp [petersson_eq h h, inner_self_eq_norm_sq_to_K]⟩
  exact eq_zero_of_ae_autMeasure (by omega) h.1.toIsSmooth.cont h.1.automorphic h.2
    ((toL2_ae_eq h).symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 e))

theorem petersson_right (hn : 2 ≤ n) (h : φ ∈ cusp k n) (h' : φ' ∈ cusp k n) (a : G k n) :
    petersson (right a φ) (right a φ') = petersson φ φ' :=
  integral_autMeasure_mul_right (F := fun g => φ g * conj (φ' g)) (by omega) (unimodular_univ k n) (Set.subset_univ _)
    (Set.mem_univ a) (h.1.toIsSmooth.cont.mul h'.1.toIsSmooth.star.cont).measurable
    (fun γ hγ g => by simp only [h.1.automorphic γ hγ.1, h'.1.automorphic γ hγ.1])
    fun z hz g => by simp only [h.2 z hz, h'.2 z hz]

theorem sum_projection_mem_cusp (hpr : IsDecomposition F V n pr) (h : φ ∈ cusp k n) (s : Finset F.Form) : ∑ σ ∈ s, pr σ φ ∈ cusp k n :=
  (cuspSpace k n).sum_mem fun σ _ => (hpr.mem σ φ h).1

theorem hasSum_toL2_projection (hpr : IsDecomposition F V n pr) (h : φ ∈ cusp k n) : HasSum (fun σ => toL2 (pr σ φ)) (toL2 φ) := by
  refine tendsto_iff_edist_tendsto_0.2 ((hpr.complete φ h).congr fun s => ?_)
  rw [eLpNorm_eq ((cuspSpace k n).sub_mem h (sum_projection_mem_cusp hpr h s)), map_sub, map_sum, edist_comm, edist_eq_enorm_sub]

theorem petersson_projection (hpr : IsDecomposition F V n pr) (h : φ ∈ cusp k n) (h' : φ' ∈ cusp k n) (hσ : φ' ∈ V n σ) :
    petersson (pr σ φ) φ' = petersson φ φ' := by
  rw [petersson_eq h h', petersson_eq (hpr.mem σ φ h).1 h']
  refine (hasSum_single σ fun τ ne => ?_).unique ((hasSum_toL2_projection hpr h).mapL (innerSL ℂ (toL2 φ')))
  exact (petersson_eq (hpr.mem τ φ h).1 h').symm.trans (hpr.orthogonal τ σ ne _ (hpr.mem τ φ h) _ ⟨h', hσ⟩)

omit [IsImaginaryQuadratic k] in
theorem period_smul (c : ℂ) (φ : G k n → ℂ) : period (c • φ) = c * period φ := integral_const_mul c φ

theorem period_add (h : φ ∈ cusp k n) (h' : φ' ∈ cusp k n) : period (φ + φ') = period φ + period φ' :=
  integral_add ((memLp_cusp h 1 _).integrable le_rfl) ((memLp_cusp h' 1 _).integrable le_rfl)

theorem period_right (hn : 2 ≤ n) (h : φ ∈ cusp k n) {a : G k n} (ha : a ∈ real k n ⊓ Kmax k n) :
    period (right a φ) = period φ := by
  refine integral_autMeasure_mul_right (by omega) (unimodular_real k n) (fun z hz => ?_) ha.1
    h.1.toIsSmooth.cont.measurable (fun γ hγ => h.1.automorphic γ hγ.1) h.2
  obtain ⟨x, rfl⟩ := mem_scalars_iff.1 hz
  exact torus_realUnit_mem_real _ _

end AutomorphicGLn.Family.Spectral
